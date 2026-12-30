-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timing
public import Unisono.Bellman.ProbePropagation
public import Unisono.Solutions.Adaptive.UnifiedTightSyncLive
import Unisono.Solutions.Adaptive.UnifiedTightSyncCox
import Unisono.Solutions.Adaptive.UnifiedTightMoments
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# From probe delivery to the synchronization cost

A long stretch without a short valid reply requires delayed or lost
packets throughout the stretch, a clock discrepancy or startup. Price
shared propagation with the base delay before adding clock failures. Startup costs
zero in the long run. The remaining term concerns packet deliveries at
the indices actually used by the sender and peer.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

local notation "E" => Real.exp maxClockLogRate
local notation "D" => Real.exp (-maxClockLogRate)

/-- The delay budget is on the sum of forward and reverse delivery
times. Leave room in each cell for the sender and peer timers. -/
structure Fits (q : DerivedParams ℝ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  ping : 2 < q.pingMsgs
  wait : replyLag q δ ≤ q.knobs.maxReplyLag
  rtt : roundTrip q δ ≤ 2 * q.knobs.maxLat
  room : q.tick + (roundTrip q δ + q.tick) < step q

private theorem lag_eq (q : DerivedParams ℝ) (δ : ℝ) :
    replyLag q δ = E * δ + q.tick := by
  rw [replyLag, maxClockLogRateK_eq]
  rfl

theorem rtt_eq (q : DerivedParams ℝ) (δ : ℝ) :
    roundTrip q δ = E * δ + (E * E - 1) * q.tick := by
  rw [roundTrip, ProbeBand.drift, ProbeBand.stretch, maxClockLogRateK_eq]
  change E * δ + (Real.exp (maxClockLogRate + maxClockLogRate) - 1) * q.tick = _
  rw [Real.exp_add]

private theorem price_eq (q : DerivedParams ℝ) (δ : ℝ) :
    exchangePrice q δ = roundTrip q δ / 2 + q.syncSlopeCap * q.fenceAge := by
  change roundTrip q δ / (1 + 1) + _ = _
  rw [one_add_one_eq_two]
  rfl

theorem duration (q : DerivedParams ℝ) {t a b z δ : ℝ}
    (ht : b ≤ a + E * q.tick) (hd : (a-t) + (z-b) ≤ δ) :
    E * (z-t) ≤ roundTrip q δ + q.tick := by
  rw [rtt_eq]
  have h := mul_le_mul_of_nonneg_left
    (show z-t ≤ δ + E * q.tick by linarith only [ht,hd]) (Real.exp_pos maxClockLogRate).le
  linarith only [h]

private theorem quarter (q : DerivedParams ℝ) {δ : ℝ} (hf : Fits q δ)
    (ht : 0 < q.tick) (hw : 0 < q.knobs.syncWin) :
    roundTrip q δ + q.tick ≤ 1 / 4 * q.knobs.syncWin := by
  linarith only [ht,hw,hf.room,step_eq q]

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)

local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "rs" => Clock.read (World.clock (W) dep.sender)
local notation "rh" => Clock.read (World.clock (W) (dep.host r))
local notation "A" => tightSyncAgeCap dep la c r kn
local notation "lag" => tightSpeakerHardLatencyCap dep r kn

omit pop support in
include hk in
private theorem price_nonnegative {δ : ℝ} (hd : 0 ≤ δ) : 0 ≤ exchangePrice tp δ := by
  rw [price_eq,rtt_eq]
  have he := Real.one_le_exp maxClockLogRate_pos.le
  have ht := tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos
  have hs := tightParams_syncSlopeCap_nonneg dep la c hk
  have hf := tightParams_fenceAge_pos dep la c hk
  have h : 0 ≤ E * E - 1 := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le he he)
  exact add_nonneg (div_nonneg (add_nonneg (mul_nonneg (Real.exp_pos _).le hd)
    (mul_nonneg h ht.le)) (by norm_num)) (mul_nonneg hs hf.le)

/-- Subtract the peer wait from elapsed time on the sender. A long
timer period contributes only through the clock disagreement. -/
private theorem measured (q : DerivedParams ℝ) {t a b z y δ : ℝ}
    (hta : t ≤ a) (hab : a ≤ b) (hby : b ≤ y) (hyz : y ≤ z)
    (ht : b ≤ a + E * q.tick) (hd : (a-t) + (z-b) ≤ δ) :
    (rh a - rs t) + (rs y - rh b) ≤ roundTrip q δ := by
  have h₁ : rs y - rs t ≤ E * (y-t) :=
    (unifiedWorld_clock_sub_bounds dep p dep.sender (hta.trans (hab.trans hby))).2
  have h₂ : D * (b-a) ≤ rh b - rh a :=
    (unifiedWorld_clock_sub_bounds dep p (dep.host r) hab).1
  have h₃ := mul_le_mul_of_nonneg_left
    (show y-t ≤ δ + (b-a) by linarith only [hyz,hd]) (Real.exp_pos maxClockLogRate).le
  have h₄ := mul_le_mul_of_nonneg_left (show b-a ≤ E * q.tick by linarith only [ht])
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self maxClockLogRate_pos.le)))
  have hi : D * E = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [rtt_eq]
  linarith only [h₁,h₂,h₃,h₄,congrArg (fun x => x * q.tick) hi]

variable (kn) in
/-- A timer that fires, with the exact message offset after gating. -/
def sent (src dst : H) (msg : AlgMsg H R ℝ → Bool) (k : ℕ) (t : Time) (q : ℕ) : Prop :=
  let st := (S).states (W) la k
  ∃ i tm d, earliest (st.toState.key (W)) st.toState.due = some (.timer i) ∧
    st.timers[i]? = some tm ∧ tm.host = src ∧ tm.time = t ∧
    firstSendOffset dst msg ((S) src (st.views src ++ [⟨((W).clock src).read t, .timer⟩])).sends
      = some d ∧ st.sentCount src dst + d = q ∧ q < ((S).states (W) la (k+1)).sentCount src dst

variable (kn) in
/-- A real ping in the next tick fails to return within the combined
delivery budget. A missing delivery on either leg counts as a failure.
The reply may have been overwritten with a fresher timestamp. -/
def failed (δ x : ℝ) : Prop :=
  ∃ k t q, x < rs t ∧ rs t ≤ x + (tp).tick ∧
    sent dep la c kn p dep.sender (dep.host r) isPingMsg k t q ∧
    ∀ a, (W).network.deliver dep.sender (dep.host r) t q = some a →
      ∃ j b v, k < j ∧ a ≤ b ∧ rh b ≤ rh a + (tp).tick ∧
        sent dep la c kn p (dep.host r) dep.sender isPongMsg j b v ∧
        ∀ z, (W).network.deliver (dep.host r) dep.sender b v = some z → δ < (a-t) + (z-b)

variable (kn) in
/-- Every possible starting point with room for both timers and both
deliveries in some cell encounters an actual failed exchange. -/
def outage (δ : ℝ) (n : ℕ) : Prop :=
  let now := rs ((W).source.capture n)
  ∃ l, now - E * (E / dep.rate) - A - span tp ≤ l ∧ l + step tp ≤ now + E * lag + A ∧
    ∀ x, l ≤ x → x + (tp).tick + (roundTrip tp δ + (tp).tick) < l + step tp →
      failed dep la c kn p r δ x

include hk in
/-- Test at any sender-clock instant with enough remaining room. A
shortage of valid pongs implies a failure at a real gated packet index. -/
theorem failed_of_no_short [Fintype H] (hr : dep.host r ≠ dep.sender) {δ x l : ℝ}
    (hf : Fits tp δ) (hs : ProbeClockSafe dep p (dep.host r) (replyLag tp δ))
    (hstart : rs ((W).source.handed 0) < x)
    (hx : l ≤ x) (hu : x + (tp).tick + (roundTrip tp δ + (tp).tick) < l + step tp)
    (hn : ¬ short dep la c kn p r (exchangePrice tp δ) l) :
    failed dep la c kn p r δ x := by
  obtain ⟨u,_,hu'⟩ := unifiedWorld_clock_timeAt_some dep p dep.sender x
  have h0 := ((W).clock dep.sender).strictMono.lt_iff_lt.mp (hstart.trans_eq hu'.symm)
  obtain ⟨k,i,t,he,hg,hh,ht,ht',_⟩ := exists_sender_timer_in_Ioc dep la c hk p la h0
  rw [hu'] at ht'
  have hxt : x < rs t.time := hu'.symm.trans_lt (((W).clock dep.sender).strictMono ht)
  obtain ⟨d,hoff,hsent,hforward⟩ := ping_pong_roundTrip_validPongAt dep la c hk hf.ping p la
    (dep.host r) (host_mem_algConfig_hosts dep r) hr k i t he hg hh
  refine ⟨k,t.time,_,hxt,ht',⟨i,t,d,he,hg,hh,rfl,hoff,rfl,hsent⟩,?_⟩
  intro a ha
  obtain ⟨j,i',b,d',hj,he',hg',hh',hab,hb,htb,hoff',hsent',hreturn⟩ := hforward a ha
  refine ⟨j,b.time,_,hj,hab,hb,⟨i',b,d',he',hg',hh',rfl,hoff',rfl,hsent'⟩,?_⟩
  intro z hz
  by_contra! hδ
  have h₁ := (W).network.reach_mem _ _ _ _ _ ha
  have h₂ := (W).network.reach_mem _ _ _ _ _ hz
  have hta := h₁.1.le.trans h₁.2
  have hbz := h₂.1.le.trans h₂.2
  have hlag : E * (a - t.time) + (tp).tick ≤ replyLag tp δ := by
    rw [lag_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hbz,hδ]) (Real.exp_pos _).le) le_rfl
  have hd := duration tp htb hδ
  have hrt := measured dep p r tp hta hab h₂.1.le h₂.2 htb hδ
  have htick := tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos
  obtain ⟨m,s,v,hvalid,_,hcancel⟩ := hreturn z hz (hlag.trans hf.wait)
    (hd.trans (quarter tp hf htick hk.syncWin_pos)) (hrt.trans hf.rtt)
    (fun u v huv hw => hs u v huv (hw.trans hlag))
  have htz := hta.trans (hab.trans hbz)
  have hz' := (unifiedWorld_clock_sub_bounds dep p dep.sender htz).2.trans hd
  apply hn
  refine ⟨(_, _),⟨m,z,s,v,b.time,_,hvalid,rfl,rfl⟩,
    (hx.trans hxt.le).trans (((W).clock dep.sender).strictMono.monotone htz),?_,?_⟩
  · change rs z < l + step tp
    exact lt_of_le_of_lt ((sub_le_iff_le_add'.mp hz').trans (add_le_add ht' le_rfl)) hu
  · rw [price_eq]
    exact add_le_add (div_le_div_of_nonneg_right
      ((add_le_add hcancel le_rfl).trans hrt) (by norm_num)) le_rfl

variable (kn) in
/-- Restrict the startup allowance to a finite prefix even when the
initial source callback is arbitrarily late. -/
def prefixEnd : Time :=
  (W).source.handed 0 + E * max 0 (E * (E / dep.rate) + A + span tp)

include hk in
theorem outage_of_slow [Fintype H] (hr : dep.host r ≠ dep.sender) {δ : ℝ} (hf : Fits tp δ)
    (hs : ProbeClockSafe dep p (dep.host r) (replyLag tp δ)) {n : ℕ}
    (hn : prefixEnd dep la c kn p r < (W).source.capture n)
    (hfew : TooSlow dep la c kn p r (exchangePrice tp δ) n) :
    outage dep la c kn p r δ n := by
  obtain ⟨l,hl,hu,hshort⟩ := hfew
  refine ⟨l,hl,hu,fun x hx hx' => failed_of_no_short dep la c hk p r hr hf hs ?_ hx hx' hshort⟩
  unfold prefixEnd at hn
  have h := mul_nonneg (Real.exp_pos maxClockLogRate).le
    (le_max_left 0 (E * (E / dep.rate) + A + span tp))
  have hlower := (unifiedWorld_clock_sub_bounds dep p dep.sender
    ((le_add_of_nonneg_right h).trans hn.le)).1
  have h₁ := mul_lt_mul_of_pos_left (lt_sub_iff_add_lt'.mpr hn) (Real.exp_pos (-maxClockLogRate))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h₁
  have h₂ := ((le_max_right ..).trans_lt h₁).trans_le hlower
  linarith only [h₂,hl,hx]

section Rates
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure (UnifiedSpace H R))
local notation "world" => unifiedWorld dep

/-- A finite random startup time need not have a finite mean. Truncate
the cost at the length of the scored horizon before averaging. -/
private theorem prefix_free {stop : U → Time} (hm : Measurable stop) :
    Charge dep (fun ω n => if (world ω).source.capture n ≤ stop ω then 1 else 0) 0 := by
  let pad := E / dep.rate
  have hp : 0 < pad := div_pos (Real.exp_pos _) dep.rate_pos
  let Z (ω : U) := max 0 (stop ω) + pad
  have hz (ω) : 0 ≤ Z ω := add_nonneg (le_max_left ..) hp.le
  have hz' (ω) : stop ω < Z ω := lt_add_of_le_of_pos (le_max_right ..) hp
  refine ⟨le_rfl, fun n => Measurable.ite (measurableSet_le
    ((unifiedWorld_measurableWorld dep).capture n) hm) measurable_const measurable_const, ?_⟩
  have mb : Measurable fun ω => ENNReal.ofReal (Z ω + pad) :=
    (((measurable_const.max hm).add_const pad).add_const pad).ennreal_ofReal
  rw [ENNReal.ofReal_zero]
  refine le_trans ?_ (longRun_min_linear_finite_eq_zero (P := μ)
    mb (fun _ => ENNReal.ofReal_ne_top) (by norm_num : (0:ℝ) ≤ 2)).le
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop pad] with T hT
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => le_min ?_ ?_) _
  · refine le_trans ((world ω).accruedFrames_mono (g := fun _ => 1)
      (fun n => ?_) T) ((accruedFrames_one_le dep ω (hp.le.trans hT)).trans
        (ENNReal.ofReal_le_ofReal ?_))
    · split
      · exact le_rfl
      · exact zero_le
    · change T + pad ≤ 2*T
      linarith only [hT]
  refine le_trans ?_ (accruedFrames_one_le dep ω (hz ω))
  unfold World.accruedFrames
  refine tsum_le_tsum fun n => ?_
  dsimp only
  by_cases h : (world ω).source.capture n < T
  · rw [ite_eq_left h]
    by_cases h' : (world ω).source.capture n ≤ stop ω
    · rw [ite_eq_left h',ite_eq_left (h'.trans_lt (hz' ω))]
    rw [ite_eq_right h',zero_mul]
    exact zero_le
  rw [ite_eq_right h]
  exact zero_le

variable (kn) in
private def unsafeSet (δ : ℝ) : Set U :=
  toMeasurable μ {ω | ¬ ProbeClockSafe dep ω (dep.host r) (replyLag tp δ)}

variable (kn) in
private def badClock (δ : ℝ) (ω : U) (_ : ℕ) : ℝ≥0∞ :=
  (unsafeSet dep la c kn r δ).indicator (fun _ => 1) ω

include hk in
private theorem badClock_rate (hr : dep.host r ≠ dep.sender) {δ : ℝ} (hd : 0 ≤ δ) (pairs : ℕ) :
    Charge dep (badClock dep la c kn r δ) (clockRisk tp δ Real.pi pairs) := by
  have hm : MeasurableSet (unsafeSet dep la c kn r δ) := measurableSet_toMeasurable ..
  have hl : 0 ≤ replyLag tp δ := by
    rw [lag_eq]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le hd)
      (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).le
  have hz : (∫⁻ ω, badClock dep la c kn r δ ω 0 ∂μ) ≤
      ENNReal.ofReal (clockRisk tp δ Real.pi pairs) := by
    unfold badClock
    rw [lintegral_indicator hm, setLIntegral_one, unsafeSet, measure_toMeasurable,
      clockRisk, maxClockLogRateK_eq]
    exact (unified_probeClock_failure_le dep hr hl pairs).trans
      (ENNReal.ofReal_le_ofReal (le_max_right ..))
  refine ⟨le_max_left ..,fun _ => measurable_const.indicator hm,?_⟩
  exact (longRun_accruedFrames_const_le dep (Z := fun ω => badClock dep la c kn r δ ω 0)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz)).trans hz

omit pop support in
private theorem energy_eq (q : DerivedParams ℝ) (a : ℝ) :
    energy cfg q r a = (E * radius cfg q r a)^2 := by
  rw [energy,maxClockLogRateK_eq,sq]
  rfl

omit pop support in
private theorem premium_eq (q : DerivedParams ℝ) (δ : ℝ) :
    premium cfg q r δ = max 0 ((E * radius cfg q r q.syncBudget)^2 -
      (E * radius cfg q r (exchangePrice q δ))^2) := by
  rw [premium,energy_eq,energy_eq]
  rfl

omit pop support in
private theorem premium_local (hr : dep.host r = dep.sender) (δ : ℝ) :
    premium cfg tp r δ = 0 := by
  have h : (cfg).host r = (cfg).sender := hr
  rw [premium_eq]
  simp only [radius,ite_eq_left h,sub_self,max_self]

variable (kn) in
private def background (δ : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (premium cfg tp r δ) *
    (badClock dep la c kn r δ ω n +
      if (world ω).source.capture n ≤ prefixEnd dep la c kn ω r then 1 else 0)

include hk in
private theorem background_rate {δ : ℝ} (hd : 0 ≤ δ) (pairs : ℕ) :
    Charge dep (background dep la c kn r δ)
      (premium cfg tp r δ * clockRisk tp δ Real.pi pairs) := by
  by_cases hr : dep.host r = dep.sender
  · unfold background
    simp only [premium_local dep la c r hr,ENNReal.ofReal_zero,zero_mul]
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  have hm : Measurable fun ω => prefixEnd dep la c kn ω r :=
    ((unifiedWorld_measurableWorld dep).handed 0).add_const _
  have h := (badClock_rate dep la c hk r hr hd pairs).add (prefix_free dep hm)
  rw [add_zero] at h
  exact h.scale (show 0 ≤ premium cfg tp r δ from le_max_left ..)

variable (kn) in
def packetCost (δ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if outage dep la c kn p r δ n then ENNReal.ofReal (premium cfg tp r δ) else 0

variable (kn) in
/-- Full-prior excess from failed exchanges. It counts a speaker at
most once per captured frame, even if many possible cells fail. -/
def packetRate (δ : Fin R → ℝ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, (world ω).accruedFrames
    (fun n => (R : ℝ≥0∞)⁻¹ * ∑ j, packetCost dep la c kn ω j (δ j) n) T ∂μ

include hk in
private theorem premium_paid [Fintype H] {δ : ℝ} (hf : Fits tp δ) (n : ℕ)
    (h : TooSlow dep la c kn p r (exchangePrice tp δ) n) :
    ENNReal.ofReal (premium cfg tp r δ) ≤
      background dep la c kn r δ p n + packetCost dep la c kn p r δ n := by
  by_cases hr : dep.host r = dep.sender
  · rw [premium_local dep la c r hr, ENNReal.ofReal_zero]
    exact zero_le
  by_cases hn : (W).source.capture n ≤ prefixEnd dep la c kn p r
  · refine le_add_right ?_
    rw [background,ite_eq_left hn]
    exact le_mul_of_one_le_right zero_le (le_add_left le_rfl)
  by_cases hs : ProbeClockSafe dep p (dep.host r) (replyLag tp δ)
  · exact le_add_left (le_of_eq (ite_eq_left
      (outage_of_slow dep la c hk p r hr hf hs (lt_of_not_ge hn) h)).symm)
  have hm : p ∈ unsafeSet dep la c kn r δ :=
    subset_toMeasurable μ {ω | ¬ ProbeClockSafe dep ω (dep.host r) (replyLag tp δ)} hs
  refine le_add_right ?_
  rw [background,badClock,Set.indicator_of_mem hm]
  exact le_mul_of_one_le_right zero_le (le_add_right le_rfl)

include hk in
/-- No union over probes or cells for the oscillator term. No assumption
on the probability of the packet event, even conditional on the clocks. -/
theorem shortfall_le_delivery [Fintype H] (hR : 0 < R) {δ : Fin R → ℝ}
    (hf : ∀ j, Fits tp (δ j)) (pairs : ℕ) :
    shortfall dep la c kn (fun j => exchangePrice tp (δ j)) ≤
      ENNReal.ofReal (clockCharge cfg tp δ Real.pi pairs) + packetRate dep la c kn δ := by
  have hb := Charge.mean hR (fun j => background_rate dep la c hk j (hf j).nonneg pairs)
  refine Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
    ∑ j, packetCost dep la c kn ω j (δ j) n)
    (y := fun ω n => ENNReal.ofReal (excess dep la c kn ω (fun j => exchangePrice tp (δ j)) n))
    hb ?_
  intro ω n
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  rw [excess,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hr,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => by split; exact le_max_left ..; exact le_rfl), ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) zero_le
  split
  · next h =>
    rw [← premium_eq dep j]
    exact premium_paid dep la c hk ω j (hf j) n h
  rw [ENNReal.ofReal_zero]
  exact zero_le

variable (kn) in
/-- The entire packet allowance is finite even if no probes return. -/
theorem packetRate_le (hR : 0 < R) (δ : Fin R → ℝ) :
    packetRate dep la c kn δ ≤ ENNReal.ofReal (speakerMean fun j => premium cfg tp j (δ j)) := by
  have hp (j) : 0 ≤ premium cfg tp j (δ j) := le_max_left ..
  have h := Charge.mean hR (fun j => Charge.const (dep := dep) (hp j))
  refine le_trans ?_ h.bound
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun ω => (world ω).accruedFrames_mono (fun n => ?_) T
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) zero_le
  unfold packetCost
  split
  · exact le_rfl
  exact zero_le

omit pop support in
private theorem ordinary_eq (d : Fin R → ℝ) :
    ordinary dep la c kn d = speakerMean fun j => energy cfg tp j (d j) := by
  rw [ordinary,ProbeBand.rms_sq,speakerMean,foldl_sum_finRange]
  simp_rw [energy_eq]
  change _ = (∑ j, (E * radius cfg tp j (d j))^2) / (R : ℝ)
  rw [div_eq_inv_mul]

variable (kn) in
/-- All quantities are explicit except the duration-weighted rate of
packet failures at indexed sends. None depend on the chosen playbacks. -/
def deliveryMoment (δ : Fin R → ℝ) (pairs : ℕ) : ℝ :=
  (speakerMean fun j => energy cfg tp j (exchangePrice tp (δ j))) +
    (clockCharge cfg tp δ Real.pi pairs + (packetRate dep la c kn δ).toReal)

include hk in
theorem moment_le_delivery [Fintype H] (hR : 0 < R) {δ : Fin R → ℝ}
    (hf : ∀ j, Fits tp (δ j)) (pairs : ℕ) :
    (moment dep la c kn).toReal ≤ deliveryMoment dep la c kn δ pairs := by
  have hp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (packetRate_le dep la c (kn := kn) hR δ)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hp⟩)
    (shortfall_le_delivery dep la c hk hR hf pairs)
  have hc := (Charge.mean hR (fun j => background_rate dep la c hk j (hf j).nonneg pairs)).nonneg
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hp,ENNReal.toReal_ofReal
    (show 0 ≤ clockCharge cfg tp δ Real.pi pairs from hc)] at h
  refine (moment_toReal_le dep la c hk (fun j => exchangePrice tp (δ j))
    (fun j => price_nonnegative dep la c hk (hf j).nonneg)).trans ?_
  rw [ordinary_eq]
  exact add_le_add le_rfl h

section Deadlines
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (forcedMuteProbUpper)
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt)

/-- Any finite list per speaker is allowed. Ordered deadlines avoid
paying for a rise in price more than once. -/
def FitsAll (q : DerivedParams ℝ) (reserve : ℝ) (ds : List ℝ) : Prop :=
  ∀ d ∈ ds, 0 < d ∧ Fits q d ∧ Fits q (min d reserve)

private def baseTail (d : ℝ) (ω : U) (_ : ℕ) : ℝ≥0∞ :=
  if d < baseRtt (extractHyper ω.1) dep.sender (dep.host r) then 1 else 0

private theorem baseTail_integral (hr : dep.host r ≠ dep.sender) {d : ℝ} (hd : 0 < d) (pairs : ℕ) :
    (∫⁻ ω, baseTail dep r d ω 0 ∂μ) ≤ ENNReal.ofReal (forcedMuteProbUpper Real.pi d pairs) := by
  let tailSet := {θ : HyperSpace H R | d < baseRtt (extractHyper θ) dep.sender (dep.host r)}
  have hm : MeasurableSet tailSet := measurableSet_lt measurable_const (measurable_baseRtt_hyper ..)
  refine le_trans (le_of_eq (lintegral_unified_fst
    ((measurable_const (a := (1:ℝ≥0∞))).indicator hm))) ?_
  rw [lintegral_indicator hm,setLIntegral_one]
  exact baseRtt_gt_prob_le (Ne.symm hr) hd pairs

variable (kn) in
private def clockFailure (reserve d : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  badClock dep la c kn r (min d reserve) ω n +
    (if (world ω).source.capture n ≤ prefixEnd dep la c kn ω r then 1 else 0)

variable (kn) in
/-- A packet outage on a route that can meet the original deadline.
If the longer clock check fails we need a reply within the reserve.
This branch retains the joint event, with no independence assumption. -/
def remainingFailure (reserve d : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if baseRtt (extractHyper ω.1) dep.sender (dep.host r) ≤ d ∧
      outage dep la c kn ω r
        (if ProbeClockSafe dep ω (dep.host r) (replyLag tp d) then d else min d reserve) n
    then 1 else 0

private theorem cheaper_slow {d reserve : ℝ} {n : ℕ}
    (h : TooSlow dep la c kn p r (exchangePrice tp d) n) :
    TooSlow dep la c kn p r (exchangePrice tp (min d reserve)) n := by
  obtain ⟨l,hl,hu,hs⟩ := h
  refine ⟨l,hl,hu,fun ⟨x,hx,ha,hb,hc⟩ => hs ⟨x,hx,ha,hb,hc.trans ?_⟩⟩
  rw [price_eq,price_eq,rtt_eq,rtt_eq]
  exact add_le_add (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) (Real.exp_pos _).le) le_rfl)
    (by norm_num)) le_rfl

include hk in
private theorem failure_paid [Fintype H] (hr : dep.host r ≠ dep.sender) {d reserve : ℝ}
    (hf : Fits tp d) (hb : Fits tp (min d reserve)) {n : ℕ}
    (h : TooSlow dep la c kn p r (exchangePrice tp d) n) :
    1 ≤ clockFailure dep la c kn r reserve d p n + baseTail dep r d p 0 +
      remainingFailure dep la c kn r reserve d p n := by
  by_cases ht : d < baseRtt (extractHyper p.1) dep.sender (dep.host r)
  · refine le_add_right (le_add_left ?_)
    rw [baseTail,ite_eq_left ht]
  by_cases hn : (W).source.capture n ≤ prefixEnd dep la c kn p r
  · refine le_add_right (le_add_right (le_add_left ?_))
    rw [ite_eq_left hn]
  by_cases hs : ProbeClockSafe dep p (dep.host r) (replyLag tp (min d reserve))
  · refine le_add_left (le_of_eq (ite_eq_left ⟨le_of_not_gt ht,?_⟩).symm)
    split
    · next hfull => exact outage_of_slow dep la c hk p r hr hf hfull (lt_of_not_ge hn) h
    exact outage_of_slow dep la c hk p r hr hb hs (lt_of_not_ge hn) (cheaper_slow dep la c p r h)
  have hm : p ∈ unsafeSet dep la c kn r (min d reserve) :=
    subset_toMeasurable μ {ω | ¬ ProbeClockSafe dep ω (dep.host r) (replyLag tp (min d reserve))} hs
  refine le_add_right (le_add_right (le_add_right ?_))
  rw [badClock,Set.indicator_of_mem hm]

def paid (a : AlgConfig H R ℝ) (q : DerivedParams ℝ) (j : Fin R)
    (mark : ℝ → ℝ≥0∞) : List ℝ → ℝ≥0∞
  | [] => 0
  | d :: ds => ENNReal.ofReal (increment a q j d ds) * mark d + paid a q j mark ds

variable (kn) in
private def pathPaid (ds : List ℝ) (ω : U) : ℝ≥0∞ :=
  ENNReal.ofReal (initialEnergy cfg tp r ds) +
    paid cfg tp r (fun d => baseTail dep r d ω 0) ds

variable (kn) in
private def clockPaid (reserve : ℝ) (ds : List ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  paid cfg tp r (fun d => clockFailure dep la c kn r reserve d ω n) ds

variable (kn) in
def remainingPaid (reserve : ℝ) (ds : List ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  paid cfg tp r (fun d => remainingFailure dep la c kn r reserve d ω n) ds

omit pop support in
private theorem initial_local (hr : dep.host r = dep.sender) (ds : List ℝ) :
    initialEnergy cfg tp r ds = 0 := by
  have h : (cfg).host r = (cfg).sender := hr
  have h0 (x : ℝ) : energy cfg tp r x = 0 := by
    rw [energy_eq,radius,ite_eq_left h]
    change (E * 0)^2 = 0
    rw [mul_zero,zero_pow (by decide : 2 ≠ 0)]
  cases ds with
  | nil => exact h0 _
  | cons => rw [initialEnergy,h0,h0]; exact min_self (0 : ℝ)

omit pop support in
private theorem initial_nonneg (ds : List ℝ) : 0 ≤ initialEnergy cfg tp r ds := by
  cases ds with
  | nil => rw [initialEnergy,energy_eq]; exact sq_nonneg _
  | cons =>
    rw [initialEnergy,energy_eq,energy_eq]
    exact le_min (sq_nonneg _) (sq_nonneg _)

omit support in
include hk in
private theorem pathRadius_le (hr : dep.host r ≠ dep.sender) (x : ℝ)
    (hx : min ((tp).syncBudget+(tp).syncBudget) (baseRtt (extractHyper p.1) dep.sender
      (dep.host r)) / 2 ≤ x) :
    (E * pathRadius dep la c kn r p)^2 ≤ energy cfg tp r x := by
  let t := min ((tp).syncBudget+(tp).syncBudget) (baseRtt (extractHyper p.1) dep.sender (dep.host r))
  have ht : 0 ≤ t / 2 := div_nonneg
    (le_min (add_nonneg (tightParams_syncBudget_pos dep la c hk).le
      (tightParams_syncBudget_pos dep la c hk).le) (PathSample.baseRtt_nonneg ..)) (by norm_num)
  have hd := clockSlope_den_pos dep la c kn
  have he := tightParams_syncSlopeCap_nonneg dep la c hk
  have h₁ := mul_le_of_le_one_right ht (sub_le_self (1:ℝ) he)
  have h₂ := (le_div_iff₀ hd).mpr (h₁.trans hx)
  rw [energy_eq]
  refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
    (add_nonneg (radius_nonneg dep la c hk r le_rfl) ht)) (mul_le_mul_of_nonneg_left ?_
      (Real.exp_pos _).le) 2
  rw [remote_radius dep la c r hr,remote_radius dep la c r hr,zero_div,zero_add,add_comm]
  exact add_le_add h₂ le_rfl

omit pop support in
include hk in
private theorem price_lower {d : ℝ} (hd : 0 ≤ d) : d/2 ≤ exchangePrice tp d := by
  rw [price_eq,rtt_eq]
  have he := Real.one_le_exp maxClockLogRate_pos.le
  have ht := tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos
  have ha := mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le he he)) ht.le
  have hb := mul_nonneg (tightParams_syncSlopeCap_nonneg dep la c hk)
    (tightParams_fenceAge_pos dep la c hk).le
  linarith only [le_mul_of_one_le_left hd he,ha,hb]

omit pop support in
private theorem next_le_first_add_increment (d : ℝ) (ds : List ℝ) :
    ENNReal.ofReal (initialEnergy cfg tp r ds) ≤
      ENNReal.ofReal (initialEnergy cfg tp r (d::ds)) + ENNReal.ofReal (increment cfg tp r d ds) :=
  (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_max_right ..))).trans
    (ENNReal.ofReal_add_le ..)

omit support in
include hk in
private theorem pathRadius_paid (hr : dep.host r ≠ dep.sender) {ds : List ℝ}
    (hd : ∀ d ∈ ds, 0 < d) :
    ENNReal.ofReal ((E * pathRadius dep la c kn r p)^2) ≤ pathPaid dep la c kn r ds p := by
  let b := baseRtt (extractHyper p.1) dep.sender (dep.host r)
  have hc := pathRadius_le dep la c hk p r hr (tp).syncBudget
    (by linarith only [min_le_left ((tp).syncBudget+(tp).syncBudget) b])
  unfold pathPaid
  induction ds with
  | nil => exact le_add_right (ENNReal.ofReal_le_ofReal hc)
  | cons d ds ih =>
    by_cases h : d < b
    · have h₁ := next_le_first_add_increment dep la c (kn := kn) r d ds
      rw [paid,show baseTail dep r d p 0 = 1 from ite_eq_left h, mul_one,← add_assoc]
      exact (ih (fun x hx => hd x (List.mem_cons_of_mem d hx))).trans (add_le_add h₁ le_rfl)
    have hx := (div_le_div_of_nonneg_right ((min_le_right ((tp).syncBudget+(tp).syncBudget) b).trans (le_of_not_gt h))
      (by norm_num : (0:ℝ) ≤ 2)).trans (price_lower dep la c hk (hd d List.mem_cons_self).le)
    exact le_add_right (ENNReal.ofReal_le_ofReal
      (le_min hc (pathRadius_le dep la c hk p r hr _ hx)))

include hk in
private theorem rebate_paid {ds : List ℝ} (hd : ∀ d ∈ ds, 0 < d) :
    rebate dep la c kn r p ≤ pathPaid dep la c kn r ds p := by
  by_cases hr : dep.host r = dep.sender
  · rw [rebate,ite_eq_left hr]
    exact zero_le
  exact (rebate_le_pathRadius dep la c hk p r hr).trans (pathRadius_paid dep la c hk p r hr hd)

private theorem tail_integral {ds : List ℝ} (hd : ∀ d ∈ ds, 0 < d) (pairs : ℕ) :
    let f := fun ω => paid cfg tp r (fun d => baseTail dep r d ω 0) ds
    let y := charges cfg tp r (fun d => forcedMuteProbUpper Real.pi d pairs) ds
    0 ≤ y ∧ Measurable f ∧ (∫⁻ ω, f ω ∂μ) ≤ ENNReal.ofReal y := by
  induction ds with
  | nil =>
    simp only [paid,charges]
    exact ⟨le_rfl,measurable_const,by rw [lintegral_zero]; exact zero_le⟩
  | cons d ds ih =>
    obtain ⟨hn,hm,hi⟩ := ih (fun x hx => hd x (List.mem_cons_of_mem d hx))
    have hq : 0 ≤ increment cfg tp r d ds := le_max_left ..
    have ht : Measurable fun ω => baseTail dep r d ω 0 := by
      have h : Measurable fun ω : U => baseRtt (extractHyper ω.1) dep.sender (dep.host r) :=
        (measurable_baseRtt_hyper dep.sender (dep.host r)).comp measurable_fst
      exact Measurable.ite (measurableSet_lt measurable_const h) measurable_const measurable_const
    have hg := ht.const_mul (ENNReal.ofReal (increment cfg tp r d ds))
    have hz := mul_nonneg hq (rttTail_nonneg d pairs)
    simp only [paid,charges]
    refine ⟨add_nonneg hz hn,hg.add hm,?_⟩
    change _ ≤ ENNReal.ofReal (increment cfg tp r d ds * forcedMuteProbUpper Real.pi d pairs +
      charges cfg tp r (fun d => forcedMuteProbUpper Real.pi d pairs) ds)
    rw [lintegral_add_left hg,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_add hz hn,ENNReal.ofReal_mul hq]
    refine add_le_add ?_ hi
    by_cases hr : dep.host r = dep.sender
    · have h₀ : increment cfg tp r d ds = 0 := by
        rw [increment,initial_local dep la c r hr,initial_local dep la c r hr]
        exact max_eq_left (sub_self (0 : ℝ)).le
      rw [h₀,ENNReal.ofReal_zero,zero_mul,zero_mul]
    exact mul_le_mul_right (baseTail_integral dep r hr (hd d List.mem_cons_self) pairs) _

omit [DecidableEq H] pop support in
/-- Subtract a lower bound on the mean saving only after checking
that the path can pay it pointwise. -/
private theorem deduct_integral {f g : U → ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x)
    (hf : (∫⁻ ω, f ω ∂μ) ≤ ENNReal.ofReal x) (hg : ENNReal.ofReal y ≤ ∫⁻ ω, g ω ∂μ)
    (hm : Measurable g) (h : ∀ ω, g ω ≤ f ω) :
    0 ≤ x - y ∧ (∫⁻ ω, f ω - g ω ∂μ) ≤ ENNReal.ofReal (x - y) := by
  have he := hg.trans ((lintegral_mono h).trans hf)
  refine ⟨sub_nonneg.mpr ((ENNReal.ofReal_le_ofReal_iff hx).mp he),?_⟩
  by_cases hy : 0 ≤ y
  · rw [ENNReal.ofReal_sub _ hy]
    refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ((add_le_add le_rfl hg).trans ?_)
    rw [← lintegral_add_right _ hm]
    simp only [tsub_add_cancel_of_le (h _)]
    exact hf
  exact (lintegral_mono fun _ => tsub_le_self).trans
    (hf.trans (ENNReal.ofReal_le_ofReal (by linarith only [hy])))

include hk in
private theorem pathPaid_rate {ds : List ℝ} (hd : ∀ d ∈ ds, 0 < d) (pairs : ℕ) :
    Charge dep (fun ω _ => pathPaid dep la c kn r ds ω - rebate dep la c kn r ω)
      (pathEnergy cfg tp r Real.pi pairs ds) := by
  obtain ⟨hn,hm,hi⟩ := tail_integral dep la c (kn := kn) r hd pairs
  have h₀ := initial_nonneg dep la c (kn := kn) r ds
  have hf : (∫⁻ ω, pathPaid dep la c kn r ds ω ∂μ) ≤ ENNReal.ofReal (initialEnergy cfg tp r ds +
      charges cfg tp r (fun d => forcedMuteProbUpper Real.pi d pairs) ds) := by
    unfold pathPaid
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      ENNReal.ofReal_add h₀ hn]
    exact add_le_add le_rfl hi
  have hg := rebate_measurable dep la c (kn := kn) r
  obtain ⟨hn',hi'⟩ := deduct_integral (add_nonneg h₀ hn) hf
    (propagationSaving_le dep la c hk r pairs ds hd) hg (fun ω => rebate_paid dep la c hk ω r hd)
  refine ⟨hn',fun _ => (hm.const_add _).sub hg,?_⟩
  exact (longRun_accruedFrames_const_le dep (Z := fun ω =>
    pathPaid dep la c kn r ds ω - rebate dep la c kn r ω)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi')).trans hi'

include hk in
private theorem increment_rate {reserve d : ℝ} (ds : List ℝ)
    (hf : Fits tp (min d reserve)) (pairs : ℕ) :
    Charge dep (fun ω n => ENNReal.ofReal (increment cfg tp r d ds) *
      clockFailure dep la c kn r reserve d ω n)
      (increment cfg tp r d ds * clockRisk tp (min d reserve) Real.pi pairs) := by
  by_cases hr : dep.host r = dep.sender
  · have hz : increment cfg tp r d ds = 0 := by
      rw [increment,initial_local dep la c r hr,initial_local dep la c r hr]
      exact max_eq_left (sub_self (0 : ℝ)).le
    simp only [hz,ENNReal.ofReal_zero,zero_mul]
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  have hm : Measurable fun ω => prefixEnd dep la c kn ω r :=
    ((unifiedWorld_measurableWorld dep).handed 0).add_const _
  have h := (badClock_rate dep la c hk r hr hf.nonneg pairs).add (prefix_free dep hm)
  rw [add_zero] at h
  exact h.scale (show 0 ≤ increment cfg tp r d ds from le_max_left ..)

variable (kn) in
private def knownPaid (reserve : ℝ) (ds : List ℝ) (pairs : ℕ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  min (pathPaid dep la c kn r ds ω - rebate dep la c kn r ω)
    (ENNReal.ofReal (directionalRadius dep la c kn r pairs ds ω ^ 2)) +
    clockPaid dep la c kn r reserve ds ω n

include hk in
private theorem known_rate {reserve : ℝ} {ds : List ℝ}
    (hf : FitsAll tp reserve ds) (pairs : ℕ) :
    Charge dep (knownPaid dep la c kn r reserve ds pairs) (knownEnergy cfg tp r Real.pi reserve pairs ds) := by
  have hd := Charge.of_sq (directional_bound dep la c hk r pairs ds)
    (fun _ => directional_measurable dep la c r pairs ds)
  have h₀ : 0 ≤ directionalEnergy cfg tp r Real.pi pairs ds := by
    unfold directionalEnergy
    split
    · exact le_rfl
    · exact mul_self_nonneg _
  rw [Real.sq_sqrt h₀] at hd
  refine ((pathPaid_rate dep la c hk r (fun d h => (hf d h).1) pairs).min hd).add
    (g := clockPaid dep la c kn r reserve ds)
    (y := charges cfg tp r (fun d => clockRisk tp (min d reserve) Real.pi pairs) ds) ?_
  clear hd h₀
  unfold clockPaid
  induction ds with
  | nil =>
    simp only [paid,charges]
    change Charge dep (fun _ _ => 0) 0
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  | cons d ds ih =>
    have hb := (hf d List.mem_cons_self).2.2
    exact (increment_rate dep la c hk r ds hb pairs).add (ih (fun x hx => hf x (List.mem_cons_of_mem d hx)))

omit pop support in
private theorem pay_step {x a b v w p₀ g k : ℝ≥0∞}
    (h : x ≤ b + v + w) (hb : b ≤ a + p₀) (hf : 1 ≤ g + k) :
    x ≤ a + (p₀ * g + v) + (p₀ * k + w) := by
  have hp : p₀ ≤ p₀ * g + p₀ * k := by
    rw [← mul_add]
    exact le_mul_of_one_le_right zero_le hf
  refine h.trans ((add_le_add (add_le_add (hb.trans (add_le_add le_rfl hp)) le_rfl) le_rfl).trans_eq ?_)
  ac_rfl

include hk in
/-- Either path estimate covers the first radius and can pay a failed
deadline out of the same two failure events. A deadline below the base
round trip must already be covered by the path estimate alone. -/
private theorem rawWidth_billed [Fintype H] {reserve : ℝ} {ds : List ℝ}
    (hf : FitsAll tp reserve ds) (n : ℕ) (bill : List ℝ → ℝ≥0∞)
    (first : ∀ xs, ENNReal.ofReal (initialEnergy cfg tp r xs) ≤ bill xs)
    (next : ∀ d xs, bill xs ≤ bill (d::xs) + ENNReal.ofReal (increment cfg tp r d xs))
    (shorter : ∀ d xs, d::xs <:+ ds → d < baseRtt (extractHyper p.1) dep.sender (dep.host r) →
      bill xs ≤ bill (d::xs)) :
    ENNReal.ofReal ((E * rawWidth dep la c kn p r n)^2) ≤
      bill ds + clockPaid dep la c kn r reserve ds p n + remainingPaid dep la c kn r reserve ds p n := by
  obtain ⟨hn,hc⟩ := rawWidth_mem dep la c hk p r n
  have h (x : ℝ) (hx : rawWidth dep la c kn p r n ≤ radius cfg tp r x) :
      (E * rawWidth dep la c kn p r n)^2 ≤ energy cfg tp r x := by
    rw [energy_eq]
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hn)
      (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le) 2
  have hl := h _ hc
  unfold clockPaid remainingPaid
  by_cases hr : dep.host r = dep.sender
  · refine le_add_right (le_add_right ((ENNReal.ofReal_le_ofReal ?_).trans (first ds)))
    rw [initial_local dep la c r hr]
    exact hl.trans_eq (initial_local dep la c r hr [])
  induction ds with
  | nil => exact le_add_right (le_add_right ((ENNReal.ofReal_le_ofReal hl).trans (first [])))
  | cons d ds ih =>
    obtain ⟨_,hd,hb⟩ := hf d List.mem_cons_self
    by_cases hs : TooSlow dep la c kn p r (exchangePrice tp d) n
    · have prev := ih (fun x hx => hf x (List.mem_cons_of_mem d hx))
        (fun x xs hx => shorter x xs (hx.trans (List.suffix_cons d ds)))
      rw [paid,paid]
      by_cases ht : d < baseRtt (extractHyper p.1) dep.sender (dep.host r)
      · exact prev.trans (add_le_add (add_le_add (shorter d ds ⟨[],rfl⟩ ht)
          (le_add_left le_rfl)) (le_add_left le_rfl))
      have hp := failure_paid dep la c hk p r hr hd hb hs
      rw [baseTail,ite_eq_right ht,add_zero] at hp
      exact pay_step prev (next d ds) hp
    refine le_add_right (le_add_right ((ENNReal.ofReal_le_ofReal ?_).trans (first (d::ds))))
    exact le_min hl (h _ (rawWidth_of_probes dep la c hk p r n
      (price_nonnegative dep la c hk hd.nonneg) hs))

include hk in
private theorem rawWidth_paid [Fintype H] {reserve : ℝ} {ds : List ℝ} (hf : FitsAll tp reserve ds)
    (n : ℕ) :
    ENNReal.ofReal ((E * rawWidth dep la c kn p r n)^2) ≤
      pathPaid dep la c kn r ds p + clockPaid dep la c kn r reserve ds p n +
        remainingPaid dep la c kn r reserve ds p n := by
  refine rawWidth_billed dep la c hk p r hf n (fun xs => pathPaid dep la c kn r xs p)
    (fun _ => le_add_right le_rfl) ?_ ?_
  · intro d xs
    unfold pathPaid
    rw [paid,add_right_comm _ _ (ENNReal.ofReal (increment cfg tp r d xs))]
    exact add_le_add (next_le_first_add_increment dep la c (kn := kn) r d xs) (le_add_left le_rfl)
  · intro d xs _ ht
    unfold pathPaid
    rw [paid,baseTail,ite_eq_left ht,mul_one,← add_assoc]
    exact add_le_add (next_le_first_add_increment dep la c (kn := kn) r d xs) le_rfl

omit pop support in
private theorem first_radius_le {prev b β : ℝ} {pairs : ℕ} {xs : List ℝ}
    (hb : prev ≤ b) (hi : interceptFrom cfg tp r pairs prev xs ≤ β) :
    ENNReal.ofReal (initialEnergy cfg tp r xs) ≤ ENNReal.ofReal ((β + gridSlope pairs * b)^2) := by
  have he : Real.sqrt (initialEnergy cfg tp r xs) - gridSlope pairs * prev ≤ β := by
    apply le_trans _ hi
    cases xs with
    | nil => exact le_rfl
    | cons => exact le_max_left ..
  have h := (sub_le_iff_le_add.mp he).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hb ((by norm_num : (0:ℝ) ≤ 1/2).trans (gridSlope_half pairs))))
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mp h).2

omit pop support in
private theorem tail_intercept_le {d : ℝ} {xs ds : List ℝ} (hs : d::xs <:+ ds) (pairs : ℕ) :
    interceptFrom cfg tp r pairs d xs ≤ gridIntercept cfg tp r pairs ds := by
  refine le_trans ?_ (show interceptFrom cfg tp r pairs 0 ds ≤ _ from le_max_right ..)
  obtain ⟨ys,rfl⟩ := hs
  suffices ∀ prev, interceptFrom cfg tp r pairs d xs ≤
      interceptFrom cfg tp r pairs prev (ys ++ d :: xs) from this 0
  induction ys with
  | nil => exact fun _ => le_max_right ..
  | cons y ys ih => exact fun _ => (ih y).trans (le_max_right ..)

include hk in
private theorem rawWidth_grid [Fintype H] {reserve : ℝ} {ds : List ℝ}
    (hf : FitsAll tp reserve ds) (pairs n : ℕ) :
    ENNReal.ofReal ((E * rawWidth dep la c kn p r n)^2) ≤
      ENNReal.ofReal ((gridIntercept cfg tp r pairs ds + gridSlope pairs *
        baseRtt (extractHyper p.1) dep.sender (dep.host r))^2) +
        clockPaid dep la c kn r reserve ds p n + remainingPaid dep la c kn r reserve ds p n := by
  let b := baseRtt (extractHyper p.1) dep.sender (dep.host r)
  let z := ENNReal.ofReal ((gridIntercept cfg tp r pairs ds + gridSlope pairs * b)^2)
  let bill := fun xs => max z (ENNReal.ofReal (initialEnergy cfg tp r xs))
  have he : bill ds = z := max_eq_left (first_radius_le dep la c r
    (show 0 ≤ b from PathSample.baseRtt_nonneg ..)
    (show interceptFrom cfg tp r pairs 0 ds ≤ gridIntercept cfg tp r pairs ds from le_max_right ..))
  refine le_trans (rawWidth_billed dep la c hk p r hf n bill (fun _ => le_max_right ..) ?_ ?_)
    (by rw [he])
  · intro d xs
    exact max_le (le_add_right (le_max_left ..)) ((next_le_first_add_increment dep la c (kn := kn) r d xs).trans
      (add_le_add (le_max_right ..) le_rfl))
  · intro d xs hs hd
    exact max_le (le_max_left ..) ((first_radius_le dep la c r hd.le
      (tail_intercept_le dep la c r hs pairs)).trans (le_max_left ..))

include hk in
private theorem width_paid_layered [Fintype H] {reserve : ℝ} {ds : List ℝ}
    (hg : dep.host r ≠ dep.sender →
      baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp)
    (hf : FitsAll tp reserve ds) (n : ℕ) :
    ENNReal.ofReal ((E * width dep la c kn p r n)^2) ≤
      pathPaid dep la c kn r ds p - rebate dep la c kn r p +
        clockPaid dep la c kn r reserve ds p n + remainingPaid dep la c kn r reserve ds p n := by
  have hd : ∀ d ∈ ds, 0 < d := fun d h => (hf d h).1
  have hp := rebate_paid dep la c hk p r hd
  have hn : rebate dep la c kn r p ≠ ⊤ := by
    unfold rebate
    split
    · exact ENNReal.zero_ne_top
    exact ENNReal.ofReal_ne_top
  refine ENNReal.le_of_add_le_add_right hn ?_
  rw [add_right_comm,add_right_comm (_ - _) _ (rebate dep la c kn r p),tsub_add_cancel_of_le hp]
  have hu := rawWidth_paid dep la c hk p r hf n
  by_cases hr : dep.host r = dep.sender
  · rw [rebate,ite_eq_left hr,add_zero]
    exact le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (mul_nonneg (Real.exp_pos _).le (width_mem dep la c hk p r n).1)
      (mul_le_mul_of_nonneg_left (width_le_raw dep la c hk p r n) (Real.exp_pos _).le) 2)) hu
  have hw : width dep la c kn p r n ≤
      max 0 (rawWidth dep la c kn p r n - propagationCredit dep p (dep.host r)) := min_le_left ..
  refine le_trans (add_le_add (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le (width_mem dep la c hk p r n).1)
    (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le) 2)) le_rfl) ?_
  rcases le_total (pathRadius dep la c kn r p) (rawWidth dep la c kn p r n) with hw | hw
  · exact (rebate_le_difference dep la c hk p r hr (hg hr) le_rfl hw).trans hu
  exact (rebate_le_difference dep la c hk p r hr (hg hr) hw le_rfl).trans
    (le_add_right (le_add_right (pathRadius_paid dep la c hk p r hr hd)))

omit pop support in
private theorem deduct_common {x z q : ℝ} {v : ℝ≥0∞} (hz : 0 ≤ z) (hq : 0 ≤ q)
    (h : ENNReal.ofReal (x^2) ≤ ENNReal.ofReal ((q+z)^2) + v) :
    ENNReal.ofReal ((max 0 (x-z))^2) ≤ ENNReal.ofReal (q^2) + v := by
  rcases le_total x (q+z) with hx | hx
  · exact le_add_right (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (le_max_left ..) (max_le hq (sub_le_iff_le_add.mpr hx)) 2))
  rw [max_eq_right (hq.trans (le_sub_iff_add_le.mpr hx))]
  have hs : (x-z)^2 + (q+z)^2 ≤ x^2 + q^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hx hz]
  refine ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := (q+z)^2)) ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal hs).trans ((ENNReal.ofReal_add_le ..).trans
    ((add_le_add h le_rfl).trans_eq ?_))
  ac_rfl

include hk in
private theorem width_paid [Fintype H] {reserve : ℝ} {ds : List ℝ}
    (hg : dep.host r ≠ dep.sender →
      baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp)
    (hf : FitsAll tp reserve ds) (pairs n : ℕ) :
    ENNReal.ofReal ((E * width dep la c kn p r n)^2) ≤
      knownPaid dep la c kn r reserve ds pairs p n + remainingPaid dep la c kn r reserve ds p n := by
  rw [knownPaid,← min_add_add_right,← min_add_add_right]
  refine le_min (width_paid_layered dep la c hk p r hg hf n) ?_
  obtain ⟨hn,hc⟩ := width_mem dep la c hk p r n
  by_cases hr : dep.host r = dep.sender
  · rw [radius, ite_eq_left (show (cfg).host r = (cfg).sender from hr)] at hc
    change width dep la c kn p r n ≤ 0 at hc
    rw [le_antisymm hc hn,mul_zero,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero]
    exact zero_le
  have h := rawWidth_grid dep la c hk p r hf pairs n
  rw [← directional_eq dep la c p r hr (hg hr) pairs ds, add_assoc] at h
  rw [add_assoc]
  refine le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le hn) ?_ 2)) (deduct_common
      (mul_nonneg (Real.exp_pos _).le (propagationCredit_nonneg ..))
      (directional_nonneg dep la c hk p r pairs ds) h)
  rw [← mul_sub, ← mul_zero E, ← mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (min_le_left ..) (Real.exp_pos _).le

omit support in
include hk in
private theorem pathRadius_grid (hr : dep.host r ≠ dep.sender)
    (hg : baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp)
    (pairs : ℕ) (ds : List ℝ) :
    E * max 0 (pathRadius dep la c kn r p - propagationCredit dep p (dep.host r)) ≤
      directionalRadius dep la c kn r pairs ds p := by
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero,mul_sub]
  refine max_le (directional_nonneg dep la c hk p r pairs ds) (sub_le_iff_le_add.mpr ?_)
  rw [directional_eq dep la c p r hr hg, pathRadius, mul_add]
  refine add_le_add (gridIntercept_floor dep la c r pairs ds) ?_
  let b := baseRtt (extractHyper p.1) dep.sender (dep.host r)
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (min_le_right _ b) (by norm_num : (0:ℝ) ≤ 2))
    (Real.exp_pos _).le) ?_
  refine le_trans (le_of_eq (show E * (b/2) = E/2 * b by ring)) ?_
  exact mul_le_mul_of_nonneg_right (gridSlope_ge pairs) (PathSample.baseRtt_nonneg ..)

section Pool
variable (kn)

/-- One upper bound per speaker, calculated at the first crossing. -/
def receiverEnergy (ω : U) (n : ℕ) : ℝ :=
  (E * ProbeBand.directedWidth dep la c kn ω r n)^2

def pathCredit (ω : U) : ℝ :=
  coveredPath cfg tp r (ProbeBand.oneWay ω dep.sender (dep.host r))
    (ProbeBand.oneWay ω (dep.host r) dep.sender)

/-- Deduct the part already covered by the path term on this draw.
A missing cover incurs no residual even if every probe failed. -/
def receiverExcess (ω : U) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (uncoveredEnergy (receiverEnergy dep la c kn r ω n) (pathCredit dep la c kn r ω))

/-- Second cap for the whole frame. Only path credit from speakers
playing that frame is used, with no transfer to other frames. -/
def jointExcess (ω : U) (n : ℕ) : ℝ≥0∞ :=
  let live := active dep la c kn ω n
  ENNReal.ofReal (sharedExcess R live.card (∑ j ∈ live, receiverEnergy dep la c kn j ω n)
    (∑ j ∈ live, pathCredit dep la c kn j ω))

/-- With fewer than two listeners the residual vanishes, even if
all probes timed out and a lone speaker still played the frame. -/
theorem jointExcess_eq_zero (ω : U) (n : ℕ) (h : (active dep la c kn ω n).card < 2) :
    jointExcess dep la c kn ω n = 0 := by
  have hp (j : Fin R) : 0 ≤ pathCredit dep la c kn j ω := by
    unfold pathCredit coveredPath
    split
    · exact le_rfl
    · exact mul_self_nonneg _
  simp only [jointExcess,sharedExcess,syncShare,ite_eq_left h,uncoveredEnergy]
  change ENNReal.ofReal (max 0 (0 * _ - ∑ j ∈ active dep la c kn ω n, pathCredit dep la c kn j ω)) = 0
  rw [zero_mul, max_eq_left (sub_nonpos.mpr (sum_nonneg fun j _ => hp j)), ENNReal.ofReal_zero]

theorem jointExcess_le (ω : U) (n : ℕ) :
    jointExcess dep la c kn ω n ≤ ∑ j, receiverExcess dep la c kn j ω n := by
  let live := active dep la c kn ω n
  let V := fun j => receiverEnergy dep la c kn j ω n
  let P := fun j => pathCredit dep la c kn j ω
  change ENNReal.ofReal (max 0 (syncShare R live.card * ∑ j ∈ live, V j - ∑ j ∈ live, P j)) ≤ _
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le]
  have hv : 0 ≤ ∑ j ∈ live, V j := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (ENNReal.ofReal_le_ofReal (sub_le_sub_right
    (mul_le_of_le_one_left hv (syncShare_mem live).2) _)) ?_
  rw [← sum_sub_distrib]
  refine (ofReal_sum_le _ _).trans ((sum_le_sum fun j _ => ?_).trans
    (sum_le_univ_sum_of_nonneg (f := fun j => receiverExcess dep la c kn j ω n) (fun _ => zero_le)))
  exact ENNReal.ofReal_le_ofReal (le_max_right ..)

end Pool

include hk in
private theorem coveredPath_paid {reserve : ℝ} {ds : List ℝ}
    (hg : dep.host r ≠ dep.sender →
      baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp)
    (hf : FitsAll tp reserve ds) (pairs n : ℕ) :
    ENNReal.ofReal (coveredPath cfg tp r (ProbeBand.oneWay p dep.sender (dep.host r))
      (ProbeBand.oneWay p (dep.host r) dep.sender)) ≤ knownPaid dep la c kn r reserve ds pairs p n := by
  by_cases hr : dep.host r = dep.sender
  · rw [coveredPath, ite_eq_left (show (cfg).host r = (cfg).sender from hr)]
    exact (ENNReal.ofReal_zero.le).trans zero_le
  have hd : ∀ d ∈ ds, 0 < d := fun d h => (hf d h).1
  have hp := (rebate_le_difference dep la c hk p r hr (hg hr)
    (le_refl (pathRadius dep la c kn r p)) le_rfl).trans (pathRadius_paid dep la c hk p r hr hd)
  have hn : rebate dep la c kn r p ≠ ⊤ := by
    rw [rebate,ite_eq_right hr]
    exact ENNReal.ofReal_ne_top
  rw [coveredPath, ite_eq_right (show (cfg).host r ≠ (cfg).sender from hr)]
  let f := ProbeBand.oneWay p dep.sender (dep.host r)
  let b := ProbeBand.oneWay p (dep.host r) dep.sender
  let x := max 0 (radius cfg tp r 0 + min ((tp).syncBudget+(tp).syncBudget) (f+b) / (1+1) -
    ProbeBand.travel (min f b))
  change ENNReal.ofReal (ProbeBand.energy x x) ≤ _
  rw [ProbeBand.energy, maxClockLogRateK_eq]
  change ENNReal.ofReal ((E * max x x) * (E * max x x)) ≤ _
  rw [max_self, ← sq]
  unfold x f b
  rw [ProbeBand.oneWay_add, ProbeBand.min_travel, one_add_one_eq_two]
  refine le_add_right (le_min (ENNReal.le_of_add_le_add_right hn ?_)
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (mul_nonneg (Real.exp_pos _).le (le_max_left ..)) (pathRadius_grid dep la c hk p r hr (hg hr) pairs ds) 2)))
  rw [tsub_add_cancel_of_le (rebate_paid dep la c hk p r hd)]
  exact hp

include hk in
/-- The receiver timestamps bound the same error even if all sender
deadlines are missed. Only excess over the paid path can remain. -/
private theorem width_paid_receiver {reserve : ℝ} {ds : List ℝ}
    (hg : dep.host r ≠ dep.sender →
      baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp)
    (hf : FitsAll tp reserve ds) (pairs n : ℕ) :
    ENNReal.ofReal ((E * width dep la c kn p r n)^2) ≤
      knownPaid dep la c kn r reserve ds pairs p n + receiverExcess dep la c kn r p n := by
  have hw : width dep la c kn p r n ≤ ProbeBand.directedWidth dep la c kn p r n := min_le_right ..
  refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le (width_mem dep la c hk p r n).1)
    (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le) 2)).trans ?_
  refine le_trans ?_ (add_le_add (coveredPath_paid dep la c hk p r hg hf pairs n) le_rfl)
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_max_right _ _))).trans
    (ENNReal.ofReal_add_le ..)

include hk in
private theorem shared_paid {reserve : Fin R → ℝ} {ds : Fin R → List ℝ}
    (hf : ∀ j, FitsAll tp (reserve j) (ds j)) (pairs n : ℕ) :
    ∑ j, ENNReal.ofReal ((E * sharedWidth dep la c kn p j n)^2) ≤
      (∑ j, knownPaid dep la c kn j (reserve j) (ds j) pairs p n) +
        jointExcess dep la c kn p n := by
  let live := active dep la c kn p n
  let V := fun j => receiverEnergy dep la c kn j p n
  let P := fun j => pathCredit dep la c kn j p
  have hP : ENNReal.ofReal (∑ j ∈ live, P j) ≤ ∑ j, knownPaid dep la c kn j (reserve j) (ds j) pairs p n := by
    refine (ofReal_sum_le _ _).trans ((sum_le_sum fun j hj => ?_).trans
      (sum_le_univ_sum_of_nonneg (fun _ => zero_le)))
    refine coveredPath_paid dep la c hk p j (fun hr => le_of_not_gt fun h => ?_) (hf j) pairs n
    exact inactive_of_excluded dep la c kn p j hr h n hj
  let Q := fun j => (E * sharedWidth dep la c kn p j n)^2
  have h₀ : ∑ j, Q j = ∑ j ∈ live, Q j := by
    refine (sum_subset (subset_univ live) fun j _ hj => ?_).symm
    have hn : ¬ PlaysFrame ((S).plays (W) la j) n := fun h => hj ((mem_listeners ..).mpr h)
    unfold Q sharedWidth
    rw [uncovered_width dep la c p j hn,mul_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  have hq : ∑ j ∈ live, Q j ≤ syncShare R live.card * ∑ j ∈ live, V j := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    unfold Q sharedWidth factor
    rw [mul_left_comm E, mul_pow, Real.sq_sqrt (syncShare_mem live).1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (Real.exp_pos _).le (width_mem dep la c hk p j n).1)
      (mul_le_mul_of_nonneg_left (min_le_right ..) (Real.exp_pos _).le) 2) (syncShare_mem live).1
  rw [← ENNReal.ofReal_sum_of_nonneg (f := Q) (fun _ _ => sq_nonneg _), h₀]
  refine le_trans (ENNReal.ofReal_le_ofReal hq) (le_trans ?_ (add_le_add hP le_rfl))
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_max_right ..))).trans
    (ENNReal.ofReal_add_le ..)

/-- Normalize a total across speakers after combining costs on each
frame. Integrate over the joint law before taking the limit superior. -/
def totalRate (g : U → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, (world ω).accruedFrames (fun n => (R : ℝ≥0∞)⁻¹ * g ω n) T ∂μ

theorem totalRate_mono {g h : U → ℕ → ℝ≥0∞}
    (hle : ∀ ω n, g ω n ≤ h ω n) : totalRate dep g ≤ totalRate dep h := by
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun ω => (world ω).accruedFrames_mono (fun n => ?_) T
  exact mul_le_mul_of_nonneg_left (hle ω n) zero_le

def frameRate (g : Fin R → U → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  totalRate dep fun ω n => ∑ j, g j ω n

theorem frameRate_mono {g h : Fin R → U → ℕ → ℝ≥0∞}
    (hle : ∀ j ω n, g j ω n ≤ h j ω n) : frameRate dep g ≤ frameRate dep h :=
  totalRate_mono dep fun ω n => sum_le_sum fun j _ => hle j ω n

section Admission

variable (kn) in
/-- A capture frame for which the sender's probe history may fail
to support admission. The first `start` blocks are charged in full. -/
def admissionFault (start : ℕ) (δ : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if dep.host r ≠ dep.sender ∧ (n < start * dep.devBlockSize none ∨
      TooSlow dep la c kn ω r (exchangePrice tp δ) n) then 1 else 0

variable (kn) in
private def admissionPrefix (start : ℕ) (ω : U) :=
  max (prefixEnd dep la c kn ω r) ((world ω).source.capture (start * dep.devBlockSize none))

variable (kn) in
private def admissionClock (start : ℕ) (δ : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else
    badClock dep la c kn r δ ω n +
      if (world ω).source.capture n ≤ admissionPrefix dep la c kn r start ω then 1 else 0

include hk in
private theorem admissionClock_rate (start : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (pairs : ℕ) :
    Charge dep (admissionClock dep la c kn r start δ)
      (if (cfg).host r = (cfg).sender then 0 else clockRisk tp δ Real.pi pairs) := by
  change Charge dep _ (if dep.host r = dep.sender then 0 else _)
  unfold admissionClock
  by_cases hr : dep.host r = dep.sender
  · simp only [hr,↓reduceIte]
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  have hw := unifiedWorld_measurableWorld dep
  have hm : Measurable (admissionPrefix dep la c kn r start) :=
    ((hw.handed 0).add_const _).max (hw.capture _)
  simp only [hr,↓reduceIte]
  simpa only [add_zero] using
    (badClock_rate dep la c hk r hr hd pairs).add (prefix_free dep hm)

variable (kn) in
/-- Duration-weighted share of frames with a failed exchange at every
possible start of one cell. This tests packet sends and deliveries only. -/
def admissionOutage (δ : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if dep.host r ≠ dep.sender ∧ outage dep la c kn ω r δ n then 1 else 0

include hk in
private theorem admission_paid [Fintype H] (start : ℕ) {δ : ℝ} (hf : Fits tp δ) (n : ℕ) :
    admissionFault dep la c kn r start δ p n ≤ admissionClock dep la c kn r start δ p n +
      admissionOutage dep la c kn r δ p n := by
  unfold admissionFault
  split
  · next h =>
    obtain ⟨hr,h⟩ := h
    rw [admissionClock,ite_eq_right hr]
    split
    · exact le_add_right (le_add_left le_rfl)
    next he =>
      have ht := lt_of_not_ge he
      have hlate := (le_max_left ..).trans_lt ht
      have hstart := (le_max_right ..).trans_lt ht
      have hs := h.resolve_left fun h₁ => hstart.not_ge
        ((W).source.capture_strictMono.monotone h₁.le)
      by_cases hc : ProbeClockSafe dep p (dep.host r) (replyLag tp δ)
      · have ho := outage_of_slow dep la c hk p r hr hf hc hlate hs
        rw [admissionOutage,ite_eq_left ⟨hr,ho⟩]
        exact le_add_left le_rfl
      have hm : p ∈ unsafeSet dep la c kn r δ := subset_toMeasurable μ _ hc
      rw [badClock,Set.indicator_of_mem hm]
      exact le_add_right (le_add_right le_rfl)
  exact zero_le

include hk in
/-- Charge a clock failure once per remote regardless of the number of
cells. The startup prefix vanishes even for unbounded initial delays. -/
theorem admissionFault_rate [Fintype H] (hR : 0 < R) (start : ℕ) {δ : Fin R → ℝ}
    (hf : ∀ j, Fits tp (δ j)) (pairs : ℕ) :
    frameRate dep (fun j => admissionFault dep la c kn j start (δ j)) ≤
      ENNReal.ofReal (admissionRisk cfg tp δ Real.pi pairs) +
      frameRate dep (fun j => admissionOutage dep la c kn j (δ j)) := by
  have hb := Charge.mean hR (fun j => admissionClock_rate dep la c hk j start (hf j).nonneg pairs)
  refine Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
    ∑ j, admissionOutage dep la c kn j (δ j) ω n)
    (y := fun ω n => (R : ℝ≥0∞)⁻¹ * ∑ j, admissionFault dep la c kn j start (δ j) ω n) hb ?_
  intro ω n
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    admission_paid dep la c hk ω j start (hf j) n) zero_le

end Admission

variable (kn) in
def cappedTotal (g : Fin R → U → ℕ → ℝ≥0∞) (ω : U) (n : ℕ) :=
  min (∑ j, g j ω n) (jointExcess dep la c kn ω n)

variable (kn) in
theorem cappedTotal_le (g : Fin R → U → ℕ → ℝ≥0∞) :
    totalRate dep (cappedTotal dep la c kn g) ≤ frameRate dep g :=
  totalRate_mono dep fun _ _ => min_le_left ..

variable (kn) in
/-- Duration-weighted excess for packet failures. Repeated failures
in one cell never incur multiple payments at the same deadline. -/
def remainingRate (reserve : Fin R → ℝ) (ds : Fin R → List ℝ) : ℝ≥0∞ :=
  frameRate dep fun j => remainingPaid dep la c kn j (reserve j) (ds j)

variable (kn) in
def cappedPaid (reserve : Fin R → ℝ) (ds : Fin R → List ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  min (remainingPaid dep la c kn r (reserve r) (ds r) ω n) (receiverExcess dep la c kn r ω n)

omit pop support in
private theorem all_paid (ds : List ℝ) (mark : ℝ → ℝ≥0∞) (h : ∀ d, mark d ≤ 1) :
    0 ≤ charges cfg tp r (fun _ => 1) ds ∧
    paid cfg tp r mark ds ≤ ENNReal.ofReal (charges cfg tp r (fun _ => 1) ds) := by
  induction ds with
  | nil => exact ⟨le_refl (0 : ℝ),zero_le⟩
  | cons d ds ih =>
    have hd : 0 ≤ increment cfg tp r d ds := le_max_left ..
    rw [paid,charges]
    change 0 ≤ _ * (1 : ℝ) + _ ∧ _ ≤ ENNReal.ofReal (_ * (1 : ℝ) + _)
    rw [mul_one,ENNReal.ofReal_add hd ih.1]
    exact ⟨add_nonneg hd ih.1,add_le_add (mul_le_of_le_one_right zero_le (h d)) ih.2⟩

variable (kn) in
theorem remainingRate_le (hR : 0 < R) (reserve : Fin R → ℝ) (ds : Fin R → List ℝ) :
    remainingRate dep la c kn reserve ds ≤
      ENNReal.ofReal (speakerMean fun j => charges cfg tp j (fun _ => 1) (ds j)) := by
  have hd (j) := (all_paid dep la c (kn := kn) j (ds j) (fun _ => 1) (fun _ => le_rfl)).1
  have h := Charge.mean hR (fun j => Charge.const (dep := dep) (hd j))
  refine le_trans ?_ h.bound
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun ω => (world ω).accruedFrames_mono (fun n => ?_) T
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) zero_le
  refine (all_paid dep la c (kn := kn) j (ds j)
    (fun d => remainingFailure dep la c kn j (reserve j) d ω n) ?_).2
  intro d
  unfold remainingFailure
  split_ifs <;> first | exact le_rfl | exact zero_le

variable (kn) in
/-- Only the final packet term is unresolved. The receiver still uses
the same observed exchanges regardless of the proof deadlines. -/
def deadlineMoment (reserve : Fin R → ℝ) (ds : Fin R → List ℝ) (pairs : ℕ) : ℝ :=
  (speakerMean fun j => knownEnergy cfg tp j Real.pi (reserve j) pairs (ds j)) +
    (remainingRate dep la c kn reserve ds).toReal

variable (kn) in
theorem capped_le (reserve : Fin R → ℝ) (ds : Fin R → List ℝ) :
    totalRate dep (cappedTotal dep la c kn (fun j => cappedPaid dep la c kn j reserve ds)) ≤
      remainingRate dep la c kn reserve ds :=
  (cappedTotal_le dep la c kn _).trans (frameRate_mono dep fun _ _ _ => min_le_left ..)

include hk in
theorem moment_le_capped [Fintype H] (hR : 0 < R) {reserve : Fin R → ℝ}
    {ds : Fin R → List ℝ} (hf : ∀ j, FitsAll tp (reserve j) (ds j)) (pairs : ℕ) :
    (moment dep la c kn).toReal ≤
      (speakerMean fun j => knownEnergy cfg tp j Real.pi (reserve j) pairs (ds j)) +
      (totalRate dep (cappedTotal dep la c kn fun j => cappedPaid dep la c kn j reserve ds)).toReal := by
  have hb := Charge.mean hR (fun j => known_rate dep la c hk j (hf j) pairs)
  have hp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((capped_le dep la c kn reserve ds).trans (remainingRate_le dep la c kn hR reserve ds))
  have h : moment dep la c kn ≤ ENNReal.ofReal
      (speakerMean fun j => knownEnergy cfg tp j Real.pi (reserve j) pairs (ds j)) +
      totalRate dep (cappedTotal dep la c kn (fun j => cappedPaid dep la c kn j reserve ds)) := by
    refine Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
      cappedTotal dep la c kn (fun j => cappedPaid dep la c kn j reserve ds) ω n)
      (y := fun ω n => ENNReal.ofReal (risk dep la c kn ω n ^ 2)) hb ?_
    intro ω n
    have hr : 0 < (R : ℝ) := by exact_mod_cast hR
    rw [risk,ProbeBand.rms_sq,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hr,
      ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ← mul_add, cappedTotal, ← min_add_add_left]
    refine mul_le_mul_of_nonneg_left (le_min ?_ (shared_paid dep la c hk ω hf pairs n)) zero_le
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    refine le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (mul_nonneg (Real.exp_pos _).le (sharedWidth_mem dep la c hk ω j n).1)
      (mul_le_mul_of_nonneg_left (sharedWidth_mem dep la c hk ω j n).2 (Real.exp_pos _).le) 2)) ?_
    by_cases hw : width dep la c kn ω j n = 0
    · rw [hw, mul_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
      exact zero_le
    have hg : dep.host j ≠ dep.sender →
        baseRtt (extractHyper ω.1) dep.sender (dep.host j) ≤ exclusionThreshold tp :=
      fun hr => le_of_not_gt fun h => hw (width_eq_zero_of_excluded dep la c kn ω j hr h n)
    rw [cappedPaid, ← min_add_add_left]
    exact le_min (width_paid dep la c hk ω j hg (hf j) pairs n)
      (width_paid_receiver dep la c hk ω j hg (hf j) pairs n)
  have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hp⟩) h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hp,ENNReal.toReal_ofReal hb.nonneg] at hm
  exact hm

include hk in
/-- The full-prior clock term in the playback bound, using the first
successful deadline in each frame window. The inequalities hold for
any finite list, including an empty list or a local speaker. -/
theorem moment_le_deadlines [Fintype H] (hR : 0 < R) {reserve : Fin R → ℝ}
    {ds : Fin R → List ℝ} (hf : ∀ j, FitsAll tp (reserve j) (ds j)) (pairs : ℕ) :
    (moment dep la c kn).toReal ≤ deadlineMoment dep la c kn reserve ds pairs := by
  exact (moment_le_capped dep la c hk hR hf pairs).trans (add_le_add le_rfl
    (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (remainingRate_le dep la c (kn := kn) hR reserve ds)) (capped_le dep la c kn reserve ds)))

end Deadlines

end Rates
end Unisono.Solutions.Tight.Bellman.ProbeGrid
