-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timing
public import Unisono.Solutions.Adaptive.UnifiedTightSyncLive
import Unisono.Solutions.Adaptive.UnifiedTightSyncCox
import Unisono.Solutions.Adaptive.UnifiedTightMoments
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# From probe delivery to the synchronization cost

A long stretch without a short valid reply requires delayed or lost
packets throughout the stretch, a clock discrepancy or startup. Price
the clock event once per speaker over the entire prior. Startup costs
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

private theorem rtt_eq (q : DerivedParams ℝ) (δ : ℝ) :
    roundTrip q δ = E * δ + (E * E - 1) * q.tick := by
  rw [roundTrip, ProbeBand.drift, ProbeBand.stretch, maxClockLogRateK_eq]
  change E * δ + (Real.exp (maxClockLogRate + maxClockLogRate) - 1) * q.tick = _
  rw [Real.exp_add]

private theorem price_eq (q : DerivedParams ℝ) (δ : ℝ) :
    exchangePrice q δ = roundTrip q δ / 2 + q.syncSlopeCap * q.fenceAge := by
  change roundTrip q δ / (1 + 1) + _ = _
  rw [one_add_one_eq_two]
  rfl

private theorem duration (q : DerivedParams ℝ) {t a b z δ : ℝ}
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

private theorem baseTail_rate (hr : dep.host r ≠ dep.sender) {d : ℝ} (hd : 0 < d) (pairs : ℕ) :
    Charge dep (baseTail dep r d) (forcedMuteProbUpper Real.pi d pairs) := by
  let tailSet := {θ : HyperSpace H R | d < baseRtt (extractHyper θ) dep.sender (dep.host r)}
  have hm : MeasurableSet tailSet := measurableSet_lt measurable_const (measurable_baseRtt_hyper ..)
  have hz : (∫⁻ ω, baseTail dep r d ω 0 ∂μ) ≤
      ENNReal.ofReal (forcedMuteProbUpper Real.pi d pairs) := by
    refine le_trans (le_of_eq (lintegral_unified_fst
      ((measurable_const (a := (1:ℝ≥0∞))).indicator hm))) ?_
    rw [lintegral_indicator hm,setLIntegral_one]
    exact baseRtt_gt_prob_le (Ne.symm hr) hd pairs
  refine ⟨rttTail_nonneg _ _,fun _ => ?_,?_⟩
  · exact (measurable_const (a := (1:ℝ≥0∞))).indicator (hm.preimage measurable_fst)
  exact (longRun_accruedFrames_const_le dep (Z := fun ω => baseTail dep r d ω 0)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz)).trans hz

variable (kn) in
private def knownFailure (reserve d : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  badClock dep la c kn r (min d reserve) ω n +
    (if (world ω).source.capture n ≤ prefixEnd dep la c kn ω r then 1 else 0) +
    baseTail dep r d ω n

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
    1 ≤ knownFailure dep la c kn r reserve d p n + remainingFailure dep la c kn r reserve d p n := by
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
private def knownPaid (reserve : ℝ) (ds : List ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (initialEnergy cfg tp r ds) +
    paid cfg tp r (fun d => knownFailure dep la c kn r reserve d ω n) ds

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

include hk in
private theorem increment_rate {reserve d : ℝ} (ds : List ℝ)
    (hd : 0 < d) (hf : Fits tp (min d reserve)) (pairs : ℕ) :
    Charge dep (fun ω n => ENNReal.ofReal (increment cfg tp r d ds) *
      knownFailure dep la c kn r reserve d ω n)
      (increment cfg tp r d ds * (clockRisk tp (min d reserve) Real.pi pairs +
        forcedMuteProbUpper Real.pi d pairs)) := by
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
  exact (h.add (baseTail_rate dep r hr hd pairs)).scale (show 0 ≤ increment cfg tp r d ds from le_max_left ..)

include hk in
private theorem known_rate {reserve : ℝ} {ds : List ℝ}
    (hf : FitsAll tp reserve ds) (pairs : ℕ) :
    Charge dep (knownPaid dep la c kn r reserve ds) (knownEnergy cfg tp r Real.pi reserve pairs ds) := by
  refine (Charge.const (dep := dep) (initial_nonneg dep la c r ds)).add
    (g := fun ω n => paid cfg tp r (fun d => knownFailure dep la c kn r reserve d ω n) ds)
    (y := charges cfg tp r (fun d => clockRisk tp (min d reserve) Real.pi pairs +
      forcedMuteProbUpper Real.pi d pairs) ds) ?_
  induction ds with
  | nil =>
    simp only [paid,charges]
    change Charge dep (fun _ _ => 0) 0
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  | cons d ds ih =>
    obtain ⟨hd,_,hb⟩ := hf d List.mem_cons_self
    exact (increment_rate dep la c hk r ds hd hb pairs).add (ih (fun x hx => hf x (List.mem_cons_of_mem d hx)))

omit pop support in
private theorem pay_step {x a b u v p₀ f g : ℝ≥0∞}
    (h : x ≤ b + u + v) (hb : b ≤ a + p₀) (hf : 1 ≤ f + g) :
    x ≤ a + (p₀ * f + u) + (p₀ * g + v) := by
  have hp : p₀ ≤ p₀ * f + p₀ * g := by
    rw [← mul_add]
    exact le_mul_of_one_le_right zero_le hf
  refine h.trans ((add_le_add (add_le_add (hb.trans (add_le_add le_rfl hp)) le_rfl) le_rfl).trans_eq ?_)
  ac_rfl

include hk in
private theorem width_paid [Fintype H] {reserve : ℝ} {ds : List ℝ} (hf : FitsAll tp reserve ds)
    (n : ℕ) :
    ENNReal.ofReal ((E * width dep la c kn p r n)^2) ≤
      knownPaid dep la c kn r reserve ds p n + remainingPaid dep la c kn r reserve ds p n := by
  obtain ⟨hn,hc⟩ := width_mem dep la c hk p r n
  have h (x : ℝ) (hx : width dep la c kn p r n ≤ radius cfg tp r x) :
      (E * width dep la c kn p r n)^2 ≤ energy cfg tp r x := by
    rw [energy_eq]
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hn)
      (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le) 2
  have hl := h _ hc
  unfold knownPaid remainingPaid
  by_cases hr : dep.host r = dep.sender
  · refine le_add_right (le_add_right (ENNReal.ofReal_le_ofReal ?_))
    rw [initial_local dep la c r hr]
    exact hl.trans_eq (initial_local dep la c r hr [])
  induction ds with
  | nil => exact le_add_right (le_add_right (ENNReal.ofReal_le_ofReal hl))
  | cons d ds ih =>
    obtain ⟨_,hd,hb⟩ := hf d List.mem_cons_self
    by_cases hs : TooSlow dep la c kn p r (exchangePrice tp d) n
    · rw [paid,paid]
      refine pay_step (ih (fun x hx => hf x (List.mem_cons_of_mem d hx))) ?_
        (failure_paid dep la c hk p r hr hd hb hs)
      exact (ENNReal.ofReal_le_ofReal
        (sub_le_iff_le_add'.mp (le_max_right ..))).trans (ENNReal.ofReal_add_le ..)
    exact le_add_right (le_add_right (ENNReal.ofReal_le_ofReal
      (le_min hl (h _ (width_of_probes dep la c hk p r n
        (price_nonnegative dep la c hk hd.nonneg) hs)))))

variable (kn) in
/-- Duration-weighted excess for packet failures. Repeated failures
in one cell never incur multiple payments at the same deadline. -/
def remainingRate (reserve : Fin R → ℝ) (ds : Fin R → List ℝ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, (world ω).accruedFrames
    (fun n => (R : ℝ≥0∞)⁻¹ * ∑ j, remainingPaid dep la c kn j (reserve j) (ds j) ω n) T ∂μ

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

include hk in
/-- The full-prior clock term in the playback bound, using the first
successful deadline in each frame window. The inequalities hold for
any finite list, including an empty list or a local speaker. -/
theorem moment_le_deadlines [Fintype H] (hR : 0 < R) {reserve : Fin R → ℝ}
    {ds : Fin R → List ℝ} (hf : ∀ j, FitsAll tp (reserve j) (ds j)) (pairs : ℕ) :
    (moment dep la c kn).toReal ≤ deadlineMoment dep la c kn reserve ds pairs := by
  have hb := Charge.mean hR (fun j => known_rate dep la c hk j (hf j) pairs)
  have hp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (remainingRate_le dep la c (kn := kn) hR reserve ds)
  have h : moment dep la c kn ≤ ENNReal.ofReal
      (speakerMean fun j => knownEnergy cfg tp j Real.pi (reserve j) pairs (ds j)) +
      remainingRate dep la c kn reserve ds := by
    refine Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, remainingPaid dep la c kn j (reserve j) (ds j) ω n)
      (y := fun ω n => ENNReal.ofReal (risk dep la c kn ω n ^ 2)) hb ?_
    intro ω n
    have hr : 0 < (R : ℝ) := by exact_mod_cast hR
    rw [risk,ProbeBand.rms_sq,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hr,
      ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ← mul_add,← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => width_paid dep la c hk ω j (hf j) n) zero_le
  have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hp⟩) h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hp,ENNReal.toReal_ofReal hb.nonneg] at hm
  exact hm

end Deadlines

end Rates
end Unisono.Solutions.Tight.Bellman.ProbeGrid
