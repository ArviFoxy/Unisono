-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timing
public import Unisono.Bellman.ProbePropagation
public import Unisono.Solutions.Adaptive.UnifiedTightSyncLive
import Unisono.Bellman.Forward
import Unisono.Bellman.TransitOrder
import Unisono.Solutions.Adaptive.UnifiedTightMoments
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# From probe delivery to the synchronization cost

A long stretch without a short valid reply requires delayed or lost
packets throughout the stretch once startup is over. Price shared
propagation with the base delay. Startup costs zero in the long run.
The remaining term concerns packet deliveries at the indices
actually used by the sender and peer.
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
times. An individual reply must pass the age check even though the
interval supporting the sender's minima may be longer. -/
structure Fits (q : DerivedParams ℝ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  ping : 2 < q.pingMsgs
  wait : replyLag q δ ≤ q.knobs.maxReplyLag
  rtt : roundTrip q δ ≤ 2 * q.knobs.maxLat
  age : q.tick + (roundTrip q δ + q.tick) < maxPongAge q

theorem Fits.room {q : DerivedParams ℝ} {δ : ℝ} (h : Fits q δ) :
    q.tick + (roundTrip q δ + q.tick) < probeWindow q :=
  h.age.trans_le (maxPongAge_le q)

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
    (ht : 0 < q.tick) :
    roundTrip q δ + q.tick ≤ 1 / 4 * q.knobs.syncWin := by
  linarith only [ht,hf.age,maxPongAge_eq q]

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

omit pop support in
include hk in
theorem price_nonnegative {δ : ℝ} (hd : 0 ≤ δ) : 0 ≤ exchangePrice tp δ := by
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
Only the first timer after receipt can witness the failure. Its
reply may carry a fresher timestamp. -/
def failed (δ x : ℝ) : Prop :=
  ∃ k t q, x < rs t ∧ rs t ≤ x + (tp).tick ∧
    sent dep la c kn p dep.sender (dep.host r) isPingMsg k t q ∧
    ∀ a, (W).network.deliver dep.sender (dep.host r) t q = some a →
      ∃ j b v, k < j ∧ a ≤ b ∧ rh b ≤ rh a + (tp).tick ∧
        firstReplyTimer (S) (W) la (dep.host r) k j a ∧
        sent dep la c kn p (dep.host r) dep.sender isPongMsg j b v ∧
        ∀ z, (W).network.deliver (dep.host r) dep.sender b v = some z → δ < (a-t) + (z-b)

variable (kn) in
/-- Every possible starting point with room for both timers and both
deliveries in some open probe interval encounters an actual failed exchange. -/
def outage (purpose : ProbeUse) (δ : ℝ) (n : ℕ) : Prop :=
  let now := rs ((W).source.capture n)
  ∃ l, searchLeft dep la c kn r purpose now ≤ l ∧
    l + purpose.interval tp ≤ searchRight dep la c kn r purpose now ∧
    ∀ x, l ≤ x → x + (tp).tick + (roundTrip tp δ + (tp).tick) < l + purpose.interval tp →
      failed dep la c kn p r δ x

include hk in
private theorem failed_of_no_observation [Fintype H] (hr : dep.host r ≠ dep.sender) {δ x l u : ℝ}
    (hf : Fits tp δ)
    (hstart : rs ((W).source.handed 0) < x)
    (hx : l ≤ x) (hu : x + (tp).tick + (roundTrip tp δ + (tp).tick) < u)
    (hn : ¬ ∃ y, observed dep la c kn p r y ∧ l < y.1 ∧ y.1 < u ∧
      y.2 / 2 + (tp).syncSlopeCap * (tp).fenceAge ≤ exchangePrice tp δ) :
    failed dep la c kn p r δ x := by
  obtain ⟨_,_,hu'⟩ := unifiedWorld_clock_timeAt_some dep p dep.sender x
  have h0 := ((W).clock dep.sender).strictMono.lt_iff_lt.mp (hstart.trans_eq hu'.symm)
  obtain ⟨k,i,t,he,hg,hh,ht,ht',_⟩ := exists_sender_timer_in_Ioc dep la c hk p la h0
  rw [hu'] at ht'
  have hxt : x < rs t.time := hu'.symm.trans_lt (((W).clock dep.sender).strictMono ht)
  obtain ⟨d,hoff,hsent,hforward⟩ := ping_pong_roundTrip_validPongAt dep la c hk hf.ping p la
    (dep.host r) (host_mem_algConfig_hosts dep r) hr k i t he hg hh
  refine ⟨k,t.time,_,hxt,ht',⟨i,t,d,he,hg,hh,rfl,hoff,rfl,hsent⟩,?_⟩
  intro a ha
  obtain ⟨j,i',b,d',hj,he',hg',hh',hfirst,hab,hb,htb,hoff',hsent',hreturn⟩ := hforward a ha
  refine ⟨j,b.time,_,hj,hab,hb,hfirst,⟨i',b,d',he',hg',hh',rfl,hoff',rfl,hsent'⟩,?_⟩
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
    (hd.trans (quarter tp hf htick)) (hrt.trans hf.rtt)
  have htz := hta.trans (hab.trans hbz)
  have hz' := (unifiedWorld_clock_sub_bounds dep p dep.sender htz).2.trans hd
  apply hn
  refine ⟨(_, _),⟨m,z,s,v,b.time,_,hvalid,rfl,rfl⟩,
    (hx.trans_lt hxt).trans_le (((W).clock dep.sender).strictMono.monotone htz),?_,?_⟩
  · change rs z < u
    exact lt_of_le_of_lt ((sub_le_iff_le_add'.mp hz').trans (add_le_add ht' le_rfl)) hu
  · rw [price_eq]
    exact add_le_add (div_le_div_of_nonneg_right
      ((add_le_add hcancel le_rfl).trans hrt) (by norm_num)) le_rfl

include hk in
/-- Test at any sender-clock instant with enough remaining room. A
shortage of valid pongs implies a failure at a real gated packet index. -/
theorem failed_of_no_timely [Fintype H] (hr : dep.host r ≠ dep.sender) {δ x l : ℝ}
    (hf : Fits tp δ)
    (hstart : rs ((W).source.handed 0) < x)
    (hx : l ≤ x) (hu : x + (tp).tick + (roundTrip tp δ + (tp).tick) < l + probeWindow tp)
    (hn : ¬ timely dep la c kn p r (exchangePrice tp δ) l) :
    failed dep la c kn p r δ x := by
  exact failed_of_no_observation dep la c hk p r hr hf hstart hx hu hn

variable (kn) in
/-- Restrict the startup allowance to a finite prefix even when the
initial source callback is arbitrarily late. -/
def prefixEnd : Time :=
  (W).source.handed 0 + E * max 0 (E * (E / dep.rate) + A + span tp)

private theorem after_prefix {n : ℕ} {purpose : ProbeUse} {l : ℝ}
    (hn : prefixEnd dep la c kn p r < (W).source.capture n)
    (hl : searchLeft dep la c kn r purpose (rs ((W).source.capture n)) ≤ l) :
    rs ((W).source.handed 0) < l := by
  unfold prefixEnd at hn
  have h := mul_nonneg (Real.exp_pos maxClockLogRate).le
    (le_max_left 0 (E * (E / dep.rate) + A + span tp))
  have hlower := (unifiedWorld_clock_sub_bounds dep p dep.sender
    ((le_add_of_nonneg_right h).trans hn.le)).1
  have h₁ := mul_lt_mul_of_pos_left (lt_sub_iff_add_lt'.mpr hn) (Real.exp_pos (-maxClockLogRate))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h₁
  have h₂ := ((le_max_right ..).trans_lt h₁).trans_le hlower
  have hl' := (search_contains dep la c kn r purpose _).1.trans hl
  linarith only [h₂,hl']

include hk in
theorem outage_of_slow [Fintype H] (hr : dep.host r ≠ dep.sender) {δ : ℝ} (hf : Fits tp δ) {n : ℕ}
    (hn : prefixEnd dep la c kn p r < (W).source.capture n)
    {purpose : ProbeUse} (hfew : TooSlow dep la c kn p r purpose (exchangePrice tp δ) n) :
    outage dep la c kn p r purpose δ n := by
  obtain ⟨l,hl,hu,hshort⟩ := hfew
  refine ⟨l,hl,hu,fun x hx hx' => failed_of_no_observation dep la c hk p r hr hf ?_ hx hx' hshort⟩
  exact (after_prefix dep la c p r hn hl).trans_le hx

section Rates
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure (UnifiedSpace H R))
local notation "world" => unifiedWorld dep

/-- A finite random startup time need not have a finite mean. Truncate
the cost at the length of the scored horizon before averaging. -/
theorem prefix_free {stop : U → Time} (hm : Measurable stop) :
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
def startup (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if (world ω).source.capture n ≤ prefixEnd dep la c kn ω r then 1 else 0

variable (kn) in
theorem startup_rate : Charge dep (startup dep la c kn r) 0 :=
  prefix_free dep (stop := fun ω => prefixEnd dep la c kn ω r)
    (((unifiedWorld_measurableWorld dep).handed 0).add_const _)

omit pop support in
private theorem mean_zero : speakerMean (fun _ : Fin R => (0 : ℝ)) = 0 := by
  rw [speakerMean,foldl_sum_finRange]
  change (∑ _j : Fin R, (0 : ℝ)) / (R : ℝ) = 0
  rw [sum_const_zero,zero_div]

omit pop support in
theorem energy_eq (q : DerivedParams ℝ) (a : ℝ) :
    energy cfg q r a = (E * radius cfg q r a)^2 := by
  rw [energy,maxClockLogRateK_eq,sq]
  rfl

omit pop support in
theorem premium_eq (q : DerivedParams ℝ) (δ : ℝ) :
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
  ENNReal.ofReal (premium cfg tp r δ) * startup dep la c kn r ω n

variable (kn) in
private theorem background_rate (δ : ℝ) : Charge dep (background dep la c kn r δ) 0 := by
  have h := (startup_rate dep la c kn r).scale
    (show 0 ≤ premium cfg tp r δ from le_max_left ..)
  rw [mul_zero] at h
  exact h

variable (kn) in
def packetCost (δ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if outage dep la c kn p r .timing δ n then ENNReal.ofReal (premium cfg tp r δ) else 0

variable (kn) in
/-- Full-prior excess from failed exchanges. It counts a speaker at
most once per captured frame, even if many probe intervals fail. -/
def packetRate (δ : Fin R → ℝ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, (world ω).accruedFrames
    (fun n => (R : ℝ≥0∞)⁻¹ * ∑ j, packetCost dep la c kn ω j (δ j) n) T ∂μ

include hk in
private theorem premium_paid [Fintype H] {δ : ℝ} (hf : Fits tp δ) (n : ℕ)
    (h : TooSlow dep la c kn p r .timing (exchangePrice tp δ) n) :
    ENNReal.ofReal (premium cfg tp r δ) ≤
      background dep la c kn r δ p n + packetCost dep la c kn p r δ n := by
  by_cases hr : dep.host r = dep.sender
  · rw [premium_local dep la c r hr, ENNReal.ofReal_zero]
    exact zero_le
  by_cases hn : (W).source.capture n ≤ prefixEnd dep la c kn p r
  · refine le_add_right ?_
    rw [background,startup,ite_eq_left hn,mul_one]
  exact le_add_left (le_of_eq (ite_eq_left
    (outage_of_slow dep la c hk p r hr hf (lt_of_not_ge hn) h)).symm)

include hk in
/-- Once the finite startup prefix is averaged away, only packet failures
can contribute to the excess over the cost of a timely exchange. -/
theorem shortfall_le_delivery [Fintype H] (hR : 0 < R) {δ : Fin R → ℝ}
    (hf : ∀ j, Fits tp (δ j)) :
    shortfall dep la c kn (fun j => exchangePrice tp (δ j)) ≤
      packetRate dep la c kn δ := by
  have hb := Charge.mean hR (fun j => background_rate dep la c kn j (δ j))
  refine (Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
    ∑ j, packetCost dep la c kn ω j (δ j) n)
    (y := fun ω n => ENNReal.ofReal (excess dep la c kn ω (fun j => exchangePrice tp (δ j)) n))
    hb ?_).trans_eq ?_
  swap
  · rw [mean_zero,ENNReal.ofReal_zero,zero_add]
    rfl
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
def deliveryMoment (δ : Fin R → ℝ) : ℝ :=
  (speakerMean fun j => energy cfg tp j (exchangePrice tp (δ j))) +
    (packetRate dep la c kn δ).toReal

include hk in
theorem moment_le_delivery [Fintype H] (hR : 0 < R) {δ : Fin R → ℝ}
    (hf : ∀ j, Fits tp (δ j)) :
    (moment dep la c kn).toReal ≤ deliveryMoment dep la c kn δ := by
  have hp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (packetRate_le dep la c (kn := kn) hR δ)
  have h := ENNReal.toReal_mono hp (shortfall_le_delivery dep la c hk hR hf)
  refine (moment_toReal_le dep la c hk (fun j => exchangePrice tp (δ j))
    (fun j => price_nonnegative dep la c hk (hf j).nonneg)).trans ?_
  rw [ordinary_eq]
  exact add_le_add le_rfl h

section Deadlines
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt)

/-- Any finite list per speaker is allowed. Ordered deadlines avoid
paying for a rise in price more than once. -/
def FitsAll (q : DerivedParams ℝ) (ds : List ℝ) : Prop :=
  ∀ d ∈ ds, 0 < d ∧ Fits q d

def baseTail (d : ℝ) (ω : U) (_ : ℕ) : ℝ≥0∞ :=
  if d < baseRtt (extractHyper ω.1) dep.sender (dep.host r) then 1 else 0

theorem baseTail_integral (hr : dep.host r ≠ dep.sender) {d : ℝ} (hd : 0 < d) (pairs : ℕ) :
    (∫⁻ ω, baseTail dep r d ω 0 ∂μ) ≤ ENNReal.ofReal (Transit.routeTail Real.pi d pairs) := by
  let tailSet := {θ : HyperSpace H R | d < baseRtt (extractHyper θ) dep.sender (dep.host r)}
  have hm : MeasurableSet tailSet := measurableSet_lt measurable_const (measurable_baseRtt_hyper ..)
  refine le_trans (le_of_eq (lintegral_unified_fst
    ((measurable_const (a := (1:ℝ≥0∞))).indicator hm))) ?_
  rw [lintegral_indicator hm,setLIntegral_one]
  exact Transit.routeTail_bound (Ne.symm hr) hd pairs

variable (kn) in
/-- A packet outage on a route whose base propagation fits the deadline.
The event is joint, with no independence assumption. -/
def remainingFailure (purpose : ProbeUse) (d : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if baseRtt (extractHyper ω.1) dep.sender (dep.host r) ≤ d ∧
      outage dep la c kn ω r purpose d n then 1 else 0

include hk in
private theorem failure_paid [Fintype H] (hr : dep.host r ≠ dep.sender) {d : ℝ}
    (hf : Fits tp d) {n : ℕ} (h : TooSlow dep la c kn p r .timing (exchangePrice tp d) n) :
    1 ≤ startup dep la c kn r p n + baseTail dep r d p 0 +
      remainingFailure dep la c kn r .timing d p n := by
  by_cases ht : d < baseRtt (extractHyper p.1) dep.sender (dep.host r)
  · refine le_add_right (le_add_left ?_)
    rw [baseTail,ite_eq_left ht]
  by_cases hn : (W).source.capture n ≤ prefixEnd dep la c kn p r
  · refine le_add_right (le_add_right ?_)
    rw [startup,ite_eq_left hn]
  exact le_add_left (le_of_eq (ite_eq_left
    ⟨le_of_not_gt ht,outage_of_slow dep la c hk p r hr hf (lt_of_not_ge hn) h⟩).symm)

def paid (a : AlgConfig H R ℝ) (q : DerivedParams ℝ) (j : Fin R)
    (mark : ℝ → ℝ≥0∞) : List ℝ → ℝ≥0∞
  | [] => 0
  | d :: ds => ENNReal.ofReal (increment a q j d ds) * mark d + paid a q j mark ds

variable (kn) in
private def pathPaid (ds : List ℝ) (ω : U) : ℝ≥0∞ :=
  ENNReal.ofReal (initialEnergy cfg tp r ds) +
    paid cfg tp r (fun d => baseTail dep r d ω 0) ds

variable (kn) in
private def startupPaid (ds : List ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  paid cfg tp r (fun _ => startup dep la c kn r ω n) ds

variable (kn) in
def remainingPaid (ds : List ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  paid cfg tp r (fun d => remainingFailure dep la c kn r .timing d ω n) ds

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
theorem initial_nonneg (ds : List ℝ) : 0 ≤ initialEnergy cfg tp r ds := by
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
theorem next_le_first_add_increment (d : ℝ) (ds : List ℝ) :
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
    let y := charges cfg tp r (fun d => Transit.routeTail Real.pi d pairs) ds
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
    have hz := mul_nonneg hq (Transit.routeTail_nonneg d pairs)
    simp only [paid,charges]
    refine ⟨add_nonneg hz hn,hg.add hm,?_⟩
    change _ ≤ ENNReal.ofReal (increment cfg tp r d ds * Transit.routeTail Real.pi d pairs +
      charges cfg tp r (fun d => Transit.routeTail Real.pi d pairs) ds)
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
theorem deduct_integral {f g : U → ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x)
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
      charges cfg tp r (fun d => Transit.routeTail Real.pi d pairs) ds) := by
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

variable (kn) in
private theorem startupPaid_rate (ds : List ℝ) :
    Charge dep (startupPaid dep la c kn r ds) 0 := by
  unfold startupPaid
  induction ds with
  | nil =>
    change Charge dep (fun _ _ => 0) 0
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  | cons d ds ih =>
    have h := (startup_rate dep la c kn r).scale
      (show 0 ≤ increment cfg tp r d ds from le_max_left ..)
    rw [mul_zero] at h
    have ha := h.add ih
    rw [zero_add] at ha
    exact ha

variable (kn) in
private def knownPaid (ds : List ℝ) (pairs : ℕ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  min (pathPaid dep la c kn r ds ω - rebate dep la c kn r ω)
    (ENNReal.ofReal (directionalRadius dep la c kn r pairs ds ω ^ 2)) +
    startupPaid dep la c kn r ds ω n

include hk in
private theorem known_rate {ds : List ℝ}
    (hf : FitsAll tp ds) (pairs : ℕ) :
    Charge dep (knownPaid dep la c kn r ds pairs) (knownEnergy cfg tp r Real.pi pairs ds) := by
  obtain ⟨h₀, hdir⟩ := directional_bound dep la c hk r pairs ds
  have hd := Charge.of_sq hdir (fun _ => directional_measurable dep la c r pairs ds)
  rw [Real.sq_sqrt h₀] at hd
  have h := (pathPaid_rate dep la c hk r (fun d h => (hf d h).1) pairs).min hd
  have ha := h.add (startupPaid_rate dep la c kn r ds)
  rw [add_zero] at ha
  exact ha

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
private theorem rawWidth_billed [Fintype H] {ds : List ℝ}
    (hf : FitsAll tp ds) (n : ℕ) (bill : List ℝ → ℝ≥0∞)
    (first : ∀ xs, ENNReal.ofReal (initialEnergy cfg tp r xs) ≤ bill xs)
    (next : ∀ d xs, bill xs ≤ bill (d::xs) + ENNReal.ofReal (increment cfg tp r d xs))
    (shorter : ∀ d xs, d::xs <:+ ds → d < baseRtt (extractHyper p.1) dep.sender (dep.host r) →
      bill xs ≤ bill (d::xs)) :
    ENNReal.ofReal ((E * rawWidth dep la c kn p r n)^2) ≤
      bill ds + startupPaid dep la c kn r ds p n + remainingPaid dep la c kn r ds p n := by
  obtain ⟨hn,hc⟩ := rawWidth_mem dep la c hk p r n
  have h (x : ℝ) (hx : rawWidth dep la c kn p r n ≤ radius cfg tp r x) :
      (E * rawWidth dep la c kn p r n)^2 ≤ energy cfg tp r x := by
    rw [energy_eq]
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hn)
      (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le) 2
  have hl := h _ hc
  unfold startupPaid remainingPaid
  by_cases hr : dep.host r = dep.sender
  · refine le_add_right (le_add_right ((ENNReal.ofReal_le_ofReal ?_).trans (first ds)))
    rw [initial_local dep la c r hr]
    exact hl.trans_eq (initial_local dep la c r hr [])
  induction ds with
  | nil => exact le_add_right (le_add_right ((ENNReal.ofReal_le_ofReal hl).trans (first [])))
  | cons d ds ih =>
    obtain ⟨_,hd⟩ := hf d List.mem_cons_self
    by_cases hs : TooSlow dep la c kn p r .timing (exchangePrice tp d) n
    · have prev := ih (fun x hx => hf x (List.mem_cons_of_mem d hx))
        (fun x xs hx => shorter x xs (hx.trans (List.suffix_cons d ds)))
      rw [paid,paid]
      by_cases ht : d < baseRtt (extractHyper p.1) dep.sender (dep.host r)
      · exact prev.trans (add_le_add (add_le_add (shorter d ds ⟨[],rfl⟩ ht)
          (le_add_left le_rfl)) (le_add_left le_rfl))
      have hp := failure_paid dep la c hk p r hr hd hs
      rw [baseTail,ite_eq_right ht,add_zero] at hp
      exact pay_step prev (next d ds) hp
    refine le_add_right (le_add_right ((ENNReal.ofReal_le_ofReal ?_).trans (first (d::ds))))
    exact le_min hl (h _ (rawWidth_of_probes dep la c hk p r n
      (price_nonnegative dep la c hk hd.nonneg) hs))

include hk in
private theorem rawWidth_paid [Fintype H] {ds : List ℝ} (hf : FitsAll tp ds)
    (n : ℕ) :
    ENNReal.ofReal ((E * rawWidth dep la c kn p r n)^2) ≤
      pathPaid dep la c kn r ds p + startupPaid dep la c kn r ds p n +
        remainingPaid dep la c kn r ds p n := by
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
private theorem rawWidth_grid [Fintype H] {ds : List ℝ}
    (hf : FitsAll tp ds) (pairs n : ℕ) :
    ENNReal.ofReal ((E * rawWidth dep la c kn p r n)^2) ≤
      ENNReal.ofReal ((gridIntercept cfg tp r pairs ds + gridSlope pairs *
        baseRtt (extractHyper p.1) dep.sender (dep.host r))^2) +
        startupPaid dep la c kn r ds p n + remainingPaid dep la c kn r ds p n := by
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
private theorem width_paid_layered [Fintype H] {ds : List ℝ}
    (hg : dep.host r ≠ dep.sender →
      baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp)
    (hf : FitsAll tp ds) (n : ℕ) :
    ENNReal.ofReal ((E * width dep la c kn p r n)^2) ≤
      pathPaid dep la c kn r ds p - rebate dep la c kn r p +
        startupPaid dep la c kn r ds p n + remainingPaid dep la c kn r ds p n := by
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
private theorem width_paid [Fintype H] {ds : List ℝ}
    (hg : dep.host r ≠ dep.sender →
      baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp)
    (hf : FitsAll tp ds) (pairs n : ℕ) :
    ENNReal.ofReal ((E * width dep la c kn p r n)^2) ≤
      knownPaid dep la c kn r ds pairs p n + remainingPaid dep la c kn r ds p n := by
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
private theorem coveredPath_paid {ds : List ℝ}
    (hg : dep.host r ≠ dep.sender →
      baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp)
    (hf : FitsAll tp ds) (pairs n : ℕ) :
    ENNReal.ofReal (coveredPath cfg tp r (ProbeBand.oneWay p dep.sender (dep.host r))
      (ProbeBand.oneWay p (dep.host r) dep.sender)) ≤ knownPaid dep la c kn r ds pairs p n := by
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
private theorem width_paid_receiver {ds : List ℝ}
    (hg : dep.host r ≠ dep.sender →
      baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp)
    (hf : FitsAll tp ds) (pairs n : ℕ) :
    ENNReal.ofReal ((E * width dep la c kn p r n)^2) ≤
      knownPaid dep la c kn r ds pairs p n + receiverExcess dep la c kn r p n := by
  have hw : width dep la c kn p r n ≤ ProbeBand.directedWidth dep la c kn p r n := min_le_right ..
  refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le (width_mem dep la c hk p r n).1)
    (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le) 2)).trans ?_
  refine le_trans ?_ (add_le_add (coveredPath_paid dep la c hk p r hg hf pairs n) le_rfl)
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_max_right _ _))).trans
    (ENNReal.ofReal_add_le ..)

include hk in
private theorem shared_paid {ds : Fin R → List ℝ}
    (hf : ∀ j, FitsAll tp (ds j)) (pairs n : ℕ) :
    ∑ j, ENNReal.ofReal ((E * sharedWidth dep la c kn p j n)^2) ≤
      (∑ j, knownPaid dep la c kn j (ds j) pairs p n) +
        jointExcess dep la c kn p n := by
  let live := active dep la c kn p n
  let V := fun j => receiverEnergy dep la c kn j p n
  let P := fun j => pathCredit dep la c kn j p
  have hP : ENNReal.ofReal (∑ j ∈ live, P j) ≤ ∑ j, knownPaid dep la c kn j (ds j) pairs p n := by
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

/-- A remote route for which every source block is already fully
charged by the delivery bound. Equality belongs to the short side. -/
def covered (cut : ℝ) (ω : U) : Prop :=
  dep.host r ≠ dep.sender ∧ cut < baseRtt (extractHyper ω.1) dep.sender (dep.host r)

omit support in
theorem covered_measurable (cut : ℝ) : MeasurableSet {ω | covered dep r cut ω} :=
  (MeasurableSet.const _).inter (measurableSet_lt measurable_const
    ((measurable_baseRtt_hyper dep.sender (dep.host r)).comp measurable_fst))

variable (kn) (back : ℝ) in
/-- The probe history for this frame overlaps the initial
observations. No finite waiting time for a first reply is assumed. -/
def firstWindow (ω : U) (n : ℕ) : Prop :=
  let now := ((world ω).clock dep.sender).read ((world ω).source.capture n)
  (∃ x, observed dep la c kn ω r x ∧ x.1 < now + kn.syncWin) ∧
    ¬ ∃ x, observed dep la c kn ω r x ∧ x.1 < now - back

variable (kn) (back : ℝ) in
def firstCost (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if firstWindow dep la c kn r back ω n then 1 else 0

variable (kn) (back : ℝ) in
/-- The range of affected sender readings has length at most the
lookback plus one window. Convert to capture time and include the last frame. -/
private theorem first_span {i j : ℕ} (hij : i ≤ j)
    (hi : firstWindow dep la c kn r back p i) (hj : firstWindow dep la c kn r back p j) :
    (W).source.capture (j+1) - (W).source.capture i ≤
      E * (kn.syncWin + back) + E / dep.rate := by
  obtain ⟨x,hx,h₁⟩ := hi.1
  have h₂ : rs ((W).source.capture j) - back ≤ x.1 :=
    le_of_not_gt fun h => hj.2 ⟨x,hx,h⟩
  have hh := (unifiedWorld_clock_sub_bounds dep p dep.sender
    ((W).source.capture_strictMono.monotone hij)).1
  have hc := mul_le_mul_of_nonneg_left (hh.trans
    (show rs ((W).source.capture j) - rs ((W).source.capture i) ≤ kn.syncWin + back by
      linarith only [h₁,h₂])) (Real.exp_pos maxClockLogRate).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hc
  have hd := (Tight.unifiedWorld_capture_sub_bounds dep p (Nat.le_succ j)).2
  rw [Nat.cast_add_one,add_sub_cancel_left,← mul_div_assoc,mul_one] at hd
  linarith only [hc,hd]

variable (kn) (back : ℝ) in
theorem first_accrued (T : Time) :
    (W).accruedFrames (firstCost dep la c kn r back p) T ≤
      ENNReal.ofReal (E * (kn.syncWin + back) + E / dep.rate) := by
  let cap := (W).source.capture
  let Δ := fun i => cap (i+1) - cap i
  have hd (i) : 0 ≤ Δ i :=
    sub_nonneg.mpr ((W).source.capture_strictMono.monotone (Nat.le_succ i))
  rw [World.accruedFrames,ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  let frames := (range N).filter (firstWindow dep la c kn r back p)
  refine le_trans (b := ∑ i ∈ frames, ENNReal.ofReal (Δ i)) ?_ ?_
  · unfold frames
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    unfold firstCost
    split
    · split <;> simp only [one_mul,zero_mul,le_refl,Δ,cap]
    exact zero_le
  rcases frames.eq_empty_or_nonempty with h | h
  · rw [h,sum_empty]
    exact zero_le
  let i := frames.min' h
  let j := frames.max' h
  have hj : j ∈ frames := frames.max'_mem h
  have hij : i ≤ j := frames.min'_le _ hj
  have hs : frames ⊆ Ico i (j+1) := fun k hk' =>
    mem_Ico.mpr ⟨frames.min'_le _ hk',Nat.lt_succ_of_le (frames.le_max' _ hk')⟩
  refine (sum_le_sum_of_subset hs).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hd k)]
  unfold Δ
  rw [sum_Ico_sub cap (Nat.le_succ_of_le hij)]
  exact ENNReal.ofReal_le_ofReal (first_span dep la c kn p r back hij
    (mem_filter.mp (frames.min'_mem h)).2 (mem_filter.mp hj).2)

variable (kn) (back : ℝ) in
/-- Remove the initial observations before bounding the remaining
failure rate. The accrued duration is bounded on each trajectory, so
this does not need a measurable choice of the first valid reply. -/
theorem first_free (hR : 0 < R) (g : Fin R → U → ℕ → ℝ≥0∞) :
    frameRate dep (fun j ω n => firstCost dep la c kn j back ω n + g j ω n) ≤ frameRate dep g := by
  let L := E * (kn.syncWin + back) + E / dep.rate
  let avg := fun (q : Fin R → U → ℕ → ℝ≥0∞) (ω : U) (n : ℕ) =>
    (R : ℝ≥0∞)⁻¹ * ∑ j, q j ω n
  let f := fun j => firstCost dep la c kn j back
  have h₀ : longRun (fun _ => ENNReal.ofReal L) ≤ 0 := by
    simpa only [zero_mul,zero_add,ENNReal.ofReal_zero] using
      longRun_ofReal_linear_add_const_le 0 L
  have hsum (ω : U) (T : Time) : (world ω).accruedFrames (avg f ω) T ≤ ENNReal.ofReal L := by
    have hr : (R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.ne'
    unfold World.accruedFrames avg
    simp_rw [mul_assoc,sum_mul,← mul_ite_zero,ite_sum_zero]
    rw [ENNReal.tsum_mul_left,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      first_accrued dep la c kn ω j back T) zero_le).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      ENNReal.inv_mul_cancel hr (ENNReal.natCast_ne_top _),one_mul]
  let cost := fun T => ∫⁻ ω, (world ω).accruedFrames (avg g ω) T ∂μ
  refine le_trans (b := longRun (fun T => ENNReal.ofReal L + cost T)) ?_
    ((longRun_add_le _ _).trans ((add_le_add h₀ le_rfl).trans_eq (zero_add _)))
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  have he : (∫⁻ ω, ENNReal.ofReal L + (world ω).accruedFrames (avg g ω) T ∂μ) =
      ENNReal.ofReal L + cost T := by
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  refine le_trans (lintegral_mono fun ω => ?_) he.le
  refine le_trans ?_ (add_le_add (hsum ω T) le_rfl)
  rw [← one_mul ((world ω).accruedFrames (avg f ω) T),
    ← one_mul ((world ω).accruedFrames (avg g ω) T),World.accruedFrames_weighted]
  simp only [avg,f,sum_add_distrib,mul_add,one_mul,le_refl]

variable (kn) in
/-- An interval needed by the handover header. A gap early in the
history also forces a gap at the end. A later valid observation would
have advanced the reference time beyond the use of the old interval. -/
def headerGap (τ d : ℝ) (ω : U) (n : ℕ) : Prop :=
  let t := ((world ω).clock dep.sender).read ((world ω).source.capture n)
  let hi := searchRight dep la c kn r (.handover τ) t
  ∃ l, searchLeft dep la c kn r (.handover τ) t ≤ l ∧ l + probeWindow tp ≤ hi ∧
    ¬ timely dep la c kn ω r d l ∧ t ≤ hi ∧
    ∀ x, observed dep la c kn ω r x → x.1 < t → x.1 ≤ l + replyLookback tp

variable (kn) in
/-- Both parts of the missing history force actual packet failures.
The second interval can be empty. -/
def headerOutage (τ δ : ℝ) (ω : U) (n : ℕ) : Prop :=
  let t := ((world ω).clock dep.sender).read ((world ω).source.capture n)
  let hi := searchRight dep la c kn r (.handover τ) t
  ∃ l, searchLeft dep la c kn r (.handover τ) t ≤ l ∧ l + probeWindow tp ≤ hi ∧
    (∀ x, l ≤ x → x + attemptSpan tp δ < l + probeWindow tp → failed dep la c kn ω r δ x) ∧
    t ≤ hi ∧ ∀ x, l + replyLookback tp ≤ x → x + attemptSpan tp δ < t → failed dep la c kn ω r δ x

include hk in
private theorem headerOutage_of_gap [Fintype H] (hr : dep.host r ≠ dep.sender)
    {δ τ : ℝ} (hf : Fits tp δ) {n : ℕ} (hn : prefixEnd dep la c kn p r < (W).source.capture n)
    (h : headerGap dep la c kn r τ (exchangePrice tp δ) p n) :
    headerOutage dep la c kn r τ δ p n := by
  obtain ⟨l,hl,hu,hshort,ht,hlast⟩ := h
  have hstart := after_prefix dep la c p r hn hl
  refine ⟨l,hl,hu,?_,ht,?_⟩
  · intro x hx hx'
    rw [show attemptSpan tp δ = (tp).tick + (roundTrip tp δ + (tp).tick) from rfl, ← add_assoc] at hx'
    exact failed_of_no_timely dep la c hk p r hr hf (hstart.trans_le hx) hx hx' hshort
  · intro x hx hx'
    rw [show attemptSpan tp δ = (tp).tick + (roundTrip tp δ + (tp).tick) from rfl, ← add_assoc] at hx'
    refine failed_of_no_observation dep la c hk p r hr hf
      ((hstart.trans_le (le_add_of_nonneg_right
        (replyLookback_pos tp hk.syncWin_pos).le)).trans_le hx) hx hx' ?_
    rintro ⟨y,hy,h₁,h₂,_⟩
    exact h₁.not_ge (hlast y hy h₂)

variable (kn) in
/-- A capture frame for which the sender's probe history may fail
to support admission. The first `start` blocks are charged in full. -/
def admissionFault (start : ℕ) (δ τ : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if dep.host r ≠ dep.sender ∧ (n < start * dep.devBlockSize none ∨
      firstWindow dep la c kn r (3/2 * kn.syncWin) ω n ∨ headerGap dep la c kn r τ (exchangePrice tp δ) ω n) then 1 else 0

variable (kn) in
private def admissionPrefix (start : ℕ) (ω : U) :=
  max (prefixEnd dep la c kn ω r) ((world ω).source.capture (start * dep.devBlockSize none))

variable (kn) in
private def admissionStartup (start : ℕ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if (world ω).source.capture n ≤ admissionPrefix dep la c kn r start ω then 1 else 0

variable (kn) in
private theorem admissionStartup_rate (start : ℕ) :
    Charge dep (admissionStartup dep la c kn r start) 0 := by
  have hw := unifiedWorld_measurableWorld dep
  exact prefix_free dep (stop := admissionPrefix dep la c kn r start)
    (((hw.handed 0).add_const _).max (hw.capture _))

variable (kn) in
def admissionFailure (purpose : ProbeUse) (δ : ℝ) (ω : U) (n : ℕ) : Prop :=
  match purpose with
  | .bounded (.handover τ) => headerOutage dep la c kn r τ δ ω n
  | _ => outage dep la c kn ω r purpose δ n

theorem admissionFailure.outage {purpose : ProbeUse} {δ : ℝ} {n : ℕ}
    (h : admissionFailure dep la c kn r purpose δ p n) :
    outage dep la c kn p r purpose δ n := by
  cases purpose
  · exact h
  rename_i history
  cases history
  · exact h
  · exact h
  obtain ⟨l,hl,hu,hx,_⟩ := h
  refine ⟨l,hl,hu,fun x h₁ h₂ => hx x h₁ ?_⟩
  rw [show attemptSpan tp δ = (tp).tick + (roundTrip tp δ + (tp).tick) from rfl, ← add_assoc]
  exact h₂

variable (kn) in
/-- Duration-weighted share of frames with a failed exchange at every
possible start of one probe interval. This tests packet sends and deliveries only. -/
def admissionOutage (δ : ℝ) (ω : U) (n : ℕ) (purpose : ProbeUse := .admission) : ℝ≥0∞ :=
  if dep.host r ≠ dep.sender ∧ admissionFailure dep la c kn r purpose δ ω n then 1 else 0

variable (kn) in
/-- The existing drop and queue bounds can use the larger search
interval. This implication requires no stationarity of probe times. -/
theorem handoverOutage_le (δ τ : ℝ) (ω : U) (n : ℕ) :
    admissionOutage dep la c kn r δ ω n (.handover τ) ≤
      admissionOutage dep la c kn r δ ω n := by
  unfold admissionOutage
  split
  · next h =>
    obtain ⟨hr,hf⟩ := h
    obtain ⟨l,hl,hu,hx⟩ := admissionFailure.outage dep la c ω r hf
    have hs := handover_subset dep la c kn r τ
      (((world ω).clock dep.sender).read ((world ω).source.capture n))
    rw [ite_eq_left ⟨hr,l,hs.1.trans hl,hu.trans hs.2,hx⟩]
  exact zero_le

include hk in
private theorem admission_paid [Fintype H] (start : ℕ) {δ τ : ℝ} (hf : Fits tp δ) (n : ℕ) :
    admissionFault dep la c kn r start δ τ p n ≤ admissionStartup dep la c kn r start p n +
      (firstCost dep la c kn r (3/2 * kn.syncWin) p n + admissionOutage dep la c kn r δ p n (.handover τ)) := by
  unfold admissionFault
  split
  · next h =>
    obtain ⟨hr,h⟩ := h
    unfold admissionStartup
    split
    · exact le_add_right le_rfl
    next he =>
      have ht := lt_of_not_ge he
      have hlate := (le_max_left ..).trans_lt ht
      have hstart := (le_max_right ..).trans_lt ht
      have hs := h.resolve_left fun h₁ => hstart.not_ge
        ((W).source.capture_strictMono.monotone h₁.le)
      refine le_add_left ?_
      rcases hs with hs | hs
      · rw [firstCost,ite_eq_left hs]
        exact le_add_right le_rfl
      have ho := headerOutage_of_gap dep la c hk p r hr hf hlate hs
      rw [admissionOutage,ite_eq_left ⟨hr,ho⟩]
      exact le_add_left le_rfl
  exact zero_le

include hk in
/-- The startup prefix vanishes even for unbounded initial delays.
An eligible exchange clears the signed RTT test on every trajectory. -/
theorem admissionFault_rate [Fintype H] (hR : 0 < R) (start : ℕ) (τs : Fin R → ℝ) {δ : Fin R → ℝ}
    (hf : ∀ j, Fits tp (δ j)) (skip : Fin R → U → Prop) :
    frameRate dep (fun j ω n => if skip j ω then 0 else admissionFault dep la c kn j start (δ j) (τs j) ω n) ≤
      frameRate dep (fun j ω n => if skip j ω then 0 else admissionOutage dep la c kn j (δ j) ω n (.handover (τs j))) := by
  have hb := Charge.mean hR (fun j => admissionStartup_rate dep la c kn j start)
  refine (Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
    ∑ j, (firstCost dep la c kn j (3/2 * kn.syncWin) ω n +
      (if skip j ω then 0 else admissionOutage dep la c kn j (δ j) ω n (.handover (τs j)))))
    (y := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, if skip j ω then 0 else admissionFault dep la c kn j start (δ j) (τs j) ω n) hb ?_).trans ?_
  swap
  · rw [mean_zero,ENNReal.ofReal_zero,zero_add]
    exact first_free dep la c kn (3/2 * kn.syncWin) hR
      (fun j ω n => if skip j ω then 0 else admissionOutage dep la c kn j (δ j) ω n (.handover (τs j)))
  intro ω n
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) zero_le
  by_cases h : skip j ω
  · rw [ite_eq_left h]
    exact zero_le
  rw [ite_eq_right h,ite_eq_right h]
  exact admission_paid dep la c hk ω j start (hf j) n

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
in one probe interval never incur multiple payments at the same deadline. -/
def remainingRate (ds : Fin R → List ℝ) : ℝ≥0∞ :=
  frameRate dep fun j => remainingPaid dep la c kn j (ds j)

variable (kn) in
def cappedPaid (ds : Fin R → List ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  min (remainingPaid dep la c kn r (ds r) ω n) (receiverExcess dep la c kn r ω n)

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
theorem remainingRate_le (hR : 0 < R) (ds : Fin R → List ℝ) :
    remainingRate dep la c kn ds ≤
      ENNReal.ofReal (speakerMean fun j => charges cfg tp j (fun _ => 1) (ds j)) := by
  have hd (j) := (all_paid dep la c (kn := kn) j (ds j) (fun _ => 1) (fun _ => le_rfl)).1
  have h := Charge.mean hR (fun j => Charge.const (dep := dep) (hd j))
  refine le_trans ?_ h.bound
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun ω => (world ω).accruedFrames_mono (fun n => ?_) T
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) zero_le
  refine (all_paid dep la c (kn := kn) j (ds j)
    (fun d => remainingFailure dep la c kn j .timing d ω n) ?_).2
  intro d
  unfold remainingFailure
  split_ifs <;> first | exact le_rfl | exact zero_le

variable (kn) in
/-- Only the final packet term is unresolved. The receiver still uses
the same observed exchanges regardless of the proof deadlines. -/
def deadlineMoment (ds : Fin R → List ℝ) (pairs : ℕ) : ℝ :=
  (speakerMean fun j => knownEnergy cfg tp j Real.pi pairs (ds j)) +
    (remainingRate dep la c kn ds).toReal

variable (kn) in
theorem capped_le (ds : Fin R → List ℝ) :
    totalRate dep (cappedTotal dep la c kn (fun j => cappedPaid dep la c kn j ds)) ≤
      remainingRate dep la c kn ds :=
  (cappedTotal_le dep la c kn _).trans (frameRate_mono dep fun _ _ _ => min_le_left ..)

include hk in
private theorem sharedWidth_paid [Fintype H] {ds : Fin R → List ℝ}
    (hf : FitsAll tp (ds r)) (pairs n : ℕ) :
    ENNReal.ofReal ((E * sharedWidth dep la c kn p r n)^2) ≤
      knownPaid dep la c kn r (ds r) pairs p n + cappedPaid dep la c kn r ds p n := by
  refine le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le (sharedWidth_mem dep la c hk p r n).1)
    (mul_le_mul_of_nonneg_left (sharedWidth_mem dep la c hk p r n).2 (Real.exp_pos _).le) 2)) ?_
  by_cases hw : width dep la c kn p r n = 0
  · rw [hw, mul_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
    exact zero_le
  have hg : dep.host r ≠ dep.sender →
      baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ exclusionThreshold tp :=
    fun hr => le_of_not_gt fun h => hw (width_eq_zero_of_excluded dep la c kn p r hr h n)
  rw [cappedPaid, ← min_add_add_left]
  exact le_min (width_paid dep la c hk p r hg hf pairs n)
    (width_paid_receiver dep la c hk p r hg hf pairs n)

include hk in
theorem moment_le_capped [Fintype H] (hR : 0 < R)
    {ds : Fin R → List ℝ} (hf : ∀ j, FitsAll tp (ds j)) (pairs : ℕ) :
    (moment dep la c kn).toReal ≤
      (speakerMean fun j => knownEnergy cfg tp j Real.pi pairs (ds j)) +
      (totalRate dep (cappedTotal dep la c kn fun j => cappedPaid dep la c kn j ds)).toReal := by
  have hb := Charge.mean hR (fun j => known_rate dep la c hk j (hf j) pairs)
  have hp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((capped_le dep la c kn ds).trans (remainingRate_le dep la c kn hR ds))
  have h : moment dep la c kn ≤ ENNReal.ofReal
      (speakerMean fun j => knownEnergy cfg tp j Real.pi pairs (ds j)) +
      totalRate dep (cappedTotal dep la c kn (fun j => cappedPaid dep la c kn j ds)) := by
    refine Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
      cappedTotal dep la c kn (fun j => cappedPaid dep la c kn j ds) ω n)
      (y := fun ω n => ENNReal.ofReal (risk dep la c kn ω n ^ 2)) hb ?_
    intro ω n
    have hr : 0 < (R : ℝ) := by exact_mod_cast hR
    rw [risk,ProbeBand.rms_sq,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hr,
      ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ← mul_add, cappedTotal, ← min_add_add_left]
    refine mul_le_mul_of_nonneg_left (le_min ?_ (shared_paid dep la c hk ω hf pairs n)) zero_le
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => sharedWidth_paid dep la c hk ω j (hf j) pairs n
  have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hp⟩) h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hp,ENNReal.toReal_ofReal hb.nonneg] at hm
  exact hm

omit pop support in
/-- When x exceeds y, each unit of excess width incurs at least 2b
units of excess squared width. The guard adds 2g times that width. -/
theorem guardFactor_le {x y g b : ℝ} {v : ℝ≥0∞} (hx : 0 ≤ x) (hg : 0 ≤ g)
    (hb : 0 < b) (hy : b ≤ y)
    (h : ENNReal.ofReal (x^2) ≤ ENNReal.ofReal (y^2) + v) :
    ENNReal.ofReal ((g+x)^2) ≤ ENNReal.ofReal ((g+y)^2) + ENNReal.ofReal (guardFactor g b) * v := by
  rcases le_total x y with hxy | hxy
  · exact le_add_right (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (add_nonneg hg hx) (add_le_add le_rfl hxy) 2))
  let k := guardFactor g b
  have hk : 0 ≤ k := add_nonneg zero_le_one (div_nonneg hg hb.le)
  have he : (g+x)^2 + k*y^2 ≤ (g+y)^2 + k*x^2 := by
    have hd : 0 ≤ x + y - 2*b := by linarith only [hy,hxy]
    have h₀ := mul_nonneg (mul_nonneg (div_nonneg hg hb.le) (sub_nonneg.mpr hxy)) hd
    change (g+x)^2 + (1+g/b)*y^2 ≤ (g+y)^2 + (1+g/b)*x^2
    rw [← sub_nonneg, show (g+y)^2 + (1+g/b)*x^2 - ((g+x)^2 + (1+g/b)*y^2) =
      g/b * (x-y) * (x+y-2*b) by field_simp; ring]
    exact h₀
  refine ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := k))
    (ENNReal.ofReal_ne_top (r := y^2))) ?_
  refine le_trans (b := ENNReal.ofReal ((g+y)^2) + ENNReal.ofReal k * ENNReal.ofReal (x^2)) ?_
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h zero_le)).trans_eq ?_)
  · rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul hk,
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hk (sq_nonneg _)),
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hk (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal he
  rw [mul_add,add_comm (ENNReal.ofReal k * ENNReal.ofReal (y^2)), ← add_assoc]

local notation "G" => syncRadius cfg tp
local notation "K" b:max => guardFactor G b

variable (kn) in
private def guardedPaid (ds : List ℝ) (pairs : ℕ) (b : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((G + raisedRadius dep la c kn r pairs ds b ω)^2) +
    ENNReal.ofReal (K b) * startupPaid dep la c kn r ds ω n

include hk in
private theorem guarded_rate (ds : List ℝ) (pairs : ℕ) {b : ℝ} (hb : 0 < b) :
    Charge dep (guardedPaid dep la c kn r ds pairs b) (guardedEnergy cfg tp r Real.pi pairs ds b) := by
  have hg := syncRadius_nonneg dep la c hk
  obtain ⟨hn,hr⟩ := guardedEnergy_bound dep la c hk r pairs ds hb.le hg
  have hd := Charge.of_sq hr (fun _ => measurable_const.add
    (raisedRadius_measurable dep la c r pairs ds b))
  have hs := (startupPaid_rate dep la c kn r ds).scale
    (show 0 ≤ K b from add_nonneg zero_le_one (div_nonneg hg hb.le))
  rw [mul_zero] at hs
  rw [Real.sq_sqrt hn] at hd
  have ha := hd.add hs
  rw [add_zero] at ha
  exact ha

variable (kn) in
/-- An isolated listener has no synchronization cost. Drop the
individual excess on that frame before taking the rate. -/
def paired (g : U → ℕ → ℝ≥0∞) (ω : U) (n : ℕ) :=
  if (active dep la c kn ω n).card < 2 then 0 else g ω n

variable (kn) in
theorem paired_le (g : U → ℕ → ℝ≥0∞) (ω : U) (n : ℕ) :
    paired dep la c kn g ω n ≤ g ω n := by
  unfold paired
  split
  · exact zero_le
  exact le_rfl

section GuardPool
variable (kn)

/-- Cost left after spending the full path allowance on this frame.
Charge the same tolerance on both sides, including on missing covers.
The path rate already pays this allowance on every speaker. -/
def guardRemainder (ds : Fin R → List ℝ) (pairs : ℕ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  let b := guardFloor cfg tp pairs ds
  let share := syncShare R (active dep la c kn ω n).card
  let used := ∑ j, guardUsage G share (receiverEnergy dep la c kn j ω n)
  let paid := ∑ j, (G + raisedRadius dep la c kn j pairs (ds j) b ω)^2
  ENNReal.ofReal (guardExcess G b used paid)

/-- Two caps on one residual. Take the minimum before summing across
frames, with no credit carried to a different source frame. -/
def guardTotal (ds : Fin R → List ℝ) (pairs : ℕ) (f : Fin R → U → ℕ → ℝ≥0∞)
    (ω : U) (n : ℕ) : ℝ≥0∞ :=
  min (∑ j, paired dep la c kn (f j) ω n) (guardRemainder dep la c kn ds pairs ω n)

end GuardPool

variable (kn) in
theorem guardTotal_le (ds : Fin R → List ℝ) (pairs : ℕ) (f : Fin R → U → ℕ → ℝ≥0∞) :
    totalRate dep (guardTotal dep la c kn ds pairs f) ≤
      frameRate dep (fun j => paired dep la c kn (f j)) :=
  totalRate_mono dep fun _ _ => min_le_left ..

omit pop support [DecidableEq H] in
private theorem guardExcess_covers {g b : ℝ} (hg : 0 ≤ g) (hb : 0 < b) (used paid : ℝ) :
    ENNReal.ofReal used ≤ ENNReal.ofReal paid +
      ENNReal.ofReal (guardFactor g b) * ENNReal.ofReal (guardExcess g b used paid) := by
  have hk : 0 < guardFactor g b := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hg hb.le)
  rw [← ENNReal.ofReal_mul hk.le]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  change used ≤ paid + guardFactor g b * (max 0 (used-paid) / guardFactor g b)
  rw [mul_div_cancel₀ _ hk.ne']
  exact sub_le_iff_le_add'.mp (le_max_right ..)

include hk in
private theorem guardUsage_covers (n : ℕ) :
    (E * guardedWidth dep la c kn p r n)^2 ≤
      guardUsage G (syncShare R (active dep la c kn p n).card) (receiverEnergy dep la c kn r p n) := by
  let q : ℝ := syncShare R (active dep la c kn p n).card
  let x := E * ProbeBand.directedWidth dep la c kn p r n
  have hx : 0 ≤ x := mul_nonneg (Real.exp_pos _).le (ProbeBand.directedWidth_nonneg dep la c hk p r n)
  have hq : 0 ≤ q := (syncShare_mem _).1
  rw [guardedWidth_eq]
  change (G + E * (Real.sqrt q * width dep la c kn p r n))^2 ≤
    (G + Real.sqrt (q*x^2)) * (G + Real.sqrt (q*x^2))
  rw [← sq, Real.sqrt_mul hq, Real.sqrt_sq hx, mul_left_comm E]
  have he := mul_nonneg (Real.exp_pos maxClockLogRate).le (width_mem dep la c hk p r n).1
  refine pow_le_pow_left₀ (add_nonneg (syncRadius_nonneg dep la c hk)
    (mul_nonneg (Real.sqrt_nonneg _) he)) (add_le_add le_rfl ?_) 2
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (min_le_right ..) (Real.exp_pos _).le) (Real.sqrt_nonneg _)

include hk in
private theorem guardedWidth_paid [Fintype H] {ds : Fin R → List ℝ}
    (hf : FitsAll tp (ds r)) (pairs n : ℕ) {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal ((E * guardedWidth dep la c kn p r n)^2) ≤
      guardedPaid dep la c kn r (ds r) pairs b p n +
        ENNReal.ofReal (K b) * paired dep la c kn (cappedPaid dep la c kn r ds) p n := by
  rw [guardedWidth_eq, guardedPaid, add_assoc, ← mul_add]
  by_cases hr : dep.host r = dep.sender
  · have hc := (width_mem dep la c hk p r n).2
    rw [radius, ite_eq_left (show (cfg).host r = (cfg).sender from hr)] at hc
    change width dep la c kn p r n ≤ 0 at hc
    have hw := (sharedWidth_mem dep la c hk p r n).2.trans hc
    rw [le_antisymm hw (sharedWidth_mem dep la c hk p r n).1, mul_zero,
      raisedRadius, ite_eq_left hr]
    exact le_add_right le_rfl
  obtain ⟨hl,hu⟩ := raisedRadius_lower dep la c p r hr pairs (ds r) b
  refine guardFactor_le (mul_nonneg (Real.exp_pos _).le (sharedWidth_mem dep la c hk p r n).1)
    (syncRadius_nonneg dep la c hk) hb hl ?_
  by_cases h : (active dep la c kn p n).card < 2
  · have hz : factor dep la c kn p n = 0 := by
      rw [factor,syncShare,ite_eq_left h]
      exact Real.sqrt_zero
    rw [sharedWidth,hz,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
    exact zero_le
  rw [paired,ite_eq_right h]
  refine (sharedWidth_paid dep la c hk p r (ds := ds) hf pairs n).trans ?_
  rw [knownPaid, ← add_assoc]
  exact add_le_add (add_le_add ((min_le_right ..).trans (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (directional_nonneg dep la c hk p r pairs (ds r)) hu 2))) le_rfl) le_rfl

include hk in
/-- Use actual receiver intervals with the full paid path radii. No
distributional assumption about joint listeners enters this step. -/
private theorem guardedFrame_paid [Fintype H] {ds : Fin R → List ℝ}
    (hf : ∀ j, FitsAll tp (ds j)) (pairs n : ℕ) :
    let b := guardFloor cfg tp pairs ds
    ∑ j, ENNReal.ofReal ((E * guardedWidth dep la c kn p j n)^2) ≤
      (∑ j, guardedPaid dep la c kn j (ds j) pairs b p n) +
        ENNReal.ofReal (K b) *
          guardTotal dep la c kn ds pairs (fun j => cappedPaid dep la c kn j ds) p n := by
  intro b
  have hb : 0 < b := guardFloor_pos dep la c pairs ds
  rw [guardTotal, mul_min_of_nonneg _ _ zero_le, ← min_add_add_left]
  refine le_min ?_ ?_
  · rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => guardedWidth_paid dep la c hk p j (ds := ds) (hf j) pairs n hb
  let q : ℝ := syncShare R (active dep la c kn p n).card
  let used := ∑ j, guardUsage G q (receiverEnergy dep la c kn j p n)
  let paid := ∑ j, (G + raisedRadius dep la c kn j pairs (ds j) b p)^2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have hu : ∑ j, (E * guardedWidth dep la c kn p j n)^2 ≤ used :=
    sum_le_sum fun j _ => guardUsage_covers dep la c hk p j n
  refine (ENNReal.ofReal_le_ofReal hu).trans ?_
  refine (guardExcess_covers (syncRadius_nonneg dep la c hk) hb used paid).trans
    (add_le_add ?_ le_rfl)
  unfold paid
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact sum_le_sum fun _ _ => le_add_right le_rfl

include hk in
/-- The guarded path moment keeps both the per-speaker and the pooled
receiver caps inside the expectation on each frame. -/
theorem guardedWidthMoment_le [Fintype H] (hR : 0 < R)
    {ds : Fin R → List ℝ} (hf : ∀ j, FitsAll tp (ds j)) (pairs : ℕ) :
    (guardedWidthMoment dep la c kn).toReal ≤ guardedMoment cfg tp Real.pi pairs ds
      (totalRate dep (guardTotal dep la c kn ds pairs (fun j => cappedPaid dep la c kn j ds))).toReal := by
  let b := guardFloor cfg tp pairs ds
  have hb : 0 < b := guardFloor_pos dep la c pairs ds
  let k := K b
  have hk₀ : 0 ≤ k := add_nonneg zero_le_one (div_nonneg (syncRadius_nonneg dep la c hk) hb.le)
  let f := guardTotal dep la c kn ds pairs (fun j => cappedPaid dep la c kn j ds)
  let price := speakerMean fun j => guardedEnergy cfg tp j Real.pi pairs (ds j) b
  have hp := Charge.mean hR (fun j => guarded_rate dep la c hk j (ds j) pairs hb)
  have hfin : totalRate dep f ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (le_trans ?_ (remainingRate_le dep la c kn hR ds))
    refine (guardTotal_le dep la c kn ds pairs (fun j => cappedPaid dep la c kn j ds)).trans ?_
    exact frameRate_mono dep fun j ω n => (paired_le dep la c kn _ ω n).trans (min_le_left ..)
  have h : guardedWidthMoment dep la c kn ≤
      ENNReal.ofReal price + ENNReal.ofReal k * totalRate dep f := by
    let bill := fun ω n => (R : ℝ≥0∞)⁻¹ * f ω n
    refine le_trans ?_ (add_le_add le_rfl (Charge.scale_rate (dep := dep) bill k))
    refine Charge.split_rate (g := fun ω n => ENNReal.ofReal k * bill ω n)
      (y := fun ω n => ENNReal.ofReal ((ProbeBand.rms fun j =>
        E * guardedWidth dep la c kn ω j n)^2)) hp ?_
    intro ω n
    have hr : 0 < (R : ℝ) := by exact_mod_cast hR
    unfold bill
    rw [ProbeBand.rms_sq,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hr,
      ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      mul_left_comm (ENNReal.ofReal k), ← mul_add]
    exact mul_le_mul_of_nonneg_left (guardedFrame_paid dep la c hk ω hf pairs n) zero_le
  have hf' := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := k)) hfin
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hf'⟩) h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hf', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hk₀, ENNReal.toReal_ofReal (show 0 ≤ price from hp.nonneg)] at hr
  exact hr

include hk in
/-- The full-prior clock term in the playback bound, using the first
successful deadline in each frame window. The inequalities hold for
any finite list, including an empty list or a local speaker. -/
theorem moment_le_deadlines [Fintype H] (hR : 0 < R)
    {ds : Fin R → List ℝ} (hf : ∀ j, FitsAll tp (ds j)) (pairs : ℕ) :
    (moment dep la c kn).toReal ≤ deadlineMoment dep la c kn ds pairs := by
  exact (moment_le_capped dep la c hk hR hf pairs).trans (add_le_add le_rfl
    (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (remainingRate_le dep la c (kn := kn) hR ds)) (capped_le dep la c kn ds)))

end Deadlines

end Rates
end Unisono.Solutions.Tight.Bellman.ProbeGrid
