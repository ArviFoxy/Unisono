-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Callback
import Unisono.Solutions.Adaptive.UnifiedTightMoments

/-!
# The first output deadline in the receiver comparison

The nominal request precedes the first output by at least the contracted
lead times the minimum clock factor. Split that interval between the
callback FIFO and the host queue. One delayed callback may affect later
requests. Host work is charged on disjoint intervals with a separate
allowance for the initial backlog. No command history is presumed
independent of either queue.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Callback
open MeasureTheory Filter Finset
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Processes
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (callbackTailFourth queueModulationRatio)

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] (dep : Deployment H R) (r : Fin R)

namespace Deadline

local notation "B" => dep.devBlockSize (some (dep.device r))
local notation "D" => ((B : ℝ) / dep.rate)
local notation "slow" => Real.exp (-maxClockLogRate)
local notation "fast" => Real.exp maxClockLogRate
local notation "gap" => (D * slow)
local notation "device" p:max => World.speaker (unifiedWorld dep p) r
local notation "tick" => (dep.rate * fast / (B : ℝ))

private def request (p : UnifiedSpace H R) (b : ℕ) : Time :=
  PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b

private def pre (p : UnifiedSpace H R) (b : ℕ) : Time :=
  PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b

private def host (p : UnifiedSpace H R) : Time → ℝ :=
  PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r)

private def initial (p : UnifiedSpace H R) : ℝ :=
  (device p).asked 0 - request dep r p 0

private theorem initial_measurable : Measurable (initial dep r) :=
  ((unifiedWorld_measurableWorld dep).asked r 0).sub (measurable_requestAt dep r 0)

private theorem initial_le (p : UnifiedSpace H R) :
    backlog (host dep r p) (request dep r p 0) ≤ initial dep r p := by
  have h : request dep r p 0 ≤ pre dep r p 0 := by
    unfold pre PathSample.speakerPrePause
    refine le_trans ?_ (Streaming.le_fifoMax _ 0)
    exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..)
  exact backlog_hostPaused_tBase0_le (dep.host r) p h

omit [DecidableEq H] [TimingSupport pop] in
private theorem clocks (b : ℕ) {p q : UnifiedSpace H R}
    (hh : ∀ c, isClockDevHyperCoord c → p.1 c = q.1 c)
    (hd : ∀ i, isClockDevDynCoord i → p.2 i = q.2 i) :
    request dep r p b = request dep r q b := by
  unfold request PathSample.requestAt
  refine devTimeOf_clockDev_only dep _ hh hd ?_
  unfold PathSample.devStartTime extractDyn extractDynCoord
  dsimp only
  rw [hd (.devStartG _) trivial]

omit [DecidableEq H] [TimingSupport pop] in
private theorem spacing (p : UnifiedSpace H R) {i k : ℕ} (hik : i ≤ k) :
    slow * (((k : ℝ) - i) * D) ≤ request dep r p k - request dep r p i ∧
      request dep r p k - request dep r p i ≤ fast * (((k : ℝ) - i) * D) := by
  let t := fun b : ℕ => ((b*B : ℕ) : ℝ) / dep.rate - dep.speakerLead r
  have hle : t i ≤ t k := by
    unfold t
    exact sub_le_sub (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right B hik)) dep.rate_pos.le) le_rfl
  have h := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r)) hle
  rw [show t k - t i = ((k : ℝ) - i) * D by unfold t; push_cast; ring] at h
  exact h

private theorem lead (p : UnifiedSpace H R) (b : ℕ) :
    slow * dep.speakerLead r ≤ (device p).out (b*B) - request dep r p b := by
  let t := ((b*B : ℕ) : ℝ) / dep.rate
  have h := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r))
    (sub_le_self t (dep.speakerLead_pos r).le)).1
  rw [sub_sub_cancel] at h
  exact h

/-- Missed first deadline, independently of what the receiver chose. -/
def closed (b : ℕ) : Set (UnifiedSpace H R) :=
  {p | (device p).out (b*B) ≤ (device p).asked b}

theorem measurable_closed (b : ℕ) : MeasurableSet (closed dep r b) :=
  measurableSet_le ((unifiedWorld_measurableWorld dep).out r (b*B))
    ((unifiedWorld_measurableWorld dep).asked r b)

/-- The first output is less than the reserved lead after the
actual request, or the request is already too late. The equality
case is included so the same comparison covers missed deadlines. -/
def exposed (e : ℝ) (b : ℕ) : Set (UnifiedSpace H R) :=
  {p | (device p).out (b*B) ≤ (device p).asked b + slow * e}

theorem measurable_exposed (e : ℝ) (b : ℕ) : MeasurableSet (exposed dep r e b) :=
  measurableSet_le ((unifiedWorld_measurableWorld dep).out r (b*B))
    (((unifiedWorld_measurableWorld dep).asked r b).add_const _)

private def spill (δ : ℝ) (b : ℕ) : Set (UnifiedSpace H R) :=
  {p | request dep r p b + δ < pre dep r p b}

private def work (e δ : ℝ) (b : ℕ) : Set (UnifiedSpace H R) :=
  exposed dep r e b \ toMeasurable unifiedMeasure (spill dep r δ b)

private theorem measurable_work (e δ : ℝ) (b : ℕ) : MeasurableSet (work dep r e δ b) :=
  (measurable_exposed dep r e b).diff (measurableSet_toMeasurable _ _)

private theorem busy {e : ℝ} {p : UnifiedSpace H R} {δ : ℝ} {b : ℕ} (h : p ∈ work dep r e δ b) :
    slow * (dep.speakerLead r - e) - δ ≤ backlog (host dep r p) (request dep r p b + δ) := by
  have hp : pre dep r p b ≤ request dep r p b + δ :=
    not_lt.mp fun he => h.2 (subset_toMeasurable unifiedMeasure (spill dep r δ b) he)
  have hm : (device p).asked b ≤ request dep r p b + δ +
      backlog (host dep r p) (request dep r p b + δ) :=
    handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hp
  have hc : (device p).out (b*B) ≤ (device p).asked b + slow * e := h.1
  linarith only [lead dep r p b,hc,hm]

private def tail (δ : ℝ) :=
  callbackTailFourth / δ^4 + callbackTailFourth / (3 * gap * δ^3)

omit [DecidableEq H] in
private theorem spill_bound {δ : ℝ} (hδ : 0 < δ) (b : ℕ) :
    unifiedMeasure (spill dep r δ b) ≤ ENNReal.ofReal (tail dep r δ) :=
  unified_fifoMax_gt_prob_le dep (some (dep.device r)) (tBase := request dep r)
    (div_pos (Nat.cast_pos.mpr (dep.devBlockSize_pos _)) dep.rate_pos) hδ
    (measurable_requestAt dep r) (fun p {_ _} h => (spacing dep r p h).1)
    (fun j m θ₁ θ₂ ω h => clocks dep r j
      (fun c hc => h c (by cases c <;> simp [isClockDevHyperCoord] at hc ⊢))
      (fun _ _ => rfl))
    (fun j k θ ω₁ ω₂ h => clocks dep r j (fun _ _ => rfl)
      (fun i hi => h i (by cases i <;> simp [isClockDevDynCoord] at hi ⊢))) b

private theorem count_work {e a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hs : δ = slow * (dep.speakerLead r - e) - a) (K : ℕ) :
    let s := min a gap
    (∑ b ∈ range K, unifiedMeasure (work dep r e δ b)) ≤
      (∫⁻ p, ENNReal.ofReal (min (K : ℝ) (initial dep r p / s)) ∂unifiedMeasure) +
      ENNReal.ofReal (modulatedHostLoad * (fast * ((K : ℝ) * D) + δ + s) / s) := by
  intro s
  let f b := (work dep r e δ b).indicator (1 : UnifiedSpace H R → ℝ≥0∞)
  have hf (b : ℕ) : Measurable (f b) :=
    measurable_const.indicator (measurable_work dep r e δ b)
  have he (b : ℕ) : unifiedMeasure (work dep r e δ b) = ∫⁻ p, f b p ∂unifiedMeasure :=
    (lintegral_indicator_one (measurable_work dep r e δ b)).symm
  rw [sum_congr rfl (fun b _ => he b),← lintegral_finsetSum _ (fun b _ => hf b)]
  refine le_trans ?_ (unified_hostPaused_busy_blocks_lintegral_le (dep.host r)
    («D» := D) (tBase := request dep r)
    (div_pos (Nat.cast_pos.mpr (dep.devBlockSize_pos _)) dep.rate_pos) ha hδ.le
    (measurable_requestAt dep r) (fun b _ _ => clocks dep r b) (spacing dep r)
    (initial_measurable dep r) (initial_le dep r) K)
  refine lintegral_mono fun p => ?_
  rw [card_filter,Nat.cast_sum]
  refine sum_le_sum fun b _ => ?_
  by_cases hw : p ∈ work dep r e δ b
  · have hb : a ≤ backlog (host dep r p) (request dep r p b + δ) := by
      have h := busy dep r hw
      linarith only [hs,h]
    unfold host at hb
    rw [show f b p = 1 from Set.indicator_of_mem hw _,ite_eq_left hb,Nat.cast_one]
  · rw [show f b p = 0 from Set.indicator_of_notMem hw _]
    exact zero_le

/-- The deterministic callback count used by the receiver budget. -/
def horizon (t : Time) := blockCount B (sampleBudget dep t)

omit pop [DecidableEq H] in
private theorem horizon_le {t : Time} (ht : 0 ≤ t) :
    (horizon dep r t : ℝ) ≤ tick*t + 1 := by
  have hb := dep.devBlockSize_pos (some (dep.device r))
  have hz : 0 ≤ dep.rate * fast * t := mul_nonneg
    (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le) ht
  have hc : (sampleBudget dep t : ℝ) < dep.rate * fast * t + 1 := Nat.ceil_lt_add_one hz
  unfold horizon blockCount
  split
  · rw [Nat.cast_zero]
    exact add_nonneg (mul_nonneg (div_nonneg (mul_nonneg dep.rate_pos.le
      (Real.exp_pos _).le) (Nat.cast_nonneg _)) ht) zero_le_one
  next hn =>
    rw [Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div]
    refine add_le_add ((le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr ?_) le_rfl
    have h : (↑((sampleBudget dep t-1)/B) : ℝ) * B ≤ ((sampleBudget dep t-1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (sampleBudget dep t-1) B
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn),Nat.cast_one] at h
    exact h.trans (sub_le_iff_le_add.mpr hc.le)

omit pop [DecidableEq H] in
theorem affine {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    longRun (fun t => ENNReal.ofReal ((horizon dep r t : ℝ)*a + b)) ≤ ENNReal.ofReal (tick*a) := by
  refine le_trans ?_ (longRun_ofReal_linear_add_const_le (tick*a) (a+b))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal ?_) _
  linarith only [mul_le_mul_of_nonneg_right (horizon_le dep r ht) ha]

private def startup (s : ℝ) (t : Time) :=
  ∫⁻ p, ENNReal.ofReal (min (horizon dep r t : ℝ) (initial dep r p / s)) ∂unifiedMeasure

private theorem startup_zero (s : ℝ) : longRun (startup dep r s) = 0 := by
  have hp : 0 ≤ tick := div_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
    (Nat.cast_nonneg _)
  apply nonpos_iff_eq_zero.mp
  refine le_trans ?_ (longRun_min_linear_finite_eq_zero (P := unifiedMeasure)
    («B» := fun p => ENNReal.ofReal (initial dep r p / s))
    ((initial_measurable dep r).div_const s).ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top)
    (add_nonneg hp zero_le_one)).le
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  refine ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _
  rw [ENNReal.ofReal_min]
  refine min_le_min (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [add_mul,one_mul]
  exact (horizon_le dep r (zero_le_one.trans ht)).trans (add_le_add le_rfl ht)

omit [DecidableEq H] [TimingSupport pop] in
private theorem tail_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ tail dep r δ := by
  have h := callbackTailFourth_nonneg (population := pop)
  have := dep.rate_pos
  have := dep.devBlockSize_pos (some (dep.device r))
  unfold tail
  positivity

private theorem count_exposed {e a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hs : δ = slow * (dep.speakerLead r - e) - a) (t : Time) :
    let s := min a gap
    let K := horizon dep r t
    (∑ b ∈ range K, unifiedMeasure (exposed dep r e b)) ≤ startup dep r s t +
      ENNReal.ofReal ((K : ℝ)*tail dep r δ) +
      ENNReal.ofReal ((K : ℝ)*(modulatedHostLoad * (fast * D) / s) +
        modulatedHostLoad * (δ + s) / s) := by
  intro s K
  have hc (b : ℕ) : unifiedMeasure (exposed dep r e b) ≤
      ENNReal.ofReal (tail dep r δ) + unifiedMeasure (work dep r e δ b) := by
    let S := toMeasurable unifiedMeasure (spill dep r δ b)
    rw [← measure_inter_add_sdiff (exposed dep r e b) (measurableSet_toMeasurable _ (spill dep r δ b))]
    refine add_le_add ((measure_mono (Set.inter_subset_right (s := exposed dep r e b)
      (t := S))).trans ?_) le_rfl
    unfold S
    rw [measure_toMeasurable]
    exact spill_bound dep r hδ b
  refine (sum_le_sum (s := range K) fun b _ => hc b).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [add_assoc (startup dep r s t),add_left_comm (startup dep r s t)]
  refine add_le_add le_rfl ?_
  rw [show (K : ℝ)*(modulatedHostLoad * (fast * D) / s) + modulatedHostLoad * (δ+s)/s =
      modulatedHostLoad * (fast * (K * D) + δ + s) / s by ring]
  exact count_work dep r ha hδ hs K

/-- The nominal device rate is always available as a ceiling. This
matters for very short lead times, where the moment bound can exceed it. -/
def limit (a : ℝ) :=
  firstLateLimit dep.rate (dep.speakerLead r) B a

omit [DecidableEq H] [TimingSupport pop] in
private theorem firstLate_eq (l a : ℝ) :
    let s := min a gap
    firstLateLimit dep.rate l B a = min tick (tick * tail dep r (slow * l - a) +
      tick * (modulatedHostLoad * (fast * D) / s)) := by
  intro s
  have three : (AlgScalar.ofNat 3 : ℝ) = 3 := by
    change ((3 : ℕ) : ℝ) = 3
    norm_num
  unfold firstLateLimit firstLateRates
  have hratio : (queueModulationRatio : ℝ) = QueueModulation.ratio :=
    QueueModulation.ratioAt_real _
  rw [maxClockLogRateK_eq,three,hratio]
  let δ := slow * l - a
  change min tick (tick * (callbackTailFourth / (δ*δ*(δ*δ)) +
    callbackTailFourth / (3 * gap * (δ*δ*δ))) + tick * (modulatedHostLoad * (fast * D) / s)) = _
  rw [show δ*δ*(δ*δ) = δ^4 by ring,show δ*δ*δ = δ^3 by ring]
  rfl

omit [DecidableEq H] in
theorem firstLate_nonneg {l a : ℝ} (ha : a ∈ Set.Ioo 0 (slow * l)) :
    0 ≤ firstLateLimit dep.rate l B a := by
  rw [firstLate_eq]
  have hB := dep.devBlockSize_pos (some (dep.device r))
  have ht := tail_nonneg dep r (sub_pos.mpr ha.2)
  have h := modulatedHostLoad_nonneg (population := pop)
  have hh := ha.1
  have hz := dep.rate_pos
  positivity

/-- Rate of requests that use up any of a reserved portion of
the nominal lead. No independence of requests and frames is needed. -/
theorem exposed_rate {e a : ℝ} (ha : a ∈ Set.Ioo 0 (slow * (dep.speakerLead r - e))) :
    longRun (fun t => ∑ b ∈ range (horizon dep r t), unifiedMeasure (exposed dep r e b)) ≤
      ENNReal.ofReal (firstLateLimit dep.rate (dep.speakerLead r - e) B a) := by
  let δ := slow * (dep.speakerLead r - e) - a
  let s := min a gap
  have hδ : 0 < δ := sub_pos.mpr ha.2
  rw [firstLate_eq,ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · have h := affine dep r zero_le_one 0
    simp only [mul_one,add_zero,ENNReal.ofReal_natCast] at h
    refine le_trans ?_ h
    refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := range (horizon dep r t)) (g := fun _ => (1 : ℝ≥0∞))
        fun b _ => (show unifiedMeasure (exposed dep r e b) ≤ 1 from prob_le_one))
  have hs : 0 < s := lt_min ha.1 (mul_pos (div_pos (Nat.cast_pos.mpr (dep.devBlockSize_pos _))
    dep.rate_pos) (Real.exp_pos _))
  have hw : 0 ≤ modulatedHostLoad * (fast * D) / s :=
    div_nonneg (mul_nonneg modulatedHostLoad_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le))) hs.le
  have hc := affine dep r (tail_nonneg dep r hδ) 0
  simp only [add_zero] at hc
  have hp := affine dep r hw (modulatedHostLoad * (δ+s) / s)
  have ht : 0 ≤ tick := div_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
    (Nat.cast_nonneg _)
  rw [ENNReal.ofReal_add (mul_nonneg ht (tail_nonneg dep r hδ)) (mul_nonneg ht hw)]
  refine le_trans ?_ ((longRun_add_le _ _).trans
    (add_le_add ((longRun_add_le (startup dep r s) _).trans
      ((add_le_add (startup_zero dep r s).le hc).trans_eq (zero_add _))) hp))
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (count_exposed dep r (e := e) ha.1 hδ rfl t) _)

/-- Full-prior count per second of blocks missing their first deadline.
The split is an analysis variable in seconds, independent of the policy. -/
theorem closed_rate {a : ℝ} (ha : a ∈ Set.Ioo 0 (slow * dep.speakerLead r)) :
    longRun (fun t => ∑ b ∈ range (horizon dep r t), unifiedMeasure (closed dep r b)) ≤
      ENNReal.ofReal (limit dep r a) := by
  have eq (b : ℕ) : exposed dep r 0 b = closed dep r b := by
    simp only [exposed,closed,mul_zero,add_zero]
  have h := exposed_rate dep r (e := 0) (a := a) (by rwa [sub_zero])
  simpa only [eq,sub_zero,limit] using h

end Deadline

section Price
variable [Fintype H] (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "B" => AlgConfig.outBlock (AlgConfig.ofDeployment dep) r
local notation "invR" => (R : ℝ≥0∞)⁻¹
local notation "fee" i:max e:max => ENNReal.ofReal (exposurePrice dep c i e)
local notation "horiz" i:max t:max => Deadline.horizon dep i t

/-- Only a command erased at the first deadline belongs to this
residual. Its probability is bounded by the hardware event, even
if the controller and the event are arbitrarily correlated. -/
theorem lateFirst_subset (b : ℕ) :
    lateFirst dep la c hk r b ⊆ Deadline.closed dep r b := by
  intro p hp
  let d := (unifiedWorld dep p).speaker r
  have hB : 0 < B := by rw [outBlock_eq]; exact dep.devBlockSize_pos _
  have hm : b*B ∈ d.block b := block_mem dep p r b 0 hB
  have he : d.blockOf (b*B) = b :=
    le_antisymm (Adaptive.block_le (d.mem_blockOf _) hm le_rfl)
      (Adaptive.block_le hm (d.mem_blockOf _) le_rfl)
  have h : timelyState d (b*B+1) = false := hp.2.2
  rw [timelyState,Gap.previous,Bool.not_eq_false',callbackClosed,he,decide_eq_true_iff] at h
  rw [outBlock_eq] at h
  exact h

section Interruptions

private def cut (x : ℕ → Bool) (k : ℕ) : ℕ :=
  if x k = true ∧ x (k+1) = false then 1 else 0

omit pop [DecidableEq H] [Fintype H] in
private theorem cuts_le_starts (x : ℕ → Bool) (hx : x 0 = false) (n : ℕ) :
    ∑ k ∈ range n, cut x k ≤ ∑ k ∈ range n, commandStart x k := by
  have balance (i : ℕ) :
      (∑ k ∈ range i, cut x k) + (x i).toNat = ∑ k ∈ range i, commandStart x k := by
    induction i with
    | zero => simp [hx]
    | succ i ih =>
      rw [sum_range_succ,sum_range_succ,← ih,add_assoc,add_assoc]
      cases h₁ : x i <;> cases h₂ : x (i+1) <;> simp [cut,commandStart,h₁,h₂]
  exact (Nat.le_add_right _ _).trans_eq (balance n)

variable (p : UnifiedSpace H R)

local notation "cmd" => commandState dep la c hk p r
local notation "F" => CodedSolution.plays (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la r
local notation "X" => Gap.state (F)
local notation "newRuns" => commandStartCapacity (c.missed : ℝ) c.discontinuities B
local notation "stops" => refreshCapacity (c.missed : ℝ) c.discontinuities B

/-- Within a callback only a command cut can stop playback. At the
boundary the device can additionally erase a continued command. -/
private theorem cut_block (b : ℕ) :
    ∑ j ∈ range B, cut (X) (b*B+j) ≤
      (∑ j ∈ range B, cut (cmd) (b*B+j)) + if p ∈ Deadline.closed dep r b then 1 else 0 := by
  have hB : 0 < B := by rw [outBlock_eq]; exact dep.devBlockSize_pos _
  have edge : cut (X) (b*B) ≤ cut (cmd) (b*B) + if p ∈ Deadline.closed dep r b then 1 else 0 := by
    rw [cut,commandState_played dep la c hk p r]
    split
    next h =>
      have hprev := (Bool.and_eq_true_iff.mp h.1).1
      cases hc : cmd (b*B+1) with
      | false => simp [cut,hprev,hc]
      | true =>
        have ht := h.2
        dsimp only at ht
        rw [hc,Bool.true_and] at ht
        have hd := lateFirst_subset dep r la c hk b (show p ∈ lateFirst dep la c hk r b
          from ⟨hprev,hc,ht⟩)
        rw [ite_eq_left hd]
        exact Nat.le_add_left _ _
    next => exact Nat.zero_le _
  have inner (i) (hi : i < B-1) : cut (X) (b*B+(i+1)) ≤ cut (cmd) (b*B+(i+1)) := by
    rw [cut,← add_assoc]
    split
    next h =>
      have hz : F (b*B+i+1) = none :=
        Option.not_isSome_iff_eq_none.mp (fun he => Bool.false_ne_true (h.2.symm.trans he))
      have hf := internal_stop dep la c hk p r hi h.1 hz
      exact (ite_eq_left ((falls_iff ..).mp hf)).ge
    next => exact Nat.zero_le _
  have ht := sum_le_sum (s := range (B-1)) fun i hi => inner i (mem_range.mp hi)
  have eq (z : ℕ → Bool) : ∑ j ∈ range B, cut z (b*B+j) =
      (∑ i ∈ range (B-1), cut z (b*B+(i+1))) + cut z (b*B) := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hB]
    exact sum_range_succ' _ _
  rw [eq,eq,add_assoc]
  exact Nat.add_le_add ht edge

omit pop [DecidableEq H] [Fintype H] in
theorem sum_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (b n : ℕ) :
    ∑ k ∈ range (n*b), f k = ∑ i ∈ range n, ∑ j ∈ range b, f (i*b+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

include hk in
/-- The entire prefix has at most one exit break still uncharged.
Both bounds include the last partially scored block. -/
theorem breaks_from_starts (K n : ℕ) (hK : K ≤ n*B) :
    let z := ∑ k ∈ range K, discontinuityAt (F) k
    z ≤ n*stops ∧ z ≤ n*newRuns + 1 +
      ∑ b ∈ range n, if p ∈ Deadline.closed dep r b then 1 else 0 := by
  intro z
  have expand : z ≤ ∑ k ∈ range (n*B), discontinuityAt (F) k :=
    sum_le_sum_of_subset (range_mono hK)
  constructor
  · rw [sum_blocks] at expand
    exact expand.trans ((sum_le_sum fun i _ => breaks_per_callback dep la c hk p r i).trans_eq
      (by simp))
  have eq (i : ℕ) : discontinuityAt (F) i = cut (X) (i+1) := by
    rw [unifiedTightSolution_discontinuityAt_eq_some_none dep la c hk]
    simp [cut,Gap.state]
  have h1 : z ≤ (∑ k ∈ range (n*B), cut (X) k) + 1 := by
    simp_rw [eq] at expand
    have hz : cut (X) 0 = 0 := by simp [cut,Gap.state]
    have he := sum_range_succ' (cut (X)) (n*B)
    rw [sum_range_succ,hz,add_zero] at he
    rw [← he] at expand
    exact expand.trans (Nat.add_le_add_left (by unfold cut; split <;> simp) _)
  have h2 : ∑ k ∈ range (n*B), cut (X) k ≤ (∑ k ∈ range (n*B), cut (cmd) k) +
      ∑ b ∈ range n, if p ∈ Deadline.closed dep r b then 1 else 0 := by
    rw [sum_blocks,sum_blocks,← sum_add_distrib]
    exact sum_le_sum fun b _ => cut_block dep r la c hk p b
  have h3 : ∑ k ∈ range (n*B), cut (cmd) k ≤ n*newRuns := by
    refine (cuts_le_starts (cmd) rfl _).trans ?_
    rw [sum_blocks]
    exact (sum_le_sum fun i _ => command_starts_per_callback dep la c hk p r i).trans_eq
      (by simp)
  omega

private def stopEnvelope (t : Time) (q : UnifiedSpace H R) : ℝ≥0∞ :=
  let n := horiz r t
  min ((n*stops : ℕ) : ℝ≥0∞)
    (((n*newRuns+1 : ℕ) : ℝ≥0∞) + ∑ b ∈ range n,
      (Deadline.closed dep r b).indicator (fun _ => (1 : ℝ≥0∞)) q)

omit [Fintype H] in
private theorem measurable_stopEnvelope (t : Time) :
    Measurable (stopEnvelope dep r c t) := by
  unfold stopEnvelope
  dsimp only
  exact Measurable.min measurable_const (Measurable.add measurable_const
    (Finset.measurable_sum (range (horiz r t)) fun b _ =>
      (measurable_const (a := (1 : ℝ≥0∞))).indicator (Deadline.measurable_closed dep r b)))

include hk in
private theorem prefix_envelope (t : Time) :
    let K := speakerSampleCount dep p r t
    (∑ k ∈ range K, (discontinuityAt (F) k : ℝ≥0∞)) ≤
      stopEnvelope dep r c t p + speakerSampleCount dep p r 0 := by
  intro K
  let N := sampleBudget dep t
  let I := speakerSampleCount dep p r 0
  let n := horiz r t
  have hn : N ≤ n * B := by
    rw [outBlock_eq]
    exact count_cover (dep.devBlockSize_pos _) _
  have hKI : K ≤ N+I := (speaker_count_le_budget dep p r t).trans_eq (Nat.add_comm ..)
  have hp : ∑ k ∈ range N, (discontinuityAt (F) k : ℝ≥0∞) ≤ stopEnvelope dep r c t p := by
    have h := breaks_from_starts dep r la c hk p N n hn
    rw [← Nat.cast_sum]
    refine le_min (Nat.cast_le.mpr h.1) ((Nat.cast_le.mpr h.2).trans_eq ?_)
    rw [Nat.cast_add,Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    simp only [Set.indicator_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  refine (sum_le_sum_of_subset (range_mono hKI)).trans ?_
  rw [sum_range_add]
  refine add_le_add hp ?_
  exact (sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) fun i _ => by
    unfold discontinuityAt
    split <;> simp).trans_eq (by simp [I])

local notation "tickRate" => dep.rate * Real.exp maxClockLogRate / (B : ℝ)
local notation "lim" a:max => interruptionLimit (c.missed : ℝ) c.discontinuities dep.rate
  (dep.speakerLead r) B a

omit [Fintype H] [DecidableEq H] in
theorem Deadline.limit_nonneg {a : ℝ}
    (ha : a ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead r)) :
    0 ≤ Deadline.limit dep r a := by
  exact Deadline.firstLate_nonneg dep r ha

omit [Fintype H] [DecidableEq H] in
private theorem limit_bounds {a : ℝ}
    (ha : a ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead r)) :
    0 ≤ Deadline.limit dep r a ∧ 0 ≤ lim a := by
  have h₁ := Deadline.limit_nonneg dep r ha
  have hz : 0 ≤ tickRate := div_nonneg
    (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have he : lim a = min (tickRate * stops) (tickRate * newRuns + Deadline.limit dep r a) := by
    unfold interruptionLimit firstLateLimit
    rw [maxClockLogRateK_eq,outBlock_eq]
    rfl
  rw [he]
  exact ⟨h₁,le_min (mul_nonneg hz (Nat.cast_nonneg _))
    (add_nonneg (mul_nonneg hz (Nat.cast_nonneg _)) h₁)⟩

omit [Fintype H] in
private theorem stop_rate {a : ℝ}
    (ha : a ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead r)) :
    longRun (fun t => ∫⁻ q, stopEnvelope dep r c t q ∂unifiedMeasure) ≤ ENNReal.ofReal (lim a) := by
  have hz : 0 ≤ tickRate := div_nonneg
    (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have he : lim a = min (tickRate * stops) (tickRate * newRuns + Deadline.limit dep r a) := by
    unfold interruptionLimit firstLateLimit
    rw [maxClockLogRateK_eq,outBlock_eq]
    rfl
  rw [he,ENNReal.ofReal_min,ENNReal.ofReal_add (mul_nonneg hz (Nat.cast_nonneg _))
    (limit_bounds dep r c ha).1]
  apply le_min
  · have hf := Deadline.affine dep r (Nat.cast_nonneg (α := ℝ) stops) 0
    rw [← outBlock_eq] at hf
    refine le_trans ?_ hf
    refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
    refine (lintegral_mono fun _ => min_le_left ..).trans_eq ?_
    dsimp only
    rw [lintegral_const,measure_univ,mul_one,add_zero,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,Nat.cast_mul]
  · have hf := Deadline.affine dep r (Nat.cast_nonneg (α := ℝ) newRuns) 1
    rw [← outBlock_eq] at hf
    refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add hf (Deadline.closed_rate dep r ha)))
    refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
    refine (lintegral_mono fun _ => min_le_right ..).trans_eq ?_
    dsimp only
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,ENNReal.ofReal_one,
      Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    rw [lintegral_finsetSum _ fun b _ =>
      measurable_const.indicator (Deadline.measurable_closed dep r b)]
    congr 1
    exact sum_congr rfl fun b _ => by
      rw [lintegral_indicator (Deadline.measurable_closed dep r b),setLIntegral_const,one_mul]

/-- Average number of actual interruptions per speaker up to the physical cutoff. -/
def interruptionCount (kn : TightKnobs ℝ) (t : Time) (q : UnifiedSpace H R) : ℝ≥0∞ :=
  (unifiedWorld dep q).accruedOutputs (fun i k => (discontinuityAt
    ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep q) la i) k : ℝ≥0∞)) t

def meanInterruptions (a : Fin R → ℝ) : ℝ :=
  speakerMean fun i => interruptionLimit (c.missed : ℝ) c.discontinuities dep.rate
    (dep.speakerLead i) ((AlgConfig.ofDeployment dep).outBlock i) (a i)

variable {a : Fin R → ℝ}
  (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))

include ha in
omit [Fintype H] [DecidableEq H] in
theorem meanInterruptions_nonneg : 0 ≤ meanInterruptions dep c a := by
  unfold meanInterruptions speakerMean
  rw [foldl_sum_finRange]
  exact div_nonneg (sum_nonneg fun i _ => (limit_bounds dep i c (ha i)).2) (Nat.cast_nonneg _)

omit [Fintype H] [DecidableEq H] pop in
private theorem longRun_sum_bound {ι : Type} {f : ι → Time → ℝ≥0∞} {g : ι → ℝ}
    (hf : ∀ i, longRun (f i) ≤ ENNReal.ofReal (g i)) (s : Finset ι) :
    longRun (fun t => ∑ i ∈ s, f i t) ≤ ∑ i ∈ s, ENNReal.ofReal (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [longRun]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (longRun_add_le _ _).trans (add_le_add (hf i) ih)

omit [Fintype H] [DecidableEq H] pop in
theorem longRun_speakerMean {f : Fin R → Time → ℝ≥0∞} {g : Fin R → ℝ} (hR : 0 < R)
    (hg : ∀ i, 0 ≤ g i) (hf : ∀ i, longRun (f i) ≤ ENNReal.ofReal (g i)) :
    longRun (fun t => invR * ∑ i, f i t) ≤ ENNReal.ofReal (speakerMean g) := by
  unfold speakerMean
  rw [foldl_sum_finRange]
  change _ ≤ ENNReal.ofReal ((∑ i, g i) / (R : ℝ))
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hR), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hg i)]
  exact (longRun_const_mul_le (ENNReal.inv_ne_top.mpr (by exact_mod_cast hR.ne' :
    (R : ℝ≥0∞) ≠ 0)) _).trans (mul_le_mul_right (longRun_sum_bound hf univ) _)

include hk ha in
/-- Full-prior cost driver. Average over devices after charging the
carry-in state and the physical deadline of each receiver separately. -/
theorem interruption_rate (hR : 0 < R) :
    longRun (fun t => ∫⁻ q, interruptionCount dep la c kn t q ∂unifiedMeasure) ≤
      ENNReal.ofReal (meanInterruptions dep c a) := by
  let f (i : Fin R) (t : Time) := ∫⁻ q, stopEnvelope dep i c t q ∂unifiedMeasure
  let g (i : Fin R) := interruptionLimit (c.missed : ℝ) c.discontinuities dep.rate
    (dep.speakerLead i) ((AlgConfig.ofDeployment dep).outBlock i) (a i)
  refine le_trans (b := longRun (fun t => invR * ∑ i, f i t)) ?_ ?_
  · refine drop_constant (preCaptureMean_ne_top dep {c with missed := 1}) fun t => ?_
    have h (q : UnifiedSpace H R) : interruptionCount dep la c kn t q ≤
        invR * ∑ i, stopEnvelope dep i c t q + preCaptureCost dep {c with missed := 1} q := by
      unfold interruptionCount preCaptureCost
      rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep q t),
        World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep q 0)]
      simp only [ENNReal.coe_one,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,
        ← mul_add,← sum_add_distrib]
      exact mul_le_mul_right (sum_le_sum fun i _ => prefix_envelope dep i la c hk q t) _
    refine (lintegral_mono h).trans_eq ?_
    rw [lintegral_add_right _ (measurable_preCaptureCost dep _),
      lintegral_const_mul _ (Finset.measurable_sum univ fun i _ => measurable_stopEnvelope dep i c t),
      lintegral_finsetSum _ fun i _ => measurable_stopEnvelope dep i c t]
    rfl
  · exact longRun_speakerMean hR (fun i => (limit_bounds dep i c (ha i)).2)
      (fun i => stop_rate dep i c (ha i))

end Interruptions

section Credit

local notation "W" p:max => unifiedWorld dep p
local notation "device" p:max => World.speaker (unifiedWorld dep p) r
local notation "cmd" p:max k:max => commandState dep la c hk p r (k+1)

/-- Credit on the actual receiver's commands before the physical deadline
check. Future device times are used only to end the accounting interval. -/
def issuedCredit (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  c.missed * (W p).accruedOutputs
    (fun i k => if commandState dep la c hk p i (k+1) then 1 else 0) t

def erased (p : UnifiedSpace H R) (k : ℕ) : Prop :=
  cmd p k = true ∧ callbackClosed (device p) k = true

/-- Lateness during a commanded mute costs no extra credit. -/
def erasures (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (W p).accruedOutputs
    (fun i k => if erased dep i la c hk p k then 1 else 0) t

def lostCredit (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  c.missed * erasures dep la c hk t p

theorem measurable_issuedCredit (t : Time) : Measurable (issuedCredit dep la c hk t) :=
  measurable_const.mul (measurable_accruedOutputs_indicator dep
    (fun p i k => commandState dep la c hk p i (k+1) = true)
    (fun i k => measurableSet_eq_fun (commandState_measurable dep la c hk i (k+1))
      measurable_const) t)

theorem measurable_erasures (t : Time) : Measurable (erasures dep la c hk t) :=
  measurable_accruedOutputs_indicator dep
    (fun p i k => erased dep i la c hk p k)
    (fun i k => (measurableSet_eq_fun (commandState_measurable dep la c hk i (k+1))
      measurable_const).inter (callbackClosed_set dep i k)) t

theorem measurable_lostCredit (t : Time) : Measurable (lostCredit dep la c hk t) :=
  measurable_const.mul (measurable_erasures dep la c hk t)

private theorem slot_credit (p : UnifiedSpace H R) (k : ℕ) :
    (if cmd p k then 1 else 0 : ℝ≥0∞) =
      ((1 - (outputCheck dep la c hk p r k).minimum : ℕ) : ℝ≥0∞) +
        if erased dep r la c hk p k then 1 else 0 := by
  let f := (unifiedTightSolution dep la c kn).plays (W p) la r
  have he : (f k).isSome = (cmd p k && !callbackClosed (device p) k) :=
    congrFun (commandState_played dep la c hk p r) (k+1)
  rw [InputCheck.mute_eq (outputCheck_agrees dep la c hk p r k)]
  change _ = ((1 - (if f k = none then 1 else 0) : ℕ) : ℝ≥0∞) + _
  unfold erased
  cases hx : cmd p k <;> cases hy : callbackClosed (device p) k <;> cases hz : f k <;>
    simp only [hx,hy,hz,Option.isSome_none,Option.isSome_some,Bool.false_and,Bool.true_and,
      Bool.not_false,Bool.not_true] at he ⊢ <;> simp_all

/-- Exact transfer at each horizon, with the real restart decisions and
transport guard. This needs no independence from the command history. -/
theorem issuedCredit_eq (t : Time) (p : UnifiedSpace H R) :
    issuedCredit dep la c hk t p =
      acceptedCredit dep la c hk t p + lostCredit dep la c hk t p := by
  have ho := unifiedWorld_output_exists dep p t
  simp only [issuedCredit,acceptedCredit,lostCredit,erasures,World.accruedOutputs_eq_sum _ _ ho,
    ← mul_add,← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => slot_credit dep i la c hk p k

omit [Fintype H] in
theorem block_index (p : UnifiedSpace H R) (b j : ℕ) (hj : j < B) :
    (device p).blockOf (b*B+j) = b := by
  have hm := block_mem dep p r b j hj
  have hh := (device p).mem_blockOf (b*B+j)
  exact le_antisymm (Adaptive.block_le hh hm le_rfl) (Adaptive.block_le hm hh le_rfl)

/-- Offset j has at least j/rate additional device seconds of slack.
A negative reserve in exposed represents that extra time. -/
def slotExposure (b j : ℕ) := Deadline.exposed dep r (-((j : ℝ) / dep.rate)) b

omit [Fintype H] in
theorem closed_slot_exposed (p : UnifiedSpace H R) (b j : ℕ) (hj : j < B)
    (h : callbackClosed (device p) (b*B+j) = true) : p ∈ slotExposure dep r b j := by
  rw [callbackClosed,block_index dep r p b j hj,decide_eq_true_eq] at h
  have ht := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r))
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right (b*B) j)) dep.rate_pos.le)).1
  conv_lhs at ht => rw [Nat.cast_add,add_div,add_sub_cancel_left]
  change Real.exp (-maxClockLogRate) * (j / dep.rate) ≤
    (device p).out (b*B+j) - (device p).out (b*B) at ht
  have hu : (device p).out (b*B) ≤ (device p).asked b +
      Real.exp (-maxClockLogRate) * (-(j / dep.rate)) := by linarith only [h,ht]
  rw [outBlock_eq] at hu
  exact hu

/-- Hardware deadline exposures before the end of the callback horizon.
This also bounds omissions in the policy that plays every timely slot. -/
def erasedSlots (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ∑ b ∈ range (horiz r t), ∑ j ∈ range B,
    (slotExposure dep r b j).indicator (fun _ => (1 : ℝ≥0∞)) p

omit [Fintype H] in
theorem measurable_erasedSlots (t : Time) : Measurable (erasedSlots dep r t) :=
  Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun j _ =>
    measurable_const.indicator (Deadline.measurable_exposed dep r (-(j / dep.rate)) b)

private theorem erased_prefix (t : Time) (p : UnifiedSpace H R) :
    (∑ k ∈ range (speakerSampleCount dep p r t),
      if erased dep r la c hk p k then (1 : ℝ≥0∞) else 0) ≤
      erasedSlots dep r t p + speakerSampleCount dep p r 0 := by
  let n := horiz r t
  let I := speakerSampleCount dep p r 0
  let x k : ℝ≥0∞ := if erased dep r la c hk p k then 1 else 0
  have hn : sampleBudget dep t ≤ n * B := by
    rw [outBlock_eq]
    exact count_cover (dep.devBlockSize_pos _) _
  have hK : speakerSampleCount dep p r t ≤ n*B+I :=
    (speaker_count_le_budget dep p r t).trans ((Nat.add_comm ..).le.trans (Nat.add_le_add_right hn _))
  refine (sum_le_sum_of_subset (f := x) (range_mono hK)).trans ?_
  rw [sum_range_add,sum_blocks,erasedSlots]
  refine add_le_add (sum_le_sum fun b _ => ?_) ?_
  · refine sum_le_sum fun j hj => ?_
    unfold x
    split
    next h =>
      rw [Set.indicator_of_mem (closed_slot_exposed dep r p b j (mem_range.mp hj) h.2)]
    · exact zero_le
  · exact (sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) fun i _ => by
      unfold x; split <;> simp).trans_eq (by simp [I])

local notation "slotRate" j:max a:max =>
  firstLateLimit dep.rate (dep.speakerLead r + (j : ℝ) / dep.rate) B a

omit [Fintype H] [DecidableEq H] [TimingSupport pop] in
private theorem slotLimit_eq (a : ℝ) :
    lateSlotLimit dep.rate (dep.speakerLead r) B a =
      ∑ j ∈ range B, slotRate j a := by
  let f (j : ℕ) := slotRate j a
  suffices ∀ n, (List.range n).foldl (fun x j => x + f j) 0 = ∑ j ∈ range n, f j from this B
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.foldl_append,ih,sum_range_succ]; rfl

omit [Fintype H] [DecidableEq H] pop in
private theorem longer_lead {a : ℝ}
    (ha : a ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead r)) (j : ℕ) :
    a ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * (dep.speakerLead r + j / dep.rate)) :=
  ⟨ha.1,ha.2.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)) (Real.exp_pos _).le)⟩

omit [Fintype H] [DecidableEq H] in
private theorem slotRate_nonneg {a : ℝ}
    (ha : a ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead r)) (j : ℕ) :
    0 ≤ slotRate j a := by
  rw [outBlock_eq]
  exact Deadline.firstLate_nonneg dep r (longer_lead dep r ha j)

omit [Fintype H] [DecidableEq H] in
theorem lostCreditLimit_nonneg {a : ℝ}
    (ha : a ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead r)) :
    0 ≤ lostCreditLimit (c.missed : ℝ) dep.rate (dep.speakerLead r) B a := by
  unfold lostCreditLimit
  rw [slotLimit_eq]
  exact mul_nonneg c.missed.coe_nonneg (sum_nonneg fun j _ => slotRate_nonneg dep r ha j)

omit [Fintype H] in
theorem erasedSlots_rate {a : ℝ}
    (ha : a ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead r)) :
    longRun (fun t => ∫⁻ p, (c.missed : ℝ≥0∞) * erasedSlots dep r t p ∂unifiedMeasure) ≤
      ENNReal.ofReal (lostCreditLimit (c.missed : ℝ) dep.rate (dep.speakerLead r) B a) := by
  let f (j : ℕ) (t : Time) := ∑ b ∈ range (horiz r t), unifiedMeasure (slotExposure dep r b j)
  have hf (j : ℕ) : longRun (f j) ≤ ENNReal.ofReal (slotRate j a) := by
    have h := Deadline.exposed_rate dep r (e := -(j / dep.rate)) (a := a)
      (by rw [sub_neg_eq_add]; exact longer_lead dep r ha j)
    rw [sub_neg_eq_add] at h
    rw [outBlock_eq]
    exact h
  change _ ≤ ENNReal.ofReal ((c.missed : ℝ) * lateSlotLimit dep.rate (dep.speakerLead r) B a)
  rw [slotLimit_eq,ENNReal.ofReal_mul c.missed.coe_nonneg,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => slotRate_nonneg dep r ha j)]
  refine le_trans ?_ ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
    (mul_le_mul_right (longRun_sum_bound hf (range B)) _))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [lintegral_const_mul _ (measurable_erasedSlots dep r t),ENNReal.ofReal_coe_nnreal]
  unfold erasedSlots
  have hm (b j : ℕ) : MeasurableSet (slotExposure dep r b j) :=
    Deadline.measurable_exposed dep r _ b
  rw [lintegral_finsetSum _ fun b _ => Finset.measurable_sum _ fun j _ =>
    measurable_const.indicator (hm b j)]
  refine le_of_eq (congrArg (_ * ·) ?_)
  unfold f
  rw [sum_comm (s := range B)]
  refine sum_congr rfl fun b _ => ?_
  rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator (hm b j)]
  exact sum_congr rfl fun j _ => by rw [lintegral_indicator (hm b j),setLIntegral_const,one_mul]

/-- Per speaker-second. For each device its own request lead, block
length, clock bound, FIFO and pause law determine the allowance. -/
def creditLimit (a : Fin R → ℝ) : ℝ :=
  speakerMean fun i => lostCreditLimit (c.missed : ℝ) dep.rate (dep.speakerLead i)
    ((AlgConfig.ofDeployment dep).outBlock i) (a i)

variable {a : Fin R → ℝ}
  (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))

include ha in
-- Only the accounting unit varies here. The receiver always uses c.
private theorem price_erasures (w : Weights) (hR : 0 < R) :
    longRun (fun t => ∫⁻ p, (w.missed : ℝ≥0∞) * erasures dep la c hk t p ∂unifiedMeasure) ≤
      ENNReal.ofReal (creditLimit dep w a) := by
  let f (i : Fin R) (t : Time) :=
    ∫⁻ p, (w.missed : ℝ≥0∞) * erasedSlots dep i t p ∂unifiedMeasure
  refine le_trans (b := longRun (fun t => invR * ∑ i, f i t)) ?_ ?_
  · refine drop_constant (preCaptureMean_ne_top dep w) fun t => ?_
    have h (p : UnifiedSpace H R) : (w.missed : ℝ≥0∞) * erasures dep la c hk t p ≤
        invR * ∑ i, (w.missed : ℝ≥0∞) * erasedSlots dep i t p + preCaptureCost dep w p := by
      unfold erasures preCaptureCost
      rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p t),
        World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p 0)]
      simp only [sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum,
        mul_left_comm (w.missed : ℝ≥0∞) invR,← mul_add,← sum_add_distrib]
      exact mul_le_mul_right (mul_le_mul_right
        (sum_le_sum fun i _ => erased_prefix dep i la c hk t p) _) _
    refine (lintegral_mono h).trans_eq ?_
    have hm (i : Fin R) : Measurable fun p => (w.missed : ℝ≥0∞) * erasedSlots dep i t p :=
      measurable_const.mul (measurable_erasedSlots dep i t)
    rw [lintegral_add_right _ (measurable_preCaptureCost dep _),
      lintegral_const_mul _ (Finset.measurable_sum univ fun i _ => hm i),
      lintegral_finsetSum _ fun i _ => hm i]
    rfl
  · unfold creditLimit
    exact longRun_speakerMean hR (fun i => lostCreditLimit_nonneg dep i w (ha i))
      (fun i => erasedSlots_rate dep i w (ha i))

include ha in
/-- No assumptions on the rate of play, packet delivery, or the
correlation between the proposed schedule and request lateness. -/
theorem lostCredit_rate (hR : 0 < R) :
    longRun (fun t => ∫⁻ p, lostCredit dep la c hk t p ∂unifiedMeasure) ≤
      ENNReal.ofReal (creditLimit dep c a) :=
  price_erasures dep la c hk ha c hR

/-- In slots per speaker-second, independent of the price of a miss. -/
def erasureLimit (a : Fin R → ℝ) : ℝ :=
  speakerMean fun i => lostCreditLimit 1 dep.rate (dep.speakerLead i)
    ((AlgConfig.ofDeployment dep).outBlock i) (a i)

include ha in
theorem erasure_rate (hR : 0 < R) :
    longRun (fun t => ∫⁻ p, erasures dep la c hk t p ∂unifiedMeasure) ≤
      ENNReal.ofReal (erasureLimit dep a) := by
  simpa only [creditLimit,erasureLimit,NNReal.coe_one,ENNReal.coe_one,one_mul] using
    price_erasures dep la c hk ha {c with missed := 1} hR

def issued (t : Time) : ℝ≥0∞ :=
  ∫⁻ p, issuedCredit dep la c hk t p ∂unifiedMeasure

def lost (t : Time) : ℝ≥0∞ :=
  ∫⁻ p, lostCredit dep la c hk t p ∂unifiedMeasure

theorem issued_eq (t : Time) :
    issued dep la c hk t = earned dep la c hk t + lost dep la c hk t := by
  unfold issued earned lost
  simp_rw [issuedCredit_eq]
  exact lintegral_add_right _ (measurable_lostCredit dep la c hk t)

/-- Only replace the accepted credit. All five other costs and
the restart debit use the same physical playback as in jointRate. -/
def issuedRate : ℝ≥0∞ :=
  longRun fun t => silencePrefix dep la c t + charged dep la c kn t - issued dep la c hk t

/-- How much the issued play decisions earn after the physical debits,
before subtracting the credit erased by the device. -/
def issuedMargin : ℝ≥0∞ :=
  liminf (fun t => (issued dep la c hk t - charged dep la c kn t) /
    ENNReal.ofReal t) atTop

include ha in
theorem jointRate_mem (hR : 0 < R) :
    jointRate dep la c hk ∈ Set.Icc (issuedRate dep la c hk)
      (issuedRate dep la c hk + ENNReal.ofReal (creditLimit dep c a)) := by
  let f := fun t => silencePrefix dep la c t + charged dep la c kn t
  refine ⟨limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _),?_⟩
  · dsimp only
    rw [issued_eq]
    exact tsub_le_tsub_left (le_add_right le_rfl) _
  refine le_trans ?_ ((longRun_add_le (fun t => f t - issued dep la c hk t)
    (lost dep la c hk)).trans (add_le_add le_rfl (lostCredit_rate dep la c hk ha hR)))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  refine tsub_le_iff_right.mpr ?_
  rw [add_assoc,add_comm (lost dep la c hk t),← issued_eq]
  exact tsub_le_iff_right.mp le_rfl

include ha in
theorem controller_le_issuedRate (hR : 0 < R) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      issuedRate dep la c hk + ENNReal.ofReal (creditLimit dep c a) :=
  (controller_le_jointRate dep la c hk).trans (jointRate_mem dep la c hk ha hR).2

include ha in
/-- The gap between the two long-run margins is bounded even when
the lower and upper limits occur on different sequences of horizons. -/
theorem savingsMargin_mem (hR : 0 < R) :
    savingsMargin dep la c hk ∈ Set.Icc
      (issuedMargin dep la c hk - ENNReal.ofReal (creditLimit dep c a))
      (issuedMargin dep la c hk) := by
  refine ⟨tsub_le_iff_left.mpr ?_,
    liminf_le_liminf (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)⟩
  · rw [add_comm]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    let δ := ENNReal.ofReal (creditLimit dep c a)
    have he : ∀ᶠ t in atTop, lost dep la c hk t / ENNReal.ofReal t < δ + ε :=
      eventually_lt_of_limsup_lt ((lostCredit_rate dep la c hk ha hR).trans_lt
        (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.coe_ne_zero.mpr hε.ne')))
    unfold issuedMargin savingsMargin
    rw [add_assoc,← liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
    refine liminf_le_liminf ?_
    filter_upwards [he] with t ht
    refine le_trans ?_ (add_le_add le_rfl ht.le)
    rw [← ENNReal.add_div,issued_eq]
    refine ENNReal.div_le_div_right (tsub_le_iff_right.mpr ?_) _
    rw [add_right_comm]
    exact add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl
  · rw [issued_eq]
    exact tsub_le_tsub_right (le_add_right le_rfl) _

include ha in
/-- A sufficient test. Positivity of the net issued credit beyond
the explicit physical price is still an open obligation. -/
theorem below_silence_of_issued (hR : 0 < R)
    (h : ENNReal.ofReal (creditLimit dep c a) < issuedMargin dep la c hk) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c <
      (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost
        unifiedMeasure (unifiedWorld dep) la c :=
  below_silence_of_margin dep la c hk
    (lt_of_lt_of_le (tsub_pos_of_lt h) (savingsMargin_mem dep la c hk ha hR).1)

end Credit

/-- The remaining joint charge. Keep the same slot and internal
break events. At entry keep just the causal command forecast. -/
def remainingCount (e : Exposure) (K : ℕ) : ℝ≥0∞ :=
  if e = .entry then
    ENNReal.ofReal (∑ b ∈ range K, ∫ p, boundaryForecast dep la c hk r b p ∂unifiedMeasure)
  else forecastCount dep la c hk r e K

def remainingBudget (t : Time) : ℝ≥0∞ :=
  invR * ∑ i, ∑ e, fee i e * remainingCount dep i la c hk e (horiz i t)

def latePrice (a : Fin R → ℝ) : ℝ≥0∞ :=
  invR * ∑ i, fee i .entry * ENNReal.ofReal (Deadline.limit dep i (a i))

private def closedBudget (t : Time) : ℝ≥0∞ :=
  invR * ∑ i, fee i .entry * ∑ b ∈ range (horiz i t), unifiedMeasure (Deadline.closed dep i b)

private theorem count_split (e : Exposure) (K : ℕ) :
    forecastCount dep la c hk r e K ≤ remainingCount dep r la c hk e K +
      if e = .entry then ∑ b ∈ range K, unifiedMeasure (Deadline.closed dep r b) else 0 := by
  by_cases h : e = .entry
  · subst e
    simp only [remainingCount,forecastCount,forecastEntries,↓reduceIte]
    exact add_le_add le_rfl (sum_le_sum fun b _ => measure_mono (lateFirst_subset dep r la c hk b))
  · simp only [remainingCount,h,↓reduceIte,add_zero,le_refl]

private theorem split_budget (t : Time) :
    forecastBudget dep la c hk t ≤ remainingBudget dep la c hk t + closedBudget dep c t := by
  unfold forecastBudget remainingBudget closedBudget
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
  let z := ∑ b ∈ range (horiz i t), unifiedMeasure (Deadline.closed dep i b)
  have he : fee i .entry * z = ∑ e, fee i e * (if e = .entry then z else 0) := by
    simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  rw [he,← sum_add_distrib,outBlock_eq]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (count_split dep i la c hk e (horiz i t)) _

variable {a : Fin R → ℝ}
  (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))

include ha in
omit [Fintype H] in
private theorem late_bound : longRun (closedBudget dep c) ≤ latePrice dep c a := by
  by_cases hr : R = 0
  · subst R
    simp [closedBudget,latePrice,longRun]
  let f (i : Fin R) (t : Time) := fee i .entry *
    ∑ b ∈ range (horiz i t), unifiedMeasure (Deadline.closed dep i b)
  have h (s : Finset (Fin R)) : longRun (fun t => ∑ i ∈ s, f i t) ≤
      ∑ i ∈ s, fee i .entry * ENNReal.ofReal (Deadline.limit dep i (a i)) := by
    induction s using Finset.induction_on with
    | empty => simp [longRun]
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      exact (longRun_add_le _ _).trans (add_le_add
        ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
          (mul_le_mul_right (Deadline.closed_rate dep i (ha i)) _)) ih)
  exact (longRun_const_mul_le (ENNReal.inv_ne_top.mpr (by exact_mod_cast hr :
    (R : ℝ≥0∞) ≠ 0)) _).trans (mul_le_mul_right (h univ) _)

include ha in
/-- Price the late residual in both the cost and the comparison that
subtracts the compulsory callback floor, before taking the limsup. -/
theorem separate_late (base debit : Time → ℝ≥0∞) :
    longRun (fun t => base t + forecastBudget dep la c hk t - debit t) ≤
      longRun (fun t => base t + remainingBudget dep la c hk t - debit t) + latePrice dep c a := by
  refine le_trans ?_ ((longRun_add_le _ (closedBudget dep c)).trans
    (add_le_add le_rfl (late_bound dep c ha)))
  refine limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (tsub_le_iff_right.mpr ?_) _)
  rw [add_right_comm]
  refine (add_le_add le_rfl (split_budget dep la c hk t)).trans ?_
  rw [← add_assoc]
  exact add_le_add le_tsub_add le_rfl

/-- Service excess still to be priced after charging late first
commands separately. Keep the floor on the same horizon. -/
def remainingExcess : ℝ≥0∞ :=
  longRun fun t => drift kn * silencePrefix dep la c t + remainingBudget dep la c hk t -
    ∫⁻ p, callbackValue dep c t p ∂unifiedMeasure

include ha in
theorem excessRate_le_device :
    excessRate dep la c hk ≤ remainingExcess dep la c hk + latePrice dep c a :=
  separate_late dep la c hk ha _ _

include ha in
theorem controller_le_device :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      drift kn * (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost
        unifiedMeasure (unifiedWorld dep) la c +
      (longRun (fun t => (∫⁻ p, other dep la c (kn := kn) t p ∂unifiedMeasure) +
        remainingBudget dep la c hk t) + latePrice dep c a) := by
  have h := separate_late dep la c hk ha
    (fun t => ∫⁻ p, other dep la c (kn := kn) t p ∂unifiedMeasure) (fun _ => 0)
  simp only [tsub_zero] at h
  exact (controller_le_risk dep la c hk).trans (add_le_add le_rfl h)

end Price
end Unisono.Solutions.Tight.Bellman.Callback
