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

private theorem measurable_closed (b : ℕ) : MeasurableSet (closed dep r b) :=
  measurableSet_le ((unifiedWorld_measurableWorld dep).out r (b*B))
    ((unifiedWorld_measurableWorld dep).asked r b)

private def spill (δ : ℝ) (b : ℕ) : Set (UnifiedSpace H R) :=
  {p | request dep r p b + δ < pre dep r p b}

private def work (δ : ℝ) (b : ℕ) : Set (UnifiedSpace H R) :=
  closed dep r b \ toMeasurable unifiedMeasure (spill dep r δ b)

private theorem measurable_work (δ : ℝ) (b : ℕ) : MeasurableSet (work dep r δ b) :=
  (measurable_closed dep r b).diff (measurableSet_toMeasurable _ _)

private theorem busy {p : UnifiedSpace H R} {δ : ℝ} {b : ℕ} (h : p ∈ work dep r δ b) :
    slow * dep.speakerLead r - δ ≤ backlog (host dep r p) (request dep r p b + δ) := by
  have hp : pre dep r p b ≤ request dep r p b + δ :=
    not_lt.mp fun he => h.2 (subset_toMeasurable unifiedMeasure (spill dep r δ b) he)
  have hm : (device p).asked b ≤ request dep r p b + δ +
      backlog (host dep r p) (request dep r p b + δ) :=
    handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hp
  have hc : (device p).out (b*B) ≤ (device p).asked b := h.1
  linarith only [lead dep r p b,hc,hm]

private def tail (δ : ℝ) :=
  fpDevCbJitterPow4Mean / δ^4 + fpDevCbJitterPow4Mean / (3 * gap * δ^3)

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

private theorem count_work {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hs : δ = slow * dep.speakerLead r - a) (K : ℕ) :
    let s := min a gap
    (∑ b ∈ range K, unifiedMeasure (work dep r δ b)) ≤
      (∫⁻ p, ENNReal.ofReal (min (K : ℝ) (initial dep r p / s)) ∂unifiedMeasure) +
      ENNReal.ofReal (fpHostPausedLoad * (fast * ((K : ℝ) * D) + δ + s) / s) := by
  intro s
  let f b := (work dep r δ b).indicator (1 : UnifiedSpace H R → ℝ≥0∞)
  have hf (b : ℕ) : Measurable (f b) :=
    measurable_const.indicator (measurable_work dep r δ b)
  have he (b : ℕ) : unifiedMeasure (work dep r δ b) = ∫⁻ p, f b p ∂unifiedMeasure :=
    (lintegral_indicator_one (measurable_work dep r δ b)).symm
  rw [sum_congr rfl (fun b _ => he b),← lintegral_finsetSum _ (fun b _ => hf b)]
  refine le_trans ?_ (unified_hostPaused_busy_blocks_lintegral_le (dep.host r)
    («D» := D) (tBase := request dep r)
    (div_pos (Nat.cast_pos.mpr (dep.devBlockSize_pos _)) dep.rate_pos) ha hδ.le
    (measurable_requestAt dep r) (fun b _ _ => clocks dep r b) (spacing dep r)
    (initial_measurable dep r) (initial_le dep r) K)
  refine lintegral_mono fun p => ?_
  rw [card_filter,Nat.cast_sum]
  refine sum_le_sum fun b _ => ?_
  by_cases hw : p ∈ work dep r δ b
  · have hb : a ≤ backlog (host dep r p) (request dep r p b + δ) := by
      simpa only [hs,sub_sub_cancel] using busy dep r hw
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
private theorem affine {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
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
  have h := fpDevCbJitterPow4Mean_nonneg (population := pop)
  have := dep.rate_pos
  have := dep.devBlockSize_pos (some (dep.device r))
  unfold tail
  positivity

private theorem count_closed {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hs : δ = slow * dep.speakerLead r - a) (t : Time) :
    let s := min a gap
    let K := horizon dep r t
    (∑ b ∈ range K, unifiedMeasure (closed dep r b)) ≤ startup dep r s t +
      ENNReal.ofReal ((K : ℝ)*tail dep r δ) +
      ENNReal.ofReal ((K : ℝ)*(fpHostPausedLoad * (fast * D) / s) +
        fpHostPausedLoad * (δ + s) / s) := by
  intro s K
  have hc (b : ℕ) : unifiedMeasure (closed dep r b) ≤
      ENNReal.ofReal (tail dep r δ) + unifiedMeasure (work dep r δ b) := by
    let S := toMeasurable unifiedMeasure (spill dep r δ b)
    rw [← measure_inter_add_sdiff (closed dep r b) (measurableSet_toMeasurable _ (spill dep r δ b))]
    refine add_le_add ((measure_mono (Set.inter_subset_right (s := closed dep r b)
      (t := S))).trans ?_) le_rfl
    unfold S
    rw [measure_toMeasurable]
    exact spill_bound dep r hδ b
  refine (sum_le_sum (s := range K) fun b _ => hc b).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [add_assoc (startup dep r s t),add_left_comm (startup dep r s t)]
  refine add_le_add le_rfl ?_
  rw [show (K : ℝ)*(fpHostPausedLoad * (fast * D) / s) + fpHostPausedLoad * (δ+s)/s =
      fpHostPausedLoad * (fast * (K * D) + δ + s) / s by ring]
  exact count_work dep r ha hδ hs K

/-- The nominal device rate is always available as a ceiling. This
matters for very short lead times, where the moment bound can exceed it. -/
def limit (a : ℝ) :=
  let prices := firstLateRates dep.rate (dep.speakerLead r) B a
  min tick (prices.1 + prices.2)

omit [DecidableEq H] [TimingSupport pop] in
private theorem limit_eq (a : ℝ) :
    let s := min a gap
    limit dep r a = min tick (tick * tail dep r (slow * dep.speakerLead r - a) +
      tick * (fpHostPausedLoad * (fast * D) / s)) := by
  intro s
  have three : (AlgScalar.ofNat 3 : ℝ) = 3 := by
    change ((3 : ℕ) : ℝ) = 3
    norm_num
  unfold limit firstLateRates
  rw [maxClockLogRateK_eq,three]
  let δ := slow * dep.speakerLead r - a
  change min tick (tick * (fpDevCbJitterPow4Mean / (δ*δ*(δ*δ)) +
    fpDevCbJitterPow4Mean / (3 * gap * (δ*δ*δ))) + tick * (fpHostPausedLoad * (fast * D) / s)) = _
  rw [show δ*δ*(δ*δ) = δ^4 by ring,show δ*δ*δ = δ^3 by ring]
  rfl

/-- Full-prior count per second of blocks missing their first deadline.
The split is an analysis variable in seconds, independent of the policy. -/
theorem closed_rate {a : ℝ} (ha : a ∈ Set.Ioo 0 (slow * dep.speakerLead r)) :
    longRun (fun t => ∑ b ∈ range (horizon dep r t), unifiedMeasure (closed dep r b)) ≤
      ENNReal.ofReal (limit dep r a) := by
  let δ := slow * dep.speakerLead r - a
  let s := min a gap
  have hδ : 0 < δ := sub_pos.mpr ha.2
  rw [limit_eq,ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · have h := affine dep r zero_le_one 0
    simp only [mul_one,add_zero,ENNReal.ofReal_natCast] at h
    refine le_trans ?_ h
    refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := range (horizon dep r t)) (g := fun _ => (1 : ℝ≥0∞))
        fun b _ => (show unifiedMeasure (closed dep r b) ≤ 1 from prob_le_one))
  have hs : 0 < s := lt_min ha.1 (mul_pos (div_pos (Nat.cast_pos.mpr (dep.devBlockSize_pos _))
    dep.rate_pos) (Real.exp_pos _))
  have hw : 0 ≤ fpHostPausedLoad * (fast * D) / s :=
    div_nonneg (mul_nonneg fpHostPausedLoad_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le))) hs.le
  have hc := affine dep r (tail_nonneg dep r hδ) 0
  simp only [add_zero] at hc
  have hp := affine dep r hw (fpHostPausedLoad * (δ+s) / s)
  have ht : 0 ≤ tick := div_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
    (Nat.cast_nonneg _)
  rw [ENNReal.ofReal_add (mul_nonneg ht (tail_nonneg dep r hδ)) (mul_nonneg ht hw)]
  refine le_trans ?_ ((longRun_add_le _ _).trans
    (add_le_add ((longRun_add_le (startup dep r s) _).trans
      ((add_le_add (startup_zero dep r s).le hc).trans_eq (zero_add _))) hp))
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (count_closed dep r ha.1 hδ rfl t) _)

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
