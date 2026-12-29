-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.DeliveryEstimate
public import Unisono.Bellman.Refill
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable

/-!
# Price a timer decision with consecutive receipts

Count missed deadlines for both commands on the same sequence of
receipts. Condition their signed difference on the retained sender state.
The alternative can change subsequent actions. Its actual continuation
is priced separately.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer.Receipts

open MeasureTheory Filter Finset Selection
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

section Receipts
variable {m : ℝ} (a : ℕ → Bool)

private theorem scan_succ (m : ℝ) (n : ℕ) :
    receiptScan m a (n+1) =
      if a n then receiptScan m a n + m else receiptScan m a n := by
  rw [receiptScan,List.range_succ,List.foldl_append]
  rfl

theorem scan_eq (m : ℝ) (n : ℕ) :
    receiptScan m a n = Gap.optimum m a n := by
  induction n with
  | zero =>
    rw [Gap.optimum,Gap.occurrences,range_zero,sum_empty,mul_zero]
    rfl
  | succ n ih =>
    rw [scan_succ,ih,Gap.optimum,Gap.optimum,Gap.occurrences,Gap.occurrences,sum_range_succ,mul_add]
    split <;> simp only [mul_one,mul_zero,add_zero]

/-- The forward scan attains the binary play/mute floor on the
given deadlines. -/
theorem scan_least (hm : 0 ≤ m) (n : ℕ) :
    IsLeast (Gap.paid m n '' {x | Gap.feasible a n x}) (receiptScan m a n) := by
  rw [scan_eq]
  exact Gap.isLeast a n hm

end Receipts

section Prices
variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ]
  (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (old st : AlgState H R ℝ)
  (a : Fin R → ℕ → ℕ → Bool) (n : ℕ)

local notation "alt" => timerProposal cfg p old st
local notation "i" => fun r => timerBin p r st.levels
local notation "j" => fun r => timerBin p r (alt)

/-- The empty table charges the same default service fee to each
schedule. That fee cancels, leaving timing and motion costs. -/
def fixedGain : ℝ :=
  gainAtRows cfg p old st (alt) (fun _ => [])

omit [DecidableEq H] pop in
private theorem fold_change (u v : Fin R → ℕ) (f : Fin R → ℕ → ℝ) :
    (List.finRange R).foldl (fun x r => if u r == v r then x
      else sAdd x (sSub (f r (u r)) (f r (v r)))) s0 =
        ∑ r, (f r (u r) - f r (v r)) := by
  rw [← foldl_sum_finRange]
  congr 1
  funext x r
  by_cases h : u r = v r
  · simp only [h,beq_self_eq_true,↓reduceIte]
    exact (add_eq_left.mpr (sub_self _)).symm
  rw [ite_eq_right (by simpa only [beq_iff_eq] using h)]
  rfl

def blockPrice (r : Fin R) (k : ℕ) : ℝ :=
  receiptScan (receiptPrice cfg p st.lastTarget k) (a r k) n / ((max 1 n : ℕ) : ℝ)

/-- Exact cancellation of the two original service prices. At the
tested commands no empirical delivery charge or prior charge survives
in addition to the observed miss price. -/
theorem gain_eq (hs : 0 ≤ p.weights.sync) :
    receiptGain cfg p old st a n = fixedGain cfg p old st +
      (∑ r, (blockPrice cfg p st a n r ((i) r) - blockPrice cfg p st a n r ((j) r))) /
        ((max 1 R : ℕ) : ℝ) := by
  let f := fun r => speakerMissFactor cfg p st.edges st.lastTarget r (decisionStats p old st r)
  let raw := fun r k => gridPenalty cfg p * ((f r).getD k 1 - 1)
  let change := fun r k =>
    receiptAdjustment cfg p st.lastTarget k ((f r).getD k 1) (a r k) n
  let u := fun r => raw r ((i) r) - raw r ((j) r)
  let v := fun r => change r ((i) r) - change r ((j) r)
  let D := ((max 1 R : ℕ) : ℝ)
  have h : timerGain cfg p old st (alt) - gainAtRows cfg p old st (alt) (fun _ => []) =
      (∑ r, u r) / D := by
    have h₀ := timerGain_error cfg p old st (alt) (fun _ => []) hs
    simp only [List.getD_nil] at h₀
    exact h₀
  have hv (r : Fin R) : u r + v r =
      blockPrice cfg p st a n r ((i) r) - blockPrice cfg p st a n r ((j) r) := by
    let P := gridPenalty cfg p
    let T := blockPrice cfg p st a n r
    change P * ((f r).getD ((i) r) 1 - 1) - P * ((f r).getD ((j) r) 1 - 1) +
      ((T ((i) r) - P * (f r).getD ((i) r) 1) - (T ((j) r) - P * (f r).getD ((j) r) 1)) =
      T ((i) r) - T ((j) r)
    ring
  have hv' := fold_change (i) (j) change
  change _ = ∑ r, v r at hv'
  change timerGain cfg p old st (alt) +
    (List.finRange R).foldl (fun x r => if (i) r == (j) r then x
      else sAdd x (sSub (change r ((i) r)) (change r ((j) r)))) s0 / D =
    gainAtRows cfg p old st (alt) (fun _ => []) + _ / D
  simp_rw [hv',← hv]
  rw [sum_add_distrib,add_div,← h]
  abel

end Prices

private theorem measurable_scan {Ω : Type} [MeasurableSpace Ω] {m : Ω → ℝ}
    {a : Ω → ℕ → Bool} (hm : Measurable m) (ha : ∀ k, MeasurableSet {p | a p k}) (n : ℕ) :
    Measurable (fun p => receiptScan (m p) (a p) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp_rw [scan_succ]
    exact Measurable.ite (ha n) (ih.add hm) ih

private theorem measurable_accumulate {Ω : Type} [MeasurableSpace Ω] {R : ℕ}
    {i j : Fin R → Ω → ℕ} {f : Fin R → Ω → ℕ → ℝ}
    (h : ∀ r, Measurable (i r) ∧ Measurable (j r) ∧ ∀ k, Measurable fun p => f r p k)
    (l : List (Fin R)) {v : Ω → ℝ} (hv : Measurable v) :
    Measurable fun p => l.foldl (fun x r => if i r p == j r p then x else
      x + (f r p (i r p) - f r p (j r p))) (v p) := by
  induction l generalizing v with
  | nil => exact hv
  | cons r l ih =>
    obtain ⟨hi,hj,hf⟩ := h r
    have ha : Measurable (Function.uncurry (f r)) := measurable_from_prod_countable_left hf
    simp only [List.foldl_cons,beq_iff_eq] at ih ⊢
    exact ih (Measurable.ite (measurableSet_eq_fun hi hj) hv (hv.add
      ((ha.comp (measurable_id.prodMk hi)).sub (ha.comp (measurable_id.prodMk hj)))))

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]
  [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "M" => (c.missed : ℝ) * dep.rate

section Replay
variable (b n : ℕ)
local notation "F" => memory dep la c hk b
local notation "kept" => retained dep la c (kn := kn) ∘ view dep la c hk b

/-- For each speaker and grid point, test the successive source blocks
after this handover against the first held copy, including repairs. -/
def closed (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) (j k : ℕ) : Bool :=
  if ready dep la c kn b r k j p then false else true

private def correction (r : Fin R) (p : UnifiedSpace H R) (j : ℕ) : ℝ :=
  let u := (kept) p
  let row := speakerMissFactor (cfg) (tp) u.2.edges u.2.lastTarget r (decisionStats (tp) u.1 u.2 r)
  receiptAdjustment (cfg) (tp) u.2.lastTarget j (row.getD j s1) (closed dep la c b kn p r j) n

private theorem correction_measurable (r : Fin R) (j : ℕ) :
    Measurable fun p => correction dep la c hk b n r p j := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm : Measurable[(F)] (kept) := comap_measurable _
  have ho := hm.mono ((memory_le dep la c hk b).trans (history_le dep la c hk b)) le_rfl
  obtain ⟨hr,hs⟩ := measurable_timerEntry (cfg) (tp) r j
  have ha (k : ℕ) : MeasurableSet {p | closed dep la c b kn p r j k} := by
    simpa only [closed,ite_eq_right_iff,Bool.false_eq_true,imp_false,Set.compl_ofPred] using
      (ready_measurable dep la c kn b r k j).compl
  have h := measurable_scan
    ((measurable_const (a := forecastMissPrice (cfg) (tp))).mul (hs.comp ho)) ha n
  exact (h.div_const _).sub (measurable_const.mul (hr.comp ho))

theorem posted_measurable :
    Measurable[(F)] fun p => Refill.pricedGain dep la c (kn := kn) ((kept) p) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm : Measurable[(F)] (kept) := comap_measurable _
  exact (measurable_timerGain (cfg) (tp)).comp hm

theorem gain_measurable :
    Measurable fun p => receiptGain (cfg) (tp) ((kept) p).1 ((kept) p).2
      (closed dep la c b kn p) n := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have ht (r : Fin R) := tests_observable dep la c hk b r
  have he := measurable_accumulate (i := issuedBin dep la c hk b) (j := proposedBin dep la c hk b)
    (f := correction dep la c hk b n) (fun r =>
      ⟨(ht r).1.mono hu le_rfl,(ht r).2.1.mono hu le_rfl,correction_measurable dep la c hk b n r⟩)
    (List.finRange R) (measurable_const (a := (0 : ℝ)))
  exact ((posted_measurable dep la c hk b).mono hu le_rfl).add (he.div_const _)

/-- Signed replay label. Only active commitments have an opportunity.
Clipping is symmetric so a harmful change counts against a useful one
when neither can be identified from the retained observations. -/
def signal (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := (kept) p
    receiptSignal (M) (receiptGain (cfg) (tp) u.1 u.2 (closed dep la c b kn p) n)
  else 0

/-- Signed prediction from the implemented timer including the reserve. -/
def posted (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    receiptSignal (M) (Refill.pricedGain dep la c (kn := kn) ((kept) p))
  else 0

def response : UnifiedSpace H R → ℝ := unifiedMeasure[signal dep la c hk b n | (F)]

omit [DecidableEq H] [Fintype H] pop in
private theorem limit_nonneg : 0 ≤ (M) := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le

omit [DecidableEq H] [Fintype H] pop in
private theorem clip_bound (g : ℝ) : |receiptSignal (M) g| ≤ (M) := by
  have h := limit_nonneg dep c
  exact abs_le.mpr ⟨le_max_left ..,max_le ((neg_nonpos.mpr h).trans h) (min_le_left ..)⟩

theorem signal_bound (p : UnifiedSpace H R) :
    |signal dep la c hk b n p| ≤ if active dep la c hk b p then (M) else 0 := by
  unfold signal
  split
  · exact clip_bound ..
  exact (abs_zero : |(0 : ℝ)| = 0).le

theorem signal_mem : MemLp (signal dep la c hk b n) 2 unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm : Measurable (signal dep la c hk b n) :=
    Measurable.ite (hu _ (active_observable dep la c hk b))
      (measurable_const.max (measurable_const.min (gain_measurable dep la c hk b n))) measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable (M) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (signal_bound dep la c hk b n p).trans ?_
  split
  · exact le_rfl
  exact limit_nonneg dep c

theorem posted_observable : Measurable[(F)] (posted dep la c hk b) :=
  Measurable.ite (active_observable dep la c hk b)
    (measurable_const.max (measurable_const.min (posted_measurable dep la c hk b))) measurable_const

theorem posted_mem : MemLp (posted dep la c hk b) 2 unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm := (posted_observable dep la c hk b).mono hu le_rfl
  refine MemLp.of_bound hm.aestronglyMeasurable (M) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  unfold posted
  split
  · exact clip_bound ..
  rw [abs_zero]
  exact limit_nonneg dep c

/-- The first error is irreducible at this information level. The
second is the sender's excess error for this particular window. -/
theorem prediction_mse :
    let y := signal dep la c hk b n
    let q := response dep la c hk b n
    let x := posted dep la c hk b
    mse y x = mse y q + mse q x :=
  projection_mse ((memory_le dep la c hk b).trans (history_le dep la c hk b))
    (signal_mem dep la c hk b n) (posted_observable dep la c hk b).stronglyMeasurable
    (posted_mem dep la c hk b)

/-- Exact decision regret against the best deadline switch based on the
retained information. Ties keep the issued command. -/
theorem sign_regret :
    let y := signal dep la c hk b n
    let q := response dep la c hk b n
    let x := posted dep la c hk b
    (∀ A, MeasurableSet[(F)] A → (∫ p in A, y p ∂unifiedMeasure) ≤ opportunity q) ∧
      opportunity q - (∫ p in prefer x, y p ∂unifiedMeasure) =
        ∫ p, wrongSign q x p ∂unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi := (signal_mem dep la c hk b n).integrable (by norm_num)
  exact ⟨(best_selection hu hi).2,selection_error hu hi
    (posted_observable dep la c hk b).stronglyMeasurable⟩

theorem response_le : response dep la c hk b n ≤ᵐ[unifiedMeasure]
    (fun p => if active dep la c hk b p then (M) else 0) := by
  let cap := fun p => if active dep la c hk b p then (M) else 0
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm : Measurable[(F)] cap :=
    Measurable.ite (active_observable dep la c hk b) measurable_const measurable_const
  have hi : Integrable cap unifiedMeasure :=
    (integrable_const (M)).indicator (hu _ (active_observable dep la c hk b))
  have h := condExp_mono (m := F) ((signal_mem dep la c hk b n).integrable (by norm_num))
    hi (Eventually.of_forall fun p => (le_abs_self _).trans (signal_bound dep la c hk b n p))
  rw [condExp_of_stronglyMeasurable hu hm.stronglyMeasurable hi] at h
  exact h

end Replay

/-- Positive part after projection. Cap pointwise to avoid relying on a
choice of version on null histories. -/
def estimate (n : ℕ) : Refill.Estimate dep la c hk where
  read b p := max 0 (min (if active dep la c hk b p then (M) else 0)
    (response dep la c hk b n p))
  observable b := measurable_const.max ((Measurable.ite (active_observable dep la c hk b)
    measurable_const measurable_const).min stronglyMeasurable_condExp.measurable)
  bounds b p := by
    refine ⟨le_max_left .., max_le ?_ (min_le_left ..)⟩
    split
    · exact limit_nonneg dep c
    exact le_rfl

variable (n : ℕ)
local notation "Q" => estimate dep la c hk n

section SelectionCost
variable (b : ℕ) (e : ℝ≥0)
local notation "F" => memory dep la c hk b
local notation "y" => signal dep la c hk b n

theorem read_eq : (Q).read b =ᵐ[unifiedMeasure] fun p => max 0 (response dep la c hk b n p) := by
  filter_upwards [response_le dep la c hk b n] with p hp
  exact congrArg (max 0) (min_eq_right hp)

/-- The opportunity charged in the Bellman comparison is exactly the
best expected gain on the clipped replay label for this information. -/
theorem price_eq :
    Refill.predicted dep la c hk (Q) b e =
      ENNReal.ofReal ((e : ℝ) * opportunity (response dep la c hk b n)) := by
  unfold Refill.predicted Refill.scaled opportunity
  rw [integral_const_mul,integral_congr_ae (read_eq dep la c hk n b)]

/-- Bound the regret of the posted decision by a quantity observable
from one transport replay per world. The upper bound also pays for
hindsight about future receipts. -/
theorem sign_regret_le_replay :
    let observedGain := signal dep la c hk b n
    let q := response dep la c hk b n
    let x := posted dep la c hk b
    (∫ p, wrongSign q x p ∂unifiedMeasure) ≤ ∫ p, wrongSign observedGain x p ∂unifiedMeasure := by
  intro observedGain q x
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi := (signal_mem dep la c hk b n).integrable (by norm_num)
  have ha : MeasurableSet (prefer x) :=
    hu _ (prefer_measurable (posted_observable dep la c hk b).stronglyMeasurable)
  rw [← (sign_regret dep la c hk b n).2]
  simp_rw [error_eq (z := observedGain) (r := x)]
  rw [integral_sub (opportunity_integrable hi) (hi.indicator ha),integral_indicator ha]
  exact sub_le_sub (opportunity_le hu hi) le_rfl

/-- Price the optimal retained-state opportunity by the value of
following the posted sign and the cost of sign errors. A harmful
switch is a negative contribution to the first expectation. -/
theorem price_split :
    let observedGain := signal dep la c hk b n
    let q := response dep la c hk b n
    let x := posted dep la c hk b
    Refill.predicted dep la c hk (Q) b e =
      ENNReal.ofReal ((e : ℝ) * ((∫ p in prefer x, observedGain p ∂unifiedMeasure) +
        ∫ p, wrongSign q x p ∂unifiedMeasure)) := by
  rw [price_eq,sub_eq_iff_eq_add'.mp (sign_regret dep la c hk b n).2]

def replayCharge : ℝ≥0∞ := ENNReal.ofReal ((e : ℝ) * opportunity (y))

theorem price_le_replay :
    Refill.predicted dep la c hk (Q) b e ≤ replayCharge dep la c hk n b e := by
  rw [price_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (opportunity_le ((memory_le dep la c hk b).trans (history_le dep la c hk b))
      ((signal_mem dep la c hk b n).integrable (by norm_num))) e.coe_nonneg)

/-- Compare with the full five-objective continuation, allowing all
future decisions to change. Only positive residuals can defeat the
charge. No restriction is placed on those continuations' performance. -/
theorem shortfall_le_paired (L : ℝ≥0) (N : ℕ) (π τ : Policy dep la c kn) :
    Refill.shortfall dep la c hk (Q) b L N e π τ ≤
      ENNReal.ofReal (opportunity (difference dep la c L N π τ - (e : ℝ) • (y))) := by
  let d := difference dep la c L N π τ
  let r := unifiedMeasure[d | (F)]
  let s := Refill.scaled dep la c hk (Q) b e
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hd : Integrable d unifiedMeasure := (difference_memLp dep la c L N π τ).integrable (by norm_num)
  have hy : Integrable ((e : ℝ) • (y)) unifiedMeasure :=
    ((signal_mem dep la c hk b n).integrable (by norm_num)).const_mul _
  have hr : Integrable r unifiedMeasure := integrable_condExp
  have hs : Integrable s unifiedMeasure := Refill.scaled_integrable ..
  have hn : 0 ≤ opportunity (-r) := integral_nonneg fun _ => le_max_left ..
  refine ENNReal.ofReal_le_ofReal ((sub_le_self (opportunity (r - s)) hn).trans
    (le_trans ?_ (opportunity_le hu (hd.sub hy))))
  refine integral_mono_ae (opportunity_integrable (hr.sub hs))
    (opportunity_integrable integrable_condExp) ?_
  filter_upwards [condExp_sub hd hy (F),condExp_smul (μ := unifiedMeasure) (e : ℝ) (y) (F),
    read_eq dep la c hk n b] with p hsub hmul he
  apply max_le_max le_rfl
  rw [hsub,Pi.sub_apply,Pi.sub_apply,hmul]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ((le_max_right ..).trans_eq he.symm)
    e.coe_nonneg)

/-- Replace the two-command component of the actual between-handover
comparison. All decisions outside the menu, receiver settlement and
positive continuation error remain. -/
theorem between_le_receipts (L : ℝ≥0) (N : ℕ) :
    let D := fun i => receiverDebit dep la c L N i (live dep la c hk)
    betweenLoss dep la c L N hk b ≤
      parts dep la c hk b L N (Refill.posteriorTail dep la c hk (Q) b L N e) +
        replayCharge dep la c hk n b e + (D (b+1) - D b) := by
  exact (betweenLoss_le_receiver dep la c L N hk b).trans (add_le_add
    ((Refill.parts_bounds dep la c hk (Q) b L N e).2.trans
      (add_le_add le_rfl (price_le_replay dep la c hk n b e))) le_rfl)

end SelectionCost

/-- Total charge at the same exposure used by the continuation
comparison. Prefixes with no commitment contribute zero. -/
def budget (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ∑ b ∈ range B, replayCharge dep la c hk n b (exposure dep kn B α)

theorem budget_le (B : ℕ) (α : ℝ≥0) :
    budget dep la c hk n B α ≤ ENNReal.ofReal ((α : ℝ) * (M)) := by
  let e := exposure dep kn B α
  let f := fun b p => max 0 (signal dep la c hk b n p)
  have hf (b : ℕ) : Integrable (fun p => (e : ℝ) * f b p) unifiedMeasure :=
    (opportunity_integrable ((signal_mem dep la c hk b n).integrable (by norm_num))).const_mul _
  have hp (b : ℕ) (p : UnifiedSpace H R) : 0 ≤ (e : ℝ) * f b p :=
    mul_nonneg e.coe_nonneg (le_max_left ..)
  have hs (p : UnifiedSpace H R) := exposure_sum dep la c hk p B α
    (err := fun b => f b p) (limit_nonneg dep c) (fun b => (max_le (abs_nonneg _)
      (le_abs_self _)).trans (signal_bound dep la c hk b n p))
  have h := integral_mono (integrable_finsetSum (range B) fun b _ => hf b)
    (integrable_const ((α : ℝ) * (M))) hs
  rw [integral_const,probReal_univ,one_smul] at h
  have he := ENNReal.ofReal_le_ofReal h
  rw [integral_finsetSum _ (fun b _ => hf b),
    ENNReal.ofReal_sum_of_nonneg (fun b _ => integral_nonneg (hp b))] at he
  simp_rw [integral_const_mul] at he
  exact he

/-- Every horizon uses its own receiver and continuation settlement.
The receipt budget is uniformly bounded before taking either limit. -/
theorem excess_le_receipts {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun N => Refill.remaining dep la c hk (Q) l N α +
        budget dep la c hk n (handoversThrough (cfg) N) α) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  refine (excess_le_receiver_decisions dep la c hk hτ).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun l => add_le_add ?_ le_rfl)
  refine limsup_le_limsup (Eventually.of_forall fun N => ?_)
  exact (Refill.residual_bounds dep la c hk (Q) l N α).2.trans
    (add_le_add le_rfl (sum_le_sum fun b _ => price_le_replay dep la c hk n b _))

end Unisono.Solutions.Tight.Bellman.Timer.Receipts
