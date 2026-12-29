-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Experience
public import Unisono.Bellman.Review

/-!
# Price a sender timer using independent training worlds

Keep the reference continuations separate from the two optimizations in
the actual timer menu. The estimator pays for lost information, pooling
across timers and sampling. The price of changing the continuations,
including the part beyond the training cap, remains explicit.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer.Learning

open MeasureTheory Filter Finset Selection Experience
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  [Fintype H]

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "params" => tightParamsOfDeployment dep la c kn
local notation "M" => (c.missed : ℝ) * dep.rate

section Sender
variable (j : ℕ)

/-- The two sign tests are evaluated before the label is available. -/
def key (p : UnifiedSpace H R) : Cell :=
  let flow := if active dep la c hk j p then (Review.reviewAt dep la c hk j p).flow else 0
  cell flow (Review.score dep la c hk j p)

omit [Fintype H] [DecidableEq H] pop in
private theorem sign_measurable {u : MeasurableSpace (UnifiedSpace H R)}
    {f : UnifiedSpace H R → ℝ} (hf : Measurable[u] f) :
    Measurable[u] fun p => decide (0 < f p) := by
  rw [show (fun p => decide (0 < f p)) = fun p => if 0 < f p then true else false by
    funext p; by_cases h : 0 < f p <;> simp [h]]
  exact Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const

theorem key_observable : Measurable[memory dep la c hk j] (key dep la c hk j) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let st := retained dep la c (kn := kn) ∘ view dep la c hk j
  have hm : Measurable[memory dep la c hk j] st := comap_measurable _
  have hf : Measurable[memory dep la c hk j] (fun p =>
      if active dep la c hk j p then (Review.reviewAt dep la c hk j p).flow else 0) :=
    Measurable.ite (active_observable dep la c hk j)
    ((measurable_bufferReview_prices (cfg) (params)).2.comp hm) (measurable_const (a := (0 : ℝ)))
  exact (sign_measurable hf).prodMk (sign_measurable (Review.score_observable dep la c hk j))

/-- A fitted table on a new world is still a function of the sender's retained state. -/
theorem choose_observable (t : Table ℝ) :
    MeasurableSet[memory dep la c hk j] {p | t.choose (key dep la c hk j p)} :=
  (measurableSet_singleton true).preimage ((measurable_of_countable t.choose).comp
    (key_observable dep la c hk j))

variable (L : ℝ≥0) (n : ℕ) (e : ℝ≥0) (π τ : ℕ → Policy dep la c kn)

/-- The reference is the actual six-price difference between a pair of
admitted continuations. It is not assumed to be an optimizing pair. -/
def label (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk j p then
    mark e (M) (difference dep la c L n (π j) (τ j) p)
  else 0

theorem label_bound (p : UnifiedSpace H R) :
    |label dep la c hk j L n e π τ p| ≤
      if active dep la c hk j p then (e : ℝ) * (M) else 0 := by
  have hn := mul_nonneg e.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
  unfold label
  split
  · exact abs_le.mpr ⟨le_max_left .., max_le ((neg_nonpos.mpr hn).trans hn) (min_le_left ..)⟩
  exact abs_zero.le

theorem label_mem : MemLp (label dep la c hk j L n e π τ) 2 unifiedMeasure := by
  have hd := (difference_memLp dep la c L n (π j) (τ j)).aemeasurable
  have ha := ((memory_le dep la c hk j).trans (history_le dep la c hk j)) _
    (active_observable dep la c hk j)
  have hm : AEMeasurable (label dep la c hk j L n e π τ) unifiedMeasure := by
    have hm' : AEMeasurable (fun p => mark (e : ℝ) (M) (difference dep la c L n (π j) (τ j) p))
        unifiedMeasure := aemeasurable_const.max (aemeasurable_const.min hd)
    have he : label dep la c hk j L n e π τ = {p | active dep la c hk j p}.indicator
        (fun p => mark (e : ℝ) (M) (difference dep la c L n (π j) (τ j) p)) := by
      funext p
      simp only [label,Set.indicator,Set.mem_ofPred_eq]
    rw [he]
    exact hm'.indicator ha
  refine MemLp.of_bound hm.aestronglyMeasurable (e * (M)) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (label_bound dep la c hk j L n e π τ p).trans ?_
  split
  · exact le_rfl
  exact mul_nonneg e.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)

end Sender

section Training
variable (L : ℝ≥0) (n : ℕ) (α : ℝ≥0) (π τ : ℕ → Policy dep la c kn)
local notation "B" => handoversThrough (cfg) n
local notation "e" => exposure dep kn (B) α
local notation "Y" => fun j => label dep la c hk j L n (e) π τ

def mass (k : Cell) (p : UnifiedSpace H R) : ℝ :=
  ∑ j ∈ range (B), if key dep la c hk j p = k then (Y) j p else 0

local notation "D" => mass dep la c hk L n α π τ

/-- The pathwise exposure budget applies once for the whole table, not
once per cell. No independence among timers is needed. -/
theorem mass_bound (p : UnifiedSpace H R) : ∑ k, |(D) k p| ≤ α * (M) := by
  unfold mass
  refine (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine exposed_sum dep la c hk p (B) α (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) ?_
  intro j
  simp only [abs_ite, abs_zero, sum_ite_eq, mem_univ, ite_true]
  exact label_bound dep la c hk j L n (e) π τ p

theorem mass_mem (k : Cell) : MemLp ((D) k) 2 unifiedMeasure := by
  unfold mass
  refine memLp_finsetSum _ fun j _ => ?_
  have ha := ((memory_le dep la c hk j).trans (history_le dep la c hk j)) _
    ((measurableSet_singleton k).preimage (key_observable dep la c hk j))
  have he : (fun p => if key dep la c hk j p = k then (Y) j p else 0) =
      (key dep la c hk j ⁻¹' {k}).indicator ((Y) j) := by
    funext p
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
  rw [he]
  exact (label_mem dep la c hk j L n (e) π τ).indicator ha.nullMeasurableSet

/-- Stream all the draws through the four registers of the executable. -/
def table {N : ℕ} (w : Fin N → UnifiedSpace H R) : Table ℝ :=
  fit (List.ofFn fun i : Fin N => List.ofFn fun j : Fin (B) =>
    (key dep la c hk j (w i), (Y) j (w i))).flatten

theorem table_read {N : ℕ} (w : Fin N → UnifiedSpace H R) (k : Cell) :
    (table dep la c hk L n α π τ w).read k = total ((D) k) N w := by
  simp only [table,fit_read,List.map_flatten,List.map_ofFn,List.sum_flatten,List.sum_ofFn,
    Function.comp_def,total,mass,sum_range]

theorem sampling_uniform (N : ℕ) :
    sampling unifiedMeasure N (D) ≤ Real.sqrt (Fintype.card Cell * ((α * (M)) ^ 2 / N)) :=
  sampling_bound unifiedMeasure N (D) (mass_mem dep la c hk L n α π τ)
    (mass_bound dep la c hk L n α π τ)

local notation "μ" => (unifiedMeasure (H := H) (R := R))
local notation "mean" => fun k => ∫ p, (D) k p ∂(μ)
local notation "signal" => fun j => (μ)[(Y) j | history dep la c hk j]

/-- Sum of Bayes gains with the sender's entire local history and a
separate decision rule at each handover. -/
def historyValue : ℝ := ∑ j ∈ range (B), opportunity ((signal) j)

/-- Exactly the wrong decisions introduced by retaining only the signs
and pooling observations across handovers. -/
def compression : ℝ :=
  ∑ j ∈ range (B), ∫ p, wrongSign ((signal) j) ((mean) ∘ key dep la c hk j) p ∂(μ)

private theorem score_measurable (s : Cell → ℝ) (j : ℕ) :
    StronglyMeasurable[history dep la c hk j] (s ∘ key dep la c hk j) :=
  ((measurable_of_countable s).comp
    ((key_observable dep la c hk j).mono (memory_le dep la c hk j) le_rfl)).stronglyMeasurable

/-- Switching on a table's signs has the same expected value as
adding the signed masses of its selected cells. No conditioning on
visiting a cell, and no divisions by rare-event probabilities. -/
theorem table_value (s : Cell → ℝ) :
    (∑ j ∈ range (B), ∫ p in prefer (s ∘ key dep la c hk j), (Y) j p ∂(μ)) =
      ∑ k, selected (s k) ((mean) k) := by
  let f := fun j => (prefer (s ∘ key dep la c hk j)).indicator ((Y) j)
  let g := fun k p => if 0 < s k then (D) k p else 0
  have ha (j) := (history_le dep la c hk j) _
    (prefer_measurable (score_measurable dep la c hk s j))
  have hf (j) : Integrable (f j) (μ) :=
    ((label_mem dep la c hk j L n (e) π τ).integrable (by norm_num)).indicator (ha j)
  have hg (k) : Integrable (g k) (μ) := by
    unfold g
    by_cases h : 0 < s k
    · simp only [h,ite_true]
      exact (mass_mem dep la c hk L n α π τ k).integrable (by norm_num)
    simp only [h,ite_false]
    exact integrable_const _
  have he (k) : selected (s k) ((mean) k) = ∫ p, g k p ∂(μ) := by
    change (if decide (0 < s k) then (mean) k else 0) = _
    by_cases h : 0 < s k <;> simp [h,g]
  have hset (j) : (∫ p in prefer (s ∘ key dep la c hk j), (Y) j p ∂(μ)) = ∫ p, f j p ∂(μ) :=
    (integral_indicator (ha j)).symm
  simp_rw [hset,he]
  rw [← integral_finsetSum _ (fun j _ => hf j), ← integral_finsetSum _ (fun k _ => hg k)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hd (k) : g k p = ∑ j ∈ range (B), if 0 < s k then
      (if key dep la c hk j p = k then (Y) j p else 0) else 0 := by
    by_cases h : 0 < s k <;> simp [g,mass,h]
  simp_rw [hd]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (key dep la c hk j p)]
  · simp only [f,Set.indicator,prefer,Set.mem_ofPred_eq,Function.comp_apply,ite_true]
  · intro k _ h
    simp [Ne.symm h]
  exact fun hn => False.elim (hn (mem_univ _))

/-- Population Bayes decision on this table. -/
theorem table_best (s : Cell → ℝ) :
    (∑ j ∈ range (B), ∫ p in prefer (s ∘ key dep la c hk j), (Y) j p ∂(μ)) ≤
      Experience.value (μ) (D) := by
  rw [table_value dep la c hk L n α π τ s]
  exact sum_le_sum fun k _ => sub_nonneg.mp (sign_regret _ _).1

theorem compression_eq :
    historyValue dep la c hk L n α π τ - Experience.value (μ) (D) =
      compression dep la c hk L n α π τ := by
  have he : (∑ j ∈ range (B), ∫ p in prefer ((mean) ∘ key dep la c hk j), (Y) j p ∂(μ)) =
      Experience.value (μ) (D) := by
    rw [table_value dep la c hk L n α π τ (mean)]
    refine sum_congr rfl fun k _ => ?_
    have h := sign_regret ((mean) k) ((mean) k)
    rw [sub_self,abs_zero] at h
    exact (sub_eq_zero.mp (le_antisymm h.2 h.1)).symm
  rw [← he,historyValue,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => selection_error (history_le dep la c hk j)
    ((label_mem dep la c hk j L n (e) π τ).integrable (by norm_num))
    (score_measurable dep la c hk (mean) j)

theorem trained_eq (N : ℕ) :
    trained (μ) N (D) = ∑ k, ∫ w, (if (table dep la c hk L n α π τ w).choose k then
      (mean) k else 0) ∂draws (μ) N := by
  simp only [trained,Experience.earned,Table.choose,table_read,Experience.selected]

theorem history_bound (N : ℕ) (hN : 0 < N) :
    let h := historyValue dep la c hk L n α π τ
    let r := compression dep la c hk L n α π τ + trained (μ) N (D)
    h ∈ Set.Icc r (r + sampling (μ) N (D)) := by
  have ht := table_bound (μ) N (D) (mass_mem dep la c hk L n α π τ) hN
  rw [← compression_eq]
  exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

theorem history_uniform :
    historyValue dep la c hk L n α π τ ∈ Set.Icc (0 : ℝ) (α * (M)) := by
  have hi (j) := (label_mem dep la c hk j L n (e) π τ).integrable (by norm_num)
  refine ⟨sum_nonneg fun _ _ => integral_nonneg fun _ => le_max_left .., ?_⟩
  refine (sum_le_sum fun j _ => opportunity_le (history_le dep la c hk j) (hi j)).trans ?_
  unfold opportunity
  rw [← integral_finsetSum _ (fun j _ => opportunity_integrable (hi j))]
  refine (integral_mono (integrable_finsetSum _ (fun j _ => opportunity_integrable (hi j)))
    (integrable_const ((α : ℝ) * (M))) ?_).trans ?_
  · intro p
    refine exposed_sum dep la c hk p (B) α (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (fun j => le_trans (max_le (abs_nonneg _) (le_abs_self _)) ?_)
    exact label_bound dep la c hk j L n (e) π τ p
  rw [integral_const,probReal_univ,one_smul]

end Training

section Transfer
variable (j : ℕ) (L : ℝ≥0) (n : ℕ) (e : ℝ≥0) (π τ : ℕ → Policy dep la c kn)

local notation "Y" => label dep la c hk j L n e π τ
local notation "I" => history dep la c hk j
local notation "Hval" => opportunity (unifiedMeasure[(Y) | (I)])

/-- Transfer to another pair only where that pair's posterior favors
the alternative. Discard a negative net credit. In particular, the
remainder cannot exceed the original price difference. -/
def mismatch (a b : Policy dep la c kn) : ℝ≥0∞ :=
  let d := difference dep la c L n a b
  let A := prefer (unifiedMeasure[d | (I)])
  let x := ∫ p, d p ∂unifiedMeasure
  ENNReal.ofReal (min x (x - ∫ p in A, (Y) p ∂unifiedMeasure))

theorem mismatch_bounds (a b : Policy dep la c kn) :
    let m := mismatch dep la c hk j L n e π τ a b
    price dep la c L n a.val - price dep la c L n b.val ∈
      Set.Icc m (m + ENNReal.ofReal (Hval)) := by
  let d := difference dep la c L n a b
  let A := prefer (unifiedMeasure[d | (I)])
  have hm : MeasurableSet[(I)] A := prefer_measurable stronglyMeasurable_condExp
  have hy := (label_mem dep la c hk j L n e π τ).integrable (by norm_num)
  have h := (best_selection (history_le dep la c hk j) hy).2 A hm
  have hn : 0 ≤ (Hval) := integral_nonneg fun _ => le_max_left ..
  rw [price_sub]
  dsimp only [mismatch]
  refine ⟨ENNReal.ofReal_le_ofReal (min_le_left ..), ?_⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [← min_add_add_right]
  exact le_min (le_add_of_nonneg_right hn) (by linarith only [h])

/-- The remaining charge is at most the best history-based gain from
the difference *between* continuations. In particular, if their signed
gains agree with the reference mark, there is no transfer charge. -/
theorem mismatch_le (a b : Policy dep la c kn) :
    let d := difference dep la c L n a b
    mismatch dep la c hk j L n e π τ a b ≤
      ENNReal.ofReal (opportunity (unifiedMeasure[d - (Y) | (I)])) := by
  intro d
  let A := prefer (unifiedMeasure[d | (I)])
  have hm : MeasurableSet[(I)] A := prefer_measurable stronglyMeasurable_condExp
  have hu := history_le dep la c hk j
  have hd : Integrable d unifiedMeasure := (difference_memLp dep la c L n a b).integrable (by norm_num)
  have hy := (label_mem dep la c hk j L n e π τ).integrable (by norm_num)
  have h := best_selection hu hd
  have hf : (∫ p, d p ∂unifiedMeasure) ≤ ∫ p in A, d p ∂unifiedMeasure := by
    rw [show (∫ p in A, d p ∂unifiedMeasure) = _ from h.1]
    simpa only [setIntegral_univ] using h.2 Set.univ MeasurableSet.univ
  refine ENNReal.ofReal_le_ofReal ((min_le_right ..).trans ?_)
  refine (sub_le_sub hf le_rfl).trans ?_
  rw [← integral_sub hd.integrableOn hy.integrableOn]
  exact (best_selection hu (hd.sub hy)).2 A hm

def transfer : ℝ≥0∞ :=
  ⨆ b, ⨆ _ : menu dep la c hk j b, ⨅ a, ⨅ _ : fixed dep la c hk j a,
    mismatch dep la c hk j L n e π τ a b

/-- Retain the actual menu and both optimizations of future behavior. -/
theorem loss_bounds :
    let t := transfer dep la c hk j L n e π τ
    loss dep la c hk j L n ∈ Set.Icc t (t + ENNReal.ofReal (Hval)) :=
  menu_envelope dep la c hk j L n (mismatch dep la c hk j L n e π τ)
    (ENNReal.ofReal (Hval)) (mismatch_bounds dep la c hk j L n e π τ)

end Transfer

section Horizon
variable (L : ℝ≥0) (n : ℕ) (α : ℝ≥0) (π τ : ℕ → Policy dep la c kn)
local notation "B" => handoversThrough (cfg) n
local notation "e" => exposure dep kn (B) α
local notation "D" => mass dep la c hk L n α π τ
local notation "hval" => historyValue dep la c hk L n α π τ
local notation "rest" => fun j => transfer dep la c hk j L n (e) π τ
local notation "inc" => fun j => opportunity
  (unifiedMeasure[label dep la c hk j L n (e) π τ | history dep la c hk j])

/-- The remaining mismatch cannot accumulate a separate cap at every
timer, even when the continuations are very different. -/
theorem transfer_sum :
    ∑ j ∈ range (B), (rest) j ≤ cap dep c L :=
  (sum_le_sum fun j _ => (loss_bounds dep la c hk j L n (e) π τ).1).trans
    (loss_sum_le dep la c hk L n (B))

/-- Settle the receiver's own first-crossing timing and service charges
before adding up the remainders. -/
def other : ℝ≥0∞ :=
  initialLoss dep la c L n hk + ∑ j ∈ range (B),
    (senderLoss dep la c L n hk j + settledParts dep la c hk j L n true ((rest) j))

theorem decisions_mem :
    let x := other dep la c hk L n α π τ
    remainingDecisions dep la c L n hk true ∈ Set.Icc x (x + ENNReal.ofReal (hval)) := by
  have h (j) :
      let p := settledParts dep la c hk j L n true ((rest) j)
      remainingBetween dep la c L n hk true j ∈ Set.Icc p (p + ENNReal.ofReal ((inc) j)) := by
    rw [← settledParts_loss]
    exact parts_ineq (loss_bounds dep la c hk j L n (e) π τ) _ _ _ _
  dsimp only [remainingDecisions,other,historyValue]
  constructor
  · exact add_le_add le_rfl (sum_le_sum fun j _ => add_le_add le_rfl (h j).1)
  have hn (j) : 0 ≤ (inc) j := integral_nonneg fun _ => le_max_left ..
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j),add_assoc, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (h j).2

/-- A learned opportunity price for the *issued* algorithm. Clipping
at the pathwise exposure budget can only reduce the sampling allowance. -/
def quote (N : ℕ) : ℝ :=
  min (α * (M)) (compression dep la c hk L n α π τ +
    trained unifiedMeasure N (D) + sampling unifiedMeasure N (D))

theorem quote_bounds {N : ℕ} (hN : 0 < N) :
    quote dep la c hk L n α π τ N ∈ Set.Icc (hval)
      ((hval) + Real.sqrt (Fintype.card Cell * ((α * (M)) ^ 2 / N))) := by
  have h := history_bound dep la c hk L n α π τ N hN
  exact ⟨le_min (history_uniform dep la c hk L n α π τ).2 h.2,
    (min_le_right ..).trans (add_le_add h.1 (sampling_uniform dep la c hk L n α π τ N))⟩

def bound (N : ℕ) : ℝ≥0∞ :=
  other dep la c hk L n α π τ + ENNReal.ofReal (quote dep la c hk L n α π τ N)

theorem bound_mem {N : ℕ} (hN : 0 < N) :
    let d := remainingDecisions dep la c L n hk true
    bound dep la c hk L n α π τ N ∈ Set.Icc d (d + ENNReal.ofReal (α * (M))) := by
  have h := decisions_mem dep la c hk L n α π τ
  exact ⟨h.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (quote_bounds dep la c hk L n α π τ hN).1)),
    add_le_add h.1 (ENNReal.ofReal_le_ofReal (min_le_left ..))⟩

/-- Long-run comparison with any admissible coded solution. The
reference pairs may vary with horizon and clipping level. Their mismatch
is charged inside the bound, with no hypothesis on their performance. -/
theorem excess_le_learning {Msg : Type} {σ : CodedSolution H R Msg}
    (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) (hR : 0 < R)
    (a : ℝ≥0) {N : ℕ} (hN : 0 < N)
    (base alt : ℝ≥0 → ℕ → ℕ → Policy dep la c kn) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      σ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun i =>
      bound dep la c hk l i a (base l i) (alt l i) N) atTop +
      (Readout.timingRate dep la c hk +
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          Reserved.rate dep la c hk))) atTop := by
  refine (excess_le_settled_readout dep la c hk hσ hR).trans ?_
  exact liminf_le_liminf (Eventually.of_forall fun l => add_le_add
    (limsup_le_limsup (Eventually.of_forall fun i =>
      (bound_mem dep la c hk l i a (base l i) (alt l i) hN).1)) le_rfl)

end Horizon
end Unisono.Solutions.Tight.Bellman.Timer.Learning
