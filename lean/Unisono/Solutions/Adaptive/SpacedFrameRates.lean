/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.QueueErgodicRate
public import Unisono.Solutions.Adaptive.DeliveryAgeTail

/-!
# Long-run rates of frame and output costs from spaced independence

The upper-bound spines take the long-run rate of a cost as a `HasHybridRate` bound: the
expectation of the limit superior of the cost accrued per second. Suppose the cost of frame `n`,
or of output sample `k` of a speaker, is at most a square-integrable `Y n ≥ 0` with
`∫ Y n ≤ μ₁` and `∫ (Y n)² ≤ M₂`, where `Y a` and `Y b` are independent whenever `a + L < b`.
Then `ae_limsup_avg_le_of_spaced_indep_L2` bounds the long-run average of `Y` by `μ₁` almost
surely, and the frame and sample counts convert it to a rate per second.

* `streaming_hasHybridRate_frames_of_spaced_indep_L2`,
  `streaming_hasHybridRate_outputs_of_spaced_indep_L2`: the `HasHybridRate` bounds.
* `streaming_hasHybridRate_badFrames_of_spaced_indep`: the rate of bad frames, when every bad
  frame `n` lies in an event `Bad n` of probability at most `p` and the indicators of the events
  are independent at distance more than `L`.
* `streaming_hasHybridRate_badTailCost_of_spaced_indep`: the rate of the tail cost of bad
  frames, when it is at most a square-integrable `Y n` independent at distance more than `L`.
* `streaming_ae_limsup_accruedOutputs_le_of_spaced_indep`,
  `streaming_ae_limsup_accruedOutputs_grid_le_of_spaced_indep`,
  `streaming_ae_limsup_accruedOutputs_grid_le_of_indicators`: almost sure bounds on the output
  cost accrued per second, for each level of a finite grid, in the form the random
  eventual-level spine takes for missed samples and discontinuities.
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter Finset
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

variable {H : Type} {R : ℕ}

/-! ## Indicators -/

/-- The indicator of a set takes values in `[0, 1]`. -/
theorem indicator_one_mem_Icc {α : Type*} (s : Set α) (x : α) :
    s.indicator (1 : α → ℝ) x ∈ Set.Icc 0 1 := by
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
  · rw [Set.indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩

section Indicators

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- An almost sure bound by a constant on a limit superior bounds its expectation. -/
theorem lintegral_limsup_le_of_ae {u : Ω → ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ᵐ ω ∂P, limsup (u ω) atTop ≤ c) : ∫⁻ ω, limsup (u ω) atTop ∂P ≤ c :=
  (lintegral_mono_ae h).trans (by rw [lintegral_const, measure_univ, mul_one])

/-- The indicator of a measurable set is square-integrable, with `∫ (1_s)² ≤ 1` and
`∫ 1_s = P s` (as a real number). -/
theorem indicator_one_moments {s : Set Ω} (hs : MeasurableSet s) :
    MemLp (s.indicator (1 : Ω → ℝ)) 2 P ∧ ∫ ω, s.indicator (1 : Ω → ℝ) ω ^ 2 ∂P ≤ 1
      ∧ ∫ ω, s.indicator (1 : Ω → ℝ) ω ∂P = P.real s := by
  have h01 := indicator_one_mem_Icc s
  refine ⟨MemLp.of_bound (measurable_one.indicator hs).aestronglyMeasurable 1
    (ae_of_all _ fun ω => ?_), ?_, integral_indicator_one hs⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (h01 ω).1]; exact (h01 ω).2
  · calc ∫ ω, s.indicator (1 : Ω → ℝ) ω ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_const 1)
            (ae_of_all _ fun ω => by
              have h := h01 ω
              nlinarith only [h.1, h.2])
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]

end Indicators

/-! ## Rates of frame and output costs -/

section Rates

/-- **Frame costs below spaced-independent square-integrable terms**
(`streaming_hasHybridRate_frames_of_spaced_indep_L2`): if, almost surely, the cost of every
frame `n` is at most `ofReal (Y n)`, where the `Y n ≥ 0` are square-integrable with
`∫ (Y n)² ≤ M₂` and `∫ Y n ≤ μ₁`, and `Y a`, `Y b` are independent whenever `a + L < b`, then
the accrued cost has long-run rate at most `e^{2κ} μ₁`, with `κ` the clock tolerance. -/
theorem streaming_hasHybridRate_frames_of_spaced_indep_L2 [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {Y : ℕ → Ω → ℝ} (hY : ∀ n, MemLp (Y n) 2 P) (hY0 : ∀ n ω, 0 ≤ Y n ω) (L : ℕ)
    (hind : ∀ a b, a + L < b → IndepFun (Y a) (Y b) P) {M₂ μ₁ : ℝ}
    (hM₂ : ∀ n, ∫ ω, Y n ω ^ 2 ∂P ≤ M₂) (hμ₁ : 0 ≤ μ₁) (hmean : ∀ n, ∫ ω, Y n ω ∂P ≤ μ₁)
    {cost : Ω → ℕ → ℝ≥0∞} (hcost : ∀ᵐ ω ∂P, ∀ n, cost ω n ≤ ENNReal.ofReal (Y n ω)) :
    HasHybridRate m P D (fun ω N => (world ω).accruedFrames (cost ω) (N : Time))
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ENNReal.ofReal μ₁) := by
  have _ := hD.prob
  have hrate := hasHybridRate_frames_of_limsup_avg hD hB
    (cost := fun ω n => ENNReal.ofReal (Y n ω))
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hY n).aemeasurable)
    (lintegral_limsup_le_of_ae (ae_limsup_avg_le_of_spaced_indep_L2 hY hY0 L hind hM₂ hμ₁ hmean))
  refine hrate.of_ae_le ?_
  filter_upwards [hcost] with ω hω
  exact ⟨0, ENNReal.zero_ne_top, fun N => by
    rw [add_zero]
    exact accruedFrames_mono _ hω _⟩

private theorem spaced_accruedOutputs_mono (w : World H R) {T : Time}
    {g₁ g₂ : Fin R → ℕ → ℝ≥0∞} (h : ∀ r k, (w.speaker r).out k < T → g₁ r k ≤ g₂ r k) :
    w.accruedOutputs g₁ T ≤ w.accruedOutputs g₂ T := by
  unfold World.accruedOutputs
  refine mul_le_mul' le_rfl (sum_le_sum fun r _ => tsum_le_tsum fun k => ?_)
  split_ifs with hlt
  · exact h r k hlt
  · exact le_rfl

/-- **Output costs below spaced-independent square-integrable terms**
(`streaming_hasHybridRate_outputs_of_spaced_indep_L2`): if, almost surely, the cost of every
output sample `k` of every speaker `r` is at most `ofReal (Y r k)`, where for each speaker the
`Y r k ≥ 0` are square-integrable with `∫ (Y r k)² ≤ M₂` and `∫ Y r k ≤ μ₁`, and `Y r a`,
`Y r b` are independent whenever `a + L < b`, then the accrued cost has long-run rate at most
`rate e^κ μ₁`, with `rate` the nominal sample rate and `κ` the clock tolerance. -/
theorem streaming_hasHybridRate_outputs_of_spaced_indep_L2 [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {Y : Fin R → ℕ → Ω → ℝ} (hY : ∀ r k, MemLp (Y r k) 2 P) (hY0 : ∀ r k ω, 0 ≤ Y r k ω)
    (L : ℕ) (hind : ∀ r a b, a + L < b → IndepFun (Y r a) (Y r b) P) {M₂ μ₁ : ℝ}
    (hM₂ : ∀ r k, ∫ ω, Y r k ω ^ 2 ∂P ≤ M₂) (hμ₁ : 0 ≤ μ₁)
    (hmean : ∀ r k, ∫ ω, Y r k ω ∂P ≤ μ₁) {cost : Ω → Fin R → ℕ → ℝ≥0∞}
    (hcost : ∀ᵐ ω ∂P, ∀ r k, cost ω r k ≤ ENNReal.ofReal (Y r k ω)) :
    HasHybridRate m P D (fun ω N => (world ω).accruedOutputs (cost ω) (N : Time))
      (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal μ₁) := by
  have _ := hD.prob
  have hrate := hasHybridRate_outputs_of_limsup_avg_uniform hD hB
    (cost := fun ω r k => ENNReal.ofReal (Y r k ω))
    (fun r k => ENNReal.measurable_ofReal.comp_aemeasurable (hY r k).aemeasurable)
    (fun r => lintegral_limsup_le_of_ae (ae_limsup_avg_le_of_spaced_indep_L2 (hY r) (hY0 r) L
      (hind r) (hM₂ r) hμ₁ (hmean r)))
  refine hrate.of_ae_le ?_
  filter_upwards [hcost] with ω hω
  exact ⟨0, ENNReal.zero_ne_top, fun N => by
    rw [add_zero]
    exact spaced_accruedOutputs_mono _ fun r k _ => hω r k⟩

/-- **The rate of bad frames** (`streaming_hasHybridRate_badFrames_of_spaced_indep`): if every
frame `n` that is not `Good` lies, almost surely, in a measurable event `Bad n` with
`P (Bad n) ≤ p`, and the indicators of `Bad a` and `Bad b` are independent whenever
`a + L < b`, then the bad frames have long-run rate at most `e^{2κ} p`. -/
theorem streaming_hasHybridRate_badFrames_of_spaced_indep [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (Good : Ω → ℕ → Prop) [∀ ω, DecidablePred (Good ω)] {Bad : ℕ → Set Ω}
    (hBad : ∀ n, MeasurableSet (Bad n)) (L : ℕ)
    (hind : ∀ a b, a + L < b →
      IndepFun ((Bad a).indicator (1 : Ω → ℝ)) ((Bad b).indicator (1 : Ω → ℝ)) P)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ∀ n, P (Bad n) ≤ ENNReal.ofReal p)
    (hcov : ∀ᵐ ω ∂P, ∀ n, ¬ Good ω n → ω ∈ Bad n) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => if Good ω n then 0 else 1) N)
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ENNReal.ofReal p) := by
  have _ := hD.prob
  have hmom := fun n => indicator_one_moments (P := P) (hBad n)
  refine streaming_hasHybridRate_frames_of_spaced_indep_L2 hD hB (fun n => (hmom n).1)
    (fun n ω => (indicator_one_mem_Icc (Bad n) ω).1) L hind (fun n => (hmom n).2.1) hp0
    (fun n => ?_) ?_
  · rw [(hmom n).2.2]
    exact ENNReal.toReal_le_of_le_ofReal hp0 (hp n)
  · filter_upwards [hcov] with ω hω n
    by_cases hg : Good ω n
    · simp only [hg, ↓reduceIte]
      exact zero_le
    · simp only [hg, ↓reduceIte]
      rw [Set.indicator_of_mem (hω n hg), Pi.one_apply, ENNReal.ofReal_one]

/-- **The rate of the tail cost of bad frames**
(`streaming_hasHybridRate_badTailCost_of_spaced_indep`): if, almost surely, the tail cost
`badTailCost` of every frame `n` that is not `Good` is at most `ofReal (Y n)`, where the
`Y n ≥ 0` are square-integrable with `∫ (Y n)² ≤ M₂` and `∫ Y n ≤ μ₁`, and `Y a`, `Y b` are
independent whenever `a + L < b`, then the accrued tail cost has long-run rate at most
`e^{2κ} μ₁`. This is the form of the tail-cost rate of the upper-bound spines. -/
theorem streaming_hasHybridRate_badTailCost_of_spaced_indep [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (c : Weights) (L_cap : ℝ) (Good : Ω → ℕ → Prop) [∀ ω, DecidablePred (Good ω)]
    (Tail : Ω → Fin R → ℕ → ℝ) {Y : ℕ → Ω → ℝ} (hY : ∀ n, MemLp (Y n) 2 P)
    (hY0 : ∀ n ω, 0 ≤ Y n ω) (L : ℕ) (hind : ∀ a b, a + L < b → IndepFun (Y a) (Y b) P)
    {M₂ μ₁ : ℝ} (hM₂ : ∀ n, ∫ ω, Y n ω ^ 2 ∂P ≤ M₂) (hμ₁ : 0 ≤ μ₁)
    (hmean : ∀ n, ∫ ω, Y n ω ∂P ≤ μ₁)
    (hdom : ∀ᵐ ω ∂P, ∀ n, ¬ Good ω n →
      badTailCost c m.targetLatency L_cap (fun r => Tail ω r n) ≤ ENNReal.ofReal (Y n ω)) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => if Good ω n then 0
        else badTailCost c m.targetLatency L_cap (fun r => Tail ω r n)) N)
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ENNReal.ofReal μ₁) :=
  streaming_hasHybridRate_frames_of_spaced_indep_L2 hD hB hY hY0 L hind hM₂ hμ₁ hmean (by
    filter_upwards [hdom] with ω hω n
    by_cases hg : Good ω n
    · simp only [hg, ↓reduceIte]
      exact zero_le
    · simp only [hg, ↓reduceIte]
      exact hω n hg)

end Rates

/-! ## Almost sure output costs per second -/

section Outputs

/-- The output cost accrued by `T` is at most the average over speakers of the costs of the
first `outIndexCap m f r T` samples of each speaker, when every sample that leaves before `T`
has index below `outIndexCap m f r T`. -/
theorem accruedOutputs_le_sum_outIndexCap {m : Told H R} (f : Member m) (w : World H R)
    {cost : Fin R → ℕ → ℝ≥0∞}
    (hout : ∀ (r : Fin R) (t : Time) (k : ℕ), (w.speaker r).out k < t → k < outIndexCap m f r t)
    (T : Time) :
    w.accruedOutputs cost T ≤ (R : ℝ≥0∞)⁻¹ * ∑ r, ∑ k ∈ range (outIndexCap m f r T), cost r k := by
  unfold World.accruedOutputs
  refine mul_le_mul' le_rfl (sum_le_sum fun r _ => ?_)
  calc ∑' k, (if (w.speaker r).out k < T then cost r k else 0)
      ≤ ∑' k, (if k < outIndexCap m f r T then cost r k else 0) := by
        refine tsum_le_tsum fun k => ?_
        by_cases hlt : (w.speaker r).out k < T
        · rw [ite_eq_left hlt, ite_eq_left (hout r T k hlt)]
        · rw [ite_eq_right hlt]
          exact zero_le
    _ = ∑ k ∈ range (outIndexCap m f r T), cost r k := by
        rw [tsum_eq_sum (s := range (outIndexCap m f r T))]
        · exact sum_congr rfl fun k hk => ite_eq_left (mem_range.1 hk)
        · intro k hk
          exact ite_eq_right (fun h => hk (mem_range.2 h))

/-- The number of output samples of speaker `r` by second `N` grows at most like
`rate e^κ N` plus a constant, as a bound in `ℝ≥0∞`. -/
theorem outIndexCap_le_ennreal (m : Told H R) (f : Member m) (r : Fin R) (N : ℕ) :
    (outIndexCap m f r (N : Time) : ℝ≥0∞)
      ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * (N : ℝ≥0∞)
        + ENNReal.ofReal (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1) := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hreal := outIndexCap_le m f r hN
  have hc : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hnn2 : 0 ≤ outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1 := by
    have h1 := outZeroBound_nonneg m f r
    have h2 := m.rate_pos.le
    have h3 := (Real.exp_pos m.clockTolerance).le
    positivity
  rw [← ENNReal.ofReal_natCast (outIndexCap m f r (N : Time)), ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (mul_nonneg hc hN) hnn2]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Output costs per second, almost surely**
(`streaming_ae_limsup_accruedOutputs_le_of_spaced_indep`): under the hypotheses of
`streaming_hasHybridRate_outputs_of_spaced_indep_L2`, almost surely the output cost accrued by
second `N + 1`, divided by `N + 1`, has limit superior at most `rate e^κ μ₁`. -/
theorem streaming_ae_limsup_accruedOutputs_le_of_spaced_indep [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {Y : Fin R → ℕ → Ω → ℝ} (hY : ∀ r k, MemLp (Y r k) 2 P) (hY0 : ∀ r k ω, 0 ≤ Y r k ω)
    (L : ℕ) (hind : ∀ r a b, a + L < b → IndepFun (Y r a) (Y r b) P) {M₂ μ₁ : ℝ}
    (hM₂ : ∀ r k, ∫ ω, Y r k ω ^ 2 ∂P ≤ M₂) (hμ₁ : 0 ≤ μ₁)
    (hmean : ∀ r k, ∫ ω, Y r k ω ∂P ≤ μ₁) {cost : Ω → Fin R → ℕ → ℝ≥0∞}
    (hcost : ∀ᵐ ω ∂P, ∀ r k, cost ω r k ≤ ENNReal.ofReal (Y r k ω)) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ => (world ω).accruedOutputs (cost ω) ((N + 1 : ℕ) : ℝ)
      / ((N + 1 : ℕ) : ℝ≥0∞)) atTop
        ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal μ₁ := by
  have _ := hD.prob
  have hlim : ∀ᵐ ω ∂P, ∀ r, limsup (fun N : ℕ =>
      (∑ k ∈ range N, ENNReal.ofReal (Y r k ω)) / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal μ₁ :=
    ae_all_iff.2 fun r =>
      ae_limsup_avg_le_of_spaced_indep_L2 (hY r) (hY0 r) L (hind r) (hM₂ r) hμ₁ (hmean r)
  filter_upwards [hlim, hcost, streaming_ae_out_lt_imp_lt hD hB] with ω hω hc hout
  set C := ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) with hC_def
  have hC0 : C ≠ 0 := by
    rw [hC_def, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos m.rate_pos (Real.exp_pos _)
  set S : Fin R → ℕ → ℝ≥0∞ := fun r n => ∑ k ∈ range n, ENNReal.ofReal (Y r k ω) with hS_def
  have hS : ∀ r, Monotone (S r) := fun r _ _ h => sum_le_sum_of_subset (range_mono h)
  have hdom : ∀ N : ℕ, (world ω).accruedOutputs (cost ω) (N : ℝ) / (N : ℝ≥0∞)
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r, S r (outIndexCap m f r (N : Time)) / (N : ℝ≥0∞) := fun N => by
    rw [← ENNReal.sum_div, ← mul_div_assoc]
    refine ENNReal.div_le_div_right ((accruedOutputs_le_sum_outIndexCap f (world ω) hout _).trans
      (mul_le_mul' le_rfl (sum_le_sum fun r _ => sum_le_sum fun k _ => hc r k))) _
  have hall : limsup (fun N : ℕ => (world ω).accruedOutputs (cost ω) (N : ℝ) / (N : ℝ≥0∞))
      atTop ≤ C * ENNReal.ofReal μ₁ := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR
      simp only [World.accruedOutputs, univ_eq_empty, sum_empty, mul_zero, ENNReal.zero_div,
        limsup_const, zero_le]
    calc limsup (fun N : ℕ => (world ω).accruedOutputs (cost ω) (N : ℝ) / (N : ℝ≥0∞)) atTop
        ≤ limsup (fun N : ℕ => (R : ℝ≥0∞)⁻¹
            * ∑ r, S r (outIndexCap m f r (N : Time)) / (N : ℝ≥0∞)) atTop :=
          limsup_le_limsup (Eventually.of_forall hdom)
      _ = (R : ℝ≥0∞)⁻¹ * limsup (fun N : ℕ =>
            ∑ r, S r (outIndexCap m f r (N : Time)) / (N : ℝ≥0∞)) atTop :=
          ENNReal.limsup_const_mul_of_ne_top
            (ENNReal.inv_ne_top.2 (by exact_mod_cast hR.ne'))
      _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ r, C * ENNReal.ofReal μ₁ := by
          refine mul_le_mul' le_rfl ((limsup_sum_le_nat univ _).trans
            (sum_le_sum fun r _ => ?_))
          exact (limsup_comp_div_nat_le (hS r) hC0 ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
            (outIndexCap_le_ennreal m f r)).trans (mul_le_mul' le_rfl (hω r))
      _ = C * ENNReal.ofReal μ₁ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (by exact_mod_cast hR.ne') (ENNReal.natCast_ne_top R),
            one_mul]
  exact le_trans ((tendsto_add_atTop_nat 1).limsup_comp_le_limsup
    (u := fun N : ℕ => (world ω).accruedOutputs (cost ω) (N : ℝ) / (N : ℝ≥0∞))) hall

/-- **Output costs per second on a finite grid of levels**
(`streaming_ae_limsup_accruedOutputs_grid_le_of_spaced_indep`): for every level `g` of a grid,
the hypotheses of `streaming_ae_limsup_accruedOutputs_le_of_spaced_indep` for the terms
`Y g r k` give, almost surely, the per-second bound `rate e^κ μ₁ g` on the accrued costs
`ofReal (Y g r k)`. This is the bound `hmiss_lim` (and `hdisc_lim`) of the random
eventual-level spine with `MissDom g ω r k = ofReal (Y g r k ω)`. -/
theorem streaming_ae_limsup_accruedOutputs_grid_le_of_spaced_indep [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {ι : Type*} {Y : ι → Fin R → ℕ → Ω → ℝ} (hY : ∀ g r k, MemLp (Y g r k) 2 P)
    (hY0 : ∀ g r k ω, 0 ≤ Y g r k ω) (L : ℕ)
    (hind : ∀ g r a b, a + L < b → IndepFun (Y g r a) (Y g r b) P) {M₂ : ℝ} {μ₁ : ι → ℝ}
    (hM₂ : ∀ g r k, ∫ ω, Y g r k ω ^ 2 ∂P ≤ M₂) (hμ₁ : ∀ g, 0 ≤ μ₁ g)
    (hmean : ∀ g r k, ∫ ω, Y g r k ω ∂P ≤ μ₁ g) :
    ∀ g : ι, ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (world ω).accruedOutputs (fun r k => ENNReal.ofReal (Y g r k ω)) ((N + 1 : ℕ) : ℝ)
        / ((N + 1 : ℕ) : ℝ≥0∞)) atTop
        ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal (μ₁ g) :=
  fun g => streaming_ae_limsup_accruedOutputs_le_of_spaced_indep hD hB (hY g) (hY0 g) L (hind g)
    (hM₂ g) (hμ₁ g) (hmean g) (cost := fun ω r k => ENNReal.ofReal (Y g r k ω))
    (ae_of_all _ fun _ _ _ => le_rfl)

/-- **Indicators of misses per second on a finite grid of levels**
(`streaming_ae_limsup_accruedOutputs_grid_le_of_indicators`): for every level `g` of a grid,
if the events `Miss g r k` are measurable with `P (Miss g r k) ≤ p g`, and the indicators of
`Miss g r a` and `Miss g r b` are independent whenever `a + L < b`, then almost surely the
accrued indicators of the misses have per-second limit superior at most `rate e^κ p g`. -/
theorem streaming_ae_limsup_accruedOutputs_grid_le_of_indicators [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {ι : Type*} {Miss : ι → Fin R → ℕ → Set Ω} (hMiss : ∀ g r k, MeasurableSet (Miss g r k))
    (L : ℕ) (hind : ∀ g r a b, a + L < b → IndepFun ((Miss g r a).indicator (1 : Ω → ℝ))
      ((Miss g r b).indicator (1 : Ω → ℝ)) P)
    {p : ι → ℝ} (hp0 : ∀ g, 0 ≤ p g) (hp : ∀ g r k, P (Miss g r k) ≤ ENNReal.ofReal (p g)) :
    ∀ g : ι, ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (world ω).accruedOutputs (fun r k => ENNReal.ofReal ((Miss g r k).indicator 1 ω))
        ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ≥0∞)) atTop
        ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal (p g) := by
  have _ := hD.prob
  have hmom := fun g r k => indicator_one_moments (P := P) (hMiss g r k)
  refine streaming_ae_limsup_accruedOutputs_grid_le_of_spaced_indep hD hB
    (fun g r k => (hmom g r k).1) (fun g r k ω => (indicator_one_mem_Icc _ ω).1) L hind
    (fun g r k => (hmom g r k).2.1) hp0 (fun g r k => ?_)
  rw [(hmom g r k).2.2]
  exact ENNReal.toReal_le_of_le_ofReal (hp0 g) (hp g r k)

end Outputs

end Unisono.Solutions.Adaptive
