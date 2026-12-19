/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.GrowthRate
public import Unisono.Spec.AverageCost

/-!
# Mean growth rates, and the average expected cost they bound

`Unisono.Solutions.Adaptive.GrowthRate` turns long-run rates of the counts of one run into a
bound of its long-run cost. The average expected cost (`Solution.avgExpectedCost`) takes the mean
of what accrues until each horizon first. This file gives the same calculus for the means of the
counts.

The counts of a run are not known to be measurable functions of the outcome, so the mean is taken
as an upper integral.

* `upperLintegral P f`: the least integral of a measurable function that is at least `f`
  everywhere. It is at least the integral of `f`, monotone, subadditive, and at most `c * P A`
  on `c` times the indicator of any set `A`.
* `meanPos P X`: the upper integral of the positive part of a real function `X`.
* `MeanRateLe P A U`: the means `meanPos P (A n)` are finite and grow at most at rate `U`
  (`GrowthRateLe`). It is kept by sums, by multiples with a factor that is not negative, and by
  the positive part, and it passes to functions that are almost surely smaller.
* `MeanRateLe.count_le_index`: the mean of a count of events, taken up to an index that depends
  on the outcome, has rate at most the probability of an event times the rate of the index, when
  the index exceeds a sequence of that rate by an amount whose mean has rate `0`.
* `longRun_lintegral_le_of_meanRateLe`: if almost surely what accrues until second `N` is at
  most what accrues until time `0` plus `G N`, the latter has a finite upper integral, and `G`
  has mean rate at most `g`, then the long-run average of the mean of what accrues is at most
  `g`.
* `coded_avgExpectedCost_le_of_meanRateLe`: the same for the average expected cost of a coded
  solution, from a bound of what accrues from true time `0`.

What this file does not show: any mean rate of a count of a run.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory Filter
open Unisono.Spec Unisono.Spec.CodedTransport
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## The upper integral -/

/-- **The upper integral** (`upperLintegral`): the least integral of a measurable function that
is at least `f` everywhere. -/
def upperLintegral (P : Measure Ω) (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ g : {g : Ω → ℝ≥0∞ // Measurable g ∧ f ≤ g}, ∫⁻ ω, g.1 ω ∂P

/-- The upper integral is at most the integral of any measurable function above `f`. -/
theorem upperLintegral_le_lintegral {f g : Ω → ℝ≥0∞} (hg : Measurable g) (h : f ≤ g) :
    upperLintegral P f ≤ ∫⁻ ω, g ω ∂P :=
  iInf_le (fun g : {g : Ω → ℝ≥0∞ // Measurable g ∧ f ≤ g} => ∫⁻ ω, g.1 ω ∂P) ⟨g, hg, h⟩

/-- The integral is at most the upper integral. -/
theorem lintegral_le_upperLintegral (f : Ω → ℝ≥0∞) : ∫⁻ ω, f ω ∂P ≤ upperLintegral P f :=
  le_iInf fun g => lintegral_mono g.2.2

/-- The upper integral is monotone. -/
theorem upperLintegral_mono {f₁ f₂ : Ω → ℝ≥0∞} (h : f₁ ≤ f₂) :
    upperLintegral P f₁ ≤ upperLintegral P f₂ :=
  le_iInf fun g => upperLintegral_le_lintegral g.2.1 (h.trans g.2.2)

/-- The upper integral is monotone for functions ordered almost everywhere. -/
theorem upperLintegral_mono_ae {f₁ f₂ : Ω → ℝ≥0∞} (h : ∀ᵐ ω ∂P, f₁ ω ≤ f₂ ω) :
    upperLintegral P f₁ ≤ upperLintegral P f₂ := by
  refine le_iInf fun g => ?_
  have hs0 : P (toMeasurable P {ω | ¬ f₁ ω ≤ f₂ ω}) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 h
  have hms : MeasurableSet (toMeasurable P {ω | ¬ f₁ ω ≤ f₂ ω}) := measurableSet_toMeasurable _ _
  refine (upperLintegral_le_lintegral
    (g := fun ω => g.1 ω + (toMeasurable P {ω | ¬ f₁ ω ≤ f₂ ω}).indicator (fun _ => ⊤) ω)
    (g.2.1.add (measurable_const.indicator hms)) fun ω => ?_).trans ?_
  · by_cases hω : f₁ ω ≤ f₂ ω
    · exact (hω.trans (g.2.2 ω)).trans le_self_add
    · have hmem : ω ∈ toMeasurable P {ω | ¬ f₁ ω ≤ f₂ ω} := subset_toMeasurable _ _ hω
      show f₁ ω ≤ g.1 ω + (toMeasurable P {ω | ¬ f₁ ω ≤ f₂ ω}).indicator (fun _ => ⊤) ω
      rw [Set.indicator_of_mem hmem, add_top]
      exact le_top
  · rw [lintegral_add_left g.2.1, lintegral_indicator_const hms, hs0, mul_zero, add_zero]

/-- The integral of a function is at most the upper integral of an almost sure bound of it. -/
theorem lintegral_le_upperLintegral_of_ae_le {f₁ f₂ : Ω → ℝ≥0∞} (h : ∀ᵐ ω ∂P, f₁ ω ≤ f₂ ω) :
    ∫⁻ ω, f₁ ω ∂P ≤ upperLintegral P f₂ :=
  (lintegral_le_upperLintegral f₁).trans (upperLintegral_mono_ae h)

/-- The upper integral is subadditive. -/
theorem upperLintegral_add_le (f₁ f₂ : Ω → ℝ≥0∞) :
    upperLintegral P (fun ω => f₁ ω + f₂ ω) ≤ upperLintegral P f₁ + upperLintegral P f₂ := by
  have key : ∀ (g₁ : {g : Ω → ℝ≥0∞ // Measurable g ∧ f₁ ≤ g})
      (g₂ : {g : Ω → ℝ≥0∞ // Measurable g ∧ f₂ ≤ g}),
      upperLintegral P (fun ω => f₁ ω + f₂ ω) ≤ ∫⁻ ω, g₁.1 ω ∂P + ∫⁻ ω, g₂.1 ω ∂P :=
    fun g₁ g₂ => by
      rw [← lintegral_add_left g₁.2.1]
      exact upperLintegral_le_lintegral (g₁.2.1.add g₂.2.1) fun ω =>
        add_le_add (g₁.2.2 ω) (g₂.2.2 ω)
  have h2 : ∀ g₁ : {g : Ω → ℝ≥0∞ // Measurable g ∧ f₁ ≤ g},
      upperLintegral P (fun ω => f₁ ω + f₂ ω) ≤ ∫⁻ ω, g₁.1 ω ∂P + upperLintegral P f₂ :=
    fun g₁ => by
      show _ ≤ _ + ⨅ g₂ : {g : Ω → ℝ≥0∞ // Measurable g ∧ f₂ ≤ g}, ∫⁻ ω, g₂.1 ω ∂P
      rw [ENNReal.add_iInf]
      exact le_iInf fun g₂ => key g₁ g₂
  show _ ≤ (⨅ g₁ : {g : Ω → ℝ≥0∞ // Measurable g ∧ f₁ ≤ g}, ∫⁻ ω, g₁.1 ω ∂P) + _
  rw [ENNReal.iInf_add]
  exact le_iInf h2

/-- The upper integral of a finite multiple is at most the multiple of the upper integral. -/
theorem upperLintegral_const_mul_le {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : Ω → ℝ≥0∞) :
    upperLintegral P (fun ω => c * f ω) ≤ c * upperLintegral P f := by
  rcases eq_or_ne c 0 with rfl | h0
  · rw [zero_mul]
    refine (upperLintegral_le_lintegral (g := fun _ => 0) measurable_const fun ω => ?_).trans ?_
    · rw [zero_mul]
    · rw [lintegral_zero]
  · show _ ≤ c * ⨅ g : {g : Ω → ℝ≥0∞ // Measurable g ∧ f ≤ g}, ∫⁻ ω, g.1 ω ∂P
    rw [ENNReal.mul_iInf_of_ne h0 hc]
    refine le_iInf fun g => ?_
    rw [← lintegral_const_mul c g.2.1]
    exact upperLintegral_le_lintegral (g.2.1.const_mul c) fun ω => mul_le_mul' le_rfl (g.2.2 ω)

/-- The upper integral of a constant is at most the constant, under a probability measure. -/
theorem upperLintegral_const_le [IsProbabilityMeasure P] (c : ℝ≥0∞) :
    upperLintegral P (fun _ => c) ≤ c := by
  refine (upperLintegral_le_lintegral (g := fun _ => c) measurable_const le_rfl).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The upper integral of a function that vanishes almost everywhere is finite. -/
theorem upperLintegral_ne_top_of_ae_eq_zero [IsProbabilityMeasure P] {K : Ω → ℝ≥0∞}
    (h : ∀ᵐ ω ∂P, K ω = 0) : upperLintegral P K ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.zero_ne_top
    ((upperLintegral_mono_ae (h.mono fun _ hω => le_of_eq hω)).trans
      (upperLintegral_const_le (P := P) 0))

/-- The upper integral of a finite sum is at most the sum of the upper integrals. -/
theorem upperLintegral_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ≥0∞) :
    upperLintegral P (fun ω => ∑ i ∈ s, f i ω) ≤ ∑ i ∈ s, upperLintegral P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine (upperLintegral_le_lintegral (g := fun _ => 0) measurable_const le_rfl).trans ?_
    rw [lintegral_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (upperLintegral_add_le _ _).trans (add_le_add le_rfl ih)

/-- **The upper integral of an indicator** (`upperLintegral_indicator_le`): at most the value
times the measure of the set, for any set. -/
theorem upperLintegral_indicator_le (A : Set Ω) (c : ℝ≥0∞) :
    upperLintegral P (A.indicator fun _ => c) ≤ c * P A := by
  have hm := measurableSet_toMeasurable P A
  refine (upperLintegral_le_lintegral (g := (toMeasurable P A).indicator fun _ => c)
    (measurable_const.indicator hm) fun ω =>
      Set.indicator_le_indicator_of_subset (subset_toMeasurable P A) (fun _ => zero_le) ω).trans
    ?_
  rw [lintegral_indicator_const hm, measure_toMeasurable]

/-! ## The mean of the positive part -/

/-- **The mean of the positive part** (`meanPos`) of a real function, as an upper integral. -/
def meanPos (P : Measure Ω) (X : Ω → ℝ) : ℝ≥0∞ := upperLintegral P fun ω => ENNReal.ofReal (X ω)

theorem meanPos_mono_ae {X Y : Ω → ℝ} (h : ∀ᵐ ω ∂P, X ω ≤ Y ω) : meanPos P X ≤ meanPos P Y :=
  upperLintegral_mono_ae (h.mono fun _ hω => ENNReal.ofReal_le_ofReal hω)

theorem meanPos_add_le (X Y : Ω → ℝ) :
    meanPos P (fun ω => X ω + Y ω) ≤ meanPos P X + meanPos P Y :=
  (upperLintegral_mono fun _ => ENNReal.ofReal_add_le).trans (upperLintegral_add_le _ _)

theorem meanPos_const_mul_le {c : ℝ} (hc : 0 ≤ c) (X : Ω → ℝ) :
    meanPos P (fun ω => c * X ω) ≤ ENNReal.ofReal c * meanPos P X :=
  (upperLintegral_mono fun _ => (ENNReal.ofReal_mul hc).le).trans
    (upperLintegral_const_mul_le ENNReal.ofReal_ne_top _)

theorem meanPos_const_le [IsProbabilityMeasure P] (b : ℝ) :
    meanPos P (fun _ => b) ≤ ENNReal.ofReal b :=
  upperLintegral_const_le _

theorem meanPos_max_zero (X : Ω → ℝ) : meanPos P (fun ω => max 0 (X ω)) = meanPos P X := by
  unfold meanPos
  congr 1
  funext ω
  show ENNReal.ofReal (max 0 (X ω)) = ENNReal.ofReal (X ω)
  rcases le_total 0 (X ω) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-! ## Mean growth rates -/

/-- **A family of functions whose means grow at most at rate `U`** (`MeanRateLe`): the means of
the positive parts are finite, and for every `η > 0` they stay below `(U + η) n` plus a
constant. -/
def MeanRateLe (P : Measure Ω) (A : ℕ → Ω → ℝ) (U : ℝ) : Prop :=
  (∀ n, meanPos P (A n) ≠ ⊤) ∧ GrowthRateLe (fun n => (meanPos P (A n)).toReal) U

namespace MeanRateLe

variable {A B : ℕ → Ω → ℝ} {U V : ℝ}

theorem mono_fun (h : MeanRateLe P A U) (hle : ∀ n, ∀ᵐ ω ∂P, B n ω ≤ A n ω) :
    MeanRateLe P B U :=
  ⟨fun n => ne_top_of_le_ne_top (h.1 n) (meanPos_mono_ae (hle n)),
    h.2.mono_fun fun n => ENNReal.toReal_mono (h.1 n) (meanPos_mono_ae (hle n))⟩

theorem mono (h : MeanRateLe P A U) (hU : U ≤ V) : MeanRateLe P A V := ⟨h.1, h.2.mono hU⟩

theorem add (hA : MeanRateLe P A U) (hB : MeanRateLe P B V) :
    MeanRateLe P (fun n ω => A n ω + B n ω) (U + V) :=
  have hfin : ∀ n, meanPos P (A n) + meanPos P (B n) ≠ ⊤ := fun n =>
    ENNReal.add_ne_top.2 ⟨hA.1 n, hB.1 n⟩
  ⟨fun n => ne_top_of_le_ne_top (hfin n) (meanPos_add_le _ _),
    (hA.2.add hB.2).mono_fun fun n => by
      rw [← ENNReal.toReal_add (hA.1 n) (hB.1 n)]
      exact ENNReal.toReal_mono (hfin n) (meanPos_add_le _ _)⟩

theorem const_mul {c : ℝ} (hc : 0 ≤ c) (h : MeanRateLe P A U) :
    MeanRateLe P (fun n ω => c * A n ω) (c * U) :=
  have hfin : ∀ n, ENNReal.ofReal c * meanPos P (A n) ≠ ⊤ := fun n =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.1 n)
  ⟨fun n => ne_top_of_le_ne_top (hfin n) (meanPos_const_mul_le hc _),
    (h.2.const_mul hc).mono_fun fun n => by
      have h1 := ENNReal.toReal_mono (hfin n) (meanPos_const_mul_le (P := P) hc (A n))
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h1⟩

/-- A family that is almost surely bounded above has mean rate `0`. -/
theorem of_le_const [IsProbabilityMeasure P] {b : ℝ} (h : ∀ n, ∀ᵐ ω ∂P, A n ω ≤ b) :
    MeanRateLe P A 0 :=
  have hle : ∀ n, meanPos P (A n) ≤ ENNReal.ofReal b := fun n =>
    (meanPos_mono_ae (h n)).trans (meanPos_const_le b)
  ⟨fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle n),
    GrowthRateLe.of_le_const (b := max b 0) fun n => by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle n)
      rwa [ENNReal.toReal_ofReal'] at h1⟩

theorem const [IsProbabilityMeasure P] (b : ℝ) : MeanRateLe P (fun _ _ => b) 0 :=
  of_le_const fun _ => ae_of_all _ fun _ => le_rfl

theorem sum [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) {A : ι → ℕ → Ω → ℝ}
    {U : ι → ℝ} (h : ∀ i ∈ s, MeanRateLe P (A i) (U i)) :
    MeanRateLe P (fun n ω => ∑ i ∈ s, A i n ω) (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (P := P) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The positive part of a family has the mean rate of the family. -/
theorem max_zero (h : MeanRateLe P A U) : MeanRateLe P (fun n ω => max 0 (A n ω)) U :=
  ⟨fun n => by rw [meanPos_max_zero]; exact h.1 n, by
    simpa only [meanPos_max_zero] using h.2⟩

/-- A family that is almost surely below a sequence of rate at most `U ≥ 0` has mean rate at
most `U`. -/
theorem of_growthRateLe [IsProbabilityMeasure P] {G : ℕ → ℝ} (hU : 0 ≤ U)
    (hG : GrowthRateLe G U) (h : ∀ n, ∀ᵐ ω ∂P, A n ω ≤ G n) : MeanRateLe P A U :=
  have hle : ∀ n, meanPos P (A n) ≤ ENNReal.ofReal (G n) := fun n =>
    (meanPos_mono_ae (h n)).trans (meanPos_const_le (G n))
  ⟨fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle n),
    (hG.max_zero hU).mono_fun fun n => by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle n)
      rwa [ENNReal.toReal_ofReal', max_comm] at h1⟩

/-- A family whose means are below a sequence of rate at most `U ≥ 0` has mean rate at most
`U`. -/
theorem of_meanPos_le {G : ℕ → ℝ} (hU : 0 ≤ U) (hG : GrowthRateLe G U)
    (h : ∀ n, meanPos P (A n) ≤ ENNReal.ofReal (G n)) : MeanRateLe P A U :=
  ⟨fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h n),
    (hG.max_zero hU).mono_fun fun n => by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h n)
      rwa [ENNReal.toReal_ofReal', max_comm] at h1⟩

/-- A family with mean rate at most every positive number has mean rate `0`. -/
theorem of_forall_pos (h : ∀ η : ℝ, 0 < η → MeanRateLe P A η) : MeanRateLe P A 0 :=
  ⟨(h 1 one_pos).1, fun η hη => by
    obtain ⟨b, hb⟩ := (h (η / 2) (half_pos hη)).2 (η / 2) (half_pos hη)
    exact ⟨b, fun n => (hb n).trans (le_of_eq (by ring))⟩⟩

/-- **The product of two families from their squares** (`MeanRateLe.mul_of_sq`): if the square
of `A` has mean rate at most `U ≥ 0` and the square of `B` has mean rate `0`, then `A B` has mean
rate `0`. -/
theorem mul_of_sq (hU : 0 ≤ U) (hA : MeanRateLe P (fun n ω => A n ω ^ 2) U)
    (hB : MeanRateLe P (fun n ω => B n ω ^ 2) 0) :
    MeanRateLe P (fun n ω => A n ω * B n ω) 0 := by
  have key : ∀ η : ℝ, 0 < η → MeanRateLe P (fun n ω => A n ω * B n ω) (η / 2 * U) :=
    fun η hη => by
      refine (((hA.const_mul (half_pos hη).le).add
        (hB.const_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * η)))).mono_fun
          fun n => ae_of_all _ fun ω => ?_).mono (le_of_eq (by ring))
      have h1 : η / 2 * A n ω ^ 2 + 1 / (2 * η) * B n ω ^ 2 - A n ω * B n ω
          = (η * A n ω - B n ω) ^ 2 / (2 * η) := by
        field_simp
        ring
      have h2 : 0 ≤ (η * A n ω - B n ω) ^ 2 / (2 * η) := by positivity
      linarith
  refine of_forall_pos fun η hη => (key (2 * η / (U + 1)) (by positivity)).mono ?_
  have h1 : 2 * η / (U + 1) / 2 * U = η * (U / (U + 1)) := by
    field_simp
  rw [h1]
  exact mul_le_of_le_one_right hη.le ((div_le_one (by linarith)).2 (by linarith))

/-- A family whose square has a finite mean rate has mean rate `0`. -/
theorem of_sq [IsProbabilityMeasure P] (hU : 0 ≤ U)
    (hA : MeanRateLe P (fun n ω => A n ω ^ 2) U) : MeanRateLe P A 0 :=
  (mul_of_sq (B := fun _ _ => 1) hU hA
    ((const (P := P) 1).mono_fun fun _ => ae_of_all _ fun _ => le_of_eq (one_pow 2))).mono_fun
    fun _ => ae_of_all _ fun _ => le_of_eq (mul_one _).symm

end MeanRateLe

/-! ## Counts up to an index that depends on the outcome -/

/-- The indices below `J` with a property are those below `n` with it, and at most `J - n`
more. -/
theorem card_filter_range_le (p : ℕ → Prop) [DecidablePred p] (J n : ℕ) :
    ((Finset.range J).filter p).card ≤ ((Finset.range n).filter p).card + (J - n) := by
  have hsub : (Finset.range J).filter p ⊆ (Finset.range n).filter p ∪ Finset.Ico n J :=
    fun k hk => by
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      by_cases h : k < n
      · exact Or.inl ⟨h, hk.2⟩
      · exact Or.inr ⟨not_lt.1 h, hk.1⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.card_Ico]

open Classical in
/-- **The mean of a count of events** (`meanPos_card_filter_le`): the mean number of indices
below `n` at which an event holds is at most the sum of the probabilities of the events, for
events that need not be measurable. -/
theorem meanPos_card_filter_le (A : ℕ → Set Ω) (n : ℕ) :
    meanPos P (fun ω => (((Finset.range n).filter fun k => ω ∈ A k).card : ℝ))
      ≤ ∑ k ∈ Finset.range n, P (A k) := by
  have hpt : (fun ω => ENNReal.ofReal (((Finset.range n).filter fun k => ω ∈ A k).card : ℝ))
      = fun ω => ∑ k ∈ Finset.range n, (A k).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    funext ω
    rw [ENNReal.ofReal_natCast, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : ω ∈ A k
    · rw [ite_eq_left hk, Set.indicator_of_mem hk, Nat.cast_one]
    · rw [ite_eq_right hk, Set.indicator_of_notMem hk, Nat.cast_zero]
  unfold meanPos
  rw [hpt]
  refine (upperLintegral_finset_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact (upperLintegral_indicator_le (A k) 1).trans (by rw [one_mul])

open Classical in
/-- **The mean rate of a count taken up to an index that depends on the outcome**
(`MeanRateLe.count_le_index`). At horizon `N` count the indices `k` below `J N ω` at which the
event `A N k` holds. If every event has probability at most `p`, the index exceeds a sequence
`n N` of rate at most `ν` by an amount whose mean has rate `0`, then the mean of the count has
rate at most `p ν`. -/
theorem MeanRateLe.count_le_index {A : ℕ → ℕ → Set Ω} {J : ℕ → Ω → ℕ} {n : ℕ → ℕ} {p ν : ℝ}
    (hp0 : 0 ≤ p) (hν : 0 ≤ ν) (hp : ∀ N k, P (A N k) ≤ ENNReal.ofReal p)
    (hn : GrowthRateLe (fun N => (n N : ℝ)) ν)
    (hJ : MeanRateLe P (fun N ω => (J N ω : ℝ) - n N) 0) :
    MeanRateLe P (fun N ω => (((Finset.range (J N ω)).filter fun k => ω ∈ A N k).card : ℝ))
      (p * ν) := by
  have h1 : MeanRateLe P
      (fun N ω => (((Finset.range (n N)).filter fun k => ω ∈ A N k).card : ℝ)) (p * ν) := by
    refine MeanRateLe.of_meanPos_le (mul_nonneg hp0 hν) (hn.const_mul hp0) fun N => ?_
    refine (meanPos_card_filter_le (A N) (n N)).trans ?_
    refine (Finset.sum_le_sum fun k _ => hp N k).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul hp0,
      ENNReal.ofReal_natCast, mul_comm]
  refine ((h1.add hJ.max_zero).mono_fun fun N => ae_of_all _ fun ω => ?_).mono
    (le_of_eq (add_zero _))
  have h2 := card_filter_range_le (fun k => ω ∈ A N k) (J N ω) (n N)
  have h3 : ((J N ω - n N : ℕ) : ℝ) ≤ max 0 ((J N ω : ℝ) - n N) := by
    rcases le_total (n N) (J N ω) with h | h
    · rw [Nat.cast_sub h]
      exact le_max_right _ _
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      exact le_max_left _ _
  have h4 : (((Finset.range (J N ω)).filter fun k => ω ∈ A N k).card : ℝ)
      ≤ (((Finset.range (n N)).filter fun k => ω ∈ A N k).card : ℝ)
        + ((J N ω - n N : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

/-! ## The average of the mean of what accrues -/

/-- **The long-run average of the mean of what accrues, from a mean rate**
(`longRun_lintegral_le_of_meanRateLe`). If almost surely what accrues until second `N` is at
most `K` plus `G N`, where `K` has a finite upper integral and `G` has mean rate at most
`g ≥ 0`, then the long-run average of the mean of what accrues is at most `g`. -/
theorem longRun_lintegral_le_of_meanRateLe [IsProbabilityMeasure P] (acc : Ω → Time → ℝ≥0∞)
    (hmono : ∀ ω, Monotone (acc ω)) {K : Ω → ℝ≥0∞} (h0 : upperLintegral P K ≠ ⊤)
    {G : ℕ → Ω → ℝ} {g : ℝ} (hg : 0 ≤ g)
    (hpath : ∀ᵐ ω ∂P, ∀ N : ℕ, acc ω (N : ℝ) ≤ K ω + ENNReal.ofReal (G N ω))
    (hG : MeanRateLe P G g) :
    longRun (fun t => ∫⁻ ω, acc ω t ∂P) ≤ ENNReal.ofReal g := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hη : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨b, hb⟩ := hG.2 (ε : ℝ) hη
  have hrate : ENNReal.ofReal g + (ε : ℝ≥0∞) = ENNReal.ofReal (g + ε) := by
    rw [ENNReal.ofReal_add hg hη.le, ENNReal.ofReal_coe_nnreal]
  rw [hrate]
  refine longRun_lintegral_le_of_nat acc hmono
    (C := upperLintegral P K + ENNReal.ofReal (g + ε + |b|))
    (ENNReal.add_ne_top.2 ⟨h0, ENNReal.ofReal_ne_top⟩) fun N => ?_
  have h1 : ∫⁻ ω, acc ω ((N : ℝ) + 1) ∂P
      ≤ upperLintegral P K + meanPos P (G (N + 1)) :=
    (lintegral_le_upperLintegral_of_ae_le (hpath.mono fun ω hω => by
      have h := hω (N + 1)
      rwa [Nat.cast_add, Nat.cast_one] at h)).trans (upperLintegral_add_le _ _)
  have h2 : meanPos P (G (N + 1)) ≤ ENNReal.ofReal ((g + ε) * ((N + 1 : ℕ) : ℝ) + b) := by
    rw [← ENNReal.ofReal_toReal (hG.1 (N + 1))]
    exact ENNReal.ofReal_le_ofReal (hb (N + 1))
  have hgε : 0 ≤ g + ε := add_nonneg hg hη.le
  have h3 : ENNReal.ofReal ((g + ε) * ((N + 1 : ℕ) : ℝ) + b)
      ≤ ENNReal.ofReal (g + ε) * (N : ℝ≥0∞) + ENNReal.ofReal (g + ε + |b|) := by
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hgε,
      ← ENNReal.ofReal_add (mul_nonneg hgε (Nat.cast_nonneg N))
        (add_nonneg hgε (abs_nonneg b))]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    linarith [le_abs_self b]
  calc ∫⁻ ω, acc ω ((N : ℝ) + 1) ∂P
      ≤ upperLintegral P K + meanPos P (G (N + 1)) := h1
    _ ≤ upperLintegral P K
        + (ENNReal.ofReal (g + ε) * (N : ℝ≥0∞) + ENNReal.ofReal (g + ε + |b|)) :=
        add_le_add le_rfl (h2.trans h3)
    _ = ENNReal.ofReal (g + ε) * (N : ℝ≥0∞)
        + (upperLintegral P K + ENNReal.ofReal (g + ε + |b|)) := by
        rw [add_left_comm]

variable {H : Type} {R : ℕ}

/-- A mean rate holds for the same family with its index shifted by a constant. -/
theorem MeanRateLe.shift {G : ℕ → Ω → ℝ} {g : ℝ} (h : MeanRateLe P G g) (M : ℕ) :
    MeanRateLe P (fun N => G (N + M)) g := by
  refine ⟨fun N => h.1 (N + M), ?_⟩
  intro η hη
  obtain ⟨b, hb⟩ := h.2 η hη
  refine ⟨(g + η) * (M : ℝ) + b, fun N => ?_⟩
  have h1 := hb (N + M)
  push_cast at h1
  linarith

/-- **The average expected cost from a mean rate of what accrues from a true time `t₀`**
(`coded_avgExpectedCost_le_of_meanRateLe`). If almost surely the cost accrued in the first `N`
seconds from true time `t₀` is at most `G N`, the cost accrued before true time `t₀` has a
finite upper integral, and `G` has mean rate at most `g ≥ 0`, then the average expected cost is
at most `g`. -/
theorem coded_avgExpectedCost_le_of_meanRateLe [DecidableEq H] {Ω Msg : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {world : Ω → World H R}
    (σ : CodedSolution H R Msg) (la : ℕ+) (c : Weights) (t₀ : Time)
    (h0 : upperLintegral P (fun ω => (world ω).accruedCost (σ.plays (world ω) la) c t₀) ≠ ⊤)
    {G : ℕ → Ω → ℝ} {g : ℝ} (hg : 0 ≤ g)
    (hpath : ∀ᵐ ω ∂P, ∀ N : ℕ, (world ω).alignedAccruedCost (σ.plays (world ω) la) c t₀ (N : ℝ)
      ≤ ENNReal.ofReal (G N ω))
    (hG : MeanRateLe P G g) :
    σ.avgExpectedCost P world la c ≤ ENNReal.ofReal g := by
  refine longRun_lintegral_le_of_meanRateLe
    (fun ω T => (world ω).accruedCost (σ.plays (world ω) la) c T)
    (fun ω => (world ω).accruedCost_monotone _ c) h0 hg (hpath.mono fun ω hω N => ?_)
    (hG.shift ⌈-t₀⌉₊)
  have h1 := World.accruedCost_add_alignedAccruedCost (world ω) (σ.plays (world ω) la) c
    (t₀ := t₀) (t := ((N + ⌈-t₀⌉₊ : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have h2 : (N : ℝ) ≤ t₀ + ((N + ⌈-t₀⌉₊ : ℕ) : ℝ) := by
    have h3 := Nat.le_ceil (-t₀)
    push_cast
    linarith
  refine ((world ω).accruedCost_monotone _ c h2).trans ?_
  rw [← h1]
  exact add_le_add le_rfl (hω _)

end Unisono.Solutions.Adaptive
