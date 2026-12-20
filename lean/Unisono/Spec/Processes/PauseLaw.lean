/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public noncomputable section

namespace Unisono.Spec.Processes

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The law of the sum of `n` independent lengths, each with the law `F`. -/
def sumLaw (F : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => sumLaw F n ∗ F

/-- The law of the paused time that begins in a period in which `count`
pauses begin on average, when the length of a pause has the law `F`. The
number of pauses has the Poisson law with mean `count`, and their lengths are
independent. -/
def pauseLaw (count : ℝ≥0) (F : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ => poissonMeasure count {n} • sumLaw F n

/-- The sum of independent lengths has a probability law. -/
instance sumLaw_prob (F : Measure ℝ) [IsProbabilityMeasure F] (n : ℕ) :
    IsProbabilityMeasure (sumLaw F n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  | succ n ih => exact inferInstanceAs (IsProbabilityMeasure (sumLaw F n ∗ F))

/-- **The law of the paused time of a period is a probability law**: its
total mass is one. -/
theorem pauseLaw_univ (count : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F] :
    pauseLaw count F Set.univ = 1 := by
  have hsum : poissonMeasure count Set.univ = ∑' n : ℕ, poissonMeasure count {n} := by
    simp only [poissonMeasure_singleton]
    rw [poissonMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp
  rw [pauseLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← hsum, measure_univ]

/-- **No pauses, no paused time.** When no pauses begin on average, the
paused time that begins is zero. -/
theorem pauseLaw_zero (F : Measure ℝ) : pauseLaw 0 F = Measure.dirac 0 := by
  ext s hs
  rw [pauseLaw, Measure.sum_apply _ hs, tsum_eq_single 0]
  · simp [poissonMeasure_singleton, sumLaw]
  · intro n hn
    simp [poissonMeasure_singleton, hn]

end Unisono.Spec.Processes
