/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorld
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

section GenericNoiseHelpers

/-- Exact `unitExp` upper tail `unitExp (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a))` for `0 ≤ a`.
-/
theorem unitExp_Ioi_eq {a : ℝ} (ha : 0 ≤ a) :
    unitExp (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  have hcompl : Set.Ioi a = (Set.Iic a)ᶜ := by ext x; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic]
  have hIic : unitExp (Set.Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
    unfold unitExp expMeasure gammaMeasure
    rw [withDensity_apply _ measurableSet_Iic]
    have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one a
    simp only [ha, ↓reduceIte, one_mul] at h
    exact h
  rw [hIic, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  congr 1; ring

end GenericNoiseHelpers

end Unisono.Solutions.Adaptive.Unified
