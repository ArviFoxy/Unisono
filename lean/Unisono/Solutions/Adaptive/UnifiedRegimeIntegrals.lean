/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldLaws
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Processes (pauseLaw sumLaw)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

section GenericDyadicPastCutoff

/-- Active times of regimes `m ∈ Finset.Icc (regimeIdx s) (regimeIdx t)` partition `[s, t]`. -/
theorem regime_len_sum_eq {sw : Time → ℝ} (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {s t : Time} (hst : s ≤ t) :
    ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
      (∫ u in s..t, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) = t - s := by
  let S := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
  have hint : ∀ m ∈ S, IntervalIntegrable
      (fun u => if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) volume s t := fun m _ =>
    intervalIntegrable_regimeRate hswm hlam (phaseRate := fun _ _ => (1 : ℝ)) m
      continuous_const (fun _ => zero_le_one) (M := 1) (fun _ => le_rfl) s t
  rw [← intervalIntegral.integral_finsetSum hint]
  have hpt : ∀ u ∈ Set.uIcc s t,
      (∑ m ∈ S, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) = 1 := fun u hu => by
    rw [Set.uIcc_of_le hst] at hu
    have hmem : regimeIdx sw lamSw u ∈ S :=
      Finset.mem_Icc.mpr ⟨regimeIdx_mono hswm hlam hu.1, regimeIdx_mono hswm hlam hu.2⟩
    rw [Finset.sum_ite_eq S (regimeIdx sw lamSw u), ite_eq_left hmem]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Each regime active time `∫_s^t (if regime u = m then 1 else 0) du` is nonneg for `s ≤ t`. -/
theorem regime_len_nonneg {sw : Time → ℝ} {lamSw : ℝ} {s t : Time} (hst : s ≤ t) (m : ℤ) :
    0 ≤ ∫ u in s..t, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0 :=
  intervalIntegral.integral_nonneg hst fun _ _ => by split_ifs <;> norm_num

end GenericDyadicPastCutoff

section GenericSingleRegimeWindow

/-- Helper: `∫⁻ x, ofReal (c * exp (σ * x)) ∂(gaussianReal 0 1) = ofReal (c * exp (σ² / 2))`. -/
theorem lintegral_const_mul_exp_gaussianReal {c σ : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x : ℝ, ENNReal.ofReal (c * Real.exp (σ * x)) ∂(gaussianReal 0 1)
      = ENNReal.ofReal (c * Real.exp (σ ^ 2 / 2)) := by
  have hint : Integrable (fun x : ℝ => c * Real.exp (σ * x)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal σ).const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => mul_nonneg hc (Real.exp_pos _).le),
    integral_const_mul, integral_exp_mul_gaussianReal]

end GenericSingleRegimeWindow

section GenericSlotJumpBound

/-- Probability that a compound-Poisson `pauseLaw c unitExp` increment is strictly positive is
at most `c`. -/
theorem pauseLaw_unitExp_pos_le (c : ℝ≥0) :
    pauseLaw c unitExp (Set.Ioi (0 : ℝ)) ≤ ENNReal.ofReal (c : ℝ) := by
  have hzero : ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c unitExp {0} := by
    unfold pauseLaw
    rw [Measure.sum_apply _ (measurableSet_singleton 0)]
    refine le_trans ?_ (le_tsum (f := fun n : ℕ =>
      (poissonMeasure c {n} • sumLaw unitExp n) {0}) 0)
    simp [poissonMeasure_singleton, sumLaw, Real.exp_neg]
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx => ne_of_gt (Set.mem_Ioi.mp hx)
  refine (measure_mono hsub).trans ?_
  rw [prob_compl_eq_one_sub (measurableSet_singleton 0)]
  have hexp : 1 - (c : ℝ) ≤ Real.exp (-(c : ℝ)) := by linarith [Real.add_one_le_exp (-(c : ℝ))]
  have h1 : ENNReal.ofReal (1 - (c : ℝ)) ≤ pauseLaw c unitExp {0} :=
    (ENNReal.ofReal_le_ofReal hexp).trans hzero
  refine (tsub_le_tsub_left h1 1).trans ?_
  by_cases hc : (c : ℝ) ≤ 1
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hc
    have h0 : ENNReal.ofReal (1 - (c : ℝ)) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [h0, tsub_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hc.le

end GenericSlotJumpBound

end Unisono.Solutions.Adaptive.Unified
