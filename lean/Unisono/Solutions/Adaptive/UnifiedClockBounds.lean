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

open MeasureTheory ProbabilityTheory
open Unisono.Spec Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

section ClockWander

/-- `Real.tanh` is 1-Lipschitz on `ℝ`: `|Real.tanh x - Real.tanh y| ≤ |x - y|`. -/
theorem abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hsinh : ∀ z : ℝ, HasDerivAt Real.sinh (Real.cosh z) z := fun z => by
    have h1 : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
    rw [h1, Real.cosh_eq]
    have hd := ((Real.hasDerivAt_exp z).sub
      ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z))).div_const 2
    convert hd using 1
    · funext t; simp [Pi.sub_apply]
    · ring
  have hcosh : ∀ z : ℝ, HasDerivAt Real.cosh (Real.sinh z) z := fun z => by
    have h1 : Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
    rw [h1, Real.sinh_eq]
    have hd := ((Real.hasDerivAt_exp z).add
      ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z))).div_const 2
    convert hd using 1
    · funext t; simp [Pi.add_apply]
    · ring
  have hderiv : ∀ z : ℝ, HasDerivAt Real.tanh (1 / Real.cosh z ^ 2) z := fun z => by
    have h1 : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
    rw [h1]
    have hne : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    have hd := (hsinh z).div (hcosh z) hne
    have hsimp : (Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2
        = 1 / Real.cosh z ^ 2 := by
      have hid := Real.cosh_sq_sub_sinh_sq z
      rw [← sq, ← sq, hid]
    rwa [hsimp] at hd
  have hbound : ∀ z : ℝ, ‖(1 / Real.cosh z ^ 2 : ℝ)‖ ≤ 1 := fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (sq_pos_of_pos (Real.cosh_pos z))),
      div_le_one (sq_pos_of_pos (Real.cosh_pos z))]
    have h1 : (1 : ℝ) ≤ Real.cosh z := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp z, Real.add_one_le_exp (-z)]
    nlinarith
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.tanh) (f' := fun z => 1 / Real.cosh z ^ 2) (s := Set.univ) (C := 1)
    (fun z _ => (hderiv z).hasDerivWithinAt) (fun z _ => hbound z) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using hlip

/-- `clampLogRate` is 1-Lipschitz on `ℝ`. -/
theorem abs_clampLogRate_sub_le (x y : ℝ) : |clampLogRate x - clampLogRate y| ≤ |x - y| := by
  unfold clampLogRate
  have hpos : 0 < maxClockLogRate := maxClockLogRate_pos
  have hrew : maxClockLogRate * Real.tanh (x / maxClockLogRate)
      - maxClockLogRate * Real.tanh (y / maxClockLogRate)
      = maxClockLogRate * (Real.tanh (x / maxClockLogRate) - Real.tanh (y / maxClockLogRate)) := by
    ring
  rw [hrew, abs_mul, abs_of_pos hpos]
  calc maxClockLogRate * |Real.tanh (x / maxClockLogRate) - Real.tanh (y / maxClockLogRate)|
      ≤ maxClockLogRate * |x / maxClockLogRate - y / maxClockLogRate| :=
          mul_le_mul_of_nonneg_left (abs_tanh_sub_le _ _) hpos.le
    _ = |x - y| := by
          rw [← sub_div, abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']

/-- Total deterministic wander Lipschitz rate of host `h`'s clock given `θ : HyperPaths H R`. -/
def hostWanderLip (θ : HyperPaths H R) (h : H) : ℝ :=
  ∑ k : Fin 2, 2 * PathSample.hostWanderAmp θ h k / PathSample.hostWanderTime θ h k

theorem hostWanderLip_nonneg (θ : HyperPaths H R) (h : H) : 0 ≤ hostWanderLip θ h := by
  unfold hostWanderLip
  refine Finset.sum_nonneg fun k _ => div_nonneg ?_ (PathSample.logNorm_pos _ _ _).le
  exact mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le

end ClockWander

end Unisono.Solutions.Adaptive.Unified
