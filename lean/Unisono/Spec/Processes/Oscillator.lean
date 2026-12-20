/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.World
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

namespace Unisono.Spec.Streaming

open MeasureTheory

/-- A single $C^1$-smooth bounded frequency-wander band of amplitude at most
`ν` and correlation window `ϑ > 0`, driven by a continuous path `Z`. -/
def smoothBand (ν ϑ : ℝ) (Z : Time → ℝ) (t : Time) : ℝ :=
  (ν / ϑ) * ∫ u in (t - ϑ)..t, Real.tanh (Z u)

theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hlt : Real.sinh x ^ 2 < Real.cosh x ^ 2 := by linarith
  have h1 : |Real.sinh x| ^ 2 < |Real.cosh x| ^ 2 := by simpa [sq_abs] using hlt
  have h2 : |Real.sinh x| < |Real.cosh x| := by
    nlinarith [abs_nonneg (Real.sinh x), abs_nonneg (Real.cosh x)]
  rwa [abs_of_pos (Real.cosh_pos x)] at h2

theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := (abs_tanh_lt_one x).le

theorem continuous_tanh : Continuous Real.tanh := by
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-- Every smooth band is deterministically bounded by its amplitude `ν`. -/
theorem abs_smoothBand_le {ν ϑ : ℝ} (hν : 0 ≤ ν) (hϑ : 0 < ϑ) (Z : Time → ℝ) (t : Time) :
    |smoothBand ν ϑ Z t| ≤ ν := by
  unfold smoothBand
  rw [abs_mul, abs_of_nonneg (div_nonneg hν hϑ.le)]
  have hle : |∫ u in (t - ϑ)..t, Real.tanh (Z u)| ≤ 1 * |t - (t - ϑ)| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => Real.tanh (Z u))
      (a := t - ϑ) (b := t) (C := 1)
      (fun u _ => by simpa [Real.norm_eq_abs] using abs_tanh_le_one (Z u))
    simpa [Real.norm_eq_abs] using h
  have habs : |t - (t - ϑ)| = ϑ := by
    rw [show t - (t - ϑ) = ϑ by ring, abs_of_pos hϑ]
  rw [habs, one_mul] at hle
  calc (ν / ϑ) * |∫ u in (t - ϑ)..t, Real.tanh (Z u)|
      ≤ (ν / ϑ) * ϑ := mul_le_mul_of_nonneg_left hle (div_nonneg hν hϑ.le)
    _ = ν := div_mul_cancel₀ ν hϑ.ne'

/-- Every smooth band is deterministically Lipschitz with constant `2 * ν / ϑ`. -/
theorem abs_smoothBand_sub_le {ν ϑ : ℝ} (hν : 0 ≤ ν) (hϑ : 0 < ϑ) {Z : Time → ℝ}
    (hZ : Continuous Z) (t₁ t₂ : Time) :
    |smoothBand ν ϑ Z t₂ - smoothBand ν ϑ Z t₁| ≤ (2 * ν / ϑ) * |t₂ - t₁| := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => Real.tanh (Z u)) volume a b := fun a b =>
    (continuous_tanh.comp hZ).intervalIntegrable a b
  have hsplit : (∫ u in (t₂ - ϑ)..t₂, Real.tanh (Z u)) - (∫ u in (t₁ - ϑ)..t₁, Real.tanh (Z u))
      = (∫ u in t₁..t₂, Real.tanh (Z u)) - (∫ u in (t₁ - ϑ)..(t₂ - ϑ), Real.tanh (Z u)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (t₁ - ϑ) t₁) (hint t₁ t₂)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (t₁ - ϑ) (t₂ - ϑ))
      (hint (t₂ - ϑ) t₂)
    linarith
  have hb1 : |∫ u in t₁..t₂, Real.tanh (Z u)| ≤ 1 * |t₂ - t₁| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => Real.tanh (Z u))
      (a := t₁) (b := t₂) (C := 1) fun u _ => by
        simpa [Real.norm_eq_abs] using abs_tanh_le_one (Z u)
    simpa [Real.norm_eq_abs] using h
  have hb2 : |∫ u in (t₁ - ϑ)..(t₂ - ϑ), Real.tanh (Z u)| ≤ 1 * |(t₂ - ϑ) - (t₁ - ϑ)| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => Real.tanh (Z u))
      (a := t₁ - ϑ) (b := t₂ - ϑ) (C := 1) fun u _ => by
        simpa [Real.norm_eq_abs] using abs_tanh_le_one (Z u)
    simpa [Real.norm_eq_abs] using h
  have heq : |(t₂ - ϑ) - (t₁ - ϑ)| = |t₂ - t₁| := by congr 1; ring
  rw [heq] at hb2
  unfold smoothBand
  rw [← mul_sub, hsplit, abs_mul, abs_of_nonneg (div_nonneg hν hϑ.le)]
  have htri : |(∫ u in t₁..t₂, Real.tanh (Z u)) - (∫ u in (t₁ - ϑ)..(t₂ - ϑ), Real.tanh (Z u))|
      ≤ 2 * |t₂ - t₁| := by
    calc _ ≤ |∫ u in t₁..t₂, Real.tanh (Z u)| + |∫ u in (t₁ - ϑ)..(t₂ - ϑ), Real.tanh (Z u)| :=
          abs_sub _ _
      _ ≤ 1 * |t₂ - t₁| + 1 * |t₂ - t₁| := add_le_add hb1 hb2
      _ = 2 * |t₂ - t₁| := by ring
  calc (ν / ϑ) * _ ≤ (ν / ϑ) * (2 * |t₂ - t₁|) :=
        mul_le_mul_of_nonneg_left htri (div_nonneg hν hϑ.le)
    _ = (2 * ν / ϑ) * |t₂ - t₁| := by ring

theorem continuous_smoothBand {ν ϑ : ℝ} (hν : 0 ≤ ν) (hϑ : 0 < ϑ) {Z : Time → ℝ}
    (hZ : Continuous Z) : Continuous (smoothBand ν ϑ Z) := by
  refine Metric.continuous_iff.mpr fun t ε hε => ?_
  let L := 2 * ν / ϑ + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun t' ht' => ?_⟩
  rw [Real.dist_eq] at ht' ⊢
  have h1 := abs_smoothBand_sub_le hν hϑ hZ t t'
  have h2 : 2 * ν / ϑ < L := by simp [L]
  calc |smoothBand ν ϑ Z t' - smoothBand ν ϑ Z t|
      ≤ (2 * ν / ϑ) * |t' - t| := h1
    _ ≤ L * |t' - t| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left ht' hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Shifting the driving path shifts the smooth band identically. -/
theorem smoothBand_shift (ν ϑ : ℝ) (Z : Time → ℝ) (a t : Time) :
    smoothBand ν ϑ (fun u => Z (u + a)) t = smoothBand ν ϑ Z (t + a) := by
  unfold smoothBand
  congr 1
  rw [intervalIntegral.integral_comp_add_right (fun u => Real.tanh (Z u)) a]
  congr 1
  ring

end Unisono.Spec.Streaming
