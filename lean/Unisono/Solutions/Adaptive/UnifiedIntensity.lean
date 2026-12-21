-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Models.UnifiedWorldLaws
public import Mathlib.Probability.Moments.SubGaussian
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Processes
  (Cells pausedPath)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

section TwoPhaseCoxHelpers

theorem softmaxLoad_le_exp (a : Fin 2 → ℝ) (k : Fin 2) :
    softmaxLoad a k ≤ Real.exp (a k) := by
  unfold softmaxLoad
  have hden : (1 : ℝ) ≤ 1 + ∑ l : Fin 2, Real.exp (a l) := by
    have hnn : 0 ≤ ∑ l : Fin 2, Real.exp (a l) :=
      Finset.sum_nonneg fun l _ => (Real.exp_pos (a l)).le
    linarith
  exact div_le_self (Real.exp_pos _).le hden

theorem softmaxLoad_pos (a : Fin 2 → ℝ) (k : Fin 2) : 0 < softmaxLoad a k := by
  unfold softmaxLoad
  have hnn : 0 ≤ ∑ l : Fin 2, Real.exp (a l) :=
    Finset.sum_nonneg fun l _ => (Real.exp_pos (a l)).le
  exact div_pos (Real.exp_pos _) (by linarith)

theorem continuous_softmaxLoad_fin2 {a : Time → Fin 2 → ℝ}
    (ha : ∀ l : Fin 2, Continuous fun u : Time => a u l) (k : Fin 2) :
    Continuous fun u : Time => softmaxLoad (a u) k := by
  unfold softmaxLoad
  simp_rw [Fin.sum_univ_two]
  have hden : ∀ u : Time, (0 : ℝ) < 1 + (Real.exp (a u 0) + Real.exp (a u 1)) := fun u => by
    have h0 := Real.exp_pos (a u 0)
    have h1 := Real.exp_pos (a u 1)
    linarith
  exact (Real.continuous_exp.comp (ha k)).div
    (continuous_const.add ((Real.continuous_exp.comp (ha 0)).add
      (Real.continuous_exp.comp (ha 1))))
    (fun u => (hden u).ne')

theorem sigmoid_le_exp (x : ℝ) : sigmoid x ≤ Real.exp x := by
  unfold sigmoid
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have h1 : 0 < 1 + Real.exp (-x) := by positivity
  rw [inv_le_iff_one_le_mul₀ h1]
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

/-- Elementary fractional-power sigmoid bound: for any `α ∈ [0, 1]` and `x : ℝ`,
`sigmoid x ≤ exp (α * x)`. -/
theorem sigmoid_le_exp_pow {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (x : ℝ) :
    sigmoid x ≤ Real.exp (α * x) := by
  by_cases hx : 0 ≤ x
  · have hle1 : sigmoid x ≤ 1 := (sigmoid_lt_one x).le
    have hge1 : 1 ≤ Real.exp (α * x) := Real.one_le_exp (mul_nonneg h0 hx)
    exact hle1.trans hge1
  · push Not at hx
    have hle_exp : sigmoid x ≤ Real.exp x := sigmoid_le_exp x
    have hmul : x ≤ α * x := by nlinarith
    exact hle_exp.trans (Real.exp_le_exp.mpr hmul)

theorem sigmoid_mul_tanh_le_one (x y : ℝ) : sigmoid x * Real.tanh y ≤ 1 := by
  have hs0 : 0 ≤ sigmoid x := (sigmoid_pos x).le
  have hs1 : sigmoid x ≤ 1 := (sigmoid_lt_one x).le
  have ht : Real.tanh y ≤ 1 := by
    have habs : |Real.tanh y| ≤ 1 := (Streaming.abs_tanh_lt_one y).le
    exact (le_abs_self _).trans habs
  calc sigmoid x * Real.tanh y ≤ sigmoid x * 1 := mul_le_mul_of_nonneg_left ht hs0
    _ = sigmoid x := mul_one _
    _ ≤ 1 := hs1

theorem twoPhase_load_identity {w m₁ m₂ load : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hm1 : 0 < m₁) (hm2 : 0 < m₂) :
    let μ := w * m₁ + (1 - w) * m₂
    m₁ * (w * load / μ) + m₂ * ((1 - w) * load / μ) = load := by
  intro μ
  have hμ : 0 < μ := add_pos (mul_pos hw0 hm1) (mul_pos (sub_pos.mpr hw1) hm2)
  field_simp [hμ.ne']
  dsimp only [μ]; ring

/-- Joint measurability of `regimeCumIntensity` at ANY `t : Time` (both `t ≥ 0` and `t ≤ 0`). -/
theorem measurable_regimeCumIntensity_all {Θ : Type*} [MeasurableSpace Θ]
    {sw : Θ → Time → ℝ} {lamSw : Θ → ℝ} {rate : Θ → ℤ → Time → ℝ}
    (hsw_m : ∀ t, Measurable fun θ => sw θ t)
    (hsw_rc : ∀ θ t, ContinuousWithinAt (sw θ) (Set.Ici t) t)
    (hlam_m : Measurable lamSw)
    (hrate_m : ∀ m, Measurable fun p : Θ × Time => rate p.1 m p.2)
    (m : ℤ) (t : Time) :
    Measurable fun θ : Θ => regimeCumIntensity (sw θ) (lamSw θ) (rate θ) m t := by
  have hreg := measurable_regimeIdx_uncurry hsw_m hsw_rc hlam_m
  have hms : MeasurableSet {p : Θ × Time | regimeIdx (sw p.1) (lamSw p.1) p.2 = m} :=
    (measurableSet_singleton m).preimage hreg
  have hint_m : Measurable fun p : Θ × Time =>
      if regimeIdx (sw p.1) (lamSw p.1) p.2 = m then rate p.1 m p.2 else 0 :=
    (hrate_m m).ite hms measurable_const
  rcases le_total (0 : ℝ) t with ht | ht
  · have heq : (fun θ : Θ => regimeCumIntensity (sw θ) (lamSw θ) (rate θ) m t)
        = fun θ => ∫ u, (if regimeIdx (sw θ) (lamSw θ) u = m then rate θ m u else 0)
            ∂(volume.restrict (Set.Ioc 0 t)) := by
      funext θ; unfold regimeCumIntensity; rw [intervalIntegral.integral_of_le ht]
    rw [heq]
    exact (hint_m.stronglyMeasurable.integral_prod_right').measurable
  · have heq : (fun θ : Θ => regimeCumIntensity (sw θ) (lamSw θ) (rate θ) m t)
        = fun θ => -(∫ u, (if regimeIdx (sw θ) (lamSw θ) u = m then rate θ m u else 0)
            ∂(volume.restrict (Set.Ioc t 0))) := by
      funext θ; unfold regimeCumIntensity
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
    rw [heq]
    exact (hint_m.stronglyMeasurable.integral_prod_right').measurable.neg

/-- Joint measurability of `switchedCoxRaw` at ANY `t : Time`. -/
theorem measurable_switchedCoxRaw_all {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {sw : Θ → Time → ℝ} {lamSw : Θ → ℝ} {rate₁ rate₂ : Θ → ℤ → Time → ℝ}
    {mean₁ mean₂ : Θ → ℤ → ℝ} {cell₁ cell₂ : Ω → ℤ → Cells}
    (hsw_m : ∀ t, Measurable fun θ => sw θ t)
    (hsw_rc : ∀ θ t, ContinuousWithinAt (sw θ) (Set.Ici t) t)
    (hlam_m : Measurable lamSw)
    (hrate₁_m : ∀ m, Measurable fun p : Θ × Time => rate₁ p.1 m p.2)
    (hrate₂_m : ∀ m, Measurable fun p : Θ × Time => rate₂ p.1 m p.2)
    (hmean₁_m : ∀ m, Measurable fun θ => mean₁ θ m)
    (hmean₂_m : ∀ m, Measurable fun θ => mean₂ θ m)
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (t : Time) :
    Measurable fun p : Θ × Ω =>
      switchedCoxRaw (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)) t := by
  have hreg_t : Measurable fun p : Θ × Ω => regimeIdx (sw p.1) (lamSw p.1) t :=
    (measurable_regimeIdx_uncurry hsw_m hsw_rc hlam_m).comp
      (measurable_fst.prodMk measurable_const)
  have hterm : ∀ m : ℤ, Measurable fun p : Θ × Ω =>
      mean₁ p.1 m * pausedPath (cell₁ p.2 m)
          (regimeCumIntensity (sw p.1) (lamSw p.1) (rate₁ p.1) m t)
        + mean₂ p.1 m * pausedPath (cell₂ p.2 m)
          (regimeCumIntensity (sw p.1) (lamSw p.1) (rate₂ p.1) m t) := fun m => by
    have hI₁ := measurable_regimeCumIntensity_all hsw_m hsw_rc hlam_m hrate₁_m m t
    have hI₂ := measurable_regimeCumIntensity_all hsw_m hsw_rc hlam_m hrate₂_m m t
    have hp₁ := measurable_pausedPath_uncurry.comp
      (((hcell₁_m m).comp measurable_snd).prodMk (hI₁.comp measurable_fst))
    have hp₂ := measurable_pausedPath_uncurry.comp
      (((hcell₂_m m).comp measurable_snd).prodMk (hI₂.comp measurable_fst))
    exact (((hmean₁_m m).comp measurable_fst).mul hp₁).add
      (((hmean₂_m m).comp measurable_fst).mul hp₂)
  let F : ℤ × (Θ × Ω) → ℝ := fun q =>
    ∑ m ∈ Finset.Icc (min 0 q.1) (max 0 q.1),
      (mean₁ q.2.1 m * pausedPath (cell₁ q.2.2 m)
          (regimeCumIntensity (sw q.2.1) (lamSw q.2.1) (rate₁ q.2.1) m t)
        + mean₂ q.2.1 m * pausedPath (cell₂ q.2.2 m)
          (regimeCumIntensity (sw q.2.1) (lamSw q.2.1) (rate₂ q.2.1) m t))
  have hF : Measurable F :=
    measurable_from_prod_countable_right fun k =>
      Finset.measurable_sum (Finset.Icc (min 0 k) (max 0 k)) fun m _ => hterm m
  have hcomp : (fun p : Θ × Ω =>
        switchedCoxRaw (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
          (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)) t)
      = F ∘ fun p : Θ × Ω => (regimeIdx (sw p.1) (lamSw p.1) t, p) := rfl
  rw [hcomp]
  exact hF.comp (hreg_t.prodMk measurable_id)

end TwoPhaseCoxHelpers

end Unisono.Solutions.Adaptive.Unified
