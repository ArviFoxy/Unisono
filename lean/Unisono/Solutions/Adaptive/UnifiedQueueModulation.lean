/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedFullPriorMoments
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Averaging queue amplitudes in the repair allowance

The time-dependent multiplier in a log load is bounded above by
sigmoid(Z/2) at every time. Integrate that bound over the independent
amplitude coordinate of each regime before averaging over switching.
No independence of the sampling time and queue state is needed.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified.QueueModulation

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec.UnifiedWorld

/-- Ratio to the load bound obtained by replacing the modulation by one. -/
def factor (z : ℝ) : ℝ := Real.exp (sigmoid (1/2 * z) - 1)

def ratio : ℝ := Real.exp (-63/128)

theorem ratio_mem : ratio ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩

theorem factor_pos (z : ℝ) : 0 < factor z := Real.exp_pos _

theorem factor_measurable : Measurable factor :=
  (measurable_sigmoid.comp (measurable_id.const_mul (1/2 : ℝ)) |>.sub_const 1).exp

theorem modulation_le (x y : ℝ) : sigmoid x * Real.tanh y ≤ sigmoid x :=
  mul_le_of_le_one_right (sigmoid_pos _).le
    ((le_abs_self _).trans (Unisono.Spec.StreamingWorld.abs_tanh_le_one _))

private theorem centered (x : ℝ) : |sigmoid (1/2 * x) - 1/2| ≤ |1/8 * x| := by
  have hd (t : ℝ) (_ : t ∈ Set.univ) : ‖Real.sigmoid t * (1 - Real.sigmoid t)‖ ≤ 1/4 := by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _)))]
    nlinarith only [sq_nonneg (Real.sigmoid t - 1/2)]
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (Real.hasDerivAt_sigmoid t).hasDerivWithinAt) hd
    (Set.mem_univ 0) (Set.mem_univ (1/2 * x))
  rw [Real.sigmoid_zero, ← one_div, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/8)]
  exact h.trans_eq (by ring)

/-- Reflect one Gaussian coordinate. The centered logistic amplitude is
odd and contracts by at least a factor of eight. -/
private theorem reflected (z : ℝ) :
    factor z + factor (-z) ≤ Real.exp (-1/2) *
      (Real.exp (1/8 * z) + Real.exp (1/8 * (-z))) := by
  have h := Real.cosh_le_cosh.mpr (centered z)
  rw [Real.cosh_eq, Real.cosh_eq, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)] at h
  have hz : sigmoid (1/2 * (-z)) = 1 - sigmoid (1/2 * z) := by
    rw [mul_neg]
    linarith only [sigmoid_add_neg (1/2 * z)]
  unfold factor
  rw [hz, mul_neg, show sigmoid (1/2 * z) - 1 = -1/2 + (sigmoid (1/2 * z) - 1/2) by ring,
    show 1 - sigmoid (1/2 * z) - 1 = -1/2 + -(sigmoid (1/2 * z) - 1/2) by ring,
    Real.exp_add, Real.exp_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

theorem mean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hm : Measurable Z) (hz : HasLaw Z (gaussianReal 0 1) P) :
    ∫⁻ ω, ENNReal.ofReal (factor (Z ω)) ∂P ≤ ENNReal.ofReal ratio := by
  have hn : HasLaw (-Z) (gaussianReal 0 1) P := by
    simpa only [neg_zero] using gaussianReal_neg hz
  have hpt (ω : Ω) := ENNReal.ofReal_le_ofReal (reflected (Z ω))
  simp_rw [ENNReal.ofReal_add (factor_pos _).le (factor_pos _).le,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add (Real.exp_pos _).le
      (Real.exp_pos _).le] at hpt
  have h := lintegral_mono (μ := P) hpt
  have he := (hz.lintegral_comp factor_measurable.ennreal_ofReal.aemeasurable).trans
    (hn.lintegral_comp factor_measurable.ennreal_ofReal.aemeasurable).symm
  erw [lintegral_add_left (factor_measurable.comp hm).ennreal_ofReal,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
    lintegral_exp_of_hasLaw_gaussian hz, lintegral_exp_of_hasLaw_gaussian hn, ← he,
    mul_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show (-1/2:ℝ) + (1/8)^2/2 = -63/128 by norm_num] at h
  by_contra! hlt
  exact (ENNReal.add_lt_add hlt hlt).not_ge h

variable {H : Type} {R : ℕ} {T : Set (HyperCoord H R)}
  {Z C : HyperSpace H R → ℝ}

/-- The amplitude is independent of the unscaled cap. Their product
is independent of the coordinates selecting the current regime. -/
structure Separate (T : Set (HyperCoord H R)) (Z C : HyperSpace H R → ℝ) : Prop where
  amplitude : IndepFun (fun θ => ENNReal.ofReal (factor (Z θ)))
    (fun θ => ENNReal.ofReal (C θ)) hyperMeasure
  switches : IndepFun (fun θ => ENNReal.ofReal (factor (Z θ) * C θ))
    (fun θ (k : T) => θ k.1) hyperMeasure

theorem separate_of_disjoint (i : HyperCoord H R) (read : i.Val → ℝ)
    (hm : Measurable read) (he : ∀ θ, Z θ = read (θ i))
    {S : Set (HyperCoord H R)} (hd : Disjoint S T) (hi : i ∉ S) (ht : i ∉ T)
    {f' : ((c : S) → c.1.Val) → ℝ≥0∞}
    (hf : ∀ θ, ENNReal.ofReal (C θ) = f' fun c => θ c.1) (hfm : Measurable f') :
    Separate T Z C := by
  let a := fun x => ENNReal.ofReal (factor (read x))
  have ha : Measurable a := (factor_measurable.comp hm).ennreal_ofReal
  constructor
  · exact indepFun_hyper_of_disjoint (S := {i}) (T := S) (Set.disjoint_singleton_left.mpr hi)
      (f' := fun u => a (u ⟨i, rfl⟩)) (g' := f') (fun θ => by rw [he])
      hf (ha.comp (measurable_pi_apply _)) hfm
  · let U := insert i S
    let proj (v : (k : U) → k.1.Val) (k : S) := v ⟨k.1, Set.mem_insert_of_mem _ k.2⟩
    have hp : Measurable proj := Measurable.of_eval fun _ => measurable_pi_apply _
    refine indepFun_hyper_of_disjoint (S := U) (T := T)
      (Set.disjoint_insert_left.mpr ⟨ht, hd⟩)
      (f' := fun u => a (u ⟨i, Set.mem_insert _ _⟩) * f' (proj u)) (g' := id)
      (fun θ => ?_) (fun _ => rfl)
      (Measurable.mul (ha.comp (measurable_pi_apply (⟨i, Set.mem_insert _ _⟩ : U)))
        (hfm.comp hp)) measurable_id
    rw [ENNReal.ofReal_mul (factor_pos _).le, he, hf]

theorem Separate.integrate (h : Separate T Z C)
    (hm : Measurable Z) (hz : HasLaw Z (gaussianReal 0 1) hyperMeasure)
    (hc : Measurable C) {b : ℝ}
    (hb : ∫⁻ θ, ENNReal.ofReal (C θ) ∂hyperMeasure ≤ ENNReal.ofReal b) :
    ∫⁻ θ, ENNReal.ofReal (factor (Z θ) * C θ) ∂hyperMeasure ≤ ENNReal.ofReal (ratio * b) := by
  simp_rw [ENNReal.ofReal_mul (factor_pos _).le]
  rw [lintegral_mul_of_indepFun
    (show Measurable fun θ => ENNReal.ofReal (factor (Z θ)) from
      (factor_measurable.comp hm).ennreal_ofReal) hc.ennreal_ofReal h.amplitude,
    ENNReal.ofReal_mul ratio_mem.1.le]
  exact mul_le_mul' (mean_le hm hz) hb

end Unisono.Solutions.Adaptive.Unified.QueueModulation
