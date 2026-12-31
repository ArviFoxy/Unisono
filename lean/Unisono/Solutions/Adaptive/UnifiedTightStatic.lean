-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightMoments
public import Unisono.Solutions.Adaptive.UnifiedTightDecomp
import Unisono.Solutions.Adaptive.UnifiedTightRisk
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedQueueModulation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Static contribution to synchronization

A link's static directional split is logistic-normal. Integrate a bounded
envelope for its squared displacement. For two distinct links reflect one
split innovation to cancel the mixed moment. Both steps precede selection
by playback, which may itself be correlated with either innovation.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Processes (pairOf)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified (hasLaw_dynCoord_fp measurable_baseSplit
  hasLaw_hyperCoord_fp gaussianReal_Iic_eq_Ioi_neg)

variable {H : Type} {R : ℕ}

private def splitKernel (a x : ℝ) : ℝ := Real.exp (-((a * x / 2) ^ 2))

private def splitSecond (a x : ℝ) : ℝ :=
  Real.cosh (a * x / 2) ^ 2 * splitKernel a x ^ 2

private def splitEnvelope (a x : ℝ) : ℝ :=
  let u := (splitKernelMoments a).1 / (splitKernelMoments a).2
  (1 - 2 * u * splitKernel a x + u ^ 2 * splitSecond a x) / 4

private theorem splitKernelMoments_real (a : ℝ) :
    splitKernelMoments a = (1 / Real.sqrt (1 + a * a / 2),
      (1 + Real.exp (a * a / (2 * (1 + a * a)))) / (2 * Real.sqrt (1 + a * a))) := by
  unfold splitKernelMoments
  rw [show (sQ 2 1 : ℝ) = 2 by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num]
  rfl

private theorem splitMomentCap_real (a : ℝ) :
    splitMomentCap a = (1 - (splitKernelMoments a).1 * (splitKernelMoments a).1 /
      (splitKernelMoments a).2) / 4 := by
  unfold splitMomentCap
  rw [show (sQ 4 1 : ℝ) = 4 by change ((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 4; norm_num]
  rfl

private theorem splitSecond_pos (a : ℝ) : 0 < (splitKernelMoments a).2 := by
  have hd : 0 < 1 + a * a := by nlinarith [sq_nonneg a]
  rw [splitKernelMoments_real]
  exact div_pos (add_pos zero_lt_one (Real.exp_pos _)) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd))

private theorem sigmoid_sq_eq (x : ℝ) :
    (sigmoid x - 1 / 2) ^ 2 = (1 - (Real.cosh (x / 2) ^ 2)⁻¹) / 4 := by
  have h := Real.cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, Real.cosh_eq] at h
  have hcosh : Real.cosh (x / 2) ^ 2 = (Real.exp x + Real.exp (-x) + 2) / 4 := by
    linarith only [h, Real.cosh_sq (x / 2)]
  rw [hcosh, sigmoid, Real.exp_neg]
  have he := Real.exp_pos x
  field_simp
  ring

/-- Positive part of the square-completion estimate returned when the
spread is a fraction of its maximum. -/
private def splitGain (a x : ℝ) : ℝ :=
  let u := (splitKernelMoments a).1 / (splitKernelMoments a).2
  u ^ 2 * (splitSecond a x - splitKernel a x ^ 2) / 4

private theorem splitGain_nonneg (a x : ℝ) : 0 ≤ splitGain a x := by
  have h : 1 ≤ Real.cosh (a * x / 2) ^ 2 := one_le_pow₀ (Real.one_le_cosh _)
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (le_mul_of_one_le_left (sq_nonneg _) h))) (by norm_num)

/-- Every odd term of sinh contracts at least linearly. -/
private theorem scaled_cosh {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (z : ℝ) :
    Real.cosh (s * z) ^ 2 ≤ 1 + s ^ 2 * (Real.cosh z ^ 2 - 1) := by
  have h (x : ℝ) (hx : 0 ≤ x) : Real.sinh (s * x) ^ 2 ≤ s ^ 2 * Real.sinh x ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (mul_nonneg hs hx))
    refine hasSum_le (fun n => ?_) (Real.hasSum_sinh (s * x)) ((Real.hasSum_sinh x).mul_left s)
    rw [mul_pow, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    rw [pow_succ]
    exact mul_le_of_le_one_left hs (pow_le_one₀ hs hs')
  have hz : Real.sinh (s * z) ^ 2 ≤ s ^ 2 * Real.sinh z ^ 2 := by
    rcases le_total 0 z with h₁ | h₁
    · exact h _ h₁
    · simpa only [mul_neg, Real.sinh_neg, neg_sq] using h (-z) (neg_nonneg.mpr h₁)
  rw [show Real.cosh z ^ 2 - 1 = Real.sinh z ^ 2 by linarith only [Real.cosh_sq_sub_sinh_sq z]]
  linarith only [hz, Real.cosh_sq_sub_sinh_sq (s * z)]

private theorem sigmoid_sq_gain (a x : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (sigmoid (s * (a * x)) - 1 / 2) ^ 2 + (1 - s ^ 2) * splitGain a x ≤ splitEnvelope a x := by
  let z := a * x / 2
  let C := Real.cosh (s * z) ^ 2
  let q := splitKernel a x
  let u := (splitKernelMoments a).1 / (splitKernelMoments a).2
  have hc : 0 < C := pow_pos (Real.cosh_pos _) _
  have h : 2 * u * q - u ^ 2 * (C * q ^ 2) ≤ C⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hc]
    nlinarith only [sq_nonneg (1 - u * C * q)]
  have ht := mul_le_mul_of_nonneg_left (scaled_cosh hs hs' z)
    (mul_nonneg (sq_nonneg u) (sq_nonneg q))
  rw [sigmoid_sq_eq, mul_div_assoc]
  change (1 - C⁻¹) / 4 + (1 - s ^ 2) * (u ^ 2 * (Real.cosh z ^ 2 * q ^ 2 - q ^ 2) / 4) ≤
    (1 - 2 * u * q + u ^ 2 * (Real.cosh z ^ 2 * q ^ 2)) / 4
  unfold C at *
  linarith only [h, ht]

private theorem splitEnvelope_nonneg (a x : ℝ) : 0 ≤ splitEnvelope a x := by
  have h := sigmoid_sq_gain a x zero_le_one le_rfl
  simp only [one_mul, one_pow, sub_self, zero_mul, add_zero] at h
  exact (sq_nonneg _).trans h

private theorem splitSecond_le (a x : ℝ) : splitSecond a x ≤ splitKernel a x := by
  have h := pow_le_pow_left₀ (Real.cosh_pos (a * x / 2)).le (Real.cosh_le_exp_half_sq _) 2
  rw [pow_two (Real.exp _), ← Real.exp_add, add_halves] at h
  unfold splitSecond splitKernel
  rw [Real.exp_neg]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  field_simp

private theorem integrable_splitKernel (a : ℝ) :
    Integrable (splitKernel a) (gaussianReal 0 1) := by
  unfold splitKernel
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

private def shiftedKernel (a t x : ℝ) : ℝ := splitKernel a x ^ 2 * Real.exp (t * x)

private theorem integral_shiftedKernel (a t : ℝ) :
    ∫ x, shiftedKernel a t x ∂gaussianReal 0 1 =
      Real.exp (t ^ 2 / (2 * (1 + a * a))) / Real.sqrt (1 + a * a) := by
  let d := 1 + a * a
  have hd : 0 < d := by unfold d; nlinarith [sq_nonneg a]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • shiftedKernel a t x =
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (t ^ 2 / (2 * d))) *
        Real.exp (-(d / 2) * (x - t / d) ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
      shiftedKernel, splitKernel, pow_two (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    unfold d
    ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(d / 2) * x ^ 2)) (t / d),
    integral_gaussian, show Real.pi / (d / 2) = 2 * Real.pi / d by field_simp,
    Real.sqrt_div (by positivity)]
  change _ = Real.exp (t ^ 2 / (2 * d)) / Real.sqrt d
  field_simp

private theorem integrable_shiftedKernel (a t : ℝ) :
    Integrable (shiftedKernel a t) (gaussianReal 0 1) := by
  have hd : 0 < 1 + a * a := by nlinarith [sq_nonneg a]
  by_contra h
  have he := integral_shiftedKernel a t
  rw [integral_undef h] at he
  exact (ne_of_lt (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hd))) he

private theorem splitSecond_eq (a x : ℝ) :
    splitSecond a x =
      (2 * shiftedKernel a 0 x + shiftedKernel a a x + shiftedKernel a (-a) x) / 4 := by
  have h := Real.cosh_two_mul (a * x / 2)
  rw [show 2 * (a * x / 2) = a * x by ring, Real.cosh_eq] at h
  have hcosh : Real.cosh (a * x / 2) ^ 2 =
      (Real.exp (a * x) + Real.exp (-(a * x)) + 2) / 4 := by
    linarith only [h, Real.cosh_sq (a * x / 2)]
  simp only [splitSecond, hcosh, shiftedKernel, zero_mul, Real.exp_zero, neg_mul]
  ring

private theorem integrable_splitSecond (a : ℝ) :
    Integrable (splitSecond a) (gaussianReal 0 1) := by
  rw [funext (splitSecond_eq a)]
  exact ((((integrable_shiftedKernel a 0).const_mul 2).add
    (integrable_shiftedKernel a a)).add (integrable_shiftedKernel a (-a))).div_const 4

private theorem integral_splitSecond (a : ℝ) :
    ∫ x, splitSecond a x ∂gaussianReal 0 1 = (splitKernelMoments a).2 := by
  have h := (integrable_shiftedKernel a 0).const_mul (2 : ℝ)
  have h' : Integrable (fun x => 2 * shiftedKernel a 0 x + shiftedKernel a a x)
      (gaussianReal 0 1) := h.add (integrable_shiftedKernel a a)
  simp_rw [splitSecond_eq]
  rw [integral_div, integral_add h'
    (integrable_shiftedKernel a (-a)), integral_add h (integrable_shiftedKernel a a),
    integral_const_mul, integral_shiftedKernel, integral_shiftedKernel, integral_shiftedKernel,
    splitKernelMoments_real, neg_sq, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
    Real.exp_zero, pow_two a]
  dsimp only
  ring

private theorem integral_splitKernel (a : ℝ) :
    ∫ x, splitKernel a x ∂gaussianReal 0 1 = (splitKernelMoments a).1 := by
  rw [splitKernelMoments_real]
  exact Unisono.Solutions.Adaptive.Unified.QueueModulation.gaussian_kernel a

private theorem integrable_splitEnvelope (a : ℝ) :
    Integrable (splitEnvelope a) (gaussianReal 0 1) := by
  let u := (splitKernelMoments a).1 / (splitKernelMoments a).2
  exact (((integrable_const (1 : ℝ)).sub ((integrable_splitKernel a).const_mul
    (2 * u))).add ((integrable_splitSecond a).const_mul (u ^ 2))).div_const 4

private theorem integral_splitEnvelope (a : ℝ) :
    ∫ x, splitEnvelope a x ∂gaussianReal 0 1 = splitMomentCap a := by
  let u := (splitKernelMoments a).1 / (splitKernelMoments a).2
  have h := (integrable_splitKernel a).const_mul (2 * u)
  have h' : Integrable (fun x => 1 - 2 * u * splitKernel a x) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).sub h
  have hb := splitSecond_pos a
  unfold splitEnvelope
  rw [integral_div, integral_add h'
    ((integrable_splitSecond a).const_mul (u ^ 2)), integral_sub (integrable_const _) h,
    integral_const_mul, integral_const_mul, integral_splitKernel, integral_splitSecond,
    integral_const, probReal_univ, one_smul, splitMomentCap_real]
  unfold u
  field_simp
  ring

private theorem lintegral_splitEnvelope (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (splitEnvelope a x) ∂gaussianReal 0 1 =
      ENNReal.ofReal (splitMomentCap a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_splitEnvelope a)
    (ae_of_all _ (splitEnvelope_nonneg a)), integral_splitEnvelope]

theorem splitMomentCap_nonneg (a : ℝ) : 0 ≤ splitMomentCap a := by
  rw [← integral_splitEnvelope]
  exact integral_nonneg (splitEnvelope_nonneg a)

/-- The additional moment cannot increase the static estimate, for
any spread, including zero. -/
theorem splitMomentCap_le (a : ℝ) : splitMomentCap a ≤ splitVarianceCap a := by
  have h := integral_mono (integrable_splitSecond a) (integrable_splitKernel a)
    (splitSecond_le a)
  rw [integral_splitKernel, integral_splitSecond] at h
  have hb := splitSecond_pos a
  have ha := hb.trans_le h
  have hu : (splitKernelMoments a).1 ≤ (splitKernelMoments a).1 * (splitKernelMoments a).1 /
      (splitKernelMoments a).2 :=
    (le_div_iff₀ hb).mpr (mul_le_mul_of_nonneg_left h ha.le)
  rw [splitVarianceCap_real, splitMomentCap_real]
  rw [splitKernelMoments_real] at hu ⊢
  exact div_le_div_of_nonneg_right (sub_le_sub_left hu _) (by norm_num)

theorem splitVarianceCap_nonneg (a : ℝ) : 0 ≤ splitVarianceCap a := by
  rw [splitVarianceCap_real]
  have h : 1 ≤ Real.sqrt (1 + a * a / 2) :=
    (Real.le_sqrt zero_le_one (by nlinarith [sq_nonneg a])).mpr (by nlinarith [sq_nonneg a])
  exact div_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h (by linarith only [h]))) (by norm_num)

private theorem splitGain_eq (a x : ℝ) :
    splitGain a x = ((splitKernelMoments a).1 / (splitKernelMoments a).2) ^ 2 *
      (splitSecond a x - shiftedKernel a 0 x) / 4 := by
  simp only [splitGain, shiftedKernel, zero_mul, Real.exp_zero, mul_one]

private theorem integral_splitGain (a : ℝ) :
    ∫ x, splitGain a x ∂gaussianReal 0 1 = splitCreditSlope a := by
  simp_rw [splitGain_eq]
  rw [integral_div, integral_const_mul, integral_sub (integrable_splitSecond a)
    (integrable_shiftedKernel a 0), integral_splitSecond, integral_shiftedKernel,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, Real.exp_zero, pow_two]
  unfold splitCreditSlope
  rw [show (sQ 4 1 : ℝ) = 4 by change ((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 4; norm_num]
  rfl

theorem splitCreditSlope_nonneg (a : ℝ) : 0 ≤ splitCreditSlope a := by
  rw [← integral_splitGain]
  exact integral_nonneg (splitGain_nonneg a)

theorem splitCreditSlope_pos {a : ℝ} (ha : 0 < a) : 0 < splitCreditSlope a := by
  let d := Real.sqrt (1 + a * a)
  have hd : 0 < d := by unfold d; positivity
  have h : 1 / d < (splitKernelMoments a).2 := by
    rw [splitKernelMoments_real]
    have he := Real.one_lt_exp_iff.mpr (by positivity : 0 < a * a / (2 * (1 + a * a)))
    change 1 / d < (1 + Real.exp _) / (2 * d)
    rw [← div_div, div_lt_div_iff_of_pos_right hd]
    linarith only [he]
  have hu : 0 < (splitKernelMoments a).1 / (splitKernelMoments a).2 := by
    apply div_pos _ (splitSecond_pos _)
    rw [splitKernelMoments_real]
    dsimp only; positivity
  unfold splitCreditSlope
  rw [show (sQ 4 1 : ℝ) = 4 by change ((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 4; norm_num]
  exact div_pos (mul_pos (mul_pos hu hu) (sub_pos.mpr h)) (by norm_num)

private theorem lintegral_splitGain (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (splitGain a x) ∂gaussianReal 0 1 =
      ENNReal.ofReal (splitCreditSlope a) := by
  have hm : Integrable (splitGain a) (gaussianReal 0 1) := by
    change Integrable (fun x => splitGain a x) _
    simp_rw [splitGain_eq]
    exact (((integrable_splitSecond a).sub (integrable_shiftedKernel a 0)).const_mul _).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ (splitGain_nonneg a)),
    integral_splitGain]

/-- Lower bound on the missing spread, without decorrelating RTT from
the log odds. The scalar k will be chosen after integration. -/
private theorem spread_discount (t y k : ℝ) (ht : 0 ≤ t) :
    2 * k * t + (max 0 (k-t))^2 ≤ t ^ 2 * (1 - sigmoid y ^ 2) + k ^ 2 * (1 + Real.exp y / 2) := by
  let d := 1 + Real.exp y / 2
  have hd : 0 < d := by unfold d; positivity
  have h : d⁻¹ ≤ 1 - sigmoid y ^ 2 := by
    unfold d sigmoid
    rw [Real.exp_neg]
    have hx := Real.exp_pos y
    field_simp
    linarith only [hx]
  rcases le_total t k with htk | htk
  · have hx : 1 - Real.exp y / 2 ≤ d⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hd]
      unfold d
      nlinarith only [sq_nonneg (Real.exp y)]
    have hs : sigmoid y ^ 2 ≤ Real.exp y / 2 := by linarith only [hx, h]
    have hm := mul_le_mul (pow_le_pow_left₀ ht htk 2) hs (sq_nonneg _) (sq_nonneg k)
    rw [max_eq_right (sub_nonneg.mpr htk)]
    linarith only [hm]
  rw [max_eq_left (sub_nonpos.mpr htk), zero_pow (by decide : 2 ≠ 0), add_zero]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left h (sq_nonneg t)) (k ^ 2 * d))
  rw [← div_eq_mul_inv, ← sub_le_iff_le_add, le_div_iff₀ hd]
  linarith only [sq_nonneg (t - k * d)]

/-- A common lower envelope for the smaller directional fraction,
independent of the path scores and the round-trip floor. -/
def smallerShare (a x : ℝ) : ℝ := sigmoid (-|a*x|)

private theorem measurable_smallerShare (a : ℝ) : Measurable (smallerShare a) := by
  unfold smallerShare sigmoid
  fun_prop

private theorem smallerShare_bounds (a x : ℝ) : smallerShare a x ∈ Set.Icc (0 : ℝ) (1/2) := by
  refine ⟨(sigmoid_pos _).le, ?_⟩
  have h : sigmoid (-|a*x|) ≤ sigmoid 0 :=
    Real.sigmoid_strictMono.monotone (neg_nonpos.mpr (abs_nonneg _))
  exact h.trans_eq (by norm_num [sigmoid])

theorem integrable_smallerShare (a : ℝ) : Integrable (smallerShare a) (gaussianReal 0 1) := by
  refine (integrable_const (1/2 : ℝ)).mono' (measurable_smallerShare a).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (smallerShare_bounds a x).1]
  exact (smallerShare_bounds a x).2

/-- Bound the mean absolute displacement by its RMS. This is applied
to a single standard normal before integrating over the path scores. -/
theorem smallerShare_mean (a : ℝ) :
    ENNReal.ofReal (max 0 (1/2 - Real.sqrt (splitMomentCap a))) ≤
      ∫⁻ x, ENNReal.ofReal (smallerShare a x) ∂gaussianReal 0 1 := by
  let μ := gaussianReal 0 1
  have hi := integrable_smallerShare a
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (smallerShare_bounds a x).1)]
  refine ENNReal.ofReal_le_ofReal (max_le (integral_nonneg fun x => (smallerShare_bounds a x).1) ?_)
  let d := 1/2 - ∫ x, smallerShare a x ∂μ
  rw [sub_le_comm]
  by_cases hd : d ≤ 0
  · exact hd.trans (Real.sqrt_nonneg _)
  have hp := le_of_not_ge hd
  refine (Real.le_sqrt hp (splitMomentCap_nonneg _)).mpr ?_
  have h : (∫ x, 2*d * (1/2 - smallerShare a x) ∂μ) ≤
      ∫ x, d^2 + splitEnvelope a x ∂μ := by
    refine integral_mono (((integrable_const (1/2 : ℝ)).sub hi).const_mul (2*d))
      ((integrable_const (d^2)).add (integrable_splitEnvelope a)) ?_
    intro x
    have h₁ : 1/2 - smallerShare a x ≤ Real.sqrt (splitEnvelope a x) := by
      rw [Real.le_sqrt (sub_nonneg.mpr (smallerShare_bounds a x).2) (splitEnvelope_nonneg _ _),
        sub_sq_comm, smallerShare, sigmoid_sq_eq]
      have hs := sigmoid_sq_gain a x zero_le_one le_rfl
      simp only [one_mul, one_pow, sub_self, zero_mul, add_zero, sigmoid_sq_eq] at hs
      rcases abs_choice (a*x) with h|h
      · rw [h, neg_div, Real.cosh_neg]; exact hs
      · rw [h, neg_neg]; exact hs
    apply (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*d by positivity)).trans
    nlinarith only [sq_nonneg (d - Real.sqrt (splitEnvelope a x)),
      Real.sq_sqrt (splitEnvelope_nonneg a x)]
  rw [integral_const_mul, integral_sub (integrable_const _) hi, integral_add (integrable_const _)
    (integrable_splitEnvelope a)] at h
  simp only [integral_const, probReal_univ, one_smul, integral_splitEnvelope] at h
  change 2*d*d ≤ d^2 + splitMomentCap a at h
  linarith only [h]

set_option linter.concreteInstances false
variable [DecidableEq H] [pop : WorldPrior ℝ]

/-- Signed propagation error. Truncation depends only on the hyperparameters,
so it commutes with reflection of a split innovation. -/
def staticOffset (s i : H) (B : ℝ) (p : UnifiedSpace H R) : ℝ :=
  if PathSample.baseRtt (extractHyper p.1) s i ≤ B then
    (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) s i - 1 / 2) *
      PathSample.baseRtt (extractHyper p.1) s i
  else 0

theorem staticOffset_self (s : H) (B : ℝ) (p : UnifiedSpace H R) :
    staticOffset s s B p = 0 := by
  simp [staticOffset, PathSample.baseSplit]

theorem measurable_staticOffset (s i : H) (B : ℝ) :
    Measurable (staticOffset (R := R) s i B) := by
  have h : Measurable fun p : UnifiedSpace H R => PathSample.baseRtt (extractHyper p.1) s i :=
    (measurable_baseRtt_hyper s i).comp measurable_fst
  exact Measurable.ite (measurableSet_le h measurable_const)
    (((measurable_baseSplit s i).sub measurable_const).mul h) measurable_const

/-! ### First moments of the two correlated link quantities -/

private def tailScore (b w x : ℝ) : ℝ≥0∞ :=
  if b < w + (rttPrivateLoad : ℝ) * x then ENNReal.ofReal (Real.exp (w + (rttPrivateLoad : ℝ) * x)) else 0

omit pop in
theorem normal_tail_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hz : HasLaw Z (gaussianReal 0 1) P) (a z : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Z ω)) * (Set.Ioi z).indicator 1 (Z ω) ∂P =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2) * standardNormalMass (a - z)) := by
  have hi : Measurable ((Set.Ioi z).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Ioi
  have hm : Measurable fun x : ℝ =>
      ENNReal.ofReal (Real.exp (a*x)) * (Set.Ioi z).indicator 1 x := Measurable.mul (by fun_prop) hi
  rw [← lintegral_map' hm.aemeasurable hz.aemeasurable, hz.map_eq,
    lintegral_normal_shift a hi, ENNReal.ofReal_mul (Real.exp_pos _).le,
    standardNormalMass, ofReal_measureReal, gaussianReal_Iic_eq_Ioi_neg, neg_sub,
    ← lintegral_indicator_one measurableSet_Ioi]
  congr 1
  refine lintegral_congr fun x => ?_
  simp only [Set.indicator, Set.mem_Ioi, sub_lt_iff_lt_add, Pi.one_apply]

omit [DecidableEq H] in
private theorem tailScore_integral [TimingSupport pop] {i j : H} (hij : i ≠ j) (h : H) (b : ℝ) :
    let σ := Real.sqrt rttLogVariance
    ∫⁻ θ : HyperSpace H R, tailScore b (sharedRttLog (pairOf i j hij) θ)
      (θ (.xiHostNet h)) ∂hyperMeasure =
      ENNReal.ofReal (Real.exp (rttLogVariance / 2) * standardNormalMass (σ - b / σ)) := by
  intro σ
  let z := pairOf i j hij
  have hσ : 0 < σ := Real.sqrt_pos.mpr rttLogVariance_pos
  have ht := normal_tail_moment (hasLaw_rttEndpoint (R := R) (z := z) h) σ (b / σ)
  rw [show σ ^ 2 = rttLogVariance from Real.sq_sqrt rttLogVariance_pos.le] at ht
  refine Eq.trans ?_ ht
  refine lintegral_congr fun θ => ?_
  rw [mul_div_cancel₀ _ hσ.ne']
  unfold σ at hσ ⊢
  simp only [tailScore, rttPrivateLoad_eq, Set.indicator, Set.mem_Ioi, div_lt_div_iff_of_pos_right hσ,
    Pi.one_apply, mul_ite, mul_one, mul_zero, z]
  rfl

def admittedRtt (i j : H) (b : ℝ) (θ : HyperSpace H R) : ℝ :=
  let t := PathSample.baseRtt (extractHyper θ) i j
  if t ≤ b then t else 0

theorem measurable_admittedRtt (i j : H) (b : ℝ) :
    Measurable (admittedRtt (R := R) i j b) :=
  Measurable.ite (measurableSet_le (measurable_baseRtt_hyper _ _) measurable_const)
    (measurable_baseRtt_hyper _ _) measurable_const

section Admitted
variable [support : TimingSupport pop]

omit support in
theorem admittedRtt_nonneg (i j : H) (b : ℝ) (θ : HyperSpace H R) :
    0 ≤ admittedRtt i j b θ := by
  unfold admittedRtt
  dsimp only
  split
  · exact PathSample.baseRtt_nonneg _ _ _
  · exact le_rfl

/-- Zero the round trip above the admission threshold. The integral
still uses the whole prior, with no renormalization. -/
theorem admittedRtt_sq_le {s i : H} (hi : s ≠ i) (b : ℝ) {U : ℝ}
    (hu : fpBaseRttTruncSq b ≤ U) :
    (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (admittedRtt s i b θ ^ 2)
      ∂hyperMeasure) ≤ ENNReal.ofReal U := by
  refine le_trans ?_ ((unified_baseRtt_sq_trunc_lintegral_le (R := R) hi b).trans
    (ENNReal.ofReal_le_ofReal hu))
  refine lintegral_mono fun θ => ?_
  simp only [admittedRtt, Set.indicator, Set.mem_ofPred_eq]
  split <;> simp

theorem rtt_first_moment {i j : H} (hij : i ≠ j) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.baseRtt (extractHyper θ) i j) ∂hyperMeasure =
      ENNReal.ofReal (2 * pop.rtt.median * Real.exp (rttLogVariance / 2) *
        standardNormalMass ((rttPrivateLoad : ℝ) / Real.sqrt 2)) := by
  have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  have h := rtt_exp_moment (R := R) hij (pairOf i j hij) 1
  simp only [one_mul, one_pow, rttPrivateLoad_eq] at h
  simp_rw [baseRtt_private hij, ENNReal.ofReal_mul hp.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, ← ENNReal.ofReal_mul hp.le,
    rttPrivateLoad_eq]
  congr 1
  ring

/-- Subtract the two endpoint tails from the exact first moment of the
selected endpoint. Counting a double exceedance twice only lowers the result. -/
theorem admittedRtt_mean_lower {i j : H} (hij : i ≠ j) {b : ℝ} (hb : 0 < b) :
    let σ := Real.sqrt rttLogVariance
    ENNReal.ofReal (2 * pop.rtt.median * Real.exp (rttLogVariance / 2) *
        (standardNormalMass ((rttPrivateLoad : ℝ) / Real.sqrt 2) -
          standardNormalMass (σ - Real.log (b / pop.rtt.median) / σ))) ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (admittedRtt i j b θ) ∂hyperMeasure := by
  intro σ
  have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  let z := pairOf i j hij
  let l := Real.log (b / pop.rtt.median)
  let F := fun h (θ : HyperSpace H R) => tailScore l (sharedRttLog z θ) (θ (.xiHostNet h))
  have hf (h) : Measurable (F h) := by
    unfold F tailScore sharedRttLog
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have ht (θ : HyperSpace H R) : ENNReal.ofReal (PathSample.baseRtt (extractHyper θ) i j) ≤
      ENNReal.ofReal (admittedRtt i j b θ) + ENNReal.ofReal pop.rtt.median * (F i θ + F j θ) := by
    unfold admittedRtt
    dsimp only
    split
    · exact le_add_right le_rfl
    next h =>
      rw [baseRtt_private hij, ← rttPrivateLoad_eq] at h ⊢
      have hl : l < sharedRttLog z θ + (rttPrivateLoad : ℝ) * max (θ (.xiHostNet i)) (θ (.xiHostNet j)) := by
        rw [show l = Real.log (b / pop.rtt.median) from rfl, Real.log_lt_iff_lt_exp (by positivity)]
        exact (div_lt_iff₀ hp).mpr ((not_le.mp h).trans_eq (mul_comm _ _))
      rw [ENNReal.ofReal_zero, zero_add, ENNReal.ofReal_mul hp.le]
      apply mul_le_mul_right
      rcases le_total (θ (.xiHostNet i)) (θ (.xiHostNet j)) with he | he
      · rw [max_eq_right he] at hl ⊢
        exact le_add_left (le_of_eq (ite_eq_left hl).symm)
      · rw [max_eq_left he] at hl ⊢
        exact le_add_right (le_of_eq (ite_eq_left hl).symm)
  have h := lintegral_mono (μ := hyperMeasure) ht
  rw [rtt_first_moment hij, lintegral_add_left (measurable_admittedRtt _ _ _).ennreal_ofReal,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hf i)] at h
  unfold F at h
  rw [tailScore_integral hij i, tailScore_integral hij j] at h
  have hn := mul_nonneg (Real.exp_pos (rttLogVariance / 2)).le
    (standardNormalMass_nonneg (σ - l / σ))
  rw [← ENNReal.ofReal_add hn hn, ← ENNReal.ofReal_mul hp.le] at h
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg (by positivity) (standardNormalMass_nonneg _)),
    tsub_le_iff_right]
  convert h using 3
  ring

/-- Log odds of directional spread relative to its physical maximum. -/
def splitLogOdds {i j : H} (hij : i ≠ j) (θ : HyperSpace H R) : ℝ :=
  let z := pairOf i j hij
  pop.split.intercept + pop.split.slope *
    (PathSample.xiPairNet (extractHyper θ) i j + pop.routeSplit * θ (.xiPairRoute z)) +
    pop.split.sd * θ (.pairSplitSpreadG z)

omit [DecidableEq H] in
private theorem splitLogOdds_eq {i j : H} (hij : i ≠ j) (θ : HyperSpace H R) :
    let z := pairOf i j hij
    splitLogOdds hij θ = pop.split.intercept +
      (pop.split.slope * pop.sharedNetwork * θ .xiGlobalNet +
        pop.split.slope * pop.routeSplit * θ (.xiPairRoute z) +
        pop.split.sd * θ (.pairSplitSpreadG z) +
        pop.split.slope * pop.privateNetwork * max (θ (.xiHostNet i)) (θ (.xiHostNet j))) := by
  intro z
  unfold splitLogOdds
  rw [network_max]
  dsimp only [z]
  ring

omit [DecidableEq H] in
theorem measurable_splitLogOdds {i j : H} (hij : i ≠ j) :
    Measurable (splitLogOdds (R := R) hij) := by
  change Measurable fun θ : HyperSpace H R => splitLogOdds hij θ
  simp_rw [splitLogOdds_eq]
  fun_prop

omit [DecidableEq H] in
theorem splitOdds_first_moment {i j : H} (hij : i ≠ j) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (1 + Real.exp (splitLogOdds hij θ) / 2) ∂hyperMeasure =
      ENNReal.ofReal (1 + Real.exp splitOddsExponent * standardNormalMass splitOrderZ) := by
  let z := pairOf i j hij
  have h := pairScore_exp (R := R) hij z (.pairSplitSpreadG z) (by simp) (by simp) (by simp)
    id measurable_id (hasLaw_hyperCoord_fp _) (pop.split.slope * pop.sharedNetwork)
    (pop.split.slope * pop.privateNetwork) (pop.split.slope * pop.routeSplit) pop.split.sd
  have he (x : ℝ) : ENNReal.ofReal (1 + Real.exp (pop.split.intercept + x) / 2) =
      ENNReal.ofReal 1 + ENNReal.ofReal (Real.exp pop.split.intercept / 2) * ENNReal.ofReal (Real.exp x) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add zero_le_one (by positivity),
      Real.exp_add, div_mul_eq_mul_div]
  simp only [id_eq, z] at h
  simp_rw [splitLogOdds_eq, he]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add zero_le_one (mul_nonneg (Real.exp_pos _).le (standardNormalMass_nonneg _))]
  congr 2
  rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← Real.exp_add]
  have ht : ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  have hz : (splitOrderZ : ℝ) = pop.split.slope * pop.privateNetwork / Real.sqrt 2 := by
    change _ / Real.sqrt (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) = _
    rw [ht]
    rfl
  rw [hz]
  congr 2
  change _ = pop.split.intercept + (pop.split.slope * pop.split.slope *
    (pop.sharedNetwork * pop.sharedNetwork + pop.privateNetwork * pop.privateNetwork +
      pop.routeSplit * pop.routeSplit) + pop.split.sd * pop.split.sd) /
    (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))
  rw [ht]
  ring

omit support in
private theorem baseSplit_sq_gain {s i : H} (hi : s ≠ i) (p : UnifiedSpace H R) :
    let x := p.2 (.pairSplitG (pairOf s i hi))
    (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) s i - 1 / 2) ^ 2 +
      (1 - sigmoid (splitLogOdds hi p.1) ^ 2) * splitGain pop.splitCap x ≤
        splitEnvelope pop.splitCap x := by
  intro x
  let y := splitLogOdds hi p.1
  have h := sigmoid_sq_gain pop.splitCap x (sigmoid_pos y).le (sigmoid_lt_one y).le
  have ha : PathSample.splitSpread (extractHyper p.1) s i = pop.splitCap * sigmoid y := by
    unfold PathSample.splitSpread
    rw [dite_eq_right hi]
    rfl
  unfold PathSample.baseSplit
  rw [dite_eq_right hi]
  dsimp only
  rw [ha, show extractDyn p.2 (.pairSplitG (pairOf s i hi)) = x from rfl,
    show pop.splitCap * sigmoid y * x = sigmoid y * (pop.splitCap * x) by ring]
  split
  · exact h
  · rw [sigmoid_sq_eq, neg_div, Real.cosh_neg]
    rw [sigmoid_sq_eq] at h
    exact h

omit support in
private theorem offset_gain {s i : H} (hi : s ≠ i) (b k : ℝ) (p : UnifiedSpace H R) :
    let x : ℝ := p.2 (.pairSplitG (pairOf s i hi))
    let t := admittedRtt s i b p.1
    staticOffset s i b p ^ 2 + (2 * k * t + (max 0 (k-t))^2) * splitGain pop.splitCap x ≤
      t ^ 2 * splitEnvelope pop.splitCap x +
      k ^ 2 * (1 + Real.exp (splitLogOdds hi p.1) / 2) * splitGain pop.splitCap x := by
  intro x t
  let y := splitLogOdds hi p.1
  have he : staticOffset s i b p =
      (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) s i - 1/2) * t := by
    simp only [staticOffset, t, admittedRtt, mul_ite, mul_zero]
  rw [he, mul_pow]
  have h := mul_le_mul_of_nonneg_left (baseSplit_sq_gain hi p) (sq_nonneg t)
  have hg := mul_le_mul_of_nonneg_right (spread_discount t y k (admittedRtt_nonneg s i b _)) (splitGain_nonneg pop.splitCap x)
  dsimp only [x, y] at hg
  dsimp only [x]
  linarith only [h, hg]

omit [DecidableEq H] pop support in
private theorem dyn_split_integral {s i : H} (hi : s ≠ i) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫⁻ ω : DynSpace H R, ENNReal.ofReal (g (ω (.pairSplitG (pairOf s i hi)))) ∂dynMeasure =
      ∫⁻ x, ENNReal.ofReal (g x) ∂gaussianReal 0 1 := by
  let z := pairOf s i hi
  have hlaw : Measure.map (fun ω : DynSpace H R => ω (.pairSplitG z)) dynMeasure = gaussianReal 0 1 :=
    (hasLaw_dynCoord_fp (H := H) (R := R) (.pairSplitG z)).map_eq
  rw [← hlaw]
  exact (lintegral_map hg.ennreal_ofReal
    (measurable_pi_apply (DynCoord.pairSplitG z : DynCoord H R))).symm

omit support in
/-- Conditional on all path scores the directional spread can still
depend on the round trip. The fraction of the squared round trip
shared by the forward and reverse legs has a uniform mean lower bound. -/
theorem splitProduct_lower {s i : H} (hi : s ≠ i) (θ : HyperSpace H R) :
    ENNReal.ofReal (max 0 (1/4 - splitMomentCap pop.splitCap)) ≤
      ∫⁻ ω : DynSpace H R, ENNReal.ofReal
        (1/4 - (PathSample.baseSplit (extractHyper θ) (extractDyn ω) s i - 1/2)^2)
        ∂dynMeasure := by
  let f (ω : DynSpace H R) := splitEnvelope pop.splitCap (ω (.pairSplitG (pairOf s i hi)))
  have hm : Measurable (splitEnvelope pop.splitCap) := by
    unfold splitEnvelope splitSecond splitKernel
    fun_prop
  have hf : Measurable f := hm.comp (measurable_pi_apply _)
  have h : (∫⁻ ω, ENNReal.ofReal (f ω) ∂dynMeasure) = ENNReal.ofReal (splitMomentCap pop.splitCap) :=
    (dyn_split_integral hi hm).trans (lintegral_splitEnvelope _)
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le,
    ENNReal.ofReal_sub _ (splitMomentCap_nonneg _), tsub_le_iff_right, ← h,
    ← lintegral_add_right _ hf.ennreal_ofReal]
  have hq : ENNReal.ofReal (1/4) = ∫⁻ _ : DynSpace H R, ENNReal.ofReal (1/4) ∂dynMeasure := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [hq]
  refine lintegral_mono fun ω => ?_
  have hs := baseSplit_sq_gain hi (θ,ω)
  have hg := mul_nonneg (sub_nonneg.mpr (pow_le_one₀
    (sigmoid_pos (splitLogOdds hi θ)).le (sigmoid_lt_one _).le (n := 2)))
      (splitGain_nonneg pop.splitCap (ω (.pairSplitG (pairOf s i hi))))
  have hx := (le_add_of_nonneg_right hg).trans hs
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  dsimp only [f]
  linarith only [hx]

omit support in
private theorem smallerShare_le {s i : H} (hi : s ≠ i) (p : UnifiedSpace H R) :
    let x := p.2 (.pairSplitG (pairOf s i hi))
    let sp := PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) s i
    smallerShare pop.splitCap x ≤ 1/2 - |sp - 1/2| := by
  intro x sp
  let y := PathSample.splitSpread (extractHyper p.1) s i * x
  have hy : |y| ≤ |pop.splitCap * x| := by
    dsimp only [y]
    rw [PathSample.splitSpread, dite_eq_right hi]
    dsimp only
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sigmoid_pos _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
      (sigmoid_lt_one _).le) (abs_nonneg _)
  have hl : smallerShare pop.splitCap x ≤ sigmoid y :=
    Real.sigmoid_strictMono.monotone ((neg_le_neg hy).trans (neg_abs_le _))
  have hr : smallerShare pop.splitCap x ≤ sigmoid (-y) :=
    Real.sigmoid_strictMono.monotone (neg_le_neg ((le_abs_self _).trans hy))
  have hsp : sp = sigmoid y ∨ sp = sigmoid (-y) := by
    dsimp only [sp, PathSample.baseSplit]
    rw [dite_eq_right hi]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [le_sub_comm, abs_le]
  rcases hsp with h|h <;> rw [h] <;> constructor <;> linarith only [hl, hr, sigmoid_add_neg y]

omit support in
/-- The conditional first absolute moment of the split at fixed path scores.
Only the auxiliary share uses a Gaussian independent of those scores.
The spread of the actual split may depend on the round trip. -/
theorem splitDeviation_mean {s i : H} (hi : s ≠ i) (θ : HyperSpace H R) {m : ℝ}
    (hm : 0 ≤ m) (hl : ENNReal.ofReal m ≤
      ∫⁻ x, ENNReal.ofReal (smallerShare pop.splitCap x) ∂gaussianReal 0 1) :
    (∫⁻ ω : DynSpace H R, ENNReal.ofReal
        |PathSample.baseSplit (extractHyper θ) (extractDyn ω) s i - 1/2| ∂dynMeasure) ≤
      ENNReal.ofReal (max 0 (1/2 - m)) := by
  let f (ω : DynSpace H R) := smallerShare pop.splitCap (ω (.pairSplitG (pairOf s i hi)))
  have hf : Measurable f := (measurable_smallerShare _).comp (measurable_pi_apply _)
  rw [← dyn_split_integral (R := R) hi (measurable_smallerShare pop.splitCap)] at hl
  refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top ((add_le_add le_rfl hl).trans ?_)
  rw [← lintegral_add_right _ hf.ennreal_ofReal, ← ENNReal.ofReal_add (le_max_left ..) hm]
  refine le_trans (b := ∫⁻ _ : DynSpace H R, ENNReal.ofReal (1/2) ∂dynMeasure) ?_ ?_
  · refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (smallerShare_bounds _ _).1, add_comm]
    exact ENNReal.ofReal_le_ofReal (le_sub_iff_add_le.mp (smallerShare_le hi (θ, ω)))
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_max_right ..))

omit support in
private theorem clippedShare_le (dep : Deployment H R) {i : H} (hi : dep.sender ≠ i)
    {room : ℝ} (hr : 0 ≤ room) (p : UnifiedSpace H R) :
    let t := min (room+room) (PathSample.baseRtt (extractHyper p.1) dep.sender i)
    let x := p.2 (.pairSplitG (pairOf dep.sender i hi))
    Real.exp (-maxClockLogRate) * (t * smallerShare pop.splitCap x) ≤
      min room (propagationCredit dep p i) := by
  intro t x
  have ht : 0 ≤ t := le_min (add_nonneg hr hr) (PathSample.baseRtt_nonneg ..)
  have hb : t ≤ room + room := min_le_left ..
  refine le_min ?_ ?_
  · have he : Real.exp (-maxClockLogRate) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by unfold maxClockLogRate; norm_num)
    refine (mul_le_of_le_one_left (mul_nonneg ht (smallerShare_bounds _ _).1) he).trans ?_
    exact (mul_le_mul_of_nonneg_left (smallerShare_bounds _ _).2 ht).trans (by linarith only [hb])
  have hT := PathSample.baseRtt_nonneg (extractHyper p.1) dep.sender i
  unfold propagationCredit
  dsimp only
  rw [abs_mul, abs_of_nonneg hT]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (smallerShare_bounds _ _).1).trans
    ((mul_le_mul_of_nonneg_left (smallerShare_le hi p) hT).trans_eq ?_)
  ring

omit support in
/-- A lower bound for the clipped physical propagation deduction.
Only the auxiliary share envelope is independent of RTT. The actual
directional spread can depend on all the shared path scores. -/
theorem clippedPropagation_lower (dep : Deployment H R) {i : H} (hi : dep.sender ≠ i)
    {room : ℝ} (hr : 0 ≤ room) :
    ENNReal.ofReal (Real.exp (-maxClockLogRate)) *
      ((∫⁻ θ : HyperSpace H R, ENNReal.ofReal
          (min (room+room) (PathSample.baseRtt (extractHyper θ) dep.sender i)) ∂hyperMeasure) *
        ∫⁻ x, ENNReal.ofReal (smallerShare pop.splitCap x) ∂gaussianReal 0 1) ≤
      ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min room (propagationCredit dep p i)) ∂unifiedMeasure := by
  have ht := measurable_const (a := room+room) |>.min
    (measurable_baseRtt_hyper (R := R) dep.sender i)
  let f := fun ω : DynSpace H R => smallerShare pop.splitCap (ω (.pairSplitG (pairOf dep.sender i hi)))
  have hm : Measurable f := (measurable_smallerShare _).comp (measurable_pi_apply _)
  rw [← dyn_split_integral (R := R) hi (measurable_smallerShare pop.splitCap),
    ← lintegral_prod_mul ht.ennreal_ofReal.aemeasurable
    hm.ennreal_ofReal.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [← ENNReal.ofReal_mul (le_min (add_nonneg hr hr) (PathSample.baseRtt_nonneg ..)),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (clippedShare_le dep hi hr p)

private theorem offset_gain_integral {s i : H} (hi : s ≠ i) (b : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    let t := admittedRtt (R := R) s i b
    let C := ENNReal.ofReal (splitMomentCap pop.splitCap)
    let D := ENNReal.ofReal (splitCreditSlope pop.splitCap)
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s i b p ^ 2) ∂unifiedMeasure) +
        (ENNReal.ofReal (2*k) * (∫⁻ θ, ENNReal.ofReal (t θ) ∂hyperMeasure) +
          ∫⁻ θ, ENNReal.ofReal ((max 0 (k - t θ))^2) ∂hyperMeasure) * D ≤
      (∫⁻ θ, ENNReal.ofReal (t θ ^ 2) ∂hyperMeasure) * C + ENNReal.ofReal (k ^ 2) *
        (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (1 + Real.exp (splitLogOdds hi θ) / 2)
          ∂hyperMeasure) * D := by
  intro t C D
  let f := fun p : UnifiedSpace H R => ENNReal.ofReal (staticOffset s i b p ^ 2)
  let x := fun ω : DynSpace H R => ω (.pairSplitG (pairOf s i hi))
  let g := fun ω => ENNReal.ofReal (splitGain pop.splitCap (x ω))
  let e := fun ω => ENNReal.ofReal (splitEnvelope pop.splitCap (x ω))
  let v := fun θ : HyperSpace H R => ENNReal.ofReal (1 + Real.exp (splitLogOdds hi θ) / 2)
  have hf : Measurable f := ((measurable_staticOffset _ _ _).pow_const 2).ennreal_ofReal
  have ht : Measurable t := measurable_admittedRtt _ _ _
  have hv : Measurable v := by
    have := measurable_splitLogOdds (R := R) hi
    unfold v; fun_prop
  have hg : Measurable (splitGain pop.splitCap) := by
    unfold splitGain splitSecond splitKernel; fun_prop
  have he : Measurable (splitEnvelope pop.splitCap) := by
    unfold splitEnvelope splitSecond splitKernel; fun_prop
  have hG : Measurable g := (hg.comp (measurable_pi_apply _)).ennreal_ofReal
  have hE : Measurable e := (he.comp (measurable_pi_apply _)).ennreal_ofReal
  have hpt (p : UnifiedSpace H R) : f p +
      (ENNReal.ofReal (2*k) * ENNReal.ofReal (t p.1) +
        ENNReal.ofReal ((max 0 (k - t p.1))^2)) * g p.2 ≤
      ENNReal.ofReal (t p.1 ^ 2) * e p.2 + (ENNReal.ofReal (k ^ 2) * v p.1) * g p.2 := by
    have h := ENNReal.ofReal_le_ofReal (offset_gain hi b k p)
    have h₁ := mul_nonneg (by positivity : 0 ≤ 2*k) (admittedRtt_nonneg s i b p.1)
    have h₂ := mul_nonneg (sq_nonneg k) (by positivity : 0 ≤ 1 + Real.exp (splitLogOdds hi p.1) / 2)
    have h₃ := add_nonneg h₁ (sq_nonneg (max 0 (k - t p.1)))
    rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg h₃ (splitGain_nonneg _ _)),
      ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (splitEnvelope_nonneg _ _))
        (mul_nonneg h₂ (splitGain_nonneg _ _)),
      ENNReal.ofReal_mul h₃, ENNReal.ofReal_add h₁ (sq_nonneg _),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2*k),
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul h₂, ENNReal.ofReal_mul (sq_nonneg _)] at h
    exact h
  have h := lintegral_mono (μ := unifiedMeasure) hpt
  have hT := (ht.pow_const 2).ennreal_ofReal
  have hL : Measurable fun θ => ENNReal.ofReal (2*k) * ENNReal.ofReal (t θ) +
      ENNReal.ofReal ((max 0 (k - t θ))^2) := by fun_prop
  rw [lintegral_add_left hf, lintegral_add_left
    (show Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (t p.1 ^ 2) * e p.2 from
      (hT.comp measurable_fst).mul (hE.comp measurable_snd)), unifiedMeasure,
    lintegral_prod_mul hL.aemeasurable hG.aemeasurable,
    lintegral_prod_mul hT.aemeasurable hE.aemeasurable,
    lintegral_prod_mul (hv.const_mul _).aemeasurable hG.aemeasurable,
    lintegral_add_left (ht.ennreal_ofReal.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show (∫⁻ ω, g ω ∂dynMeasure) = D from (dyn_split_integral hi hg).trans (lintegral_splitGain _),
    show (∫⁻ ω, e ω ∂dynMeasure) = C from
      (dyn_split_integral hi he).trans (lintegral_splitEnvelope _)] at h
  exact h

/-- Complete the square with the short-path correction. The amount a
is deducted from the odds budget before selecting the scale m / d. -/
theorem staticOffset_sq_integral_le_refund {s i : H} (hi : s ≠ i) (b : ℝ) {m d U a : ℝ}
    (hm : 0 ≤ m) (hd : 0 < d) (ha : 0 ≤ a)
    (hr : ENNReal.ofReal ((m / d)^2 * a) ≤ ∫⁻ θ : HyperSpace H R,
      ENNReal.ofReal ((max 0 (m / d - admittedRtt s i b θ))^2) ∂hyperMeasure)
    (hm' : ENNReal.ofReal m ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (admittedRtt s i b θ) ∂hyperMeasure)
    (hd' : (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (1 + Real.exp (splitLogOdds hi θ) / 2)
      ∂hyperMeasure) ≤ ENNReal.ofReal (d+a))
    (hu : fpBaseRttTruncSq b ≤ U) :
    splitCreditSlope pop.splitCap * (m * m / d) ≤ splitMomentCap pop.splitCap * U ∧
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s i b p ^ 2) ∂unifiedMeasure) ≤
      ENNReal.ofReal (max 0 (splitMomentCap pop.splitCap * U - splitCreditSlope pop.splitCap * (m * m / d))) := by
  let k := m / d
  have hk : 0 ≤ k := div_nonneg hm hd.le
  have ht := admittedRtt_sq_le (R := R) hi b hu
  let C := splitMomentCap pop.splitCap
  let D := splitCreditSlope pop.splitCap
  have hC : 0 ≤ C := splitMomentCap_nonneg _
  have hD : 0 ≤ D := splitCreditSlope_nonneg _
  have hU := (fpBaseRttTruncSq_nonneg b).trans hu
  have h : (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s i b p ^ 2) ∂unifiedMeasure) +
      ENNReal.ofReal (2*k) * ENNReal.ofReal m * ENNReal.ofReal D ≤
      ENNReal.ofReal U * ENNReal.ofReal C +
        ENNReal.ofReal (k ^ 2) * ENNReal.ofReal d * ENNReal.ofReal D := by
    have hq := (offset_gain_integral hi b hk).trans
      (add_le_add (mul_le_mul_left ht _) (mul_le_mul_left (mul_le_mul_right hd' _) _))
    have hp := (add_le_add le_rfl
      (mul_le_mul_left (add_le_add (mul_le_mul_right hm' _) hr) _)).trans hq
    rw [ENNReal.ofReal_mul (sq_nonneg (m/d)), add_mul, ← add_assoc,
      ENNReal.ofReal_add hd.le ha, mul_add, add_mul, ← add_assoc] at hp
    exact ENNReal.le_of_add_le_add_right
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top) hp
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*k), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hU, ← ENNReal.ofReal_mul (sq_nonneg k),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  have he : U * C + k ^ 2 * d * D = C * U - D * (m * m / d) + 2*k*m*D := by
    unfold k
    field_simp
    ring
  have hn : D * (m * m / d) ≤ C * U := by
    have h' : ENNReal.ofReal (2*k*m*D) ≤ ENNReal.ofReal (U * C + k ^ 2 * d * D) :=
      (le_add_left le_rfl).trans h
    have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ U * C + k ^ 2 * d * D)).mp h'
    linarith only [he, hh]
  refine ⟨hn, ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (h.trans ?_)⟩
  rw [← ENNReal.ofReal_add (le_max_left _ _) (by positivity), max_eq_right (sub_nonneg.mpr hn), he]

/-- The mean-only estimate follows by setting the correction to zero. -/
theorem staticOffset_sq_integral_le {s i : H} (hi : s ≠ i) (b : ℝ) {m d U : ℝ}
    (hm : 0 ≤ m) (hd : 0 < d)
    (hm' : ENNReal.ofReal m ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (admittedRtt s i b θ) ∂hyperMeasure)
    (hd' : (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (1 + Real.exp (splitLogOdds hi θ) / 2)
      ∂hyperMeasure) ≤ ENNReal.ofReal d)
    (hu : fpBaseRttTruncSq b ≤ U) :
    splitCreditSlope pop.splitCap * (m * m / d) ≤ splitMomentCap pop.splitCap * U ∧
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s i b p ^ 2) ∂unifiedMeasure) ≤
      ENNReal.ofReal (max 0 (splitMomentCap pop.splitCap * U - splitCreditSlope pop.splitCap * (m * m / d))) := by
  apply staticOffset_sq_integral_le_refund hi b hm hd le_rfl _ hm' _ hu
  · rw [mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  · rwa [add_zero]

end Admitted

private theorem offset_redraw_neg {s i : H} (hi : s ≠ i) (B : ℝ)
    (p : UnifiedSpace H R) (x : ℝ) :
    staticOffset s i B (redrawCoordinate (.pairSplitG (pairOf s i hi)) p (-x)) =
      -staticOffset s i B (redrawCoordinate (.pairSplitG (pairOf s i hi)) p x) := by
  by_cases hb : PathSample.baseRtt (extractHyper p.1) s i ≤ B
  · simp only [staticOffset, redrawCoordinate, hb, ↓reduceIte, PathSample.baseSplit]
    simp only [hi, ↓reduceDIte, extractDyn, Function.update_self, extractDynCoord,
      id_eq, mul_neg, neg_neg]
    have h (z : ℝ) : sigmoid (-z) = 1 - sigmoid z := by linarith only [sigmoid_add_neg z]
    simp only [h]
    split <;> ring
  · simp [staticOffset, redrawCoordinate, hb]

private theorem offset_redraw_other {s i j : H} (hi : s ≠ i) (hj : s ≠ j) (hij : i ≠ j)
    (B : ℝ) (p : UnifiedSpace H R) (x : ℝ) :
    staticOffset s j B (redrawCoordinate (.pairSplitG (pairOf s i hi)) p x) =
      staticOffset s j B p := by
  have hne : (DynCoord.pairSplitG (pairOf s j hj) : DynCoord H R) ≠ .pairSplitG (pairOf s i hi) := by
    intro he
    have he' := congrArg Subtype.val (DynCoord.pairSplitG.inj he)
    rcases Sym2.eq_iff.mp he' with h | h
    · exact hij h.2.symm
    · exact hi h.1
  simp only [staticOffset, redrawCoordinate, PathSample.baseSplit, hj, ↓reduceDIte,
    extractDyn, Function.update_of_ne hne]

/-- Distinct remote links can have correlated RTTs. Flipping just one split
preserves their joint law, including both RTT truncations. -/
private theorem staticOffset_reflect {s i j : H} (hi : s ≠ i) (hj : s ≠ j) (hij : i ≠ j)
    (B : ℝ) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((staticOffset s i B p - staticOffset s j B p)^2)
        ∂unifiedMeasure) =
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((staticOffset s i B p + staticOffset s j B p)^2)
        ∂unifiedMeasure := by
  let c : DynCoord H R := .pairSplitG (pairOf s i hi)
  have h₁ := measurable_staticOffset (R := R) s i B
  have h₂ := measurable_staticOffset (R := R) s j B
  let f := fun q : UnifiedSpace H R => ENNReal.ofReal ((staticOffset s i B q - staticOffset s j B q)^2)
  let g := fun q : UnifiedSpace H R => ENNReal.ofReal ((staticOffset s i B q + staticOffset s j B q)^2)
  have hd : Measurable f := ((h₁.sub h₂).pow_const 2).ennreal_ofReal
  have ha : Measurable g := ((h₁.add h₂).pow_const 2).ennreal_ofReal
  change (∫⁻ p, f p ∂unifiedMeasure) = ∫⁻ p, g p ∂unifiedMeasure
  rw [← lintegral_avg c hd, ← lintegral_avg c ha]
  refine lintegral_congr fun p => ?_
  change (∫⁻ x : ℝ, f (redrawCoordinate c p x) ∂gaussianReal 0 1) =
    ∫⁻ x : ℝ, g (redrawCoordinate c p x) ∂gaussianReal 0 1
  have hm : Measurable (fun x : ℝ => f (redrawCoordinate c p x)) := by
    have hu : Measurable (fun x : c.Val => Function.update p.2 c x) := by
      refine measurable_pi_iff.mpr fun k => ?_
      by_cases h : k = c
      · subst k
        simp only [Function.update_self]
        exact measurable_id
      · simp only [Function.update_of_ne h]
        exact measurable_const
    exact hd.comp (measurable_const.prodMk hu)
  have hmap := lintegral_map (μ := gaussianReal 0 1) hm measurable_neg
  rw [gaussianReal_map_neg, neg_zero] at hmap
  rw [hmap]
  refine lintegral_congr fun x => ?_
  unfold f g c
  rw [offset_redraw_neg, offset_redraw_other hi hj hij, offset_redraw_other hi hj hij]
  congr 1
  ring

theorem staticOffset_pair_integral_eq {s i j : H} (hi : s ≠ i) (hj : s ≠ j) (hij : i ≠ j)
    (B : ℝ) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((staticOffset s i B p - staticOffset s j B p)^2)
      ∂unifiedMeasure) =
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s i B p ^ 2) ∂unifiedMeasure) +
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s j B p ^ 2) ∂unifiedMeasure := by
  have h₁ := measurable_staticOffset (R := R) s i B
  have h₂ := measurable_staticOffset (R := R) s j B
  apply (ENNReal.mul_right_inj two_ne_zero (by simp)).mp
  rw [two_mul]
  conv_lhs => rhs; rw [staticOffset_reflect hi hj hij B]
  have h₁' := (h₁.pow_const 2).ennreal_ofReal
  have h₂' := (h₂.pow_const 2).ennreal_ofReal
  have hd : Measurable (fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((staticOffset s i B p - staticOffset s j B p)^2)) :=
    ((h₁.sub h₂).pow_const 2).ennreal_ofReal
  have hm : Measurable (fun p : UnifiedSpace H R =>
      ENNReal.ofReal (staticOffset s i B p ^ 2) + ENNReal.ofReal (staticOffset s j B p ^ 2)) :=
    h₁'.add h₂'
  rw [← lintegral_add_left hd, ← lintegral_add_left h₁', ← lintegral_const_mul _ hm]
  refine lintegral_congr fun p => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem staticOffset_pair_integral_le (s i j : H) (B : ℝ) {cap : ℝ}
    (hcap : ∀ h, (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s h B p ^ 2)
      ∂unifiedMeasure) ≤ ENNReal.ofReal cap) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((staticOffset s i B p - staticOffset s j B p)^2)
      ∂unifiedMeasure) ≤
    (staticPairUnits s i j : ℝ≥0∞) * ENNReal.ofReal cap := by
  by_cases hij : i = j
  · subst j
    simp
  by_cases hi : s = i
  · subst i
    simpa [staticPairUnits, hij, Ne.symm hij, staticOffset_self] using
      (hcap j)
  by_cases hj : s = j
  · subst j
    simpa [staticPairUnits, hij, staticOffset_self] using (hcap i)
  rw [staticOffset_pair_integral_eq hi hj hij]
  simpa [staticPairUnits, hij, Ne.symm hi, Ne.symm hj, two_mul] using
    add_le_add (hcap i) (hcap j)

def speakerPairs (R : ℕ) := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)

omit pop in
private theorem staticSyncFactor_as_sum (s : H) (h : Fin R → H) :
    ENNReal.ofReal (staticSyncFactor s h) =
      ((R : ℝ≥0∞)^2)⁻¹ * ∑ q ∈ speakerPairs R, (staticPairUnits s (h q.1) (h q.2) : ℝ≥0∞) := by
  let f := fun q : Fin R × Fin R => staticPairUnits s (h q.1) (h q.2)
  have he : (staticSyncFactor s h : ℝ) =
      ((∑ q ∈ speakerPairs R, f q : ℕ) : ℝ) / (↑(max 1 (R * R)) : ℝ) := by
    unfold staticSyncFactor speakerPairs
    simp only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange,
      Finset.sum_filter, Fintype.sum_prod_type, f]
    rfl
  rw [he, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, Nat.cast_sum]
  by_cases hR : R = 0
  · subst R
    simp [speakerPairs]
  · have hpos : 1 ≤ R * R := Nat.mul_pos (Nat.pos_of_ne_zero hR) (Nat.pos_of_ne_zero hR)
    rw [max_eq_right hpos, Nat.cast_mul, ← pow_two, div_eq_mul_inv, mul_comm]

/-- Remove the playback indicators before taking expectations. -/
def staticSyncEnvelope (dep : Deployment H R) (B : ℝ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ((R : ℝ≥0∞)^2)⁻¹ * ∑ q ∈ speakerPairs R, ENNReal.ofReal
    ((staticOffset dep.sender (dep.host q.1) B p - staticOffset dep.sender (dep.host q.2) B p)^2)

theorem measurable_staticSyncEnvelope (dep : Deployment H R) (B : ℝ) :
    Measurable (staticSyncEnvelope dep B) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun q _ => ?_)
  exact (((measurable_staticOffset _ _ _).sub
    (measurable_staticOffset _ _ _)).pow_const 2).ennreal_ofReal

theorem staticSyncEnvelope_integral_le (dep : Deployment H R) (B : ℝ) {cap : ℝ}
    (hcap : ∀ h, (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset dep.sender h B p ^ 2)
      ∂unifiedMeasure) ≤ ENNReal.ofReal cap) :
    ∫⁻ p, staticSyncEnvelope dep B p ∂unifiedMeasure ≤
      ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
        ENNReal.ofReal cap := by
  let d := fun i => staticOffset (R := R) dep.sender (dep.host i) B
  let f := fun (q : Fin R × Fin R) (p : UnifiedSpace H R) =>
    ENNReal.ofReal ((d q.1 p - d q.2 p)^2)
  have hm (q) (_ : q ∈ speakerPairs R) : Measurable (f q) :=
    (((measurable_staticOffset _ _ _).sub (measurable_staticOffset _ _ _)).pow_const 2).ennreal_ofReal
  unfold staticSyncEnvelope
  rw [lintegral_const_mul _ (Finset.measurable_sum _ hm), lintegral_finsetSum _ hm,
    staticSyncFactor_as_sum, mul_assoc, Finset.sum_mul]
  exact mul_le_mul_right (Finset.sum_le_sum fun q _ =>
    staticOffset_pair_integral_le _ _ _ _ hcap) _

/-! ### Error of integrating out the directional innovation

For z = aX/2, Q = exp(-z²) cosh² z decreases with |z|. The square
completion with unit coefficient overestimates the conditional variance
by (1-Q)²/(4 cosh² z). Optimizing the coefficient can only improve this.
Both moments of Q are integrals of the shifted Gaussian kernels above. -/

section DirectionalIntegration
omit pop

private def coshWeight (z : ℝ) := Real.exp (-(z^2)) * Real.cosh z ^ 2

private theorem sinh_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.cosh x := by
  have h : Monotone (fun y : ℝ => y * Real.cosh y - Real.sinh y) := by
    refine monotone_of_deriv_nonneg (by fun_prop) fun y => ?_
    erw [(((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)).deriv]
    simp only [one_mul, add_sub_cancel_left]
    rcases le_total 0 y with hy | hy
    · exact mul_nonneg hy (Real.sinh_nonneg_iff.mpr hy)
    · exact mul_nonneg_of_nonpos_of_nonpos hy (Real.sinh_nonpos_iff.mpr hy)
  simpa only [zero_mul, Real.sinh_zero, sub_zero, sub_nonneg] using h hx

private theorem coshWeight_anti : AntitoneOn coshWeight (Set.Ici 0) := by
  unfold coshWeight
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (by fun_prop) (by fun_prop) fun x hx => ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have h := mul_nonneg (mul_nonneg (Real.exp_pos (-(x^2))).le (Real.cosh_pos x).le)
    (sub_nonneg.mpr (sinh_upper hx.le))
  erw [((((hasDerivAt_id' x).pow 2).neg.exp).mul ((Real.hasDerivAt_cosh x).pow 2)).deriv]
  norm_num
  linarith only [h]

private def splitDefect (a x : ℝ) := (1 - coshWeight (a*x/2))^4 / 4

private theorem defect_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) :
    splitDefect a x ≤ splitDefect b x := by
  have he (z : ℝ) : coshWeight |z| = coshWeight z := by
    rw [coshWeight, coshWeight, sq_abs, Real.cosh_abs]
  have hz : |a*x/2| ≤ |b*x/2| := by
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
    gcongr
  have h := coshWeight_anti (abs_nonneg _) (abs_nonneg _) hz
  have h1 := coshWeight_anti (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (abs_nonneg _) (abs_nonneg (a*x/2))
  rw [he, he] at h
  rw [he, show coshWeight 0 = 1 by simp [coshWeight]] at h1
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_sub_left h _) 4) (by norm_num)

private def directionSq (a x : ℝ) := (sigmoid (a*x) - 1/2)^2

private theorem measurable_directionSq (a : ℝ) : Measurable (directionSq a) :=
  ((measurable_sigmoid.comp (measurable_const_mul a)).sub measurable_const).pow_const 2

private theorem directionSq_le (a x : ℝ) : directionSq a x ≤ splitEnvelope a x := by
  simpa only [directionSq, one_mul, one_pow, sub_self, zero_mul, add_zero] using
    (sigmoid_sq_gain a x zero_le_one le_rfl)

private theorem integrable_directionSq (a : ℝ) :
    Integrable (directionSq a) (gaussianReal 0 1) := by
  refine (integrable_splitEnvelope a).mono' (measurable_directionSq a).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ directionSq a x from sq_nonneg _)]
  exact directionSq_le a x

private theorem rational_one (n : ℤ) : (sQ n 1 : ℝ) = n := by
  change (n:ℝ) / ((1:ℕ):ℝ) = _
  simp

private theorem moment_zero (a n t : ℝ) :
    splitCoshMoment a n 0 t =
      Real.exp (t*t / (2 * (1 + n*(a*a)/2))) / Real.sqrt (1 + n*(a*a)/2) := by
  rw [splitCoshMoment, rational_one, Int.cast_ofNat]
  rfl

private theorem moment_succ (a n t : ℝ) (m : ℕ) :
    splitCoshMoment a n (m+1) t =
      (splitCoshMoment a n m (t+a) + splitCoshMoment a n m (t-a) +
        2 * splitCoshMoment a n m t) / 4 := by
  simp only [splitCoshMoment, rational_one, Int.cast_ofNat]
  rfl

private theorem measurable_moment (n : ℝ) (m : ℕ) {t : ℝ → ℝ} (ht : Measurable t) :
    Measurable (fun a => splitCoshMoment a n m (t a)) := by
  induction m generalizing t with
  | zero => simp_rw [moment_zero]; fun_prop
  | succ m ih =>
    simp_rw [moment_succ]
    exact (((ih (ht.add measurable_id)).add (ih (ht.sub measurable_id))).add
      (measurable_const.mul (ih ht))).div_const _

private def momentTerm (a : ℝ) (n m : ℕ) (t x : ℝ) :=
  splitKernel a x ^ n * Real.exp (t*x) * (Real.cosh (a*x/2)^2)^m

private theorem moment_base (a : ℝ) (n : ℕ) (t : ℝ) :
    momentTerm a n 0 t = shiftedKernel (a * Real.sqrt (n/2)) t := by
  funext x
  simp only [momentTerm, pow_zero, mul_one, shiftedKernel, splitKernel]
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
    show (a * Real.sqrt (n/2) * x / 2)^2 = (↑n / 2) * (a * x / 2)^2 by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring]
  congr 2
  norm_num
  ring

private theorem moment_step (a : ℝ) (n m : ℕ) (t x : ℝ) :
    momentTerm a n (m+1) t x =
      (momentTerm a n m (t+a) x + momentTerm a n m (t-a) x + 2 * momentTerm a n m t x) / 4 := by
  have hc : Real.cosh (a*x/2)^2 = (Real.exp (a*x) + Real.exp (-(a*x)) + 2) / 4 := by
    have h := Real.cosh_two_mul (a*x/2)
    rw [show 2 * (a*x/2) = a*x by ring, Real.cosh_eq] at h
    linarith only [h, Real.cosh_sq (a*x/2)]
  unfold momentTerm
  rw [pow_succ _ m, show (t+a)*x = t*x+a*x by ring, show (t-a)*x = t*x + -(a*x) by ring,
    Real.exp_add, Real.exp_add, hc]
  ring

private theorem moment_integral (a : ℝ) (n m : ℕ) (t : ℝ) :
    Integrable (momentTerm a n m t) (gaussianReal 0 1) ∧
    ∫ x, momentTerm a n m t x ∂gaussianReal 0 1 = splitCoshMoment a n m t := by
  induction m generalizing t with
  | zero =>
    rw [moment_base]
    refine ⟨integrable_shiftedKernel .., ?_⟩
    rw [integral_shiftedKernel, moment_zero, pow_two t,
      show a * Real.sqrt (n/2) * (a * Real.sqrt (n/2)) = n * (a*a) / 2 by
        rw [← pow_two, mul_pow, Real.sq_sqrt (by positivity)]
        ring]
  | succ m ih =>
    obtain ⟨hp, ep⟩ := ih (t+a)
    obtain ⟨hm, em⟩ := ih (t-a)
    obtain ⟨h, e⟩ := ih t
    rw [funext (moment_step a n m t)]
    refine ⟨(((hp.add hm).add (h.const_mul 2)).div_const _), ?_⟩
    have hs : Integrable (fun x => momentTerm a n m (t+a) x + momentTerm a n m (t-a) x)
        (gaussianReal 0 1) := hp.add hm
    rw [integral_div, integral_add hs (h.const_mul _), integral_add hp hm,
      integral_const_mul, ep, em, e, moment_succ]

private theorem splitFourth_real (a b c d : ℝ) :
    splitFourth a b c d = (1 + d + 6*b - 4*(a+c)) / 4 := by
  simp only [splitFourth, rational_one, Int.cast_ofNat]
  rfl

private theorem fourth_integral {f g h k : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) (hg : Integrable g (gaussianReal 0 1))
    (hh : Integrable h (gaussianReal 0 1)) (hk : Integrable k (gaussianReal 0 1)) :
    Integrable (fun x => splitFourth (f x) (g x) (h x) (k x)) (gaussianReal 0 1) ∧
    (∫ x, splitFourth (f x) (g x) (h x) (k x) ∂gaussianReal 0 1) =
      splitFourth (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1)
        (∫ x, h x ∂gaussianReal 0 1) (∫ x, k x ∂gaussianReal 0 1) := by
  have hd : Integrable (fun x => 1 + k x) (gaussianReal 0 1) := (integrable_const _).add hk
  have he : Integrable (fun x => 1 + k x + 6 * g x) (gaussianReal 0 1) :=
    hd.add (hg.const_mul 6)
  have ho : Integrable (fun x => 4 * (f x + h x)) (gaussianReal 0 1) :=
    (hf.add hh).const_mul 4
  simp_rw [splitFourth_real]
  refine ⟨(he.sub ho).div_const _, ?_⟩
  rw [integral_div, integral_sub he ho, integral_add hd (hg.const_mul _),
    integral_add (integrable_const _) hk, integral_const_mul, integral_const_mul,
    integral_add hf hh, integral_const, probReal_univ, one_smul]

private theorem defect_integral (a : ℝ) :
    Integrable (splitDefect a) (gaussianReal 0 1) ∧
    (∫ x, splitDefect a x ∂gaussianReal 0 1) = splitChargeError a := by
  have he : splitDefect a = fun x => splitFourth (momentTerm a 1 1 0 x)
      (momentTerm a 2 2 0 x) (momentTerm a 3 3 0 x) (momentTerm a 4 4 0 x) := by
    funext x
    simp only [splitDefect, coshWeight, splitFourth_real, momentTerm, splitKernel,
      zero_mul, Real.exp_zero]
    ring
  obtain ⟨i₁,e₁⟩ := moment_integral a 1 1 0
  obtain ⟨i₂,e₂⟩ := moment_integral a 2 2 0
  obtain ⟨i₃,e₃⟩ := moment_integral a 3 3 0
  obtain ⟨i₄,e₄⟩ := moment_integral a 4 4 0
  have h := fourth_integral i₁ i₂ i₃ i₄
  rw [← he] at h
  refine ⟨h.1, ?_⟩
  have hn : 0 ≤ ∫ x, splitDefect a x ∂gaussianReal 0 1 :=
    integral_nonneg fun x => by unfold splitDefect; positivity
  simp only [splitChargeError, rational_one, Int.cast_ofNat]
  rw [← max_eq_right hn, h.2, e₁, e₂, e₃, e₄]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  rfl

theorem splitChargeError_nonneg (a : ℝ) : 0 ≤ splitChargeError a := le_max_left ..

/-- The previous error used the second power of the same residual. -/
theorem splitChargeError_le_square (a : ℝ) :
    splitChargeError a ≤
      ∫ x, (1 - Real.exp (-((a*x/2)^2)) * Real.cosh (a*x/2)^2)^2 / 4 ∂gaussianReal 0 1 := by
  change splitChargeError a ≤ ∫ x, (1 - coshWeight (a*x/2))^2 / 4 ∂gaussianReal 0 1
  have hb (x : ℝ) : coshWeight (a*x/2) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg (Real.exp_pos _).le (sq_nonneg _), ?_⟩
    have h := coshWeight_anti (show (0:ℝ) ∈ Set.Ici 0 from le_rfl)
      (abs_nonneg _) (abs_nonneg (a*x/2))
    simpa only [coshWeight, sq_abs, Real.cosh_abs, ne_eq, zero_pow (by decide : 2 ≠ 0),
      neg_zero, Real.exp_zero, Real.cosh_zero, one_pow, one_mul] using h
  have hi : Integrable (fun x => (1 - coshWeight (a*x/2))^2 / 4) (gaussianReal 0 1) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold coshWeight; fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith only [(hb x).1, (hb x).2, mul_nonneg (hb x).1 (sub_nonneg.mpr (hb x).2)]
  rw [← (defect_integral a).2]
  refine integral_mono (defect_integral a).1 hi fun x => div_le_div_of_nonneg_right ?_ (by norm_num)
  exact pow_le_pow_of_le_one (sub_nonneg.mpr (hb x).2) (sub_le_self _ (hb x).1) (by decide)

private def fourthEnvelope (a x : ℝ) : ℝ :=
  splitFourth (splitKernel a x) (splitSecond a x) (momentTerm a 3 2 0 x) (momentTerm a 4 3 0 x)

private theorem fourth_identity (a x : ℝ) :
    fourthEnvelope a x = directionSq a x + splitDefect a x / Real.cosh (a*x/2)^2 := by
  simp only [directionSq, sigmoid_sq_eq, fourthEnvelope, splitFourth_real, splitSecond,
    momentTerm, splitDefect, coshWeight, splitKernel, zero_mul, Real.exp_zero]
  have hp := Real.cosh_pos (a*x/2)
  field_simp
  ring

private theorem fourth_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) :
    directionSq a x ≤ fourthEnvelope a x ∧
      fourthEnvelope a x ≤ directionSq a x + splitDefect b x := by
  rw [fourth_identity]
  have hd : 0 ≤ splitDefect a x := by unfold splitDefect; positivity
  have hc : 1 ≤ Real.cosh (a*x/2)^2 := one_le_pow₀ (Real.one_le_cosh _)
  exact ⟨le_add_of_nonneg_right (div_nonneg hd (sq_nonneg _)),
    add_le_add le_rfl ((div_le_self hd hc).trans (defect_mono ha hab x))⟩

private theorem fourth_evaluation (a : ℝ) :
    Integrable (fourthEnvelope a) (gaussianReal 0 1) ∧
    splitRefinedCap a = max 0 (min (splitMomentCap a)
      (∫ x, fourthEnvelope a x ∂gaussianReal 0 1)) := by
  obtain ⟨i₃,e₃⟩ := moment_integral a 3 2 0
  obtain ⟨i₄,e₄⟩ := moment_integral a 4 3 0
  have h := fourth_integral (integrable_splitKernel a) (integrable_splitSecond a) i₃ i₄
  refine ⟨h.1, ?_⟩
  simp only [fourthEnvelope, h.2, integral_splitKernel, integral_splitSecond, e₃, e₄,
    splitRefinedCap, rational_one, Int.cast_ofNat, Nat.cast_ofNat]
  rfl

private theorem splitRefinedCap_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let avg := ∫⁻ x, ENNReal.ofReal (directionSq a x) ∂gaussianReal 0 1
    avg ≤ ENNReal.ofReal (splitRefinedCap a) ∧
    ENNReal.ofReal (splitRefinedCap a) ≤ avg + ENNReal.ofReal (splitChargeError b) := by
  have hp : 0 ≤ directionSq a := fun x => sq_nonneg _
  obtain ⟨hi, he⟩ := fourth_evaluation a
  obtain ⟨hd, ed⟩ := defect_integral b
  have h := integral_mono hi ((integrable_directionSq a).add hd)
    (fun x => (fourth_interval ha hab x).2)
  erw [integral_add (integrable_directionSq a) hd, ed] at h
  dsimp only
  rw [he, ← ofReal_integral_eq_lintegral_ofReal (integrable_directionSq a) (ae_of_all _ hp),
    ← ENNReal.ofReal_add (integral_nonneg hp) (splitChargeError_nonneg b)]
  refine ⟨ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_min ?_
    (integral_mono (integrable_directionSq a) hi fun x => (fourth_interval ha hab x).1))),
    ENNReal.ofReal_le_ofReal (max_le (add_nonneg (integral_nonneg hp) (splitChargeError_nonneg b))
      (min_le_of_right_le h))⟩
  exact (integral_mono (integrable_directionSq a) (integrable_splitEnvelope a)
    (directionSq_le a)).trans_eq (integral_splitEnvelope a)

end DirectionalIntegration

/-! ### Full-prior propagation accounting -/

variable [support : TimingSupport pop]

/-- A sender-local endpoint has no propagation error. For a remote
endpoint use its own admitted RTT and split spread in the same draw. -/
def linkSplitCharge (s i : H) (b : ℝ) (θ : HyperSpace H R) : ℝ :=
  if s = i then 0 else splitCharge (admittedRtt s i b θ) (PathSample.splitSpread (extractHyper θ) s i)

omit support in
private theorem linkSplitCharge_nonneg (s i : H) (b : ℝ) (θ : HyperSpace H R) :
    0 ≤ linkSplitCharge s i b θ := by
  unfold linkSplitCharge
  split
  · exact le_rfl
  · exact mul_nonneg (mul_self_nonneg _) (le_max_left ..)

omit support in
private theorem splitSpread_odds {s i : H} (hi : s ≠ i) (θ : HyperSpace H R) :
    PathSample.splitSpread (extractHyper θ) s i = pop.splitCap * sigmoid (splitLogOdds hi θ) := by
  unfold PathSample.splitSpread
  rw [dite_eq_right hi]
  rfl

private theorem measurable_linkSplitCharge (s i : H) (b : ℝ) :
    Measurable (linkSplitCharge (R := R) s i b) := by
  change Measurable fun θ : HyperSpace H R => linkSplitCharge s i b θ
  by_cases hi : s = i
  · simp only [linkSplitCharge, hi, ↓reduceIte]; exact measurable_const
  have hm : Measurable (splitRefinedCap (K := ℝ)) := by
    change Measurable fun x : ℝ => splitRefinedCap x
    have h₃ := measurable_moment 3 2 (t := fun _ => 0) measurable_const
    have h₄ := measurable_moment 4 3 (t := fun _ => 0) measurable_const
    simp only [splitRefinedCap, splitFourth_real, splitMomentCap_real, splitKernelMoments_real,
      rational_one, Int.cast_ofNat]
    change Measurable fun x : ℝ => max 0 (min _ ((1 + splitCoshMoment x 4 3 0 +
      6 * _ - 4 * (_ + splitCoshMoment x 3 2 0))/4))
    fun_prop
  have ht := measurable_admittedRtt (R := R) s i b
  simp only [linkSplitCharge, hi, ↓reduceIte, splitSpread_odds hi]
  exact (ht.mul ht).mul (hm.comp (measurable_const.mul
    (measurable_sigmoid.comp (measurable_splitLogOdds hi))))

omit support in
private theorem directional_integral {s i : H} (hi : s ≠ i) (b : ℝ) (θ : HyperSpace H R) :
    let t := admittedRtt s i b θ
    let a := PathSample.splitSpread (extractHyper θ) s i
    (∫⁻ ω, ENNReal.ofReal (staticOffset s i b (θ,ω) ^ 2) ∂dynMeasure) =
      ENNReal.ofReal (t^2) * ∫⁻ x, ENNReal.ofReal (directionSq a x) ∂gaussianReal 0 1 := by
  intro t a
  rw [← dyn_split_integral (R := R) hi (measurable_directionSq a),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  have he : staticOffset s i b (θ,ω) =
      (PathSample.baseSplit (extractHyper θ) (extractDyn ω) s i - 1/2) * t := by
    simp only [staticOffset, t, admittedRtt, mul_ite, mul_zero]
  rw [he, mul_pow, mul_comm _ (t ^ 2)]
  unfold PathSample.baseSplit directionSq
  rw [dite_eq_right hi]
  dsimp only
  split
  · rfl
  · rw [sigmoid_sq_eq, sigmoid_sq_eq, neg_div, Real.cosh_neg]; rfl

private theorem linkSplitCharge_point {s i : H} (hi : s ≠ i) (b : ℝ) (θ : HyperSpace H R) :
    let v := ∫⁻ ω, ENNReal.ofReal (staticOffset s i b (θ,ω) ^ 2) ∂dynMeasure
    let y := ENNReal.ofReal (linkSplitCharge s i b θ)
    v ≤ y ∧ y ≤ v + ENNReal.ofReal (admittedRtt s i b θ ^ 2) *
      ENNReal.ofReal (splitChargeError pop.splitCap) := by
  dsimp only
  rw [directional_integral hi, linkSplitCharge, ite_eq_right hi]
  let a := PathSample.splitSpread (extractHyper θ) s i
  have hab : a ≤ pop.splitCap := (PathSample.splitSpread_lt_cap (extractHyper θ) s i).le
  have h := splitRefinedCap_interval (PathSample.splitSpread_pos _ hi).le hab
  have hc (t : ℝ) : ENNReal.ofReal (splitCharge t a) =
      ENNReal.ofReal (t^2) * ENNReal.ofReal (splitRefinedCap a) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), pow_two]
    rfl
  rw [hc, ← mul_add]
  exact ⟨mul_le_mul_right h.1 _, mul_le_mul_right h.2 _⟩

private theorem linkSplitCharge_integral {s i : H} (hi : s ≠ i) (b : ℝ) {U : ℝ}
    (hu : fpBaseRttTruncSq b ≤ U) :
    let x := ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s i b p ^ 2) ∂unifiedMeasure
    let y := ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (linkSplitCharge s i b θ) ∂hyperMeasure
    x ≤ y ∧ y ≤ x + ENNReal.ofReal U * ENNReal.ofReal (splitChargeError pop.splitCap) := by
  dsimp only
  have ht := admittedRtt_sq_le (R := R) hi b hu
  have hm := ((measurable_staticOffset (R := R) s i b).pow_const 2).ennreal_ofReal
  rw [unifiedMeasure, lintegral_prod _ hm.aemeasurable]
  refine ⟨lintegral_mono fun θ => (linkSplitCharge_point hi b θ).1, ?_⟩
  refine (lintegral_mono (μ := hyperMeasure) fun θ => (linkSplitCharge_point hi b θ).2).trans ?_
  have hm' : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (admittedRtt s i b θ ^ 2) *
      ENNReal.ofReal (splitChargeError pop.splitCap) :=
    ((measurable_admittedRtt s i b).pow_const 2).ennreal_ofReal.mul_const _
  rw [lintegral_add_right _ hm', lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact add_le_add le_rfl (mul_le_mul_left ht _)

def splitPairPriorCharge (s i j : H) (b : ℝ) (θ : HyperSpace H R) : ℝ≥0∞ :=
  ENNReal.ofReal (pairSplitCharge i j (linkSplitCharge s i b θ) (linkSplitCharge s j b θ))

private theorem pairCharge_integral (s i j : H) (b : ℝ) {U : ℝ}
    (hu : fpBaseRttTruncSq b ≤ U) :
    let x := ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
      ((staticOffset s i b p - staticOffset s j b p)^2) ∂unifiedMeasure
    let y := ∫⁻ θ : HyperSpace H R, splitPairPriorCharge s i j b θ ∂hyperMeasure
    let d := ENNReal.ofReal U * ENNReal.ofReal (splitChargeError pop.splitCap)
    x ≤ y ∧ y ≤ x + (staticPairUnits s i j : ℝ≥0∞) * d := by
  dsimp only
  by_cases hij : i = j
  · subst j
    simp [splitPairPriorCharge, pairSplitCharge, staticPairUnits, show (s0:ℝ) = 0 from rfl]
  have he (θ : HyperSpace H R) : splitPairPriorCharge s i j b θ =
      ENNReal.ofReal (linkSplitCharge s i b θ) + ENNReal.ofReal (linkSplitCharge s j b θ) := by
    unfold splitPairPriorCharge pairSplitCharge
    rw [ite_eq_right hij, ← ENNReal.ofReal_add (linkSplitCharge_nonneg _ _ _ _)
      (linkSplitCharge_nonneg _ _ _ _)]
    rfl
  simp_rw [he]
  rw [lintegral_add_left (measurable_linkSplitCharge s i b).ennreal_ofReal]
  have hs (θ : HyperSpace H R) : linkSplitCharge s s b θ = 0 := by simp [linkSplitCharge]
  by_cases hi : s = i
  · subst i
    simpa [hs, staticPairUnits, hij, Ne.symm hij, staticOffset_self] using
      linkSplitCharge_integral (R := R) hij b hu
  by_cases hj : s = j
  · subst j
    simpa [hs, staticPairUnits, hij, Ne.symm hij, staticOffset_self] using
      linkSplitCharge_integral (R := R) hi b hu
  rw [staticOffset_pair_integral_eq hi hj hij]
  have hx := linkSplitCharge_integral (R := R) hi b hu
  have hy := linkSplitCharge_integral (R := R) hj b hu
  refine ⟨add_le_add hx.1 hy.1, (add_le_add hx.2 hy.2).trans_eq ?_⟩
  simp [staticPairUnits, hij, Ne.symm hi, Ne.symm hj, two_mul]
  exact add_add_add_comm _ _ _ _

/-- Integrate the inexpensive hyperprior calculation before accumulating
pairs. None of the packet, clock or device trajectories enter this integral. -/
def splitSyncPrior (dep : Deployment H R) (b : ℝ) : ℝ≥0∞ :=
  ((R : ℝ≥0∞)^2)⁻¹ * ∑ q ∈ speakerPairs R, ∫⁻ θ : HyperSpace H R,
    splitPairPriorCharge dep.sender (dep.host q.1) (dep.host q.2) b θ ∂hyperMeasure

omit pop support in
/-- The fourth-power correction never raises the contribution of any
admitted route. The clamp at zero is redundant over the reals. -/
theorem splitRefinedCap_le (a : ℝ) : splitRefinedCap a ≤ splitMomentCap a :=
  max_le (splitMomentCap_nonneg a) (min_le_left ..)

omit support in
/-- Apply the comparison before averaging. The earlier completion uses
the same admission decisions and the same correlated route and host draws. -/
theorem splitSyncPrior_le_square (dep : Deployment H R) (b : ℝ) :
    let old := fun (i : H) (θ : HyperSpace H R) =>
      if dep.sender = i then 0 else
        admittedRtt dep.sender i b θ ^ 2 *
          splitMomentCap (PathSample.splitSpread (extractHyper θ) dep.sender i)
    splitSyncPrior dep b ≤ ((R : ℝ≥0∞)^2)⁻¹ * ∑ q ∈ speakerPairs R, ∫⁻ θ : HyperSpace H R,
      ENNReal.ofReal (pairSplitCharge (dep.host q.1) (dep.host q.2)
        (old (dep.host q.1) θ) (old (dep.host q.2) θ)) ∂hyperMeasure := by
  intro old
  have hl (i : H) (θ : HyperSpace H R) : linkSplitCharge dep.sender i b θ ≤ old i θ := by
    unfold linkSplitCharge old
    split
    · exact le_rfl
    · rw [pow_two]
      exact mul_le_mul_of_nonneg_left (splitRefinedCap_le _) (mul_self_nonneg _)
  refine mul_le_mul_right (Finset.sum_le_sum fun q _ => lintegral_mono fun θ =>
    ENNReal.ofReal_le_ofReal ?_) _
  unfold pairSplitCharge
  split
  · exact le_rfl
  · exact add_le_add (hl _ _) (hl _ _)

/-- The full-prior error is proportional to the admitted RTT second
moment, even when the RTT and the spread are correlated. -/
theorem splitSyncPrior_interval (dep : Deployment H R) (b : ℝ) {U : ℝ}
    (hu : fpBaseRttTruncSq b ≤ U) :
    let actual := ∫⁻ p, staticSyncEnvelope dep b p ∂unifiedMeasure
    let charge := splitSyncPrior dep b
    actual ≤ charge ∧ charge ≤ actual + ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
      (ENNReal.ofReal U * ENNReal.ofReal (splitChargeError pop.splitCap)) := by
  let d := fun i => staticOffset (R := R) dep.sender (dep.host i) b
  let f := fun (q : Fin R × Fin R) (p : UnifiedSpace H R) =>
    ENNReal.ofReal ((d q.1 p - d q.2 p)^2)
  have hm (q) (_ : q ∈ speakerPairs R) : Measurable (f q) :=
    (((measurable_staticOffset _ _ _).sub (measurable_staticOffset _ _ _)).pow_const 2).ennreal_ofReal
  dsimp only
  unfold staticSyncEnvelope splitSyncPrior
  rw [lintegral_const_mul _ (Finset.measurable_sum _ hm), lintegral_finsetSum _ hm,
    staticSyncFactor_as_sum, mul_assoc, Finset.sum_mul, ← mul_add, ← Finset.sum_add_distrib]
  exact ⟨mul_le_mul_right (Finset.sum_le_sum fun q _ =>
    (pairCharge_integral (R := R) _ _ _ _ hu).1) _, mul_le_mul_right (Finset.sum_le_sum fun q _ =>
    (pairCharge_integral (R := R) _ _ _ _ hu).2) _⟩

/-- The native estimator accumulates all unordered pairs on one draw,
then averages. Keeping the shared host and route draws preserves the
cross-pair correlations in the sampling variance. -/
theorem splitSyncPrior_eq_integral (dep : Deployment H R) (b : ℝ) :
    splitSyncPrior dep b = ∫⁻ θ : HyperSpace H R, ((R : ℝ≥0∞)^2)⁻¹ *
      ∑ q ∈ speakerPairs R, splitPairPriorCharge dep.sender (dep.host q.1) (dep.host q.2) b θ
      ∂hyperMeasure := by
  let f := fun (q : Fin R × Fin R) =>
    splitPairPriorCharge (R := R) dep.sender (dep.host q.1) (dep.host q.2) b
  have hm (q) (_ : q ∈ speakerPairs R) : Measurable (f q) := by
    unfold f splitPairPriorCharge pairSplitCharge
    split
    · exact measurable_const
    · exact ((measurable_linkSplitCharge _ _ _).add
        (measurable_linkSplitCharge _ _ _)).ennreal_ofReal
  rw [lintegral_const_mul _ (Finset.measurable_sum _ hm), lintegral_finsetSum _ hm]
  rfl

end Unisono.Solutions.Tight
