-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightDevSharp
public import Unisono.Bellman.Kernel
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Modulation of the delay of an original packet

A packet sees a single sample of each jitter path. Reflect that sample
first, then integrate the volatility mark of the active regime. Bounds
on an entire time window use a different estimate.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Transit
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false

private theorem affine_mean {f : ℝ → ℝ} {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ z, 0 ≤ f z) (hm : 0 ≤ m)
    (h : ∫⁻ z, ENNReal.ofReal (f z) ∂gaussianReal 0 1 ≤ ENNReal.ofReal m) :
    ∫⁻ z, ENNReal.ofReal (a + b * f z) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (a + b*m) := by
  simp_rw [ENNReal.ofReal_add ha (mul_nonneg hb (hf _)), ENNReal.ofReal_mul hb]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_add ha (mul_nonneg hb hm), ENNReal.ofReal_mul hb]
  exact add_le_add le_rfl (mul_le_mul_right h _)

/-- The second derivative of sigmoid² is
2s(2−3s) · s(1−s) ≤ (2/3) · (1/4). -/
private theorem curvature :
    ConcaveOn ℝ Set.univ (fun x : ℝ => Real.sigmoid x ^ 2 - x^2/12) := by
  let s := Real.sigmoid
  let d (x : ℝ) := 2 * s x ^ 2 * (1 - s x) - x/6
  let dd (x : ℝ) := 2 * s x * (2 - 3 * s x) * (s x * (1 - s x)) - 1/6
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := d) (f'' := dd) convex_univ
    ((_root_.continuous_sigmoid.pow 2).sub ((continuous_id.pow 2).div_const 12)).continuousOn ?_ ?_ ?_
  · intro x _
    have hx := Real.hasDerivAt_sigmoid x
    have h := (hx.pow 2).sub (((hasDerivAt_id' x).pow 2).div_const 12)
    convert h.hasDerivWithinAt using 1
    unfold d s
    ring
  · intro x _
    have hx := Real.hasDerivAt_sigmoid x
    have h := (((hx.pow 2).const_mul 2).mul (hx.const_sub 1)).sub ((hasDerivAt_id' x).div_const 6)
    convert h.hasDerivWithinAt using 1
    unfold dd s
    simp only [Pi.pow_apply]
    ring
  · intro x _
    have h0 : 0 ≤ s x * (1 - s x) :=
      mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _))
    have h1 : 2 * s x * (2 - 3 * s x) ≤ 2/3 := by nlinarith only [sq_nonneg (3*s x - 1)]
    have h2 : s x * (1 - s x) ≤ 1/4 := by nlinarith only [sq_nonneg (2*s x - 1)]
    exact sub_nonpos.mpr ((mul_le_mul h1 h2 h0 (by norm_num)).trans (by norm_num))

private theorem vol_pair (b u : ℝ) :
    sigmoid (b + u)^2 + sigmoid (b - u)^2 ≤ 2 * (sigmoid b ^ 2 + u^2/12) := by
  have h := curvature.2 (Set.mem_univ (b+u)) (Set.mem_univ (b-u))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1/2 * (b+u) + 1/2 * (b-u) = b by ring] at h
  change Real.sigmoid (b+u)^2 + Real.sigmoid (b-u)^2 ≤ 2 * (Real.sigmoid b ^ 2 + u^2/12)
  linarith only [h]

private theorem volatility_sq (b w : ℝ) :
    ∫⁻ z, ENNReal.ofReal (sigmoid (b + w*z)^2) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (min 1 (sigmoid b ^ 2 + w^2/12)) := by
  rw [ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · have h (z : ℝ) : ENNReal.ofReal (sigmoid (b + w*z)^2) ≤ ENNReal.ofReal 1 :=
      ENNReal.ofReal_le_ofReal (pow_le_one₀ (sigmoid_pos _).le (sigmoid_lt_one _).le)
    exact (lintegral_mono h).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  let g (z : ℝ) := sigmoid b ^ 2 + w^2/12 * z^2
  have hi := QueueModulation.reflect_le (f := fun z => sigmoid (b + w*z)^2) (g := g)
    ((measurable_sigmoid.comp (measurable_const.add (measurable_const.mul measurable_id))).pow_const 2)
    (by unfold g; fun_prop) (fun _ => sq_nonneg _) (fun _ => by unfold g; positivity) (by
      intro z
      unfold g
      rw [mul_neg, ← sub_eq_add_neg]
      linarith only [vol_pair b (w*z)])
  simpa only [mul_one] using hi.trans (affine_mean (sq_nonneg _) (by positivity)
    (fun z => sq_nonneg z) zero_le_one gaussian_second_le_one)

private theorem cosh_quad (a x : ℝ) (hx : |x| ≤ 1) :
    Real.cosh (a*x) ≤ 1 + (Real.cosh a - 1) * x^2 := by
  have tail (y : ℝ) := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh y)
  simp only [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at tail
  rw [mul_comm _ (x^2), add_comm, ← sub_le_iff_le_add]
  refine hasSum_le (fun n => ?_) (tail (a*x)) ((tail a).mul_left _)
  rw [mul_pow, ← mul_div_assoc, mul_comm (x^2), pow_mul x]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ?_) (by positivity)
  · exact pow_le_of_le_one (sq_nonneg _)
      (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx) (Nat.succ_ne_zero n)
  · rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _

theorem tanhMeanGain_real (a : ℝ) :
    tanhMeanGain a = 1 + (Real.cosh a - 1) * fpTanhSqBound := by
  have two : (sQ 2 1 : ℝ) = 2 := by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num
  unfold tanhMeanGain reflectedModulation
  rw [two, pauseSignSq_real, Real.cosh_eq]
  rfl

theorem tanhMeanGain_nonneg (a : ℝ) : 0 ≤ tanhMeanGain a := by
  rw [tanhMeanGain_real]
  exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))
    fpTanhSqBound_pos.le)

/-- The signed coefficient may have arbitrary size. Reflection removes
the odd terms before we average the remaining squared modulation. -/
theorem tanh_mean (a : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (a * Real.tanh g)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (tanhMeanGain a) := by
  rw [tanhMeanGain_real]
  have hm := Streaming.continuous_tanh.measurable
  have ha := sub_nonneg.mpr (Real.one_le_cosh a)
  refine le_trans ?_ (affine_mean zero_le_one ha (fun _ => sq_nonneg _)
    fpTanhSqBound_pos.le lintegral_tanh_sq_gaussian_le)
  refine QueueModulation.reflect_le (hm.const_mul a).exp
    (measurable_const.add (measurable_const.mul (hm.pow_const 2)))
    (fun _ => (Real.exp_pos _).le) (fun _ => by positivity) ?_
  intro g
  have hc := cosh_quad a _ (Streaming.abs_tanh_le_one g)
  rw [Real.cosh_eq (a * Real.tanh g)] at hc
  rw [Real.tanh_neg, mul_neg]
  linarith only [hc]

def jitterExcess : ℝ := (Real.cosh 1 - 1) * fpTanhSqBound

private theorem jitterExcess_nonneg : 0 ≤ jitterExcess :=
  mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) fpTanhSqBound_pos.le

/-- The same reflection halves the two smooth terms of dynamic routing. -/
theorem unit_mean :
    ∫⁻ z, ENNReal.ofReal (unitMod z) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (1/2) := by
  have hi := QueueModulation.reflect_le (f := unitMod) (g := fun _ => 1/2)
    ((measurable_const.add Streaming.continuous_tanh.measurable).div_const 2)
    measurable_const (fun _ => (unitMod_pos _).le) (by intro; norm_num) (by
      intro z
      rw [unitMod, unitMod, Real.tanh_neg]
      exact le_of_eq (by ring))
  rwa [lintegral_const, measure_univ, mul_one] at hi

variable [pop : WorldPrior ℝ]

def volatilityAt (z : ℝ) := sigmoid (pop.volatilityCenter + pop.volatilityWidth * z)

def jitterGain (z : ℝ) := 1 + jitterExcess * volatilityAt z ^ 2

theorem jitterGain_nonneg (z : ℝ) : 0 ≤ jitterGain z :=
  add_nonneg zero_le_one (mul_nonneg jitterExcess_nonneg (sq_nonneg _))

theorem jitterGain_meas : Measurable jitterGain := by
  unfold jitterGain volatilityAt sigmoid
  fun_prop

/-- The conditional mean for a fixed active volatility draw. -/
theorem jitter_path_mean (z : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (volatilityAt z * Real.tanh g)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (jitterGain z) := by
  refine (tanh_mean (volatilityAt z)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [tanhMeanGain_real, jitterGain, jitterExcess, mul_right_comm _ fpTanhSqBound]
  have hv : |volatilityAt z| ≤ 1 := by
    rw [volatilityAt, abs_of_nonneg (sigmoid_pos _).le]
    exact (sigmoid_lt_one _).le
  have hc := cosh_quad 1 _ hv
  rw [one_mul] at hc
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith only [hc]) fpTanhSqBound_pos.le)

theorem jitterMeanGain_real :
    (jitterMeanGain : ℝ) = 1 + jitterExcess * min 1
      (sigmoid pop.volatilityCenter ^ 2 + pop.volatilityWidth ^ 2 / 12) := by
  have two : (sQ 2 1 : ℝ) = 2 := by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num
  unfold jitterMeanGain reflectedModulation jitterExcess
  rw [two, pauseSignSq_real, sigmoidK_eq, Real.cosh_eq, sq, sq]
  rfl

theorem jitterMeanGain_nonneg : 0 ≤ (jitterMeanGain : ℝ) := by
  rw [jitterMeanGain_real]
  exact add_nonneg zero_le_one (mul_nonneg jitterExcess_nonneg (by positivity))

/-- Mean over the regime mark, independently of the route and jitter scale. -/
theorem jitter_gain_mean :
    ∫⁻ z, ENNReal.ofReal (jitterGain z) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (jitterMeanGain : ℝ) := by
  rw [jitterMeanGain_real]
  exact affine_mean zero_le_one jitterExcess_nonneg (fun _ => sq_nonneg _) (by positivity)
    (volatility_sq _ _)

end Unisono.Solutions.Tight.Bellman.Transit
