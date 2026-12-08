/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTailBound
public import Unisono.Solutions.Adaptive.UnifiedLocalPlayDet

/-!
# Local-Speaker Playout Probability Primitives, Clocks, and Callback-Jitter Bounds

Part 2 of the unconditional closed-loop local-speaker playout and `< 1 / 16` mute-rate proof on
`UnifiedWorld`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}


section ProbHelpers

open Unisono.Spec.GenerativeWorld (valueAfter valueAfter_eq measurable_valueAfter)

private theorem two_pi_gt_sq : (5 / 2 : ℝ) ^ 2 < 2 * Real.pi := by
  have hstep : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → f 0 = 0 →
      (∀ x ≥ 0, 0 ≤ f' x) → ∀ x ≥ 0, 0 ≤ f x := fun f f' hd h0 h' x hx => by
    have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact h' y (interior_subset hy))
    rw [← h0]; exact hm le_rfl hx hx
  have h1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x := hstep _ (fun x => 1 - Real.cos x)
    (fun x => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)) (by simp)
    (fun x _ => by linarith [Real.cos_le_one x])
  have h2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := hstep _ (fun x => x - Real.sin x)
    (fun x => ((Real.hasDerivAt_cos x).sub
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv
      (by norm_num; ring)) (by simp) h1
  have h3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) := hstep _
    (fun x => Real.cos x - (1 - x ^ 2 / 2))
    (fun x => ((Real.hasDerivAt_sin x).sub
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv
      (by norm_num; ring)) (by simp) h2
  have h4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := hstep _
    (fun x => Real.sin x - (x - x ^ 3 / 6))
    (fun x => ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)).congr_deriv
      (by norm_num; ring)) (by simp) h3
  have h5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := hstep _
    (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
    (fun x => ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)).congr_deriv
      (by norm_num; ring)) (by simp) h4
  have h6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := hstep _
    (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
    (fun x => ((Real.hasDerivAt_cos x).sub
      ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))).congr_deriv
      (by norm_num; ring)) (by simp) h5
  have hcos_pos : 0 < Real.cos (25 / 16) := by
    have := h6 (25 / 16) (by norm_num); norm_num at this; linarith
  have hpi3 : (25 / 16 : ℝ) ≤ Real.pi := by
    have := Real.sin_lt (by positivity : (0 : ℝ) < Real.pi / 6)
    rw [Real.sin_pi_div_six] at this; linarith
  by_contra hle; push Not at hle
  have hanti := Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, by linarith⟩ ⟨by norm_num, hpi3⟩ (by linarith : Real.pi / 2 ≤ 25 / 16)
  rw [Real.cos_pi_div_two] at hanti; linarith

private theorem cosh_le_one_add_sq {t : ℝ} (ht : |t| ≤ 1) :
    Real.cosh t ≤ 1 + (Real.cosh 1 - 1) * t ^ 2 := by
  have hnn : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.cosh u ≤ 1 + (Real.cosh 1 - 1) * u ^ 2 :=
      fun u hu0 hu1 => by
    by_cases h0 : u = 0
    · subst h0; simp
    · have hu : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
      have hstep : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → f 0 = 0 →
          (∀ x ≥ 0, 0 ≤ f' x) → ∀ x ≥ 0, 0 ≤ f x := fun f f' hd h0' h' x hx => by
        have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun y _ => (hd y).continuousAt.continuousWithinAt)
          (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
          (fun y hy => by rw [(hd y).deriv]; exact h' y (interior_subset hy))
        rw [← h0']; exact hm le_rfl hx hx
      have hd_cosh : ∀ x, HasDerivAt Real.cosh (Real.sinh x) x := fun x => by
        have hc : Real.cosh = fun y => (Real.exp y + Real.exp (-y)) / 2 := funext Real.cosh_eq
        rw [hc, Real.sinh_eq]
        exact (((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x
          (hasDerivAt_neg x))).div_const 2).congr_deriv (by ring)
      have hd_sinh : ∀ x, HasDerivAt Real.sinh (Real.cosh x) x := fun x => by
        have hs : Real.sinh = fun y => (Real.exp y - Real.exp (-y)) / 2 := funext Real.sinh_eq
        rw [hs, Real.cosh_eq]
        exact (((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x
          (hasDerivAt_neg x))).div_const 2).congr_deriv (by ring)
      have hr1 : ∀ x ≥ 0, 0 ≤ x * Real.cosh x - Real.sinh x := hstep _ (fun x => x * Real.sinh x)
        (fun x => (((hasDerivAt_id x).mul (hd_cosh x)).sub (hd_sinh x)).congr_deriv
          (by dsimp [id]; ring))
        (by simp) (fun x hx => mul_nonneg hx (by
          rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]))
      have hr2 : ∀ x ≥ 0, 0 ≤ x * Real.sinh x - 2 * Real.cosh x + 2 := hstep _
        (fun x => x * Real.cosh x - Real.sinh x)
        (fun x => ((((hasDerivAt_id x).mul (hd_sinh x)).sub
          ((hd_cosh x).const_mul 2)).add (hasDerivAt_const x 2)).congr_deriv
          (by dsimp [id]; ring))
        (by norm_num) hr1
      have hq : MonotoneOn (fun x : ℝ => (Real.cosh x - 1) / x ^ 2) (Set.Ioi 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ioi 0)
          (fun x hx => ((Real.continuous_cosh.sub continuous_const).continuousAt.div
            ((continuous_pow 2).continuousAt) (pow_ne_zero 2 (ne_of_gt hx))).continuousWithinAt)
          (fun x hx => (((hd_cosh x).sub (hasDerivAt_const x 1)).div
            (hasDerivAt_pow 2 x)
            (pow_ne_zero 2
              (ne_of_gt (interior_subset hx)))).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx0 : 0 < x := interior_subset hx
            have hd : HasDerivAt (fun y : ℝ => (Real.cosh y - 1) / y ^ 2) _ x :=
              ((hd_cosh x).sub (hasDerivAt_const x 1)).div
                (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0.ne')
            rw [hd.deriv]
            have hnum : 0 ≤ Real.sinh x * x ^ 2 - (Real.cosh x - 1) * (2 * x ^ 1) := by
              have h1 := hr2 x hx0.le
              have heq : Real.sinh x * x ^ 2 - (Real.cosh x - 1) * (2 * x ^ 1)
                  = x * (x * Real.sinh x - 2 * Real.cosh x + 2) := by ring
              rw [heq]; exact mul_nonneg hx0.le h1
            exact div_nonneg (by simpa using hnum) (sq_nonneg _))
      have hle := hq hu (by norm_num : (0 : ℝ) < 1) hu1
      dsimp only at hle; simp only [one_pow, div_one] at hle
      have := (div_le_iff₀ (sq_pos_of_pos hu)).mp hle; linarith
  have h1 := hnn |t| (abs_nonneg t) ht
  rwa [Real.cosh_abs, sq_abs] at h1

theorem gaussianReal_Ioi_zero : gaussianReal 0 1 (Set.Ioi 0) = 1 / 2 := by
  have hneg : gaussianReal 0 1 (Set.Iio 0) = gaussianReal 0 1 (Set.Ioi 0) := by
    have h1 := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1); rw [neg_zero] at h1
    conv_lhs => rw [← h1]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio 0 = Set.Ioi 0 by
      ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; exact neg_lt_zero]
  have h0 : gaussianReal 0 1 {0} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
  have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) {0} := Set.disjoint_singleton_right.mpr (lt_irrefl 0)
  have hdisj2 : Disjoint (Set.Iio (0 : ℝ) ∪ {0}) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi] at hx1 hx2
      rcases hx1 with hlt | rfl <;> linarith
  have huniv : gaussianReal 0 1 (Set.Iio 0) + gaussianReal 0 1 {0} + gaussianReal 0 1 (Set.Ioi 0)
      = 1 := by
    rw [← measure_union hdisj1 (measurableSet_singleton 0),
      ← measure_union hdisj2 measurableSet_Ioi]
    have : Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi 0 = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
        Set.mem_univ, iff_true]
      rcases lt_trichotomy x 0 with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr h
    rw [this, measure_univ]
  rw [hneg, h0, add_zero] at huniv
  have h2 : (2 : ℝ≥0∞) * gaussianReal 0 1 (Set.Ioi 0) = 1 := by rw [two_mul]; exact huniv
  rw [← h2, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

private theorem gaussianReal_Iic_zero : gaussianReal 0 1 (Set.Iic 0) = 1 / 2 := by
  have hcompl : Set.Iic (0 : ℝ) = (Set.Ioi 0)ᶜ := by ext x; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Ioi, gaussianReal_Ioi_zero]
  have h1 : (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := by
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]
  conv_lhs => rw [show (1 : ℝ≥0∞) - 1 / 2 = (1 / 2 + 1 / 2) - 1 / 2 by rw [← h1]]
  exact ENNReal.add_sub_cancel_right (ENNReal.div_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
    (by norm_num : (2 : ℝ≥0∞) ≠ 0))

theorem ennreal_ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private theorem ennreal_ofReal_quarter : ENNReal.ofReal (1 / 4 : ℝ) = 1 / 4 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private theorem gaussianReal_Ioi_le_inv {a : ℝ} (ha : 0 < a) :
    gaussianReal 0 1 (Set.Ioi a) ≤ ENNReal.ofReal ((2 / 5 / a) * Real.exp (-(a ^ 2 / 2))) := by
  have hsqrt : (√(2 * Real.pi))⁻¹ ≤ 2 / 5 := by
    have h1 : (5 / 2 : ℝ) < √(2 * Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) two_pi_gt_sq
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioi]
  have hdom : ∀ x ∈ Set.Ioi a, gaussianPDF 0 1 x
      ≤ ENNReal.ofReal ((2 / 5 / a) * (x * Real.exp (-(x ^ 2 / 2)))) := fun x hx => by
    have hxa : a < x := hx
    rw [gaussianPDF, gaussianPDFReal]; refine ENNReal.ofReal_le_ofReal ?_
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hxa1 : 1 ≤ x / a := (one_le_div ha).mpr hxa.le
    rw [show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
    have h1 := mul_le_mul hsqrt hxa1 (by norm_num) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x ^ 2 / 2)).le
    linarith [show (2 / 5) * (x / a) * Real.exp (-x ^ 2 / 2)
      = 2 / 5 / a * (x * Real.exp (-x ^ 2 / 2)) by ring]
  have hint_x : IntegrableOn (fun x : ℝ => x * Real.exp (-(x ^ 2 / 2))) (Set.Ioi a) volume := by
    have h2 : Integrable (fun x : ℝ => x * Real.exp (-(x ^ 2 / 2))) volume := by
      have h1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul₀'
        (measurable_gaussianPDF 0 1).aemeasurable (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h1
      refine (h1.const_mul (√(2 * Real.pi))).congr (ae_of_all _ fun x => ?_)
      simp only [toReal_gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, id_eq,
        smul_eq_mul]
      have hne : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    exact h2.integrableOn
  have heval : ∫ x in Set.Ioi a, x * Real.exp (-(x ^ 2 / 2)) = Real.exp (-(a ^ 2 / 2)) := by
    have hd : ∀ x ∈ Set.Ici a, HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2 / 2)))
        (x * Real.exp (-(x ^ 2 / 2))) x := fun x _ => by
      have h0 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x :=
        ((hasDerivAt_pow 2 x).div_const 2).neg.congr_deriv (by norm_num)
      have h1 : HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2 / 2)))
          (-(Real.exp (-(x ^ 2 / 2)) * -x)) x := ((Real.hasDerivAt_exp _).comp x h0).neg
      exact h1.congr_deriv (by ring)
    have hlim : Tendsto (fun t : ℝ => -Real.exp (-(t ^ 2 / 2))) atTop (nhds 0) := by
      rw [← neg_zero]
      refine (Real.tendsto_exp_atBot.comp ?_).neg
      exact tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num))
    linarith [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_x hlim]
  calc ∫⁻ x in Set.Ioi a, gaussianPDF 0 1 x ∂volume
      ≤ ∫⁻ x in Set.Ioi a, ENNReal.ofReal ((2 / 5 / a) * (x * Real.exp (-(x ^ 2 / 2)))) ∂volume :=
        setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hdom)
    _ = ENNReal.ofReal (∫ x in Set.Ioi a, (2 / 5 / a) * (x * Real.exp (-(x ^ 2 / 2)))) :=
        (ofReal_integral_eq_lintegral_ofReal (hint_x.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
            have : 0 < x := lt_trans ha hx; positivity)).symm
    _ = ENNReal.ofReal ((2 / 5 / a) * Real.exp (-(a ^ 2 / 2))) := by
        rw [integral_const_mul, heval]

private theorem gaussianReal_Ioi_le_half {a : ℝ} (ha : 0 ≤ a) :
    gaussianReal 0 1 (Set.Ioi a) ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-(a ^ 2 / 2))) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioi]
  have hshift : ∫⁻ x in Set.Ioi a, gaussianPDF 0 1 (x - a) ∂volume
      = ∫⁻ u in Set.Ioi 0, gaussianPDF 0 1 u ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    have h := lintegral_sub_right_eq_self (μ := volume)
      (fun u => (Set.Ioi (0 : ℝ)).indicator (gaussianPDF 0 1) u) a
    rw [← h]; refine lintegral_congr fun x => ?_
    by_cases hx : a < x
    · simp [Set.indicator_of_mem, hx, sub_pos.mpr hx]
    · simp [Set.indicator_of_notMem, hx, show ¬ 0 < x - a by linarith]
  have h1 : ∫⁻ x in Set.Ioi a, gaussianPDF 0 1 x ∂volume
      ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2)))
        * ∫⁻ u in Set.Ioi 0, gaussianPDF 0 1 u ∂volume := by
    rw [← hshift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae
      ((measurable_const.mul ((measurable_gaussianPDF 0 1).comp
        (measurable_id.sub_const a))).aemeasurable)
      (ae_of_all _ fun x hx => ?_)
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hxa : 0 < x - a := sub_pos.mpr hx; nlinarith
  have hhalf : ∫⁻ u in Set.Ioi 0, gaussianPDF 0 1 u ∂volume = 1 / 2 := by
    have h := gaussianReal_Ioi_zero
    rwa [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioi] at h
  rw [hhalf, mul_comm] at h1
  rwa [ENNReal.ofReal_mul (by norm_num), ennreal_ofReal_half]

theorem gaussianReal_Ioi_le_zGtailHi (z : ℤ) :
    gaussianReal 0 1 (Set.Ioi (zToR z)) ≤ ENNReal.ofReal (zToR (zGtailHi z)) := by
  unfold zGtailHi; split_ifs with hz
  · rw [show zToR zScale = 1 by unfold zToR; exact div_self zScale_pos_real.ne']
    rw [ENNReal.ofReal_one]; exact prob_le_one
  · push Not at hz
    have hzR : 0 < zToR z := div_pos (by exact_mod_cast hz) zScale_pos_real
    have h1 := gaussianReal_Ioi_le_inv hzR
    have h2 := gaussianReal_Ioi_le_half hzR.le
    have hmin : gaussianReal 0 1 (Set.Ioi (zToR z))
        ≤ ENNReal.ofReal (min (1 / 2) (2 / 5 / zToR z) * Real.exp (-(zToR z ^ 2 / 2))) := by
      rcases le_total (1 / 2 : ℝ) (2 / 5 / zToR z) with hm | hm
      · rwa [min_eq_left hm]
      · rwa [min_eq_right hm]
    refine hmin.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq_nn : 0 ≤ zMulLo z z / 2 := by
      have : 0 ≤ zMulLo z z := by unfold zMulLo; exact Int.ediv_nonneg (by positivity) (by decide)
      omega
    have hsq : zToR (zMulLo z z / 2) ≤ zToR z ^ 2 / 2 := by
      have h1' : zToR (zMulLo z z) ≤ zToR z ^ 2 := by rw [sq]; exact zMulLo_le z z
      have h2' : ((zMulLo z z / 2 : ℤ) : ℝ) ≤ (zMulLo z z : ℝ) / 2 := by
        have := Int.ediv_mul_le (zMulLo z z) (by norm_num : (2 : ℤ) ≠ 0)
        have : ((zMulLo z z / 2 : ℤ) : ℝ) * 2 ≤ (zMulLo z z : ℝ) := by exact_mod_cast this
        linarith
      unfold zToR at h1' ⊢
      exact (div_le_div_of_nonneg_right h2' zScale_pos_real.le).trans (by
        rw [div_div, mul_comm (2 : ℝ), ← div_div]
        exact div_le_div_of_nonneg_right h1' (by norm_num))
    have hexp : Real.exp (-(zToR z ^ 2 / 2)) ≤ zToR (zExpNegHi (zMulLo z z / 2)) :=
      (Real.exp_le_exp.mpr (neg_le_neg hsq)).trans (zExpNegHi_ge hsq_nn)
    have hcoef : min (1 / 2) (2 / 5 / zToR z)
        ≤ zToR (min (zScale / 2) (zDivHi (2 * zScale / 5) z)) := by
      rw [show (1 / 2 : ℝ) = zToR (zScale / 2) by unfold zToR zScale; norm_num,
        show (2 / 5 : ℝ) = zToR (2 * zScale / 5) by unfold zToR zScale; norm_num]
      have hdiv := zDivHi_ge (2 * zScale / 5) hz
      rcases le_total (zScale / 2) (zDivHi (2 * zScale / 5) z) with hm | hm
      · rw [min_eq_left hm]; exact min_le_left _ _
      · rw [min_eq_right hm]; exact (min_le_right _ _).trans hdiv
    have hnn : 0 ≤ zToR (min (zScale / 2) (zDivHi (2 * zScale / 5) z)) :=
      le_trans (le_min (by norm_num) (by positivity)) hcoef
    exact (mul_le_mul hcoef hexp (Real.exp_pos _).le hnn).trans (zMulHi_ge _ _)

theorem zGtailHi_nonneg (z : ℤ) : 0 ≤ zGtailHi z := by
  have h := gaussianReal_Ioi_le_zGtailHi z
  by_contra hneg; push Not at hneg
  have hle : zToR (zGtailHi z) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast hneg.le) zScale_pos_real.le
  rw [ENNReal.ofReal_of_nonpos hle] at h
  have h0 : ∫⁻ x in Set.Ioi (zToR z), gaussianPDF 0 1 x ∂volume = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioi] at h
    exact le_antisymm h zero_le
  have hae := (lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)).mp h0
  have hfalse : ∀ᵐ _ ∂(volume.restrict (Set.Ioi (zToR z))), False := by
    filter_upwards [hae] with x hx
    exact absurd (gaussianPDF_pos 0 one_ne_zero x) (by rw [hx]; exact lt_irrefl 0)
  have hv0 : volume (Set.Ioi (zToR z)) = 0 := by
    rw [← Measure.restrict_apply_univ]
    have h1 : (volume.restrict (Set.Ioi (zToR z))) {x | ¬ False} = 0 := ae_iff.mp hfalse
    simpa only [not_false_eq_true, Set.ofPred_true] using h1
  rw [Real.volume_Ioi] at hv0; exact ENNReal.top_ne_zero hv0

theorem stationaryPath_eval_hasLaw (t : ℝ) :
    HasLaw (fun y => stationaryPath 1 1 y t) (gaussianReal 0 1) (stationaryLaw 1 1) := by
  have hG := (isGaussianProcess_stationaryPath 1 zero_lt_one).hasGaussianLaw_eval t
  have hL2 : MemLp (fun y => stationaryPath 1 1 y t) 2 (stationaryLaw 1 1) := hG.memLp_two
  have hvar : Var[fun y => stationaryPath 1 1 y t; stationaryLaw 1 1] = 1 := by
    have h1 := covariance_stationaryPath 1 zero_lt_one t t
    rw [covariance_self hL2.aemeasurable] at h1; simp at h1; exact h1
  refine ⟨(measurable_stationaryPath_apply 1 1 t).aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, integral_stationaryPath 1 zero_lt_one t, hvar, Real.toNNReal_one]

private theorem stationaryPath_neg_law_eq :
    (stationaryLaw 1 1).map (fun y t => -stationaryPath 1 1 y t)
      = (stationaryLaw 1 1).map (stationaryPath 1 1) := by
  have hW := isGaussianProcess_stationaryPath 1 zero_lt_one
  have hneg : IsGaussianProcess (fun t y => -stationaryPath 1 1 y t) (stationaryLaw 1 1) :=
    ⟨fun I => (hW.hasGaussianLaw I).map (-ContinuousLinearMap.id ℝ (I → ℝ))⟩
  refine Unisono.Spec.map_eq_of_isGaussianProcess hneg hW
    (measurable_pi_iff.mpr fun t => (measurable_stationaryPath_apply 1 1 t).neg).aemeasurable
    (measurable_stationaryPath 1 1).aemeasurable (fun t => ?_) (fun s t => ?_)
  · rw [integral_neg, integral_stationaryPath 1 zero_lt_one t, neg_zero]
  · change cov[-(fun y => stationaryPath 1 1 y s), -(fun y => stationaryPath 1 1 y t);
      stationaryLaw 1 1] = _
    rw [covariance_neg_left, covariance_neg_right, neg_neg]

theorem lp_measurable_valueAfter_of {α : Type*} [MeasurableSpace α]
    {X : α → Time → ℝ} {t : α → ℝ}
    (hX : @Measurable α (Time → ℝ) _ MeasurableSpace.pi X) (ht : Measurable t) :
    Measurable fun a => valueAfter (X a) (t a) :=
  @Measurable.comp α ((Time → ℝ) × ℝ) ℝ _ (MeasurableSpace.pi.prod inferInstance) _
    (fun p => valueAfter p.1 p.2) (fun a => (X a, t a)) measurable_valueAfter (hX.prodMk ht)

theorem stationaryLaw_scaledBand_neg_le_half {τ : ℝ} (hτ : 0 < τ) (t : Time) :
    stationaryLaw 1 1 {y | scaledBand 1 τ (stationaryPath 1 1 y) t < 0} ≤ 1 / 2 := by
  have hm_tanh : Measurable Real.tanh := by
    have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hm_sb : Measurable fun y => scaledBand 1 τ (stationaryPath 1 1 y) t := by
    have heq : (fun y => scaledBand 1 τ (stationaryPath 1 1 y) t)
        = fun y => ∫ s in Set.Ioc (0 : ℝ) 1,
            Real.tanh (stationaryPath 1 1 y ((t - τ * s) / τ)) := by
      funext y; rw [← scaledBandM_eq hτ (continuous_stationaryPath 1 1 y)]
      unfold scaledBandM; rw [one_mul, intervalIntegral.integral_of_le (by norm_num)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      rw [valueAfter_eq (continuous_stationaryPath 1 1 y).continuousAt.continuousWithinAt]
      congr 2; field_simp [hτ.ne']
    have hu : Measurable fun p : (ℝ≥0 → ℝ) × ℝ =>
        Real.tanh (stationaryPath 1 1 p.1 ((t - τ * p.2) / τ)) :=
      hm_tanh.comp ((measurable_stationaryPath_uncurry 1 1).comp
        (measurable_fst.prodMk
          ((measurable_const.sub (measurable_const.mul measurable_snd)).div_const τ)))
    rw [heq]; exact hu.stronglyMeasurable.integral_prod_right.measurable
  have hS_pos : ∀ y, scaledBand 1 τ (fun u => -stationaryPath 1 1 y u) t
      = -scaledBand 1 τ (stationaryPath 1 1 y) t := fun y => by
    have hcn : Continuous fun u => -stationaryPath 1 1 y u := (continuous_stationaryPath 1 1 y).neg
    rw [← scaledBandM_eq hτ hcn, ← scaledBandM_eq hτ (continuous_stationaryPath 1 1 y)]
    unfold scaledBandM; rw [one_mul, one_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [valueAfter_eq hcn.continuousAt.continuousWithinAt,
      valueAfter_eq (continuous_stationaryPath 1 1 y).continuousAt.continuousWithinAt,
      Real.tanh_neg]
  have hmeas_eq : stationaryLaw 1 1 {y | scaledBand 1 τ (stationaryPath 1 1 y) t < 0}
      = stationaryLaw 1 1 {y | 0 < scaledBand 1 τ (stationaryPath 1 1 y) t} := by
    have hA : @MeasurableSet (Time → ℝ) MeasurableSpace.pi
        {f : Time → ℝ | scaledBandM 1 τ f t < 0} := by
      have hu : @Measurable ((Time → ℝ) × ℝ) ℝ (MeasurableSpace.pi.prod inferInstance) _
          (fun p : (Time → ℝ) × ℝ => Real.tanh (valueAfter p.1 (t / τ - p.2))) :=
        hm_tanh.comp (lp_measurable_valueAfter_of (α := (Time → ℝ) × ℝ)
          (@measurable_fst (Time → ℝ) ℝ MeasurableSpace.pi _)
          (measurable_const.sub measurable_snd))
      have hm_sbm : @Measurable (Time → ℝ) ℝ MeasurableSpace.pi _
          (fun f : Time → ℝ => scaledBandM 1 τ f t) := by
        have h1 : (fun f : Time → ℝ => scaledBandM 1 τ f t)
            = fun f => ∫ s in Set.Ioc (0 : ℝ) 1, Real.tanh (valueAfter f (t / τ - s)) := by
          funext f; unfold scaledBandM; rw [one_mul, intervalIntegral.integral_of_le (by norm_num)]
        rw [h1]
        exact hu.stronglyMeasurable.integral_prod_right.measurable
      exact measurableSet_Iio.preimage hm_sbm
    have h1 := congrArg (fun m : Measure (Time → ℝ) => m {f | scaledBandM 1 τ f t < 0})
      stationaryPath_neg_law_eq
    have hm_neg : Measurable (fun y (u : Time) => -stationaryPath 1 1 y u) :=
      measurable_pi_iff.mpr fun u => (measurable_stationaryPath_apply 1 1 u).neg
    rw [Measure.map_apply hm_neg hA, Measure.map_apply (measurable_stationaryPath 1 1) hA] at h1
    have hl : (fun y u => -stationaryPath 1 1 y u) ⁻¹' {f | scaledBandM 1 τ f t < 0}
        = {y | 0 < scaledBand 1 τ (stationaryPath 1 1 y) t} := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hc : Continuous (fun u => -stationaryPath 1 1 y u) :=
        (continuous_stationaryPath 1 1 y).neg
      rw [scaledBandM_eq hτ hc, hS_pos y, neg_lt_zero]
    have hr : (stationaryPath 1 1) ⁻¹' {f | scaledBandM 1 τ f t < 0}
        = {y | scaledBand 1 τ (stationaryPath 1 1 y) t < 0} := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [scaledBandM_eq hτ (continuous_stationaryPath 1 1 y)]
    rw [hl, hr] at h1; exact h1.symm
  have hdisj : Disjoint {y | scaledBand 1 τ (stationaryPath 1 1 y) t < 0}
      {y | 0 < scaledBand 1 τ (stationaryPath 1 1 y) t} :=
    Set.disjoint_left.mpr fun y (h1 : scaledBand 1 τ _ t < 0) (h2 : 0 < scaledBand 1 τ _ t) =>
      by linarith
  have hsum : stationaryLaw 1 1 {y | scaledBand 1 τ (stationaryPath 1 1 y) t < 0}
      + stationaryLaw 1 1 {y | 0 < scaledBand 1 τ (stationaryPath 1 1 y) t} ≤ 1 := by
    rw [← measure_union hdisj (measurableSet_Ioi.preimage hm_sb)]; exact prob_le_one
  rw [← hmeas_eq, ← two_mul] at hsum
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
  exact hsum

private theorem zAbelGo_nonneg {f tail : ℤ → ℤ} {M : ℤ} (ht : ∀ c, 0 ≤ tail c) :
    ∀ cuts, 0 ≤ zAbelGo f tail M cuts
  | [] => le_rfl
  | [c] => by
      simp only [zAbelGo]; unfold zMulHi
      have h1 : 0 ≤ max 0 (M - f c) := le_max_left _ _
      have h2 := ht c
      exact Int.ediv_nonneg (by nlinarith [show (0 : ℤ) < zScale by decide]) (by decide)
  | c :: c' :: cs => by
      simp only [zAbelGo]
      have h1 : 0 ≤ zMulHi (max 0 (f c' - f c)) (tail c) := by
        unfold zMulHi
        have ha : 0 ≤ max 0 (f c' - f c) := le_max_left _ _
        have hb := ht c
        exact Int.ediv_nonneg (by nlinarith [show (0 : ℤ) < zScale by decide]) (by decide)
      exact add_nonneg h1 (zAbelGo_nonneg ht (c' :: cs))

private theorem lintegral_le_zAbelGo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f tail : ℤ → ℤ} {M : ℤ} {h : ℝ → ℝ} (hM : ∀ x, h x ≤ zToR M)
    (hf_nn : ∀ c, 0 ≤ f c) (ht_nn : ∀ c, 0 ≤ tail c) :
    ∀ (cuts : List ℤ), (cuts.Pairwise (· ≤ ·)) →
      (∀ c ∈ cuts, μ (Set.Ioi (zToR c)) ≤ ENNReal.ofReal (zToR (tail c))) →
      (∀ c ∈ cuts, ∀ x ≤ zToR c, h x ≤ zToR (f c)) →
      ∀ c0, cuts.head? = some c0 →
        ∫⁻ x in Set.Ioi (zToR c0), ENNReal.ofReal (h x) ∂μ
          ≤ ENNReal.ofReal (zToR (f c0)) * μ (Set.Ioi (zToR c0))
            + ENNReal.ofReal (zToR (zAbelGo f tail M cuts)) := by
  intro cuts; induction cuts with
  | nil => intro _ _ _ _ hc0; simp at hc0
  | cons c cs ih =>
      intro hpw htail hbd c0 hc0; simp only [List.head?_cons, Option.some.injEq] at hc0; subst hc0
      have hfc_nn : 0 ≤ zToR (f c) := div_nonneg (by exact_mod_cast hf_nn c) zScale_pos_real.le
      cases cs with
      | nil =>
          simp only [zAbelGo]
          have hnn : 0 ≤ zToR (max 0 (M - f c)) :=
            div_nonneg (by exact_mod_cast le_max_left (0 : ℤ) _) zScale_pos_real.le
          have hle : ∀ x ∈ Set.Ioi (zToR c), ENNReal.ofReal (h x)
              ≤ ENNReal.ofReal (zToR (f c)) + ENNReal.ofReal (zToR (max 0 (M - f c))) :=
                  fun x _ => by
            rw [← ENNReal.ofReal_add hfc_nn hnn]
            refine ENNReal.ofReal_le_ofReal ((hM x).trans ?_)
            have h1 : (M : ℝ) ≤ (f c : ℝ) + ((max 0 (M - f c) : ℤ) : ℝ) := by
              have : M ≤ f c + max 0 (M - f c) := by omega
              exact_mod_cast this
            unfold zToR; rw [← add_div]; exact div_le_div_of_nonneg_right h1 zScale_pos_real.le
          have h1 : ∫⁻ x in Set.Ioi (zToR c), ENNReal.ofReal (h x) ∂μ
              ≤ (ENNReal.ofReal (zToR (f c)) + ENNReal.ofReal (zToR (max 0 (M - f c))))
                * μ (Set.Ioi (zToR c)) := by
            calc ∫⁻ x in Set.Ioi (zToR c), ENNReal.ofReal (h x) ∂μ
                ≤ ∫⁻ _ in Set.Ioi (zToR c),
                    (ENNReal.ofReal (zToR (f c)) + ENNReal.ofReal (zToR (max 0 (M - f c)))) ∂μ :=
                  setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ hle)
              _ = _ := by rw [setLIntegral_const]
          rw [add_mul] at h1
          refine h1.trans (add_le_add le_rfl ?_)
          calc ENNReal.ofReal (zToR (max 0 (M - f c))) * μ (Set.Ioi (zToR c))
              ≤ ENNReal.ofReal (zToR (max 0 (M - f c))) * ENNReal.ofReal (zToR (tail c)) := by
                gcongr; exact htail c List.mem_cons_self
            _ = ENNReal.ofReal (zToR (max 0 (M - f c)) * zToR (tail c)) :=
                (ENNReal.ofReal_mul hnn).symm
            _ ≤ ENNReal.ofReal (zToR (zMulHi (max 0 (M - f c)) (tail c))) :=
                ENNReal.ofReal_le_ofReal (zMulHi_ge _ _)
      | cons c' cs' =>
          have hcc' : c ≤ c' := List.rel_of_pairwise_cons hpw List.mem_cons_self
          have hcc'R : zToR c ≤ zToR c' :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcc') zScale_pos_real.le
          have hsplit : Set.Ioi (zToR c) = Set.Ioc (zToR c) (zToR c') ∪ Set.Ioi (zToR c') :=
            (Set.Ioc_union_Ioi_eq_Ioi hcc'R).symm
          have hdisj : Disjoint (Set.Ioc (zToR c) (zToR c')) (Set.Ioi (zToR c')) :=
            Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2
          conv_lhs => rw [hsplit, Measure.restrict_union hdisj measurableSet_Ioi,
            lintegral_add_measure]
          have hmid : ∫⁻ x in Set.Ioc (zToR c) (zToR c'), ENNReal.ofReal (h x) ∂μ
              ≤ ENNReal.ofReal (zToR (f c')) * μ (Set.Ioc (zToR c) (zToR c')) := by
            calc ∫⁻ x in Set.Ioc (zToR c) (zToR c'), ENNReal.ofReal (h x) ∂μ
                ≤ ∫⁻ _ in Set.Ioc (zToR c) (zToR c'), ENNReal.ofReal (zToR (f c')) ∂μ :=
                  setLIntegral_mono_ae measurable_const.aemeasurable
                    (ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal
                      (hbd c' (List.mem_cons_of_mem _ List.mem_cons_self) x hx.2))
              _ = _ := setLIntegral_const _ _
          have hih := ih (List.Pairwise.of_cons hpw)
            (fun a ha => htail a (List.mem_cons_of_mem _ ha))
            (fun a ha => hbd a (List.mem_cons_of_mem _ ha)) c' rfl
          have hmeas_sum : μ (Set.Ioc (zToR c) (zToR c')) + μ (Set.Ioi (zToR c'))
              = μ (Set.Ioi (zToR c)) := by
            rw [← measure_union hdisj measurableSet_Ioi, ← hsplit]
          have hnn : 0 ≤ zToR (max 0 (f c' - f c)) :=
            div_nonneg (by exact_mod_cast le_max_left (0 : ℤ) _) zScale_pos_real.le
          have hfc_le : ENNReal.ofReal (zToR (f c'))
              ≤ ENNReal.ofReal (zToR (f c)) + ENNReal.ofReal (zToR (max 0 (f c' - f c))) := by
            rw [← ENNReal.ofReal_add hfc_nn hnn]; refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (f c' : ℝ) ≤ (f c : ℝ) + ((max 0 (f c' - f c) : ℤ) : ℝ) := by
              have : f c' ≤ f c + max 0 (f c' - f c) := by omega
              exact_mod_cast this
            unfold zToR; rw [← add_div]; exact div_le_div_of_nonneg_right h1 zScale_pos_real.le
          have hstep : ENNReal.ofReal (zToR (max 0 (f c' - f c))) * μ (Set.Ioi (zToR c))
              ≤ ENNReal.ofReal (zToR (zMulHi (max 0 (f c' - f c)) (tail c))) := by
            calc ENNReal.ofReal (zToR (max 0 (f c' - f c))) * μ (Set.Ioi (zToR c))
                ≤ ENNReal.ofReal (zToR (max 0 (f c' - f c))) * ENNReal.ofReal (zToR (tail c)) := by
                  gcongr; exact htail c List.mem_cons_self
              _ = ENNReal.ofReal (zToR (max 0 (f c' - f c)) * zToR (tail c)) :=
                  (ENNReal.ofReal_mul hnn).symm
              _ ≤ ENNReal.ofReal (zToR (zMulHi (max 0 (f c' - f c)) (tail c))) :=
                  ENNReal.ofReal_le_ofReal (zMulHi_ge _ _)
          have hmul_nn : 0 ≤ zToR (zMulHi (max 0 (f c' - f c)) (tail c)) :=
            (mul_nonneg hnn (div_nonneg (by exact_mod_cast ht_nn c) zScale_pos_real.le)).trans
              (zMulHi_ge _ _)
          have hgo_nn : 0 ≤ zToR (zAbelGo f tail M (c' :: cs')) :=
            div_nonneg (by exact_mod_cast zAbelGo_nonneg ht_nn (c' :: cs')) zScale_pos_real.le
          have hadd_z : ENNReal.ofReal (zToR (zMulHi (max 0 (f c' - f c)) (tail c)))
              + ENNReal.ofReal (zToR (zAbelGo f tail M (c' :: cs')))
              = ENNReal.ofReal (zToR (zAbelGo f tail M (c :: c' :: cs'))) := by
            simp only [zAbelGo]
            rw [← ENNReal.ofReal_add hmul_nn hgo_nn]
            congr 1; unfold zToR; push_cast; rw [add_div]
          calc ∫⁻ x in Set.Ioc (zToR c) (zToR c'), ENNReal.ofReal (h x) ∂μ
                + ∫⁻ x in Set.Ioi (zToR c'), ENNReal.ofReal (h x) ∂μ
              ≤ ENNReal.ofReal (zToR (f c')) * μ (Set.Ioc (zToR c) (zToR c'))
                + (ENNReal.ofReal (zToR (f c')) * μ (Set.Ioi (zToR c'))
                  + ENNReal.ofReal (zToR (zAbelGo f tail M (c' :: cs')))) :=
                add_le_add hmid hih
            _ = ENNReal.ofReal (zToR (f c')) * μ (Set.Ioi (zToR c))
                + ENNReal.ofReal (zToR (zAbelGo f tail M (c' :: cs'))) := by
                rw [← add_assoc, ← mul_add, hmeas_sum]
            _ ≤ (ENNReal.ofReal (zToR (f c)) + ENNReal.ofReal (zToR (max 0 (f c' - f c))))
                  * μ (Set.Ioi (zToR c))
                + ENNReal.ofReal (zToR (zAbelGo f tail M (c' :: cs'))) := by gcongr
            _ = ENNReal.ofReal (zToR (f c)) * μ (Set.Ioi (zToR c))
                + (ENNReal.ofReal (zToR (max 0 (f c' - f c))) * μ (Set.Ioi (zToR c))
                  + ENNReal.ofReal (zToR (zAbelGo f tail M (c' :: cs')))) := by
                rw [add_mul, add_assoc]
            _ ≤ ENNReal.ofReal (zToR (f c)) * μ (Set.Ioi (zToR c))
                + ENNReal.ofReal (zToR (zAbelGo f tail M (c :: c' :: cs'))) :=
                add_le_add le_rfl ((add_le_add hstep le_rfl).trans hadd_z.le)

theorem lintegral_gaussian_le_zAbelPos {f : ℤ → ℤ} {cuts : List ℤ} {M : ℤ} {h : ℝ → ℝ}
    (hpw : cuts.Pairwise (· ≤ ·)) (hpos : ∀ c ∈ cuts, 0 ≤ c) (hf_nn : ∀ c, 0 ≤ f c)
    (h0 : ∀ x ≤ 0, h x ≤ zToR (f 0)) (hbd : ∀ c ∈ cuts, ∀ x ≤ zToR c, h x ≤ zToR (f c))
    (hM : ∀ x, h x ≤ zToR M) :
    ∫⁻ x, ENNReal.ofReal (h x) ∂(gaussianReal 0 1) ≤ ENNReal.ofReal (zToR (zAbelPos f cuts M)) := by
  cases cuts with
  | nil =>
      simp only [zAbelPos]
      calc ∫⁻ x, ENNReal.ofReal (h x) ∂(gaussianReal 0 1)
          ≤ ∫⁻ _, ENNReal.ofReal (zToR M) ∂(gaussianReal 0 1) :=
            lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hM x)
        _ = ENNReal.ofReal (zToR M) := by rw [lintegral_const, measure_univ, mul_one]
  | cons c0 cs =>
      simp only [zAbelPos]
      have hc0_nn : 0 ≤ zToR c0 :=
        div_nonneg (by exact_mod_cast hpos c0 List.mem_cons_self) zScale_pos_real.le
      have hsplit : (Set.univ : Set ℝ)
          = Set.Iic 0 ∪ (Set.Ioc 0 (zToR c0) ∪ Set.Ioi (zToR c0)) := by
        ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi,
          true_iff]
        by_cases h1 : x ≤ 0
        · exact Or.inl h1
        · by_cases h2 : x ≤ zToR c0
          · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
          · exact Or.inr (Or.inr (lt_of_not_ge h2))
      have hd1 : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 (zToR c0) ∪ Set.Ioi (zToR c0)) :=
        Set.disjoint_left.mpr fun x (h1 : x ≤ 0) h2 => by
          rcases h2 with ⟨h2, _⟩ | (h2 : zToR c0 < x) <;> linarith
      have hd2 : Disjoint (Set.Ioc (0 : ℝ) (zToR c0)) (Set.Ioi (zToR c0)) :=
        Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2
      rw [← setLIntegral_univ, hsplit,
        Measure.restrict_union hd1 (measurableSet_Ioc.union measurableSet_Ioi),
        Measure.restrict_union hd2 measurableSet_Ioi, lintegral_add_measure, lintegral_add_measure]
      have hL : ∫⁻ x in Set.Iic 0, ENNReal.ofReal (h x) ∂(gaussianReal 0 1)
          ≤ ENNReal.ofReal (zToR (f 0)) * (1 / 2) := by
        calc ∫⁻ x in Set.Iic 0, ENNReal.ofReal (h x) ∂(gaussianReal 0 1)
            ≤ ∫⁻ _ in Set.Iic 0, ENNReal.ofReal (zToR (f 0)) ∂(gaussianReal 0 1) :=
              setLIntegral_mono_ae measurable_const.aemeasurable
                (ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal (h0 x hx))
          _ = ENNReal.ofReal (zToR (f 0)) * (1 / 2) := by
              rw [setLIntegral_const, gaussianReal_Iic_zero]
      have hMid : ∫⁻ x in Set.Ioc 0 (zToR c0), ENNReal.ofReal (h x) ∂(gaussianReal 0 1)
          ≤ ENNReal.ofReal (zToR (f c0)) * gaussianReal 0 1 (Set.Ioc 0 (zToR c0)) := by
        calc ∫⁻ x in Set.Ioc 0 (zToR c0), ENNReal.ofReal (h x) ∂(gaussianReal 0 1)
            ≤ ∫⁻ _ in Set.Ioc 0 (zToR c0), ENNReal.ofReal (zToR (f c0)) ∂(gaussianReal 0 1) :=
              setLIntegral_mono_ae measurable_const.aemeasurable
                (ae_of_all _ fun x hx =>
                  ENNReal.ofReal_le_ofReal (hbd c0 List.mem_cons_self x hx.2))
          _ = _ := setLIntegral_const _ _
      have hR := lintegral_le_zAbelGo (μ := gaussianReal 0 1) hM hf_nn zGtailHi_nonneg
        (c0 :: cs) hpw (fun c _ => gaussianReal_Ioi_le_zGtailHi c) hbd c0 rfl
      have hmeas_half : gaussianReal 0 1 (Set.Ioc 0 (zToR c0))
          + gaussianReal 0 1 (Set.Ioi (zToR c0)) = 1 / 2 := by
        rw [← measure_union hd2 measurableSet_Ioi, Set.Ioc_union_Ioi_eq_Ioi hc0_nn,
          gaussianReal_Ioi_zero]
      have hhead : ENNReal.ofReal (zToR (f 0)) * (1 / 2)
            + ENNReal.ofReal (zToR (f c0)) * (1 / 2)
          ≤ ENNReal.ofReal (zToR ((f 0 + f c0 + 1) / 2)) := by
        have hf0 : 0 ≤ zToR (f 0) := div_nonneg (by exact_mod_cast hf_nn 0) zScale_pos_real.le
        have hfc : 0 ≤ zToR (f c0) := div_nonneg (by exact_mod_cast hf_nn c0) zScale_pos_real.le
        rw [← add_mul, ← ennreal_ofReal_half, ← ENNReal.ofReal_add hf0 hfc,
          ← ENNReal.ofReal_mul (add_nonneg hf0 hfc)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ((f 0 + f c0 : ℤ) : ℝ) / 2 ≤ (((f 0 + f c0 + 1) / 2 : ℤ) : ℝ) := by
          have : f 0 + f c0 ≤ 2 * ((f 0 + f c0 + 1) / 2) := by omega
          have : ((f 0 + f c0 : ℤ) : ℝ) ≤ 2 * (((f 0 + f c0 + 1) / 2 : ℤ) : ℝ) := by
            exact_mod_cast this
          linarith
        unfold zToR; push_cast at h1 ⊢
        have hlhs : ((f 0 : ℝ) / (zScale : ℝ) + (f c0 : ℝ) / (zScale : ℝ)) * (1 / 2)
            = ((f 0 : ℝ) + (f c0 : ℝ)) / 2 / (zScale : ℝ) := by ring
        rw [hlhs]; exact div_le_div_of_nonneg_right h1 zScale_pos_real.le
      have hnn1 : 0 ≤ zToR ((f 0 + f c0 + 1) / 2) :=
        div_nonneg (by exact_mod_cast (by have := hf_nn 0; have := hf_nn c0; omega :
          (0 : ℤ) ≤ (f 0 + f c0 + 1) / 2)) zScale_pos_real.le
      have hnn2 : 0 ≤ zToR (zAbelGo f zGtailHi M (c0 :: cs)) :=
        div_nonneg (by exact_mod_cast zAbelGo_nonneg zGtailHi_nonneg (c0 :: cs)) zScale_pos_real.le
      calc ∫⁻ x in Set.Iic 0, ENNReal.ofReal (h x) ∂(gaussianReal 0 1)
            + (∫⁻ x in Set.Ioc 0 (zToR c0), ENNReal.ofReal (h x) ∂(gaussianReal 0 1)
              + ∫⁻ x in Set.Ioi (zToR c0), ENNReal.ofReal (h x) ∂(gaussianReal 0 1))
          ≤ ENNReal.ofReal (zToR (f 0)) * (1 / 2)
            + (ENNReal.ofReal (zToR (f c0)) * gaussianReal 0 1 (Set.Ioc 0 (zToR c0))
              + (ENNReal.ofReal (zToR (f c0)) * gaussianReal 0 1 (Set.Ioi (zToR c0))
                + ENNReal.ofReal (zToR (zAbelGo f zGtailHi M (c0 :: cs))))) :=
            add_le_add hL (add_le_add hMid hR)
        _ = (ENNReal.ofReal (zToR (f 0)) * (1 / 2) + ENNReal.ofReal (zToR (f c0)) * (1 / 2))
            + ENNReal.ofReal (zToR (zAbelGo f zGtailHi M (c0 :: cs))) := by
            rw [← add_assoc (ENNReal.ofReal (zToR (f c0)) * _), ← mul_add, hmeas_half, ← add_assoc]
        _ ≤ ENNReal.ofReal (zToR ((f 0 + f c0 + 1) / 2))
            + ENNReal.ofReal (zToR (zAbelGo f zGtailHi M (c0 :: cs))) :=
            add_le_add hhead le_rfl
        _ = ENNReal.ofReal (zToR ((f 0 + f c0 + 1) / 2 + zAbelGo f zGtailHi M (c0 :: cs))) := by
            rw [← ENNReal.ofReal_add hnn1 hnn2]; congr 1; unfold zToR; push_cast; rw [add_div]

theorem lintegral_max2_le_zAbelMax2 {f : ℤ → ℤ} {cuts : List ℤ} {M : ℤ} {h : ℝ → ℝ}
    (hmh : Measurable h) (hpw : cuts.Pairwise (· ≤ ·)) (hpos : ∀ c ∈ cuts, 0 ≤ c)
    (hf_nn : ∀ c, 0 ≤ f c) (h0 : ∀ x ≤ 0, h x ≤ zToR (f 0))
    (hbd : ∀ c ∈ cuts, ∀ x ≤ zToR c, h x ≤ zToR (f c)) (hM : ∀ x, h x ≤ zToR M) :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (h (max q.1 q.2)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      ≤ ENNReal.ofReal (zToR (zAbelMax2 f cuts M)) := by
  set P2 := (gaussianReal 0 1).prod (gaussianReal 0 1)
  set μ := P2.map (fun q : ℝ × ℝ => max q.1 q.2)
  have hm_max : Measurable (fun q : ℝ × ℝ => max q.1 q.2) := measurable_fst.max measurable_snd
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm_max.aemeasurable).mpr inferInstance
  have hmap : ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (h (max q.1 q.2)) ∂P2
      = ∫⁻ x, ENNReal.ofReal (h x) ∂μ :=
    (lintegral_map (ENNReal.measurable_ofReal.comp hmh) hm_max).symm
  rw [hmap]
  cases cuts with
  | nil =>
      simp only [zAbelMax2]
      calc ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ∫⁻ _, ENNReal.ofReal (zToR M) ∂μ :=
            lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hM x)
        _ = ENNReal.ofReal (zToR M) := by rw [lintegral_const, measure_univ, mul_one]
  | cons c0 cs =>
      simp only [zAbelMax2]
      have hIic0 : μ (Set.Iic 0) = 1 / 4 := by
        rw [Measure.map_apply hm_max measurableSet_Iic]
        have hpre : (fun q : ℝ × ℝ => max q.1 q.2) ⁻¹' Set.Iic 0 = Set.Iic 0 ×ˢ Set.Iic 0 := by
          ext ⟨a, b⟩; simp [max_le_iff]
        rw [hpre, Measure.prod_prod, gaussianReal_Iic_zero, one_div, one_div,
          ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          show (2 : ℝ≥0∞) * 2 = 4 by norm_num, ← one_div]
      have hIoi0 : μ (Set.Ioi 0) = 3 / 4 := by
        have hcompl : Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ := by ext x; simp
        rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic, hIic0]
        have h1 : (1 : ℝ≥0∞) = 3 / 4 + 1 / 4 := by
          rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
            ENNReal.div_self (by norm_num) (by norm_num)]
        conv_lhs => rw [show (1 : ℝ≥0∞) - 1 / 4 = (3 / 4 + 1 / 4) - 1 / 4 by rw [← h1]]
        exact ENNReal.add_sub_cancel_right (ENNReal.div_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
          (by norm_num : (4 : ℝ≥0∞) ≠ 0))
      have htail_nn : ∀ c, 0 ≤ min (3 * zScale / 4) (2 * zGtailHi c) := fun c =>
        le_min (by decide) (mul_nonneg (by norm_num) (zGtailHi_nonneg c))
      have htail : ∀ c ∈ (c0 :: cs), μ (Set.Ioi (zToR c))
          ≤ ENNReal.ofReal (zToR (min (3 * zScale / 4) (2 * zGtailHi c))) := fun c hc => by
        have h1 : μ (Set.Ioi (zToR c)) ≤ ENNReal.ofReal (zToR (2 * zGtailHi c)) := by
          rw [Measure.map_apply hm_max measurableSet_Ioi]
          have hsub : (fun q : ℝ × ℝ => max q.1 q.2) ⁻¹' Set.Ioi (zToR c)
              ⊆ (Set.Ioi (zToR c) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Ioi (zToR c)) :=
                  fun ⟨a, b⟩ h => by
            simp only [Set.mem_preimage, Set.mem_Ioi, lt_max_iff] at h
            rcases h with h | h
            · exact Or.inl ⟨h, trivial⟩
            · exact Or.inr ⟨trivial, h⟩
          have hgn : 0 ≤ zToR (zGtailHi c) :=
            div_nonneg (by exact_mod_cast zGtailHi_nonneg c) zScale_pos_real.le
          calc P2 ((fun q : ℝ × ℝ => max q.1 q.2) ⁻¹' Set.Ioi (zToR c))
              ≤ P2 (Set.Ioi (zToR c) ×ˢ Set.univ) + P2 (Set.univ ×ˢ Set.Ioi (zToR c)) :=
                (measure_mono hsub).trans (measure_union_le _ _)
            _ = gaussianReal 0 1 (Set.Ioi (zToR c)) + gaussianReal 0 1 (Set.Ioi (zToR c)) := by
                rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
            _ ≤ ENNReal.ofReal (zToR (zGtailHi c)) + ENNReal.ofReal (zToR (zGtailHi c)) :=
                add_le_add (gaussianReal_Ioi_le_zGtailHi c) (gaussianReal_Ioi_le_zGtailHi c)
            _ = ENNReal.ofReal (zToR (2 * zGtailHi c)) := by
                rw [← ENNReal.ofReal_add hgn hgn]; congr 1; unfold zToR; push_cast; ring
        have h2 : μ (Set.Ioi (zToR c)) ≤ ENNReal.ofReal (zToR (3 * zScale / 4)) := by
          have hsub : Set.Ioi (zToR c) ⊆ Set.Ioi (0 : ℝ) :=
            Set.Ioi_subset_Ioi (div_nonneg (by exact_mod_cast hpos c hc) zScale_pos_real.le)
          calc μ (Set.Ioi (zToR c)) ≤ μ (Set.Ioi 0) := measure_mono hsub
            _ = 3 / 4 := hIoi0
            _ = ENNReal.ofReal (zToR (3 * zScale / 4)) := by
                rw [show zToR (3 * zScale / 4) = (3 : ℝ) / 4 by unfold zToR zScale; norm_num,
                  ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat,
                    ENNReal.ofReal_ofNat]
        rcases le_total (3 * zScale / 4) (2 * zGtailHi c) with hm | hm
        · rwa [min_eq_left hm]
        · rwa [min_eq_right hm]
      have hc0_nn : 0 ≤ zToR c0 :=
        div_nonneg (by exact_mod_cast hpos c0 List.mem_cons_self) zScale_pos_real.le
      have hsplit : (Set.univ : Set ℝ)
          = Set.Iic 0 ∪ (Set.Ioc 0 (zToR c0) ∪ Set.Ioi (zToR c0)) := by
        ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi,
          true_iff]
        by_cases h1 : x ≤ 0
        · exact Or.inl h1
        · by_cases h2 : x ≤ zToR c0
          · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
          · exact Or.inr (Or.inr (lt_of_not_ge h2))
      have hd1 : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 (zToR c0) ∪ Set.Ioi (zToR c0)) :=
        Set.disjoint_left.mpr fun x (h1 : x ≤ 0) h2 => by
          rcases h2 with ⟨h2, _⟩ | (h2 : zToR c0 < x) <;> linarith
      have hd2 : Disjoint (Set.Ioc (0 : ℝ) (zToR c0)) (Set.Ioi (zToR c0)) :=
        Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2
      rw [← setLIntegral_univ, hsplit,
        Measure.restrict_union hd1 (measurableSet_Ioc.union measurableSet_Ioi),
        Measure.restrict_union hd2 measurableSet_Ioi, lintegral_add_measure, lintegral_add_measure]
      have hL : ∫⁻ x in Set.Iic 0, ENNReal.ofReal (h x) ∂μ
          ≤ ENNReal.ofReal (zToR (f 0)) * (1 / 4) := by
        calc ∫⁻ x in Set.Iic 0, ENNReal.ofReal (h x) ∂μ
            ≤ ∫⁻ _ in Set.Iic 0, ENNReal.ofReal (zToR (f 0)) ∂μ :=
              setLIntegral_mono_ae measurable_const.aemeasurable
                (ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal (h0 x hx))
          _ = ENNReal.ofReal (zToR (f 0)) * (1 / 4) := by rw [setLIntegral_const, hIic0]
      have hMid : ∫⁻ x in Set.Ioc 0 (zToR c0), ENNReal.ofReal (h x) ∂μ
          ≤ ENNReal.ofReal (zToR (f c0)) * μ (Set.Ioc 0 (zToR c0)) := by
        calc ∫⁻ x in Set.Ioc 0 (zToR c0), ENNReal.ofReal (h x) ∂μ
            ≤ ∫⁻ _ in Set.Ioc 0 (zToR c0), ENNReal.ofReal (zToR (f c0)) ∂μ :=
              setLIntegral_mono_ae measurable_const.aemeasurable
                (ae_of_all _ fun x hx =>
                  ENNReal.ofReal_le_ofReal (hbd c0 List.mem_cons_self x hx.2))
          _ = _ := setLIntegral_const _ _
      have hR := lintegral_le_zAbelGo (μ := μ) hM hf_nn htail_nn (c0 :: cs) hpw htail hbd c0 rfl
      have hmeas_34 : μ (Set.Ioc 0 (zToR c0)) + μ (Set.Ioi (zToR c0)) = 3 / 4 := by
        rw [← measure_union hd2 measurableSet_Ioi, Set.Ioc_union_Ioi_eq_Ioi hc0_nn, hIoi0]
      have hhead : ENNReal.ofReal (zToR (f 0)) * (1 / 4)
            + ENNReal.ofReal (zToR (f c0)) * (3 / 4)
          ≤ ENNReal.ofReal (zToR ((f 0 + 3 * f c0 + 3) / 4)) := by
        have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
        have hf0 : 0 ≤ zToR (f 0) := div_nonneg (by exact_mod_cast hf_nn 0) zScale_pos_real.le
        have hfc : 0 ≤ zToR (f c0) := div_nonneg (by exact_mod_cast hf_nn c0) zScale_pos_real.le
        rw [← ennreal_ofReal_quarter, h34, ← ENNReal.ofReal_mul hf0, ← ENNReal.ofReal_mul hfc,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ((f 0 + 3 * f c0 : ℤ) : ℝ) / 4 ≤ (((f 0 + 3 * f c0 + 3) / 4 : ℤ) : ℝ) := by
          have : f 0 + 3 * f c0 ≤ 4 * ((f 0 + 3 * f c0 + 3) / 4) := by omega
          have : ((f 0 + 3 * f c0 : ℤ) : ℝ) ≤ 4 * (((f 0 + 3 * f c0 + 3) / 4 : ℤ) : ℝ) := by
            exact_mod_cast this
          linarith
        unfold zToR; push_cast at h1 ⊢
        have hlhs : (f 0 : ℝ) / (zScale : ℝ) * (1 / 4) + (f c0 : ℝ) / (zScale : ℝ) * (3 / 4)
            = ((f 0 : ℝ) + 3 * (f c0 : ℝ)) / 4 / (zScale : ℝ) := by ring
        rw [hlhs]; exact div_le_div_of_nonneg_right h1 zScale_pos_real.le
      have hnn1 : 0 ≤ zToR ((f 0 + 3 * f c0 + 3) / 4) :=
        div_nonneg (by exact_mod_cast (by have := hf_nn 0; have := hf_nn c0; omega :
          (0 : ℤ) ≤ (f 0 + 3 * f c0 + 3) / 4)) zScale_pos_real.le
      have hnn2 : 0 ≤ zToR (zAbelGo f (fun c => min (3 * zScale / 4) (2 * zGtailHi c))
          M (c0 :: cs)) :=
        div_nonneg (by exact_mod_cast zAbelGo_nonneg htail_nn (c0 :: cs)) zScale_pos_real.le
      calc ∫⁻ x in Set.Iic 0, ENNReal.ofReal (h x) ∂μ
            + (∫⁻ x in Set.Ioc 0 (zToR c0), ENNReal.ofReal (h x) ∂μ
              + ∫⁻ x in Set.Ioi (zToR c0), ENNReal.ofReal (h x) ∂μ)
          ≤ ENNReal.ofReal (zToR (f 0)) * (1 / 4)
            + (ENNReal.ofReal (zToR (f c0)) * μ (Set.Ioc 0 (zToR c0))
              + (ENNReal.ofReal (zToR (f c0)) * μ (Set.Ioi (zToR c0))
                + ENNReal.ofReal (zToR (zAbelGo f
                    (fun c => min (3 * zScale / 4) (2 * zGtailHi c)) M (c0 :: cs))))) :=
            add_le_add hL (add_le_add hMid hR)
        _ = (ENNReal.ofReal (zToR (f 0)) * (1 / 4) + ENNReal.ofReal (zToR (f c0)) * (3 / 4))
            + ENNReal.ofReal (zToR (zAbelGo f
                (fun c => min (3 * zScale / 4) (2 * zGtailHi c)) M (c0 :: cs))) := by
            rw [← add_assoc (ENNReal.ofReal (zToR (f c0)) * _), ← mul_add, hmeas_34, ← add_assoc]
        _ ≤ ENNReal.ofReal (zToR ((f 0 + 3 * f c0 + 3) / 4))
            + ENNReal.ofReal (zToR (zAbelGo f
                (fun c => min (3 * zScale / 4) (2 * zGtailHi c)) M (c0 :: cs))) :=
            add_le_add hhead le_rfl
        _ = ENNReal.ofReal (zToR ((f 0 + 3 * f c0 + 3) / 4
              + zAbelGo f (fun c => min (3 * zScale / 4) (2 * zGtailHi c)) M (c0 :: cs))) := by
            rw [← ENNReal.ofReal_add hnn1 hnn2]; congr 1; unfold zToR; push_cast; rw [add_div]

theorem zAbelPos_nonneg {f : ℤ → ℤ} {cuts : List ℤ} {M : ℤ}
    (hf : ∀ c, 0 ≤ f c) (hM : 0 ≤ M) : 0 ≤ zAbelPos f cuts M := by
  cases cuts with
  | nil => exact hM
  | cons c0 cs =>
      simp only [zAbelPos]
      have h1 : 0 ≤ (f 0 + f c0 + 1) / 2 := by have := hf 0; have := hf c0; omega
      exact add_nonneg h1 (zAbelGo_nonneg zGtailHi_nonneg (c0 :: cs))

theorem lp_sigmoid_mono {a b : ℝ} (hab : a ≤ b) : sigmoid a ≤ sigmoid b := by
  unfold sigmoid
  exact inv_anti₀ (by positivity) (add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg hab)) 1)

theorem lintegral_evalVolZ {h : ℝ → ℝ} {hZ : ℤ → ℤ}
    (hm : Monotone h) (hhZ_nn : ∀ v, 0 ≤ hZ v)
    (hbd : ∀ v : ℤ, zScale ≤ v → v ≤ eHiZ → h (zToR v) ≤ zToR (hZ v)) :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + q.1 / 2) * Real.tanh q.2)))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      ≤ ENNReal.ofReal (zToR (evalVolZ hZ)) := by
  have h1 : ∀ g y : ℝ, ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + g / 2) * Real.tanh y)))
      ≤ (Set.Iic (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (zToR (hZ zScale))) y
        + (Set.Ioi (0 : ℝ)).indicator
            (fun _ => ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + g / 2))))) y := by
    intro g y
    by_cases hy : y ≤ 0
    · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (not_lt.mpr hy), add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hty : Real.tanh y ≤ 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.cosh_pos y).le
        rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show y ≤ -y by linarith)]
      have hex : Real.exp (sigmoid (-1 / 2 + g / 2) * Real.tanh y) ≤ zToR zScale := by
        rw [show zToR zScale = 1 by unfold zToR; exact div_self zScale_pos_real.ne']
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sigmoid_pos _).le hty)
      exact (hm hex).trans (hbd zScale le_rfl (by decide +kernel))
    · have hy' : 0 < y := lt_of_not_ge hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hy', zero_add]
      refine ENNReal.ofReal_le_ofReal (hm (Real.exp_le_exp.mpr ?_))
      have hty : Real.tanh y ≤ 1 := (Real.tanh_lt_one y).le
      nlinarith [sigmoid_pos (-1 / 2 + g / 2)]
  have hmeas_rhs : Measurable fun q : ℝ × ℝ =>
      (Set.Iic (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (zToR (hZ zScale))) q.2
      + (Set.Ioi (0 : ℝ)).indicator
          (fun _ => ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + q.1 / 2))))) q.2 := by
    refine ((measurable_const.indicator measurableSet_Iic).comp measurable_snd).add ?_
    have hhm : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + q.1 / 2)))) :=
      ENNReal.measurable_ofReal.comp (hm.measurable.comp
        (Real.continuous_exp.measurable.comp
          (continuous_sigmoid.measurable.comp (by fun_prop))))
    exact hhm.indicator (measurableSet_Ioi.preimage measurable_snd)
  have hlhs : ∫⁻ q : ℝ × ℝ,
        ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + q.1 / 2) * Real.tanh q.2)))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      ≤ ENNReal.ofReal (zToR (hZ zScale)) * (1 / 2)
        + (∫⁻ g, ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + g / 2)))) ∂(gaussianReal 0 1))
          * (1 / 2) := by
    calc ∫⁻ q : ℝ × ℝ,
            ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + q.1 / 2) * Real.tanh q.2)))
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
        ≤ ∫⁻ q : ℝ × ℝ,
          ((Set.Iic (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (zToR (hZ zScale))) q.2
            + (Set.Ioi (0 : ℝ)).indicator
                (fun _ => ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + q.1 / 2))))) q.2)
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
          lintegral_mono fun q => h1 q.1 q.2
      _ = ∫⁻ g, ∫⁻ y, ((Set.Iic (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (zToR (hZ zScale))) y
            + (Set.Ioi (0 : ℝ)).indicator
                (fun _ => ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + g / 2))))) y)
            ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) :=
          MeasureTheory.lintegral_prod _ hmeas_rhs.aemeasurable
      _ = ∫⁻ g, (ENNReal.ofReal (zToR (hZ zScale)) * (1 / 2)
            + ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + g / 2)))) * (1 / 2))
            ∂(gaussianReal 0 1) := by
          refine lintegral_congr fun g => ?_
          rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic),
            lintegral_indicator_const measurableSet_Iic,
            lintegral_indicator_const measurableSet_Ioi,
            gaussianReal_Iic_zero, gaussianReal_Ioi_zero]
      _ = _ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_mul_const' _ _ (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  have hcuts_ok : ∀ c ∈ (0 :: cutsG1Z), c % 2 = 0
      ∧ zSigmoidHi (-(zScale / 2) + c / 2) ≤ 16 * zScale
      ∧ zScale ≤ zExpHi (zSigmoidHi (-(zScale / 2) + c / 2))
      ∧ zExpHi (zSigmoidHi (-(zScale / 2) + c / 2)) ≤ eHiZ := by decide +kernel
  have hpt : ∀ c ∈ (0 :: cutsG1Z), ∀ x ≤ zToR c,
      h (Real.exp (sigmoid (-1 / 2 + x / 2)))
        ≤ zToR (hZ (zExpHi (zSigmoidHi (-(zScale / 2) + c / 2)))) := fun c hc x hx => by
    obtain ⟨hev, h16, hlo, hhi⟩ := hcuts_ok c hc
    have harg : -1 / 2 + x / 2 ≤ zToR (-(zScale / 2) + c / 2) := by
      have hc2 : (c : ℝ) / 2 = ((c / 2 : ℤ) : ℝ) := by
        have : 2 * (c / 2) = c := by omega
        have : 2 * ((c / 2 : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast this
        linarith
      unfold zToR at hx ⊢; push_cast
      rw [show (-(zScale / 2 : ℤ) : ℝ) = -(zScale : ℝ) / 2 by unfold zScale; norm_num,
        add_div, ← hc2]
      have hsc : -(zScale : ℝ) / 2 / (zScale : ℝ) = -1 / 2 := by
        field_simp [zScale_pos_real.ne']
      rw [hsc, div_div, mul_comm (2 : ℝ), ← div_div]; linarith
    have hs1 := (lp_sigmoid_mono harg).trans (zSigmoidHi_ge _)
    have he1 := (Real.exp_le_exp.mpr hs1).trans (zExpHi_ge h16)
    exact (hm he1).trans (hbd _ hlo hhi)
  set A := zAbelPos (fun g => hZ (zExpHi (zSigmoidHi (-(zScale / 2) + g / 2)))) cutsG1Z (hZ eHiZ)
  have habel : ∫⁻ g, ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + g / 2)))) ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal (zToR A) := by
    refine lintegral_gaussian_le_zAbelPos (by decide +kernel) (by decide +kernel)
      (fun g => hhZ_nn _) (fun x hx => hpt 0 List.mem_cons_self x
        (by rwa [show zToR 0 = 0 by unfold zToR; simp]))
      (fun c hc => hpt c (List.mem_cons_of_mem _ hc)) (fun g => ?_)
    have he : Real.exp (sigmoid (-1 / 2 + g / 2)) ≤ zToR eHiZ :=
      (Real.exp_le_exp.mpr (sigmoid_lt_one _).le).trans (by
        have := zExpHi_ge (x := zScale) (by decide)
        rwa [show zToR zScale = 1 by unfold zToR; exact div_self zScale_pos_real.ne'] at this)
    exact (hm he).trans (hbd eHiZ (by decide +kernel) le_rfl)
  have hstep : ENNReal.ofReal (zToR (hZ zScale)) * (1 / 2)
        + (∫⁻ g, ENNReal.ofReal (h (Real.exp (sigmoid (-1 / 2 + g / 2)))) ∂(gaussianReal 0 1))
          * (1 / 2)
      ≤ (ENNReal.ofReal (zToR (hZ zScale)) + ENNReal.ofReal (zToR A)) * (1 / 2) := by
    rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right habel zero_le)
  refine (hlhs.trans hstep).trans ?_
  have hnn1 : 0 ≤ zToR (hZ zScale) :=
    div_nonneg (by exact_mod_cast hhZ_nn zScale) zScale_pos_real.le
  have hA_nn : 0 ≤ zToR A := by
    have h0 : 0 ≤ A := zAbelPos_nonneg (fun g => hhZ_nn _) (hhZ_nn eHiZ)
    exact div_nonneg (by exact_mod_cast h0) zScale_pos_real.le
  rw [← ennreal_ofReal_half, ← ENNReal.ofReal_add hnn1 hA_nn,
    ← ENNReal.ofReal_mul (add_nonneg hnn1 hA_nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold evalVolZ; dsimp only [A]
  have h1' : ((hZ zScale + A : ℤ) : ℝ) / 2 ≤ (((hZ zScale + A + 1) / 2 : ℤ) : ℝ) := by
    have : hZ zScale + A ≤ 2 * ((hZ zScale + A + 1) / 2) := by omega
    have : ((hZ zScale + A : ℤ) : ℝ) ≤ 2 * (((hZ zScale + A + 1) / 2 : ℤ) : ℝ) := by
      exact_mod_cast this
    linarith
  unfold zToR; push_cast at h1' ⊢
  have hlhs' : ((hZ zScale : ℝ) / (zScale : ℝ) + (A : ℝ) / (zScale : ℝ)) * (1 / 2)
      = ((hZ zScale : ℝ) + (A : ℝ)) / 2 / (zScale : ℝ) := by ring
  rw [hlhs']; exact div_le_div_of_nonneg_right h1' zScale_pos_real.le

end ProbHelpers
section CoordSplitHelpers

open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous sumLaw
  hasLaw_pausedPath_sub pauseLaw_ge_dirac backlogM measurable_backlogM backlogM_eq)

abbrev HyperSub (H : Type) (R : ℕ) (P : HyperCoord H R → Bool) (b : Bool) :=
  (c : {c : HyperCoord H R // P c = b}) → c.1.Val

abbrev DynSub (H : Type) (R : ℕ) (Q : DynCoord H R → Bool) (b : Bool) :=
  (c : {c : DynCoord H R // Q c = b}) → c.1.Val

def hyperSubMeasure (P : HyperCoord H R → Bool) (b : Bool) : Measure (HyperSub H R P b) :=
  Measure.infinitePi fun c => hyperCoordLaw c.1

def dynSubMeasure (Q : DynCoord H R → Bool) (b : Bool) : Measure (DynSub H R Q b) :=
  Measure.infinitePi fun c => dynCoordLaw c.1

instance (P : HyperCoord H R → Bool) (b : Bool) :
    IsProbabilityMeasure (hyperSubMeasure P b) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

instance (Q : DynCoord H R → Bool) (b : Bool) :
    IsProbabilityMeasure (dynSubMeasure Q b) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

def unifiedSubMeasure (P : HyperCoord H R → Bool) (Q : DynCoord H R → Bool) (b : Bool) :
    Measure (HyperSub H R P b × DynSub H R Q b) :=
  (hyperSubMeasure P b).prod (dynSubMeasure Q b)

instance (P : HyperCoord H R → Bool) (Q : DynCoord H R → Bool) (b : Bool) :
    IsProbabilityMeasure (unifiedSubMeasure P Q b) :=
  inferInstanceAs (IsProbabilityMeasure ((hyperSubMeasure P b).prod (dynSubMeasure Q b)))

def mergeUnified (P : HyperCoord H R → Bool) (Q : DynCoord H R → Bool)
    (q : (HyperSub H R P true × DynSub H R Q true)
      × (HyperSub H R P false × DynSub H R Q false)) : UnifiedSpace H R :=
  (mergePi P (q.1.1, q.2.1), mergePi Q (q.1.2, q.2.2))

private theorem measurable_mergePi' {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ι → Bool) : Measurable (mergePi (α := α) P) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : P i = true
  · simp only [mergePi, h, dite_true]
    exact (measurable_pi_apply (⟨i, h⟩ : {i // P i = true})).comp measurable_fst
  · simp only [mergePi, h]
    exact (measurable_pi_apply (⟨i, Bool.eq_false_iff.mpr h⟩ : {i // P i = false})).comp
      measurable_snd

private theorem measurable_splitPi' {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P : ι → Bool) : Measurable (splitPi (α := α) P) :=
  (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1).prodMk
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1)

private theorem mp_infinitePi_merge {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (P : ι → Bool) :
    MeasurePreserving (mergePi (α := α) P)
      ((Measure.infinitePi fun i : {i // P i = true} => μ i.1).prod
        (Measure.infinitePi fun i : {i // P i = false} => μ i.1))
      (Measure.infinitePi μ) := by
  have hrest : ∀ S : Set ι, (Measure.infinitePi μ).map (fun f (i : S) => f i.1)
      = Measure.infinitePi fun i : S => μ i.1 := fun S => by
    have hm : Measurable fun (f : (i : ι) → α i) (i : S) => f i.1 :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    classical
    let t' : (i : ι) → Set (α i) := fun i => if h : i ∈ S then t ⟨i, h⟩ else Set.univ
    have hpre : (fun f (i : S) => f i.1) ⁻¹' Set.pi (↑s) t
        = Set.pi (↑(s.map ⟨Subtype.val, Subtype.val_injective⟩)) t' := by
      ext f; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hf i ⟨j, hj, hji⟩ => by subst hji; simpa [t', j.2] using hf j hj,
        fun hf j hj => by simpa [t', j.2] using hf j.1 ⟨j, hj, rfl⟩⟩
    rw [hpre, Measure.infinitePi_pi _ fun i hi => by
      rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩; simpa [t', j.2] using ht j, Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ => by simp [t', j.2]
  have hsplit : (Measure.infinitePi μ).map (splitPi (α := α) P)
      = (Measure.infinitePi fun i : {i // P i = true} => μ i.1).prod
          (Measure.infinitePi fun i : {i // P i = false} => μ i.1) := by
    have hdisj : Disjoint {i : ι | P i = true} {i : ι | P i = false} :=
      Set.disjoint_left.mpr fun i (h1 : P i = true) (h2 : P i = false) => by
        rw [h1] at h2; exact Bool.false_ne_true h2.symm
    have hind := iIndepFun.indepFun_set₀ hdisj
      (iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id))
      fun i => (measurable_pi_apply i).aemeasurable
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1).aemeasurable
      (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1).aemeasurable).mp hind
    dsimp only [id] at hprod
    rwa [hrest _, hrest _] at hprod
  refine ⟨measurable_mergePi' P, ?_⟩
  rw [← hsplit, Measure.map_map (measurable_mergePi' P) (measurable_splitPi' P)]
  have hid : mergePi (α := α) P ∘ splitPi (α := α) P = id := by
    funext f i; change (if h : P i = true then f i else f i) = f i; split_ifs <;> rfl
  rw [hid, Measure.map_id]

private theorem mp_mergeUnified (P : HyperCoord H R → Bool) (Q : DynCoord H R → Bool) :
    MeasurePreserving (mergeUnified P Q)
      ((unifiedSubMeasure P Q true).prod (unifiedSubMeasure P Q false))
      (unifiedMeasure (H := H) (R := R)) := by
  let e : (HyperSub H R P true × DynSub H R Q true)
        × (HyperSub H R P false × DynSub H R Q false)
      → (HyperSub H R P true × HyperSub H R P false)
        × (DynSub H R Q true × DynSub H R Q false) :=
    fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hm_e : Measurable e :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hmp_e : MeasurePreserving e
      ((unifiedSubMeasure P Q true).prod (unifiedSubMeasure P Q false))
      (((hyperSubMeasure P true).prod (hyperSubMeasure P false)).prod
        ((dynSubMeasure Q true).prod (dynSubMeasure Q false))) := by
    refine ⟨hm_e, ?_⟩
    have : IsProbabilityMeasure
        (((unifiedSubMeasure P Q true).prod (unifiedSubMeasure P Q false)).map e) :=
      ⟨by rw [Measure.map_apply hm_e MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    symm; refine Measure.prod_eq fun A B hA hB => ?_
    rw [Measure.map_apply hm_e (hA.prod hB)]
    rw [Measure.prod_apply (μ := unifiedSubMeasure P Q true) (ν := unifiedSubMeasure P Q false)
      (hm_e (hA.prod hB))]
    have h1 : ∀ a : HyperSub H R P true × DynSub H R Q true,
        unifiedSubMeasure P Q false (Prod.mk a ⁻¹' (e ⁻¹' (A ×ˢ B)))
        = hyperSubMeasure P false (Prod.mk a.1 ⁻¹' A)
          * dynSubMeasure Q false (Prod.mk a.2 ⁻¹' B) := fun a => by
      have hset : Prod.mk a ⁻¹' (e ⁻¹' (A ×ˢ B))
          = (Prod.mk a.1 ⁻¹' A) ×ˢ (Prod.mk a.2 ⁻¹' B) := rfl
      unfold unifiedSubMeasure; rw [hset, Measure.prod_prod]
    simp_rw [h1]
    unfold unifiedSubMeasure
    have hmA : Measurable fun a : HyperSub H R P true =>
        hyperSubMeasure P false (Prod.mk a ⁻¹' A) := by
      have : (fun a => hyperSubMeasure P false (Prod.mk a ⁻¹' A))
          = fun a => ∫⁻ b, A.indicator (fun _ => (1 : ℝ≥0∞)) (a, b) ∂hyperSubMeasure P false :=
        funext fun a => by
          have hma : MeasurableSet (Prod.mk a ⁻¹' A) := (measurable_const.prodMk measurable_id) hA
          rw [show (fun b => A.indicator (fun _ => (1 : ℝ≥0∞)) (a, b))
            = (Prod.mk a ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) by
              funext b; by_cases hb : (a, b) ∈ A <;> simp [hb],
            lintegral_indicator_const hma, one_mul]
      rw [this]; exact (measurable_const.indicator hA).lintegral_prod_right'
    have hmB : Measurable fun a : DynSub H R Q true => dynSubMeasure Q false (Prod.mk a ⁻¹' B) := by
      have : (fun a => dynSubMeasure Q false (Prod.mk a ⁻¹' B))
          = fun a => ∫⁻ b, B.indicator (fun _ => (1 : ℝ≥0∞)) (a, b) ∂dynSubMeasure Q false :=
        funext fun a => by
          have hmb : MeasurableSet (Prod.mk a ⁻¹' B) := (measurable_const.prodMk measurable_id) hB
          rw [show (fun b => B.indicator (fun _ => (1 : ℝ≥0∞)) (a, b))
            = (Prod.mk a ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) by
              funext b; by_cases hb : (a, b) ∈ B <;> simp [hb],
            lintegral_indicator_const hmb, one_mul]
      rw [this]; exact (measurable_const.indicator hB).lintegral_prod_right'
    rw [MeasureTheory.lintegral_prod_mul hmA.aemeasurable hmB.aemeasurable,
      ← Measure.prod_apply (μ := hyperSubMeasure P true) (ν := hyperSubMeasure P false) hA,
      ← Measure.prod_apply (μ := dynSubMeasure Q true) (ν := dynSubMeasure Q false) hB]
  have hmp_m := (mp_infinitePi_merge hyperCoordLaw P).prod (mp_infinitePi_merge dynCoordLaw Q)
  exact hmp_m.comp hmp_e

private theorem lintegral_unified_split (P : HyperCoord H R → Bool) (Q : DynCoord H R → Bool)
    {f : UnifiedSpace H R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂unifiedMeasure
      = ∫⁻ x, ∫⁻ y, f (mergeUnified P Q (x, y)) ∂unifiedSubMeasure P Q false
          ∂unifiedSubMeasure P Q true := by
  have hmp := mp_mergeUnified P Q
  rw [← hmp.lintegral_comp hf]
  exact MeasureTheory.lintegral_prod (fun a => f (mergeUnified P Q a))
    (hf.comp hmp.measurable).aemeasurable

theorem measure_unified_split (P : HyperCoord H R → Bool) (Q : DynCoord H R → Bool)
    {A : Set (UnifiedSpace H R)} (hA : MeasurableSet A) :
    unifiedMeasure A
      = ∫⁻ x, unifiedSubMeasure P Q false {y | mergeUnified P Q (x, y) ∈ A}
          ∂unifiedSubMeasure P Q true := by
  have h1 := lintegral_unified_split P Q
    (f := A.indicator (1 : UnifiedSpace H R → ℝ≥0∞)) (measurable_const.indicator hA)
  rw [lintegral_indicator_one hA] at h1; rw [h1]
  refine lintegral_congr fun x => ?_
  have hpre : (fun y => A.indicator (1 : UnifiedSpace H R → ℝ≥0∞) (mergeUnified P Q (x, y)))
      = ({y | mergeUnified P Q (x, y) ∈ A}).indicator 1 := by
    funext y; by_cases hy : mergeUnified P Q (x, y) ∈ A <;> simp [hy]
  have hAm : MeasurableSet {y | mergeUnified P Q (x, y) ∈ A} :=
    ((mp_mergeUnified P Q).measurable.comp (measurable_const.prodMk measurable_id)) hA
  rw [hpre, lintegral_indicator_one hAm]

theorem hasLaw_infinitePi_eval {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    HasLaw (fun f : (j : ι) → α j => f i) (μ i) (Measure.infinitePi μ) :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi μ i).map_eq⟩

theorem hasLaw_hyperSub_eval {P : HyperCoord H R → Bool} {Q : DynCoord H R → Bool}
    {b : Bool} (c : HyperCoord H R) (hc : P c = b) :
    HasLaw (fun y : HyperSub H R P b × DynSub H R Q b => y.1 ⟨c, hc⟩)
      (hyperCoordLaw c) (unifiedSubMeasure P Q b) := by
  have h1 := hasLaw_infinitePi_eval (fun j : {j // P j = b} => hyperCoordLaw j.1) ⟨c, hc⟩
  refine ⟨((measurable_pi_apply (⟨c, hc⟩ : {j // P j = b})).comp measurable_fst).aemeasurable, ?_⟩
  unfold unifiedSubMeasure hyperSubMeasure
  change ((Measure.infinitePi fun j : {j // P j = b} => hyperCoordLaw j.1).prod
    (dynSubMeasure Q b)).map ((fun f : HyperSub H R P b => f ⟨c, hc⟩) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_pi_apply (⟨c, hc⟩ : {j // P j = b})) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul, h1.map_eq]

theorem indepFun_infinitePi_ne {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {i j : ι} (hij : i ≠ j) :
    IndepFun (fun f : (k : ι) → α k => f i) (fun f => f j) (Measure.infinitePi μ) :=
  (iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)).indepFun hij

private theorem hasLaw_gaussian_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hind : IndepFun X Y P) (a b : ℝ) :
    HasLaw (fun ω => a * X ω + b * Y ω)
      (gaussianReal 0 ⟨a ^ 2 + b ^ 2, by positivity⟩) P := by
  have ha : HasLaw (fun ω => a * X ω) (gaussianReal 0 ⟨a ^ 2, sq_nonneg a⟩) P := by
    refine ⟨hX.aemeasurable.const_mul a, ?_⟩
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := 1) a
    rw [mul_zero, mul_one] at h1
    have hc : (fun ω => a * X ω) = (fun x => a * x) ∘ X := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul a).aemeasurable
      hX.aemeasurable, hX.map_eq, h1]; rfl
  have hb : HasLaw (fun ω => b * Y ω) (gaussianReal 0 ⟨b ^ 2, sq_nonneg b⟩) P := by
    refine ⟨hY.aemeasurable.const_mul b, ?_⟩
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := 1) b
    rw [mul_zero, mul_one] at h1
    have hc : (fun ω => b * Y ω) = (fun x => b * x) ∘ Y := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul b).aemeasurable
      hY.aemeasurable, hY.map_eq, h1]; rfl
  have hind' : IndepFun (fun ω => a * X ω) (fun ω => b * Y ω) P :=
    hind.comp (measurable_const_mul a) (measurable_const_mul b)
  refine ⟨ha.aemeasurable.add hb.aemeasurable, ?_⟩
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable).mp hind'
  rw [ha.map_eq, hb.map_eq] at hprod
  have hsum : (fun ω => a * X ω + b * Y ω)
      = (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun ω => (a * X ω, b * Y ω)) := rfl
  rw [hsum, ← AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
    (ha.aemeasurable.prodMk hb.aemeasurable), hprod]
  have hconv := gaussianReal_conv_gaussianReal (m₁ := (0 : ℝ)) (m₂ := 0)
    (v₁ := ⟨a ^ 2, sq_nonneg a⟩) (v₂ := ⟨b ^ 2, sq_nonneg b⟩)
  rw [add_zero] at hconv
  exact hconv

theorem prob_gaussian_linear_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hind : IndepFun X Y P) {a b : ℝ}
    (hab : 0 < a ^ 2 + b ^ 2) (t : ℝ) :
    P {ω | t < a * X ω + b * Y ω} = gaussianReal 0 1 (Set.Ioi (t / Real.sqrt (a ^ 2 + b ^ 2))) := by
  have hl := hasLaw_gaussian_linear hX hY hind a b
  set s := Real.sqrt (a ^ 2 + b ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hab
  have hsc : HasLaw (fun ω => (a * X ω + b * Y ω) / s) (gaussianReal 0 1) P := by
    refine ⟨hl.aemeasurable.div_const s, ?_⟩
    set v : ℝ≥0 := ⟨a ^ 2 + b ^ 2, hab.le⟩
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) s⁻¹
    rw [mul_zero] at h1
    have hv : (NNReal.mk (s⁻¹ ^ 2) (sq_nonneg s⁻¹)) * v = 1 := by
      apply NNReal.eq; change (s⁻¹) ^ 2 * (a ^ 2 + b ^ 2) = 1
      rw [inv_pow, Real.sq_sqrt hab.le, inv_mul_cancel₀ hab.ne']
    rw [hv] at h1
    have hc : (fun ω => (a * X ω + b * Y ω) / s) = (fun x => s⁻¹ * x) ∘ (fun ω => a * X ω + b
      * Y ω) :=
      funext fun ω => div_eq_inv_mul _ _
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul s⁻¹).aemeasurable
      hl.aemeasurable, hl.map_eq, h1]
  have hset : {ω | t < a * X ω + b * Y ω}
      = (fun ω => (a * X ω + b * Y ω) / s) ⁻¹' Set.Ioi (t / s) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi,
      div_lt_div_iff_of_pos_right hs]
  rw [hset, ← Measure.map_apply_of_aemeasurable hsc.aemeasurable measurableSet_Ioi, hsc.map_eq]

private theorem pauseLaw_Ioi_zero_le (c : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F] :
    pauseLaw c F (Set.Ioi 0) ≤ ENNReal.ofReal (c : ℝ) := by
  have h0 : ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c F {0} := by
    have h := pauseLaw_ge_dirac c F {0}; simpa using h
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx => ne_of_gt hx
  have hprob : IsProbabilityMeasure (pauseLaw c F) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ c F⟩
  calc pauseLaw c F (Set.Ioi 0) ≤ pauseLaw c F ({0} : Set ℝ)ᶜ := measure_mono hsub
    _ = 1 - pauseLaw c F {0} := prob_compl_eq_one_sub (measurableSet_singleton 0)
    _ ≤ 1 - ENNReal.ofReal (Real.exp (-(c : ℝ))) := tsub_le_tsub_left h0 1
    _ = ENNReal.ofReal (1 - Real.exp (-(c : ℝ))) := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (c : ℝ) := ENNReal.ofReal_le_ofReal (by
        have h := Real.add_one_le_exp (-(c : ℝ)); linarith)

private theorem sumLaw_dirac_one (n : ℕ) : sumLaw (Measure.dirac (1 : ℝ)) n
    = Measure.dirac (n : ℝ) := by
  induction n with
  | zero => simp [sumLaw]
  | succ n ih =>
      simp only [sumLaw, ih, Measure.dirac_conv_dirac, Nat.cast_succ]

private theorem pauseLaw_dirac_one_lintegral_id (c : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal x ∂pauseLaw c (Measure.dirac 1) = ENNReal.ofReal (c : ℝ) := by
  unfold pauseLaw
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal x ∂(poissonMeasure c {n} • sumLaw (Measure.dirac 1) n)
      = (n : ℝ≥0∞) * poissonMeasure c {n} := fun n => by
    rw [lintegral_smul_measure, sumLaw_dirac_one n, lintegral_dirac' _ ENNReal.measurable_ofReal,
      ENNReal.ofReal_natCast, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [← lintegral_countable', Unisono.Spec.GenerativeWorld.lintegral_natCast_poisson c]

private theorem lintegral_pausedPath_dirac_sub (s t : ℝ) (hst : s ≤ t) :
    ∫⁻ c, ENNReal.ofReal (pausedPath c t - pausedPath c s) ∂cellsLaw 1 (Measure.dirac 1)
      = ENNReal.ofReal (t - s) := by
  have hl := hasLaw_pausedPath_sub 1 (Measure.dirac 1) (by simp) hst
  rw [NNReal.coe_one, one_mul] at hl
  have hm : Measurable fun c : Cells => pausedPath c t - pausedPath c s :=
    (Unisono.Spec.GenerativeWorld.measurable_pausedPath t).sub
      (Unisono.Spec.GenerativeWorld.measurable_pausedPath s)
  have h1 := lintegral_map (μ := cellsLaw 1 (Measure.dirac 1)) ENNReal.measurable_ofReal hm
  rw [hl.map_eq, pauseLaw_dirac_one_lintegral_id] at h1
  rw [← h1, Real.coe_toNNReal _ (sub_nonneg.mpr hst)]

private theorem ae_int_pausedPath_dirac (u : ℝ) :
    ∀ᵐ c ∂cellsLaw 1 (Measure.dirac 1), ∃ k : ℤ, pausedPath c u = (k : ℝ) := by
  rcases le_total 0 u with hu | hu
  · have hl := hasLaw_pausedPath_sub 1 (Measure.dirac 1) (by simp) hu
    rw [NNReal.coe_one, one_mul] at hl
    have hcomp :=
      Unisono.Spec.StreamingWorld.pauseLaw_dirac_one_compl_intRange (Real.toNNReal (u - 0))
    have hmeas : MeasurableSet (Set.range (Int.cast : ℤ → ℝ))ᶜ :=
      (Set.countable_range _).measurableSet.compl
    have hm : Measurable fun c : Cells => pausedPath c u - pausedPath c 0 :=
      (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).sub
        (Unisono.Spec.GenerativeWorld.measurable_pausedPath 0)
    have h0 : cellsLaw 1 (Measure.dirac 1) {c | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)} = 0 := by
      have hset : {c : Cells | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)}
          = (fun c => pausedPath c u - pausedPath c 0) ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
        ext c; simp [pausedPath_zero, eq_comm]
      rw [hset, ← Measure.map_apply hm hmeas, hl.map_eq]; exact hcomp
    exact ae_iff.mpr h0
  · have hl := hasLaw_pausedPath_sub 1 (Measure.dirac 1) (by simp) hu
    rw [NNReal.coe_one, one_mul] at hl
    have hcomp :=
      Unisono.Spec.StreamingWorld.pauseLaw_dirac_one_compl_intRange (Real.toNNReal (0 - u))
    have hmeas : MeasurableSet (Set.range (Int.cast : ℤ → ℝ))ᶜ :=
      (Set.countable_range _).measurableSet.compl
    have hm : Measurable fun c : Cells => pausedPath c 0 - pausedPath c u :=
      (Unisono.Spec.GenerativeWorld.measurable_pausedPath 0).sub
        (Unisono.Spec.GenerativeWorld.measurable_pausedPath u)
    have h0 : cellsLaw 1 (Measure.dirac 1) {c | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)} = 0 := by
      have hset : {c : Cells | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)}
          = (fun c => pausedPath c 0 - pausedPath c u) ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_range,
          pausedPath_zero, zero_sub]
        exact not_congr ⟨fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩,
          fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩⟩
      rw [hset, ← Measure.map_apply hm hmeas, hl.map_eq]; exact hcomp
    exact ae_iff.mpr h0

theorem lintegral_regimeIdx_sub_eq {lam s t : ℝ} (hlam : 0 ≤ lam) (hst : s ≤ t) :
    ∫⁻ c, ENNReal.ofReal ((regimeIdx (pausedPath c) lam t - regimeIdx (pausedPath c) lam s : ℤ) : ℝ)
        ∂cellsLaw 1 (Measure.dirac 1)
      = ENNReal.ofReal (lam * (t - s)) := by
  have hae : ∀ᵐ c ∂cellsLaw 1 (Measure.dirac 1),
      ((regimeIdx (pausedPath c) lam t - regimeIdx (pausedPath c) lam s : ℤ) : ℝ)
        = pausedPath c (lam * t) - pausedPath c (lam * s) := by
    filter_upwards [ae_int_pausedPath_dirac (lam * s), ae_int_pausedPath_dirac (lam * t)]
      with c ⟨ks, hks⟩ ⟨kt, hkt⟩
    unfold regimeIdx; rw [hks, hkt, Int.floor_intCast, Int.floor_intCast]; push_cast; rfl
  rw [lintegral_congr_ae (hae.mono fun c hc => by rw [hc]),
    lintegral_pausedPath_dirac_sub (lam * s) (lam * t) (mul_le_mul_of_nonneg_left hst hlam),
    mul_sub]

private theorem lintegral_exp_hostLoad_fac :
    let fac : ℤ := zScale + (17 * ((eHiZ + em1HiZ + 1) / 2 - zScale) + 63) / 64
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (Real.exp (sigmoid ((1 / 2) * q.1) * Real.tanh q.2))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      ≤ ENNReal.ofReal (zToR fac) := by
  intro fac
  have hm_tanh : Measurable Real.tanh := by
    have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hc1_nn : 0 ≤ Real.cosh 1 - 1 := by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp (1 : ℝ), Real.add_one_le_exp (-1 : ℝ)]
  have hcosh_sym : ∀ g : ℝ,
      ∫⁻ y, ENNReal.ofReal (Real.exp (sigmoid ((1 / 2) * g) * Real.tanh y)) ∂(gaussianReal 0 1)
        = ∫⁻ y, ENNReal.ofReal (Real.cosh (sigmoid ((1 / 2) * g) * Real.tanh y))
            ∂(gaussianReal 0 1) := fun g => by
    set s := sigmoid ((1 / 2) * g)
    have hmp : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (s * Real.tanh y)) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul hm_tanh))
    have hmn : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-(s * Real.tanh y))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul hm_tanh).neg)
    have hneg : ∫⁻ y, ENNReal.ofReal (Real.exp (-(s * Real.tanh y))) ∂(gaussianReal 0 1)
        = ∫⁻ y, ENNReal.ofReal (Real.exp (s * Real.tanh y)) ∂(gaussianReal 0 1) := by
      have hmap := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1); rw [neg_zero] at hmap
      conv_rhs => rw [← hmap]
      rw [lintegral_map hmp measurable_neg]
      refine lintegral_congr fun y => ?_; rw [Real.tanh_neg, mul_neg]
    have hadd : ∫⁻ y, ENNReal.ofReal (Real.cosh (s * Real.tanh y)) ∂(gaussianReal 0 1)
        = 2⁻¹ * (∫⁻ y, ENNReal.ofReal (Real.exp (s * Real.tanh y)) ∂(gaussianReal 0 1)
            + ∫⁻ y, ENNReal.ofReal (Real.exp (-(s * Real.tanh y))) ∂(gaussianReal 0 1)) := by
      have hpt : (fun y => ENNReal.ofReal (Real.cosh (s * Real.tanh y)))
          = fun y => (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.exp (s * Real.tanh y))
              + ENNReal.ofReal (Real.exp (-(s * Real.tanh y)))) := funext fun y => by
        rw [Real.cosh_eq, ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ENNReal.ofReal_ofNat,
          ENNReal.div_eq_inv_mul]
      rw [hpt, lintegral_const_mul' (2 : ℝ≥0∞)⁻¹ _ (by norm_num), lintegral_add_left hmp]
    rw [hadd, hneg, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      one_mul]
  have h1 : ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (Real.exp (sigmoid ((1 / 2) * q.1) * Real.tanh q.2))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      ≤ ∫⁻ g, ENNReal.ofReal (1 + (Real.cosh 1 - 1) * (sigmoid ((1 / 2) * g)) ^ 2)
          ∂(gaussianReal 0 1) := by
    have hm : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (sigmoid ((1 / 2) * q.1) * Real.tanh q.2)) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((continuous_sigmoid.measurable.comp (measurable_const.mul measurable_fst)).mul
          (hm_tanh.comp measurable_snd)))
    rw [MeasureTheory.lintegral_prod _ hm.aemeasurable]
    refine lintegral_mono fun g => ?_
    rw [hcosh_sym g]
    have hpt : ∀ y : ℝ, Real.cosh (sigmoid ((1 / 2) * g) * Real.tanh y)
        ≤ 1 + (Real.cosh 1 - 1) * (sigmoid ((1 / 2) * g)) ^ 2 := fun y => by
      have hs0 := sigmoid_pos ((1 / 2) * g)
      have hs1 := sigmoid_lt_one ((1 / 2) * g)
      have ht1 : |Real.tanh y| ≤ 1 := abs_le.mpr ⟨(Real.neg_one_lt_tanh y).le,
        (Real.tanh_lt_one y).le⟩
      have hab : |sigmoid ((1 / 2) * g) * Real.tanh y| ≤ 1 := by
        rw [abs_mul, abs_of_pos hs0]; nlinarith
      have hc := cosh_le_one_add_sq hab
      have hsq : (sigmoid ((1 / 2) * g) * Real.tanh y) ^ 2 ≤ (sigmoid ((1 / 2) * g)) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (sigmoid ((1 / 2) * g)),
          show (Real.tanh y) ^ 2 ≤ 1 by nlinarith [abs_le.mp ht1]]
      nlinarith
    calc ∫⁻ y, ENNReal.ofReal (Real.cosh (sigmoid ((1 / 2) * g) * Real.tanh y)) ∂(gaussianReal 0 1)
        ≤ ∫⁻ _, ENNReal.ofReal (1 + (Real.cosh 1 - 1) * (sigmoid ((1 / 2) * g)) ^ 2)
            ∂(gaussianReal 0 1) := lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpt y)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hsig_sq : ∫⁻ g, ENNReal.ofReal ((sigmoid ((1 / 2) * g)) ^ 2) ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal (17 / 64) := by
    have hint1 : Integrable (fun g => (sigmoid ((1 / 2) * g) - 1 / 2) ^ 2) (gaussianReal 0 1) :=
      Integrable.of_bound ((continuous_sigmoid.comp (continuous_const.mul continuous_id)).sub
        continuous_const |>.pow 2).aestronglyMeasurable 1 (ae_of_all _ fun g => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have := sigmoid_pos ((1 / 2) * g); have := sigmoid_lt_one ((1 / 2) * g); nlinarith)
    have hint2 : Integrable (fun g => sigmoid ((1 / 2) * g) - 1 / 2) (gaussianReal 0 1) :=
      Integrable.of_bound ((continuous_sigmoid.comp (continuous_const.mul continuous_id)).sub
        continuous_const).aestronglyMeasurable 1 (ae_of_all _ fun g => by
          rw [Real.norm_eq_abs, abs_le]; have := sigmoid_pos ((1 / 2) * g)
          have := sigmoid_lt_one ((1 / 2) * g); constructor <;> linarith)
    have h12 : Integrable (fun g => (sigmoid ((1 / 2) * g) - 1 / 2) ^ 2
        + (sigmoid ((1 / 2) * g) - 1 / 2)) (gaussianReal 0 1) := hint1.add hint2
    have heq : (fun g => (sigmoid ((1 / 2) * g)) ^ 2)
        = fun g => ((sigmoid ((1 / 2) * g) - 1 / 2) ^ 2 + (sigmoid ((1 / 2) * g) - 1 / 2))
            + (1 / 4 : ℝ) := by funext g; ring
    have hint_sq : Integrable (fun g => (sigmoid ((1 / 2) * g)) ^ 2) (gaussianReal 0 1) := by
      rw [heq]; exact h12.add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun g => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [heq, integral_add h12 (integrable_const _), integral_add hint1 hint2,
      integral_const, smul_eq_mul]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    have h0 := integral_sigmoid_mul_sub_half_gaussianReal (1 / 2)
    have h2 := integral_sq_sigmoid_mul_sub_half_le (1 / 2)
    linarith
  have h2 : ∫⁻ g, ENNReal.ofReal (1 + (Real.cosh 1 - 1) * (sigmoid ((1 / 2) * g)) ^ 2)
        ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal (1 + (Real.cosh 1 - 1) * (17 / 64)) := by
    have hpt : (fun g => ENNReal.ofReal (1 + (Real.cosh 1 - 1) * (sigmoid ((1 / 2) * g)) ^ 2))
        = fun g => (1 : ℝ≥0∞) + ENNReal.ofReal (Real.cosh 1 - 1)
            * ENNReal.ofReal ((sigmoid ((1 / 2) * g)) ^ 2) := funext fun g => by
      rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hc1_nn (sq_nonneg _)), ENNReal.ofReal_one,
        ENNReal.ofReal_mul hc1_nn]
    have hms : Measurable fun g : ℝ => ENNReal.ofReal ((sigmoid ((1 / 2) * g)) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_sigmoid.measurable.comp (measurable_const.mul measurable_id)).pow_const 2)
    rw [hpt, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hms]
    calc 1 + ENNReal.ofReal (Real.cosh 1 - 1)
          * ∫⁻ g, ENNReal.ofReal ((sigmoid ((1 / 2) * g)) ^ 2) ∂(gaussianReal 0 1)
        ≤ 1 + ENNReal.ofReal (Real.cosh 1 - 1) * ENNReal.ofReal (17 / 64) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsig_sq zero_le)
      _ = ENNReal.ofReal (1 + (Real.cosh 1 - 1) * (17 / 64)) := by
          rw [← ENNReal.ofReal_mul hc1_nn, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine (h1.trans h2).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcosh1 : Real.cosh 1 ≤ zToR ((eHiZ + em1HiZ + 1) / 2) := by
    have he1 : Real.exp 1 ≤ zToR eHiZ := by
      have := zExpHi_ge (x := zScale) (by decide)
      rwa [show zToR zScale = 1 by unfold zToR; exact div_self zScale_pos_real.ne'] at this
    have hem1 : Real.exp (-1) ≤ zToR em1HiZ := by
      have := zExpNegHi_ge (u := zScale) (by decide)
      rwa [show zToR zScale = 1 by unfold zToR; exact div_self zScale_pos_real.ne'] at this
    rw [Real.cosh_eq]
    have hdiv : ((eHiZ + em1HiZ : ℤ) : ℝ) / 2 ≤ (((eHiZ + em1HiZ + 1) / 2 : ℤ) : ℝ) := by
      have : eHiZ + em1HiZ ≤ 2 * ((eHiZ + em1HiZ + 1) / 2) := by omega
      have : ((eHiZ + em1HiZ : ℤ) : ℝ) ≤ 2 * (((eHiZ + em1HiZ + 1) / 2 : ℤ) : ℝ) := by
        exact_mod_cast this
      linarith
    unfold zToR at he1 hem1 ⊢; push_cast at hdiv ⊢
    have hsum : (Real.exp 1 + Real.exp (-1)) / 2 ≤ ((eHiZ : ℝ)
        + (em1HiZ : ℝ)) / 2 / (zScale : ℝ) := by
      have : ((eHiZ : ℝ) + (em1HiZ : ℝ)) / 2 / (zScale : ℝ)
          = ((eHiZ : ℝ) / (zScale : ℝ) + (em1HiZ : ℝ) / (zScale : ℝ)) / 2 := by ring
      rw [this]; linarith
    exact hsum.trans (div_le_div_of_nonneg_right hdiv zScale_pos_real.le)
  have hfac_le : (17 : ℝ) * (zToR ((eHiZ + em1HiZ + 1) / 2) - 1) / 64
      ≤ zToR ((17 * ((eHiZ + em1HiZ + 1) / 2 - zScale) + 63) / 64) := by
    set d : ℤ := (eHiZ + em1HiZ + 1) / 2 - zScale
    have hd : zToR ((eHiZ + em1HiZ + 1) / 2) - 1 = (d : ℝ) / (zScale : ℝ) := by
      dsimp only [d]; unfold zToR; push_cast; rw [sub_div, div_self zScale_pos_real.ne']
    rw [hd]
    have h64 : (17 * (d : ℝ)) / 64 ≤ (((17 * d + 63) / 64 : ℤ) : ℝ) := by
      have : 17 * d ≤ 64 * ((17 * d + 63) / 64) := by omega
      have : ((17 * d : ℤ) : ℝ) ≤ 64 * (((17 * d + 63) / 64 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    unfold zToR
    have : 17 * ((d : ℝ) / (zScale : ℝ)) / 64 = (17 * (d : ℝ) / 64) / (zScale : ℝ) := by ring
    rw [this]; exact div_le_div_of_nonneg_right h64 zScale_pos_real.le
  have hfac_eq : zToR fac = 1 + zToR ((17 * ((eHiZ + em1HiZ + 1) / 2 - zScale) + 63) / 64) := by
    dsimp only [fac]; unfold zToR; push_cast; rw [add_div, div_self zScale_pos_real.ne']
  rw [hfac_eq]; linarith

end CoordSplitHelpers

section ClocksAndHostPaused

open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous hasLaw_pausedPath_sub Tame backlog
  isBacklog_backlog valueAfter valueAfter_eq)

theorem lp_measurable_logNorm (μ σ : ℝ) : Measurable (PathSample.logNorm μ σ) :=
  Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul measurable_id))

theorem lp_lintegral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ S, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ S, f i a ∂μ = ∑ i ∈ S, ∫⁻ a, f i a ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hfs : ∀ j ∈ s, Measurable (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hfi : Measurable (f i) := hf i (Finset.mem_insert_self i s)
      simp_rw [Finset.sum_insert hi]
      rw [lintegral_add_left hfi, ih hfs]

private theorem integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ S, f i a) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj =>
        hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ S, f i a ∂μ = ∑ i ∈ S, ∫ a, f i a ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hfs : ∀ j ∈ s, Integrable (f j) μ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
      simp_rw [Finset.sum_insert hi]
      rw [integral_add hfi (integrable_finset_sum' s hfs), ih hfs]

/-! ### 4.2.1 Clock rate excursion bound (`pClkZ`) -/

def clockOk4 (gSkew gAmp0 gAmp1 zLr : ℝ) : Prop :=
  gAmp0 ≤ 7 / 2 ∧ gAmp1 ≤ 7 / 2 ∧ |zLr| ≤ 8 / Real.exp ((2 / 5) * gSkew)

private theorem prob_not_clockOk4_le
    {fS fA0 fA1 : HyperSpace H R → ℝ} {fZ : DynSpace H R → ℝ}
    (hmS : Measurable fS) (hmA0 : Measurable fA0) (hmA1 : Measurable fA1) (hmZ : Measurable fZ)
    (hS : HasLaw fS (gaussianReal 0 1) hyperMeasure)
    (hA0 : HasLaw fA0 (gaussianReal 0 1) hyperMeasure)
    (hA1 : HasLaw fA1 (gaussianReal 0 1) hyperMeasure)
    (hZ : HasLaw fZ (gaussianReal 0 1) dynMeasure) :
    unifiedMeasure {p : UnifiedSpace H R | ¬ clockOk4 (fS p.1) (fA0 p.1) (fA1 p.1) (fZ p.2)}
      ≤ ENNReal.ofReal (zToR (zAbelPos
          (fun c => min zScale (2 * zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))))
          cutsZZ zScale + 2 * zGtailHi (7 * zScale / 2))) := by
  have hsub : {p : UnifiedSpace H R | ¬ clockOk4 (fS p.1) (fA0 p.1) (fA1 p.1) (fZ p.2)}
      ⊆ {p | 7 / 2 < fA0 p.1} ∪ ({p | 7 / 2 < fA1 p.1}
          ∪ {p | 8 / Real.exp ((2 / 5) * fS p.1) < |fZ p.2|}) := fun p hp => by
    unfold clockOk4 at hp; push Not at hp
    by_cases h1 : 7 / 2 < fA0 p.1
    · exact Or.inl h1
    · right; by_cases h2 : 7 / 2 < fA1 p.1
      · exact Or.inl h2
      · exact Or.inr (hp (not_lt.mp h1) (not_lt.mp h2))
  have hL : ∀ {f : HyperSpace H R → ℝ}, Measurable f → HasLaw f (gaussianReal 0 1) hyperMeasure →
      unifiedMeasure {p : UnifiedSpace H R | 7 / 2 < f p.1}
        ≤ ENNReal.ofReal (zToR (zGtailHi (7 * zScale / 2))) := fun {f} hmf hlf => by
    have hlaw : HasLaw (f ∘ Prod.fst) (gaussianReal 0 1) unifiedMeasure := by
      refine ⟨(hmf.comp measurable_fst).aemeasurable, ?_⟩
      change (hyperMeasure.prod dynMeasure).map (f ∘ Prod.fst) = _
      rw [← Measure.map_map hmf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
        hlf.map_eq]
    have h72 : zToR (7 * zScale / 2) = 7 / 2 := by unfold zToR zScale; norm_num
    rw [show {p : UnifiedSpace H R | 7 / 2 < f p.1}
        = (f ∘ Prod.fst) ⁻¹' Set.Ioi (zToR (7 * zScale / 2)) by ext p; simp [h72],
      ← Measure.map_apply (hmf.comp measurable_fst) measurableSet_Ioi, hlaw.map_eq]
    exact gaussianReal_Ioi_le_zGtailHi _
  have hA0_le := hL hmA0 hA0
  have hA1_le := hL hmA1 hA1
  have hSZ_le : unifiedMeasure {p : UnifiedSpace H R | 8 / Real.exp ((2 / 5) * fS p.1) < |fZ p.2|}
      ≤ ENNReal.ofReal (zToR (zAbelPos
          (fun c => min zScale (2 * zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))))
          cutsZZ zScale)) := by
    have hm_set : MeasurableSet {p : UnifiedSpace H R | 8 / Real.exp ((2 / 5) * fS p.1)
      < |fZ p.2|} :=
      measurableSet_lt (measurable_const.div (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hmS.comp measurable_fst))))
        (continuous_abs.measurable.comp (hmZ.comp measurable_snd))
    rw [unifiedMeasure, Measure.prod_apply hm_set]
    have hinner : ∀ θ : HyperSpace H R,
        dynMeasure (Prod.mk θ ⁻¹' {p : UnifiedSpace H R | 8 / Real.exp ((2 / 5) * fS p.1)
          < |fZ p.2|})
          ≤ ENNReal.ofReal (min 1 (2 * (gaussianReal 0 1 (Set.Ioi (8 / Real.exp ((2 / 5)
            * fS θ)))).toReal)) :=
      fun θ => by
        set a := 8 / Real.exp ((2 / 5) * fS θ)
        have hpre : Prod.mk θ ⁻¹' {p : UnifiedSpace H R | 8 / Real.exp ((2 / 5) * fS p.1)
          < |fZ p.2|}
            = fZ ⁻¹' {z : ℝ | a < |z|} := rfl
        rw [hpre,
          ← Measure.map_apply hmZ (measurableSet_lt measurable_const continuous_abs.measurable),
          hZ.map_eq]
        have hsplit : {z : ℝ | a < |z|} = Set.Ioi a ∪ Set.Iio (-a) := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs,
            lt_neg]
        have hneg : gaussianReal 0 1 (Set.Iio (-a)) = gaussianReal 0 1 (Set.Ioi a) := by
          have h1 := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1); rw [neg_zero] at h1
          conv_lhs => rw [← h1]
          rw [Measure.map_apply measurable_neg measurableSet_Iio]
          rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (-a) = Set.Ioi a by
            ext z; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, neg_lt_neg_iff]]
        have hfin : gaussianReal 0 1 (Set.Ioi a) ≠ ⊤ := measure_ne_top _ _
        have hle2 : gaussianReal 0 1 {z : ℝ | a < |z|}
            ≤ ENNReal.ofReal (2 * (gaussianReal 0 1 (Set.Ioi a)).toReal) := by
          rw [hsplit]
          calc gaussianReal 0 1 (Set.Ioi a ∪ Set.Iio (-a))
              ≤ gaussianReal 0 1 (Set.Ioi a) + gaussianReal 0 1 (Set.Iio (-a)) :=
                measure_union_le _ _
            _ = 2 * gaussianReal 0 1 (Set.Ioi a) := by rw [hneg, two_mul]
            _ = ENNReal.ofReal (2 * (gaussianReal 0 1 (Set.Ioi a)).toReal) := by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
                  ENNReal.ofReal_toReal hfin]
        have hle1 : gaussianReal 0 1 {z : ℝ | a < |z|} ≤ ENNReal.ofReal 1 := by
          rw [ENNReal.ofReal_one]; exact prob_le_one
        rcases le_total 1 (2 * (gaussianReal 0 1 (Set.Ioi a)).toReal) with hm | hm
        · rwa [min_eq_left hm]
        · rwa [min_eq_right hm]
    set hR : ℝ → ℝ := fun g =>
      min 1 (2 * (gaussianReal 0 1 (Set.Ioi (8 / Real.exp ((2 / 5) * g)))).toReal)
    have hm_hR : Measurable hR := by
      have hm1 : Measurable fun g : ℝ =>
          gaussianReal 0 1 (Set.Ioi (8 / Real.exp ((2 / 5) * g))) := by
        have hanti : Antitone fun t : ℝ => gaussianReal 0 1 (Set.Ioi t) := fun a b hab =>
          measure_mono (Set.Ioi_subset_Ioi hab)
        exact hanti.measurable.comp (measurable_const.div (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id)))
      exact measurable_const.min (measurable_const.mul (ENNReal.measurable_toReal.comp hm1))
    calc ∫⁻ θ,
      dynMeasure (Prod.mk θ ⁻¹' {p | 8 / Real.exp ((2 / 5) * fS p.1) < |fZ p.2|}) ∂hyperMeasure
        ≤ ∫⁻ θ, ENNReal.ofReal (hR (fS θ)) ∂hyperMeasure := lintegral_mono hinner
      _ = ∫⁻ g, ENNReal.ofReal (hR g) ∂(gaussianReal 0 1) := by
          rw [← hS.map_eq, lintegral_map (f := fun g => ENNReal.ofReal (hR g))
            (ENNReal.measurable_ofReal.comp hm_hR) hmS]
      _ ≤ ENNReal.ofReal (zToR (zAbelPos
            (fun c => min zScale (2 * zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))))
            cutsZZ zScale)) := by
          have hcuts_ok : ∀ c ∈ (0 :: cutsZZ), c % 5 = 0 ∧ 2 * c / 5 ≤ 16 * zScale
              ∧ 0 < zExpHi (2 * c / 5) := by decide +kernel
          have hpt : ∀ c ∈ (0 :: cutsZZ), ∀ g ≤ zToR c,
              hR g ≤ zToR (min zScale (2 * zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5))))) :=
            fun c hc g hg => by
              obtain ⟨h5, h16, hpos⟩ := hcuts_ok c hc
              have harg : (2 / 5 : ℝ) * g ≤ zToR (2 * c / 5) := by
                have hc5 : (2 * c : ℝ) / 5 = ((2 * c / 5 : ℤ) : ℝ) := by
                  have : 5 * (2 * c / 5) = 2 * c := by omega
                  have : 5 * ((2 * c / 5 : ℤ) : ℝ) = (2 * c : ℝ) := by exact_mod_cast this
                  linarith
                calc (2 / 5 : ℝ) * g ≤ (2 / 5 : ℝ) * zToR c :=
                  mul_le_mul_of_nonneg_left hg (by norm_num)
                  _ = ((2 * c : ℝ) / 5) / (zScale : ℝ) := by unfold zToR; ring
                  _ = zToR (2 * c / 5) := by unfold zToR; rw [hc5]
              have hexp : Real.exp ((2 / 5) * g) ≤ zToR (zExpHi (2 * c / 5)) :=
                (Real.exp_le_exp.mpr harg).trans (zExpHi_ge h16)
              have hdiv : zToR (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))
                  ≤ 8 / Real.exp ((2 / 5) * g) := by
                calc zToR (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))
                    ≤ zToR (8 * zScale) / zToR (zExpHi (2 * c / 5)) := zDivLo_le _ hpos
                  _ = 8 / zToR (zExpHi (2 * c / 5)) := by
                      rw [show zToR (8 * zScale) = 8 by
                        unfold zToR; push_cast; field_simp [zScale_pos_real.ne']]
                  _ ≤ 8 / Real.exp ((2 / 5) * g) :=
                      div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hexp
              have hgt : (gaussianReal 0 1 (Set.Ioi (8 / Real.exp ((2 / 5) * g)))).toReal
                  ≤ zToR (zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))) := by
                have h1 := (measure_mono (Set.Ioi_subset_Ioi hdiv)).trans
                  (gaussianReal_Ioi_le_zGtailHi _)
                have hnn : 0 ≤ zToR (zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))) :=
                  div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
                exact
                  ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
                  h1).trans
                  (by rw [ENNReal.toReal_ofReal hnn])
              rcases le_total zScale (2
                * zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))) with hm | hm
              · rw [min_eq_left hm, show zToR zScale
                  = 1 by unfold zToR; exact div_self zScale_pos_real.ne']
                exact min_le_left _ _
              · rw [min_eq_right hm]
                have : 2 * zToR (zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5))))
                    = zToR (2 * zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))) := by
                  unfold zToR; push_cast; ring
                exact (min_le_right _ _).trans (by linarith)
          refine lintegral_gaussian_le_zAbelPos (by decide +kernel) (by decide +kernel)
            (fun c => le_min zScale_pos_int.le (mul_nonneg (by norm_num) (zGtailHi_nonneg _)))
            (fun g hg => hpt 0 List.mem_cons_self g (by rwa [show zToR 0 = 0 by unfold zToR; simp]))
            (fun c hc => hpt c (List.mem_cons_of_mem _ hc))
            (fun g => (min_le_left _ _).trans (by unfold zToR; rw [div_self zScale_pos_real.ne']))
  have hnn_ab : 0 ≤ zToR (zAbelPos
      (fun c => min zScale (2 * zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))))
      cutsZZ zScale) := by
    have h0 := zAbelPos_nonneg
      (f := fun c => min zScale (2 * zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))))
      (cuts := cutsZZ) (M := zScale)
      (fun c => le_min zScale_pos_int.le (mul_nonneg (by norm_num) (zGtailHi_nonneg _)))
      zScale_pos_int.le
    exact div_nonneg (by exact_mod_cast h0) zScale_pos_real.le
  have hnn_g : 0 ≤ zToR (zGtailHi (7 * zScale / 2)) :=
    div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
  calc unifiedMeasure {p : UnifiedSpace H R | ¬ clockOk4 (fS p.1) (fA0 p.1) (fA1 p.1) (fZ p.2)}
      ≤ unifiedMeasure {p | 7 / 2 < fA0 p.1}
        + (unifiedMeasure {p | 7 / 2 < fA1 p.1}
          + unifiedMeasure {p | 8 / Real.exp ((2 / 5) * fS p.1) < |fZ p.2|}) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ ENNReal.ofReal (zToR (zGtailHi (7 * zScale / 2)))
        + (ENNReal.ofReal (zToR (zGtailHi (7 * zScale / 2)))
          + ENNReal.ofReal (zToR (zAbelPos _ cutsZZ zScale))) :=
        add_le_add hA0_le (add_le_add hA1_le hSZ_le)
    _ = ENNReal.ofReal (zToR (zAbelPos _ cutsZZ zScale + 2 * zGtailHi (7 * zScale / 2))) := by
        rw [← ENNReal.ofReal_add hnn_g hnn_ab, ← ENNReal.ofReal_add hnn_g (add_nonneg hnn_g hnn_ab)]
        congr 1; unfold zToR; push_cast; ring

private theorem raw_clock_le_165_of_clockOk4 {gSkew gAmp0 gAmp1 zLr : ℝ}
    {τ0 τ1 : ℝ} (hτ0 : 0 < τ0) (hτ1 : 0 < τ1) {W0 W1 : Time → ℝ}
    (h : clockOk4 gSkew gAmp0 gAmp1 zLr) (t : Time) :
    |PathSample.logNorm (Real.log (3 / 200000)) (2 / 5) gSkew * zLr
      + (scaledBand (PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) gAmp0) τ0 W0 t
        + scaledBand (PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) gAmp1) τ1 W1 t)|
      ≤ 165 / 1000000 := by
  have he75 : Real.exp ((2 / 5 : ℝ) * (7 / 2)) ≤ 45 / 10 := by
    have h1 := zExpHi_ge (x := 7 * zScale / 5) (by decide)
    have h2 : zExpHi (7 * zScale / 5) ≤ 45 * zScale / 10 := by decide +kernel
    have h2R : zToR (zExpHi (7 * zScale / 5)) ≤ zToR (45 * zScale / 10) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h2) zScale_pos_real.le
    have h3 : zToR (7 * zScale / 5) = (2 / 5 : ℝ) * (7 / 2) := by unfold zToR zScale; norm_num
    have h4 : zToR (45 * zScale / 10) = 45 / 10 := by unfold zToR zScale; norm_num
    rw [h3] at h1; rw [h4] at h2R; exact h1.trans h2R
  have ht0 : |PathSample.logNorm (Real.log (3 / 200000)) (2 / 5) gSkew * zLr| ≤ 120 / 1000000 := by
    unfold PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num), abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left h.2.2
      (show 0 ≤ (3 / 200000 : ℝ) * Real.exp ((2 / 5) * gSkew) by positivity)
    have hcan : (3 / 200000 : ℝ) * Real.exp ((2 / 5) * gSkew) * (8 / Real.exp ((2 / 5) * gSkew))
        = 120 / 1000000 := by field_simp [(Real.exp_pos _).ne']; ring
    linarith
  have hamp : ∀ g ≤ (7 / 2 : ℝ), ∀ τ, 0 < τ → ∀ W,
      |scaledBand (PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) g) τ W t|
        ≤ 45 / 2000000 := fun g hg τ hτ W => by
    have hsb :=
      abs_scaledBand_le (PathSample.logNorm_pos (Real.log (1 / 200000)) (2 / 5) g).le hτ W t
    have hln : PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) g
        = (1 / 200000 : ℝ) * Real.exp ((2 / 5) * g) := by
      unfold PathSample.logNorm; rw [Real.exp_add, Real.exp_log (by norm_num)]
    have hex : Real.exp ((2 / 5) * g) ≤ 45 / 10 :=
      (Real.exp_le_exp.mpr (by linarith)).trans he75
    linarith
  have ha0 := hamp gAmp0 h.1 τ0 hτ0 W0
  have ha1 := hamp gAmp1 h.2.1 τ1 hτ1 W1
  have htri : |PathSample.logNorm (Real.log (3 / 200000)) (2 / 5) gSkew * zLr
      + (scaledBand (PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) gAmp0) τ0 W0 t
        + scaledBand (PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) gAmp1) τ1 W1 t)|
      ≤ |PathSample.logNorm (Real.log (3 / 200000)) (2 / 5) gSkew * zLr|
        + (|scaledBand (PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) gAmp0) τ0 W0 t|
          + |scaledBand (PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) gAmp1) τ1 W1 t|) :=
    (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  linarith

theorem prob_not_clkOk_raw_le {dep : Deployment H R} (hloc : ∀ r, dep.host r = dep.sender)
    (r : Fin R) :
    unifiedMeasure {p : UnifiedSpace H R |
        let θ := extractHyper p.1; let ω := extractDyn p.2
        ¬ ∀ t : Time, |PathSample.hostLogRateAt θ ω dep.sender t| ≤ 165 / 1000000
          ∧ |PathSample.devLogRateAt θ ω dep none t| ≤ 165 / 1000000
          ∧ |PathSample.devLogRateAt θ ω dep (some (dep.device r)) t| ≤ 165 / 1000000}
      ≤ ENNReal.ofReal (zToR pClkZ) := by
  have hclamp : ∀ x : ℝ, |clampLogRate x| ≤ |x| := fun x => by
    have h1 := abs_clampLogRate_sub_le x 0
    have h0 : clampLogRate 0 = 0 := by unfold clampLogRate; simp
    simpa [h0] using h1
  set E1 : Set (UnifiedSpace H R) := {p | ¬ clockOk4 (p.1 (.hostSkewScaleG dep.sender))
    (p.1 (.hostWanderAmpG dep.sender 0)) (p.1 (.hostWanderAmpG dep.sender 1))
    (p.2 (.hostLogRateG dep.sender))}
  set E2 : Set (UnifiedSpace H R) := {p | ¬ clockOk4 (p.1 (.devSkewScaleG none))
    (p.1 (.devWanderAmpG none 0)) (p.1 (.devWanderAmpG none 1)) (p.2 (.devLogRateG none))}
  set E3 : Set (UnifiedSpace H R) := {p | ¬ clockOk4 (p.1 (.devSkewScaleG (some (dep.device r))))
    (p.1 (.devWanderAmpG (some (dep.device r)) 0))
    (p.1 (.devWanderAmpG (some (dep.device r)) 1))
    (p.2 (.devLogRateG (some (dep.device r))))}
  have hsub : {p : UnifiedSpace H R |
        let θ := extractHyper p.1; let ω := extractDyn p.2
        ¬ ∀ t : Time, |PathSample.hostLogRateAt θ ω dep.sender t| ≤ 165 / 1000000
          ∧ |PathSample.devLogRateAt θ ω dep none t| ≤ 165 / 1000000
          ∧ |PathSample.devLogRateAt θ ω dep (some (dep.device r)) t| ≤ 165 / 1000000}
      ⊆ E1 ∪ (E2 ∪ E3) := fun p hp => by
    by_contra hnot
    simp only [Set.mem_union, not_or, E1, E2, E3, Set.mem_ofPred_eq, not_not] at hnot
    obtain ⟨h1, h2, h3⟩ := hnot
    apply hp; intro t
    have hrH : |PathSample.rawHostLogRateAt (extractHyper p.1) (extractDyn p.2) dep.sender t|
        ≤ 165 / 1000000 := by
      unfold PathSample.rawHostLogRateAt PathSample.hostSkewScale PathSample.hostWanderAmp
      rw [Fin.sum_univ_two]
      exact raw_clock_le_165_of_clockOk4 (PathSample.logNorm_pos _ _ _)
        (PathSample.logNorm_pos _ _ _) h1 t
    have hrC : |PathSample.ownDevLogRateAt (extractHyper p.1) (extractDyn p.2) none t|
        ≤ 165 / 1000000 := by
      unfold PathSample.ownDevLogRateAt PathSample.devSkewScale PathSample.devWanderAmp
      rw [Fin.sum_univ_two]
      exact raw_clock_le_165_of_clockOk4 (PathSample.logNorm_pos _ _ _)
        (PathSample.logNorm_pos _ _ _) h2 t
    have hrS : |PathSample.ownDevLogRateAt (extractHyper p.1) (extractDyn p.2) (some (dep.device r))
      t|
        ≤ 165 / 1000000 := by
      unfold PathSample.ownDevLogRateAt PathSample.devSkewScale PathSample.devWanderAmp
      rw [Fin.sum_univ_two]
      exact raw_clock_le_165_of_clockOk4 (PathSample.logNorm_pos _ _ _)
        (PathSample.logNorm_pos _ _ _) h3 t
    have hconv : ∀ α a b : ℝ, 0 < α → α < 1 → |a| ≤ 165 / 1000000 → |b| ≤ 165 / 1000000 →
        |α * a + (1 - α) * b| ≤ 165 / 1000000 := fun α a b hα0 hα1 ha hb => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hα0, abs_of_pos (sub_pos.mpr hα1)]
      have hma := mul_le_mul_of_nonneg_left ha hα0.le
      have hmb := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hα1.le)
      calc α * |a| + (1 - α) * |b| ≤ α * (165 / 1000000) + (1 - α) * (165 / 1000000) :=
        add_le_add hma hmb
        _ = 165 / 1000000 := by ring
    have hdh : PathSample.devHost dep (some (dep.device r)) = dep.sender := by
      unfold PathSample.devHost; exact hloc (dep.device r)
    refine ⟨(hclamp _).trans hrH, ?_, ?_⟩
    · exact (hclamp _).trans (hconv _ _ _ (sigmoid_pos _) (sigmoid_lt_one _) hrH hrC)
    · unfold PathSample.devLogRateAt; rw [hdh]
      exact (hclamp _).trans (hconv _ _ _ (sigmoid_pos _) (sigmoid_lt_one _) hrH hrS)
  set oneZ :=
    zAbelPos (fun c => min zScale (2 * zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))))
    cutsZZ zScale + 2 * zGtailHi (7 * zScale / 2)
  have h1 := prob_not_clockOk4_le (H := H) (R := R)
    (measurable_pi_apply (HyperCoord.hostSkewScaleG dep.sender))
    (measurable_pi_apply (HyperCoord.hostWanderAmpG dep.sender 0))
    (measurable_pi_apply (HyperCoord.hostWanderAmpG dep.sender 1))
    (measurable_pi_apply (DynCoord.hostLogRateG dep.sender))
    (hasLaw_infinitePi_eval hyperCoordLaw (.hostSkewScaleG dep.sender))
    (hasLaw_infinitePi_eval hyperCoordLaw (.hostWanderAmpG dep.sender 0))
    (hasLaw_infinitePi_eval hyperCoordLaw (.hostWanderAmpG dep.sender 1))
    (hasLaw_infinitePi_eval dynCoordLaw (.hostLogRateG dep.sender))
  have h2 := prob_not_clockOk4_le (H := H) (R := R)
    (measurable_pi_apply (HyperCoord.devSkewScaleG none))
    (measurable_pi_apply (HyperCoord.devWanderAmpG none 0))
    (measurable_pi_apply (HyperCoord.devWanderAmpG none 1))
    (measurable_pi_apply (DynCoord.devLogRateG none))
    (hasLaw_infinitePi_eval hyperCoordLaw (.devSkewScaleG none))
    (hasLaw_infinitePi_eval hyperCoordLaw (.devWanderAmpG none 0))
    (hasLaw_infinitePi_eval hyperCoordLaw (.devWanderAmpG none 1))
    (hasLaw_infinitePi_eval dynCoordLaw (.devLogRateG none))
  have h3 := prob_not_clockOk4_le (H := H) (R := R)
    (measurable_pi_apply (HyperCoord.devSkewScaleG (some (dep.device r))))
    (measurable_pi_apply (HyperCoord.devWanderAmpG (some (dep.device r)) 0))
    (measurable_pi_apply (HyperCoord.devWanderAmpG (some (dep.device r)) 1))
    (measurable_pi_apply (DynCoord.devLogRateG (some (dep.device r))))
    (hasLaw_infinitePi_eval hyperCoordLaw (.devSkewScaleG (some (dep.device r))))
    (hasLaw_infinitePi_eval hyperCoordLaw (.devWanderAmpG (some (dep.device r)) 0))
    (hasLaw_infinitePi_eval hyperCoordLaw (.devWanderAmpG (some (dep.device r)) 1))
    (hasLaw_infinitePi_eval dynCoordLaw (.devLogRateG (some (dep.device r))))
  have hnn : 0 ≤ zToR oneZ := by
    have h0 : 0 ≤ oneZ := add_nonneg (zAbelPos_nonneg
      (fun c => le_min zScale_pos_int.le (mul_nonneg (by norm_num) (zGtailHi_nonneg _)))
      zScale_pos_int.le) (mul_nonneg (by norm_num) (zGtailHi_nonneg _))
    exact div_nonneg (by exact_mod_cast h0) zScale_pos_real.le
  calc unifiedMeasure _ ≤ unifiedMeasure E1 + (unifiedMeasure E2 + unifiedMeasure E3) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ ENNReal.ofReal (zToR oneZ) + (ENNReal.ofReal (zToR oneZ) + ENNReal.ofReal (zToR oneZ)) :=
        add_le_add h1 (add_le_add h2 h3)
    _ = ENNReal.ofReal (zToR pClkZ) := by
        rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add hnn (add_nonneg hnn hnn)]
        congr 1; unfold pClkZ oneZ zToR; push_cast; ring

/-! ### 4.2.2 Host OS pause increment, arrival, and stationary busy-fraction (`elZ`) -/

def facZ : ℤ := zScale + (17 * ((eHiZ + em1HiZ + 1) / 2 - zScale) + 63) / 64

private theorem facZ_pos : 0 < facZ := by decide +kernel

private theorem facZ_nonneg_real : 0 ≤ zToR facZ :=
  div_nonneg (by exact_mod_cast facZ_pos.le) zScale_pos_real.le

def isHPInnerH [DecidableEq H] (h : H) : HyperCoord H R → Bool
  | .hostRegimeParam h' _ _ => !decide (h' = h)
  | .hostModGP h' _ => !decide (h' = h)
  | _ => true

def isHPInnerD [DecidableEq H] (h : H) : DynCoord H R → Bool
  | .hostPauseCells h' _ _ => !decide (h' = h)
  | _ => true

def hostPausedRawMTerm (q : PathSpace H R) (h : H) (u : Time) (k : ℤ) : ℝ :=
  let sw := q.1 (.swHostCells h); let lam := PathSample.hostSwRate q.1 h
  PathSample.hostPauseMean₁ q.1 h k
      * valueAfter (q.2 (.hostPauseCells h 0 k))
          (∫ v in (0 : ℝ)..u, if regimeIdxM sw lam v = k then hostPauseRateM q.1 h 0 k v else 0)
    + PathSample.hostPauseMean₂ q.1 h k
      * valueAfter (q.2 (.hostPauseCells h 1 k))
          (∫ v in (0 : ℝ)..u, if regimeIdxM sw lam v = k then hostPauseRateM q.1 h 1 k v else 0)

def lp_hostPausedRawM (q : PathSpace H R) (h : H) (u : Time) : ℝ :=
  let m := regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) u
  ∑ k ∈ Finset.Icc (min 0 m) (max 0 m), hostPausedRawMTerm q h u k

theorem hostPausedRawM_extract (p : UnifiedSpace H R) (h : H) (u : Time) :
    lp_hostPausedRawM (extractPaths p) h u
        = hostPausedRaw (extractHyper p.1) (extractDyn p.2) h u := by
  set θ := extractHyper p.1; set ω := extractDyn p.2
  have hreg := extractRegular p.1 p.2
  have hrm : ∀ v, regimeIdxM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) v
      = regimeIdx (θ (.swHostCells h)) (PathSample.hostSwRate θ h) v := fun v => by
    unfold regimeIdxM regimeIdx
    change ⌊valueAfter (pausedPath (p.1 (.swHostCells h))) _⌋
      = ⌊pausedPath (p.1 (.swHostCells h)) _⌋
    rw [valueAfter_eq (pausedPath_rightContinuous _ _)]
  have hrate : ∀ ph k v, hostPauseRateM θ h ph k v = hostPauseRate θ h ph k v := fun ph k v => by
    unfold hostPauseRateM hostPauseRate hostBlockLoadM PathSample.hostBlockLoad hostGPM
      PathSample.hostGP
    have h0 : valueAfter (θ (.hostModGP h 0)) (v / PathSample.logNorm (Real.log 120) (3 / 5)
        (θ (.hostModTimeG h 0))) = θ (.hostModGP h 0) (v / PathSample.logNorm (Real.log 120) (3 / 5)
        (θ (.hostModTimeG h 0))) :=
      valueAfter_eq (hreg.hostMod_cont h 0).continuousAt.continuousWithinAt
    have h1 : valueAfter (θ (.hostModGP h 1)) (v / PathSample.logNorm (Real.log 120) (3 / 5)
        (θ (.hostModTimeG h 1))) = θ (.hostModGP h 1) (v / PathSample.logNorm (Real.log 120) (3 / 5)
        (θ (.hostModTimeG h 1))) :=
      valueAfter_eq (hreg.hostMod_cont h 1).continuousAt.continuousWithinAt
    simp only [h0, h1]
  change lp_hostPausedRawM (θ, ω) h u = hostPausedRaw θ ω h u
  unfold lp_hostPausedRawM hostPausedRawMTerm hostPausedRaw switchedCoxRaw
  dsimp only; rw [hrm u]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp0 : ∀ v, valueAfter (ω (.hostPauseCells h 0 k)) v = ω (.hostPauseCells h 0 k) v :=
    fun v => valueAfter_eq (pausedPath_rightContinuous _ v)
  have hp1 : ∀ v, valueAfter (ω (.hostPauseCells h 1 k)) v = ω (.hostPauseCells h 1 k) v :=
    fun v => valueAfter_eq (pausedPath_rightContinuous _ v)
  rw [hp0, hp1]
  have hI0 : (∫ v in (0 : ℝ)..u, if regimeIdxM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) v
    = k
        then hostPauseRateM θ h 0 k v else 0)
      = regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (hostPauseRate θ h 0) k u := by
    unfold regimeCumIntensity
    exact intervalIntegral.integral_congr fun v _ => by rw [hrm v, hrate]
  have hI1 : (∫ v in (0 : ℝ)..u, if regimeIdxM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) v
    = k
        then hostPauseRateM θ h 1 k v else 0)
      = regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (hostPauseRate θ h 1) k u := by
    unfold regimeCumIntensity
    exact intervalIntegral.integral_congr fun v _ => by rw [hrm v, hrate]
  rw [hI0, hI1]; unfold hostPauseRate; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]

private theorem measurable_hostPauseRateM' (h : H) (ph : Fin 2) (k : ℤ) :
    Measurable fun r : PathSpace H R × Time => hostPauseRateM r.1.1 h ph k r.2 := by
  have hm_tanh : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hm_gp : ∀ idx : Fin 4, Measurable fun r : PathSpace H R × Time =>
      hostGPM r.1.1 h idx r.2 := fun idx =>
    lp_measurable_valueAfter_of
      ((measurable_pi_apply (HyperCoord.hostModGP h idx)).comp (measurable_fst.comp measurable_fst))
      (measurable_snd.div ((lp_measurable_logNorm _ _).comp
        ((measurable_pi_apply (HyperCoord.hostModTimeG h idx)).comp
          (measurable_fst.comp measurable_fst))))
  have hm_a : ∀ j : Fin 2, Measurable fun r : PathSpace H R × Time =>
      if j = 0 then
        (-7 + (3 / 2) * PathSample.xiOs r.1.1 h + (2 / 5) * r.1.1 (.hostRegimeParam h 0 k))
        + sigmoid ((1 / 2) * r.1.1 (.hostRegimeParam h 1 k)) * Real.tanh (hostGPM r.1.1 h 0 r.2)
      else
        (-65 / 10 + 2 * PathSample.xiNet r.1.1 h + (2 / 5) * r.1.1 (.hostRegimeParam h 2 k))
        + sigmoid ((1 / 2) * r.1.1 (.hostRegimeParam h 3 k)) * Real.tanh (hostGPM r.1.1 h 1 r.2) :=
            fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte]
      exact ((measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.xiHostOs h)).comp
          (measurable_fst.comp measurable_fst)))).add
        (measurable_const.mul ((measurable_pi_apply (HyperCoord.hostRegimeParam h 0 k)).comp
          (measurable_fst.comp measurable_fst)))).add
        ((continuous_sigmoid.measurable.comp (measurable_const.mul
          ((measurable_pi_apply (HyperCoord.hostRegimeParam h 1 k)).comp
            (measurable_fst.comp measurable_fst)))).mul (hm_tanh.comp (hm_gp 0)))
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff]
      have hnet : Measurable fun r : PathSpace H R × Time => PathSample.xiNet r.1.1 h :=
        (measurable_const.mul ((measurable_pi_apply HyperCoord.xiGlobalNet).comp
          (measurable_fst.comp measurable_fst))).add
        (measurable_const.mul ((measurable_pi_apply (HyperCoord.xiHostNet h)).comp
          (measurable_fst.comp measurable_fst)))
      exact ((measurable_const.add (measurable_const.mul hnet)).add
        (measurable_const.mul ((measurable_pi_apply (HyperCoord.hostRegimeParam h 2 k)).comp
          (measurable_fst.comp measurable_fst)))).add
        ((continuous_sigmoid.measurable.comp (measurable_const.mul
          ((measurable_pi_apply (HyperCoord.hostRegimeParam h 3 k)).comp
            (measurable_fst.comp measurable_fst)))).mul (hm_tanh.comp (hm_gp 1)))
  have hm_load : Measurable fun r : PathSpace H R × Time => hostBlockLoadM r.1.1 h k r.2 0 := by
    unfold hostBlockLoadM softmaxLoad
    exact measurable_const.mul ((Real.continuous_exp.measurable.comp (hm_a 0)).div
      (measurable_const.add (Finset.measurable_sum Finset.univ fun j _ =>
        Real.continuous_exp.measurable.comp (hm_a j))))
  have hm_w : Measurable fun r : PathSpace H R × Time => PathSample.hostPauseWeight r.1.1 h k :=
    continuous_sigmoid.measurable.comp (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.hostRegimeParam h 6 k)).comp
        (measurable_fst.comp measurable_fst))))
  have hm_m1 : Measurable fun r : PathSpace H R × Time => PathSample.hostPauseMean₁ r.1.1 h k :=
    Real.continuous_exp.measurable.comp ((measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.xiHostOs h)).comp
        (measurable_fst.comp measurable_fst)))).add
      (measurable_const.mul ((measurable_pi_apply (HyperCoord.hostRegimeParam h 4 k)).comp
        (measurable_fst.comp measurable_fst))))
  have hm_m2 : Measurable fun r : PathSpace H R × Time => PathSample.hostPauseMean₂ r.1.1 h k :=
    Real.continuous_exp.measurable.comp ((measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.xiHostOs h)).comp
        (measurable_fst.comp measurable_fst)))).add
      (measurable_const.mul ((measurable_pi_apply (HyperCoord.hostRegimeParam h 5 k)).comp
        (measurable_fst.comp measurable_fst))))
  unfold hostPauseRateM
  have hm_num : Measurable fun r : PathSpace H R × Time =>
      (if ph = 0 then PathSample.hostPauseWeight r.1.1 h k else 1
        - PathSample.hostPauseWeight r.1.1 h k)
        * hostBlockLoadM r.1.1 h k r.2 0 := by
    by_cases hph : ph = 0
    · simp only [hph, ↓reduceIte]; exact hm_w.mul hm_load
    · simp only [hph, ↓reduceIte]; exact (measurable_const.sub hm_w).mul hm_load
  exact hm_num.div ((hm_w.mul hm_m1).add ((measurable_const.sub hm_w).mul hm_m2))

private theorem measurable_hostPauseCumM (h : H) (ph : Fin 2) (k : ℤ) (u : Time) :
    Measurable fun q : PathSpace H R =>
      ∫ v in (0 : ℝ)..u, if regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) v = k
        then hostPauseRateM q.1 h ph k v else 0 := by
  have hm_sw : @Measurable (PathSpace H R × Time) (Time → ℝ) _ MeasurableSpace.pi
      (fun r => r.1.1 (.swHostCells h)) :=
    (measurable_pi_apply (HyperCoord.swHostCells h)).comp (measurable_fst.comp measurable_fst)
  have hm_lam : Measurable fun r : PathSpace H R × Time => PathSample.hostSwRate r.1.1 h :=
    (lp_measurable_logNorm _ _).comp
      ((measurable_pi_apply (HyperCoord.swHostRateG h)).comp (measurable_fst.comp measurable_fst))
  have hm_reg : Measurable fun r : PathSpace H R × Time =>
      regimeIdxM (r.1.1 (.swHostCells h)) (PathSample.hostSwRate r.1.1 h) r.2 :=
    Int.measurable_floor.comp (lp_measurable_valueAfter_of hm_sw (hm_lam.mul measurable_snd))
  have hm_int : Measurable fun r : PathSpace H R × Time =>
      if regimeIdxM (r.1.1 (.swHostCells h)) (PathSample.hostSwRate r.1.1 h) r.2 = k
      then hostPauseRateM r.1.1 h ph k r.2 else 0 :=
    (measurable_hostPauseRateM' h ph k).ite ((measurableSet_singleton k).preimage hm_reg)
      measurable_const
  rcases le_total (0 : ℝ) u with hu | hu
  · have heq : (fun q : PathSpace H R =>
          ∫ v in (0 : ℝ)..u, if regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) v
            = k
            then hostPauseRateM q.1 h ph k v else 0)
        = fun q => ∫ v in Set.Ioc (0 : ℝ) u,
            if regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) v = k
            then hostPauseRateM q.1 h ph k v else 0 :=
      funext fun q => intervalIntegral.integral_of_le hu
    rw [heq]; exact hm_int.stronglyMeasurable.integral_prod_right'.measurable
  · have heq : (fun q : PathSpace H R =>
          ∫ v in (0 : ℝ)..u, if regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) v
            = k
            then hostPauseRateM q.1 h ph k v else 0)
        = fun q => -(∫ v in Set.Ioc u 0,
            if regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) v = k
            then hostPauseRateM q.1 h ph k v else 0) :=
      funext fun q => intervalIntegral.integral_of_ge hu
    rw [heq]; exact hm_int.stronglyMeasurable.integral_prod_right'.measurable.neg

private theorem measurable_hostPausedRawMTerm (h : H) (u : Time) (k : ℤ) :
    Measurable fun q : PathSpace H R => hostPausedRawMTerm q h u k := by
  unfold hostPausedRawMTerm
  have hm1 : Measurable fun q : PathSpace H R => PathSample.hostPauseMean₁ q.1 h k :=
    Real.continuous_exp.measurable.comp ((measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.xiHostOs h)).comp measurable_fst))).add
      (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 4 k)).comp measurable_fst)))
  have hm2 : Measurable fun q : PathSpace H R => PathSample.hostPauseMean₂ q.1 h k :=
    Real.continuous_exp.measurable.comp ((measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.xiHostOs h)).comp measurable_fst))).add
      (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 5 k)).comp measurable_fst)))
  have hX0 : @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.2 (.hostPauseCells h 0 k)) :=
    (measurable_pi_apply (DynCoord.hostPauseCells h 0 k)).comp measurable_snd
  have hX1 : @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.2 (.hostPauseCells h 1 k)) :=
    (measurable_pi_apply (DynCoord.hostPauseCells h 1 k)).comp measurable_snd
  have hp0 := lp_measurable_valueAfter_of hX0 (measurable_hostPauseCumM h 0 k u)
  have hp1 := lp_measurable_valueAfter_of hX1 (measurable_hostPauseCumM h 1 k u)
  exact (hm1.mul hp0).add (hm2.mul hp1)

theorem lp_measurable_hostPausedRawM (h : H) (u : Time) :
    Measurable fun q : PathSpace H R => lp_hostPausedRawM q h u := by
  have hm_sw : @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.1 (.swHostCells h)) :=
    (measurable_pi_apply (HyperCoord.swHostCells h)).comp measurable_fst
  have hm_lam : Measurable fun q : PathSpace H R => PathSample.hostSwRate q.1 h :=
    (lp_measurable_logNorm _ _).comp
      ((measurable_pi_apply (HyperCoord.swHostRateG h)).comp measurable_fst)
  have hm_reg_u : Measurable fun q : PathSpace H R =>
      regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) u :=
    Int.measurable_floor.comp (lp_measurable_valueAfter_of hm_sw (hm_lam.mul measurable_const))
  have hm_sum : Measurable fun p : ℤ × PathSpace H R =>
      ∑ k ∈ Finset.Icc (min 0 p.1) (max 0 p.1), hostPausedRawMTerm p.2 h u k :=
    measurable_from_prod_countable_right fun m =>
      Finset.measurable_sum (Finset.Icc (min 0 m) (max 0 m)) fun k _ =>
        measurable_hostPausedRawMTerm h u k
  have hcomp : (fun q : PathSpace H R => lp_hostPausedRawM q h u)
      = (fun p : ℤ × PathSpace H R =>
          ∑ k ∈ Finset.Icc (min 0 p.1) (max 0 p.1), hostPausedRawMTerm p.2 h u k)
        ∘ (fun q : PathSpace H R =>
          (regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) u, q)) := rfl
  rw [hcomp]
  exact hm_sum.comp (hm_reg_u.prodMk measurable_id)

private theorem measurable_hostPausedRaw (h : H) (t : Time) :
    Measurable fun p : UnifiedSpace H R =>
      hostPausedRaw (extractHyper p.1) (extractDyn p.2) h t := by
  have heq : (fun p : UnifiedSpace H R => hostPausedRaw (extractHyper p.1) (extractDyn p.2) h t)
      = (fun q => lp_hostPausedRawM q h t) ∘ extractPaths :=
    funext fun p => (hostPausedRawM_extract p h t).symm
  rw [heq]
  exact (lp_measurable_hostPausedRawM h t).comp measurable_extract

private theorem hostBlockLoad_le_exp (θ : HyperPaths H R) (h : H) (m : ℤ) (t : Time) :
    PathSample.hostBlockLoad θ h m t 0
      ≤ (1 / 4) * Real.exp ((-7 + (3 / 2) * PathSample.xiOs θ h
            + (2 / 5) * θ (.hostRegimeParam h 0 m))
          + sigmoid ((1 / 2) * θ (.hostRegimeParam h 1 m))
              * Real.tanh (PathSample.hostGP θ h 0 t)) := by
  unfold PathSample.hostBlockLoad
  exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 0) (by norm_num)

private theorem hostPauseRate_props' (θ : HyperPaths H R) (h : H)
    (hreg : ∀ idx : Fin 4, Continuous (θ (.hostModGP h idx)))
    (ph : Fin 2) (m : ℤ) :
    Continuous (hostPauseRate θ h ph m)
      ∧ (∀ u, 0 ≤ hostPauseRate θ h ph m u)
      ∧ ∃ M, ∀ u, hostPauseRate θ h ph m u ≤ M := by
  have hμ : 0 < PathSample.hostPauseWeight θ h m * PathSample.hostPauseMean₁ θ h m
      + (1 - PathSample.hostPauseWeight θ h m) * PathSample.hostPauseMean₂ θ h m := by
    have hw0 := sigmoid_pos (3 / 2 + (1 / 2) * θ (.hostRegimeParam h 6 m))
    have hw1 := sigmoid_lt_one (3 / 2 + (1 / 2) * θ (.hostRegimeParam h 6 m))
    have hm1 := PathSample.logNorm_pos (Real.log (2 / 1000) + (3 / 5) * PathSample.xiOs θ h) (2 / 5)
      (θ (.hostRegimeParam h 4 m))
    have hm2 := PathSample.logNorm_pos (Real.log (12 / 1000) + (3 / 5)
      * PathSample.xiOs θ h) (2 / 5)
      (θ (.hostRegimeParam h 5 m))
    unfold PathSample.hostPauseWeight PathSample.hostPauseMean₁ PathSample.hostPauseMean₂
    nlinarith
  have hc_tanh : Continuous Real.tanh := by
    have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  have hc_load : Continuous fun u => PathSample.hostBlockLoad θ h m u 0 := by
    unfold PathSample.hostBlockLoad softmaxLoad PathSample.hostGP
    have hc_gp : ∀ idx : Fin 4, Continuous fun u : Time =>
        θ (.hostModGP h idx) (u / PathSample.logNorm (Real.log 120) (3 / 5)
          (θ (.hostModTimeG h idx))) := fun idx =>
      show Continuous ((fun v => θ (.hostModGP h idx) v) ∘ fun u : Time =>
          u / PathSample.logNorm (Real.log 120) (3 / 5) (θ (.hostModTimeG h idx))) from
        (hreg idx).comp (continuous_id'.div_const _)
    have hc0 : Continuous fun u => Real.exp ((-7 + (3 / 2) * PathSample.xiOs θ h
        + (2 / 5) * θ (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 1 m))
          * Real.tanh (θ (.hostModGP h 0) (u / PathSample.logNorm (Real.log 120) (3 / 5)
            (θ (.hostModTimeG h 0))))) :=
      Real.continuous_exp.comp
        (continuous_const.add (continuous_const.mul (hc_tanh.comp (hc_gp 0))))
    have hc1 : Continuous fun u => Real.exp ((-65 / 10 + 2 * PathSample.xiNet θ h
        + (2 / 5) * θ (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 3 m))
          * Real.tanh (θ (.hostModGP h 1) (u / PathSample.logNorm (Real.log 120) (3 / 5)
            (θ (.hostModTimeG h 1))))) :=
      Real.continuous_exp.comp
        (continuous_const.add (continuous_const.mul (hc_tanh.comp (hc_gp 1))))
    refine continuous_const.mul (hc0.div ?_ fun u => ?_)
    · simp_rw [Fin.sum_univ_two]; exact continuous_const.add (hc0.add hc1)
    · rw [Fin.sum_univ_two]; positivity
  have hw0 : 0 ≤ (if ph = 0 then PathSample.hostPauseWeight θ h m
      else 1 - PathSample.hostPauseWeight θ h m) := by
    unfold PathSample.hostPauseWeight; split_ifs
    · exact (sigmoid_pos _).le
    · linarith [sigmoid_lt_one (3 / 2 + (1 / 2) * θ (.hostRegimeParam h 6 m))]
  have hw1 : (if ph = 0 then PathSample.hostPauseWeight θ h m
      else 1 - PathSample.hostPauseWeight θ h m) ≤ 1 := by
    unfold PathSample.hostPauseWeight; split_ifs
    · exact (sigmoid_lt_one _).le
    · linarith [sigmoid_pos (3 / 2 + (1 / 2) * θ (.hostRegimeParam h 6 m))]
  refine ⟨(continuous_const.mul hc_load).div_const _, fun u => ?_,
    (1 / 4) / (PathSample.hostPauseWeight θ h m * PathSample.hostPauseMean₁ θ h m
      + (1 - PathSample.hostPauseWeight θ h m) * PathSample.hostPauseMean₂ θ h m), fun u => ?_⟩
  · exact div_nonneg (mul_nonneg hw0 (mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le)) hμ.le
  · have hl : PathSample.hostBlockLoad θ h m u 0 ≤ 1 / 4 := by
      unfold PathSample.hostBlockLoad
      have hsum := sum_softmaxLoad_lt_one (fun j : Fin 2 => if j = 0 then
        (-7 + (3 / 2) * PathSample.xiOs θ h + (2 / 5) * θ (.hostRegimeParam h 0 m))
          + sigmoid ((1 / 2) * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP θ h 0 u)
        else (-65 / 10 + 2 * PathSample.xiNet θ h + (2 / 5) * θ (.hostRegimeParam h 2 m))
          + sigmoid ((1 / 2) * θ (.hostRegimeParam h 3 m)) * Real.tanh (PathSample.hostGP θ h 1 u))
      have h1 := softmaxLoad_pos (fun j : Fin 2 => if j = 0 then
        (-7 + (3 / 2) * PathSample.xiOs θ h + (2 / 5) * θ (.hostRegimeParam h 0 m))
          + sigmoid ((1 / 2) * θ (.hostRegimeParam h 1 m)) * Real.tanh (PathSample.hostGP θ h 0 u)
        else (-65 / 10 + 2 * PathSample.xiNet θ h + (2 / 5) * θ (.hostRegimeParam h 2 m))
          + sigmoid ((1 / 2) * θ (.hostRegimeParam h 3 m))
            * Real.tanh (PathSample.hostGP θ h 1 u)) 1
      rw [Fin.sum_univ_two] at hsum; linarith
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le) hw1 |>.trans hl)
        hμ.le

private theorem hostPaused_inner_bounds [DecidableEq H] (h : H)
    (x : HyperSub H R (isHPInnerH h) true × DynSub H R (isHPInnerD h) true)
    {s t : Time} (hst : s ≤ t) :
    let xi := x.1 ⟨.xiHostOs h, rfl⟩
    let P := isHPInnerH (R := R) h; let Q := isHPInnerD (R := R) h
    let raw := fun y => hostPausedRaw (extractHyper (mergeUnified P Q (x, y)).1)
      (extractDyn (mergeUnified P Q (x, y)).2) h
    (∫⁻ y, ENNReal.ofReal (raw y t - raw y s) ∂unifiedSubMeasure P Q false
      ≤ ENNReal.ofReal ((t - s) * (zToR facZ / 4) * Real.exp (-7 + 8 / 100 + (3 / 2) * xi)))
    ∧ (unifiedSubMeasure P Q false {y | 0 < raw y t - raw y s}
      ≤ ENNReal.ofReal ((t - s) * (zToR facZ / 4) * 584
          * Real.exp (-7 + 16 / 100 + (9 / 10) * xi))) := by
  intro xi P Q raw
  set sw : Time → ℝ := pausedPath (x.1 ⟨.swHostCells h, rfl⟩)
  set lam : ℝ := PathSample.logNorm (Real.log (1 / 300)) 1 (x.1 ⟨.swHostRateG h, rfl⟩)
  set τ0 : ℝ := PathSample.logNorm (Real.log 120) (3 / 5) (x.1 ⟨.hostModTimeG h 0, rfl⟩)
  have hlam : 0 < lam := PathSample.logNorm_pos _ _ _
  have hsw0 : sw 0 = 0 := pausedPath_zero _
  have hswm : Monotone sw := pausedPath_monotone _
  set mLo := min (min 0 (regimeIdx sw lam s)) (min 0 (regimeIdx sw lam t))
  set mHi := max (max 0 (regimeIdx sw lam s)) (max 0 (regimeIdx sw lam t))
  set S : Finset ℤ := Finset.Icc mLo mHi
  have hS_s : Finset.Icc (min 0 (regimeIdx sw lam s)) (max 0 (regimeIdx sw lam s)) ⊆ S :=
    Finset.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
  have hS_t : Finset.Icc (min 0 (regimeIdx sw lam t)) (max 0 (regimeIdx sw lam t)) ⊆ S :=
    Finset.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
  let θOf : HyperSub H R P false → HyperPaths H R := fun yH => extractHyper (mergePi P (x.1, yH))
  have hθ_cont : ∀ yH (idx : Fin 4), Continuous (θOf yH (.hostModGP h idx)) := fun yH idx => by
    simp only [θOf, extractHyper, extractHyperCoord]; exact continuous_stationaryPath 1 1 _
  have hsw_eq : ∀ yH, θOf yH (.swHostCells h) = sw := fun yH => by
    simp [θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH, sw]
  have hlam_eq : ∀ yH, PathSample.hostSwRate (θOf yH) h = lam := fun yH => by
    simp [PathSample.hostSwRate, θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH, lam]
  have hxi_eq : ∀ yH, PathSample.xiOs (θOf yH) h = xi := fun yH => by
    simp [PathSample.xiOs, θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH, xi]
  have hτ0_eq : ∀ yH, PathSample.logNorm (Real.log 120) (3 / 5) (θOf yH (.hostModTimeG h 0)) = τ0 :=
      fun yH => by
    simp [θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH, τ0]
  have hI_diff : ∀ yH ph m,
      regimeCumIntensity sw lam (hostPauseRate (θOf yH) h ph) m t
        - regimeCumIntensity sw lam (hostPauseRate (θOf yH) h ph) m s
      = ∫ u in s..t, if regimeIdx sw lam u = m then hostPauseRate (θOf yH) h ph m u else 0 :=
          fun yH ph m => by
    have hp := hostPauseRate_props' (θOf yH) h (hθ_cont yH) ph m
    exact regimeCumIntensity_sub hswm hlam.le m hp.1 hp.2.1 hp.2.2.choose_spec s t
  have hI_le : ∀ yH ph m,
      regimeCumIntensity sw lam (hostPauseRate (θOf yH) h ph) m s
        ≤ regimeCumIntensity sw lam (hostPauseRate (θOf yH) h ph) m t := fun yH ph m => by
    have hdiff := hI_diff yH ph m
    have hnn : 0 ≤ ∫ u in s..t, if regimeIdx sw lam u
      = m then hostPauseRate (θOf yH) h ph m u else 0 :=
      intervalIntegral.integral_nonneg hst fun u _ => by
        split_ifs
        · exact (hostPauseRate_props' (θOf yH) h (hθ_cont yH) ph m).2.1 u
        · exact le_rfl
    linarith
  have hraw_diff : ∀ yH yD,
      raw (yH, yD) t - raw (yH, yD) s
      = ∑ m ∈ S, (PathSample.hostPauseMean₁ (θOf yH) h m
            * (pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate (θOf yH) h 0) m t)
              - pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate (θOf yH) h 0) m s))
          + PathSample.hostPauseMean₂ (θOf yH) h m
            * (pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate (θOf yH) h 1) m t)
              - pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate (θOf yH) h 1) m s))) := fun yH yD => by
    have hp0 : ∀ m, (extractDyn (mergeUnified P Q (x, (yH, yD))).2) (.hostPauseCells h 0 m)
        = pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩) := fun m => by
      simp [extractDyn, extractDynCoord, mergeUnified, mergePi, Q, isHPInnerD]
    have hp1 : ∀ m, (extractDyn (mergeUnified P Q (x, (yH, yD))).2) (.hostPauseCells h 1 m)
        = pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩) := fun m => by
      simp [extractDyn, extractDynCoord, mergeUnified, mergePi, Q, isHPInnerD]
    have h1 := switchedCoxRaw_eq_sum hsw0 hswm hlam.le
      (hostPauseRate (θOf yH) h 0) (hostPauseRate (θOf yH) h 1)
      (PathSample.hostPauseMean₁ (θOf yH) h) (PathSample.hostPauseMean₂ (θOf yH) h)
      (path₁ := fun m => pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩))
      (path₂ := fun m => pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩))
      (fun m => pausedPath_zero _) (fun m => pausedPath_zero _) hS_t
    have h2 := switchedCoxRaw_eq_sum hsw0 hswm hlam.le
      (hostPauseRate (θOf yH) h 0) (hostPauseRate (θOf yH) h 1)
      (PathSample.hostPauseMean₁ (θOf yH) h) (PathSample.hostPauseMean₂ (θOf yH) h)
      (path₁ := fun m => pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩))
      (path₂ := fun m => pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩))
      (fun m => pausedPath_zero _) (fun m => pausedPath_zero _) hS_s
    have hraw_eq : ∀ u, raw (yH, yD) u = switchedCoxRaw sw lam
        (hostPauseRate (θOf yH) h 0) (hostPauseRate (θOf yH) h 1)
        (PathSample.hostPauseMean₁ (θOf yH) h) (PathSample.hostPauseMean₂ (θOf yH) h)
        (fun m => pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩))
        (fun m => pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)) u := fun u => by
      change switchedCoxRaw (θOf yH (.swHostCells h)) (PathSample.hostSwRate (θOf yH) h)
        (hostPauseRate (θOf yH) h 0) (hostPauseRate (θOf yH) h 1)
        (PathSample.hostPauseMean₁ (θOf yH) h) (PathSample.hostPauseMean₂ (θOf yH) h)
        (fun m => (extractDyn (mergeUnified P Q (x, (yH, yD))).2) (.hostPauseCells h 0 m))
        (fun m => (extractDyn (mergeUnified P Q (x, (yH, yD))).2) (.hostPauseCells h 1 m)) u = _
      rw [hsw_eq yH, hlam_eq yH]; simp only [hp0, hp1]
    rw [hraw_eq t, hraw_eq s, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hm_raw' : Measurable fun y : HyperSub H R P false × DynSub H R Q false =>
      raw y t - raw y s :=
    ((measurable_hostPausedRaw h t).sub (measurable_hostPausedRaw h s)).comp
      ((mp_mergeUnified P Q).measurable.comp (measurable_const.prodMk measurable_id))
  have hm_tanh : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hreg_meas : Measurable (fun u : Time => regimeIdx sw lam u) :=
    Int.measurable_floor.comp
      ((pausedPath_monotone _).measurable.comp (measurable_const.mul measurable_id))
  -- Define B1, B2 as Finset sums over S (so manifestly measurable and exact on Set.Ioc s t!)
  let b1m : ℤ → HyperSub H R P false → Time → ℝ := fun m yH u =>
    let g0 : ℝ := yH ⟨.hostRegimeParam h 0 m, by simp [P, isHPInnerH]⟩
    let g1 : ℝ := yH ⟨.hostRegimeParam h 1 m, by simp [P, isHPInnerH]⟩
    let w0 : ℝ := stationaryPath 1 1
      (yH ⟨.hostModGP h 0, by simp [P, isHPInnerH]⟩ : ℝ≥0 → ℝ) (u / τ0)
    (1 / 4) * Real.exp ((-7 + (3 / 2) * xi + (2 / 5) * g0) + sigmoid ((1 / 2) * g1) * Real.tanh w0)
  let b2m : ℤ → HyperSub H R P false → Time → ℝ := fun m yH u =>
    let g4 : ℝ := yH ⟨.hostRegimeParam h 4 m, by simp [P, isHPInnerH]⟩
    let g5 : ℝ := yH ⟨.hostRegimeParam h 5 m, by simp [P, isHPInnerH]⟩
    b1m m yH u * (500 * Real.exp (-((3 / 5) * xi + (2 / 5) * g4))
      + (1000 / 12) * Real.exp (-((3 / 5) * xi + (2 / 5) * g5)))
  set B1 : HyperSub H R P false → Time → ℝ := fun yH u =>
    ∑ m ∈ S, if regimeIdx sw lam u = m then b1m m yH u else 0
  set B2 : HyperSub H R P false → Time → ℝ := fun yH u =>
    ∑ m ∈ S, if regimeIdx sw lam u = m then b2m m yH u else 0
  have hm_b1m : ∀ m : ℤ, Measurable fun q : HyperSub H R P false × Time => b1m m q.1 q.2 :=
      fun m => by
    set c0 : {c // P c = false} := ⟨.hostRegimeParam h 0 m, by simp [P, isHPInnerH]⟩
    set c1 : {c // P c = false} := ⟨.hostRegimeParam h 1 m, by simp [P, isHPInnerH]⟩
    set cw : {c // P c = false} := ⟨.hostModGP h 0, by simp [P, isHPInnerH]⟩
    have hmw : Measurable fun q : HyperSub H R P false × Time =>
        stationaryPath 1 1 (q.1 cw : ℝ≥0 → ℝ) (q.2 / τ0) :=
      show Measurable ((fun p : (ℝ≥0 → ℝ) × ℝ => stationaryPath 1 1 p.1 p.2) ∘
          fun q : HyperSub H R P false × Time => ((q.1 cw : ℝ≥0 → ℝ), q.2 / τ0)) from
        (measurable_stationaryPath_uncurry 1 1).comp
          (((measurable_pi_apply cw).comp measurable_fst).prodMk (measurable_snd.div_const τ0))
    exact measurable_const.mul (Real.continuous_exp.measurable.comp (Measurable.add
      (measurable_const.add (measurable_const.mul ((measurable_pi_apply c0).comp measurable_fst)))
      ((continuous_sigmoid.measurable.comp (measurable_const.mul
        ((measurable_pi_apply c1).comp measurable_fst))).mul (hm_tanh.comp hmw))))
  have hm_B1 : Measurable fun q : HyperSub H R P false × Time => ENNReal.ofReal (B1 q.1 q.2) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum S fun m _ =>
      (hm_b1m m).ite ((measurableSet_singleton m).preimage (hreg_meas.comp measurable_snd))
        measurable_const)
  have hm_B2 : Measurable fun q : HyperSub H R P false × Time => ENNReal.ofReal (B2 q.1 q.2) := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum S fun m _ => ?_)
    set c4 : {c // P c = false} := ⟨.hostRegimeParam h 4 m, by simp [P, isHPInnerH]⟩
    set c5 : {c // P c = false} := ⟨.hostRegimeParam h 5 m, by simp [P, isHPInnerH]⟩
    have hm_f : Measurable fun q : HyperSub H R P false × Time => b2m m q.1 q.2 :=
      (hm_b1m m).mul ((measurable_const.mul (Real.continuous_exp.measurable.comp
        ((measurable_const.add
          (measurable_const.mul ((measurable_pi_apply c4).comp measurable_fst))).neg))).add
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          ((measurable_const.add
            (measurable_const.mul ((measurable_pi_apply c5).comp measurable_fst))).neg))))
    exact hm_f.ite ((measurableSet_singleton m).preimage (hreg_meas.comp measurable_snd))
      measurable_const
  have hb1m_int : ∀ (m : ℤ) (u : Time), ∫⁻ yH, ENNReal.ofReal (b1m m yH u) ∂hyperSubMeasure P false
      ≤ ENNReal.ofReal ((zToR facZ / 4) * Real.exp (-7 + 8 / 100 + (3 / 2) * xi)) := fun m u => by
    set c0 : {c // P c = false} := ⟨.hostRegimeParam h 0 m, by simp [P, isHPInnerH]⟩
    set c1 : {c // P c = false} := ⟨.hostRegimeParam h 1 m, by simp [P, isHPInnerH]⟩
    set cw : {c // P c = false} := ⟨.hostModGP h 0, by simp [P, isHPInnerH]⟩
    have hne01 : c0 ≠ c1 := fun heq => by have := congrArg Subtype.val heq; cases this
    have hne0w : c0 ≠ cw := fun heq => by have := congrArg Subtype.val heq; cases this
    have hne1w : c1 ≠ cw := fun heq => by have := congrArg Subtype.val heq; cases this
    let μP := fun c : {c // P c = false} => hyperCoordLaw c.1
    have hμ0 : HasLaw (fun yH : HyperSub H R P false => (yH c0 : ℝ)) (gaussianReal 0 1)
        (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP c0
    have hμ1 : HasLaw (fun yH : HyperSub H R P false => (yH c1 : ℝ)) (gaussianReal 0 1)
        (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP c1
    have hμw : HasLaw (fun yH : HyperSub H R P false => stationaryPath 1 1 (yH cw : ℝ≥0
      → ℝ) (u / τ0))
        (gaussianReal 0 1) (hyperSubMeasure P false) := by
      have hw0 := hasLaw_infinitePi_eval μP cw
      have hev := stationaryPath_eval_hasLaw (u / τ0)
      refine
        ⟨((measurable_stationaryPath_apply 1 1 (u / τ0)).comp
        (measurable_pi_apply cw)).aemeasurable, ?_⟩
      change (Measure.infinitePi μP).map ((fun y => stationaryPath 1 1 y (u / τ0)) ∘ fun yH =>
        yH cw) = _
      rw [← Measure.map_map (measurable_stationaryPath_apply 1 1 (u / τ0)) (measurable_pi_apply cw),
        hw0.map_eq]; exact hev.map_eq
    have hind_all := iIndepFun_infinitePi (P := μP) (X := fun _ => id) (fun _ => measurable_id)
    have hind1w : IndepFun (fun yH : HyperSub H R P false => (yH c1 : ℝ))
        (fun yH => stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (u / τ0)) (hyperSubMeasure P false) :=
      (hind_all.indepFun hne1w).comp measurable_id (measurable_stationaryPath_apply 1 1 (u / τ0))
    have hlaw1w : HasLaw (fun yH : HyperSub H R P false =>
        ((yH c1 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (u / τ0)))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) (hyperSubMeasure P false) :=
      ⟨hμ1.aemeasurable.prodMk hμw.aemeasurable, by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hμ1.aemeasurable hμw.aemeasurable).mp hind1w,
          hμ1.map_eq, hμw.map_eq]⟩
    have hdisj : Disjoint ({c0} : Set {c // P c = false}) {c1, cw} :=
      Set.disjoint_singleton_left.mpr fun hmem => by
        rcases hmem with h | h
        · exact hne01 h
        · exact hne0w h
    have hind0_1w : IndepFun (fun yH : HyperSub H R P false => (yH c0 : ℝ))
        (fun yH => ((yH c1 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (u / τ0)))
        (hyperSubMeasure P false) := by
      have hset := iIndepFun.indepFun_set₀ hdisj hind_all fun i =>
        (measurable_pi_apply i).aemeasurable
      exact hset.comp
        (measurable_pi_apply (⟨c0, Set.mem_singleton c0⟩ : ({c0} : Set {c // P c = false})))
        ((measurable_pi_apply (⟨c1, Or.inl rfl⟩ : ({c1, cw} : Set {c // P c = false}))).prodMk
          ((measurable_stationaryPath_apply 1 1 (u / τ0)).comp
            (measurable_pi_apply (⟨cw, Or.inr rfl⟩ : ({c1, cw} : Set {c // P c = false})))))
    have hlaw01w : HasLaw (fun yH : HyperSub H R P false =>
        ((yH c0 : ℝ), ((yH c1 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (u / τ0))))
        ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))
        (hyperSubMeasure P false) :=
      ⟨hμ0.aemeasurable.prodMk hlaw1w.aemeasurable, by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hμ0.aemeasurable hlaw1w.aemeasurable).mp
          hind0_1w,
          hμ0.map_eq, hlaw1w.map_eq]⟩
    have hB1_eq : (fun yH => ENNReal.ofReal (b1m m yH u))
        = (fun q : ℝ × ℝ × ℝ => ENNReal.ofReal ((1 / 4) * Real.exp (-7 + (3 / 2) * xi))
            * (ENNReal.ofReal (Real.exp ((2 / 5) * q.1))
              * ENNReal.ofReal (Real.exp (sigmoid ((1 / 2) * q.2.1) * Real.tanh q.2.2))))
          ∘ fun yH =>
              ((yH c0 : ℝ), ((yH c1 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (u / τ0))) := by
      funext yH; dsimp only [b1m, Function.comp_def, c0, c1, cw]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hmF : Measurable fun q : ℝ × ℝ × ℝ =>
        ENNReal.ofReal ((1 / 4) * Real.exp (-7 + (3 / 2) * xi))
          * (ENNReal.ofReal (Real.exp ((2 / 5) * q.1))
            * ENNReal.ofReal (Real.exp (sigmoid ((1 / 2) * q.2.1) * Real.tanh q.2.2))) :=
      measurable_const.mul ((ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))).mul
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((continuous_sigmoid.measurable.comp (measurable_const.mul
            (measurable_fst.comp measurable_snd))).mul
            (hm_tanh.comp (measurable_snd.comp measurable_snd))))))
    have hmap_eq := lintegral_map' (μ := hyperSubMeasure P false)
      (f := fun q : ℝ × ℝ × ℝ =>
        ENNReal.ofReal ((1 / 4) * Real.exp (-7 + (3 / 2) * xi))
          * (ENNReal.ofReal (Real.exp ((2 / 5) * q.1))
            * ENNReal.ofReal (Real.exp (sigmoid ((1 / 2) * q.2.1) * Real.tanh q.2.2))))
      hmF.aemeasurable hlaw01w.aemeasurable
    rw [hlaw01w.map_eq] at hmap_eq
    have hB1_eq' : ∫⁻ yH, ENNReal.ofReal (b1m m yH u) ∂hyperSubMeasure P false
        = ∫⁻ q, ENNReal.ofReal ((1 / 4) * Real.exp (-7 + (3 / 2) * xi))
            * (ENNReal.ofReal (Real.exp ((2 / 5) * q.1))
              * ENNReal.ofReal (Real.exp (sigmoid ((1 / 2) * q.2.1) * Real.tanh q.2.2)))
            ∂((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
      rw [hB1_eq]; exact hmap_eq.symm
    rw [hB1_eq', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmG0 : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp ((2 / 5) * z)) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))
    have hmG1w : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (sigmoid ((1 / 2) * q.1) * Real.tanh q.2)) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((continuous_sigmoid.measurable.comp (measurable_const.mul measurable_fst)).mul
          (hm_tanh.comp measurable_snd)))
    rw [MeasureTheory.lintegral_prod_mul hmG0.aemeasurable hmG1w.aemeasurable]
    have hG0 : ∫⁻ z, ENNReal.ofReal (Real.exp ((2 / 5) * z)) ∂(gaussianReal 0 1)
        = ENNReal.ofReal (Real.exp (8 / 100)) := by
      have hint : Integrable (fun z => Real.exp ((2 / 5) * z)) (gaussianReal 0 1) := by
        have h1 := logNorm_lintegral_pow_lt_top 0 (2 / 5) 1
        refine
          ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hne : (fun z => ‖Real.exp ((2 / 5) * z)‖ₑ)
            = fun z => ENNReal.ofReal ((PathSample.logNorm 0 (2 / 5) z) ^ 1) := funext fun z => by
          rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]; simp [PathSample.logNorm]
        rw [hne]; exact h1
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => (Real.exp_pos _).le),
        integral_exp_mul_gaussianReal (2 / 5)]
      congr 2; norm_num
    rw [hG0]
    calc ENNReal.ofReal ((1 / 4) * Real.exp (-7 + (3 / 2) * xi))
          * (ENNReal.ofReal (Real.exp (8 / 100))
            * ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (Real.exp (sigmoid ((1 / 2) * q.1) * Real.tanh q.2))
                ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
        ≤ ENNReal.ofReal ((1 / 4) * Real.exp (-7 + (3 / 2) * xi))
          * (ENNReal.ofReal (Real.exp (8 / 100)) * ENNReal.ofReal (zToR facZ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lintegral_exp_hostLoad_fac zero_le)
            zero_le
      _ = ENNReal.ofReal ((zToR facZ / 4) * Real.exp (-7 + 8 / 100 + (3 / 2) * xi)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hex : Real.exp (-7 + (3 / 2) * xi) * Real.exp (8 / 100)
              = Real.exp (-7 + 8 / 100 + (3 / 2) * xi) := by rw [← Real.exp_add]; congr 1; ring
          calc (1 / 4) * Real.exp (-7 + (3 / 2) * xi) * (Real.exp (8 / 100) * zToR facZ)
              = (zToR facZ / 4) * (Real.exp (-7 + (3 / 2) * xi) * Real.exp (8 / 100)) := by ring
            _ = _ := by rw [hex]
  have hb2m_int : ∀ (m : ℤ) (u : Time), ∫⁻ yH, ENNReal.ofReal (b2m m yH u) ∂hyperSubMeasure P false
      ≤ ENNReal.ofReal ((zToR facZ / 4) * 584 * Real.exp (-7 + 16 / 100 + (9 / 10) * xi)) :=
          fun m u => by
    set c0 : {c // P c = false} := ⟨.hostRegimeParam h 0 m, by simp [P, isHPInnerH]⟩
    set c1 : {c // P c = false} := ⟨.hostRegimeParam h 1 m, by simp [P, isHPInnerH]⟩
    set cw : {c // P c = false} := ⟨.hostModGP h 0, by simp [P, isHPInnerH]⟩
    set c4 : {c // P c = false} := ⟨.hostRegimeParam h 4 m, by simp [P, isHPInnerH]⟩
    set c5 : {c // P c = false} := ⟨.hostRegimeParam h 5 m, by simp [P, isHPInnerH]⟩
    let μP := fun c : {c // P c = false} => hyperCoordLaw c.1
    have hdisj : Disjoint ({c0, c1, cw} : Set {c // P c = false}) {c4, c5} :=
      Set.disjoint_left.mpr fun a ha hb => by
        rcases ha with rfl | rfl | rfl <;> rcases hb with h' | h' <;>
          (have := congrArg Subtype.val h'; cases this)
    have hind_all := iIndepFun_infinitePi (P := μP) (X := fun _ => id) (fun _ => measurable_id)
    have hset := iIndepFun.indepFun_set₀ hdisj hind_all fun i =>
      (measurable_pi_apply i).aemeasurable
    set fL : HyperSub H R P false → ℝ≥0∞ := fun yH => ENNReal.ofReal (b1m m yH u)
    set fR : HyperSub H R P false → ℝ≥0∞ := fun yH => ENNReal.ofReal
      (500 * Real.exp (-((3 / 5) * xi + (2 / 5) * (yH c4 : ℝ)))
        + (1000 / 12) * Real.exp (-((3 / 5) * xi + (2 / 5) * (yH c5 : ℝ))))
    have hmL : Measurable fL :=
      ENNReal.measurable_ofReal.comp ((hm_b1m m).comp (measurable_id.prodMk measurable_const))
    have hmR : Measurable fR :=
      ENNReal.measurable_ofReal.comp ((measurable_const.mul (Real.continuous_exp.measurable.comp
        ((measurable_const.add (measurable_const.mul (measurable_pi_apply c4))).neg))).add
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          ((measurable_const.add (measurable_const.mul (measurable_pi_apply c5))).neg))))
    have hindLR : IndepFun fL fR (hyperSubMeasure P false) := by
      let S1 : Set {c // P c = false} := {c0, c1, cw}
      let S2 : Set {c // P c = false} := {c4, c5}
      let gL : ((i : S1) → i.1.1.Val) → ℝ≥0∞ := fun a =>
        ENNReal.ofReal ((1 / 4) * Real.exp ((-7 + (3 / 2) * xi + (2 / 5) * (a ⟨c0, Or.inl rfl⟩ : ℝ))
          + sigmoid ((1 / 2) * (a ⟨c1, Or.inr (Or.inl rfl)⟩ : ℝ))
            * Real.tanh (stationaryPath 1 1 (a ⟨cw, Or.inr (Or.inr rfl)⟩ : ℝ≥0 → ℝ) (u / τ0))))
      let gR : ((i : S2) → i.1.1.Val) → ℝ≥0∞ := fun a =>
        ENNReal.ofReal (500 * Real.exp (-((3 / 5) * xi + (2 / 5) * (a ⟨c4, Or.inl rfl⟩ : ℝ)))
          + (1000 / 12) * Real.exp (-((3 / 5) * xi + (2 / 5) * (a ⟨c5, Or.inr rfl⟩ : ℝ))))
      have hmgL : Measurable gL := ENNReal.measurable_ofReal.comp
        (measurable_const.mul (Real.continuous_exp.measurable.comp (Measurable.add
          (measurable_const.add (measurable_const.mul (measurable_pi_apply (⟨c0,
            Or.inl rfl⟩ : S1))))
          ((continuous_sigmoid.measurable.comp (measurable_const.mul
            (measurable_pi_apply (⟨c1, Or.inr (Or.inl rfl)⟩ : S1)))).mul
            (hm_tanh.comp ((measurable_stationaryPath_apply 1 1 (u / τ0)).comp
              (measurable_pi_apply (⟨cw, Or.inr (Or.inr rfl)⟩ : S1))))))))
      have hmgR : Measurable gR := ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (Real.continuous_exp.measurable.comp
          ((measurable_const.add (measurable_const.mul
            (measurable_pi_apply (⟨c4, Or.inl rfl⟩ : S2)))).neg))).add
          (measurable_const.mul (Real.continuous_exp.measurable.comp
            ((measurable_const.add (measurable_const.mul
              (measurable_pi_apply (⟨c5, Or.inr rfl⟩ : S2)))).neg))))
      exact hset.comp hmgL hmgR
    have hmul : ∫⁻ yH, ENNReal.ofReal (b2m m yH u) ∂hyperSubMeasure P false
        = (∫⁻ yH, fL yH ∂hyperSubMeasure P false) * (∫⁻ yH, fR yH ∂hyperSubMeasure P false) := by
      have heq : (fun yH => ENNReal.ofReal (b2m m yH u)) = fun yH => fL yH * fR yH :=
        funext fun yH =>
        ENNReal.ofReal_mul (by dsimp only [b1m]; positivity)
      rw [heq]
      have hprod :=
        (indepFun_iff_map_prod_eq_prod_map_map hmL.aemeasurable hmR.aemeasurable).mp hindLR
      have h1 := lintegral_map (μ := hyperSubMeasure P false)
        (f := fun p : ℝ≥0∞ × ℝ≥0∞ => p.1 * p.2) (measurable_fst.mul measurable_snd) (hmL.prodMk hmR)
      rw [hprod] at h1
      have h2 := MeasureTheory.lintegral_prod_mul (μ := (hyperSubMeasure P false).map fL)
        (ν := (hyperSubMeasure P false).map fR) (f := id) (g := id)
        measurable_id.aemeasurable measurable_id.aemeasurable
      dsimp only [id] at h2
      rw [h2, lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hmL,
        lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hmR] at h1
      exact h1.symm
    have hExpNeg : ∀ (f : HyperSub H R P false → ℝ), Measurable f →
        HasLaw f (gaussianReal 0 1) (hyperSubMeasure P false) →
        ∫⁻ yH, ENNReal.ofReal (Real.exp (-((3 / 5) * xi + (2 / 5) * f yH))) ∂hyperSubMeasure P false
          = ENNReal.ofReal (Real.exp (-(3 / 5) * xi + 8 / 100)) := fun f hmf hlf => by
      have h1 : (fun yH => ENNReal.ofReal (Real.exp (-((3 / 5) * xi + (2 / 5) * f yH))))
          = (fun z => ENNReal.ofReal (Real.exp (-(3 / 5) * xi) * Real.exp (-(2 / 5) * z))) ∘ f :=
        funext fun yH => by dsimp only [Function.comp_def]; rw [← Real.exp_add]; congr 2; ring
      have hm_e : Measurable fun z : ℝ =>
          ENNReal.ofReal (Real.exp (-(3 / 5) * xi) * Real.exp (-(2 / 5) * z)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      have hmap_e := lintegral_map (μ := hyperSubMeasure P false) hm_e hmf
      rw [hlf.map_eq] at hmap_e
      have h1' : ∫⁻ yH, ENNReal.ofReal (Real.exp (-((3 / 5) * xi + (2 / 5) * f yH)))
            ∂hyperSubMeasure P false
          = ∫⁻ z, ENNReal.ofReal (Real.exp (-(3 / 5) * xi) * Real.exp (-(2 / 5) * z))
            ∂gaussianReal 0 1 := by
        rw [h1]; exact hmap_e.symm
      rw [h1']
      have hint : Integrable (fun z => Real.exp (-(2 / 5) * z)) (gaussianReal 0 1) := by
        have h1' := logNorm_lintegral_pow_lt_top 0 (-(2 / 5)) 1
        refine
          ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hne : (fun z => ‖Real.exp (-(2 / 5) * z)‖ₑ)
            = fun z => ENNReal.ofReal ((PathSample.logNorm 0 (-(2 / 5)) z) ^ 1) :=
                funext fun z => by
          rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]; simp [PathSample.logNorm]
        rw [hne]; exact h1'
      have hmul_c : (fun z => ENNReal.ofReal (Real.exp (-(3 / 5) * xi) * Real.exp (-(2 / 5) * z)))
          = fun z => ENNReal.ofReal (Real.exp (-(3 / 5) * xi))
              * ENNReal.ofReal (Real.exp (-(2 / 5) * z)) := funext fun z =>
        ENNReal.ofReal_mul (Real.exp_pos _).le
      rw [hmul_c, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => (Real.exp_pos _).le),
        integral_exp_mul_gaussianReal (-(2 / 5)), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      congr 2; norm_num
    have hR_le : ∫⁻ yH, fR yH ∂hyperSubMeasure P false
        ≤ ENNReal.ofReal (584 * Real.exp (-(3 / 5) * xi + 8 / 100)) := by
      have hm4 : Measurable fun yH : HyperSub H R P false =>
          ENNReal.ofReal 500
            * ENNReal.ofReal (Real.exp (-((3 / 5) * xi + (2 / 5) * (yH c4 : ℝ)))) :=
        measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((measurable_const.add (measurable_const.mul (measurable_pi_apply c4))).neg)))
      have hadd : fR = fun yH => ENNReal.ofReal 500
            * ENNReal.ofReal (Real.exp (-((3 / 5) * xi + (2 / 5) * (yH c4 : ℝ))))
          + ENNReal.ofReal (1000 / 12)
            * ENNReal.ofReal (Real.exp (-((3 / 5) * xi + (2 / 5) * (yH c5 : ℝ)))) :=
                funext fun yH => by
        dsimp only [fR]
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      rw [hadd, lintegral_add_left hm4,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        hExpNeg (fun yH => (yH c4 : ℝ)) (measurable_pi_apply c4) (hasLaw_infinitePi_eval μP c4),
        hExpNeg (fun yH => (yH c5 : ℝ)) (measurable_pi_apply c5) (hasLaw_infinitePi_eval μP c5),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.exp_pos (-(3 / 5) * xi + 8 / 100)])
    rw [hmul]
    calc (∫⁻ yH, fL yH ∂hyperSubMeasure P false) * (∫⁻ yH, fR yH ∂hyperSubMeasure P false)
        ≤ ENNReal.ofReal ((zToR facZ / 4) * Real.exp (-7 + 8 / 100 + (3 / 2) * xi))
          * ENNReal.ofReal (584 * Real.exp (-(3 / 5) * xi + 8 / 100)) :=
          mul_le_mul' (hb1m_int m u) hR_le
      _ = ENNReal.ofReal ((zToR facZ / 4) * 584 * Real.exp (-7 + 16 / 100 + (9 / 10) * xi)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg facZ_nonneg_real (by norm_num))
            (Real.exp_pos _).le)]
          congr 1
          have hex : Real.exp (-7 + 8 / 100 + (3 / 2) * xi) * Real.exp (-(3 / 5) * xi + 8 / 100)
              = Real.exp (-7 + 16 / 100 + (9 / 10) * xi) := by rw [← Real.exp_add]; congr 1; ring
          calc (zToR facZ / 4) * Real.exp (-7 + 8 / 100 + (3 / 2) * xi)
                * (584 * Real.exp (-(3 / 5) * xi + 8 / 100))
              = (zToR facZ / 4) * 584 * (Real.exp (-7 + 8 / 100 + (3 / 2) * xi)
                  * Real.exp (-(3 / 5) * xi + 8 / 100)) := by ring
            _ = _ := by rw [hex]
  have hB1_int : ∀ u ∈ Set.Ioc s t, ∫⁻ yH, ENNReal.ofReal (B1 yH u) ∂hyperSubMeasure P false
      ≤ ENNReal.ofReal ((zToR facZ / 4) * Real.exp (-7 + 8 / 100 + (3 / 2) * xi)) := fun u hu => by
    have hmem : regimeIdx sw lam u ∈ S := Finset.mem_Icc.mpr
      ⟨le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (regimeIdx_mono hswm hlam.le hu.1.le)),
       le_trans (regimeIdx_mono hswm hlam.le hu.2) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    have heq : ∀ yH, B1 yH u = b1m (regimeIdx sw lam u) yH u := fun yH => by
      dsimp only [B1]
      rw [Finset.sum_eq_single (regimeIdx sw lam u)
        (fun m _ hm => ite_eq_right_iff.mpr fun he => absurd he.symm hm)
        (fun hn => absurd hmem hn), ite_eq_left_iff.mpr fun h => absurd rfl h]
    simp_rw [heq]; exact hb1m_int _ u
  have hB2_int : ∀ u ∈ Set.Ioc s t, ∫⁻ yH, ENNReal.ofReal (B2 yH u) ∂hyperSubMeasure P false
      ≤ ENNReal.ofReal ((zToR facZ / 4) * 584 * Real.exp (-7 + 16 / 100 + (9 / 10) * xi)) :=
          fun u hu => by
    have hmem : regimeIdx sw lam u ∈ S := Finset.mem_Icc.mpr
      ⟨le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (regimeIdx_mono hswm hlam.le hu.1.le)),
       le_trans (regimeIdx_mono hswm hlam.le hu.2) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    have heq : ∀ yH, B2 yH u = b2m (regimeIdx sw lam u) yH u := fun yH => by
      dsimp only [B2]
      rw [Finset.sum_eq_single (regimeIdx sw lam u)
        (fun m _ hm => ite_eq_right_iff.mpr fun he => absurd he.symm hm)
        (fun hn => absurd hmem hn), ite_eq_left_iff.mpr fun h => absurd rfl h]
    simp_rw [heq]; exact hb2m_int _ u
  constructor
  · have hmean_yH : ∀ yH, ∫⁻ yD, ENNReal.ofReal (raw (yH, yD) t - raw (yH, yD) s)
          ∂dynSubMeasure Q false
        ≤ ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (B1 yH u) ∂volume := fun yH => by
      set θ := θOf yH
      have hsum_yD : ∀ yD, ENNReal.ofReal (raw (yH, yD) t - raw (yH, yD) s)
          = ∑ m ∈ S, (ENNReal.ofReal (PathSample.hostPauseMean₁ θ h m)
              * ENNReal.ofReal (pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m t)
                - pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m s))
            + ENNReal.ofReal (PathSample.hostPauseMean₂ θ h m)
              * ENNReal.ofReal (pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 1) m t)
                - pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 1) m s))) := fun yD => by
        rw [hraw_diff yH yD]
        have hterm_nn : ∀ m ∈ S, 0 ≤ PathSample.hostPauseMean₁ θ h m
              * (pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m t)
                - pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m s))
            + PathSample.hostPauseMean₂ θ h m
              * (pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 1) m t)
                - pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 1) m s)) := fun m _ =>
          add_nonneg (mul_nonneg (PathSample.logNorm_pos _ _ _).le
            (sub_nonneg.mpr (pausedPath_monotone _ (hI_le yH 0 m))))
            (mul_nonneg (PathSample.logNorm_pos _ _ _).le
              (sub_nonneg.mpr (pausedPath_monotone _ (hI_le yH 1 m))))
        rw [ENNReal.ofReal_sum_of_nonneg hterm_nn]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hm1p : 0 ≤ PathSample.hostPauseMean₁ θ h m := (PathSample.logNorm_pos _ _ _).le
        have hm2p : 0 ≤ PathSample.hostPauseMean₂ θ h m := (PathSample.logNorm_pos _ _ _).le
        rw [ENNReal.ofReal_add
            (mul_nonneg hm1p (sub_nonneg.mpr (pausedPath_monotone _ (hI_le yH 0 m))))
            (mul_nonneg hm2p (sub_nonneg.mpr (pausedPath_monotone _ (hI_le yH 1 m)))),
          ENNReal.ofReal_mul hm1p, ENNReal.ofReal_mul hm2p]
      have hcell_int : ∀ ph m,
          ∫⁻ yD, ENNReal.ofReal (pausedPath (yD ⟨.hostPauseCells h ph m, by simp [Q, isHPInnerD]⟩)
              (regimeCumIntensity sw lam (hostPauseRate θ h ph) m t)
            - pausedPath (yD ⟨.hostPauseCells h ph m, by simp [Q, isHPInnerD]⟩)
              (regimeCumIntensity sw lam (hostPauseRate θ h ph) m s)) ∂dynSubMeasure Q false
          = ENNReal.ofReal (regimeCumIntensity sw lam (hostPauseRate θ h ph) m t
            - regimeCumIntensity sw lam (hostPauseRate θ h ph) m s) := fun ph m => by
        set c : {c // Q c = false} := ⟨.hostPauseCells h ph m, by simp [Q, isHPInnerD]⟩
        have hlaw := hasLaw_infinitePi_eval (fun j : {j // Q j = false} => dynCoordLaw j.1) c
        have hle : regimeCumIntensity sw lam (hostPauseRate θ h ph) m s
            ≤ regimeCumIntensity sw lam (hostPauseRate θ h ph) m t := hI_le yH ph m
        have hsub_law := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hle
        rw [NNReal.coe_one, one_mul] at hsub_law
        have hm1 : Measurable fun z : Cells => pausedPath z
            (regimeCumIntensity sw lam (hostPauseRate θ h ph) m t)
          - pausedPath z (regimeCumIntensity sw lam (hostPauseRate θ h ph) m s) :=
          (Unisono.Spec.GenerativeWorld.measurable_pausedPath _).sub
            (Unisono.Spec.GenerativeWorld.measurable_pausedPath _)
        have h1 := lintegral_map (μ := dynSubMeasure Q false) (ENNReal.measurable_ofReal.comp hm1)
          (measurable_pi_apply c)
        unfold dynSubMeasure at h1; rw [hlaw.map_eq] at h1
        have h2 := lintegral_map (μ := cellsLaw 1 unitExp) ENNReal.measurable_ofReal hm1
        rw [hsub_law.map_eq, pauseLaw_unitExp_lintegral_id,
          Real.coe_toNNReal _ (sub_nonneg.mpr hle)] at h2
        exact h1.symm.trans h2.symm
      simp_rw [hsum_yD]
      rw [lp_lintegral_finset_sum (f := fun m (yD : DynSub H R Q false) =>
        ENNReal.ofReal (PathSample.hostPauseMean₁ θ h m)
            * ENNReal.ofReal (pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate θ h 0) m t)
              - pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate θ h 0) m s))
          + ENNReal.ofReal (PathSample.hostPauseMean₂ θ h m)
            * ENNReal.ofReal (pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate θ h 1) m t)
              - pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate θ h 1) m s))) S fun m _ =>
        (measurable_const.mul (ENNReal.measurable_ofReal.comp
          (((Unisono.Spec.GenerativeWorld.measurable_pausedPath _).sub
            (Unisono.Spec.GenerativeWorld.measurable_pausedPath _)).comp
              (measurable_pi_apply _)))).add
        (measurable_const.mul (ENNReal.measurable_ofReal.comp
          (((Unisono.Spec.GenerativeWorld.measurable_pausedPath _).sub
            (Unisono.Spec.GenerativeWorld.measurable_pausedPath _)).comp (measurable_pi_apply _))))]
      have hterm_eq : ∀ m ∈ S,
          ∫⁻ yD, (ENNReal.ofReal (PathSample.hostPauseMean₁ θ h m)
              * ENNReal.ofReal (pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m t)
                - pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m s))
            + ENNReal.ofReal (PathSample.hostPauseMean₂ θ h m)
              * ENNReal.ofReal (pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 1) m t)
                - pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 1) m s))) ∂dynSubMeasure Q false
          = ENNReal.ofReal (∫ u in Set.Ioc s t,
              if regimeIdx sw lam u = m then PathSample.hostBlockLoad θ h m u 0 else 0) :=
                  fun m _ => by
        have hm_p0 : Measurable fun yD : DynSub H R Q false =>
            ENNReal.ofReal (PathSample.hostPauseMean₁ θ h m)
              * ENNReal.ofReal (pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m t)
                - pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m s)) :=
          measurable_const.mul (ENNReal.measurable_ofReal.comp
            (((Unisono.Spec.GenerativeWorld.measurable_pausedPath _).sub
              (Unisono.Spec.GenerativeWorld.measurable_pausedPath _)).comp (measurable_pi_apply _)))
        have hm1p : 0 ≤ PathSample.hostPauseMean₁ θ h m := (PathSample.logNorm_pos _ _ _).le
        have hm2p : 0 ≤ PathSample.hostPauseMean₂ θ h m := (PathSample.logNorm_pos _ _ _).le
        rw [lintegral_add_left hm_p0,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          hcell_int 0 m, hcell_int 1 m, hI_diff yH 0 m, hI_diff yH 1 m,
          ← ENNReal.ofReal_mul hm1p, ← ENNReal.ofReal_mul hm2p]
        have hp0 := hostPauseRate_props' θ h (hθ_cont yH) 0 m
        have hp1 := hostPauseRate_props' θ h (hθ_cont yH) 1 m
        have hi0 :=
          intervalIntegrable_regimeRate hswm hlam.le m hp0.1 hp0.2.1 hp0.2.2.choose_spec s t
        have hi1 :=
          intervalIntegrable_regimeRate hswm hlam.le m hp1.1 hp1.2.1 hp1.2.2.choose_spec s t
        rw [← ENNReal.ofReal_add
          (mul_nonneg hm1p
            (intervalIntegral.integral_nonneg hst fun u _ => by split_ifs; exacts [hp0.2.1 u,
              le_rfl]))
          (mul_nonneg hm2p
            (intervalIntegral.integral_nonneg hst fun u _ => by split_ifs; exacts [hp1.2.1 u,
              le_rfl])),
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hi0.const_mul _) (hi1.const_mul _),
          intervalIntegral.integral_of_le hst]
        congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
        by_cases hc : regimeIdx sw lam u = m
        · simp only [hc, ↓reduceIte]
          unfold hostPauseRate; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          exact twoPhase_load_identity (sigmoid_pos _) (sigmoid_lt_one _)
            (PathSample.logNorm_pos _ _ _) (PathSample.logNorm_pos _ _ _)
        · simp only [hc, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hterm_eq]
      have hsum_int : ∀ m ∈ S, IntegrableOn
          (fun u => if regimeIdx sw lam u = m then PathSample.hostBlockLoad θ h m u 0 else 0)
          (Set.Ioc s t) volume := fun m _ => by
        have hp0 := hostPauseRate_props' θ h (hθ_cont yH) 0 m
        have hp1 := hostPauseRate_props' θ h (hθ_cont yH) 1 m
        have hi0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
          ((intervalIntegrable_regimeRate hswm hlam.le m hp0.1 hp0.2.1 hp0.2.2.choose_spec s
            t).const_mul
            (PathSample.hostPauseMean₁ θ h m))
        have hi1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
          ((intervalIntegrable_regimeRate hswm hlam.le m hp1.1 hp1.2.1 hp1.2.2.choose_spec s
            t).const_mul
            (PathSample.hostPauseMean₂ θ h m))
        refine (hi0.add hi1).congr_fun (fun u _ => ?_) measurableSet_Ioc
        dsimp only [Pi.add_apply]
        by_cases hc : regimeIdx sw lam u = m
        · simp only [hc, ↓reduceIte]
          unfold hostPauseRate; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          exact twoPhase_load_identity (sigmoid_pos _) (sigmoid_lt_one _)
            (PathSample.logNorm_pos _ _ _) (PathSample.logNorm_pos _ _ _)
        · simp only [hc, ↓reduceIte]; ring
      rw [← ENNReal.ofReal_sum_of_nonneg fun m _ =>
          setIntegral_nonneg measurableSet_Ioc fun u _ => by
        split_ifs; exacts [mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le, le_rfl],
        ← integral_finset_sum' S hsum_int]
      have hpt_u : ∀ u ∈ Set.Ioc s t,
          (∑ m ∈ S, if regimeIdx sw lam u = m then PathSample.hostBlockLoad θ h m u 0 else 0)
            ≤ B1 yH u := fun u _ => Finset.sum_le_sum fun m _ => by
        split_ifs
        · have hle := hostBlockLoad_le_exp θ h m u
          have h1 : PathSample.xiOs θ h = xi := hxi_eq yH
          have h2 : θ (.hostRegimeParam h 0 m)
              = yH ⟨.hostRegimeParam h 0 m, by simp [P, isHPInnerH]⟩ := by
            simp [θ, θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH]
          have h3 : θ (.hostRegimeParam h 1 m)
              = yH ⟨.hostRegimeParam h 1 m, by simp [P, isHPInnerH]⟩ := by
            simp [θ, θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH]
          have h4 : PathSample.hostGP θ h 0 u
              = stationaryPath 1 1 (yH ⟨.hostModGP h 0, by simp [P, isHPInnerH]⟩ : ℝ≥0
                  → ℝ) (u / τ0) := by
            unfold PathSample.hostGP; rw [hτ0_eq yH]
            simp [θ, θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH]
          dsimp only [b1m]; rwa [h1, h2, h3, h4] at hle
        · exact le_rfl
      rw [ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioc s t))
        (integrable_finset_sum' S hsum_int)
        (ae_of_all _ fun u => Finset.sum_nonneg fun m _ => by
          split_ifs; exacts [mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le, le_rfl])]
      exact setLIntegral_mono_ae (hm_B1.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (ae_of_all _ fun u hu => ENNReal.ofReal_le_ofReal (hpt_u u hu))
    unfold unifiedSubMeasure
    rw [MeasureTheory.lintegral_prod (fun y => ENNReal.ofReal (raw y t - raw y s))
      (ENNReal.measurable_ofReal.comp hm_raw').aemeasurable]
    calc ∫⁻ yH, ∫⁻ yD, ENNReal.ofReal (raw (yH, yD) t - raw (yH, yD) s) ∂dynSubMeasure Q false
            ∂hyperSubMeasure P false
        ≤ ∫⁻ yH, ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (B1 yH u) ∂volume ∂hyperSubMeasure P false :=
          lintegral_mono hmean_yH
      _ = ∫⁻ u in Set.Ioc s t, ∫⁻ yH, ENNReal.ofReal (B1 yH u) ∂hyperSubMeasure P false ∂volume :=
          MeasureTheory.lintegral_lintegral_swap hm_B1.aemeasurable
      _ ≤ ∫⁻ _ in Set.Ioc s t,
            ENNReal.ofReal ((zToR facZ / 4) * Real.exp (-7 + 8 / 100 + (3 / 2) * xi)) ∂volume :=
          setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun u hu => hB1_int u hu)
      _ = ENNReal.ofReal ((t - s) * (zToR facZ / 4) * Real.exp (-7 + 8 / 100 + (3 / 2) * xi)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (mul_nonneg
            (div_nonneg facZ_nonneg_real (by norm_num)) (Real.exp_pos _).le)]
          congr 1; ring
  · have harr_yH : ∀ yH, dynSubMeasure Q false {yD | 0 < raw (yH, yD) t - raw (yH, yD) s}
        ≤ ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (B2 yH u) ∂volume := fun yH => by
      set θ := θOf yH
      have hsub : {yD : DynSub H R Q false | 0 < raw (yH, yD) t - raw (yH, yD) s}
          ⊆ ⋃ m ∈ S, ({yD | 0 < pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate θ h 0) m t)
              - pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate θ h 0) m s)}
            ∪ {yD | 0 < pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate θ h 1) m t)
              - pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                (regimeCumIntensity sw lam (hostPauseRate θ h 1) m s)}) := fun yD hyD => by
        rw [Set.mem_ofPred_eq, hraw_diff yH yD] at hyD
        by_contra hnot; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists,
          not_or, not_lt] at hnot
        have hle0 : ∑ m ∈ S, (PathSample.hostPauseMean₁ θ h m
              * (pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m t)
                - pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m s))
            + PathSample.hostPauseMean₂ θ h m
              * (pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 1) m t)
                - pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 1) m s))) ≤ 0 :=
          Finset.sum_nonpos fun m hm => add_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (PathSample.logNorm_pos _ _ _).le (hnot m hm).1)
            (mul_nonpos_of_nonneg_of_nonpos (PathSample.logNorm_pos _ _ _).le (hnot m hm).2)
        linarith
      have hcell_prob : ∀ ph m,
          dynSubMeasure Q false {yD | 0
            < pausedPath (yD ⟨.hostPauseCells h ph m, by simp [Q, isHPInnerD]⟩)
              (regimeCumIntensity sw lam (hostPauseRate θ h ph) m t)
            - pausedPath (yD ⟨.hostPauseCells h ph m, by simp [Q, isHPInnerD]⟩)
              (regimeCumIntensity sw lam (hostPauseRate θ h ph) m s)}
          ≤ ENNReal.ofReal (regimeCumIntensity sw lam (hostPauseRate θ h ph) m t
            - regimeCumIntensity sw lam (hostPauseRate θ h ph) m s) := fun ph m => by
        set c : {c // Q c = false} := ⟨.hostPauseCells h ph m, by simp [Q, isHPInnerD]⟩
        have hlaw := hasLaw_infinitePi_eval (fun j : {j // Q j = false} => dynCoordLaw j.1) c
        have hle : regimeCumIntensity sw lam (hostPauseRate θ h ph) m s
            ≤ regimeCumIntensity sw lam (hostPauseRate θ h ph) m t := hI_le yH ph m
        have hsub_law := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hle
        rw [NNReal.coe_one, one_mul] at hsub_law
        have hm1 : Measurable fun z : Cells => pausedPath z
            (regimeCumIntensity sw lam (hostPauseRate θ h ph) m t)
          - pausedPath z (regimeCumIntensity sw lam (hostPauseRate θ h ph) m s) :=
          (Unisono.Spec.GenerativeWorld.measurable_pausedPath _).sub
            (Unisono.Spec.GenerativeWorld.measurable_pausedPath _)
        have hpre : {yD : DynSub H R Q false |
              0 < pausedPath (yD ⟨.hostPauseCells h ph m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h ph) m t)
                - pausedPath (yD ⟨.hostPauseCells h ph m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h ph) m s)}
            = (fun yD => yD c) ⁻¹' ((fun z : Cells =>
                pausedPath z (regimeCumIntensity sw lam (hostPauseRate θ h ph) m t)
                  - pausedPath z (regimeCumIntensity sw lam (hostPauseRate θ h ph) m s)) ⁻¹' Set.Ioi
                    0) := rfl
        unfold dynSubMeasure
        rw [hpre, ← Measure.map_apply (measurable_pi_apply c) (hm1 measurableSet_Ioi), hlaw.map_eq,
          ← Measure.map_apply hm1 measurableSet_Ioi]
        change (Measure.map (fun ω : Cells =>
            pausedPath ω (regimeCumIntensity sw lam (hostPauseRate θ h ph) m t)
              - pausedPath ω (regimeCumIntensity sw lam (hostPauseRate θ h ph) m s))
          (cellsLaw 1 unitExp)) (Set.Ioi 0) ≤ _
        rw [hsub_law.map_eq]
        exact (pauseLaw_Ioi_zero_le _ unitExp).trans_eq
          (by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hle)])
      have hsum_int : ∀ m ∈ S, IntegrableOn
          (fun u => if regimeIdx sw lam u = m then
            hostPauseRate θ h 0 m u + hostPauseRate θ h 1 m u else 0) (Set.Ioc s t) volume :=
                fun m _ => by
        have hp0 := hostPauseRate_props' θ h (hθ_cont yH) 0 m
        have hp1 := hostPauseRate_props' θ h (hθ_cont yH) 1 m
        have hi0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
          (intervalIntegrable_regimeRate hswm hlam.le m hp0.1 hp0.2.1 hp0.2.2.choose_spec s t)
        have hi1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
          (intervalIntegrable_regimeRate hswm hlam.le m hp1.1 hp1.2.1 hp1.2.2.choose_spec s t)
        refine (hi0.add hi1).congr_fun (fun u _ => by by_cases h : regimeIdx sw lam u
          = m <;> simp [h])
          measurableSet_Ioc
      have hpt_u : ∀ u ∈ Set.Ioc s t,
          (∑ m ∈ S, if regimeIdx sw lam u = m then
              hostPauseRate θ h 0 m u + hostPauseRate θ h 1 m u else 0)
            ≤ B2 yH u := fun u _ => Finset.sum_le_sum fun m _ => by
        split_ifs
        · have hbl := hostBlockLoad_le_exp θ h m u
          have h1 : PathSample.xiOs θ h = xi := hxi_eq yH
          have h2 : θ (.hostRegimeParam h 0 m)
              = yH ⟨.hostRegimeParam h 0 m, by simp [P, isHPInnerH]⟩ := by
            simp [θ, θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH]
          have h3 : θ (.hostRegimeParam h 1 m)
              = yH ⟨.hostRegimeParam h 1 m, by simp [P, isHPInnerH]⟩ := by
            simp [θ, θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH]
          have h4 : θ (.hostRegimeParam h 4 m)
              = yH ⟨.hostRegimeParam h 4 m, by simp [P, isHPInnerH]⟩ := by
            simp [θ, θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH]
          have h5 : θ (.hostRegimeParam h 5 m)
              = yH ⟨.hostRegimeParam h 5 m, by simp [P, isHPInnerH]⟩ := by
            simp [θ, θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH]
          have hgp : PathSample.hostGP θ h 0 u
              = stationaryPath 1 1 (yH ⟨.hostModGP h 0, by simp [P, isHPInnerH]⟩ : ℝ≥0
                  → ℝ) (u / τ0) := by
            unfold PathSample.hostGP; rw [hτ0_eq yH]
            simp [θ, θOf, extractHyper, extractHyperCoord, mergePi, P, isHPInnerH]
          have hL_le : PathSample.hostBlockLoad θ h m u 0 ≤ b1m m yH u := by
            dsimp only [b1m]; rwa [h1, h2, h3, hgp] at hbl
          have hinv_m1 : 1 / PathSample.hostPauseMean₁ θ h m
              = 500
                  * Real.exp (-((3 / 5) * xi + (2 / 5)
                  * (yH ⟨.hostRegimeParam h 4 m, by simp [P, isHPInnerH]⟩ : ℝ))) := by
            unfold PathSample.hostPauseMean₁ PathSample.logNorm
            rw [h1, h4, add_assoc, Real.exp_add,
              Real.exp_log (by norm_num), one_div, mul_inv, ← Real.exp_neg]; norm_num
          have hinv_m2 : 1 / PathSample.hostPauseMean₂ θ h m
              = (1000 / 12)
                  * Real.exp (-((3 / 5) * xi + (2 / 5)
                  * (yH ⟨.hostRegimeParam h 5 m, by simp [P, isHPInnerH]⟩ : ℝ))) := by
            unfold PathSample.hostPauseMean₂ PathSample.logNorm
            rw [h1, h5, add_assoc, Real.exp_add,
              Real.exp_log (by norm_num), one_div, mul_inv, ← Real.exp_neg]; norm_num
          have hrate_le : hostPauseRate θ h 0 m u + hostPauseRate θ h 1 m u
              ≤ PathSample.hostBlockLoad θ h m u 0
                * (1 / PathSample.hostPauseMean₁ θ h m + 1 / PathSample.hostPauseMean₂ θ h m) := by
            unfold hostPauseRate; dsimp only
            set w := PathSample.hostPauseWeight θ h m
            set μ₁ := PathSample.hostPauseMean₁ θ h m
            set μ₂ := PathSample.hostPauseMean₂ θ h m
            set L := PathSample.hostBlockLoad θ h m u 0
            have hw0 : 0 < w := sigmoid_pos _
            have hw1 : 0 < 1 - w := sub_pos.mpr (sigmoid_lt_one _)
            have hm1 : 0 < μ₁ := PathSample.logNorm_pos _ _ _
            have hm2 : 0 < μ₂ := PathSample.logNorm_pos _ _ _
            have hL0 : 0 ≤ L := mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le
            have h1' : w * L / (w * μ₁ + (1 - w) * μ₂) ≤ L / μ₁ := by
              have hd : w * μ₁ ≤ w * μ₁ + (1 - w) * μ₂ := by nlinarith
              calc w * L / (w * μ₁ + (1 - w) * μ₂) ≤ w * L / (w * μ₁) :=
                    div_le_div_of_nonneg_left (mul_nonneg hw0.le hL0) (mul_pos hw0 hm1) hd
                _ = L / μ₁ := mul_div_mul_left L μ₁ hw0.ne'
            have h2' : (1 - w) * L / (w * μ₁ + (1 - w) * μ₂) ≤ L / μ₂ := by
              have hd : (1 - w) * μ₂ ≤ w * μ₁ + (1 - w) * μ₂ := by nlinarith
              calc (1 - w) * L / (w * μ₁ + (1 - w) * μ₂) ≤ (1 - w) * L / ((1 - w) * μ₂) :=
                    div_le_div_of_nonneg_left (mul_nonneg hw1.le hL0) (mul_pos hw1 hm2) hd
                _ = L / μ₂ := mul_div_mul_left L μ₂ hw1.ne'
            simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
            have : L * (1 / μ₁ + 1 / μ₂) = L / μ₁ + L / μ₂ := by ring
            dsimp only [w, μ₁, μ₂, L] at h1' h2' this ⊢; linarith
          dsimp only [b2m]; rw [← hinv_m1, ← hinv_m2]
          exact hrate_le.trans (mul_le_mul_of_nonneg_right hL_le
            (add_nonneg (div_nonneg zero_le_one (PathSample.logNorm_pos _ _ _).le)
              (div_nonneg zero_le_one (PathSample.logNorm_pos _ _ _).le)))
        · exact le_rfl
      calc dynSubMeasure Q false {yD | 0 < raw (yH, yD) t - raw (yH, yD) s}
          ≤ ∑ m ∈ S,
            (dynSubMeasure Q false {yD | 0
            < pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m t)
                - pausedPath (yD ⟨.hostPauseCells h 0 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 0) m s)}
              + dynSubMeasure Q false {yD | 0
                < pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 1) m t)
                - pausedPath (yD ⟨.hostPauseCells h 1 m, by simp [Q, isHPInnerD]⟩)
                  (regimeCumIntensity sw lam (hostPauseRate θ h 1) m s)}) :=
            (measure_mono hsub).trans ((measure_biUnion_finset_le S _).trans
              (Finset.sum_le_sum fun m _ => measure_union_le _ _))
        _ ≤ ∑ m ∈ S, (ENNReal.ofReal (regimeCumIntensity sw lam (hostPauseRate θ h 0) m t
                  - regimeCumIntensity sw lam (hostPauseRate θ h 0) m s)
              + ENNReal.ofReal (regimeCumIntensity sw lam (hostPauseRate θ h 1) m t
                  - regimeCumIntensity sw lam (hostPauseRate θ h 1) m s)) :=
            Finset.sum_le_sum fun m _ => add_le_add (hcell_prob 0 m) (hcell_prob 1 m)
        _ = ENNReal.ofReal (∫ u in Set.Ioc s t, ∑ m ∈ S,
              if regimeIdx sw lam u = m then hostPauseRate θ h 0 m u
                  + hostPauseRate θ h 1 m u else 0) := by
            have hterm : ∀ m ∈ S,
                ENNReal.ofReal (regimeCumIntensity sw lam (hostPauseRate θ h 0) m t
                    - regimeCumIntensity sw lam (hostPauseRate θ h 0) m s)
                + ENNReal.ofReal (regimeCumIntensity sw lam (hostPauseRate θ h 1) m t
                    - regimeCumIntensity sw lam (hostPauseRate θ h 1) m s)
                = ENNReal.ofReal (∫ u in Set.Ioc s t, if regimeIdx sw lam u = m then
                    hostPauseRate θ h 0 m u + hostPauseRate θ h 1 m u else 0) := fun m _ => by
              rw [hI_diff yH 0 m, hI_diff yH 1 m]
              have hp0 := hostPauseRate_props' θ h (hθ_cont yH) 0 m
              have hp1 := hostPauseRate_props' θ h (hθ_cont yH) 1 m
              have hi0 :=
                intervalIntegrable_regimeRate hswm hlam.le m hp0.1 hp0.2.1 hp0.2.2.choose_spec s t
              have hi1 :=
                intervalIntegrable_regimeRate hswm hlam.le m hp1.1 hp1.2.1 hp1.2.2.choose_spec s t
              rw [← ENNReal.ofReal_add
                (intervalIntegral.integral_nonneg hst fun u _ => by split_ifs; exacts [hp0.2.1 u,
                  le_rfl])
                (intervalIntegral.integral_nonneg hst fun u _ => by split_ifs; exacts [hp1.2.1 u,
                  le_rfl]),
                ← intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_of_le hst]
              congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun u _ => by
                by_cases h : regimeIdx sw lam u = m <;> simp [h]
            rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun m _ =>
              setIntegral_nonneg measurableSet_Ioc fun u _ => by
                split_ifs
                · exact add_nonneg
                    ((hostPauseRate_props' θ h (hθ_cont yH) 0 m).2.1 u)
                    ((hostPauseRate_props' θ h (hθ_cont yH) 1 m).2.1 u)
                · exact le_rfl]
            congr 1; exact (integral_finset_sum' S hsum_int).symm
        _ ≤ ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (B2 yH u) ∂volume := by
            rw [ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioc s t))
              (integrable_finset_sum' S hsum_int)
              (ae_of_all _ fun u => Finset.sum_nonneg fun m _ => by
                split_ifs
                · exact add_nonneg
                    ((hostPauseRate_props' θ h (hθ_cont yH) 0 m).2.1 u)
                    ((hostPauseRate_props' θ h (hθ_cont yH) 1 m).2.1 u)
                · exact le_rfl)]
            exact setLIntegral_mono_ae
              (hm_B2.comp (measurable_const.prodMk measurable_id)).aemeasurable
              (ae_of_all _ fun u hu => ENNReal.ofReal_le_ofReal (hpt_u u hu))
    unfold unifiedSubMeasure
    rw [Measure.prod_apply (measurableSet_lt measurable_const hm_raw')]
    calc ∫⁻ yH,
      dynSubMeasure Q false (Prod.mk yH ⁻¹' {y | 0 < raw y t - raw y s}) ∂hyperSubMeasure P false
        ≤ ∫⁻ yH, ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (B2 yH u) ∂volume ∂hyperSubMeasure P false :=
          lintegral_mono harr_yH
      _ = ∫⁻ u in Set.Ioc s t, ∫⁻ yH, ENNReal.ofReal (B2 yH u) ∂hyperSubMeasure P false ∂volume :=
          MeasureTheory.lintegral_lintegral_swap hm_B2.aemeasurable
      _ ≤ ∫⁻ _ in Set.Ioc s t,
            ENNReal.ofReal ((zToR facZ / 4) * 584
              * Real.exp (-7 + 16 / 100 + (9 / 10) * xi)) ∂volume :=
          setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun u hu => hB2_int u hu)
      _ = ENNReal.ofReal ((t - s) * (zToR facZ / 4) * 584
          * Real.exp (-7 + 16 / 100 + (9 / 10) * xi)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (mul_nonneg
            (mul_nonneg (div_nonneg facZ_nonneg_real (by norm_num)) (by norm_num))
              (Real.exp_pos _).le)]
          congr 1; ring

private theorem lintegral_hostPaused_sub_le [DecidableEq H] (h : H) {s t : Time} (hst : s ≤ t) :
    ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h t
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h s)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal ((t - s) * zToR elZ) := by
  have hae := hostPaused_ae_eq_raw (H := H) (R := R) h
  rw [lintegral_congr_ae (hae.mono fun p hp => by rw [hp])]
  set P := isHPInnerH (R := R) h; set Q := isHPInnerD (R := R) h
  rw [lintegral_unified_split P Q (f := fun p => ENNReal.ofReal
      (hostPausedRaw (extractHyper p.1) (extractDyn p.2) h t
        - hostPausedRaw (extractHyper p.1) (extractDyn p.2) h s))
    (ENNReal.measurable_ofReal.comp
      ((measurable_hostPausedRaw h t).sub (measurable_hostPausedRaw h s)))]
  have hlaw_xi : HasLaw (fun x : HyperSub H R P true × DynSub H R Q true =>
      (x.1 ⟨.xiHostOs h, rfl⟩ : ℝ)) (gaussianReal 0 1) (unifiedSubMeasure P Q true) :=
    hasLaw_hyperSub_eval (.xiHostOs h) rfl
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (hostPausedRaw (extractHyper (mergeUnified P Q (x, y)).1)
          (extractDyn (mergeUnified P Q (x, y)).2) h t
        - hostPausedRaw (extractHyper (mergeUnified P Q (x, y)).1)
          (extractDyn (mergeUnified P Q (x, y)).2) h s) ∂unifiedSubMeasure P Q false
        ∂unifiedSubMeasure P Q true
      ≤ ∫⁻ x, ENNReal.ofReal ((t - s) * (zToR facZ / 4)
          * Real.exp (-7 + 8 / 100 + (3 / 2) * (x.1 ⟨.xiHostOs h, rfl⟩ : ℝ)))
          ∂unifiedSubMeasure P Q true :=
        lintegral_mono fun x => (hostPaused_inner_bounds h x hst).1
    _ = ∫⁻ xi, ENNReal.ofReal ((t - s) * (zToR facZ / 4)
          * Real.exp (-7 + 8 / 100 + (3 / 2) * xi)) ∂(gaussianReal 0 1) := by
        have hm : Measurable fun xi : ℝ =>
            ENNReal.ofReal ((t - s) * (zToR facZ / 4) * Real.exp (-7 + 8 / 100 + (3 / 2) * xi)) :=
          ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul measurable_id))))
        rw [← hlaw_xi.map_eq, lintegral_map' hm.aemeasurable hlaw_xi.aemeasurable]
    _ = ENNReal.ofReal ((t - s) * (zToR facZ / 4) * Real.exp (-5795 / 1000)) := by
        have hsplit : (fun xi : ℝ => ENNReal.ofReal ((t - s) * (zToR facZ / 4)
              * Real.exp (-7 + 8 / 100 + (3 / 2) * xi)))
            = fun xi => ENNReal.ofReal ((t - s) * (zToR facZ / 4) * Real.exp (-7 + 8 / 100))
              * ENNReal.ofReal (Real.exp ((3 / 2) * xi)) := funext fun xi => by
          rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sub_nonneg.mpr hst)
            (div_nonneg facZ_nonneg_real (by norm_num))) (Real.exp_pos _).le)]
          congr 1; rw [Real.exp_add]; ring
        have hint : Integrable (fun xi => Real.exp ((3 / 2) * xi)) (gaussianReal 0 1) := by
          have h1 := logNorm_lintegral_pow_lt_top 0 (3 / 2) 1
          refine
            ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
            ?_⟩
          rw [HasFiniteIntegral]
          have hne : (fun z => ‖Real.exp ((3 / 2) * z)‖ₑ)
              = fun z => ENNReal.ofReal ((PathSample.logNorm 0 (3 / 2) z) ^ 1) := funext fun z => by
            rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]; simp [PathSample.logNorm]
          rw [hne]; exact h1
        rw [hsplit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => (Real.exp_pos _).le),
          integral_exp_mul_gaussianReal (3 / 2),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sub_nonneg.mpr hst)
            (div_nonneg facZ_nonneg_real (by norm_num))) (Real.exp_pos _).le),
          mul_assoc, ← Real.exp_add]
        congr 3; norm_num
    _ ≤ ENNReal.ofReal ((t - s) * zToR elZ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hf4 : zToR facZ / 4 ≤ zToR ((facZ + 3) / 4) := by
          have : facZ ≤ 4 * ((facZ + 3) / 4) := by omega
          have : (facZ : ℝ) ≤ 4 * (((facZ + 3) / 4 : ℤ) : ℝ) := by exact_mod_cast this
          unfold zToR; rw [div_right_comm]
          exact div_le_div_of_nonneg_right (by linarith) zScale_pos_real.le
        have hex : Real.exp (-5795 / 1000) ≤ zToR (zExpNegHi (5795 * (zScale / 1000))) := by
          have h1 := zExpNegHi_ge (u := 5795 * (zScale / 1000)) (by decide)
          rwa [show -zToR (5795 * (zScale / 1000))
            = -5795 / 1000 by unfold zToR zScale; norm_num] at h1
        have hmul : (zToR facZ / 4) * Real.exp (-5795 / 1000) ≤ zToR elZ := by
          have hnn : 0 ≤ zToR ((facZ + 3) / 4) :=
            div_nonneg (by exact_mod_cast (by have := facZ_pos; omega : (0 : ℤ) ≤ (facZ + 3) / 4))
              zScale_pos_real.le
          exact (mul_le_mul hf4 hex (Real.exp_pos _).le hnn).trans (zMulHi_ge _ _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmul (sub_nonneg.mpr hst)

/-! ### 4.2.3 Stationary busy-fraction via 1-step `wbE` and `mp_shiftPathsM` -/

def wbE (X : Time → ℝ) (M₀ : ℕ) (t : Time) : ℝ≥0∞ :=
  ⨆ q : ℚ, if (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (M₀ : ℝ) then
    ENNReal.ofReal (X t - X (t - (q : ℝ)) - (q : ℝ)) else 0

private theorem wbE_one_step {X : Time → ℝ} (hX : Monotone X) (M₀ n : ℕ) :
    let δq : ℚ := (1 : ℚ) / ((n + 1 : ℕ) : ℚ)
    min (wbE X M₀ 0) (ENNReal.ofReal (δq : ℝ)) + wbE X M₀ (δq : ℝ)
      ≤ wbE X M₀ 0 + ENNReal.ofReal (X (δq : ℝ) - X 0) := by
  intro δq
  set δ : ℝ := (δq : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ, δq]; positivity
  unfold wbE
  rw [ENNReal.add_iSup]
  refine iSup_le fun q => ?_
  split_ifs with hq
  · by_cases hqd : (q : ℝ) ≤ δ
    · have hmono : X 0 ≤ X (δ - (q : ℝ)) := hX (by linarith)
      have hterm : ENNReal.ofReal (X δ - X (δ - (q : ℝ)) - (q : ℝ))
          ≤ ENNReal.ofReal (X δ - X 0) := ENNReal.ofReal_le_ofReal (by linarith [hq.1])
      exact add_le_add (min_le_left _ _) hterm
    · push Not at hqd
      set q' : ℚ := q - δq
      have hq'_eq : (q' : ℝ) = (q : ℝ) - δ := by dsimp only [q', δ]; push_cast; ring
      have hq'0 : (0 : ℝ) ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ (M₀ : ℝ) := ⟨by linarith, by linarith [hq.2]⟩
      by_cases hneg : X δ - X (δ - (q : ℝ)) - (q : ℝ) ≤ 0
      · rw [ENNReal.ofReal_of_nonpos hneg, add_zero]
        exact (min_le_left _ _).trans le_self_add
      · push Not at hneg
        have hstep : δ + (X δ - X (δ - (q : ℝ)) - (q : ℝ))
            = (X 0 - X (0 - (q' : ℝ)) - (q' : ℝ)) + (X δ - X 0) := by
          rw [hq'_eq, show (0 : ℝ) - ((q : ℝ) - δ) = δ - (q : ℝ) by ring]; ring
        calc min (⨆ r : ℚ, _) (ENNReal.ofReal δ) + ENNReal.ofReal (X δ - X (δ - (q : ℝ)) - (q : ℝ))
            ≤ ENNReal.ofReal δ + ENNReal.ofReal (X δ - X (δ - (q : ℝ)) - (q : ℝ)) :=
              add_le_add (min_le_right _ _) le_rfl
          _ = ENNReal.ofReal (δ + (X δ - X (δ - (q : ℝ)) - (q : ℝ))) :=
              (ENNReal.ofReal_add hδ_pos.le hneg.le).symm
          _ = ENNReal.ofReal ((X 0 - X (0 - (q' : ℝ)) - (q' : ℝ)) + (X δ - X 0)) := by rw [hstep]
          _ ≤ ENNReal.ofReal (X 0 - X (0 - (q' : ℝ)) - (q' : ℝ)) + ENNReal.ofReal (X δ - X 0) :=
              ENNReal.ofReal_add_le
          _ ≤ (⨆ r : ℚ, if (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (M₀ : ℝ)
                then ENNReal.ofReal (X 0 - X (0 - (r : ℝ)) - (r : ℝ)) else 0)
              + ENNReal.ofReal (X δ - X 0) :=
              add_le_add (le_iSup_of_le q' (by simp [hq'0])) le_rfl
  · rw [add_zero]; exact (min_le_left _ _).trans le_self_add

private theorem wbE_le_sub {X : Time → ℝ} (hX : Monotone X) (M₀ : ℕ) (t : Time) :
    wbE X M₀ t ≤ ENNReal.ofReal (X t - X (t - (M₀ : ℝ))) := by
  refine iSup_le fun q => ?_
  split_ifs with hq
  · exact ENNReal.ofReal_le_ofReal (by linarith [hX (show t - (M₀ : ℝ) ≤ t
      - (q : ℝ) by linarith [hq.2]), hq.1])
  · exact zero_le

theorem wbE_pos_iff_backlog_pos {X : Time → ℝ} (hX : Monotone X) (ht : Tame X) (t : Time) :
    0 < backlog X t ↔ ∃ M₀ : ℕ, 0 < wbE X M₀ t := by
  constructor
  · intro hpos
    have h1 := isBacklog_backlog ht hX t
    by_contra hnot; push Not at hnot
    have hle0 : backlog X t ≤ 0 := by
      refine h1.2 ?_
      rintro _ ⟨u, hut, rfl⟩
      have hsub : ∀ q : ℚ, 0 ≤ (q : ℝ) → X t - X (t - (q : ℝ)) - (q : ℝ) ≤ 0 := fun q hq0 => by
        set M₀ : ℕ := Nat.ceil (q : ℝ)
        have hqM : (q : ℝ) ≤ (M₀ : ℝ) := Nat.le_ceil _
        have h0 := nonpos_iff_eq_zero.mp (hnot M₀)
        have hq_le : ENNReal.ofReal (X t - X (t - (q : ℝ)) - (q : ℝ)) ≤ 0 := by
          have := le_iSup (fun r : ℚ => if (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (M₀ : ℝ) then
            ENNReal.ofReal (X t - X (t - (r : ℝ)) - (r : ℝ)) else 0) q
          change (if (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (M₀ : ℝ) then _ else 0) ≤ wbE X M₀ t at this
          rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hq0, hqM⟩ hn), h0] at this; exact this
        exact ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hq_le)
      by_contra hgt; push Not at hgt
      set ε := X t - X u - (t - u)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - u < t - u + ε / 2 by linarith)
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
      have htu : t - (q : ℝ) ≤ u := by linarith
      have := hsub q hq0
      linarith [hX htu]
    linarith
  · rintro ⟨M₀, hpos⟩
    have h1 := isBacklog_backlog ht hX t
    by_contra hnot; push Not at hnot
    have hle0 : wbE X M₀ t ≤ 0 := by
      refine iSup_le fun q => ?_
      split_ifs with hq
      · have hle : X t - X (t - (q : ℝ)) - (t - (t - (q : ℝ))) ≤ backlog X t :=
          h1.1 ⟨t - (q : ℝ), by linarith [hq.1], rfl⟩
        have : X t - X (t - (q : ℝ)) - (q : ℝ) ≤ 0 := by linarith
        rw [ENNReal.ofReal_of_nonpos this]
      · exact le_rfl
    exact not_lt_of_ge hle0 hpos

private theorem hostPausedRawM_shift_extract (dep : Deployment H R) (h : H) (δ : ℝ) :
    ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure, ∀ t : Time,
      lp_hostPausedRawM (shiftPathsM dep (fun _ => -δ) (extractPaths p)) h t
      = hostPausedRaw (extractHyper p.1) (extractDyn p.2) h (t + δ)
        - hostPausedRaw (extractHyper p.1) (extractDyn p.2) h δ := by
  set A : Set (UnifiedSpace H R) := {p | ∃ k : ℤ,
    pausedPath (p.1 (.swHostCells h)) (PathSample.hostSwRate (extractHyper p.1) h * δ) = (k : ℝ)}
  have hAe : ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure, p ∈ A := by
    set P : HyperCoord H R → Bool := fun c => match c with | .swHostCells _ => false | _ => true
    set Q : DynCoord H R → Bool := fun _ => true
    have hmeas : MeasurableSet A := by
      have hm_eval : Measurable fun p : UnifiedSpace H R =>
          pausedPath (p.1 (.swHostCells h)) (PathSample.hostSwRate (extractHyper p.1) h * δ) :=
        show Measurable ((fun q : Cells × ℝ => pausedPath q.1 q.2) ∘
            fun p : UnifiedSpace H R => (p.1 (.swHostCells h),
              PathSample.hostSwRate (extractHyper p.1) h * δ)) from
          measurable_pausedPath_uncurry.comp
            (((measurable_pi_apply (HyperCoord.swHostCells h)).comp measurable_fst).prodMk
              (((lp_measurable_logNorm _ _).comp
                ((measurable_pi_apply (HyperCoord.swHostRateG h)).comp measurable_fst)).mul_const
                  δ))
      have hA_eq : A = (fun p : UnifiedSpace H R =>
          pausedPath (p.1 (.swHostCells h)) (PathSample.hostSwRate (extractHyper p.1) h * δ)) ⁻¹'
          Set.range (Int.cast : ℤ → ℝ) := by ext p; simp [A, eq_comm]
      rw [hA_eq]; exact (Set.countable_range _).measurableSet.preimage hm_eval
    rw [ae_iff]
    change unifiedMeasure Aᶜ = 0
    rw [measure_unified_split P Q hmeas.compl]
    have h0 : ∀ x, unifiedSubMeasure P Q false {y | mergeUnified P Q (x, y) ∈ Aᶜ} = 0 := fun x => by
      set u : ℝ := PathSample.logNorm (Real.log (1 / 300)) 1 (x.1 ⟨.swHostRateG h, rfl⟩) * δ
      have hae_u := ae_int_pausedPath_dirac u
      have hlaw := hasLaw_hyperSub_eval (P := P) (Q := Q) (b := false) (.swHostCells h) rfl
      have hpre : {y : HyperSub H R P false × DynSub H R Q false | mergeUnified P Q (x, y) ∈ Aᶜ}
          = (fun y => y.1 ⟨.swHostCells h, rfl⟩) ⁻¹' {c : Cells | ¬ ∃ k : ℤ, pausedPath c u
              = (k : ℝ)} := by
        ext y; simp [A, mergeUnified, mergePi, P, PathSample.hostSwRate, extractHyper,
          extractHyperCoord, u]
      have hm_set : MeasurableSet {c : Cells | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)} := by
        have : {c : Cells | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)}
            = (fun c => pausedPath c u) ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
          ext c; simp [eq_comm]
        rw [this]
        exact (Set.countable_range _).measurableSet.compl.preimage
          (Unisono.Spec.GenerativeWorld.measurable_pausedPath u)
      rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm_set, hlaw.map_eq]
      exact ae_iff.mp hae_u
    simp only [Set.mem_compl_iff] at h0; simp [h0]
  filter_upwards [hAe] with p ⟨k₀, hk₀⟩ t
  set θ := extractHyper p.1; set ω := extractDyn p.2
  have hreg := extractRegular p.1 p.2
  have hrc : PathsRightCont θ ω := extractRightCont p.1 p.2
  have hsh := shiftPathsM_eq_shiftPaths hrc dep (fun _ => -δ)
  change lp_hostPausedRawM (shiftPathsM dep (fun _ => -δ) (θ, ω)) h t = _
  rw [hsh]
  set θ' := shiftHyperPaths dep (fun _ => -δ) θ
  set ω' := shiftDynPaths dep (fun _ => -δ) θ ω
  have hrc_add : ∀ (f : Time → ℝ) (a c : ℝ),
      (∀ v, ContinuousWithinAt f (Set.Ici v) v) →
      ∀ v, ContinuousWithinAt (fun x => f (x + a) - c) (Set.Ici v) v := fun f a c hf v => by
    have h1 : ContinuousWithinAt (fun x : ℝ => x + a) (Set.Ici v) v :=
      (continuous_id.add continuous_const).continuousWithinAt
    have hmap : Set.MapsTo (fun x : ℝ => x + a) (Set.Ici v) (Set.Ici (v + a)) :=
      fun x hx => by have hx' : v ≤ x := hx; exact add_le_add_left hx' a
    exact ((hf (v + a)).comp (f := fun x : ℝ => x + a) h1 hmap).sub continuousWithinAt_const
  have hrm' : ∀ v, regimeIdxM (θ' (.swHostCells h)) (PathSample.hostSwRate θ' h) v
      = regimeIdx (θ' (.swHostCells h)) (PathSample.hostSwRate θ' h) v := fun v => by
    unfold regimeIdxM regimeIdx
    change ⌊valueAfter (fun x => θ (.swHostCells h) (x + -(PathSample.hostSwRate θ h * (-δ)))
      - θ (.swHostCells h) (-(PathSample.hostSwRate θ h * (-δ)))) _⌋ = _
    rw [valueAfter_eq (hrc_add _ _ _ (hrc.swHost_rc h) _)]; rfl
  have hrate' : ∀ ph k v, hostPauseRateM θ' h ph k v = hostPauseRate θ' h ph k v := fun ph k v => by
    unfold hostPauseRateM hostPauseRate hostBlockLoadM PathSample.hostBlockLoad hostGPM
      PathSample.hostGP
    have h0 : valueAfter (θ' (.hostModGP h 0)) (v / PathSample.logNorm (Real.log 120) (3 / 5)
        (θ' (.hostModTimeG h 0)))
          = θ' (.hostModGP h 0) (v / PathSample.logNorm (Real.log 120) (3 / 5)
        (θ' (.hostModTimeG h 0))) :=
      valueAfter_eq
        (((hreg.hostMod_cont h 0).comp
        (continuous_id.add continuous_const)).continuousAt.continuousWithinAt)
    have h1 : valueAfter (θ' (.hostModGP h 1)) (v / PathSample.logNorm (Real.log 120) (3 / 5)
        (θ' (.hostModTimeG h 1)))
          = θ' (.hostModGP h 1) (v / PathSample.logNorm (Real.log 120) (3 / 5)
        (θ' (.hostModTimeG h 1))) :=
      valueAfter_eq
        (((hreg.hostMod_cont h 1).comp
        (continuous_id.add continuous_const)).continuousAt.continuousWithinAt)
    simp only [h0, h1]
  have hrawM_eq : lp_hostPausedRawM (θ', ω') h t = hostPausedRaw θ' ω' h t := by
    unfold lp_hostPausedRawM hostPausedRawMTerm hostPausedRaw switchedCoxRaw
    dsimp only; rw [hrm' t]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp0 : ∀ v, valueAfter (ω' (.hostPauseCells h 0 k)) v = ω' (.hostPauseCells h 0 k) v :=
      fun v => valueAfter_eq (hrc_add _ _ _ (hrc.hostPause_rc h 0 _) v)
    have hp1 : ∀ v, valueAfter (ω' (.hostPauseCells h 1 k)) v = ω' (.hostPauseCells h 1 k) v :=
      fun v => valueAfter_eq (hrc_add _ _ _ (hrc.hostPause_rc h 1 _) v)
    rw [hp0, hp1]
    have hI0 : (∫ v in (0 : ℝ)..t,
      if regimeIdxM (θ' (.swHostCells h)) (PathSample.hostSwRate θ' h) v = k
          then hostPauseRateM θ' h 0 k v else 0)
        = regimeCumIntensity (θ' (.swHostCells h)) (PathSample.hostSwRate θ' h)
            (hostPauseRate θ' h 0) k t := by
      unfold regimeCumIntensity
      exact intervalIntegral.integral_congr fun v _ => by rw [hrm' v, hrate']
    have hI1 : (∫ v in (0 : ℝ)..t,
      if regimeIdxM (θ' (.swHostCells h)) (PathSample.hostSwRate θ' h) v = k
          then hostPauseRateM θ' h 1 k v else 0)
        = regimeCumIntensity (θ' (.swHostCells h)) (PathSample.hostSwRate θ' h)
            (hostPauseRate θ' h 1) k t := by
      unfold regimeCumIntensity
      exact intervalIntegral.integral_congr fun v _ => by rw [hrm' v, hrate']
    rw [hI0, hI1]; unfold hostPauseRate; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  rw [hrawM_eq]
  have hk₀' : θ (.swHostCells h) (-(PathSample.hostSwRate θ h * (-δ))) = (k₀ : ℝ) := by
    simpa [θ, extractHyper, extractHyperCoord, mul_neg, neg_neg] using hk₀
  have hswIdx : hostSwIdx θ (fun _ => -δ) h = k₀ := by
    unfold hostSwIdx; rw [hk₀', Int.floor_intCast]
  have hshift := switchedCoxRaw_shift (hreg.swHost_zero h) (hreg.swHost_mono h)
    (PathSample.logNorm_pos _ _ _).le hk₀'
    (rate₁ := hostPauseRate θ h 0) (rate₂ := hostPauseRate θ h 1)
    (mean₁ := PathSample.hostPauseMean₁ θ h) (mean₂ := PathSample.hostPauseMean₂ θ h)
    (M₁ := fun m => (hostPauseRate_props' θ h (hreg.hostMod_cont h) 0 m).2.2.choose)
    (M₂ := fun m => (hostPauseRate_props' θ h (hreg.hostMod_cont h) 1 m).2.2.choose)
    (fun m => (hostPauseRate_props' θ h (hreg.hostMod_cont h) 0 m).1)
    (fun m => (hostPauseRate_props' θ h (hreg.hostMod_cont h) 1 m).1)
    (fun m => (hostPauseRate_props' θ h (hreg.hostMod_cont h) 0 m).2.1)
    (fun m => (hostPauseRate_props' θ h (hreg.hostMod_cont h) 1 m).2.1)
    (fun m => (hostPauseRate_props' θ h (hreg.hostMod_cont h) 0 m).2.2.choose_spec)
    (fun m => (hostPauseRate_props' θ h (hreg.hostMod_cont h) 1 m).2.2.choose_spec)
    (fun m => hreg.hostPause_zero h 0 m) (fun m => hreg.hostPause_zero h 1 m) t
  have hsub_eq : t - (-δ) = t + δ := by ring
  have hneg_eq : -(-δ) = δ := neg_neg δ
  rw [hsub_eq, hneg_eq] at hshift
  have hgp : ∀ idx u, PathSample.hostGP θ' h idx u = PathSample.hostGP θ h idx (u + δ) :=
      fun idx u => by
    unfold PathSample.hostGP
    change θ (.hostModGP h idx)
      (u / PathSample.logNorm (Real.log 120) (3 / 5) (θ (.hostModTimeG h idx))
      + -(-δ / PathSample.logNorm (Real.log 120) (3 / 5) (θ (.hostModTimeG h idx)))) = _
    have hτ : PathSample.logNorm (Real.log 120) (3 / 5) (θ (.hostModTimeG h idx)) ≠ 0 :=
      (PathSample.logNorm_pos _ _ _).ne'
    exact congrArg (θ (.hostModGP h idx)) (by field_simp [hτ])
  have hrp : ∀ idx m, θ' (.hostRegimeParam h idx m) = θ (.hostRegimeParam h idx (m + k₀)) :=
      fun idx m => by
    change θ (.hostRegimeParam h idx (m + hostSwIdx θ (fun _ => -δ) h)) = _
    rw [hswIdx]
  have hxiO : PathSample.xiOs θ' h = PathSample.xiOs θ h := rfl
  have hxiN : PathSample.xiNet θ' h = PathSample.xiNet θ h := rfl
  have hbl : ∀ m u, PathSample.hostBlockLoad θ' h m u 0
      = PathSample.hostBlockLoad θ h (m + k₀) (u + δ) 0 := fun m u => by
    unfold PathSample.hostBlockLoad
    simp only [hxiO, hxiN, hrp, hgp]
  have hr : ∀ ph, hostPauseRate θ' h ph
      = fun m u => hostPauseRate θ h ph (m + k₀) (u + δ) := fun ph => by
    funext m u; unfold hostPauseRate PathSample.hostPauseWeight PathSample.hostPauseMean₁
      PathSample.hostPauseMean₂
    simp only [hbl, hxiO, hrp]
  have hm1 : PathSample.hostPauseMean₁ θ' h = fun m => PathSample.hostPauseMean₁ θ h (m + k₀) := by
    funext m; unfold PathSample.hostPauseMean₁; simp only [hxiO, hrp]
  have hm2 : PathSample.hostPauseMean₂ θ' h = fun m => PathSample.hostPauseMean₂ θ h (m + k₀) := by
    funext m; unfold PathSample.hostPauseMean₂; simp only [hxiO, hrp]
  have hp : ∀ ph, (fun m => ω' (.hostPauseCells h ph m))
      = fun m v => ω (.hostPauseCells h ph (m + k₀))
          (v + regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (hostPauseRate θ h ph) (m + k₀) δ)
        - ω (.hostPauseCells h ph (m + k₀))
          (regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (hostPauseRate θ h ph) (m + k₀) δ) := fun ph => by
    funext m v
    change ω (.hostPauseCells h ph (m + hostSwIdx θ (fun _ => -δ) h))
        (v + regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (hostPauseRate θ h ph) (m + hostSwIdx θ (fun _ => -δ) h) (-(-δ)))
      - ω (.hostPauseCells h ph (m + hostSwIdx θ (fun _ => -δ) h))
        (regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (hostPauseRate θ h ph) (m + hostSwIdx θ (fun _ => -δ) h) (-(-δ))) = _
    rw [hswIdx, hneg_eq]
  have hsw_sh : θ' (.swHostCells h)
      = fun v => θ (.swHostCells h) (v + -(PathSample.hostSwRate θ h * (-δ)))
        - θ (.swHostCells h) (-(PathSample.hostSwRate θ h * (-δ))) := rfl
  change switchedCoxRaw (θ' (.swHostCells h)) (PathSample.hostSwRate θ h)
    (hostPauseRate θ' h 0) (hostPauseRate θ' h 1)
    (PathSample.hostPauseMean₁ θ' h) (PathSample.hostPauseMean₂ θ' h)
    (fun m => ω' (.hostPauseCells h 0 m)) (fun m => ω' (.hostPauseCells h 1 m)) t = _
  rw [hsw_sh, hr 0, hr 1, hm1, hm2, hp 0, hp 1]
  unfold hostPausedRaw
  have hhr0 : hostPauseRate θ h 0 = fun m t =>
      PathSample.hostPauseWeight θ h m * PathSample.hostBlockLoad θ h m t 0 /
        (PathSample.hostPauseWeight θ h m * PathSample.hostPauseMean₁ θ h m
          + (1 - PathSample.hostPauseWeight θ h m) * PathSample.hostPauseMean₂ θ h m) := by
    funext m t; unfold hostPauseRate; simp
  have hhr1 : hostPauseRate θ h 1 = fun m t =>
      (1 - PathSample.hostPauseWeight θ h m) * PathSample.hostBlockLoad θ h m t 0 /
        (PathSample.hostPauseWeight θ h m * PathSample.hostPauseMean₁ θ h m
          + (1 - PathSample.hostPauseWeight θ h m) * PathSample.hostPauseMean₂ θ h m) := by
    funext m t; unfold hostPauseRate; simp
  rw [← hhr0, ← hhr1]
  change switchedCoxRaw
      (fun v => θ (.swHostCells h) (v + -(PathSample.hostSwRate θ h * (-δ)))
        - θ (.swHostCells h) (-(PathSample.hostSwRate θ h * (-δ))))
      (PathSample.hostSwRate θ h) _ _ _ _ _ _ t = _
  simp only [mul_neg, neg_neg, sub_neg_eq_add] at hshift ⊢
  exact hshift

theorem prob_hostPaused_backlog_pos_det [DecidableEq H] (dep : Deployment H R) (h : H)
    (t : Time) :
    unifiedMeasure {p : UnifiedSpace H R |
        0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) t}
      ≤ ENNReal.ofReal (zToR elZ) := by
  have hm_wbM : ∀ (M₀ : ℕ) (u : Time),
      Measurable fun q : PathSpace H R => wbE (lp_hostPausedRawM q h) M₀ u := fun M₀ u =>
    Measurable.iSup fun r => by
      split_ifs
      · exact ENNReal.measurable_ofReal.comp
          (((lp_measurable_hostPausedRawM h u).sub
              (lp_measurable_hostPausedRawM h (u - (r : ℝ)))).sub
            measurable_const)
      · exact measurable_const
  have hm_ext : Measurable (extractPaths (H := H) (R := R)) := measurable_extract
  have hwb_shift : ∀ (M₀ : ℕ) (δ : ℝ),
      ∫⁻ p : UnifiedSpace H R,
          wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ δ ∂unifiedMeasure
        = ∫⁻ p : UnifiedSpace H R,
          wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0 ∂unifiedMeasure
              := by
    intro M₀ δ
    have hpt1 : ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure,
        wbE (lp_hostPausedRawM (shiftPathsM dep (fun _ => -δ) (extractPaths p)) h) M₀ 0
          = wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ δ := by
      filter_upwards [hostPausedRawM_shift_extract dep h δ, hostPaused_ae_eq_raw h] with p hsh hraw
      rw [hraw]; unfold wbE; refine iSup_congr fun q => ?_; split_ifs
      · rw [hsh 0, hsh (0 - (q : ℝ))]; congr 1; ring_nf
      · rfl
    have hpt2 : ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure,
        wbE (lp_hostPausedRawM (extractPaths p) h) M₀ 0
          = wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0 := by
      filter_upwards [hostPaused_ae_eq_raw h] with p hraw
      rw [hraw]; unfold wbE
      refine iSup_congr fun q => by split_ifs <;> simp [hostPausedRawM_extract]
    rw [← lintegral_congr_ae hpt1, ← lintegral_congr_ae hpt2]
    have hmp := mp_shiftPathsM dep (fun _ => -δ)
    have h1 := lintegral_map (μ := unifiedMeasure) (hm_wbM M₀ 0) (hmp.measurable.comp hm_ext)
    have h2 := lintegral_map (μ := unifiedMeasure) (hm_wbM M₀ 0) hm_ext
    have hmap_eq : unifiedMeasure.map (shiftPathsM dep (fun _ => -δ) ∘ extractPaths)
        = pathMeasure := by
      rw [← Measure.map_map hmp.measurable hm_ext, map_extractPaths_eq, hmp.map_eq]
    rw [hmap_eq] at h1; rw [map_extractPaths_eq] at h2
    exact h1.symm.trans h2
  have hmono_hp : ∀ p : UnifiedSpace H R,
      Monotone (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) := fun p => by
    unfold PathSample.hostPaused; exact switchedCox_monotone ..
  have htame_hp : ∀ p : UnifiedSpace H R,
      Tame (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) := fun p => by
    unfold PathSample.hostPaused; exact switchedCox_tame ..
  have h0 : unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) 0}
      ≤ ENNReal.ofReal (zToR elZ) := by
    have hM : ∀ M₀ : ℕ, unifiedMeasure {p : UnifiedSpace H R |
        0 < wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0}
        ≤ ENNReal.ofReal (zToR elZ) := fun M₀ => by
      have hfin : ∫⁻ p : UnifiedSpace H R,
          wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0 ∂unifiedMeasure
          < ⊤ := by
        have hle := lintegral_mono (μ := unifiedMeasure) fun p : UnifiedSpace H R =>
          wbE_le_sub (hmono_hp p) M₀ 0
        have hsub := lintegral_hostPaused_sub_le (H := H) (R := R) h (s := 0 - (M₀ : ℝ)) (t := 0)
          (by linarith [Nat.cast_nonneg (α := ℝ) M₀])
        exact lt_of_le_of_lt (hle.trans hsub) ENNReal.ofReal_lt_top
      have hn : ∀ n : ℕ,
          ∫⁻ p : UnifiedSpace H R,
              min (((n + 1 : ℕ) : ℝ≥0∞)
                * wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0) 1
              ∂unifiedMeasure
            ≤ ENNReal.ofReal (zToR elZ) := fun n => by
        set δq : ℚ := (1 : ℚ) / ((n + 1 : ℕ) : ℚ)
        set δ : ℝ := (δq : ℝ)
        have hδ_pos : 0 < δ := by dsimp only [δ, δq]; positivity
        have hstep_pt : ∀ p : UnifiedSpace H R,
            min (wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0)
              (ENNReal.ofReal δ)
              + wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ δ
            ≤ wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0
              + ENNReal.ofReal (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h δ
                - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h 0) := fun p =>
          wbE_one_step (hmono_hp p) M₀ n
        have hm0 : AEMeasurable (fun p : UnifiedSpace H R =>
            wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0) unifiedMeasure
              :=
          ((hm_wbM M₀ 0).comp hm_ext).aemeasurable.congr
            ((hostPaused_ae_eq_raw h).mono fun p hp => by
              dsimp only [Function.comp_def]; rw [hp]; unfold wbE
              exact iSup_congr fun q => by split_ifs <;> simp [hostPausedRawM_extract])
        have hmd : AEMeasurable (fun p : UnifiedSpace H R =>
            wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ δ) unifiedMeasure
              :=
          ((hm_wbM M₀ δ).comp hm_ext).aemeasurable.congr
            ((hostPaused_ae_eq_raw h).mono fun p hp => by
              dsimp only [Function.comp_def]; rw [hp]; unfold wbE
              exact iSup_congr fun q => by split_ifs <;> simp [hostPausedRawM_extract])
        have hinc_le := lintegral_hostPaused_sub_le (H := H) (R := R) h (s := 0) (t := δ) hδ_pos.le
        rw [sub_zero] at hinc_le
        have hint_le : ∫⁻ p : UnifiedSpace H R,
          min (wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0)
              (ENNReal.ofReal δ) ∂unifiedMeasure
            + ∫⁻ p : UnifiedSpace H R,
              wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ δ ∂unifiedMeasure
          ≤ ∫⁻ p : UnifiedSpace H R,
            wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0 ∂unifiedMeasure
            + ENNReal.ofReal (δ * zToR elZ) := by
          rw [← lintegral_add_right' _ hmd]
          calc ∫⁻ p,
            (min (wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0)
            (ENNReal.ofReal δ)
                  + wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ δ)
                    ∂unifiedMeasure
              ≤ ∫⁻ p, (wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0
                  + ENNReal.ofReal (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h δ
                    - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h 0))
                      ∂unifiedMeasure :=
                lintegral_mono hstep_pt
            _ = ∫⁻ p,
              wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0 ∂unifiedMeasure
                + ∫⁻ p,
                  ENNReal.ofReal (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h δ
                    - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h 0) ∂unifiedMeasure
                      :=
                lintegral_add_left' hm0 _
            _ ≤ _ := add_le_add le_rfl hinc_le
        rw [hwb_shift M₀ δ, add_comm (∫⁻ p, wbE _ M₀ 0 ∂unifiedMeasure)] at hint_le
        have hcancel := ENNReal.le_of_add_le_add_right hfin.ne hint_le
        have hmul := mul_le_mul_of_nonneg_left hcancel (zero_le : (0 : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞))
        rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (n + 1))] at hmul
        have hpt_eq : ∀ p : UnifiedSpace H R,
            ((n + 1 : ℕ) : ℝ≥0∞)
              * min (wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0)
                (ENNReal.ofReal δ)
            = min (((n + 1 : ℕ) : ℝ≥0∞)
              * wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0) 1 :=
          fun p => by
            have hmul_min : ∀ a b c : ℝ≥0∞, a * min b c = min (a * b) (a * c) := fun a b c => by
              rcases le_total b c with hbc | hbc
              · rw [min_eq_left hbc, min_eq_left (mul_le_mul_of_nonneg_left hbc zero_le)]
              · rw [min_eq_right hbc, min_eq_right (mul_le_mul_of_nonneg_left hbc zero_le)]
            rw [hmul_min]; congr 1
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            have : ((n + 1 : ℕ) : ℝ) * δ = 1 := by dsimp only [δ, δq]; push_cast; field_simp
            rw [this, ENNReal.ofReal_one]
        simp_rw [hpt_eq] at hmul
        refine hmul.trans ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        have : ((n + 1 : ℕ) : ℝ) * (δ * zToR elZ) = zToR elZ := by
          dsimp only [δ, δq]; push_cast; field_simp
        rw [this]
      have hm_n : ∀ n : ℕ, AEMeasurable (fun p : UnifiedSpace H R =>
          min (((n + 1 : ℕ) : ℝ≥0∞)
            * wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0) 1)
          unifiedMeasure := fun n =>
        ((measurable_const.mul ((hm_wbM M₀ 0).comp hm_ext)).min measurable_const).aemeasurable.congr
          ((hostPaused_ae_eq_raw h).mono fun p hp => by
            dsimp only [Function.comp_def, Pi.mul_apply]; rw [hp]; congr 2; unfold wbE
            exact iSup_congr fun q => by split_ifs <;> simp [hostPausedRawM_extract])
      have hmono : Monotone fun n (p : UnifiedSpace H R) =>
          min (((n + 1 : ℕ) : ℝ≥0∞)
            * wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0) 1 :=
        fun a b hab p => min_le_min_right 1
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hab 1) zero_le)
      have hsup_eq : (fun p : UnifiedSpace H R => ⨆ n : ℕ,
            min (((n + 1 : ℕ) : ℝ≥0∞)
              * wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0) 1)
          = {p : UnifiedSpace H R | 0
              < wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0}.indicator 1
              := by
        funext p
        set v := wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0
        by_cases hv : 0 < v
        · rw [Set.indicator_of_mem hv, Pi.one_apply]
          refine le_antisymm (iSup_le fun n => min_le_right _ _) ?_
          rcases eq_or_ne v ⊤ with htop | htop
          · exact le_iSup_of_le 0 (by simp [htop])
          · have hv_pos : 0 < v.toReal := ENNReal.toReal_pos hv.ne' htop
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / v.toReal)
            refine le_iSup_of_le N (le_min ?_ le_rfl)
            have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * v.toReal := by
              have hlt : 1 / v.toReal < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
              exact ((div_lt_iff₀ hv_pos).mp hlt).le
            calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
              _ ≤ ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * v.toReal) := ENNReal.ofReal_le_ofReal h1
              _ = ((N + 1 : ℕ) : ℝ≥0∞) * v := by
                  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
                    ENNReal.ofReal_toReal htop]
        · have hv0 : v = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hv)
          rw [Set.indicator_of_notMem hv]; simp [hv0]
      have hms : MeasurableSet {p : UnifiedSpace H R |
          0 < wbE (lp_hostPausedRawM (extractPaths p) h) M₀ 0} :=
        measurableSet_lt measurable_const ((hm_wbM M₀ 0).comp hm_ext)
      have hae_set : ({p : UnifiedSpace H R |
            0 < wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0} : Set _)
          =ᵐ[unifiedMeasure] {p : UnifiedSpace H R |
            0 < wbE (lp_hostPausedRawM (extractPaths p) h) M₀ 0} :=
        (hostPaused_ae_eq_raw h).mono fun p hp => by
          change (0 < wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0) ↔
            (0 < wbE (lp_hostPausedRawM (extractPaths p) h) M₀ 0)
          rw [hp]
          have heq : wbE (hostPausedRaw (extractHyper p.1) (extractDyn p.2) h) M₀ 0
              = wbE (lp_hostPausedRawM (extractPaths p) h) M₀ 0 := by
            unfold wbE; exact iSup_congr fun q => by split_ifs <;> simp [hostPausedRawM_extract]
          rw [heq]
      calc unifiedMeasure {p | 0
        < wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0}
          = unifiedMeasure {p | 0 < wbE (lp_hostPausedRawM (extractPaths p) h) M₀ 0} :=
            measure_congr hae_set
        _ = ∫⁻ p, {p | 0
          < wbE (lp_hostPausedRawM (extractPaths p) h) M₀ 0}.indicator 1 p ∂unifiedMeasure :=
            (lintegral_indicator_one hms).symm
        _ = ∫⁻ p, {p | 0
          < wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0}.indicator 1 p
              ∂unifiedMeasure := by
            refine lintegral_congr_ae (hae_set.mono fun p hp => ?_)
            by_cases h1 : p ∈ {p | 0
              < wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0}
            · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hp.mp h1)]
            · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hp.mpr h1)]
        _ = ∫⁻ p, ⨆ n : ℕ, min (((n + 1 : ℕ) : ℝ≥0∞)
              * wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0) 1
                  ∂unifiedMeasure := by
            rw [hsup_eq]
        _ = ⨆ n : ℕ, ∫⁻ p, min (((n + 1 : ℕ) : ℝ≥0∞)
              * wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0) 1
                ∂unifiedMeasure :=
            lintegral_iSup' hm_n (ae_of_all _ fun p a b hab => hmono hab p)
        _ ≤ ENNReal.ofReal (zToR elZ) := iSup_le hn
    have hunion : {p : UnifiedSpace H R |
          0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) 0}
        = ⋃ M₀ : ℕ, {p | 0
            < wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact wbE_pos_iff_backlog_pos (hmono_hp p) (htame_hp p) 0
    have hmonoM : Monotone fun M₀ : ℕ =>
        {p : UnifiedSpace H R | 0
          < wbE (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) M₀ 0} :=
      fun a b hab p hp => by
        change 0 < wbE _ b 0
        change 0 < wbE _ a 0 at hp
        refine lt_of_lt_of_le hp (iSup_mono fun q => ?_)
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨h1.1, h1.2.trans (by exact_mod_cast hab)⟩ h2
        · exact zero_le
        · exact le_rfl
    rw [hunion, hmonoM.measure_iUnion]
    exact iSup_le hM
  have hM_set : MeasurableSet {q : PathSpace H R | ∃ M₀ : ℕ, 0
      < wbE (lp_hostPausedRawM q h) M₀ 0} := by
    rw [show {q : PathSpace H R | ∃ M₀ : ℕ, 0 < wbE (lp_hostPausedRawM q h) M₀ 0}
      = ⋃ M₀ : ℕ, {q : PathSpace H R | 0 < wbE (lp_hostPausedRawM q h) M₀ 0} by ext; simp]
    exact MeasurableSet.iUnion fun M₀ => measurableSet_lt measurable_const (hm_wbM M₀ 0)
  have hmp := mp_shiftPathsM dep (fun _ => -t)
  have hmap_sh : unifiedMeasure.map (shiftPathsM dep (fun _ => -t) ∘ extractPaths)
      = pathMeasure := by
    rw [← Measure.map_map hmp.measurable hm_ext, map_extractPaths_eq, hmp.map_eq]
  have hae_t : ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure,
      (0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) t)
      ↔ (∃ M₀ : ℕ, 0
          < wbE (lp_hostPausedRawM (shiftPathsM dep (fun _ => -t) (extractPaths p)) h) M₀ 0) := by
    filter_upwards [hostPausedRawM_shift_extract dep h t, hostPaused_ae_eq_raw h] with p hsh hraw
    rw [wbE_pos_iff_backlog_pos (hmono_hp p) (htame_hp p) t, hraw]
    refine exists_congr fun M₀ => ?_
    have heq : wbE (lp_hostPausedRawM (shiftPathsM dep (fun _ => -t) (extractPaths p)) h) M₀ 0
        = wbE (hostPausedRaw (extractHyper p.1) (extractDyn p.2) h) M₀ t := by
      unfold wbE; refine iSup_congr fun q => ?_; split_ifs
      · rw [hsh 0, hsh (0 - (q : ℝ))]; congr 1; ring_nf
      · rfl
    rw [heq]
  have hae_0 : ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure,
      (0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) 0)
      ↔ (∃ M₀ : ℕ, 0 < wbE (lp_hostPausedRawM (extractPaths p) h) M₀ 0) := by
    filter_upwards [hostPaused_ae_eq_raw h] with p hraw
    rw [wbE_pos_iff_backlog_pos (hmono_hp p) (htame_hp p) 0, hraw]
    refine exists_congr fun M₀ => ?_
    have heq : wbE (lp_hostPausedRawM (extractPaths p) h) M₀ 0
        = wbE (hostPausedRaw (extractHyper p.1) (extractDyn p.2) h) M₀ 0 := by
      unfold wbE; exact iSup_congr fun q => by split_ifs <;> simp [hostPausedRawM_extract]
    rw [heq]
  have hshift_eq : unifiedMeasure {p : UnifiedSpace H R |
        0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) t}
      = unifiedMeasure {p : UnifiedSpace H R |
        0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) 0} := by
    have heqt : ({p : UnifiedSpace H R |
          0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) t} : Set _)
        =ᵐ[unifiedMeasure] ((shiftPathsM dep (fun _ => -t) ∘ extractPaths) ⁻¹'
          {q : PathSpace H R | ∃ M₀ : ℕ, 0 < wbE (lp_hostPausedRawM q h) M₀ 0}) :=
      hae_t.mono fun p hp => hp
    have heq0 : ({p : UnifiedSpace H R |
          0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) 0} : Set _)
        =ᵐ[unifiedMeasure] (extractPaths ⁻¹'
          {q : PathSpace H R | ∃ M₀ : ℕ, 0 < wbE (lp_hostPausedRawM q h) M₀ 0}) :=
      hae_0.mono fun p hp => hp
    rw [measure_congr heqt, measure_congr heq0]
    have hpre1 := Measure.map_apply (μ := unifiedMeasure) (hmp.measurable.comp hm_ext) hM_set
    have hpre2 := Measure.map_apply (μ := unifiedMeasure) hm_ext hM_set
    rw [hmap_sh] at hpre1; rw [map_extractPaths_eq] at hpre2
    exact hpre1.symm.trans hpre2
  rw [hshift_eq]; exact h0

end ClocksAndHostPaused

section DevCbJitterAndFifoBounds

open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous Tame backlog isBacklog_backlog
  valueAfter valueAfter_eq backlogM measurable_backlogM backlogM_eq)
open Unisono.Spec.StreamingWorld (fifoMax)

private theorem zExpNegHi_nonneg (u : ℤ) : 0 ≤ zExpNegHi u := by
  unfold zExpNegHi; split_ifs
  · exact zScale_pos_int.le
  · have hden : 0 < zTaylorExpLo u := lt_of_lt_of_le zScale_pos_int (zTaylorExpLo_ge_scale u)
    unfold zDivHi; exact Int.ediv_nonneg (by nlinarith [zScale_pos_int]) hden.le

private theorem unitExp_lintegral_pow' (p : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((max 0 x) ^ p) ∂unitExp = ENNReal.ofReal (p.factorial : ℝ) := by
  unfold unitExp expMeasure gammaMeasure
  have hm1 : AEMeasurable (gammaPDF 1 1) volume :=
    ((measurable_gammaPDFReal 1 1).ennreal_ofReal : Measurable (gammaPDF 1 1)).aemeasurable
  have hm2 : AEMeasurable (fun x : ℝ => ENNReal.ofReal ((max 0 x) ^ p)) volume :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.max measurable_id).pow_const p)).aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ hm1 hm2]
  have hpt : ∀ x : ℝ, gammaPDF 1 1 x * ENNReal.ofReal ((max 0 x) ^ p)
      = ENNReal.ofReal (p.factorial : ℝ) * gammaPDF ((p : ℝ) + 1) 1 x := fun x => by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [max_eq_right hx, Real.Gamma_nat_eq_factorial p]
      simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul,
        add_sub_cancel_right, Real.rpow_natCast]
      have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      field_simp [hfac]
    · have hlt : x < 0 := not_le.mp hx
      rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
  simp only [Pi.mul_apply, hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gammaPDF_eq_one (by positivity) zero_lt_one, mul_one]

theorem lp_hostPausedRaw_rightContinuous (p : UnifiedSpace H R) (h : H) (t : Time) :
    ContinuousWithinAt (hostPausedRaw (extractHyper p.1) (extractDyn p.2) h) (Set.Ici t) t := by
  set θ := extractHyper p.1; set ω := extractDyn p.2
  have hreg := extractRegular p.1 p.2
  set sw := θ (.swHostCells h); set lam := PathSample.hostSwRate θ h
  have hlam : 0 < lam := PathSample.logNorm_pos _ _ _
  have hswm : Monotone sw := hreg.swHost_mono h
  have hsw_rc : ContinuousWithinAt (fun u => sw (lam * u)) (Set.Ici t) t := by
    have h1 : ContinuousWithinAt (fun u : ℝ => lam * u) (Set.Ici t) t :=
      (continuous_const.mul continuous_id).continuousWithinAt
    have hmap : Set.MapsTo (fun u : ℝ => lam * u) (Set.Ici t) (Set.Ici (lam * t)) :=
      fun u hu => mul_le_mul_of_nonneg_left hu hlam.le
    exact (pausedPath_rightContinuous (p.1 (.swHostCells h)) (lam * t)).comp
      (f := fun u : ℝ => lam * u) h1 hmap
  set k0 := regimeIdx sw lam t
  have heps : 0 < ((k0 : ℝ) + 1) - sw (lam * t) := by
    have : sw (lam * t) < (k0 : ℝ) + 1 := Int.lt_floor_add_one (sw (lam * t))
    linarith
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hsw_rc _ heps
  have hreg_eq : ∀ u ∈ Set.Ico t (t + δ), regimeIdx sw lam u = k0 := fun u hu => by
    have hdist : dist u t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
    have hlt := hclose hu.1 hdist; rw [Real.dist_eq] at hlt
    have hge : (k0 : ℝ) ≤ sw (lam * u) :=
      (Int.floor_le (sw (lam * t))).trans (hswm (mul_le_mul_of_nonneg_left hu.1 hlam.le))
    have hlt1 : sw (lam * u) < (k0 : ℝ) + 1 := by linarith [(abs_lt.mp hlt).2]
    exact Int.floor_eq_iff.mpr ⟨hge, hlt1⟩
  have hcum_rc : ∀ ph k, ContinuousWithinAt (regimeCumIntensity sw lam (hostPauseRate θ h ph) k)
      (Set.Ici t) t ∧ Set.MapsTo (regimeCumIntensity sw lam (hostPauseRate θ h ph) k)
        (Set.Ici t) (Set.Ici (regimeCumIntensity sw lam (hostPauseRate θ h ph) k t)) :=
            fun ph k => by
    have hp := hostPauseRate_props' θ h (hreg.hostMod_cont h) ph k
    obtain ⟨M, hM⟩ := hp.2.2
    have hM0 : 0 ≤ M := (hp.2.1 0).trans (hM 0)
    have hdiff : ∀ u, t ≤ u →
        0 ≤ regimeCumIntensity sw lam (hostPauseRate θ h ph) k u
            - regimeCumIntensity sw lam (hostPauseRate θ h ph) k t
        ∧ regimeCumIntensity sw lam (hostPauseRate θ h ph) k u
            - regimeCumIntensity sw lam (hostPauseRate θ h ph) k t ≤ M * (u - t) := fun u htu => by
      rw [regimeCumIntensity_sub hswm hlam.le k hp.1 hp.2.1 hM t u]
      refine ⟨intervalIntegral.integral_nonneg htu fun v _ => by split_ifs; exacts [hp.2.1 v,
        le_rfl], ?_⟩
      have hi := intervalIntegrable_regimeRate hswm hlam.le k hp.1 hp.2.1 hM t u
      calc ∫ v in t..u, (if regimeIdx sw lam v = k then hostPauseRate θ h ph k v else 0)
          ≤ ∫ _ in t..u, M := intervalIntegral.integral_mono_on htu hi intervalIntegrable_const
              fun v _ => by split_ifs; exacts [hM v, hM0]
        _ = M * (u - t) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    refine ⟨Metric.continuousWithinAt_iff.mpr fun ε hε => ⟨ε / (M
      + 1), by positivity, fun u hu hd => ?_⟩,
      fun u hu => by have := (hdiff u hu).1; change _ ≤ _; linarith⟩
    have htu : t ≤ u := hu; have h1 := hdiff u htu
    rw [Real.dist_eq, abs_of_nonneg h1.1]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)] at hd
    have hmul : M * (u - t) < (M + 1) * (ε / (M + 1)) := by nlinarith
    have : (M + 1) * (ε / (M + 1)) = ε := by field_simp [(show (0 : ℝ) < M + 1 by linarith).ne']
    linarith
  have hsum_rc : ContinuousWithinAt (fun u => ∑ k ∈ Finset.Icc (min 0 k0) (max 0 k0),
      (PathSample.hostPauseMean₁ θ h k
          * ω (.hostPauseCells h 0 k) (regimeCumIntensity sw lam (hostPauseRate θ h 0) k u)
        + PathSample.hostPauseMean₂ θ h k
          * ω (.hostPauseCells h 1 k) (regimeCumIntensity sw lam (hostPauseRate θ h 1) k u)))
      (Set.Ici t) t := by
    have hterm : ∀ k : ℤ, ContinuousWithinAt (fun u =>
        PathSample.hostPauseMean₁ θ h k
            * ω (.hostPauseCells h 0 k) (regimeCumIntensity sw lam (hostPauseRate θ h 0) k u)
          + PathSample.hostPauseMean₂ θ h k
            * ω (.hostPauseCells h 1 k) (regimeCumIntensity sw lam (hostPauseRate θ h 1) k u))
        (Set.Ici t) t := fun k => ContinuousWithinAt.add
      (continuousWithinAt_const.mul
        ((pausedPath_rightContinuous (p.2 (.hostPauseCells h 0 k)) _).comp
        (hcum_rc 0 k).1 (hcum_rc 0 k).2))
      (continuousWithinAt_const.mul
        ((pausedPath_rightContinuous (p.2 (.hostPauseCells h 1 k)) _).comp
        (hcum_rc 1 k).1 (hcum_rc 1 k).2))
    clear hreg_eq hclose heps hsw_rc
    induction (Finset.Icc (min 0 k0) (max 0 k0)) using Finset.induction_on with
    | empty => simpa using continuousWithinAt_const
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
  have hr0 : hostPauseRate θ h 0 = fun m v =>
      PathSample.hostPauseWeight θ h m * PathSample.hostBlockLoad θ h m v 0 /
        (PathSample.hostPauseWeight θ h m * PathSample.hostPauseMean₁ θ h m
          + (1 - PathSample.hostPauseWeight θ h m) * PathSample.hostPauseMean₂ θ h m) := by
    funext m v; unfold hostPauseRate; simp
  have hr1 : hostPauseRate θ h 1 = fun m v =>
      (1 - PathSample.hostPauseWeight θ h m) * PathSample.hostBlockLoad θ h m v 0 /
        (PathSample.hostPauseWeight θ h m * PathSample.hostPauseMean₁ θ h m
          + (1 - PathSample.hostPauseWeight θ h m) * PathSample.hostPauseMean₂ θ h m) := by
    funext m v; unfold hostPauseRate; simp
  refine hsum_rc.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ico_mem_nhdsGE (by linarith : t < t + δ)] with u hu
    unfold hostPausedRaw switchedCoxRaw; rw [hreg_eq u hu, hr0, hr1]
  · unfold hostPausedRaw switchedCoxRaw; rw [hr0, hr1]

/-! ### 4.2.4 Clock/start coordinate split (`isClockStartH`/`D`) and slice lifting -/

def isClockStartH : HyperCoord H R → Bool
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _
  | .devHostCouplingG _ | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _ => true
  | _ => false

def isClockStartD : DynCoord H R → Bool
  | .hostLogRateG _ | .hostWanderGP _ _ | .devLogRateG _ | .devWanderGP _ _ | .devStartG _ => true
  | _ => false

theorem measure_of_isClockStart_slice {E : Set (UnifiedSpace H R)} (hE : MeasurableSet E)
    {α : Type*} (k : UnifiedSpace H R → α)
    (hk_indep : ∀ x y₁ y₂, k (mergeUnified isClockStartH isClockStartD (x, y₁))
      = k (mergeUnified isClockStartH isClockStartD (x, y₂)))
    (G : α → Prop) (E' : α → Set (UnifiedSpace H R))
    (hE'_meas : ∀ a, G a → MeasurableSet (E' a))
    (hE'_indep : ∀ a, G a → ∀ x₁ x₂ y, mergeUnified isClockStartH isClockStartD (x₁, y) ∈ E' a
      ↔ mergeUnified isClockStartH isClockStartD (x₂, y) ∈ E' a)
    (hmatch : ∀ p, p ∈ E → G (k p) ∧ p ∈ E' (k p))
    {B : ℝ≥0∞} (hB : ∀ a, G a → unifiedMeasure (E' a) ≤ B) :
    unifiedMeasure E ≤ B := by
  rw [measure_unified_split isClockStartH isClockStartD hE]
  have hne_y : Nonempty (HyperSub H R isClockStartH false × DynSub H R isClockStartD false) :=
    ⟨(fun c => by cases hc : c.1 <;> first | exact (0 : ℝ) | exact (fun _ => 0),
      fun c => by cases hc : c.1 <;> first | exact (0 : ℝ) | exact (fun _ => 0))⟩
  obtain ⟨y0⟩ := hne_y
  have hslice : ∀ x : HyperSub H R isClockStartH true × DynSub H R isClockStartD true,
      unifiedSubMeasure isClockStartH isClockStartD false
        {y | mergeUnified isClockStartH isClockStartD (x, y) ∈ E} ≤ B := fun x => by
    set a := k (mergeUnified isClockStartH isClockStartD (x, y0))
    by_cases hGa : G a
    · have hsub : {y | mergeUnified isClockStartH isClockStartD (x, y) ∈ E}
          ⊆ {y | mergeUnified isClockStartH isClockStartD (x, y) ∈ E' a} := fun y hy => by
        have hm := (hmatch _ hy).2
        rwa [hk_indep x y y0] at hm
      have hconst : unifiedSubMeasure isClockStartH isClockStartD false
          {y | mergeUnified isClockStartH isClockStartD (x, y) ∈ E' a}
          = unifiedMeasure (E' a) := by
        rw [measure_unified_split isClockStartH isClockStartD (hE'_meas a hGa)]
        have hsame : ∀ x', {y | mergeUnified isClockStartH isClockStartD (x', y) ∈ E' a}
            = {y | mergeUnified isClockStartH isClockStartD (x, y) ∈ E' a} := fun x' => by
          ext y; exact hE'_indep a hGa x' x y
        simp_rw [hsame]; rw [lintegral_const, measure_univ, mul_one]
      exact (measure_mono hsub).trans (hconst.le.trans (hB a hGa))
    · have hemp : {y | mergeUnified isClockStartH isClockStartD (x, y) ∈ E} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hy; have hm := (hmatch _ hy).1; rw [hk_indep x y y0] at hm; exact hGa hm
      rw [hemp, measure_empty]; exact zero_le
  calc ∫⁻ x, unifiedSubMeasure isClockStartH isClockStartD false
        {y | mergeUnified isClockStartH isClockStartD (x, y) ∈ E}
        ∂unifiedSubMeasure isClockStartH isClockStartD true
      ≤ ∫⁻ _, B ∂unifiedSubMeasure isClockStartH isClockStartD true := lintegral_mono hslice
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

/-! ### 4.2.5 Callback jitter tail (`pJZ`), moments (`c4Z`), FIFO (`pFifoZ`),
    and `elBlZ` (det times) -/

def isCbMomH (x : Option (Fin R)) : HyperCoord H R → Bool
  | .devRegimeParam x' i _ => !(decide (x' = x) && (decide (i = 0) || decide (i = 1)))
  | .devModGP x' i => !(decide (x' = x) && decide (i = 0))
  | _ => true

def isCbDetH [DecidableEq H] (h : H) (x : Option (Fin R)) : HyperCoord H R → Bool
  | .xiHostOs h' => !decide (h' = h)
  | c => isCbMomH x c

def isCbDetD (x : Option (Fin R)) (b : ℕ) : DynCoord H R → Bool
  | .devCbExp x' b' => !(decide (x' = x) && decide (b' = b))
  | _ => true

theorem measurable_devCbJitter_det (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ)
    (t : Time) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t := by
  set h := PathSample.devHost dep x
  have hm_tanh : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hsw_cells : Measurable fun θ : HyperSpace H R => (θ (.swHostCells h) : Cells) :=
    measurable_pi_apply (HyperCoord.swHostCells h)
  have hsw_rate : Measurable fun θ : HyperSpace H R => (θ (.swHostRateG h) : ℝ) :=
    measurable_pi_apply (HyperCoord.swHostRateG h)
  have hm_reg : Measurable fun p : UnifiedSpace H R =>
      PathSample.hostRegime (extractHyper p.1) h t := by
    have heq : (fun p : UnifiedSpace H R => PathSample.hostRegime (extractHyper p.1) h t)
        = fun p => regimeIdx (pausedPath (p.1 (.swHostCells h)))
            (PathSample.logNorm (Real.log (1 / 300)) 1 (p.1 (.swHostRateG h))) t :=
      funext fun p => by
        simp only [PathSample.hostRegime, PathSample.hostSwRate, extractHyper, extractHyperCoord,
          id_eq]
    rw [heq]
    exact (measurable_regimeIdx_uncurry
      (sw := fun θ : HyperSpace H R => pausedPath (θ (.swHostCells h)))
      (lamSw := fun θ => PathSample.logNorm (Real.log (1 / 300)) 1 (θ (.swHostRateG h)))
      (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp hsw_cells)
      (fun _ u => pausedPath_rightContinuous _ u)
      ((lp_measurable_logNorm _ _).comp hsw_rate)).comp (measurable_fst.prodMk measurable_const)
  have hmod_gp : Measurable fun p : UnifiedSpace H R => (p.1 (.devModGP x 0) : ℝ≥0 → ℝ) :=
    (measurable_pi_apply (HyperCoord.devModGP x 0)).comp measurable_fst
  have hmod_tm : Measurable fun p : UnifiedSpace H R => (p.1 (.devModTimeG x 0) : ℝ) :=
    (measurable_pi_apply (HyperCoord.devModTimeG x 0)).comp measurable_fst
  have hm_gp : Measurable fun p : UnifiedSpace H R =>
      PathSample.devGP (extractHyper p.1) x 0 t := by
    have heq : (fun p : UnifiedSpace H R => PathSample.devGP (extractHyper p.1) x 0 t)
        = (fun q : (ℝ≥0 → ℝ) × ℝ => stationaryPath 1 1 q.1 q.2) ∘
          fun p : UnifiedSpace H R => (p.1 (.devModGP x 0),
            t / PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.devModTimeG x 0))) :=
      funext fun p => by simp only [Function.comp_def, PathSample.devGP, extractHyper,
        extractHyperCoord, id_eq]
    rw [heq]
    exact (measurable_stationaryPath_uncurry 1 1).comp
      (hmod_gp.prodMk (measurable_const.div ((lp_measurable_logNorm _ _).comp hmod_tm)))
  have hxi_m : Measurable fun p : UnifiedSpace H R => (p.1 (.xiHostOs h) : ℝ) :=
    (measurable_pi_apply (HyperCoord.xiHostOs h)).comp measurable_fst
  have hm_exp : Measurable fun p : UnifiedSpace H R => max 0 (p.2 (.devCbExp x b) : ℝ) :=
    measurable_const.max ((measurable_pi_apply (DynCoord.devCbExp x b)).comp measurable_snd)
  have hm_m : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
      PathSample.logNorm (Real.log (1 / 10000) + (1 / 2) * (p.1 (.xiHostOs h) : ℝ)) (2 / 5)
          (p.1 (.devRegimeParam x 0 m))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (p.1 (.devRegimeParam x 1 m) : ℝ))
            * Real.tanh (PathSample.devGP (extractHyper p.1) x 0 t))
        * max 0 (p.2 (.devCbExp x b) : ℝ) := fun m => by
    have hp0 : Measurable fun p : UnifiedSpace H R => (p.1 (.devRegimeParam x 0 m) : ℝ) :=
      (measurable_pi_apply (HyperCoord.devRegimeParam x 0 m)).comp measurable_fst
    have hp1 : Measurable fun p : UnifiedSpace H R => (p.1 (.devRegimeParam x 1 m) : ℝ) :=
      (measurable_pi_apply (HyperCoord.devRegimeParam x 1 m)).comp measurable_fst
    have hsc : Measurable fun p : UnifiedSpace H R =>
        PathSample.logNorm (Real.log (1 / 10000) + (1 / 2) * (p.1 (.xiHostOs h) : ℝ)) (2 / 5)
          (p.1 (.devRegimeParam x 0 m)) :=
      Real.continuous_exp.measurable.comp
        ((measurable_const.add (measurable_const.mul hxi_m)).add (measurable_const.mul hp0))
    have hvol : Measurable fun p : UnifiedSpace H R =>
        Real.exp (sigmoid (-1 / 2 + (1 / 2) * (p.1 (.devRegimeParam x 1 m) : ℝ))
          * Real.tanh (PathSample.devGP (extractHyper p.1) x 0 t)) :=
      Real.continuous_exp.measurable.comp
        ((continuous_sigmoid.measurable.comp (measurable_const.add (measurable_const.mul hp1))).mul
          (hm_tanh.comp hm_gp))
    exact (hsc.mul hvol).mul hm_exp
  have hxi : ∀ θ : HyperSpace H R, PathSample.xiOs (extractHyper θ) h = θ (.xiHostOs h) :=
    fun _ => rfl
  have h0 : ∀ (θ : HyperSpace H R) (m : ℤ),
      extractHyper θ (.devRegimeParam x 0 m) = θ (.devRegimeParam x 0 m) := fun _ _ => rfl
  have h1 : ∀ (θ : HyperSpace H R) (m : ℤ),
      extractHyper θ (.devRegimeParam x 1 m) = θ (.devRegimeParam x 1 m) := fun _ _ => rfl
  have he : ∀ ω : DynSpace H R, extractDyn ω (.devCbExp x b) = ω (.devCbExp x b) := fun _ => rfl
  have hcomp : (fun p : UnifiedSpace H R =>
        PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t)
      = (fun q : ℤ × UnifiedSpace H R =>
          PathSample.logNorm (Real.log (1 / 10000) + (1 / 2) * (q.2.1 (.xiHostOs h) : ℝ)) (2 / 5)
              (q.2.1 (.devRegimeParam x 0 q.1))
            * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (q.2.1 (.devRegimeParam x 1 q.1) : ℝ))
                * Real.tanh (PathSample.devGP (extractHyper q.2.1) x 0 t))
            * max 0 (q.2.2 (.devCbExp x b) : ℝ))
        ∘ fun p => (PathSample.hostRegime (extractHyper p.1) h t, p) := by
    funext p; dsimp only [Function.comp_def]; unfold PathSample.devCbJitter; dsimp only
    rw [show PathSample.devHost dep x = h from rfl, hxi, h0, h1, he]
  rw [hcomp]
  exact (measurable_from_prod_countable_right hm_m).comp (hm_reg.prodMk measurable_id)

private theorem devCbJitter_pow_inner_det (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ)
    (t : Time) (p : ℕ) {fV : ℤ → ℤ} (hfV_nn : ∀ v, 0 ≤ fV v)
    (hfV_bd : ∀ v : ℤ, zScale ≤ v → v ≤ eHiZ → (zToR v) ^ p ≤ zToR (fV v))
    (u : HyperSub H R (isCbMomH x) true × DynSub H R (isCbDetD x b) true) :
    let h := PathSample.devHost dep x
    let P := isCbMomH (H := H) x; let Q := isCbDetD (H := H) x b
    let xi : ℝ := u.1 ⟨.xiHostOs h, rfl⟩
    ∫⁻ y, ENNReal.ofReal ((PathSample.devCbJitter (extractHyper (mergeUnified P Q (u, y)).1)
        (extractDyn (mergeUnified P Q (u, y)).2) dep x b t) ^ p)
      ∂unifiedSubMeasure P Q false
      ≤ ENNReal.ofReal ((1 / 10000 : ℝ) ^ p * (p.factorial : ℝ)
          * Real.exp ((p : ℝ) / 2 * xi + 2 / 25 * (p : ℝ) ^ 2) * zToR (evalVolZ fV)) := by
  intro h P Q xi
  set sw : Time → ℝ := pausedPath (u.1 ⟨.swHostCells h, rfl⟩)
  set lam : ℝ := PathSample.logNorm (Real.log (1 / 300)) 1 (u.1 ⟨.swHostRateG h, rfl⟩)
  set τ : ℝ := PathSample.logNorm (Real.log 120) (3 / 5) (u.1 ⟨.devModTimeG x 0, rfl⟩)
  set m0 : ℤ := regimeIdx sw lam t
  set c0 : {c : HyperCoord H R // P c = false} := ⟨.devRegimeParam x 0 m0, by simp [P, isCbMomH]⟩
  set c1 : {c : HyperCoord H R // P c = false} := ⟨.devRegimeParam x 1 m0, by simp [P, isCbMomH]⟩
  set cw : {c : HyperCoord H R // P c = false} := ⟨.devModGP x 0, by simp [P, isCbMomH]⟩
  set ce : {c : DynCoord H R // Q c = false} := ⟨.devCbExp x b, by simp [Q, isCbDetD]⟩
  have hpt : ∀ y : HyperSub H R P false × DynSub H R Q false,
      PathSample.devCbJitter (extractHyper (mergeUnified P Q (u, y)).1)
        (extractDyn (mergeUnified P Q (u, y)).2) dep x b t
      = (1 / 10000 : ℝ) * Real.exp ((1 / 2) * xi) * Real.exp ((2 / 5) * (y.1 c0 : ℝ))
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (y.1 c1 : ℝ))
              * Real.tanh (stationaryPath 1 1 (y.1 cw : ℝ≥0 → ℝ) (t / τ)))
          * max 0 (y.2 ce : ℝ) := fun y => by
    unfold PathSample.devCbJitter PathSample.hostRegime PathSample.hostSwRate PathSample.xiOs
      PathSample.devGP
    have hsw : (extractHyper (mergeUnified P Q (u, y)).1) (.swHostCells h) = sw := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbMomH, sw]
    have hlr : (extractHyper (mergeUnified P Q (u, y)).1) (.swHostRateG h)
        = u.1 ⟨.swHostRateG h, rfl⟩ := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbMomH]
    have hxi : (extractHyper (mergeUnified P Q (u, y)).1) (.xiHostOs h) = xi := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbMomH, xi]
    have htm : (extractHyper (mergeUnified P Q (u, y)).1) (.devModTimeG x 0)
        = u.1 ⟨.devModTimeG x 0, rfl⟩ := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbMomH]
    have hreg_eq : regimeIdx ((extractHyper (mergeUnified P Q (u, y)).1) (.swHostCells h))
        (PathSample.logNorm (Real.log (1 / 300)) 1
          ((extractHyper (mergeUnified P Q (u, y)).1) (.swHostRateG h))) t = m0 := by rw [hsw, hlr]
    change PathSample.logNorm (Real.log (1 / 10000) + (1 / 2)
      * (extractHyper (mergeUnified P Q (u, y)).1) (.xiHostOs h))
          (2 / 5) ((extractHyper (mergeUnified P Q (u,
            y)).1) (.devRegimeParam x 0 (regimeIdx _ _ t)))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (extractHyper (mergeUnified P Q (u, y)).1)
            (.devRegimeParam x 1 (regimeIdx _ _ t)))
          * Real.tanh ((extractHyper (mergeUnified P Q (u, y)).1) (.devModGP x 0)
            (t / PathSample.logNorm (Real.log 120) (3 / 5)
              ((extractHyper (mergeUnified P Q (u, y)).1) (.devModTimeG x 0)))))
        * max 0 ((extractDyn (mergeUnified P Q (u, y)).2) (.devCbExp x b)) = _
    rw [hxi, htm, hreg_eq]
    have hc0 : (extractHyper (mergeUnified P Q (u, y)).1) (.devRegimeParam x 0 m0) = y.1 c0 := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbMomH, c0]
    have hc1 : (extractHyper (mergeUnified P Q (u, y)).1) (.devRegimeParam x 1 m0) = y.1 c1 := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbMomH, c1]
    have hcw : (extractHyper (mergeUnified P Q (u, y)).1) (.devModGP x 0)
        = stationaryPath 1 1 (y.1 cw : ℝ≥0 → ℝ) := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbMomH, cw]
    have hce : (extractDyn (mergeUnified P Q (u, y)).2) (.devCbExp x b) = y.2 ce := by
      simp [extractDyn, extractDynCoord, mergeUnified, mergePi, Q, isCbDetD, ce]
    rw [hc0, hc1, hcw, hce]
    unfold PathSample.logNorm
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]; rfl
  let μP := fun c : {c // P c = false} => hyperCoordLaw c.1
  have hind_all := iIndepFun_infinitePi (P := μP) (X := fun _ => id) (fun _ => measurable_id)
  have hlaw0 : HasLaw (fun yH : HyperSub H R P false => (yH c0 : ℝ)) (gaussianReal 0 1)
      (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP c0
  have hlaw1 : HasLaw (fun yH : HyperSub H R P false => (yH c1 : ℝ)) (gaussianReal 0 1)
      (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP c1
  have hlaww : HasLaw (fun yH : HyperSub H R P false => stationaryPath 1 1 (yH cw : ℝ≥0
    → ℝ) (t / τ))
      (gaussianReal 0 1) (hyperSubMeasure P false) := by
    refine
      ⟨((measurable_stationaryPath_apply 1 1 (t / τ)).comp (measurable_pi_apply cw)).aemeasurable,
      ?_⟩
    change (Measure.infinitePi μP).map ((fun y => stationaryPath 1 1 y (t / τ)) ∘ fun yH => yH cw)
      = _
    rw [← Measure.map_map (measurable_stationaryPath_apply 1 1 (t / τ)) (measurable_pi_apply cw),
      (hasLaw_infinitePi_eval μP cw).map_eq]
    exact (stationaryPath_eval_hasLaw (t / τ)).map_eq
  have hne01 : c0 ≠ c1 := fun he => by have := congrArg Subtype.val he; simp [c0, c1] at this
  have hne0w : c0 ≠ cw := fun he => by have := congrArg Subtype.val he; cases this
  have hne1w : c1 ≠ cw := fun he => by have := congrArg Subtype.val he; cases this
  have hlaw1w : HasLaw (fun yH : HyperSub H R P false =>
      ((yH c1 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (hyperSubMeasure P false) :=
    ⟨hlaw1.aemeasurable.prodMk hlaww.aemeasurable, by
      have hind1w :=
        (hind_all.indepFun hne1w).comp measurable_id (measurable_stationaryPath_apply 1 1 (t / τ))
      rw [(indepFun_iff_map_prod_eq_prod_map_map hlaw1.aemeasurable hlaww.aemeasurable).mp hind1w,
        hlaw1.map_eq, hlaww.map_eq]⟩
  have hdisj : Disjoint ({c0} : Set {c // P c = false}) {c1, cw} :=
    Set.disjoint_singleton_left.mpr fun hm => by rcases hm with h | h; exact hne01 h; exact hne0w h
  have hlaw3 : HasLaw (fun yH : HyperSub H R P false =>
      ((yH c0 : ℝ), ((yH c1 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ))))
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))
      (hyperSubMeasure P false) :=
    ⟨hlaw0.aemeasurable.prodMk hlaw1w.aemeasurable, by
      have hset := iIndepFun.indepFun_set₀ hdisj hind_all fun i =>
        (measurable_pi_apply i).aemeasurable
      have hind0 := hset.comp
        (measurable_pi_apply (⟨c0, Set.mem_singleton c0⟩ : ({c0} : Set _)))
        ((measurable_pi_apply (⟨c1, Or.inl rfl⟩ : ({c1, cw} : Set _))).prodMk
          ((measurable_stationaryPath_apply 1 1 (t / τ)).comp
            (measurable_pi_apply (⟨cw, Or.inr rfl⟩ : ({c1, cw} : Set _)))))
      rw [(indepFun_iff_map_prod_eq_prod_map_map hlaw0.aemeasurable hlaw1w.aemeasurable).mp hind0,
        hlaw0.map_eq, hlaw1w.map_eq]⟩
  have hm_tanh : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hm_H : Measurable fun yH : HyperSub H R P false =>
      ENNReal.ofReal (((1 / 10000 : ℝ) * Real.exp ((1 / 2) * xi) * Real.exp ((2 / 5) * (yH c0 : ℝ))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c1 : ℝ))
            * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))) ^ p) :=
    ENNReal.measurable_ofReal.comp (Measurable.pow_const
      ((measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_pi_apply c0)))).mul (Real.continuous_exp.measurable.comp
        ((continuous_sigmoid.measurable.comp (measurable_const.add (measurable_const.mul
          (measurable_pi_apply c1)))).mul (hm_tanh.comp
          ((measurable_stationaryPath_apply 1 1 (t / τ)).comp (measurable_pi_apply cw)))))) p)
  have hm_D : Measurable fun yD : DynSub H R Q false => ENNReal.ofReal ((max 0 (yD ce : ℝ)) ^ p) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.max (measurable_pi_apply ce)).pow_const p)
  have hsplit : (fun y : HyperSub H R P false × DynSub H R Q false =>
        ENNReal.ofReal ((PathSample.devCbJitter (extractHyper (mergeUnified P Q (u, y)).1)
          (extractDyn (mergeUnified P Q (u, y)).2) dep x b t) ^ p))
      = fun y => ENNReal.ofReal (((1 / 10000 : ℝ) * Real.exp ((1 / 2) * xi)
            * Real.exp ((2 / 5) * (y.1 c0 : ℝ))
            * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (y.1 c1 : ℝ))
              * Real.tanh (stationaryPath 1 1 (y.1 cw : ℝ≥0 → ℝ) (t / τ)))) ^ p)
          * ENNReal.ofReal ((max 0 (y.2 ce : ℝ)) ^ p) := funext fun y => by
    rw [hpt y, mul_pow, ENNReal.ofReal_mul (by positivity)]
  rw [hsplit]; unfold unifiedSubMeasure
  rw [MeasureTheory.lintegral_prod_mul hm_H.aemeasurable hm_D.aemeasurable]
  have hIntE : ∫⁻ yD, ENNReal.ofReal ((max 0 (yD ce : ℝ)) ^ p) ∂dynSubMeasure Q false
      = ENNReal.ofReal (p.factorial : ℝ) := by
    have hlawE := hasLaw_infinitePi_eval (fun j : {j // Q j = false} => dynCoordLaw j.1) ce
    have hm1 : Measurable fun e : ℝ => ENNReal.ofReal ((max 0 e) ^ p) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.max measurable_id).pow_const p)
    have h1 := lintegral_map (μ := dynSubMeasure Q false) hm1 (measurable_pi_apply ce)
    unfold dynSubMeasure at h1; rw [hlawE.map_eq] at h1
    exact h1.symm.trans (unitExp_lintegral_pow' p)
  let F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (((1 / 10000 : ℝ) * Real.exp ((1 / 2) * xi)) ^ p)
      * (ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) * (p : ℝ) * q.1))
        * ENNReal.ofReal ((Real.exp (sigmoid (-1 / 2 + q.2.1 / 2) * Real.tanh q.2.2)) ^ p))
  have hmF : Measurable F := measurable_const.mul
    ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_fst))).mul
    (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
      ((continuous_sigmoid.measurable.comp
        (measurable_const.add ((measurable_fst.comp measurable_snd).div_const 2))).mul
        (hm_tanh.comp (measurable_snd.comp measurable_snd)))).pow_const p)))
  have hF_eq : (fun yH : HyperSub H R P false => ENNReal.ofReal (((1 / 10000 : ℝ)
        * Real.exp ((1 / 2) * xi) * Real.exp ((2 / 5) * (yH c0 : ℝ))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c1 : ℝ))
            * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))) ^ p))
      = F ∘ fun yH =>
          ((yH c0 : ℝ), ((yH c1 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ))) := by
    funext yH; dsimp only [F, Function.comp_def]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]
    have h2 : (1 / 2 : ℝ) * (yH c1 : ℝ) = (yH c1 : ℝ) / 2 := by ring
    have h3 : (p : ℝ) * ((2 / 5 : ℝ) * (yH c0 : ℝ)) = 2 / 5 * (p : ℝ) * (yH c0 : ℝ) := by ring
    rw [h2, h3]; ring
  have hmap := lintegral_map' (μ := hyperSubMeasure P false) hmF.aemeasurable hlaw3.aemeasurable
  rw [hlaw3.map_eq] at hmap
  have hG : ∫⁻ z, ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) * (p : ℝ) * z)) ∂gaussianReal 0 1
      = ENNReal.ofReal (Real.exp (2 / 25 * (p : ℝ) ^ 2)) := by
    have hint : Integrable (fun z => Real.exp ((2 / 5 : ℝ) * (p : ℝ) * z)) (gaussianReal 0 1) := by
      refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
        ?_⟩
      rw [HasFiniteIntegral]
      have hne : (fun z => ‖Real.exp ((2 / 5 : ℝ) * (p : ℝ) * z)‖ₑ)
          = fun z => ENNReal.ofReal ((PathSample.logNorm 0 ((2 / 5 : ℝ) * (p : ℝ)) z) ^ 1) :=
        funext fun z => by rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]; simp [PathSample.logNorm]
      rw [hne]; exact logNorm_lintegral_pow_lt_top 0 ((2 / 5 : ℝ) * (p : ℝ)) 1
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
      integral_exp_mul_gaussianReal ((2 / 5 : ℝ) * (p : ℝ))]
    congr 2; ring
  have hV : ∫⁻ q : ℝ × ℝ,
    ENNReal.ofReal ((Real.exp (sigmoid (-1 / 2 + q.1 / 2) * Real.tanh q.2)) ^ p)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      ≤ ENNReal.ofReal (zToR (evalVolZ fV)) := by
    have heq : (fun q : ℝ × ℝ => ENNReal.ofReal ((Real.exp (sigmoid (-1 / 2 + q.1 / 2)
      * Real.tanh q.2)) ^ p))
        = fun q =>
          ENNReal.ofReal ((max 0 (Real.exp (sigmoid (-1 / 2 + q.1 / 2) * Real.tanh q.2))) ^ p) :=
      funext fun q => by rw [max_eq_right (Real.exp_pos _).le]
    rw [heq]
    exact lintegral_evalVolZ (h := fun r => (max 0 r) ^ p) (hZ := fV)
      (fun a b hab => pow_le_pow_left₀ (le_max_left 0 a) (max_le_max_left 0 hab) p) hfV_nn
      (fun v hv hve => by
        rw [max_eq_right (show 0 ≤ zToR v from
          div_nonneg (by exact_mod_cast (zScale_pos_int.le.trans hv)) zScale_pos_real.le)]
        exact hfV_bd v hv hve)
  have hIntH : ∫⁻ yH, ENNReal.ofReal (((1 / 10000 : ℝ) * Real.exp ((1 / 2) * xi)
        * Real.exp ((2 / 5) * (yH c0 : ℝ))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c1 : ℝ))
            * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))) ^ p)
      ∂hyperSubMeasure P false
      ≤ ENNReal.ofReal ((1 / 10000 : ℝ) ^ p * Real.exp ((p : ℝ) / 2 * xi + 2 / 25 * (p : ℝ) ^ 2)
          * zToR (evalVolZ fV)) := by
    have hmap' : ∫⁻ yH, ENNReal.ofReal (((1 / 10000 : ℝ) * Real.exp ((1 / 2) * xi)
          * Real.exp ((2 / 5) * (yH c0 : ℝ))
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c1 : ℝ))
              * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))) ^ p)
        ∂hyperSubMeasure P false
        = ∫⁻ q, F q ∂((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
      rw [hF_eq]; exact hmap.symm
    rw [hmap']; dsimp only [F]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm1 : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) * (p : ℝ) * z)) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    have hm2 : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal ((Real.exp (sigmoid (-1 / 2 + q.1 / 2) * Real.tanh q.2)) ^ p) :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
        ((continuous_sigmoid.measurable.comp
          (measurable_const.add (measurable_fst.div_const 2))).mul
          (hm_tanh.comp measurable_snd))).pow_const p)
    rw [MeasureTheory.lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable, hG]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV zero_le) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_pow, ← Real.exp_natCast_mul]
    have hex : Real.exp ((p : ℝ) * ((1 / 2) * xi)) * Real.exp (2 / 25 * (p : ℝ) ^ 2)
        = Real.exp ((p : ℝ) / 2 * xi + 2 / 25
          * (p : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    calc (1 / 10000 : ℝ) ^ p * Real.exp ((p : ℝ) * ((1 / 2) * xi))
          * (Real.exp (2 / 25 * (p : ℝ) ^ 2) * zToR (evalVolZ fV))
        = (1 / 10000 : ℝ) ^ p
          * (Real.exp ((p : ℝ) * ((1 / 2) * xi)) * Real.exp (2 / 25 * (p : ℝ) ^ 2))
          * zToR (evalVolZ fV) := by ring
      _ = _ := by rw [hex]
  have hev_nn : 0 ≤ zToR (evalVolZ fV) := div_nonneg (by
    have h0 : 0 ≤ evalVolZ fV := by
      unfold evalVolZ; have := hfV_nn zScale; have := zAbelPos_nonneg
        (f := fun g => fV (zExpHi (zSigmoidHi (-(zScale / 2) + g / 2))))
        (cuts := cutsG1Z) (M := fV eHiZ) (fun _ => hfV_nn _) (hfV_nn _); omega
    exact_mod_cast h0) zScale_pos_real.le
  rw [hIntE]
  exact (mul_le_mul_of_nonneg_right hIntH zero_le).trans_eq (by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)

private theorem lintegral_devCbJitter_pow4_det (dep : Deployment H R) (x : Option (Fin R))
    (b : ℕ) (t : Time) :
    ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t) ^ 4)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal ((c4Z : ℝ) / (zScale : ℝ) ^ 2) := by
  set h := PathSample.devHost dep x
  set P := isCbMomH (H := H) x; set Q := isCbDetD (H := H) x b
  rw [lintegral_unified_split P Q (f := fun p => ENNReal.ofReal
      ((PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t) ^ 4))
    (ENNReal.measurable_ofReal.comp ((measurable_devCbJitter_det dep x b t).pow_const 4))]
  set fV4 : ℤ → ℤ := fun v => let v2 := zMulHi v v; zMulHi v2 v2
  have hfV4_nn : ∀ v, 0 ≤ fV4 v := fun v => by
    dsimp only [fV4]
    have h2 : 0 ≤ zMulHi v v := by
      unfold zMulHi; have hsq : 0 ≤ v * v := mul_self_nonneg v
      exact Int.ediv_nonneg (by linarith [zScale_pos_int]) zScale_pos_int.le
    unfold zMulHi; exact Int.ediv_nonneg (by nlinarith [zScale_pos_int]) zScale_pos_int.le
  have hfV4_bd : ∀ v : ℤ, zScale ≤ v → v ≤ eHiZ → (zToR v) ^ 4 ≤ zToR (fV4 v) := fun v hv _ => by
    have hv0 : 0 ≤ zToR v :=
      div_nonneg (by exact_mod_cast (zScale_pos_int.le.trans hv)) zScale_pos_real.le
    have h2 : zToR v * zToR v ≤ zToR (zMulHi v v) := zMulHi_ge v v
    have h2nn : 0 ≤ zToR (zMulHi v v) := (mul_nonneg hv0 hv0).trans h2
    calc (zToR v) ^ 4 = (zToR v * zToR v) * (zToR v * zToR v) := by ring
      _ ≤ zToR (zMulHi v v) * zToR (zMulHi v v) := mul_le_mul h2 h2 (mul_nonneg hv0 hv0) h2nn
      _ ≤ zToR (fV4 v) := zMulHi_ge _ _
  have hlaw_xi : HasLaw (fun u : HyperSub H R P true × DynSub H R Q true =>
      (u.1 ⟨.xiHostOs h, rfl⟩ : ℝ)) (gaussianReal 0 1) (unifiedSubMeasure P Q true) :=
    hasLaw_hyperSub_eval (.xiHostOs h) rfl
  have hev4_nn : 0 ≤ zToR (evalVolZ fV4) := div_nonneg (by
    have h0 : 0 ≤ evalVolZ fV4 := by
      unfold evalVolZ; have := hfV4_nn zScale; have := zAbelPos_nonneg
        (f := fun g => fV4 (zExpHi (zSigmoidHi (-(zScale / 2) + g / 2))))
        (cuts := cutsG1Z) (M := fV4 eHiZ) (fun _ => hfV4_nn _) (hfV4_nn _); omega
    exact_mod_cast h0) zScale_pos_real.le
  calc ∫⁻ u, ∫⁻ y,
    ENNReal.ofReal ((PathSample.devCbJitter (extractHyper (mergeUnified P Q (u, y)).1)
          (extractDyn (mergeUnified P Q (u, y)).2) dep x b t) ^ 4)
        ∂unifiedSubMeasure P Q false ∂unifiedSubMeasure P Q true
      ≤ ∫⁻ u, ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * (Nat.factorial 4 : ℝ)
          * Real.exp ((4 : ℝ) / 2 * (u.1 ⟨.xiHostOs h, rfl⟩ : ℝ)
            + 2 / 25 * (4 : ℝ) ^ 2) * zToR (evalVolZ fV4)) ∂unifiedSubMeasure P Q true :=
        lintegral_mono fun u => devCbJitter_pow_inner_det dep x b t 4 hfV4_nn hfV4_bd u
    _ = ∫⁻ xi, ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * 24 * Real.exp (32 / 25) * zToR (evalVolZ fV4)
          * Real.exp (2 * xi)) ∂gaussianReal 0 1 := by
        have hm_f : Measurable fun xi : ℝ => ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * 24
            * Real.exp (32 / 25) * zToR (evalVolZ fV4) * Real.exp (2 * xi)) :=
          ENNReal.measurable_ofReal.comp (measurable_const.mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
        have hmap :=
          lintegral_map' (μ := unifiedSubMeasure P Q true) hm_f.aemeasurable hlaw_xi.aemeasurable
        rw [hlaw_xi.map_eq] at hmap
        refine (lintegral_congr fun u => ?_).trans hmap.symm
        congr 1
        rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num,
          show (4 : ℝ) / 2 * (u.1 ⟨.xiHostOs h, rfl⟩ : ℝ) + 2 / 25 * (4 : ℝ) ^ 2
            = 32 / 25 + 2 * (u.1 ⟨.xiHostOs h, rfl⟩ : ℝ) by ring, Real.exp_add]; ring
    _ = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * 24 * Real.exp (328 / 100) * zToR (evalVolZ fV4)) := by
        have hsp : (fun xi : ℝ => ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * 24 * Real.exp (32 / 25)
              * zToR (evalVolZ fV4) * Real.exp (2 * xi)))
            = fun xi => ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * 24 * Real.exp (32 / 25)
              * zToR (evalVolZ fV4)) * ENNReal.ofReal (Real.exp (2 * xi)) := funext fun xi =>
          ENNReal.ofReal_mul (by positivity)
        have hint : Integrable (fun xi : ℝ => Real.exp (2 * xi)) (gaussianReal 0 1) := by
          refine
            ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
            ?_⟩
          rw [HasFiniteIntegral]
          have hne : (fun z => ‖Real.exp (2 * z)‖ₑ)
              = fun z => ENNReal.ofReal ((PathSample.logNorm 0 2 z) ^ 1) := funext fun z => by
            rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]; simp [PathSample.logNorm]
          rw [hne]; exact logNorm_lintegral_pow_lt_top 0 2 1
        rw [hsp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
          integral_exp_mul_gaussianReal 2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hex : Real.exp (32 / 25) * Real.exp (2 ^ 2 / 2) = Real.exp (328 / 100) := by
          rw [← Real.exp_add]; congr 1; norm_num
        calc (1 / 10000 : ℝ) ^ 4 * 24 * Real.exp (32 / 25) * zToR (evalVolZ fV4)
          * Real.exp (2 ^ 2 / 2)
            = (1 / 10000 : ℝ) ^ 4 * 24 * (Real.exp (32 / 25) * Real.exp (2 ^ 2 / 2))
              * zToR (evalVolZ fV4) := by ring
          _ = _ := by rw [hex]
    _ ≤ ENNReal.ofReal ((c4Z : ℝ) / (zScale : ℝ) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : Real.exp (328 / 100) ≤ zToR (zExpHi (328 * (zScale / 100))) := by
          have h1 := zExpHi_ge (x := 328 * (zScale / 100)) (by decide)
          rwa [show zToR (328 * (zScale / 100)) = 328 / 100 by unfold zToR zScale; norm_num] at h1
        have hm1 : zToR (evalVolZ fV4) * Real.exp (328 / 100)
            ≤ zToR (zMulHi (evalVolZ fV4) (zExpHi (328 * (zScale / 100)))) :=
          (mul_le_mul_of_nonneg_left hexp hev4_nn).trans (zMulHi_ge _ _)
        have hdiv : (24 : ℝ) * zToR (zMulHi (evalVolZ fV4) (zExpHi (328 * (zScale / 100))))
            ≤ (c4Z : ℝ) := by
          unfold c4Z zToR; dsimp only [fV4]
          have hq : 24 * zMulHi (evalVolZ fV4) (zExpHi (328 * (zScale / 100)))
              ≤ (24 * zMulHi (evalVolZ fV4) (zExpHi (328 * (zScale / 100))) / zScale + 1)
                  * zScale := by
            have :=
              Int.mul_ediv_add_emod (24
              * zMulHi (evalVolZ fV4) (zExpHi (328 * (zScale / 100)))) zScale
            have :=
              Int.emod_lt_of_pos (24
              * zMulHi (evalVolZ fV4) (zExpHi (328 * (zScale / 100)))) zScale_pos_int
            nlinarith
          have hqR : (24 : ℝ) * (zMulHi (evalVolZ fV4) (zExpHi (328 * (zScale / 100))) : ℝ)
              ≤ (((24 * zMulHi (evalVolZ fV4) (zExpHi (328 * (zScale / 100))) / zScale
                  + 1 : ℤ) : ℝ)) * (zScale : ℝ) := by
            exact_mod_cast hq
          rw [mul_div_assoc', div_le_iff₀ zScale_pos_real]; exact hqR
        have h10 : (1 / 10000 : ℝ) ^ 4 = 1 / (zScale : ℝ) ^ 2 := by unfold zScale; norm_num
        calc (1 / 10000 : ℝ) ^ 4 * 24 * Real.exp (328 / 100) * zToR (evalVolZ fV4)
            = (24
              * (zToR (evalVolZ fV4)
              * Real.exp (328 / 100))) / (zScale : ℝ) ^ 2 := by rw [h10]; ring
          _ ≤ (24
            * zToR (zMulHi (evalVolZ fV4) (zExpHi (328 * (zScale / 100))))) / (zScale : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by norm_num)) (sq_nonneg _)
          _ ≤ (c4Z : ℝ) / (zScale : ℝ) ^ 2 := div_le_div_of_nonneg_right hdiv (sq_nonneg _)

private theorem prob_devCbJitter_gt_det [DecidableEq H] (dep : Deployment H R)
    (x : Option (Fin R)) (b : ℕ) (t : Time) {d : ℤ} (hd : 0 < d) :
    unifiedMeasure {p : UnifiedSpace H R |
        zToR d < PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t}
      ≤ ENNReal.ofReal (zToR (pJZ d)) := by
  set h := PathSample.devHost dep x
  set P := isCbDetH h x; set Q := isCbDetD (H := H) x b
  rw [measure_unified_split P Q
    (measurableSet_lt measurable_const (measurable_devCbJitter_det dep x b t))]
  have hslice : ∀ u : HyperSub H R P true × DynSub H R Q true,
      unifiedSubMeasure P Q false {y | zToR d < PathSample.devCbJitter
        (extractHyper (mergeUnified P Q (u, y)).1) (extractDyn (mergeUnified P Q (u,
          y)).2) dep x b t}
      ≤ ENNReal.ofReal (zToR (pJZ d)) := fun u => by
    set sw : Time → ℝ := pausedPath (u.1 ⟨.swHostCells h, by simp [P, isCbDetH, isCbMomH]⟩)
    set lam : ℝ :=
      PathSample.logNorm (Real.log (1 / 300)) 1 (u.1 ⟨.swHostRateG h, by simp [P, isCbDetH,
      isCbMomH]⟩)
    set τ : ℝ :=
      PathSample.logNorm (Real.log 120) (3 / 5) (u.1 ⟨.devModTimeG x 0, by simp [P, isCbDetH,
      isCbMomH]⟩)
    set m0 : ℤ := regimeIdx sw lam t
    set cxi : {c : HyperCoord H R // P c = false} := ⟨.xiHostOs h, by simp [P, isCbDetH]⟩
    set c0 : {c : HyperCoord H R // P c = false} :=
      ⟨.devRegimeParam x 0 m0, by simp [P, isCbDetH, isCbMomH]⟩
    set c1 : {c : HyperCoord H R // P c = false} :=
      ⟨.devRegimeParam x 1 m0, by simp [P, isCbDetH, isCbMomH]⟩
    set cw : {c : HyperCoord H R // P c = false} := ⟨.devModGP x 0, by simp [P, isCbDetH, isCbMomH]⟩
    set ce : {c : DynCoord H R // Q c = false} := ⟨.devCbExp x b, by simp [Q, isCbDetD]⟩
    have hd_pos : 0 < zToR d := div_pos (by exact_mod_cast hd) zScale_pos_real
    have hpt : ∀ y : HyperSub H R P false × DynSub H R Q false,
        PathSample.devCbJitter (extractHyper (mergeUnified P Q (u, y)).1)
          (extractDyn (mergeUnified P Q (u, y)).2) dep x b t
        = (1 / 10000 : ℝ) * Real.exp ((1 / 2) * (y.1 cxi : ℝ) + (2 / 5) * (y.1 c0 : ℝ))
            * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (y.1 c1 : ℝ))
                * Real.tanh (stationaryPath 1 1 (y.1 cw : ℝ≥0 → ℝ) (t / τ)))
            * max 0 (y.2 ce : ℝ) := fun y => by
      unfold PathSample.devCbJitter PathSample.hostRegime PathSample.hostSwRate PathSample.xiOs
        PathSample.devGP
      have hsw : (extractHyper (mergeUnified P Q (u, y)).1) (.swHostCells h) = sw := by
        simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbDetH, isCbMomH, sw]
      have hlr : (extractHyper (mergeUnified P Q (u, y)).1) (.swHostRateG h)
          = u.1 ⟨.swHostRateG h, by simp [P, isCbDetH, isCbMomH]⟩ := by
        simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbDetH, isCbMomH]
      have htm : (extractHyper (mergeUnified P Q (u, y)).1) (.devModTimeG x 0)
          = u.1 ⟨.devModTimeG x 0, by simp [P, isCbDetH, isCbMomH]⟩ := by
        simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbDetH, isCbMomH]
      have hreg_eq : regimeIdx ((extractHyper (mergeUnified P Q (u, y)).1) (.swHostCells h))
          (PathSample.logNorm (Real.log (1 / 300)) 1
            ((extractHyper (mergeUnified P Q (u, y)).1) (.swHostRateG h))) t
              = m0 := by rw [hsw, hlr]
      change PathSample.logNorm (Real.log (1 / 10000) + (1 / 2)
        * (extractHyper (mergeUnified P Q (u, y)).1) (.xiHostOs h))
            (2 / 5) ((extractHyper (mergeUnified P Q (u,
              y)).1) (.devRegimeParam x 0 (regimeIdx _ _ t)))
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (extractHyper (mergeUnified P Q (u, y)).1)
              (.devRegimeParam x 1 (regimeIdx _ _ t)))
            * Real.tanh ((extractHyper (mergeUnified P Q (u, y)).1) (.devModGP x 0)
              (t / PathSample.logNorm (Real.log 120) (3 / 5)
                ((extractHyper (mergeUnified P Q (u, y)).1) (.devModTimeG x 0)))))
          * max 0 ((extractDyn (mergeUnified P Q (u, y)).2) (.devCbExp x b)) = _
      rw [htm, hreg_eq]
      have hcxi : (extractHyper (mergeUnified P Q (u, y)).1) (.xiHostOs h) = y.1 cxi := by
        simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbDetH, cxi]
      have hc0 : (extractHyper (mergeUnified P Q (u, y)).1) (.devRegimeParam x 0 m0) = y.1 c0 := by
        simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbDetH, isCbMomH, c0]
      have hc1 : (extractHyper (mergeUnified P Q (u, y)).1) (.devRegimeParam x 1 m0) = y.1 c1 := by
        simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbDetH, isCbMomH, c1]
      have hcw : (extractHyper (mergeUnified P Q (u, y)).1) (.devModGP x 0)
          = stationaryPath 1 1 (y.1 cw : ℝ≥0 → ℝ) := by
        simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isCbDetH, isCbMomH, cw]
      have hce : (extractDyn (mergeUnified P Q (u, y)).2) (.devCbExp x b) = y.2 ce := by
        simp [extractDyn, extractDynCoord, mergeUnified, mergePi, Q, isCbDetD, ce]
      rw [hcxi, hc0, hc1, hcw, hce]
      unfold PathSample.logNorm
      rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num)]; rfl
    have hm_set : MeasurableSet {y : HyperSub H R P false × DynSub H R Q false |
        zToR d < PathSample.devCbJitter (extractHyper (mergeUnified P Q (u, y)).1)
          (extractDyn (mergeUnified P Q (u, y)).2) dep x b t} :=
      measurableSet_lt measurable_const ((measurable_devCbJitter_det dep x b t).comp
        ((mp_mergeUnified P Q).measurable.comp (measurable_const.prodMk measurable_id)))
    unfold unifiedSubMeasure; rw [Measure.prod_apply hm_set]
    have hD_eq : ∀ yH : HyperSub H R P false,
        dynSubMeasure Q false (Prod.mk yH ⁻¹' {y | zToR d < PathSample.devCbJitter
          (extractHyper (mergeUnified P Q (u, y)).1) (extractDyn (mergeUnified P Q (u,
            y)).2) dep x b t})
        = ENNReal.ofReal (Real.exp (-((10000 * zToR d)
            / (Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c1 : ℝ))
                * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))
              * Real.exp ((1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ)))))) := fun yH => by
      set V := Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c1 : ℝ))
        * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))
      set E := Real.exp ((1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ))
      have hVE : 0 < V * E := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have hpre : Prod.mk yH ⁻¹' {y | zToR d < PathSample.devCbJitter
            (extractHyper (mergeUnified P Q (u, y)).1) (extractDyn (mergeUnified P Q (u,
              y)).2) dep x b t}
          = (fun yD : DynSub H R Q false => (yD ce : ℝ)) ⁻¹' Set.Ioi (10000
              * zToR d / (V * E)) := by
        ext yD; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, hpt (yH, yD)]
        constructor
        · intro hlt
          have hpos_e : 0 < (yD ce : ℝ) := by
            by_contra hle; push Not at hle; rw [max_eq_left hle, mul_zero] at hlt; linarith
          rw [max_eq_right hpos_e.le] at hlt; rw [div_lt_iff₀ hVE]
          have hre : 1 / 10000 * E * V * (yD ce : ℝ) = (yD ce : ℝ) * (V * E) / 10000 := by ring
          dsimp only [V, E] at hre ⊢; linarith
        · intro hlt
          have hpos_e : 0 < (yD ce : ℝ) := lt_trans (div_pos (by positivity) hVE) hlt
          rw [max_eq_right hpos_e.le]; rw [div_lt_iff₀ hVE] at hlt
          have hre : 1 / 10000 * E * V * (yD ce : ℝ) = (yD ce : ℝ) * (V * E) / 10000 := by ring
          dsimp only [V, E] at hlt hre ⊢; linarith
      have hlawE := hasLaw_infinitePi_eval (fun j : {j // Q j = false} => dynCoordLaw j.1) ce
      unfold dynSubMeasure
      rw [hpre, ← Measure.map_apply (measurable_pi_apply ce) measurableSet_Ioi, hlawE.map_eq]
      exact unitExp_Ioi_eq (div_nonneg (by positivity) hVE.le)
    simp_rw [hD_eq]
    let μP := fun c : {c // P c = false} => hyperCoordLaw c.1
    have hind_all := iIndepFun_infinitePi (P := μP) (X := fun _ => id) (fun _ => measurable_id)
    have hne_xi0 : cxi ≠ c0 := fun he => by have := congrArg Subtype.val he; cases this
    have hne_1w : c1 ≠ cw := fun he => by have := congrArg Subtype.val he; cases this
    set σ : ℝ := Real.sqrt (41 / 100)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
    have hσ_sq : σ ^ 2 = 41 / 100 := Real.sq_sqrt (by norm_num)
    have hlaw_xi : HasLaw (fun yH : HyperSub H R P false => (yH cxi : ℝ)) (gaussianReal 0 1)
        (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP cxi
    have hlaw_0 : HasLaw (fun yH : HyperSub H R P false => (yH c0 : ℝ)) (gaussianReal 0 1)
        (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP c0
    have hlaw_lin :=
      hasLaw_gaussian_linear hlaw_xi hlaw_0 (hind_all.indepFun hne_xi0) (1 / 2) (2 / 5)
    have hm_cxi : Measurable fun yH : HyperSub H R P false => (yH cxi : ℝ) :=
      measurable_pi_apply cxi
    have hm_c0 : Measurable fun yH : HyperSub H R P false => (yH c0 : ℝ) := measurable_pi_apply c0
    have hm_lin : Measurable fun yH : HyperSub H R P false =>
        (1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ) :=
      (measurable_const.mul hm_cxi).add (measurable_const.mul hm_c0)
    have hlaw_Z : HasLaw (fun yH : HyperSub H R P false =>
        ((1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ)) / σ) (gaussianReal 0 1)
        (hyperSubMeasure P false) := by
      refine ⟨(hm_lin.div_const σ).aemeasurable, ?_⟩
      have heq : (fun yH : HyperSub H R P false => ((1 / 2) * (yH cxi : ℝ) + (2 / 5)
        * (yH c0 : ℝ)) / σ)
          = (fun z => σ⁻¹ * z) ∘ fun yH => (1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ) :=
        funext fun _ => by simp only [Function.comp_def, div_eq_inv_mul]
      set v : ℝ≥0 := ⟨(1 / 2) ^ 2 + (2 / 5) ^ 2, by positivity⟩
      have hmap_lin : (hyperSubMeasure P false).map
          (fun yH : HyperSub H R P false => (1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ))
          = gaussianReal 0 v := hlaw_lin.map_eq
      rw [heq, ← Measure.map_map (measurable_const_mul σ⁻¹) hm_lin, hmap_lin]
      refine (gaussianReal_map_const_mul (μ := 0) (v := v) σ⁻¹).trans ?_
      congr 1
      · simp
      · exact NNReal.eq (by
          change (σ⁻¹ ^ 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 + (2 / 5) ^ 2) = 1
          rw [inv_pow, hσ_sq]; norm_num)
    have hlaw_1 : HasLaw (fun yH : HyperSub H R P false => (yH c1 : ℝ)) (gaussianReal 0 1)
        (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP c1
    have hlaw_w : HasLaw (fun yH : HyperSub H R P false =>
        stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)) (gaussianReal 0 1)
        (hyperSubMeasure P false) := by
      refine
        ⟨((measurable_stationaryPath_apply 1 1 (t / τ)).comp (measurable_pi_apply cw)).aemeasurable,
        ?_⟩
      change (Measure.infinitePi μP).map ((fun y => stationaryPath 1 1 y (t / τ)) ∘ fun yH => yH cw)
        = _
      rw [← Measure.map_map (measurable_stationaryPath_apply 1 1 (t / τ)) (measurable_pi_apply cw),
        (hasLaw_infinitePi_eval μP cw).map_eq]
      exact (stationaryPath_eval_hasLaw (t / τ)).map_eq
    have hlaw_1w : HasLaw (fun yH : HyperSub H R P false =>
        ((yH c1 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) (hyperSubMeasure P false) :=
      ⟨hlaw_1.aemeasurable.prodMk hlaw_w.aemeasurable, by
        have hind1w :=
          (hind_all.indepFun hne_1w).comp measurable_id
          (measurable_stationaryPath_apply 1 1 (t / τ))
        rw [(indepFun_iff_map_prod_eq_prod_map_map hlaw_1.aemeasurable hlaw_w.aemeasurable).mp
          hind1w,
          hlaw_1.map_eq, hlaw_w.map_eq]⟩
    have hdisj : Disjoint ({cxi, c0} : Set {c // P c = false}) {c1, cw} :=
      Set.disjoint_left.mpr fun a ha hb => by
        rcases ha with rfl | rfl <;> rcases hb with h1 | h1 <;>
          (have := congrArg Subtype.val h1; simp [cxi, c0, c1, cw] at this)
    have hlaw_all : HasLaw (fun yH : HyperSub H R P false =>
        (((1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ)) / σ,
          ((yH c1 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ))))
        ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))
        (hyperSubMeasure P false) :=
      ⟨hlaw_Z.aemeasurable.prodMk hlaw_1w.aemeasurable, by
        have hset := iIndepFun.indepFun_set₀ hdisj hind_all fun i =>
          (measurable_pi_apply i).aemeasurable
        have hm_sxi : Measurable fun f : (i : ({cxi, c0} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨cxi, Or.inl rfl⟩ : ℝ) :=
              measurable_pi_apply (⟨cxi, Or.inl rfl⟩ : ({cxi, c0} : Set _))
        have hm_s0 : Measurable fun f : (i : ({cxi, c0} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨c0, Or.inr rfl⟩ : ℝ) := measurable_pi_apply (⟨c0, Or.inr rfl⟩ : ({cxi, c0} : Set _))
        have hm_s1 : Measurable fun f : (i : ({c1, cw} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨c1, Or.inl rfl⟩ : ℝ) := measurable_pi_apply (⟨c1, Or.inl rfl⟩ : ({c1, cw} : Set _))
        have hm_sw : Measurable fun f : (i : ({c1, cw} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨cw, Or.inr rfl⟩ : ℝ≥0 → ℝ) :=
              measurable_pi_apply (⟨cw, Or.inr rfl⟩ : ({c1, cw} : Set _))
        have hindZ : IndepFun
            (fun yH : HyperSub H R P false => ((1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ)) / σ)
            (fun yH : HyperSub H R P false =>
              ((yH c1 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))
            (hyperSubMeasure P false) :=
          hset.comp
            (((measurable_const.mul hm_sxi).add (measurable_const.mul hm_s0)).div_const σ)
            (hm_s1.prodMk ((measurable_stationaryPath_apply 1 1 (t / τ)).comp hm_sw))
        exact ((indepFun_iff_map_prod_eq_prod_map_map hlaw_Z.aemeasurable hlaw_1w.aemeasurable).mp
          hindZ).trans (by rw [hlaw_Z.map_eq, hlaw_1w.map_eq])⟩
    have hm_tanh : Measurable Real.tanh := by
      have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
      rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
    let G : ℝ × ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (-((10000 * zToR d)
      / (Real.exp (sigmoid (-1 / 2 + q.2.1 / 2) * Real.tanh q.2.2) * Real.exp (σ * q.1)))))
    have hmG : Measurable G := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.div ((Real.continuous_exp.measurable.comp
        ((continuous_sigmoid.measurable.comp
          (measurable_const.add ((measurable_fst.comp measurable_snd).div_const 2))).mul
          (hm_tanh.comp (measurable_snd.comp measurable_snd)))).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)))).neg))
    have hG_eq : (fun yH : HyperSub H R P false => ENNReal.ofReal (Real.exp (-((10000 * zToR d)
          / (Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c1 : ℝ))
              * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))
            * Real.exp ((1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ)))))))
        = G ∘ fun yH => (((1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ)) / σ,
            ((yH c1 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ))) := by
      funext yH; dsimp only [G, Function.comp_def]
      rw [mul_div_cancel₀ _ hσ_pos.ne']; congr 4; ring_nf
    have hmap :=
      lintegral_map' (μ := hyperSubMeasure P false) hmG.aemeasurable hlaw_all.aemeasurable
    rw [hlaw_all.map_eq] at hmap
    have hG_int : ∫⁻ yH, ENNReal.ofReal (Real.exp (-((10000 * zToR d)
          / (Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c1 : ℝ))
              * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))
            * Real.exp ((1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ)))))) ∂hyperSubMeasure P false
        = ∫⁻ q : ℝ × ℝ, ∫⁻ z : ℝ, G (z, q) ∂gaussianReal 0 1
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      calc ∫⁻ yH, ENNReal.ofReal (Real.exp (-((10000 * zToR d)
              / (Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c1 : ℝ))
                  * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))
                * Real.exp ((1 / 2) * (yH cxi : ℝ) + (2 / 5)
                  * (yH c0 : ℝ)))))) ∂hyperSubMeasure P false
          = ∫⁻ yH, G (((1 / 2) * (yH cxi : ℝ) + (2 / 5) * (yH c0 : ℝ)) / σ,
              ((yH c1 : ℝ),
                  stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ))) ∂hyperSubMeasure P false := by
            rw [hG_eq]; rfl
        _ = ∫⁻ a, G a ∂((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
          hmap.symm
        _ = ∫⁻ q : ℝ × ℝ, ∫⁻ z : ℝ, G (z, q) ∂gaussianReal 0 1
              ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
            rw [MeasureTheory.lintegral_prod G hmG.aemeasurable,
              MeasureTheory.lintegral_lintegral_swap hmG.aemeasurable]
    rw [hG_int]
    let hInner : ℝ → ℝ := fun v =>
      (∫⁻ z, ENNReal.ofReal (Real.exp (-((10000 * zToR d) / (max 1 v * Real.exp (σ * z)))))
        ∂gaussianReal 0 1).toReal
    have hInner_le : ∀ v : ℤ, zScale ≤ v → v ≤ eHiZ →
        hInner (zToR v) ≤ zToR (zAbelPos (fun z =>
          zExpNegHi (zDivLo (10000 * d) (zMulHi v (zExpHi (zMulHi 64031300 z))))) cutsZZ zScale) :=
              fun v hv1 _ => by
      have hv_ge1 : 1 ≤ zToR v := by
        unfold zToR; rw [le_div_iff₀ zScale_pos_real, one_mul]; exact_mod_cast hv1
      have hσ_le : σ ≤ zToR 64031300 := by
        have h1 : (41 / 100 : ℝ) ≤ (zToR 64031300) ^ 2 := by unfold zToR zScale; norm_num
        exact (Real.sqrt_le_sqrt h1).trans (Real.sqrt_sq (by unfold zToR zScale; norm_num)).le
      have hcuts_ok : ∀ c ∈ (0 :: cutsZZ), 0 ≤ c ∧ zMulHi 64031300 c ≤ 16 * zScale
          ∧ 0 < zExpHi (zMulHi 64031300 c) := by decide +kernel
      have hpt_z : ∀ c ∈ (0 :: cutsZZ), ∀ g ≤ zToR c,
          Real.exp (-((10000 * zToR d) / (max 1 (zToR v) * Real.exp (σ * g))))
            ≤ zToR (zExpNegHi (zDivLo (10000 * d) (zMulHi v (zExpHi (zMulHi 64031300 c))))) := by
        intro c hc g hg
        obtain ⟨hc0, h16, hexp_pos⟩ := hcuts_ok c hc
        have hmul_pos : 0 < zMulHi v (zExpHi (zMulHi 64031300 c)) := by
          set K := zExpHi (zMulHi 64031300 c)
          have h1 : zScale ≤ v * K := by have := zScale_pos_int; nlinarith [hv1, hexp_pos]
          unfold zMulHi; unfold zScale at h1 ⊢; omega
        have harg : σ * g ≤ zToR (zMulHi 64031300 c) := by
          rcases le_total g 0 with hg0 | hg0
          · exact (mul_nonpos_of_nonneg_of_nonpos hσ_pos.le hg0).trans (div_nonneg (by
              unfold zMulHi; exact_mod_cast Int.ediv_nonneg
                (by have :=
                  mul_nonneg (by norm_num : (0 : ℤ) ≤ 64031300) hc0; linarith [zScale_pos_int])
                zScale_pos_int.le) zScale_pos_real.le)
          · exact (mul_le_mul hσ_le hg hg0 (by unfold zToR zScale; norm_num)).trans (zMulHi_ge _ _)
        have hden : max 1 (zToR v) * Real.exp (σ * g)
            ≤ zToR (zMulHi v (zExpHi (zMulHi 64031300 c))) := by
          rw [max_eq_right hv_ge1]
          exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr harg).trans (zExpHi_ge h16))
            (by linarith)).trans (zMulHi_ge _ _)
        have hdiv : zToR (zDivLo (10000 * d) (zMulHi v (zExpHi (zMulHi 64031300 c))))
            ≤ (10000 * zToR d) / (max 1 (zToR v) * Real.exp (σ * g)) := by
          calc zToR (zDivLo (10000 * d) (zMulHi v (zExpHi (zMulHi 64031300 c))))
              ≤ zToR (10000 * d) / zToR (zMulHi v (zExpHi (zMulHi 64031300 c))) :=
                zDivLo_le _ hmul_pos
            _ = (10000 * zToR d) / zToR (zMulHi v (zExpHi (zMulHi 64031300 c))) := by
                congr 1; unfold zToR; push_cast; ring
            _ ≤ (10000 * zToR d) / (max 1 (zToR v) * Real.exp (σ * g)) :=
                div_le_div_of_nonneg_left (by positivity)
                  (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (Real.exp_pos _)) hden
        have hdiv_nn : 0 ≤ zDivLo (10000 * d) (zMulHi v (zExpHi (zMulHi 64031300 c))) := by
          unfold zDivLo; exact Int.ediv_nonneg (mul_nonneg (by omega) zScale_pos_int.le) hmul_pos.le
        exact (Real.exp_le_exp.mpr (neg_le_neg hdiv)).trans (zExpNegHi_ge hdiv_nn)
      have hlint : ∫⁻ z,
        ENNReal.ofReal (Real.exp (-((10000 * zToR d) / (max 1 (zToR v) * Real.exp (σ * z)))))
            ∂gaussianReal 0 1
          ≤ ENNReal.ofReal (zToR (zAbelPos (fun z =>
            zExpNegHi (zDivLo (10000
              * d) (zMulHi v (zExpHi (zMulHi 64031300 z))))) cutsZZ zScale)) :=
        lintegral_gaussian_le_zAbelPos (by decide +kernel) (by decide +kernel)
          (fun _ => zExpNegHi_nonneg _)
          (fun g hg => hpt_z 0 List.mem_cons_self g (by rwa [show zToR 0 = 0 by unfold zToR; simp]))
          (fun c hc => hpt_z c (List.mem_cons_of_mem _ hc))
          (fun g => (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by positivity)
            (mul_nonneg (le_trans zero_le_one (le_max_left 1 _)) (Real.exp_pos _).le)))).trans
            (by unfold zToR; rw [div_self zScale_pos_real.ne']))
      have hnn : 0 ≤ zToR (zAbelPos (fun z =>
          zExpNegHi (zDivLo (10000 * d) (zMulHi v (zExpHi (zMulHi 64031300 z))))) cutsZZ zScale) :=
        div_nonneg (by exact_mod_cast zAbelPos_nonneg (fun _ =>
          zExpNegHi_nonneg _) zScale_pos_int.le)
          zScale_pos_real.le
      exact ((ENNReal.toReal_le_toReal (hlint.trans_lt ENNReal.ofReal_lt_top).ne
        ENNReal.ofReal_ne_top).mpr hlint).trans (by rw [ENNReal.toReal_ofReal hnn])
    have hfin_v : ∀ v : ℝ, ∫⁻ z,
      ENNReal.ofReal (Real.exp (-((10000 * zToR d) / (max 1 v * Real.exp (σ * z)))))
          ∂gaussianReal 0 1 ≠ ⊤ := fun v => by
      have hle1 : ∫⁻ z,
        ENNReal.ofReal (Real.exp (-((10000 * zToR d) / (max 1 v * Real.exp (σ * z)))))
            ∂gaussianReal 0 1 ≤ (1 : ℝ≥0∞) :=
        (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun z => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (div_nonneg (by positivity) (mul_nonneg (le_trans zero_le_one (le_max_left 1 v))
              (Real.exp_pos _).le))))).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      exact (hle1.trans_lt ENNReal.one_lt_top).ne
    have hV_le : ∀ q : ℝ × ℝ, ∫⁻ z, G (z, q) ∂gaussianReal 0 1
        ≤ ENNReal.ofReal (hInner (Real.exp (sigmoid (-1 / 2 + q.1 / 2) * Real.tanh q.2))) :=
            fun q => by
      dsimp only [G, hInner]
      exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
        (div_le_div_of_nonneg_left (by positivity) (mul_pos (Real.exp_pos _) (Real.exp_pos _))
          (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_pos _).le))))).trans_eq
        (ENNReal.ofReal_toReal (hfin_v (Real.exp (sigmoid (-1 / 2 + q.1 / 2)
          * Real.tanh q.2)))).symm
    have hInner_mono : Monotone hInner := fun a b hab =>
      (ENNReal.toReal_le_toReal (hfin_v a) (hfin_v b)).mpr (lintegral_mono fun z =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left
          (by positivity) (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 a)) (Real.exp_pos _))
          (mul_le_mul_of_nonneg_right (max_le_max_left 1 hab) (Real.exp_pos _).le)))))
    exact (lintegral_mono hV_le).trans (lintegral_evalVolZ hInner_mono
      (fun _ => zAbelPos_nonneg (fun _ => zExpNegHi_nonneg _) zScale_pos_int.le) hInner_le)
  calc ∫⁻ u, _ ∂unifiedSubMeasure P Q true
      ≤ ∫⁻ _, ENNReal.ofReal (zToR (pJZ d)) ∂unifiedSubMeasure P Q true := lintegral_mono hslice
    _ = ENNReal.ofReal (zToR (pJZ d)) := by rw [lintegral_const, measure_univ, mul_one]

theorem fifoMax_le_iff {f : ℕ → ℝ} {b : ℕ} {M : ℝ} :
    fifoMax f b ≤ M ↔ ∀ i ≤ b, f i ≤ M := by
  unfold fifoMax; rw [Finset.sup'_le_iff]; simp only [Finset.mem_range, Nat.lt_succ_iff]

private theorem lt_fifoMax_iff {f : ℕ → ℝ} {b : ℕ} {M : ℝ} :
    M < fifoMax f b ↔ ∃ i ≤ b, M < f i := by
  rw [← not_le, fifoMax_le_iff]; push Not; rfl

private theorem inv_pow4_telescope {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, 1 / (a + (k : ℝ) * h) ^ 4
      ≤ 1 / (3 * h * a ^ 3) - 1 / (3 * h * (a + (n : ℝ) * h) ^ 3) := by
  have hstep : ∀ x : ℝ, 0 < x →
      1 / (x + h) ^ 4 ≤ 1 / (3 * h * x ^ 3) - 1 / (3 * h * (x + h) ^ 3) := fun x hx => by
    have hxh : 0 < x + h := by linarith
    have h1 : 1 / (3 * h * x ^ 3) - 1 / (3 * h * (x + h) ^ 3)
        = ((x + h) ^ 3 - x ^ 3) / (3 * h * x ^ 3 * (x + h) ^ 3) := by
      field_simp [hh.ne', hx.ne', hxh.ne']
    rw [h1, div_le_div_iff₀ (pow_pos hxh 4) (by positivity)]
    have hdiff : ((x + h) ^ 3 - x ^ 3) * (x + h) ^ 4 - 1 * (3 * h * x ^ 3 * (x + h) ^ 3)
        = h ^ 2 * (x + h) ^ 3 * (6 * x ^ 2 + 4 * x * h + h ^ 2) := by ring
    have hnn : 0 ≤ h ^ 2 * (x + h) ^ 3 * (6 * x ^ 2 + 4 * x * h + h ^ 2) := by positivity
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hs := hstep (a + (n : ℝ) * h) (by positivity)
      rw [show a + (n : ℝ) * h + h = a + ((n + 1 : ℕ) : ℝ) * h by push_cast; ring] at hs
      linarith

private theorem prob_devCbJitter_markov4 (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ)
    (t : Time) {a : ℝ} (ha : 0 < a) :
    unifiedMeasure {p : UnifiedSpace H R |
        a < PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t}
      ≤ ENNReal.ofReal (((c4Z : ℝ) / (zScale : ℝ) ^ 2) / a ^ 4) := by
  have hsub4 : {p : UnifiedSpace H R |
        a < PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t}
      ⊆ {p | ENNReal.ofReal (a ^ 4) ≤ ENNReal.ofReal
          ((PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t) ^ 4)} :=
    fun _ hp => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le (le_of_lt hp) 4)
  have hmk := mul_meas_ge_le_lintegral₀ (μ := unifiedMeasure)
    (ENNReal.measurable_ofReal.comp
      ((measurable_devCbJitter_det dep x b t).pow_const 4)).aemeasurable
    (ENNReal.ofReal (a ^ 4))
  have hprod : ENNReal.ofReal (a ^ 4) * unifiedMeasure {p |
        a < PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t}
      ≤ ENNReal.ofReal ((c4Z : ℝ) / (zScale : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub4) zero_le).trans
      (hmk.trans (lintegral_devCbJitter_pow4_det dep x b t))
  have hne0 : ENNReal.ofReal (a ^ 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos ha 4)).ne'
  calc unifiedMeasure {p | a < PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t}
      ≤ ENNReal.ofReal ((c4Z : ℝ) / (zScale : ℝ) ^ 2) / ENNReal.ofReal (a ^ 4) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
          (by rw [mul_comm]; exact hprod)
    _ = ENNReal.ofReal (((c4Z : ℝ) / (zScale : ℝ) ^ 2) / a ^ 4) := by
        rw [ENNReal.ofReal_div_of_pos (pow_pos ha 4)]

theorem prob_fifo_gt_det [DecidableEq H] (dep : Deployment H R) (x : Option (Fin R))
    (s : ℕ → Time) (hstep : ∀ {i j : ℕ}, i ≤ j → ((j - i : ℕ) : ℝ) * zToR dMinZ ≤ s j - s i)
    (b : ℕ) {d : ℤ} (hd : 0 < d) :
    unifiedMeasure {p : UnifiedSpace H R |
        zToR d < fifoMax (fun i => s i + PathSample.devCbJitter (extractHyper p.1)
          (extractDyn p.2) dep x i (s i)) b - s b}
      ≤ ENNReal.ofReal (zToR (pFifoZ d)) := by
  set J : ℕ → UnifiedSpace H R → ℝ := fun i p =>
    PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x i (s i)
  have hdMin_pos : 0 < zToR dMinZ := by rw [certChecks.2.2.2.2.2.1]; unfold zToR zScale; norm_num
  have hd_pos : 0 < zToR d := div_pos (by exact_mod_cast hd) zScale_pos_real
  set d2m : ℤ := d + 2 * dMinZ
  set denom : ℤ := 3 * dMinZ * d2m * d2m * d2m
  have hd2m_pos : 0 < d2m := by have := certChecks.2.2.2.2.2.1; omega
  have hdenom_pos : 0 < denom := by
    have : 0 < dMinZ := by rw [certChecks.2.2.2.2.2.1]; decide
    positivity
  have hpJ_nn : ∀ z : ℤ, 0 ≤ zToR (pJZ z) := fun z => div_nonneg (by
    have h0 : 0 ≤ pJZ z := by
      unfold pJZ evalVolZ
      have hf : ∀ v, 0 ≤ zAbelPos (fun z' =>
          zExpNegHi (zDivLo (10000 * z) (zMulHi v (zExpHi (zMulHi 64031300 z'))))) cutsZZ zScale :=
        fun _ => zAbelPos_nonneg (fun _ => zExpNegHi_nonneg _) zScale_pos_int.le
      have h1 := hf zScale
      have h2 := zAbelPos_nonneg
        (f := fun g => zAbelPos (fun z' => zExpNegHi (zDivLo (10000 * z)
          (zMulHi (zExpHi (zSigmoidHi (-(zScale / 2)
            + g / 2))) (zExpHi (zMulHi 64031300 z'))))) cutsZZ zScale)
        (cuts := cutsG1Z) (M := zAbelPos (fun z' => zExpNegHi (zDivLo (10000 * z)
          (zMulHi eHiZ (zExpHi (zMulHi 64031300 z'))))) cutsZZ zScale) (fun _ => hf _) (hf eHiZ)
      exact Int.ediv_nonneg (by linarith) (by norm_num)
    exact_mod_cast h0) zScale_pos_real.le
  by_cases hcap : zScale ≤ (c4Z * (zScale * zScale * zScale) + denom - 1) / denom
  · have hpt : pFifoTailZ d = zScale := min_eq_left hcap
    have h1 : (1 : ℝ) ≤ zToR (pFifoZ d) := by
      have hnn := add_nonneg (hpJ_nn d) (add_nonneg (hpJ_nn (d + dMinZ)) (hpJ_nn (d + 2 * dMinZ)))
      have heq : zToR (pFifoZ d) = zToR (pJZ d) + zToR (pJZ (d + dMinZ))
          + zToR (pJZ (d + 2 * dMinZ))
            + zToR (pFifoTailZ d) := by unfold pFifoZ zToR; push_cast; ring
      rw [heq, hpt, show zToR zScale = 1 by unfold zToR; exact div_self zScale_pos_real.ne']
      linarith
    exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1)
  · have hpt : pFifoTailZ d = (c4Z * (zScale * zScale * zScale) + denom - 1) / denom :=
      min_eq_right (le_of_not_ge hcap)
    have hsub : {p : UnifiedSpace H R | zToR d < fifoMax (fun i => s i + J i p) b - s b}
        ⊆ ⋃ k ∈ Finset.range (b + 1), {p | zToR d + (k : ℝ) * zToR dMinZ < J (b - k) p} := by
      intro p hp
      rw [Set.mem_ofPred_eq, lt_sub_iff_add_lt, lt_fifoMax_iff] at hp
      obtain ⟨i, hib, hi⟩ := hp
      refine Set.mem_biUnion (Finset.mem_range.mpr (by omega : b - i < b + 1)) ?_
      rw [Set.mem_ofPred_eq, show b - (b - i) = i by omega]; linarith [hstep hib]
    have hsub_r : Finset.range (b + 1)
        ⊆ ({0, 1, 2} : Finset ℕ) ∪ (Finset.Icc 1 (b - 2)).image (fun k : ℕ => k + 2) := by
      intro k hk; rw [Finset.mem_range] at hk
      by_cases h2 : k ≤ 2
      · exact Finset.mem_union_left _ (by simp; omega)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k
          - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    have hk_head : ∀ k : ℕ, k ≤ 2 →
        unifiedMeasure {p | zToR d + (k : ℝ) * zToR dMinZ < J (b - k) p}
          ≤ ENNReal.ofReal (zToR (pJZ (d + (k : ℤ) * dMinZ))) := fun k _ => by
      rw [show zToR d + (k : ℝ) * zToR dMinZ
        = zToR (d + (k : ℤ) * dMinZ) by unfold zToR; push_cast; ring]
      have hdMin_eq : dMinZ = 329834 := certChecks.2.2.2.2.2.1
      have hpos : 0 < d + (k : ℤ) * dMinZ := by rw [hdMin_eq]; positivity
      exact prob_devCbJitter_gt_det dep x (b - k) (s (b - k)) hpos
    have hhead : ∑ k ∈ ({0, 1, 2} : Finset ℕ),
          unifiedMeasure {p | zToR d + (k : ℝ) * zToR dMinZ < J (b - k) p}
        ≤ ENNReal.ofReal (zToR (pJZ d)) + ENNReal.ofReal (zToR (pJZ (d + dMinZ)))
          + ENNReal.ofReal (zToR (pJZ (d + 2 * dMinZ))) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have h0 : unifiedMeasure {p | zToR d + ((0 : ℕ) : ℝ) * zToR dMinZ < J (b - 0) p}
          ≤ ENNReal.ofReal (zToR (pJZ d)) := by
        simpa only [Nat.cast_zero, zero_mul, add_zero] using hk_head 0 (by omega)
      have h1 : unifiedMeasure {p | zToR d + ((1 : ℕ) : ℝ) * zToR dMinZ < J (b - 1) p}
          ≤ ENNReal.ofReal (zToR (pJZ (d + dMinZ))) := by
        simpa only [Nat.cast_one, one_mul] using hk_head 1 (by omega)
      have h2 := hk_head 2 (by omega)
      rw [add_assoc]; exact add_le_add h0 (add_le_add h1 h2)
    have hc4_pos : 0 < c4Z := by decide +kernel
    have hc4_nn : (0 : ℝ) ≤ (c4Z : ℝ) / (zScale : ℝ) ^ 2 := by positivity
    have htail : ∑ k ∈ (Finset.Icc 1 (b - 2)).image (fun k : ℕ => k + 2),
          unifiedMeasure {p | zToR d + (k : ℝ) * zToR dMinZ < J (b - k) p}
        ≤ ENNReal.ofReal (zToR (pFifoTailZ d)) := by
      rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
      calc ∑ k ∈ Finset.Icc 1 (b - 2),
            unifiedMeasure {p | zToR d + ((k + 2 : ℕ) : ℝ) * zToR dMinZ < J (b - (k + 2)) p}
          ≤ ∑ k ∈ Finset.Icc 1 (b - 2), ENNReal.ofReal (((c4Z : ℝ) / (zScale : ℝ) ^ 2)
              / ((zToR d + 2 * zToR dMinZ) + (k : ℝ) * zToR dMinZ) ^ 4) :=
            Finset.sum_le_sum fun k _ =>
              (prob_devCbJitter_markov4 dep x (b - (k + 2)) (s (b - (k + 2)))
              (by positivity)).trans_eq (by congr 2; push_cast; ring)
        _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (b - 2), ((c4Z : ℝ) / (zScale : ℝ) ^ 2)
              / ((zToR d + 2 * zToR dMinZ) + (k : ℝ) * zToR dMinZ) ^ 4) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
        _ ≤ ENNReal.ofReal (zToR (pFifoTailZ d)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have htel := inv_pow4_telescope (a := zToR d + 2 * zToR dMinZ) (h := zToR dMinZ)
              (by positivity) hdMin_pos (b - 2)
            have h1 : ∀ k ∈ Finset.Icc 1 (b - 2),
                ((c4Z : ℝ) / (zScale : ℝ) ^ 2) / ((zToR d + 2 * zToR dMinZ) + (k : ℝ)
                  * zToR dMinZ) ^ 4
                = ((c4Z : ℝ) / (zScale : ℝ) ^ 2)
                  * (1 / ((zToR d + 2 * zToR dMinZ) + (k : ℝ) * zToR dMinZ) ^ 4) :=
              fun _ _ => by ring
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
            have hsumR :=
              (mul_le_mul_of_nonneg_left (htel.trans (sub_le_self _ (by positivity)))
              hc4_nn).trans_eq
              (by ring : ((c4Z : ℝ) / (zScale : ℝ) ^ 2)
                * (1 / (3 * zToR dMinZ * (zToR d + 2 * zToR dMinZ) ^ 3))
                = ((c4Z : ℝ) / (zScale : ℝ) ^ 2) / (3 * zToR dMinZ * (zToR d + 2 * zToR dMinZ) ^ 3))
            refine hsumR.trans ?_
            have heq_rat : ((c4Z : ℝ) / (zScale : ℝ) ^ 2) / (3 * zToR dMinZ
              * (zToR d + 2 * zToR dMinZ) ^ 3)
                = ((c4Z * (zScale * zScale * zScale) : ℤ) : ℝ) / (denom : ℝ) / (zScale : ℝ) := by
              have hd2mR : zToR d + 2 * zToR dMinZ = (d2m : ℝ) / (zScale : ℝ) := by
                unfold zToR; dsimp only [d2m]; push_cast; ring
              rw [hd2mR]; unfold zToR; dsimp only [denom]; push_cast
              field_simp [zScale_pos_real.ne', (show (d2m : ℝ) ≠ 0 by exact_mod_cast hd2m_pos.ne'),
                (show (dMinZ : ℝ) ≠ 0 by rw [certChecks.2.2.2.2.2.1]; norm_num)]
            rw [heq_rat, hpt]; unfold zToR
            refine div_le_div_of_nonneg_right ?_ zScale_pos_real.le
            rw [div_le_iff₀ (by exact_mod_cast hdenom_pos : (0 : ℝ) < (denom : ℝ))]
            have hq : c4Z * (zScale * zScale * zScale)
                ≤ ((c4Z * (zScale * zScale * zScale) + denom - 1) / denom) * denom := by
              have hdiv := Int.mul_ediv_add_emod (c4Z * (zScale * zScale * zScale) + denom
                - 1) denom
              have hmod := Int.emod_lt_of_pos (c4Z * (zScale * zScale * zScale) + denom
                - 1) hdenom_pos
              linarith
            exact_mod_cast hq
    have hpt_nn : 0 ≤ zToR (pFifoTailZ d) := div_nonneg (by
      rw [hpt]
      have hmul : 0 ≤ c4Z * (zScale * zScale * zScale) :=
        mul_nonneg hc4_pos.le
          (mul_nonneg (mul_nonneg zScale_pos_int.le zScale_pos_int.le) zScale_pos_int.le)
      exact_mod_cast Int.ediv_nonneg (by linarith [hdenom_pos]) hdenom_pos.le) zScale_pos_real.le
    have hdisj_r : Disjoint ({0, 1, 2} : Finset ℕ) ((Finset.Icc 1 (b - 2)).image (fun k : ℕ => k
      + 2)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 => by
        rw [Finset.mem_image] at hk2; obtain ⟨m, hm, rfl⟩ := hk2
        have := (Finset.mem_Icc.mp hm).1; simp at hk1; omega
    calc unifiedMeasure {p | zToR d < fifoMax (fun i => s i + J i p) b - s b}
        ≤ ∑ k ∈ Finset.range (b + 1),
            unifiedMeasure {p | zToR d + (k : ℝ) * zToR dMinZ < J (b - k) p} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ (∑ k ∈ ({0, 1, 2} : Finset ℕ), _)
            + ∑ k ∈ (Finset.Icc 1 (b - 2)).image (fun k : ℕ => k + 2), _ :=
          (Finset.sum_le_sum_of_subset hsub_r).trans_eq (Finset.sum_union hdisj_r)
      _ ≤ ENNReal.ofReal (zToR (pJZ d)) + ENNReal.ofReal (zToR (pJZ (d + dMinZ)))
            + ENNReal.ofReal (zToR (pJZ (d + 2 * dMinZ))) + ENNReal.ofReal (zToR (pFifoTailZ d)) :=
          add_le_add hhead htail
      _ = ENNReal.ofReal (zToR (pFifoZ d)) := by
          rw [← ENNReal.ofReal_add (hpJ_nn d) (hpJ_nn (d + dMinZ)),
            ← ENNReal.ofReal_add (add_nonneg (hpJ_nn d) (hpJ_nn (d + dMinZ))) (hpJ_nn (d + 2
              * dMinZ)),
            ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hpJ_nn d) (hpJ_nn (d + dMinZ)))
              (hpJ_nn (d + 2 * dMinZ))) hpt_nn]
          congr 1; unfold pFifoZ zToR; push_cast; ring

theorem prob_fifo_gt_one_det [DecidableEq H] (dep : Deployment H R) (x : Option (Fin R))
    (s : ℕ → Time) (hstep : ∀ {i j : ℕ}, i ≤ j → ((j - i : ℕ) : ℝ) * zToR dMinZ ≤ s j - s i)
    (b : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R |
        1 < fifoMax (fun i => s i + PathSample.devCbJitter (extractHyper p.1)
          (extractDyn p.2) dep x i (s i)) b - s b}
      ≤ ENNReal.ofReal (2 * (c4Z : ℝ) / (3 * (dMinZ : ℝ) * (zScale : ℝ))) := by
  set J : ℕ → UnifiedSpace H R → ℝ := fun i p =>
    PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x i (s i)
  have hdMin_pos : 0 < zToR dMinZ := by rw [certChecks.2.2.2.2.2.1]; unfold zToR zScale; norm_num
  have hsub : {p : UnifiedSpace H R | 1 < fifoMax (fun i => s i + J i p) b - s b}
      ⊆ ⋃ k ∈ Finset.range (b + 1), {p | 1 + (k : ℝ) * zToR dMinZ < J (b - k) p} := by
    intro p hp
    rw [Set.mem_ofPred_eq, lt_sub_iff_add_lt, lt_fifoMax_iff] at hp
    obtain ⟨i, hib, hi⟩ := hp
    refine Set.mem_biUnion (Finset.mem_range.mpr (by omega : b - i < b + 1)) ?_
    rw [Set.mem_ofPred_eq, show b - (b - i) = i by omega]; linarith [hstep hib]
  have hc4_pos : 0 < c4Z := by decide +kernel
  have hc4_nn : (0 : ℝ) ≤ (c4Z : ℝ) / (zScale : ℝ) ^ 2 := by positivity
  calc unifiedMeasure {p | 1 < fifoMax (fun i => s i + J i p) b - s b}
      ≤ ∑ k ∈ Finset.range (b + 1),
          ENNReal.ofReal (((c4Z : ℝ) / (zScale : ℝ) ^ 2) / (1 + (k : ℝ) * zToR dMinZ) ^ 4) :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun k _ => prob_devCbJitter_markov4 dep x (b - k) (s (b
            - k)) (by positivity)))
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (b + 1),
          ((c4Z : ℝ) / (zScale : ℝ) ^ 2) / (1 + (k : ℝ) * zToR dMinZ) ^ 4) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
    _ ≤ ENNReal.ofReal (2 * (c4Z : ℝ) / (3 * (dMinZ : ℝ) * (zScale : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show Finset.range (b + 1) = insert 0 (Finset.Icc 1 b) by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
          Finset.sum_insert (by simp)]
        have h0 : ((c4Z : ℝ) / (zScale : ℝ) ^ 2) / (1 + ((0 : ℕ) : ℝ) * zToR dMinZ) ^ 4
            = (c4Z : ℝ) / (zScale : ℝ) ^ 2 := by norm_num
        rw [h0]
        have htel := inv_pow4_telescope (a := 1) (h := zToR dMinZ) zero_lt_one hdMin_pos b
        have hsum1 : ∑ k ∈ Finset.Icc 1 b,
              ((c4Z : ℝ) / (zScale : ℝ) ^ 2) / (1 + (k : ℝ) * zToR dMinZ) ^ 4
            ≤ ((c4Z : ℝ) / (zScale : ℝ) ^ 2) / (3 * zToR dMinZ) := by
          have h1 : ∀ k ∈ Finset.Icc 1 b,
              ((c4Z : ℝ) / (zScale : ℝ) ^ 2) / (1 + (k : ℝ) * zToR dMinZ) ^ 4
              = ((c4Z : ℝ) / (zScale : ℝ) ^ 2) * (1 / (1 + (k : ℝ) * zToR dMinZ) ^ 4) :=
                fun _ _ => by ring
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
          have htel' : ∑ k ∈ Finset.Icc 1 b, 1 / (1 + (k : ℝ) * zToR dMinZ) ^ 4 ≤ 1 / (3
              * zToR dMinZ) := by
            simpa only [one_pow, mul_one] using htel.trans (sub_le_self _ (by positivity))
          exact (mul_le_mul_of_nonneg_left htel' hc4_nn).trans_eq (by ring)
        have h3d : 3 * zToR dMinZ
          ≤ 1 := by rw [certChecks.2.2.2.2.2.1]; unfold zToR zScale; norm_num
        have h1_le : (c4Z : ℝ) / (zScale : ℝ) ^ 2 ≤ ((c4Z : ℝ) / (zScale : ℝ) ^ 2) / (3
            * zToR dMinZ) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        have hrat : 2 * (((c4Z : ℝ) / (zScale : ℝ) ^ 2) / (3 * zToR dMinZ))
            = 2 * (c4Z : ℝ) / (3 * (dMinZ : ℝ) * (zScale : ℝ)) := by
          unfold zToR; field_simp [zScale_pos_real.ne',
            (show (dMinZ : ℝ) ≠ 0 by rw [certChecks.2.2.2.2.2.1]; norm_num)]
        linarith

private theorem sum_inv_sq_le_two (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  induction n with
  | zero => simp
  | succ n _ =>
      rcases n with _ | n
      · norm_num
      · have htele : ∀ m : ℕ, ∑ k ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / (k : ℝ) ^ 2
            ≤ 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
              rw [show Finset.Icc 2 (m + 1 + 1) = insert (m + 2) (Finset.Icc 2 (m + 1)) by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp)]
              have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
              have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
              have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2
                  ≤ 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
                have hdiff : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)
                    = 1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
                  have hsub : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
                  field_simp [hm1.ne', hm2.ne']; linarith
                rw [hdiff]; refine one_div_le_one_div_of_le (mul_pos hm1 hm2) ?_
                have : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
                nlinarith
              linarith
        rw [show Finset.Icc 1 (n + 1 + 1) = insert 1 (Finset.Icc 2 (n + 1 + 1)) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
        have hpos : (0 : ℝ) < 1 / ((n + 1 + 1 : ℕ) : ℝ) := by positivity
        rw [h1]; linarith [htele (n + 1)]

theorem prob_bl_pos_det [DecidableEq H] (dep : Deployment H R) (x : Option (Fin R))
    (s : ℕ → Time) (hstep : ∀ {i j : ℕ}, i ≤ j → ((j - i : ℕ) : ℝ) * zToR dMinZ ≤ s j - s i)
    (b : ℕ) :
    let h := PathSample.devHost dep x
    unifiedMeasure {p : UnifiedSpace H R |
        0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
          (fifoMax (fun i => s i + PathSample.devCbJitter (extractHyper p.1)
            (extractDyn p.2) dep x i (s i)) b)}
      ≤ ENNReal.ofReal (zToR elBlZ) := by
  intro h
  set J : ℕ → UnifiedSpace H R → ℝ := fun i p =>
    PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x i (s i)
  set F : UnifiedSpace H R → Time := fun p => fifoMax (fun i => s i + J i p) b
  have hs_le_F : ∀ p, s b ≤ F p := fun p => by
    have h0 : 0 ≤ J b p := PathSample.devCbJitter_nonneg ..
    have hle : s b + J b p ≤ F p := (fifoMax_le_iff (f := fun i => s i + J i p)).mp le_rfl b le_rfl
    linarith
  have hsub : {p : UnifiedSpace H R | 0
    < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (F p)}
      ⊆ {p | 0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (s b)}
        ∪ {p | 0 < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (F p)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (s b)} := by
    intro p hp
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
    have hXm : Monotone X := by unfold X PathSample.hostPaused; exact switchedCox_monotone ..
    have hXt : Tame X := by unfold X PathSample.hostPaused; exact switchedCox_tame ..
    have hle0 : backlog X (F p) ≤ 0 := (isBacklog_backlog hXt hXm (F p)).2 fun _ ⟨u, huF,
        huEq⟩ => by
      rw [huEq]; rcases le_total u (s b) with hus | hsu
      · have := (isBacklog_backlog hXt hXm (s b)).1 ⟨u, hus, rfl⟩
        linarith [hs_le_F p, hnot.1, hnot.2]
      · have := hXm hsu; linarith [hnot.2]
    exact not_lt_of_ge hle0 hp
  have h1 := prob_hostPaused_backlog_pos_det dep h (s b)
  have h2 : unifiedMeasure {p : UnifiedSpace H R |
        0 < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (F p)
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (s b)}
      ≤ ENNReal.ofReal (zToR elArrZ) := by
    have hm_J : ∀ i, Measurable (J i) := fun i => measurable_devCbJitter_det dep x i (s i)
    have hm_F : Measurable F := by
      have hstep_fm : ∀ (f : ℕ → ℝ) (n : ℕ), fifoMax f (n + 1) = max (fifoMax f n) (f (n + 1)) :=
        fun f n =>
        le_antisymm (fifoMax_le_iff.mpr fun i hi => by
            rcases Nat.eq_or_lt_of_le hi with rfl | hlt
            · exact le_max_right _ _
            · exact le_trans (fifoMax_le_iff.mp le_rfl i (Nat.lt_succ_iff.mp hlt))
                (le_max_left _ _))
          (max_le (fifoMax_le_iff.mpr fun i hi => fifoMax_le_iff.mp le_rfl i (Nat.le_succ_of_le hi))
            (fifoMax_le_iff.mp le_rfl (n + 1) le_rfl))
      suffices ∀ n, Measurable fun p : UnifiedSpace H R => fifoMax (fun i => s i
        + J i p) n from this b
      intro n; induction n with
      | zero =>
          have h0 : (fun p : UnifiedSpace H R => fifoMax (fun i => s i + J i p) 0)
              = fun p => s 0 + J 0 p := funext fun p => by simp [fifoMax]
          rw [h0]; exact measurable_const.add (hm_J 0)
      | succ n ih =>
          have hs : (fun p : UnifiedSpace H R => fifoMax (fun i => s i + J i p) (n + 1))
              = fun p => max (fifoMax (fun i => s i + J i p) n) (s (n + 1) + J (n + 1) p) :=
            funext fun p => hstep_fm _ n
          rw [hs]; exact ih.max (measurable_const.add (hm_J (n + 1)))
    have hm_hp : @Measurable (UnifiedSpace H R) (Time → ℝ) _ MeasurableSpace.pi
        (fun p => lp_hostPausedRawM (extractPaths p) h) :=
      measurable_pi_iff.mpr fun u => (lp_measurable_hostPausedRawM h u).comp measurable_extract
    have hm_evF : Measurable fun p : UnifiedSpace H R =>
      valueAfter (lp_hostPausedRawM (extractPaths p) h) (F p) :=
      lp_measurable_valueAfter_of hm_hp hm_F
    have hm_evS : Measurable fun p : UnifiedSpace H R =>
      valueAfter (lp_hostPausedRawM (extractPaths p) h) (s b) :=
      lp_measurable_valueAfter_of hm_hp measurable_const
    have hae_ev : ({p : UnifiedSpace H R |
          0 < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (F p)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (s b)} : Set _)
        =ᵐ[unifiedMeasure]
        {p : UnifiedSpace H R | 0 < valueAfter (lp_hostPausedRawM (extractPaths p) h) (F p)
            - valueAfter (lp_hostPausedRawM (extractPaths p) h) (s b)} :=
      (hostPaused_ae_eq_raw h).mono fun p hp => by
        change (0 < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (F p)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (s b)) ↔
          (0 < valueAfter (lp_hostPausedRawM (extractPaths p) h) (F p)
            - valueAfter (lp_hostPausedRawM (extractPaths p) h) (s b))
        have hfn : lp_hostPausedRawM (extractPaths p) h
          = hostPausedRaw (extractHyper p.1) (extractDyn p.2) h :=
          funext fun u => hostPausedRawM_extract p h u
        rw [hp, hfn, valueAfter_eq (lp_hostPausedRaw_rightContinuous p h _),
          valueAfter_eq (lp_hostPausedRaw_rightContinuous p h _)]
    rw [measure_congr hae_ev]
    set P := isHPInnerH (R := R) h; set Q := isHPInnerD (R := R) h
    have hmeas_arr : MeasurableSet {p : UnifiedSpace H R |
        0 < valueAfter (lp_hostPausedRawM (extractPaths p) h) (F p)
          - valueAfter (lp_hostPausedRawM (extractPaths p) h) (s b)} :=
      measurableSet_lt measurable_const (hm_evF.sub hm_evS)
    rw [measure_unified_split P Q hmeas_arr]
    have hF_const : ∀ u (y₁ y₂ : HyperSub H R P false × DynSub H R Q false),
        F (mergeUnified P Q (u, y₁)) = F (mergeUnified P Q (u, y₂)) := fun u y₁ y₂ => by
      have hJ_eq : ∀ i, J i (mergeUnified P Q (u, y₁)) = J i (mergeUnified P Q (u, y₂)) :=
          fun i => by
        dsimp only [J]
        unfold PathSample.devCbJitter PathSample.hostRegime PathSample.hostSwRate PathSample.xiOs
          PathSample.devGP
        rw [show PathSample.devHost dep x = h from rfl]
        have hH : ∀ c : HyperCoord H R, P c = true →
            (mergeUnified P Q (u, y₁)).1 c = (mergeUnified P Q (u, y₂)).1 c := fun c hc => by
          simp [mergeUnified, mergePi, hc]
        have hD : ∀ c : DynCoord H R, Q c = true →
            (mergeUnified P Q (u, y₁)).2 c = (mergeUnified P Q (u, y₂)).2 c := fun c hc => by
          simp [mergeUnified, mergePi, hc]
        simp only [extractHyper, extractDyn, extractHyperCoord, extractDynCoord, id_eq]
        rw [hH (.swHostCells h) rfl, hH (.swHostRateG h) rfl, hH (.xiHostOs h) rfl,
          hH (.devModTimeG x 0) rfl, hH (.devModGP x 0) rfl, hD (.devCbExp x i) rfl]
        set m1 := regimeIdx (pausedPath ((mergeUnified P Q (u, y₂)).1 (.swHostCells h)))
          (PathSample.logNorm (Real.log (1 / 300)) 1 ((mergeUnified P Q (u,
            y₂)).1 (.swHostRateG h))) (s i)
        rw [hH (.devRegimeParam x 0 m1) rfl, hH (.devRegimeParam x 1 m1) rfl]
      dsimp only [F]; unfold fifoMax
      exact Finset.sup'_congr _ rfl fun i _ => by rw [hJ_eq i]
    have hslice : ∀ u : HyperSub H R P true × DynSub H R Q true,
        unifiedSubMeasure P Q false {y |
          0 < valueAfter (lp_hostPausedRawM (extractPaths (mergeUnified P Q (u, y))) h)
                (F (mergeUnified P Q (u, y)))
            - valueAfter (lp_hostPausedRawM (extractPaths (mergeUnified P Q (u, y))) h) (s b)}
        ≤ ∫⁻ y, ENNReal.ofReal ((F (mergeUnified P Q (u, y)) - s b) * (zToR facZ / 4) * 584
            * Real.exp (-7 + 16 / 100 + (9 / 10) * (u.1 ⟨.xiHostOs h, rfl⟩ : ℝ)))
          ∂unifiedSubMeasure P Q false := fun u => by
      have hne_y : Nonempty (HyperSub H R P false × DynSub H R Q false) :=
        ⟨(fun c => by cases hc : c.1 <;> first | exact (0 : ℝ) | exact (fun _ => 0),
          fun c => by cases hc : c.1 <;> first | exact (0 : ℝ) | exact (fun _ => 0))⟩
      obtain ⟨y0⟩ := hne_y
      set f0 := F (mergeUnified P Q (u, y0))
      have hset_eq : {y : HyperSub H R P false × DynSub H R Q false |
            0 < valueAfter (lp_hostPausedRawM (extractPaths (mergeUnified P Q (u, y))) h)
                  (F (mergeUnified P Q (u, y)))
              - valueAfter (lp_hostPausedRawM (extractPaths (mergeUnified P Q (u, y))) h) (s b)}
          = {y | 0 < hostPausedRaw (extractHyper (mergeUnified P Q (u, y)).1)
                (extractDyn (mergeUnified P Q (u, y)).2) h f0
              - hostPausedRaw (extractHyper (mergeUnified P Q (u, y)).1)
                (extractDyn (mergeUnified P Q (u, y)).2) h (s b)} := by
        ext y; simp only [Set.mem_ofPred_eq]
        have hfn : lp_hostPausedRawM (extractPaths (mergeUnified P Q (u, y))) h
            = hostPausedRaw (extractHyper (mergeUnified P Q (u, y)).1)
                (extractDyn (mergeUnified P Q (u, y)).2) h :=
                  funext fun v => hostPausedRawM_extract _ h v
        rw [hF_const u y y0, hfn, valueAfter_eq (lp_hostPausedRaw_rightContinuous _ h _),
          valueAfter_eq (lp_hostPausedRaw_rightContinuous _ h _)]
      have hconst_int : ∫⁻ y, ENNReal.ofReal ((F (mergeUnified P Q (u, y)) - s b) * (zToR facZ / 4)
        * 584
            * Real.exp (-7 + 16 / 100 + (9 / 10) * (u.1 ⟨.xiHostOs h, rfl⟩ : ℝ)))
          ∂unifiedSubMeasure P Q false
          = ENNReal.ofReal ((f0 - s b) * (zToR facZ / 4) * 584
            * Real.exp (-7 + 16 / 100 + (9 / 10) * (u.1 ⟨.xiHostOs h, rfl⟩ : ℝ))) := by
        simp_rw [fun y => hF_const u y y0]; rw [lintegral_const, measure_univ, mul_one]
      rw [hset_eq, hconst_int]; exact (hostPaused_inner_bounds h u (hs_le_F _)).2
    have hm_xi : Measurable fun p : UnifiedSpace H R => PathSample.xiOs (extractHyper p.1) h := by
      have heq : (fun p : UnifiedSpace H R => PathSample.xiOs (extractHyper p.1) h)
          = fun p => (p.1 (.xiHostOs h) : ℝ) := funext fun p => by
        simp only [PathSample.xiOs, extractHyper, extractHyperCoord, id_eq]
      rw [heq]; exact (measurable_pi_apply (HyperCoord.xiHostOs h)).comp measurable_fst
    have hback : ∫⁻ u, ∫⁻ y, ENNReal.ofReal ((F (mergeUnified P Q (u, y)) - s b) * (zToR facZ / 4)
      * 584
            * Real.exp (-7 + 16 / 100 + (9 / 10) * (u.1 ⟨.xiHostOs h, rfl⟩ : ℝ)))
          ∂unifiedSubMeasure P Q false ∂unifiedSubMeasure P Q true
        = ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((F p - s b) * (zToR facZ / 4) * 584
            * Real.exp (-7 + 16 / 100 + (9 / 10) * PathSample.xiOs (extractHyper p.1) h))
          ∂unifiedMeasure := by
      have hm_g : Measurable fun p : UnifiedSpace H R =>
          ENNReal.ofReal ((F p - s b) * (zToR facZ / 4) * 584
            * Real.exp (-7 + 16 / 100 + (9 / 10) * PathSample.xiOs (extractHyper p.1) h)) :=
        ENNReal.measurable_ofReal.comp (((((hm_F.sub measurable_const).mul measurable_const).mul
          measurable_const).mul (Real.continuous_exp.measurable.comp (measurable_const.add
          (measurable_const.mul hm_xi)))))
      rw [lintegral_unified_split P Q hm_g]
      refine lintegral_congr fun u => lintegral_congr fun y => ?_
      have hxi : PathSample.xiOs (extractHyper (mergeUnified P Q (u, y)).1) h
          = u.1 ⟨.xiHostOs h, rfl⟩ := by
        simp [PathSample.xiOs, extractHyper, extractHyperCoord, mergeUnified, mergePi, P,
          isHPInnerH]
      rw [hxi]
    have hdMin_pos : 0 < zToR dMinZ := by rw [certChecks.2.2.2.2.2.1]; unfold zToR zScale; norm_num
    have hF_le : ∀ p : UnifiedSpace H R, F p - s b ≤ J b p + ∑ k ∈ Finset.Icc 1 b,
          (4 / 27 : ℝ) * (J (b - k) p) ^ 3 / ((k : ℝ) * zToR dMinZ) ^ 2 := fun p => by
      have hle_sum : F p - s b ≤ J b p + ∑ k ∈ Finset.Icc 1 b,
          max 0 (J (b - k) p - (k : ℝ) * zToR dMinZ) := by
        rw [sub_le_iff_le_add', fifoMax_le_iff]
        intro i hib
        rcases eq_or_lt_of_le hib with rfl | hlt
        · linarith [Finset.sum_nonneg (s := Finset.Icc 1 i) (f :=
            fun k => max 0 (J (i - k) p - (k : ℝ) * zToR dMinZ))
            fun _ _ => le_max_left _ _]
        · have hbk : b - (b - i) = i := by omega
          have hterm : max 0 (J i p - ((b - i : ℕ) : ℝ) * zToR dMinZ)
              ≤ ∑ j ∈ Finset.Icc 1 b, max 0 (J (b - j) p - (j : ℝ) * zToR dMinZ) := by
            have hmem : b - i ∈ Finset.Icc 1 b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have := Finset.single_le_sum (f := fun j => max 0 (J (b - j) p - (j : ℝ) * zToR dMinZ))
              (fun _ _ => le_max_left _ _) hmem
            rwa [hbk] at this
          have hJ0 : 0 ≤ J b p := PathSample.devCbJitter_nonneg ..
          linarith [hstep hib, le_max_right (0 : ℝ) (J i p - ((b - i : ℕ) : ℝ) * zToR dMinZ)]
      refine hle_sum.trans (add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_))
      have hk1 : (0 : ℝ) < (k : ℝ) * zToR dMinZ :=
        mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hk).1) hdMin_pos
      have hJa : 0 ≤ J (b - k) p := PathSample.devCbJitter_nonneg ..
      refine max_le (by positivity) ?_; rw [le_div_iff₀ (sq_pos_of_pos hk1)]
      nlinarith [sq_nonneg (2 * J (b - k) p - 3 * ((k : ℝ) * zToR dMinZ))]
    have hpow_int : ∀ (i m : ℕ) (fV : ℤ → ℤ), (∀ v, 0 ≤ fV v) →
        (∀ v : ℤ, zScale ≤ v → v ≤ eHiZ → (zToR v) ^ m ≤ zToR (fV v)) →
        ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((J i p) ^ m
            * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h)) ∂unifiedMeasure
        ≤ ENNReal.ofReal ((1 / 10000 : ℝ) ^ m * (m.factorial : ℝ)
            * Real.exp (2 / 25 * (m : ℝ) ^ 2 + (9 / 10 + (m : ℝ) / 2) ^ 2 / 2)
            * zToR (evalVolZ fV)) := fun i m fV hfV_nn hfV_bd => by
      set Pm := isCbMomH (H := H) x; set Qm := isCbDetD (H := H) x i
      have hm_f : Measurable fun p : UnifiedSpace H R =>
          ENNReal.ofReal ((J i p) ^ m
            * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h)) :=
        ENNReal.measurable_ofReal.comp
          (((hm_J i).pow_const m).mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul hm_xi)))
      rw [lintegral_unified_split Pm Qm hm_f]
      have hlaw_xi : HasLaw (fun u : HyperSub H R Pm true × DynSub H R Qm true =>
          (u.1 ⟨.xiHostOs h, by simp [Pm,
            isCbMomH]⟩ : ℝ)) (gaussianReal 0 1) (unifiedSubMeasure Pm Qm true) :=
        hasLaw_hyperSub_eval (.xiHostOs h) (by simp [Pm, isCbMomH])
      have hev_nn : 0 ≤ zToR (evalVolZ fV) := div_nonneg (by
        have h0 : 0 ≤ evalVolZ fV := by
          unfold evalVolZ; have := hfV_nn zScale; have := zAbelPos_nonneg
            (f := fun g => fV (zExpHi (zSigmoidHi (-(zScale / 2) + g / 2))))
            (cuts := cutsG1Z) (M := fV eHiZ) (fun _ => hfV_nn _) (hfV_nn _); omega
        exact_mod_cast h0) zScale_pos_real.le
      have hinner : ∀ u : HyperSub H R Pm true × DynSub H R Qm true,
          ∫⁻ y, ENNReal.ofReal ((J i (mergeUnified Pm Qm (u, y))) ^ m
              * Real.exp ((9 / 10 : ℝ)
                * PathSample.xiOs (extractHyper (mergeUnified Pm Qm (u, y)).1) h))
            ∂unifiedSubMeasure Pm Qm false
          ≤ ENNReal.ofReal ((1 / 10000 : ℝ) ^ m * (m.factorial : ℝ)
            * Real.exp (2 / 25 * (m : ℝ) ^ 2)
              * zToR (evalVolZ fV)
              * Real.exp ((9 / 10 + (m : ℝ) / 2)
                  * (u.1 ⟨.xiHostOs h, by simp [Pm, isCbMomH]⟩ : ℝ))) := fun u => by
        set xi := (u.1 ⟨.xiHostOs h, by simp [Pm, isCbMomH]⟩ : ℝ)
        have hpt : ∀ y, ENNReal.ofReal ((J i (mergeUnified Pm Qm (u, y))) ^ m
              * Real.exp ((9 / 10 : ℝ)
                * PathSample.xiOs (extractHyper (mergeUnified Pm Qm (u, y)).1) h))
            = ENNReal.ofReal (Real.exp ((9 / 10 : ℝ) * xi))
              * ENNReal.ofReal ((J i (mergeUnified Pm Qm (u, y))) ^ m) := fun y => by
          have hxi : PathSample.xiOs (extractHyper (mergeUnified Pm Qm (u, y)).1) h = xi := by
            simp [PathSample.xiOs, extractHyper, extractHyperCoord, mergeUnified, mergePi, Pm,
              isCbMomH, xi]
          rw [hxi, mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
        simp_rw [hpt]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine
          (mul_le_mul_of_nonneg_left (devCbJitter_pow_inner_det dep x i (s i) m hfV_nn hfV_bd u)
          zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1
        have hex : Real.exp ((9 / 10 : ℝ) * xi) * Real.exp ((m : ℝ) / 2 * xi + 2 / 25 * (m : ℝ) ^ 2)
            = Real.exp (2 / 25 * (m : ℝ) ^ 2) * Real.exp ((9 / 10 + (m : ℝ) / 2) * xi) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp ((9 / 10 : ℝ) * xi) * ((1 / 10000 : ℝ) ^ m * (m.factorial : ℝ)
              * Real.exp ((m : ℝ) / 2 * xi + 2 / 25 * (m : ℝ) ^ 2) * zToR (evalVolZ fV))
            = (1 / 10000 : ℝ) ^ m * (m.factorial : ℝ) * zToR (evalVolZ fV)
              * (Real.exp ((9 / 10 : ℝ) * xi)
                * Real.exp ((m : ℝ) / 2 * xi + 2 / 25 * (m : ℝ) ^ 2)) := by ring
          _ = _ := by rw [hex]; ring
      calc ∫⁻ u, _ ∂unifiedSubMeasure Pm Qm true
          ≤ ∫⁻ u, ENNReal.ofReal ((1 / 10000 : ℝ) ^ m * (m.factorial : ℝ)
            * Real.exp (2 / 25 * (m : ℝ) ^ 2)
              * zToR (evalVolZ fV)
              * Real.exp ((9 / 10 + (m : ℝ) / 2) * (u.1 ⟨.xiHostOs h, by simp [Pm, isCbMomH]⟩ : ℝ)))
            ∂unifiedSubMeasure Pm Qm true := lintegral_mono hinner
        _ = ∫⁻ xi, ENNReal.ofReal ((1 / 10000 : ℝ) ^ m * (m.factorial : ℝ)
          * Real.exp (2 / 25 * (m : ℝ) ^ 2)
              * zToR (evalVolZ fV) * Real.exp ((9 / 10 + (m : ℝ) / 2) * xi)) ∂gaussianReal 0 1 := by
            have hm_xi : Measurable fun xi : ℝ => ENNReal.ofReal ((1 / 10000 : ℝ) ^ m
              * (m.factorial : ℝ)
                * Real.exp (2 / 25 * (m : ℝ) ^ 2) * zToR (evalVolZ fV)
                * Real.exp ((9 / 10 + (m : ℝ) / 2) * xi)) :=
              ENNReal.measurable_ofReal.comp
                (measurable_const.mul (Real.continuous_exp.measurable.comp
                (measurable_const.mul measurable_id)))
            have hmap :=
              lintegral_map' (μ :=
              unifiedSubMeasure Pm Qm true) hm_xi.aemeasurable hlaw_xi.aemeasurable
            rw [hlaw_xi.map_eq] at hmap; exact hmap.symm
        _ = ENNReal.ofReal ((1 / 10000 : ℝ) ^ m * (m.factorial : ℝ)
              * Real.exp (2 / 25 * (m : ℝ) ^ 2 + (9 / 10 + (m : ℝ) / 2) ^ 2 / 2)
              * zToR (evalVolZ fV)) := by
            set C : ℝ := (1 / 10000 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (2 / 25 * (m : ℝ) ^ 2)
              * zToR (evalVolZ fV)
            have hC0 : 0 ≤ C := by positivity
            have hsp : (fun xi : ℝ => ENNReal.ofReal (C * Real.exp ((9 / 10 + (m : ℝ) / 2) * xi)))
                = fun xi => ENNReal.ofReal C
                  * ENNReal.ofReal (Real.exp ((9 / 10 + (m : ℝ) / 2) * xi)) :=
              funext fun xi => ENNReal.ofReal_mul hC0
            have hint : Integrable (fun xi : ℝ => Real.exp ((9 / 10 + (m : ℝ) / 2)
                * xi)) (gaussianReal 0 1) := by
              refine
                ⟨(Real.continuous_exp.comp
                (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
              rw [HasFiniteIntegral]
              have hne : (fun z => ‖Real.exp ((9 / 10 + (m : ℝ) / 2) * z)‖ₑ)
                  = fun z => ENNReal.ofReal ((PathSample.logNorm 0 (9 / 10 + (m : ℝ) / 2) z) ^ 1) :=
                funext fun z => by rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]; simp
                  [PathSample.logNorm]
              rw [hne]; exact logNorm_lintegral_pow_lt_top 0 (9 / 10 + (m : ℝ) / 2) 1
            rw [hsp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
              integral_exp_mul_gaussianReal (9 / 10 + (m : ℝ) / 2), ← ENNReal.ofReal_mul hC0]
            congr 1; dsimp only [C]
            have hex : Real.exp (2 / 25 * (m : ℝ) ^ 2) * Real.exp ((9 / 10 + (m : ℝ) / 2) ^ 2 / 2)
                = Real.exp (2 / 25 * (m : ℝ) ^ 2 + (9 / 10 + (m : ℝ) / 2) ^ 2 / 2) :=
                  (Real.exp_add _ _).symm
            calc (1 / 10000 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (2 / 25 * (m : ℝ) ^ 2)
              * zToR (evalVolZ fV)
                  * Real.exp ((9 / 10 + (m : ℝ) / 2) ^ 2 / 2)
                = (1 / 10000 : ℝ) ^ m * (m.factorial : ℝ)
                  * (Real.exp (2 / 25 * (m : ℝ) ^ 2) * Real.exp ((9 / 10 + (m : ℝ) / 2) ^ 2 / 2))
                  * zToR (evalVolZ fV) := by ring
              _ = _ := by rw [hex]
    have hev1_eq : evalVolZ (fun v => max 0 v) = evalVolZ id := by decide +kernel
    have hev3_eq : evalVolZ (fun v => max 0 (zMulHi (zMulHi v v) v))
        = evalVolZ (fun v => zMulHi (zMulHi v v) v) := by decide +kernel
    have hpow1 := hpow_int b 1 (fun v => max 0 v) (fun _ => le_max_left _ _)
      (fun v hv _ => by rw [pow_one, max_eq_right (zScale_pos_int.le.trans hv)])
    rw [hev1_eq] at hpow1; simp only [Nat.cast_one] at hpow1
    have hpow3 : ∀ k ∈ Finset.Icc 1 b,
        ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((J (b - k) p) ^ 3
            * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h)) ∂unifiedMeasure
        ≤ ENNReal.ofReal ((1 / 10000 : ℝ) ^ 3 * (Nat.factorial 3 : ℝ)
            * Real.exp (2 / 25 * (3 : ℝ) ^ 2 + (9 / 10 + (3 : ℝ) / 2) ^ 2 / 2)
            * zToR (evalVolZ fun v => zMulHi (zMulHi v v) v)) := fun k _ => by
      have h3 :=
        hpow_int (b - k) 3 (fun v => max 0 (zMulHi (zMulHi v v) v)) (fun _ => le_max_left _ _)
        (fun v hv _ => by
          have hv0 : 0 ≤ zToR v :=
            div_nonneg (by exact_mod_cast (zScale_pos_int.le.trans hv)) zScale_pos_real.le
          have h3' : (zToR v) ^ 3 ≤ zToR (zMulHi (zMulHi v v) v) :=
            calc (zToR v) ^ 3 = (zToR v * zToR v) * zToR v := by ring
              _ ≤ zToR (zMulHi v v) * zToR v := mul_le_mul_of_nonneg_right (zMulHi_ge v v) hv0
              _ ≤ zToR (zMulHi (zMulHi v v) v) := zMulHi_ge _ _
          have h3nn : 0 ≤ zMulHi (zMulHi v v) v := by
            by_contra hlt; push Not at hlt; unfold zToR at hv0 h3'
            linarith [pow_nonneg hv0 3,
              div_neg_of_neg_of_pos (by exact_mod_cast hlt : (zMulHi (zMulHi v v) v : ℝ)
                < 0) zScale_pos_real]
          rwa [max_eq_right h3nn])
      rwa [hev3_eq] at h3
    set Cpre : ℝ := (zToR facZ / 4) * 584 * Real.exp (-7 + 16 / 100)
    have hCpre0 : 0 ≤ Cpre :=
      mul_nonneg (mul_nonneg (div_nonneg facZ_nonneg_real (by norm_num)) (by norm_num))
      (Real.exp_pos _).le
    have hpt_comb : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal ((F p - s b) * (zToR facZ / 4) * 584
            * Real.exp (-7 + 16 / 100 + (9 / 10) * PathSample.xiOs (extractHyper p.1) h))
        ≤ ENNReal.ofReal Cpre * ENNReal.ofReal ((J b p) ^ 1
              * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h))
          + ∑ k ∈ Finset.Icc 1 b,
              ENNReal.ofReal (Cpre * ((4 / 27 : ℝ) / ((k : ℝ) * zToR dMinZ) ^ 2))
                * ENNReal.ofReal ((J (b - k) p) ^ 3
                    * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h)) := fun p => by
      have hex : Real.exp (-7 + 16 / 100 + (9 / 10) * PathSample.xiOs (extractHyper p.1) h)
          = Real.exp (-7 + 16 / 100) * Real.exp ((9 / 10) * PathSample.xiOs (extractHyper p.1) h) :=
        Real.exp_add _ _
      have hrhs : ENNReal.ofReal Cpre * ENNReal.ofReal ((J b p) ^ 1
              * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h))
          + ∑ k ∈ Finset.Icc 1 b,
              ENNReal.ofReal (Cpre * ((4 / 27 : ℝ) / ((k : ℝ) * zToR dMinZ) ^ 2))
                * ENNReal.ofReal ((J (b - k) p) ^ 3
                    * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h))
          = ENNReal.ofReal ((J b p + ∑ k ∈ Finset.Icc 1 b,
              (4 / 27 : ℝ) * (J (b - k) p) ^ 3 / ((k : ℝ) * zToR dMinZ) ^ 2)
              * Cpre * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h)) := by
        have h1' : ∀ k ∈ Finset.Icc 1 b,
            ENNReal.ofReal (Cpre * ((4 / 27 : ℝ) / ((k : ℝ) * zToR dMinZ) ^ 2))
              * ENNReal.ofReal ((J (b - k) p) ^ 3
                  * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h))
            = ENNReal.ofReal (((4 / 27 : ℝ) * (J (b - k) p) ^ 3 / ((k : ℝ) * zToR dMinZ) ^ 2)
                * Cpre * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h)) :=
                    fun k _ => by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        rw [Finset.sum_congr rfl h1', ← ENNReal.ofReal_sum_of_nonneg fun k _ => by
            have := PathSample.devCbJitter_nonneg (extractHyper p.1) (extractDyn p.2) dep x (b
              - k) (s (b - k))
            positivity,
          ← ENNReal.ofReal_mul hCpre0, ← ENNReal.ofReal_add
            (by
              have := PathSample.devCbJitter_nonneg (extractHyper p.1) (extractDyn p.2)
                dep x b (s b)
              positivity)
            (Finset.sum_nonneg fun k _ => by
              have := PathSample.devCbJitter_nonneg (extractHyper p.1) (extractDyn p.2) dep x (b
                - k) (s (b - k))
              positivity)]
        congr 1; rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]; ring
      rw [hrhs]; refine ENNReal.ofReal_le_ofReal ?_; rw [hex]
      have hmul := mul_le_mul_of_nonneg_right (hF_le p)
        (mul_nonneg hCpre0 (Real.exp_pos ((9 / 10) * PathSample.xiOs (extractHyper p.1) h)).le)
      have hL : (F p - s b) * (zToR facZ / 4) * 584
            * (Real.exp (-7 + 16 / 100)
              * Real.exp ((9 / 10) * PathSample.xiOs (extractHyper p.1) h))
          = (F p - s b) * (Cpre * Real.exp ((9 / 10) * PathSample.xiOs (extractHyper p.1) h)) := by
        dsimp only [Cpre]; ring
      rw [hL]; exact hmul.trans_eq (by ring)
    have hm_t0 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal Cpre * ENNReal.ofReal ((J b p) ^ 1
          * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h)) :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp (((hm_J b).pow_const 1).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hm_xi))))
    have hm_tk : ∀ k ∈ Finset.Icc 1 b, Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (Cpre * ((4 / 27 : ℝ) / ((k : ℝ) * zToR dMinZ) ^ 2))
          * ENNReal.ofReal ((J (b - k) p) ^ 3
              * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h)) := fun k _ =>
      measurable_const.mul (ENNReal.measurable_ofReal.comp (((hm_J (b - k)).pow_const 3).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hm_xi))))
    have hfac4 : zToR facZ / 4 ≤ zToR ((facZ + 3) / 4) := by
      have : facZ ≤ 4 * ((facZ + 3) / 4) := by omega
      have : (facZ : ℝ) ≤ 4 * (((facZ + 3) / 4 : ℤ) : ℝ) := by exact_mod_cast this
      unfold zToR; rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith) zScale_pos_real.le
    have hfac4_nn : 0 ≤ zToR ((facZ + 3) / 4) :=
      div_nonneg (by
        exact_mod_cast (by have := facZ_pos; omega : (0 : ℤ) ≤ (facZ + 3) / 4))
        zScale_pos_real.le
    set ev1 : ℤ := evalVolZ id; set ev3 : ℤ := evalVolZ fun v => zMulHi (zMulHi v v) v
    have hev1_pos : 0 ≤ ev1 := by decide +kernel
    have hev3_pos : 0 ≤ ev3 := by decide +kernel
    have ht0_le : ENNReal.ofReal Cpre * ENNReal.ofReal ((1 / 10000 : ℝ) ^ 1 * (Nat.factorial 1 : ℝ)
            * Real.exp (2 / 25 * (1 : ℝ) ^ 2 + (9 / 10 + (1 : ℝ) / 2) ^ 2 / 2) * zToR ev1)
        ≤ ENNReal.ofReal (zToR (zMulHi ((facZ + 3) / 4)
            (zMulHi (584 * (zScale / 10000)) (zMulHi ev1 (zExpNegHi (578
                * (zScale / 100))))))) := by
      rw [← ENNReal.ofReal_mul hCpre0]; refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (-578 / 100) ≤ zToR (zExpNegHi (578 * (zScale / 100))) := by
        have h1' := zExpNegHi_ge (u := 578 * (zScale / 100)) (by decide)
        rwa [show -zToR (578 * (zScale / 100)) = -578 / 100 by unfold zToR zScale; norm_num] at h1'
      have hev1_nn : 0 ≤ zToR ev1 := div_nonneg (by exact_mod_cast hev1_pos) zScale_pos_real.le
      have h584 : (584 / 10000 : ℝ) = zToR (584
        * (zScale / 10000)) := by unfold zToR zScale; norm_num
      have hex_eq : Real.exp (-7 + 16 / 100) * Real.exp (2 / 25 * (1 : ℝ) ^ 2
        + (9 / 10 + (1 : ℝ) / 2) ^ 2 / 2)
          = Real.exp (-578 / 100) := by rw [← Real.exp_add]; congr 1; norm_num
      have hlhs : Cpre * ((1 / 10000 : ℝ) ^ 1 * (Nat.factorial 1 : ℝ)
            * Real.exp (2 / 25 * (1 : ℝ) ^ 2 + (9 / 10 + (1 : ℝ) / 2) ^ 2 / 2) * zToR ev1)
          = (zToR facZ / 4) * ((584 / 10000 : ℝ) * (zToR ev1 * Real.exp (-578 / 100))) := by
        dsimp only [Cpre]; rw [show (Nat.factorial 1 : ℝ) = 1 by norm_num]
        calc (zToR facZ / 4) * 584 * Real.exp (-7 + 16 / 100)
              * ((1 / 10000 : ℝ) ^ 1 * 1
                * Real.exp (2 / 25 * (1 : ℝ) ^ 2 + (9 / 10 + (1 : ℝ) / 2) ^ 2 / 2) * zToR ev1)
            = (zToR facZ / 4) * ((584 / 10000 : ℝ) * (zToR ev1
              * (Real.exp (-7 + 16 / 100)
                * Real.exp (2 / 25 * (1 : ℝ) ^ 2 + (9 / 10 + (1 : ℝ) / 2) ^ 2 / 2)))) := by ring
          _ = _ := by rw [hex_eq]
      rw [hlhs, h584]
      have ha := (mul_le_mul_of_nonneg_left hexp hev1_nn).trans (zMulHi_ge _ _)
      have hb := (mul_le_mul_of_nonneg_left ha (by rw [← h584]; norm_num)).trans (zMulHi_ge _ _)
      exact (mul_le_mul hfac4 hb (by rw [← h584]; positivity) hfac4_nn).trans (zMulHi_ge _ _)
    have ht1_le : ∑ k ∈ Finset.Icc 1 b,
          ENNReal.ofReal (Cpre * ((4 / 27 : ℝ) / ((k : ℝ) * zToR dMinZ) ^ 2))
            * ENNReal.ofReal ((1 / 10000 : ℝ) ^ 3 * (Nat.factorial 3 : ℝ)
                * Real.exp (2 / 25 * (3 : ℝ) ^ 2 + (9 / 10 + (3 : ℝ) / 2) ^ 2 / 2) * zToR ev3)
        ≤ ENNReal.ofReal (zToR (zMulHi ((facZ + 3) / 4)
            (zMulHi (zDivHi (1039 * (zScale / 1000000)) (zMulLo (1000 * dMinZ) (1000 * dMinZ)))
              (zMulHi ev3 (zExpNegHi (324 * (zScale / 100))))))) := by
      have hev3_nn : 0 ≤ zToR ev3 := div_nonneg (by exact_mod_cast hev3_pos) zScale_pos_real.le
      have hterm : ∀ k ∈ Finset.Icc 1 b,
          ENNReal.ofReal (Cpre * ((4 / 27 : ℝ) / ((k : ℝ) * zToR dMinZ) ^ 2))
            * ENNReal.ofReal ((1 / 10000 : ℝ) ^ 3 * (Nat.factorial 3 : ℝ)
                * Real.exp (2 / 25 * (3 : ℝ) ^ 2 + (9 / 10 + (3 : ℝ) / 2) ^ 2 / 2) * zToR ev3)
          = ENNReal.ofReal (((1 : ℝ) / (k : ℝ) ^ 2) * (Cpre * (4 / 27 : ℝ) / (zToR dMinZ) ^ 2
              * ((1 / 10000 : ℝ) ^ 3 * 6
                  * Real.exp (2 / 25 * (3 : ℝ) ^ 2 + (9 / 10 + (3 : ℝ) / 2) ^ 2 / 2)
                      * zToR ev3))) := fun k _ => by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num]; ring
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
        ← Finset.sum_mul]
      refine ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right (sum_inv_sq_le_two b) (by positivity)).trans ?_)
      have hex_eq : Real.exp (-7 + 16 / 100) * Real.exp (2 / 25 * (3 : ℝ) ^ 2
        + (9 / 10 + (3 : ℝ) / 2) ^ 2 / 2)
          = Real.exp (-324 / 100) := by rw [← Real.exp_add]; congr 1; norm_num
      have hexp : Real.exp (-324 / 100) ≤ zToR (zExpNegHi (324 * (zScale / 100))) := by
        have h1' := zExpNegHi_ge (u := 324 * (zScale / 100)) (by decide)
        rwa [show -zToR (324 * (zScale / 100)) = -324 / 100 by unfold zToR zScale; norm_num] at h1'
      have hd1000_pos : 0 < zMulLo (1000 * dMinZ) (1000 * dMinZ) := by
        rw [certChecks.2.2.2.2.2.1]; decide +kernel
      have hd1000_le : zToR (zMulLo (1000 * dMinZ) (1000 * dMinZ)) ≤ (1000 * zToR dMinZ) ^ 2 := by
        have h1' := zMulLo_le (1000 * dMinZ) (1000 * dMinZ)
        rw [show zToR (1000 * dMinZ) = 1000 * zToR dMinZ by unfold zToR; push_cast; ring] at h1'
        linarith [sq (1000 * zToR dMinZ)]
      have hdiv_le : (9344 / 9 / 1000000 : ℝ) / (1000 * zToR dMinZ) ^ 2
          ≤ zToR (zDivHi (1039 * (zScale / 1000000)) (zMulLo (1000 * dMinZ) (1000 * dMinZ))) := by
        have hd_posR : 0 < zToR (zMulLo (1000 * dMinZ) (1000 * dMinZ)) :=
          div_pos (by exact_mod_cast hd1000_pos) zScale_pos_real
        calc (9344 / 9 / 1000000 : ℝ) / (1000 * zToR dMinZ) ^ 2
            ≤ zToR (1039 * (zScale / 1000000)) / (1000 * zToR dMinZ) ^ 2 :=
              div_le_div_of_nonneg_right (by unfold zToR zScale; norm_num) (sq_nonneg _)
          _ ≤ zToR (1039 * (zScale / 1000000)) / zToR (zMulLo (1000 * dMinZ) (1000 * dMinZ)) :=
              div_le_div_of_nonneg_left (by unfold zToR zScale; norm_num) hd_posR hd1000_le
          _ ≤ _ := zDivHi_ge _ hd1000_pos
      have hlhs : 2 * (Cpre * (4 / 27 : ℝ) / (zToR dMinZ) ^ 2
            * ((1 / 10000 : ℝ) ^ 3 * 6
              * Real.exp (2 / 25 * (3 : ℝ) ^ 2 + (9 / 10 + (3 : ℝ) / 2) ^ 2 / 2) * zToR ev3))
          = (zToR facZ / 4) * (((9344 / 9 / 1000000 : ℝ) / (1000 * zToR dMinZ) ^ 2)
              * (zToR ev3 * Real.exp (-324 / 100))) := by
        dsimp only [Cpre]
        calc 2 * ((zToR facZ / 4) * 584 * Real.exp (-7 + 16 / 100) * (4 / 27 : ℝ) / (zToR dMinZ) ^ 2
              * ((1 / 10000 : ℝ) ^ 3 * 6
                * Real.exp (2 / 25 * (3 : ℝ) ^ 2 + (9 / 10 + (3 : ℝ) / 2) ^ 2 / 2) * zToR ev3))
            = (zToR facZ / 4) * (((9344 / 9 / 1000000 : ℝ) / (1000 * zToR dMinZ) ^ 2)
              * (zToR ev3 * (Real.exp (-7 + 16 / 100)
                * Real.exp (2 / 25 * (3 : ℝ) ^ 2 + (9 / 10 + (3 : ℝ) / 2) ^ 2 / 2)))) := by
              field_simp [hdMin_pos.ne']; ring
          _ = _ := by rw [hex_eq]
      rw [hlhs]
      have ha := (mul_le_mul_of_nonneg_left hexp hev3_nn).trans (zMulHi_ge _ _)
      have hb :=
        (mul_le_mul hdiv_le ha (by positivity) (le_trans (by positivity) hdiv_le)).trans
        (zMulHi_ge _ _)
      exact (mul_le_mul hfac4 hb (by positivity) hfac4_nn).trans (zMulHi_ge _ _)
    calc ∫⁻ u, unifiedSubMeasure P Q false _ ∂unifiedSubMeasure P Q true
        ≤ ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((F p - s b) * (zToR facZ / 4) * 584
            * Real.exp (-7 + 16 / 100 + (9 / 10) * PathSample.xiOs (extractHyper p.1) h))
            ∂unifiedMeasure := (lintegral_mono hslice).trans_eq hback
      _ ≤ ∫⁻ p : UnifiedSpace H R, (ENNReal.ofReal Cpre * ENNReal.ofReal ((J b p) ^ 1
              * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h))
            + ∑ k ∈ Finset.Icc 1 b,
                ENNReal.ofReal (Cpre * ((4 / 27 : ℝ) / ((k : ℝ) * zToR dMinZ) ^ 2))
                  * ENNReal.ofReal ((J (b - k) p) ^ 3
                      * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h)))
            ∂unifiedMeasure := lintegral_mono hpt_comb
      _ = ENNReal.ofReal Cpre * ∫⁻ p, ENNReal.ofReal ((J b p) ^ 1
              * Real.exp ((9 / 10 : ℝ) * PathSample.xiOs (extractHyper p.1) h)) ∂unifiedMeasure
          + ∑ k ∈ Finset.Icc 1 b,
              ENNReal.ofReal (Cpre * ((4 / 27 : ℝ) / ((k : ℝ) * zToR dMinZ) ^ 2))
                * ∫⁻ p, ENNReal.ofReal ((J (b - k) p) ^ 3
                    * Real.exp ((9 / 10 : ℝ)
                        * PathSample.xiOs (extractHyper p.1) h)) ∂unifiedMeasure := by
          rw [lintegral_add_left hm_t0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lp_lintegral_finset_sum (Finset.Icc 1 b) hm_tk]
          congr 1
          refine Finset.sum_congr rfl fun k _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (zToR (zMulHi ((facZ + 3) / 4)
              (zMulHi (584 * (zScale / 10000)) (zMulHi ev1 (zExpNegHi (578 * (zScale / 100)))))))
          + ENNReal.ofReal (zToR (zMulHi ((facZ + 3) / 4)
              (zMulHi (zDivHi (1039 * (zScale / 1000000)) (zMulLo (1000 * dMinZ) (1000 * dMinZ)))
                (zMulHi ev3 (zExpNegHi (324 * (zScale / 100))))))) :=
          add_le_add ((mul_le_mul_of_nonneg_left hpow1 zero_le).trans ht0_le)
            ((Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (hpow3 k hk) zero_le).trans ht1_le)
      _ = ENNReal.ofReal (zToR elArrZ) := by
          have ht0_nn : 0 ≤ zToR (zMulHi ((facZ + 3) / 4)
              (zMulHi (584 * (zScale / 10000)) (zMulHi ev1 (zExpNegHi (578 * (zScale / 100)))))) :=
            div_nonneg (by exact_mod_cast (by decide +kernel :
              (0 : ℤ) ≤ zMulHi ((facZ + 3) / 4)
                (zMulHi (584 * (zScale / 10000)) (zMulHi ev1 (zExpNegHi (578
                  * (zScale / 100))))))) zScale_pos_real.le
          have ht1_nn : 0 ≤ zToR (zMulHi ((facZ + 3) / 4)
              (zMulHi (zDivHi (1039 * (zScale / 1000000)) (zMulLo (1000 * dMinZ) (1000 * dMinZ)))
                (zMulHi ev3 (zExpNegHi (324 * (zScale / 100)))))) :=
            div_nonneg (by exact_mod_cast (by decide +kernel :
              (0 : ℤ) ≤ zMulHi ((facZ + 3) / 4)
                (zMulHi (zDivHi (1039 * (zScale / 1000000)) (zMulLo (1000 * dMinZ) (1000 * dMinZ)))
                  (zMulHi ev3 (zExpNegHi (324 * (zScale / 100))))))) zScale_pos_real.le
          rw [← ENNReal.ofReal_add ht0_nn ht1_nn]
          congr 1; unfold elArrZ facZ zToR; dsimp only [ev1, ev3]; push_cast; ring
  have hel_nn : 0 ≤ zToR elZ :=
    div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ elZ)) zScale_pos_real.le
  have helA_nn : 0 ≤ zToR elArrZ :=
    div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ elArrZ)) zScale_pos_real.le
  calc unifiedMeasure {p | 0
    < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (F p)}
      ≤ unifiedMeasure {p | 0
        < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (s b)}
        + unifiedMeasure {p | 0 < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (F p)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (s b)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (zToR elZ) + ENNReal.ofReal (zToR elArrZ) := add_le_add h1 h2
    _ = ENNReal.ofReal (zToR elBlZ) := by
        rw [← ENNReal.ofReal_add hel_nn helA_nn]; congr 1; unfold elBlZ zToR; push_cast; ring

end DevCbJitterAndFifoBounds

end Unisono.Solutions.Adaptive.Unified
