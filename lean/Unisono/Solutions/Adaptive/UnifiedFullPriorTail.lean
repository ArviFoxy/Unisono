/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Unisono.Solutions.Adaptive.UnifiedRegimeIntegrals
public import Unisono.Solutions.Adaptive.UnifiedTransportLaws

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Processes (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero measurable_pausedPath hasLaw_pausedPath_sub)

variable {H : Type} {R : ℕ}

section KomatsuGaussianTails

/-- Elementary Komatsu upper bound on `P(Z > x)` for standard normal `Z ~ N(0, 1)` (all `x : ℝ`,
zero `erf`). -/
def komatsuTail (x : ℝ) : ℝ :=
  if 0 ≤ x then
    Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2 / 2)) / (x + Real.sqrt (x ^ 2 + 2))
  else
    1 - Real.sqrt (2 / Real.pi) * Real.exp (-((-x) ^ 2 / 2))
      / ((-x) + Real.sqrt ((-x) ^ 2 + 4))

/-- Elementary Komatsu upper bound on `P(Z ≤ x)` for `Z ~ N(0, 1)`. -/
def komatsuCdfHi (x : ℝ) : ℝ :=
  if 0 ≤ x then
    1 - Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2 / 2)) / (x + Real.sqrt (x ^ 2 + 4))
  else
    komatsuTail (-x)

private def komatsuAux (c x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2 / 2)) / (x + Real.sqrt (x ^ 2 + c))

private theorem komatsuAux_eq_two_mul_pdf {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    komatsuAux c x = 2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (x ^ 2 + c)) := by
  unfold komatsuAux gaussianPDFReal
  simp only [NNReal.coe_one, sub_zero, mul_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : x + Real.sqrt (x ^ 2 + c) ≠ 0 := by
    have : 0 < Real.sqrt (x ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hsq : Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h1 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [eq_mul_inv_iff_mul_eq₀ h1.ne', ← Real.sqrt_mul (by positivity)]
    have h2 : (2 / Real.pi) * (2 * Real.pi) = (2 : ℝ) ^ 2 := by field_simp [hpi.ne']
    rw [h2, Real.sqrt_sq zero_le_two]
  rw [hsq, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]; ring

private theorem komatsuAux_nonneg {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    0 ≤ komatsuAux c x := by
  unfold komatsuAux
  have hden : 0 < x + Real.sqrt (x ^ 2 + c) := by
    have : 0 < Real.sqrt (x ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    linarith
  positivity

private theorem komatsuAux_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (komatsuAux c) atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun x : ℝ => Real.sqrt (2 / Real.pi) * Real.exp (-x)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (komatsuAux_nonneg hc (by linarith))]
    unfold komatsuAux
    have hden : 1 ≤ x + Real.sqrt (x ^ 2 + c) := by
      have : 0 ≤ Real.sqrt (x ^ 2 + c) := Real.sqrt_nonneg _
      linarith
    have hexp : Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2 / 2)) / (x + Real.sqrt (x ^ 2 + c))
        ≤ Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2 / 2)) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ = Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2 / 2)) := div_one _
      _ ≤ Real.sqrt (2 / Real.pi) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.sqrt (2 / Real.pi)))

private theorem hasDerivAt_komatsuAux {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    HasDerivAt (komatsuAux c)
      (-2 * gaussianPDFReal 0 1 x * (x * (x + Real.sqrt (x ^ 2 + c))
          + (1 + x / Real.sqrt (x ^ 2 + c)))
        / (x + Real.sqrt (x ^ 2 + c)) ^ 2) x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad_pos : 0 < x ^ 2 + c := by positivity
  have hsq_pos : 0 < Real.sqrt (x ^ 2 + c) := Real.sqrt_pos.mpr hrad_pos
  have hden_pos : 0 < x + Real.sqrt (x ^ 2 + c) := by linarith
  have hnum : HasDerivAt (fun t => Real.sqrt (2 / Real.pi) * Real.exp (-(t ^ 2 / 2)))
      (Real.sqrt (2 / Real.pi) * (Real.exp (-(x ^ 2 / 2)) * (-x))) x := by
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
      have h2 := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert h2 using 1; ring
    exact (h1.exp).const_mul (Real.sqrt (2 / Real.pi))
  have hden : HasDerivAt (fun t => t + Real.sqrt (t ^ 2 + c))
      (1 + x / Real.sqrt (x ^ 2 + c)) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * x) x := by
      convert (hasDerivAt_pow 2 x).add_const c using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + c))
        (2 * x / (2 * Real.sqrt (x ^ 2 + c))) x := h1.sqrt hrad_pos.ne'
    have h3 : 2 * x / (2 * Real.sqrt (x ^ 2 + c)) = x / Real.sqrt (x ^ 2 + c) := by
      field_simp [hsq_pos.ne']
    rw [h3] at h2
    exact (hasDerivAt_id x).add h2
  have hq := hnum.div hden hden_pos.ne'
  have h2pdf : Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2 / 2)) = 2 * gaussianPDFReal 0 1 x := by
    have h := komatsuAux_eq_two_mul_pdf hc hx
    unfold komatsuAux at h
    exact (div_left_inj₀ hden_pos.ne').mp h
  have hfun : komatsuAux c = (fun t => Real.sqrt (2 / Real.pi) * Real.exp (-(t ^ 2 / 2)))
      / fun t => t + Real.sqrt (t ^ 2 + c) := rfl
  rw [hfun]
  convert hq using 1
  have h1 : Real.sqrt (2 / Real.pi) * (Real.exp (-(x ^ 2 / 2)) * -x)
      = -(2 * gaussianPDFReal 0 1 x * x) := by rw [← h2pdf]; ring
  rw [h1, h2pdf]; ring

private theorem komatsuAux_deriv_add_pdf_le_zero {x : ℝ} (hx : 0 ≤ x) :
    (-2 * gaussianPDFReal 0 1 x * (x * (x + Real.sqrt (x ^ 2 + 2))
        + (1 + x / Real.sqrt (x ^ 2 + 2)))
      / (x + Real.sqrt (x ^ 2 + 2)) ^ 2) + gaussianPDFReal 0 1 x ≤ 0 := by
  have hsq_pos : 0 < Real.sqrt (x ^ 2 + 2) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < x + Real.sqrt (x ^ 2 + 2) := by linarith
  have hsq2 : Real.sqrt (x ^ 2 + 2) ^ 2 = x ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
  have hid : (-2 * gaussianPDFReal 0 1 x * (x * (x + Real.sqrt (x ^ 2 + 2))
          + (1 + x / Real.sqrt (x ^ 2 + 2)))
        / (x + Real.sqrt (x ^ 2 + 2)) ^ 2) + gaussianPDFReal 0 1 x
      = -(2 * x * gaussianPDFReal 0 1 x
          / (Real.sqrt (x ^ 2 + 2) * (x + Real.sqrt (x ^ 2 + 2)) ^ 2)) := by
    field_simp [hsq_pos.ne', hden_pos.ne']
    set s := Real.sqrt (x ^ 2 + 2)
    have hid2 : -2 * gaussianPDFReal 0 1 x * (x * s * (x + s) + (s + x))
        + gaussianPDFReal 0 1 x * s * (x + s) ^ 2
        = gaussianPDFReal 0 1 x * ((x + s) * (s ^ 2 - x * s - 2)) := by ring
    have hid3 : (x + s) * (x ^ 2 - x * s) = -x * (s ^ 2 - x ^ 2) := by ring
    have hstep : gaussianPDFReal 0 1 x * (-(2 * (x * s * (x + s) + (s + x))) + s * (x + s) ^ 2)
        = -2 * gaussianPDFReal 0 1 x * (x * s * (x + s) + (s + x))
          + gaussianPDFReal 0 1 x * s * (x + s) ^ 2 := by ring
    rw [hstep, hid2, hsq2, show x ^ 2 + 2 - x * s - 2 = x ^ 2 - x * s by ring, hid3, hsq2]; ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

private theorem komatsuAux_deriv_add_pdf_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-2 * gaussianPDFReal 0 1 x * (x * (x + Real.sqrt (x ^ 2 + 4))
        + (1 + x / Real.sqrt (x ^ 2 + 4)))
      / (x + Real.sqrt (x ^ 2 + 4)) ^ 2) + gaussianPDFReal 0 1 x := by
  have hsq_pos : 0 < Real.sqrt (x ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < x + Real.sqrt (x ^ 2 + 4) := by linarith
  have hsq2 : Real.sqrt (x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
  have hx_le : x ≤ Real.sqrt (x ^ 2 + 4) := by
    calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
      _ ≤ Real.sqrt (x ^ 2 + 4) := Real.sqrt_le_sqrt (by linarith)
  have hid : (-2 * gaussianPDFReal 0 1 x * (x * (x + Real.sqrt (x ^ 2 + 4))
          + (1 + x / Real.sqrt (x ^ 2 + 4)))
        / (x + Real.sqrt (x ^ 2 + 4)) ^ 2) + gaussianPDFReal 0 1 x
      = 2 * gaussianPDFReal 0 1 x * (Real.sqrt (x ^ 2 + 4) - x)
          / (Real.sqrt (x ^ 2 + 4) * (x + Real.sqrt (x ^ 2 + 4)) ^ 2) := by
    field_simp [hsq_pos.ne', hden_pos.ne']
    set s := Real.sqrt (x ^ 2 + 4)
    have hstep : gaussianPDFReal 0 1 x * (-(2 * (x * s * (x + s) + (s + x))) + s * (x + s) ^ 2)
        = gaussianPDFReal 0 1 x * ((x + s) * (s ^ 2 - x * s - 2)) := by ring
    have hid3 : (x + s) * (x ^ 2 + 4 - x * s - 2) = x ^ 3 + 2 * x + 2 * s - x * s ^ 2 := by ring
    rw [hstep, hsq2, hid3, hsq2]; ring
  rw [hid]
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx_le)) (by positivity)

private theorem integral_gaussianPDFReal_Ioi_bounds {x : ℝ} (hx : 0 ≤ x) :
    komatsuAux 4 x ≤ ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t
      ∧ ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t ≤ komatsuAux 2 x := by
  have hint_all : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hint_Ioi : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi x) volume := hint_all.integrableOn
  have hftc : ∀ {c : ℝ}, 0 < c → ∀ M : ℝ, x ≤ M →
      ∫ t in x..M, (-2 * gaussianPDFReal 0 1 t * (t * (t + Real.sqrt (t ^ 2 + c))
          + (1 + t / Real.sqrt (t ^ 2 + c)))
        / (t + Real.sqrt (t ^ 2 + c)) ^ 2) = komatsuAux c M - komatsuAux c x :=
    fun {c} hc M hxM => by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hxM] at ht
      exact hasDerivAt_komatsuAux hc (hx.trans ht.1)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hxM]
      intro t ht
      have hsq_pos : 0 < Real.sqrt (t ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
      have hden_pos : 0 < t + Real.sqrt (t ^ 2 + c) := by linarith [hx.trans ht.1]
      have hpdf_c : Continuous (gaussianPDFReal 0 1) := by
        unfold gaussianPDFReal; fun_prop
      have hrad_c : Continuous fun u : ℝ => Real.sqrt (u ^ 2 + c) := by fun_prop
      have hnum_c : ContinuousAt (fun u : ℝ => -2 * gaussianPDFReal 0 1 u
          * (u * (u + Real.sqrt (u ^ 2 + c)) + (1 + u / Real.sqrt (u ^ 2 + c)))) t := by
        refine (continuous_const.mul hpdf_c).continuousAt.mul ?_
        refine (continuous_id.mul (continuous_id.add hrad_c)).continuousAt.add ?_
        exact continuousAt_const.add (continuousAt_id.div hrad_c.continuousAt hsq_pos.ne')
      exact (hnum_c.div (((continuous_id.add hrad_c).pow 2).continuousAt)
        (pow_ne_zero 2 hden_pos.ne')).continuousWithinAt
  have h_Ioc_tend : Tendsto (fun M : ℝ => ∫ t in x..M, gaussianPDFReal 0 1 t) atTop
      (nhds (∫ t in Set.Ioi x, gaussianPDFReal 0 1 t)) :=
    intervalIntegral_tendsto_integral_Ioi x hint_Ioi tendsto_id
  constructor
  · have hstep : ∀ M : ℝ, x ≤ M →
        komatsuAux 4 x - komatsuAux 4 M ≤ ∫ t in x..M, gaussianPDFReal 0 1 t := fun M hxM => by
      have hsub : komatsuAux 4 M - komatsuAux 4 x
          + ∫ t in x..M, gaussianPDFReal 0 1 t ≥ 0 := by
        rw [← hftc (by norm_num : (0 : ℝ) < 4) M hxM, ← intervalIntegral.integral_add]
        · exact intervalIntegral.integral_nonneg hxM fun t ht =>
            komatsuAux_deriv_add_pdf_nonneg (hx.trans ht.1)
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hxM]
          intro t ht
          have hsq_pos : 0 < Real.sqrt (t ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
          have hden_pos : 0 < t + Real.sqrt (t ^ 2 + 4) := by linarith [hx.trans ht.1]
          have hpdf_c : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
          have hrad_c : Continuous fun u : ℝ => Real.sqrt (u ^ 2 + 4) := by fun_prop
          exact (((continuous_const.mul hpdf_c).continuousAt.mul
            ((continuous_id.mul (continuous_id.add hrad_c)).continuousAt.add
              (continuousAt_const.add (continuousAt_id.div hrad_c.continuousAt hsq_pos.ne')))).div
            (((continuous_id.add hrad_c).pow 2).continuousAt)
            (pow_ne_zero 2 hden_pos.ne')).continuousWithinAt
        · exact hint_all.intervalIntegrable
      linarith
    have hlim_lo : Tendsto (fun M : ℝ => komatsuAux 4 x - komatsuAux 4 M) atTop
        (nhds (komatsuAux 4 x - 0)) :=
      tendsto_const_nhds.sub (komatsuAux_tendsto_zero (by norm_num))
    rw [sub_zero] at hlim_lo
    exact le_of_tendsto_of_tendsto hlim_lo h_Ioc_tend
      (Filter.eventually_ge_atTop x |>.mono hstep)
  · have hstep : ∀ M : ℝ, x ≤ M →
        ∫ t in x..M, gaussianPDFReal 0 1 t ≤ komatsuAux 2 x - komatsuAux 2 M := fun M hxM => by
      have hsub : komatsuAux 2 M - komatsuAux 2 x
          + ∫ t in x..M, gaussianPDFReal 0 1 t ≤ 0 := by
        rw [← hftc (by norm_num : (0 : ℝ) < 2) M hxM, ← intervalIntegral.integral_add]
        · have hneg := intervalIntegral.integral_nonneg (μ := volume) hxM fun t ht =>
            neg_nonneg.mpr (komatsuAux_deriv_add_pdf_le_zero (hx.trans ht.1))
          rw [intervalIntegral.integral_neg] at hneg; linarith
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hxM]
          intro t ht
          have hsq_pos : 0 < Real.sqrt (t ^ 2 + 2) := Real.sqrt_pos.mpr (by positivity)
          have hden_pos : 0 < t + Real.sqrt (t ^ 2 + 2) := by linarith [hx.trans ht.1]
          have hpdf_c : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
          have hrad_c : Continuous fun u : ℝ => Real.sqrt (u ^ 2 + 2) := by fun_prop
          exact (((continuous_const.mul hpdf_c).continuousAt.mul
            ((continuous_id.mul (continuous_id.add hrad_c)).continuousAt.add
              (continuousAt_const.add (continuousAt_id.div hrad_c.continuousAt hsq_pos.ne')))).div
            (((continuous_id.add hrad_c).pow 2).continuousAt)
            (pow_ne_zero 2 hden_pos.ne')).continuousWithinAt
        · exact hint_all.intervalIntegrable
      linarith
    have hlim_hi : Tendsto (fun M : ℝ => komatsuAux 2 x - komatsuAux 2 M) atTop
        (nhds (komatsuAux 2 x - 0)) :=
      tendsto_const_nhds.sub (komatsuAux_tendsto_zero (by norm_num))
    rw [sub_zero] at hlim_hi
    exact le_of_tendsto_of_tendsto h_Ioc_tend hlim_hi
      (Filter.eventually_ge_atTop x |>.mono hstep)

private theorem gaussianReal_Ioi_eq_ofReal_integral (x : ℝ) :
    gaussianReal 0 1 (Set.Ioi x) = ENNReal.ofReal (∫ t in Set.Ioi x, gaussianPDFReal 0 1 t) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioi]
  have hint := (integrable_gaussianPDFReal 0 1).integrableOn (s := Set.Ioi x)
  simp only [gaussianPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => gaussianPDFReal_nonneg 0 1 _)]

private theorem gaussianReal_Iio_eq_Ioi_neg (x : ℝ) :
    gaussianReal 0 1 (Set.Iio x) = gaussianReal 0 1 (Set.Ioi (-x)) := by
  have hmap : (gaussianReal 0 (1 : ℝ≥0)).map (fun t : ℝ => -t) = gaussianReal 0 1 := by
    have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1 : ℝ)
    simpa [neg_one_mul] using h
  have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (-x) = Set.Iio x := by ext t; simp
  conv_rhs => rw [← hmap]
  rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre]

private theorem gaussianReal_Iic_eq_one_sub_Ioi (x : ℝ) :
    gaussianReal 0 1 (Set.Iic x) = 1 - gaussianReal 0 1 (Set.Ioi x) := by
  have hcompl : Set.Iic x = (Set.Ioi x)ᶜ := by ext t; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Ioi]

private theorem gaussianReal_Iic_eq_Iio (x : ℝ) :
    gaussianReal 0 1 (Set.Iic x) = gaussianReal 0 1 (Set.Iio x) := by
  have hdiff : Set.Iic x = Set.Iio x ∪ {x} := by ext t; simp [le_iff_lt_or_eq]
  have hsing : gaussianReal 0 1 {x} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
  have hle1 : gaussianReal 0 1 (Set.Iio x) ≤ gaussianReal 0 1 (Set.Iic x) :=
    measure_mono Set.Iio_subset_Iic_self
  have hle2 : gaussianReal 0 1 (Set.Iic x) ≤ gaussianReal 0 1 (Set.Iio x) := by
    rw [hdiff]
    exact (measure_union_le (μ := gaussianReal 0 1) _ _).trans (by rw [hsing, add_zero])
  exact le_antisymm hle2 hle1

/-- Reflection, including the cutoff, for evaluating a CDF by a tail bound. -/
theorem gaussianReal_Iic_eq_Ioi_neg (x : ℝ) :
    gaussianReal 0 1 (Set.Iic x) = gaussianReal 0 1 (Set.Ioi (-x)) :=
  (gaussianReal_Iic_eq_Iio x).trans (gaussianReal_Iio_eq_Ioi_neg x)

/-- **Komatsu upper bound on `P(Z > x)` (`gaussianReal_Ioi_le_komatsuTail`):** holds for ALL `x : ℝ`
with zero `erf` dependency. -/
theorem gaussianReal_Ioi_le_komatsuTail (x : ℝ) :
    gaussianReal 0 1 (Set.Ioi x) ≤ ENNReal.ofReal (komatsuTail x) := by
  unfold komatsuTail
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, gaussianReal_Ioi_eq_ofReal_integral x]
    exact ENNReal.ofReal_le_ofReal (integral_gaussianPDFReal_Ioi_bounds hx).2
  · rw [ite_eq_right hx]
    have hnx : 0 ≤ -x := by linarith
    have hlo := (integral_gaussianPDFReal_Ioi_bounds hnx).1
    have hIic : ENNReal.ofReal (komatsuAux 4 (-x)) ≤ gaussianReal 0 1 (Set.Iic x) := by
      rw [gaussianReal_Iic_eq_Iio, gaussianReal_Iio_eq_Ioi_neg,
        gaussianReal_Ioi_eq_ofReal_integral (-x)]
      exact ENNReal.ofReal_le_ofReal hlo
    have hcompl : Set.Ioi x = (Set.Iic x)ᶜ := by ext t; simp
    rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic]
    refine (tsub_le_tsub_left hIic 1).trans ?_
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (komatsuAux_nonneg (by norm_num) hnx)]
    rfl

/-- **Komatsu upper bound on `P(Z ≤ x)` (`gaussianReal_Iic_le_komatsuCdfHi`):**
holds for ALL `x : ℝ`. -/
theorem gaussianReal_Iic_le_komatsuCdfHi (x : ℝ) :
    gaussianReal 0 1 (Set.Iic x) ≤ ENNReal.ofReal (komatsuCdfHi x) := by
  unfold komatsuCdfHi
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, gaussianReal_Iic_eq_one_sub_Ioi]
    have hlo : ENNReal.ofReal (komatsuAux 4 x) ≤ gaussianReal 0 1 (Set.Ioi x) := by
      rw [gaussianReal_Ioi_eq_ofReal_integral x]
      exact ENNReal.ofReal_le_ofReal (integral_gaussianPDFReal_Ioi_bounds hx).1
    refine (tsub_le_tsub_left hlo 1).trans ?_
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (komatsuAux_nonneg (by norm_num) hx)]
    rfl
  · rw [ite_eq_right hx, gaussianReal_Iic_eq_Iio, gaussianReal_Iio_eq_Ioi_neg]
    exact gaussianReal_Ioi_le_komatsuTail (-x)

/-- Telescoping partial sum on `Fin n` up to `k ≤ n`. -/
private theorem fin_sum_filter_lt_sub {n : ℕ} (f : Fin (n + 1) → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k),
      (f i.succ - f i.castSucc) = f ⟨k, Nat.lt_succ_of_le hk⟩ - f 0 := by
  induction k with
  | zero =>
    have hemp : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < 0) = ∅ := by
      ext i; simp
    rw [hemp, Finset.sum_empty]; simp
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    let i₀ : Fin n := ⟨k, hk_lt⟩
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k + 1)
        = insert i₀ ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]; omega
    have hnot : i₀ ∉ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k) := by
      simp [i₀]
    rw [hfilt, Finset.sum_insert hnot, ih (Nat.le_of_succ_le hk)]
    change (f ⟨k + 1, _⟩ - f ⟨k, _⟩) + (f ⟨k, _⟩ - f 0) = f ⟨k + 1, _⟩ - f 0
    ring

/-- Full telescoping sum on `Fin n`:
`∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0`. -/
theorem fin_sum_univ_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  have h1 := fin_sum_filter_lt_sub f n le_rfl
  have hf : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < n) = Finset.univ := by
    ext i; simp
  rw [hf] at h1
  exact h1

end KomatsuGaussianTails

section CompoundPoissonChernoff

/-- Exact exponential MGF of `unitExp`: for `t < 1`,
`∫⁻ x, ofReal (exp (t * x)) ∂unitExp = ofReal (1 / (1 - t))`. -/
theorem unitExp_lintegral_exp_mul {t : ℝ} (ht : t < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂unitExp = ENNReal.ofReal (1 / (1 - t)) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht
  unfold unitExp expMeasure gammaMeasure
  have hm1 : AEMeasurable (gammaPDF 1 1) volume :=
    ((measurable_gammaPDFReal 1 1).ennreal_ofReal : Measurable (gammaPDF 1 1)).aemeasurable
  have hm2 : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (t * x))) volume := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul₀ hm1 hm2]
  have hpt : ∀ x : ℝ, gammaPDF 1 1 x * ENNReal.ofReal (Real.exp (t * x))
      = ENNReal.ofReal (1 / (1 - t)) * gammaPDF 1 (1 - t) x := fun x => by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul,
        Real.rpow_one, mul_one]
      have hexp : Real.exp (-x) * Real.exp (t * x) = Real.exp (-((1 - t) * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [show (1 / (1 - t)) * ((1 - t) * Real.exp (-((1 - t) * x)))
          = Real.exp (-((1 - t) * x)) by field_simp [h1mt.ne']]
      exact hexp
    · have hlt : x < 0 := not_le.mp hx
      rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
  simp only [Pi.mul_apply, hpt]
  have hm3 : Measurable (gammaPDF 1 (1 - t)) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [lintegral_const_mul _ hm3, lintegral_gammaPDF_eq_one zero_lt_one h1mt, mul_one]

private theorem sumLaw_unitExp_lintegral_exp_mul (n : ℕ) {t : ℝ} (ht : t < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂sumLaw unitExp n
      = ENNReal.ofReal ((1 / (1 - t)) ^ n) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht
  induction n with
  | zero => simp [sumLaw]
  | succ n ih =>
    have : IsProbabilityMeasure (sumLaw unitExp n) := by
      clear ih
      induction n with
      | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
      | succ k ihk => exact inferInstanceAs (IsProbabilityMeasure (sumLaw unitExp k ∗ unitExp))
    have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    have hexp_m : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (t * z)) := by fun_prop
    change ∫⁻ z, ENNReal.ofReal (Real.exp (t * z))
      ∂((sumLaw unitExp n).prod unitExp).map (fun p : ℝ × ℝ => p.1 + p.2) = _
    rw [lintegral_map hexp_m hadd,
      lintegral_prod _ (by fun_prop : Measurable fun p : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (t * (p.1 + p.2)))).aemeasurable]
    have hinner : ∀ x : ℝ, ∫⁻ y, ENNReal.ofReal (Real.exp (t * (x + y))) ∂unitExp
        = ENNReal.ofReal (Real.exp (t * x)) * ENNReal.ofReal (1 / (1 - t)) := fun x => by
      have hpt : (fun y : ℝ => ENNReal.ofReal (Real.exp (t * (x + y))))
          = fun y => ENNReal.ofReal (Real.exp (t * x)) * ENNReal.ofReal (Real.exp (t * y)) := by
        funext y
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      rw [hpt, lintegral_const_mul _ hexp_m, unitExp_lintegral_exp_mul ht]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hexp_m, ih, ← ENNReal.ofReal_mul (by positivity), pow_succ]

/-- **Exact compound-Poisson MGF of `pauseLaw c unitExp` (`pauseLaw_unitExp_lintegral_exp_mul`):**
for `t < 1`, `∫⁻ x, ofReal (exp (t * x)) ∂pauseLaw c unitExp = ofReal (exp (c * t / (1 - t)))`. -/
theorem pauseLaw_unitExp_lintegral_exp_mul (c : ℝ≥0) {t : ℝ} (ht : t < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂pauseLaw c unitExp
      = ENNReal.ofReal (Real.exp ((c : ℝ) * t / (1 - t))) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht
  unfold pauseLaw
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (t * x))
        ∂(poissonMeasure c {n} • sumLaw unitExp n)
      = ENNReal.ofReal (Real.exp (-(c : ℝ))
          * (((c : ℝ) / (1 - t)) ^ n / (n.factorial : ℝ))) := fun n => by
    rw [lintegral_smul_measure, sumLaw_unitExp_lintegral_exp_mul n ht, smul_eq_mul,
      poissonMeasure_singleton, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [div_pow, one_pow]; ring
  simp_rw [hterm]
  have hsum : HasSum (fun n : ℕ => Real.exp (-(c : ℝ))
      * (((c : ℝ) / (1 - t)) ^ n / (n.factorial : ℝ)))
      (Real.exp (-(c : ℝ)) * Real.exp ((c : ℝ) / (1 - t))) := by
    have h0 : HasSum (fun n : ℕ => ((c : ℝ) / (1 - t)) ^ n / (n.factorial : ℝ))
        (Real.exp ((c : ℝ) / (1 - t))) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((c : ℝ) / (1 - t))
    exact h0.mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq,
    ← Real.exp_add]
  congr 2; field_simp [h1mt.ne']; ring

/-- Exact product of `lintegral`s for finitely many `iIndepFun` nonnegative `ℝ≥0∞` random variables.
-/
theorem lintegral_finset_prod_of_iIndepFun_tail {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq ι] {Y : ι → Ω → ℝ≥0∞}
    (hYm : ∀ i, AEMeasurable (Y i) P) (hY : iIndepFun Y P) (s : Finset ι) :
    ∫⁻ ω, ∏ i ∈ s, Y i ω ∂P = ∏ i ∈ s, ∫⁻ ω, Y i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp [lintegral_const, measure_univ]
  | insert a s ha ih =>
    have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
    have hind : IndepFun (Y a) (fun ω => ∏ i ∈ s, Y i ω) P :=
      ((hY.indepFun_finset₀ {a} s hdisj hYm).comp
        (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ι)))
        (Finset.measurable_prod Finset.univ fun i _ => measurable_pi_apply i)).congr
        (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun ω => Finset.prod_coe_sort s fun i => Y i ω)
    calc ∫⁻ ω, ∏ i ∈ insert a s, Y i ω ∂P
        = ∫⁻ ω, Y a ω * ∏ i ∈ s, Y i ω ∂P := lintegral_congr fun ω => Finset.prod_insert ha
      _ = (∫⁻ ω, Y a ω ∂P) * ∫⁻ ω, ∏ i ∈ s, Y i ω ∂P :=
          lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' (hYm a)
            (Finset.aemeasurable_fun_prod s fun i _ => hYm i) hind
      _ = ∏ i ∈ insert a s, ∫⁻ ω, Y i ω ∂P := by rw [ih, Finset.prod_insert ha]

/-- **Bernoulli sum Chernoff bound (`finset_bernoulli_chernoff_le`):**
for `iIndepFun` event indicators `1_{A i}` with `P (A i) ≤ ofReal p`, `0 ≤ p`, and `0 < t`:
`P {ω | k ≤ ∑ i ∈ S, (A i).indicator 1 ω} ≤ ofReal (exp (|S| * log (1 + p * (exp t - 1)) - t * k))`.
-/
theorem finset_bernoulli_chernoff_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq ι] (S : Finset ι) (A : ι → Set Ω)
    (hAm : ∀ i, MeasurableSet (A i))
    (hind : iIndepFun (fun i ω => (A i).indicator (fun _ => (1 : ℝ)) ω) P)
    {p t k : ℝ} (hp : 0 ≤ p) (ht : 0 < t)
    (hprob : ∀ i ∈ S, P (A i) ≤ ENNReal.ofReal p) :
    P {ω | k ≤ ∑ i ∈ S, (A i).indicator (fun _ => (1 : ℝ)) ω}
      ≤ ENNReal.ofReal (Real.exp
          ((S.card : ℝ) * Real.log (1 + p * (Real.exp t - 1)) - t * k)) := by
  let Y : ι → Ω → ℝ≥0∞ := fun i ω =>
    ENNReal.ofReal (Real.exp (t * (A i).indicator (fun _ => (1 : ℝ)) ω))
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_const.indicator (hAm i))).exp)
  have hYind : iIndepFun Y P :=
    hind.comp (fun _ x => ENNReal.ofReal (Real.exp (t * x))) (fun _ => by fun_prop)
  have het_ge1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht.le
  have hbase_pos : 0 < 1 + p * (Real.exp t - 1) := by nlinarith
  have hY_int : ∀ i ∈ S,
      ∫⁻ ω, Y i ω ∂P ≤ ENNReal.ofReal (1 + p * (Real.exp t - 1)) := fun i hi => by
    have hpt : ∀ ω, Y i ω = (1 : ℝ≥0∞) + (A i).indicator
        (fun _ => ENNReal.ofReal (Real.exp t - 1)) ω := fun ω => by
      dsimp only [Y]
      by_cases h : ω ∈ A i
      · simp only [Set.indicator_of_mem h, mul_one, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr het_ge1)]
        congr 1; ring
      · simp [Set.indicator_of_notMem h]
    simp_rw [hpt]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator (hAm i), setLIntegral_const]
    have hmul : ENNReal.ofReal (Real.exp t - 1) * P (A i)
        ≤ ENNReal.ofReal (Real.exp t - 1) * ENNReal.ofReal p :=
      mul_le_mul_right (hprob i hi) _
    refine (add_le_add le_rfl hmul).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr het_ge1), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg (sub_nonneg.mpr het_ge1) hp)]
    congr 1; ring
  have hprod_eq : ∀ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, (A i).indicator (fun _ => (1 : ℝ)) ω))
      = ∏ i ∈ S, Y i ω := fun ω => by
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  have hsub : {ω | k ≤ ∑ i ∈ S, (A i).indicator (fun _ => (1 : ℝ)) ω}
      ⊆ {ω | ENNReal.ofReal (Real.exp (t * k)) ≤ ∏ i ∈ S, Y i ω} := fun ω hω => by
    change ENNReal.ofReal (Real.exp (t * k)) ≤ ∏ i ∈ S, Y i ω
    rw [← hprod_eq ω]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hω ht.le))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P)
    (Finset.measurable_prod S fun i _ => hYm i).aemeasurable
    (ENNReal.ofReal (Real.exp (t * k)))
  have hne0 : ENNReal.ofReal (Real.exp (t * k)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)] at hmarkov
  refine (measure_mono hsub).trans (hmarkov.trans ?_)
  rw [lintegral_finset_prod_of_iIndepFun_tail (fun i => (hYm i).aemeasurable) hYind S,
    ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
  calc ENNReal.ofReal (Real.exp (-(t * k))) * ∏ i ∈ S, ∫⁻ ω, Y i ω ∂P
      ≤ ENNReal.ofReal (Real.exp (-(t * k)))
          * ∏ _i ∈ S, ENNReal.ofReal (1 + p * (Real.exp t - 1)) :=
        mul_le_mul_right (Finset.prod_le_prod hY_int) _
    _ = ENNReal.ofReal (Real.exp (-(t * k)))
          * ENNReal.ofReal ((1 + p * (Real.exp t - 1)) ^ S.card) := by
        rw [Finset.prod_const, ENNReal.ofReal_pow hbase_pos.le]
    _ = ENNReal.ofReal (Real.exp
          ((S.card : ℝ) * Real.log (1 + p * (Real.exp t - 1)) - t * k)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        have hpow : (1 + p * (Real.exp t - 1)) ^ S.card
            = Real.exp ((S.card : ℝ) * Real.log (1 + p * (Real.exp t - 1))) := by
          rw [mul_comm (S.card : ℝ), Real.exp_mul, Real.exp_log hbase_pos, Real.rpow_natCast]
        rw [hpow, ← Real.exp_add]; congr 1; ring

/-- Public increment-sum decomposition of `switchedCoxRaw` over any `Finset ℤ` covering
`Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)`. -/
theorem switchedCoxRaw_sub_eq_sum_tail {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    {s t : Time} (hst : s ≤ t) {S : Finset ℤ}
    (hS : Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t) ⊆ S) :
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ t
      - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ s
      = ∑ m ∈ S,
          (mean₁ m * (path₁ m (regimeCumIntensity sw lamSw rate₁ m t)
              - path₁ m (regimeCumIntensity sw lamSw rate₁ m s))
            + mean₂ m * (path₂ m (regimeCumIntensity sw lamSw rate₂ m t)
              - path₂ m (regimeCumIntensity sw lamSw rate₂ m s))) := by
  let Is := Finset.Icc (min 0 (regimeIdx sw lamSw s)) (max 0 (regimeIdx sw lamSw s))
  let It := Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t))
  let Sbig := S ∪ Is ∪ It
  rw [switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0
      (S := Sbig) Finset.subset_union_right,
    switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0
      (S := Sbig) (Finset.subset_union_right.trans Finset.subset_union_left),
    ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      fun m _ hmS => ?_).trans (Finset.sum_congr rfl fun _ _ => by ring)
  have hzero : ∀ (r : ℤ → Time → ℝ), Continuous (r m) → (∀ u, 0 ≤ r m u) →
      (∃ M, ∀ u, r m u ≤ M) →
      regimeCumIntensity sw lamSw r m t - regimeCumIntensity sw lamSw r m s = 0 := by
    intro r hcr hnn ⟨M, hMb⟩
    rw [regimeCumIntensity_sub hswm hlam m hcr hnn hMb s t,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · exact intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hst] at hu
    rw [ite_eq_right]
    intro heq
    exact hmS (hS (Finset.mem_Icc.mpr (heq ▸ ⟨regimeIdx_mono hswm hlam hu.1,
      regimeIdx_mono hswm hlam hu.2⟩)))
  rw [sub_eq_zero.mp (hzero rate₁ (hcont₁ m) (hnn₁ m) ⟨M₁ m, hbdd₁ m⟩),
    sub_eq_zero.mp (hzero rate₂ (hcont₂ m) (hnn₂ m) ⟨M₂ m, hbdd₂ m⟩)]
  ring

theorem sum_mean_mul_regimeCumIntensity_le_Icc {sw : Time → ℝ} (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {a b ρ : ℝ} (hab : a ≤ b)
    (hload : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
      ∀ u ∈ Set.Icc a b, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ ρ) :
    ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
      (mean₁ m * (regimeCumIntensity sw lamSw rate₁ m b - regimeCumIntensity sw lamSw rate₁ m a)
        + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m b
            - regimeCumIntensity sw lamSw rate₂ m a))
      ≤ ρ * (b - a) := by
  let S := Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b)
  have hterm : ∀ m ∈ S,
      mean₁ m * (regimeCumIntensity sw lamSw rate₁ m b - regimeCumIntensity sw lamSw rate₁ m a)
        + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m b
            - regimeCumIntensity sw lamSw rate₂ m a)
      = ∫ u in a..b, if regimeIdx sw lamSw u = m
          then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0 := fun m _ => by
    have hi1 := (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
      a b).const_mul (mean₁ m)
    have hi2 := (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
      a b).const_mul (mean₂ m)
    rw [regimeCumIntensity_sub hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) a b,
      regimeCumIntensity_sub hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) a b,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun u _ => by split_ifs <;> ring
  have hint_m : ∀ m ∈ S, IntervalIntegrable
      (fun u => if regimeIdx sw lamSw u = m
        then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0) volume a b := fun m _ => by
    have hi1 := (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
      a b).const_mul (mean₁ m)
    have hi2 := (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
      a b).const_mul (mean₂ m)
    exact (hi1.add hi2).congr fun _ _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_m]
  have hsum_int : IntervalIntegrable (fun u => ∑ m ∈ S, if regimeIdx sw lamSw u = m
      then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0) volume a b := by
    convert IntervalIntegrable.sum S hint_m using 1; funext u; rw [Finset.sum_apply]
  refine (intervalIntegral.integral_mono_on hab hsum_int intervalIntegrable_const
    fun u hu => ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  have hmem : regimeIdx sw lamSw u ∈ S :=
    Finset.mem_Icc.mpr ⟨regimeIdx_mono hswm hlam hu.1, regimeIdx_mono hswm hlam hu.2⟩
  rw [Finset.sum_ite_eq S (regimeIdx sw lamSw u), ite_eq_left hmem]
  exact hload _ hmem u hu

/-- **Local-regime compound-Poisson MGF bound for `switchedCoxRaw` increments
(`switchedCoxRaw_sub_lintegral_exp_le_Icc`):**
requires `hmean_le` and `hload_le` ONLY on the finitely many active regimes
`m ∈ Icc (regimeIdx s) (regimeIdx t)` and `u ∈ Icc s t` (zero global-regime assumption!). -/
theorem switchedCoxRaw_sub_lintegral_exp_le_Icc {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {s t θ m_max load_max : ℝ} (hst : s ≤ t) (hθ0 : 0 ≤ θ) (hθm : θ * m_max < 1)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
      mean₁ m ≤ m_max ∧ mean₂ m ≤ m_max)
    (hload_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
      ∀ u ∈ Set.Icc s t, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ load_max) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (raw ω t - raw ω s))) ∂μΩ
      ≤ ENNReal.ofReal (Real.exp (load_max * (t - s) * θ / (1 - θ * m_max))) := by
  intro raw
  let S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
  let I₁ : ℤ → Time → ℝ := regimeCumIntensity sw lamSw rate₁
  let I₂ : ℤ → Time → ℝ := regimeCumIntensity sw lamSw rate₂
  let g : (k : Fin 2 × ℤ) → Cells → ℝ≥0∞ := fun k c =>
    if k.1 = 0 then ENNReal.ofReal (Real.exp (θ * (mean₁ k.2 *
      (pausedPath c (I₁ k.2 t) - pausedPath c (I₁ k.2 s)))))
    else ENNReal.ofReal (Real.exp (θ * (mean₂ k.2 *
      (pausedPath c (I₂ k.2 t) - pausedPath c (I₂ k.2 s)))))
  have hg : ∀ k, Measurable (g k) := fun ⟨ph, m⟩ => by
    fin_cases ph <;> exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_const.mul
        ((measurable_pausedPath _).sub (measurable_pausedPath _)))).exp)
  let Y : Fin 2 × ℤ → Ω → ℝ≥0∞ := fun k ω =>
    g k (if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
  have hY_aem : ∀ k : Fin 2 × ℤ, AEMeasurable (Y k) μΩ := fun ⟨ph, m⟩ => by
    fin_cases ph
    · exact (hg (0, m)).comp_aemeasurable (hlaw₁ m).aemeasurable
    · exact (hg (1, m)).comp_aemeasurable (hlaw₂ m).aemeasurable
  have hY_ind : iIndepFun Y μΩ := hind.comp g hg
  let K : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ S
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hrew : ∀ ω, ENNReal.ofReal (Real.exp (θ * (raw ω t - raw ω s))) = ∏ k ∈ K, Y k ω :=
    fun ω => by
      dsimp only [raw, K]
      rw [switchedCoxRaw_sub_eq_sum_tail hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl,
        Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        Finset.prod_product, Fin.prod_univ_two, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      simp only [Y, g, I₁, I₂, ↓reduceIte, h10, mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hrew]
  rw [lintegral_finset_prod_of_iIndepFun_tail hY_aem hY_ind K, Finset.prod_product,
    Fin.prod_univ_two, ← Finset.prod_mul_distrib]
  have hcell_mgf : ∀ {cell : Ω → Cells} (hcell : HasLaw cell (cellsLaw 1 unitExp) μΩ)
      {a b μ : ℝ} (hab : a ≤ b) (hμ0 : 0 ≤ μ) (hμM : μ ≤ m_max),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (μ * (pausedPath (cell ω) b - pausedPath (cell ω) a))))
          ∂μΩ
        ≤ ENNReal.ofReal (Real.exp ((θ / (1 - θ * m_max)) * (μ * (b - a)))) := by
    intro cell hcell a b μ hab hμ0 hμM
    have hsub_law : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
        (pauseLaw (Real.toNNReal (b - a)) unitExp) μΩ := by
      have h1 := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
      rw [NNReal.coe_one, one_mul] at h1; exact h1.comp hcell
    have hθμ_lt1 : θ * μ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hμM hθ0) hθm
    simp_rw [← mul_assoc θ μ]
    rw [hsub_law.lintegral_comp (f := fun x : ℝ => ENNReal.ofReal (Real.exp (θ * μ * x)))
      (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (θ * μ * x))).aemeasurable,
      pauseLaw_unitExp_lintegral_exp_mul (Real.toNNReal (b - a)) hθμ_lt1,
      Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hdiv : (θ * μ) / (1 - θ * μ) ≤ (θ * μ) / (1 - θ * m_max) :=
      div_le_div_of_nonneg_left (mul_nonneg hθ0 hμ0) (by linarith)
        (by nlinarith [mul_le_mul_of_nonneg_left hμM hθ0])
    have hrew1 : (b - a) * (θ * μ) / (1 - θ * μ) = (b - a) * ((θ * μ) / (1 - θ * μ)) := by ring
    have hrew2 : θ / (1 - θ * m_max) * (μ * (b - a))
        = (b - a) * ((θ * μ) / (1 - θ * m_max)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hdiv (sub_nonneg.mpr hab)
  have hfac : ∀ m ∈ S, (∫⁻ ω, Y (0, m) ω ∂μΩ) * (∫⁻ ω, Y (1, m) ω ∂μΩ)
      ≤ ENNReal.ofReal (Real.exp ((θ / (1 - θ * m_max)) *
          (mean₁ m * (I₁ m t - I₁ m s) + mean₂ m * (I₂ m t - I₂ m s)))) := fun m hm => by
    have h0 := hcell_mgf (hlaw₁ m)
      (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst)
      (hm₁ m) (hmean_le m hm).1
    have h1 := hcell_mgf (hlaw₂ m)
      (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst)
      (hm₂ m) (hmean_le m hm).2
    simp only [Y, g, ↓reduceIte, h10]
    refine (mul_le_mul' h0 h1).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  refine (Finset.prod_le_prod hfac).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [show load_max * (t - s) * θ / (1 - θ * m_max)
      = (θ / (1 - θ * m_max)) * (load_max * (t - s)) by ring]
  exact mul_le_mul_of_nonneg_left
    (sum_mean_mul_regimeCumIntensity_le_Icc hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      hst hload_le)
    (div_nonneg hθ0 (by linarith))

/-- **Optimal-`θ` compound-Poisson Chernoff tail for `switchedCoxRaw` increments
(`switchedCoxRaw_sub_chernoff_le`):**
whenever `load_max * (t - s) < B`,
`μΩ {ω | B < raw ω t - raw ω s}`
`≤ ofReal (exp (-(B / m_max) * (1 - √(load_max * (t - s) / B)) ^ 2))`.
-/
theorem switchedCoxRaw_sub_chernoff_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {s t m_max load_max B : ℝ} (hst : s ≤ t) (hm_max : 0 < m_max) (hload0 : 0 ≤ load_max)
    (hB : 0 < B) (hρ : load_max * (t - s) < B)
    (hmean_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
      mean₁ m ≤ m_max ∧ mean₂ m ≤ m_max)
    (hload_le : ∀ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
      ∀ u ∈ Set.Icc s t, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ load_max) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    μΩ {ω | B < raw ω t - raw ω s}
      ≤ ENNReal.ofReal (Real.exp
          (-(B / m_max) * (1 - Real.sqrt (load_max * (t - s) / B)) ^ 2)) := by
  intro raw
  set r : ℝ := Real.sqrt (load_max * (t - s) / B)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have harg_nn : 0 ≤ load_max * (t - s) / B :=
    div_nonneg (mul_nonneg hload0 (sub_nonneg.mpr hst)) hB.le
  have harg_lt1 : load_max * (t - s) / B < 1 := (div_lt_one hB).mpr hρ
  have hr_lt1 : r < 1 := by
    dsimp only [r]; rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact harg_lt1
  have hr_sq : r ^ 2 = load_max * (t - s) / B := Real.sq_sqrt harg_nn
  set θ : ℝ := (1 - r) / m_max
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hr_lt1) hm_max
  have hθm : θ * m_max = 1 - r := div_mul_cancel₀ _ hm_max.ne'
  have h1mθm : 1 - θ * m_max = r := by linarith
  -- Handle `r = 0` (`load_max * (t - s) = 0`) cleanly by taking `θ_ε = (1 - ε) / m_max` or note:
  -- when `r = 0`, `θ * m_max = 1`! Avoid division by `r = 0` by checking `load_max * (t - s) = 0`:
  by_cases hr0 : r = 0
  · have hzero : load_max * (t - s) = 0 := by
      have : r ^ 2 = 0 := by rw [hr0]; norm_num
      rw [hr_sq, div_eq_zero_iff] at this
      exact this.resolve_right hB.ne'
    have hsum0 : ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
        (mean₁ m * (regimeCumIntensity sw lamSw rate₁ m t - regimeCumIntensity sw lamSw rate₁ m s)
          + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m t
              - regimeCumIntensity sw lamSw rate₂ m s)) = 0 := by
      have hle := sum_mean_mul_regimeCumIntensity_le_Icc hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
        hbdd₁ hbdd₂ hst hload_le
      rw [hzero] at hle
      have hge : 0 ≤ ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t),
          (mean₁ m * (regimeCumIntensity sw lamSw rate₁ m t - regimeCumIntensity sw lamSw rate₁ m s)
            + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m t
                - regimeCumIntensity sw lamSw rate₂ m s)) :=
        Finset.sum_nonneg fun m _ => add_nonneg
          (mul_nonneg (hm₁ m) (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₁ m)
            (hnn₁ m) (hbdd₁ m) hst)))
          (mul_nonneg (hm₂ m) (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₂ m)
            (hnn₂ m) (hbdd₂ m) hst)))
      linarith
    -- For ANY `0 < α < 1 / m_max`, `∫⁻ exp(α * (raw t - raw s)) ≤ 1`, so `μΩ ≤ exp(-α * B)`.
    -- Taking `α = (1 - 1 / (n + 2)) / m_max → 1 / m_max` gives `μΩ {B < Δ} ≤ exp(-B / m_max)`!
    have haem : AEMeasurable (fun ω => raw ω t - raw ω s) μΩ := by
      have heq : ∀ ω, raw ω t - raw ω s = ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s)
          (regimeIdx sw lamSw t),
          (mean₁ m * (pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m t)
              - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s))
            + mean₂ m * (pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m t)
              - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s))) := fun ω =>
        switchedCoxRaw_sub_eq_sum_tail hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
          (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl
      simp_rw [heq]
      exact Finset.aemeasurable_fun_sum _ fun m _ =>
        (((measurable_pausedPath _).sub (measurable_pausedPath _)).const_mul (mean₁ m)
            |>.comp_aemeasurable (hlaw₁ m).aemeasurable).add
          (((measurable_pausedPath _).sub (measurable_pausedPath _)).const_mul (mean₂ m)
            |>.comp_aemeasurable (hlaw₂ m).aemeasurable)
    have hbound : ∀ n : ℕ, μΩ {ω | B < raw ω t - raw ω s}
        ≤ ENNReal.ofReal (Real.exp (-((1 - 1 / ((n : ℝ) + 2)) / m_max) * B)) := fun n => by
      set α : ℝ := (1 - 1 / ((n : ℝ) + 2)) / m_max
      have hα_pos : 0 < α := by
        dsimp only [α]
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        exact div_pos (sub_pos.mpr h1) hm_max
      have hαm : α * m_max < 1 := by
        dsimp only [α]; rw [div_mul_cancel₀ _ hm_max.ne']
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have hmgf := switchedCoxRaw_sub_lintegral_exp_le_Icc hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
        hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂ hst hα_pos.le hαm hmean_le hload_le
      rw [hzero, zero_mul, zero_div, Real.exp_zero, ENNReal.ofReal_one] at hmgf
      have hsub : {ω | B < raw ω t - raw ω s}
          ⊆ {ω | ENNReal.ofReal (Real.exp (α * B))
              ≤ ENNReal.ofReal (Real.exp (α * (raw ω t - raw ω s)))} := fun ω hω =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hω).le hα_pos.le))
      have hmk := mul_meas_ge_le_lintegral₀ (μ := μΩ)
        ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (α * x)))
          |>.comp_aemeasurable haem)
        (ENNReal.ofReal (Real.exp (α * B)))
      have hne0 : ENNReal.ofReal (Real.exp (α * B)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)] at hmk
      refine (measure_mono hsub).trans (hmk.trans ?_)
      refine (ENNReal.div_le_div_right hmgf _).trans_eq ?_
      rw [ENNReal.div_eq_inv_mul, mul_one, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
        ← Real.exp_neg, neg_mul]
    rw [hr0, sub_zero, one_pow, mul_one]
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
        (Real.exp (-((1 - 1 / ((n : ℝ) + 2)) / m_max) * B))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-(B / m_max))))) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h0.congr fun n => ?_; simp only [Function.comp_apply]; push_cast; ring
      have h2 : Tendsto (fun n : ℕ => -((1 - 1 / ((n : ℝ) + 2)) / m_max) * B) atTop
          (𝓝 (-((1 - 0) / m_max) * B)) :=
        (((tendsto_const_nhds.sub h1).div_const m_max).neg).mul_const B
      have h3 : -((1 - (0 : ℝ)) / m_max) * B = -(B / m_max) := by ring
      rw [h3] at h2
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp h2)
    exact ge_of_tendsto hlim (Eventually.of_forall hbound)
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    have hθm_lt1 : θ * m_max < 1 := by linarith
    have haem : AEMeasurable (fun ω => raw ω t - raw ω s) μΩ := by
      have heq : ∀ ω, raw ω t - raw ω s = ∑ m ∈ Finset.Icc (regimeIdx sw lamSw s)
          (regimeIdx sw lamSw t),
          (mean₁ m * (pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m t)
              - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s))
            + mean₂ m * (pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m t)
              - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s))) := fun ω =>
        switchedCoxRaw_sub_eq_sum_tail hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
          (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl
      simp_rw [heq]
      exact Finset.aemeasurable_fun_sum _ fun m _ =>
        (((measurable_pausedPath _).sub (measurable_pausedPath _)).const_mul (mean₁ m)
            |>.comp_aemeasurable (hlaw₁ m).aemeasurable).add
          (((measurable_pausedPath _).sub (measurable_pausedPath _)).const_mul (mean₂ m)
            |>.comp_aemeasurable (hlaw₂ m).aemeasurable)
    have hmgf := switchedCoxRaw_sub_lintegral_exp_le_Icc hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
      hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂ hst hθ_pos.le hθm_lt1 hmean_le hload_le
    have hsub : {ω | B < raw ω t - raw ω s}
        ⊆ {ω | ENNReal.ofReal (Real.exp (θ * B))
            ≤ ENNReal.ofReal (Real.exp (θ * (raw ω t - raw ω s)))} := fun ω hω =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hω).le hθ_pos.le))
    have hmk := mul_meas_ge_le_lintegral₀ (μ := μΩ)
      ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x)))
        |>.comp_aemeasurable haem)
      (ENNReal.ofReal (Real.exp (θ * B)))
    have hne0 : ENNReal.ofReal (Real.exp (θ * B)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)] at hmk
    refine (measure_mono hsub).trans (hmk.trans ?_)
    refine (ENNReal.div_le_div_right hmgf _).trans_eq ?_
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    have hlt : load_max * (t - s) = B * r ^ 2 := by rw [hr_sq]; field_simp [hB.ne']
    rw [h1mθm, hlt]; dsimp only [θ]; field_simp [hm_max.ne', hr_pos.ne']; ring

/-- **Poisson slot-jump Chernoff bound (`switchedCoxRaw_slot_jumps_chernoff_le`):**
for any monotone grid `τ : Fin (N + 1) → Time` with `s = τ 0`, `t = τ (Fin.last N)` and
total active intensity `Λ_tot ≤ Λ_cap < k`:
`μΩ {ω | k ≤ ∑ j : Fin N, if 0 < raw ω (τ j.succ) - raw ω (τ j.castSucc) then 1 else 0}`
`≤ ofReal (exp (Λ_cap * (k / Λ_cap - 1) - k * log (k / Λ_cap)))`. -/
theorem switchedCoxRaw_slot_jumps_chernoff_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {N : ℕ} {τ : Fin (N + 1) → Time} (hτ : Monotone τ)
    {Λ_cap k : ℝ} (hΛ_pos : 0 < Λ_cap) (hΛ_lt : Λ_cap < k)
    (hΛ_le : ∑ m ∈ Finset.Icc (regimeIdx sw lamSw (τ 0)) (regimeIdx sw lamSw (τ (Fin.last N))),
        ((regimeCumIntensity sw lamSw rate₁ m (τ (Fin.last N))
            - regimeCumIntensity sw lamSw rate₁ m (τ 0))
          + (regimeCumIntensity sw lamSw rate₂ m (τ (Fin.last N))
            - regimeCumIntensity sw lamSw rate₂ m (τ 0))) ≤ Λ_cap) :
    let raw : Ω → Time → ℝ := fun ω =>
      switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    μΩ {ω | k ≤ ∑ j : Fin N, if 0 < raw ω (τ j.succ) - raw ω (τ j.castSucc) then (1 : ℝ) else 0}
      ≤ ENNReal.ofReal (Real.exp (Λ_cap * (k / Λ_cap - 1) - k * Real.log (k / Λ_cap))) := by
  intro raw
  set θ : ℝ := Real.log (k / Λ_cap)
  have hratio_gt1 : 1 < k / Λ_cap := (one_lt_div hΛ_pos).mpr hΛ_lt
  have hθ_pos : 0 < θ := Real.log_pos hratio_gt1
  have hexpθ : Real.exp θ = k / Λ_cap := Real.exp_log (zero_lt_one.trans hratio_gt1)
  have hraw_ind := switchedCoxRaw_hasIndepIncrements hsw0 hswm hlam
    (mean₁ := mean₁) (mean₂ := mean₂)
    hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hind hlaw₁ hlaw₂ N τ hτ
  have hraw_aem : ∀ u : Time, AEMeasurable (fun ω => raw ω u) μΩ := fun u =>
    Finset.aemeasurable_fun_sum _ fun m _ =>
      (((measurable_pausedPath _).const_mul (mean₁ m)).comp_aemeasurable (hlaw₁ m).aemeasurable).add
        (((measurable_pausedPath _).const_mul (mean₂ m)).comp_aemeasurable (hlaw₂ m).aemeasurable)
  let I₁ := regimeCumIntensity sw lamSw rate₁
  let I₂ := regimeCumIntensity sw lamSw rate₂
  let S_all : Finset ℤ :=
    Finset.Icc (regimeIdx sw lamSw (τ 0)) (regimeIdx sw lamSw (τ (Fin.last N)))
  let Λ : Fin N → ℝ := fun j =>
    ∑ m ∈ S_all, ((I₁ m (τ j.succ) - I₁ m (τ j.castSucc))
      + (I₂ m (τ j.succ) - I₂ m (τ j.castSucc)))
  have hΛ_nn : ∀ j : Fin N, 0 ≤ Λ j := fun j => Finset.sum_nonneg fun m _ =>
    add_nonneg
      (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
        (hτ (Fin.castSucc_le_succ j))))
      (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
        (hτ (Fin.castSucc_le_succ j))))
  have hΛ_sum : ∑ j : Fin N, Λ j ≤ Λ_cap := by
    refine le_trans (le_of_eq ?_) hΛ_le
    dsimp only [Λ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_add_distrib, fin_sum_univ_sub (fun i => I₁ m (τ i)),
      fin_sum_univ_sub (fun i => I₂ m (τ i))]
  let φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (θ * (if 0 < x then (1 : ℝ) else 0)))
  have hφ_m : Measurable φ :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (Measurable.ite measurableSet_Ioi measurable_const
        measurable_const)).exp)
  let Y : Fin N → Ω → ℝ≥0∞ := fun j ω => φ (raw ω (τ j.succ) - raw ω (τ j.castSucc))
  have hY_ind : iIndepFun Y μΩ := hraw_ind.comp (fun _ => φ) (fun _ => hφ_m)
  have hY_aem : ∀ j : Fin N, AEMeasurable (Y j) μΩ := fun j =>
    hφ_m.comp_aemeasurable ((hraw_aem _).sub (hraw_aem _))
  have hjump_le : ∀ j : Fin N,
      μΩ {ω | 0 < raw ω (τ j.succ) - raw ω (τ j.castSucc)} ≤ ENNReal.ofReal (Λ j) := fun j => by
    have hj_le : τ j.castSucc ≤ τ j.succ := hτ (Fin.castSucc_le_succ j)
    have hSj_sub : Finset.Icc (regimeIdx sw lamSw (τ j.castSucc)) (regimeIdx sw lamSw (τ j.succ))
        ⊆ S_all := Finset.Icc_subset_Icc
      (regimeIdx_mono hswm hlam (hτ (Fin.zero_le _)))
      (regimeIdx_mono hswm hlam (hτ (Fin.le_last _)))
    have hcov : {ω | 0 < raw ω (τ j.succ) - raw ω (τ j.castSucc)}
        ⊆ ⋃ m ∈ S_all,
            ({ω | 0 < pausedPath (cell₁ ω m) (I₁ m (τ j.succ))
                - pausedPath (cell₁ ω m) (I₁ m (τ j.castSucc))}
              ∪ {ω | 0 < pausedPath (cell₂ ω m) (I₂ m (τ j.succ))
                - pausedPath (cell₂ ω m) (I₂ m (τ j.castSucc))}) := fun ω hpos => by
      change 0 < raw ω (τ j.succ) - raw ω (τ j.castSucc) at hpos
      rw [show raw ω (τ j.succ) - raw ω (τ j.castSucc) = ∑ m ∈ S_all,
          (mean₁ m * (pausedPath (cell₁ ω m) (I₁ m (τ j.succ))
              - pausedPath (cell₁ ω m) (I₁ m (τ j.castSucc)))
            + mean₂ m * (pausedPath (cell₂ ω m) (I₂ m (τ j.succ))
              - pausedPath (cell₂ ω m) (I₂ m (τ j.castSucc)))) from
        switchedCoxRaw_sub_eq_sum_tail hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
          (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hj_le hSj_sub] at hpos
      by_contra hnot; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists,
        not_or, not_lt] at hnot
      have hle0 : ∑ m ∈ S_all,
          (mean₁ m * (pausedPath (cell₁ ω m) (I₁ m (τ j.succ))
              - pausedPath (cell₁ ω m) (I₁ m (τ j.castSucc)))
            + mean₂ m * (pausedPath (cell₂ ω m) (I₂ m (τ j.succ))
              - pausedPath (cell₂ ω m) (I₂ m (τ j.castSucc)))) ≤ 0 :=
        Finset.sum_nonpos fun m hm => add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (hm₁ m) (hnot m hm).1)
          (mul_nonpos_of_nonneg_of_nonpos (hm₂ m) (hnot m hm).2)
      linarith
    have hcell_pos : ∀ {cell : Ω → Cells} (hl : HasLaw cell (cellsLaw 1 unitExp) μΩ)
        {a b : ℝ} (hab : a ≤ b),
        μΩ {ω | 0 < pausedPath (cell ω) b - pausedPath (cell ω) a} ≤ ENNReal.ofReal (b - a) := by
      intro cell hl a b hab
      have hL := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
      rw [NNReal.coe_one, one_mul] at hL
      have hLc := hL.comp hl
      change μΩ (((fun c => pausedPath c b - pausedPath c a) ∘ cell) ⁻¹' Set.Ioi 0) ≤ _
      rw [← Measure.map_apply_of_aemeasurable hLc.aemeasurable measurableSet_Ioi, hLc.map_eq]
      exact (pauseLaw_unitExp_pos_le _).trans_eq
        (congrArg ENNReal.ofReal (Real.coe_toNNReal _ (sub_nonneg.mpr hab)))
    calc μΩ {ω | 0 < raw ω (τ j.succ) - raw ω (τ j.castSucc)}
        ≤ ∑ m ∈ S_all, μΩ ({ω | 0 < pausedPath (cell₁ ω m) (I₁ m (τ j.succ))
              - pausedPath (cell₁ ω m) (I₁ m (τ j.castSucc))}
            ∪ {ω | 0 < pausedPath (cell₂ ω m) (I₂ m (τ j.succ))
              - pausedPath (cell₂ ω m) (I₂ m (τ j.castSucc))}) :=
          (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ m ∈ S_all, (ENNReal.ofReal (I₁ m (τ j.succ) - I₁ m (τ j.castSucc))
            + ENNReal.ofReal (I₂ m (τ j.succ) - I₂ m (τ j.castSucc))) :=
          Finset.sum_le_sum fun m _ => (measure_union_le (μ := μΩ) _ _).trans (add_le_add
            (hcell_pos (hlaw₁ m) (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m)
              (hbdd₁ m) hj_le))
            (hcell_pos (hlaw₂ m) (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m)
              (hbdd₂ m) hj_le)))
      _ = ENNReal.ofReal (Λ j) := by
          dsimp only [Λ]
          rw [ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
            (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m)
              (hbdd₁ m) hj_le))
            (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m)
              (hbdd₂ m) hj_le))]
          refine Finset.sum_congr rfl fun m _ => (ENNReal.ofReal_add
            (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m)
              (hbdd₁ m) hj_le))
            (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m)
              (hbdd₂ m) hj_le))).symm
  have hY_int : ∀ j : Fin N, ∫⁻ ω, Y j ω ∂μΩ ≤ ENNReal.ofReal (Real.exp (Λ j * (Real.exp θ - 1))) :=
    fun j => by
      have het_ge1 : (1 : ℝ) ≤ Real.exp θ := Real.one_le_exp hθ_pos.le
      let A_j : Set Ω := {ω | 0 < raw ω (τ j.succ) - raw ω (τ j.castSucc)}
      have hpt : ∀ ω, Y j ω = (1 : ℝ≥0∞) + A_j.indicator
          (fun _ => ENNReal.ofReal (Real.exp θ - 1)) ω := fun ω => by
        dsimp only [Y, φ]
        by_cases h : 0 < raw ω (τ j.succ) - raw ω (τ j.castSucc)
        · have hmem : ω ∈ A_j := h
          simp only [h, ↓reduceIte, mul_one, Set.indicator_of_mem hmem]
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr het_ge1)]
          congr 1; ring
        · have hnot : ω ∉ A_j := h
          simp [h, Set.indicator_of_notMem hnot]
      have hA_nm : NullMeasurableSet A_j μΩ :=
        ((hraw_aem _).sub (hraw_aem _)).nullMeasurable measurableSet_Ioi
      simp_rw [hpt]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator₀ hA_nm, setLIntegral_const]
      have h1 : (1 : ℝ≥0∞) + ENNReal.ofReal (Real.exp θ - 1) * μΩ A_j
          ≤ ENNReal.ofReal (1 + Λ j * (Real.exp θ - 1)) := by
        refine (add_le_add le_rfl (mul_le_mul_right (hjump_le j) _)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (sub_nonneg.mpr het_ge1), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (mul_nonneg (sub_nonneg.mpr het_ge1) (hΛ_nn j))]
        congr 1; ring
      exact h1.trans (ENNReal.ofReal_le_ofReal
        (by linarith [Real.add_one_le_exp (Λ j * (Real.exp θ - 1))]))
  have hprod_eq : ∀ ω, ENNReal.ofReal (Real.exp (θ * ∑ j : Fin N,
      if 0 < raw ω (τ j.succ) - raw ω (τ j.castSucc) then (1 : ℝ) else 0)) = ∏ j : Fin N, Y j ω :=
    fun ω => by
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  have hsub : {ω | k ≤ ∑ j : Fin N,
        if 0 < raw ω (τ j.succ) - raw ω (τ j.castSucc) then (1 : ℝ) else 0}
      ⊆ {ω | ENNReal.ofReal (Real.exp (θ * k)) ≤ ∏ j : Fin N, Y j ω} := fun ω hω => by
    change ENNReal.ofReal (Real.exp (θ * k)) ≤ ∏ j : Fin N, Y j ω
    rw [← hprod_eq ω]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ_pos.le))
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μΩ)
    (Finset.aemeasurable_fun_prod Finset.univ fun j _ => hY_aem j)
    (ENNReal.ofReal (Real.exp (θ * k)))
  have hne0 : ENNReal.ofReal (Real.exp (θ * k)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)] at hmk
  refine (measure_mono hsub).trans (hmk.trans ?_)
  rw [lintegral_finset_prod_of_iIndepFun_tail hY_aem hY_ind Finset.univ, ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
  calc ENNReal.ofReal (Real.exp (-(θ * k))) * ∏ j : Fin N, ∫⁻ ω, Y j ω ∂μΩ
      ≤ ENNReal.ofReal (Real.exp (-(θ * k)))
          * ∏ j : Fin N, ENNReal.ofReal (Real.exp (Λ j * (Real.exp θ - 1))) :=
        mul_le_mul_right (Finset.prod_le_prod fun j _ => hY_int j) _
    _ = ENNReal.ofReal (Real.exp ((∑ j : Fin N, Λ j) * (Real.exp θ - 1) - θ * k)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
          ← Finset.sum_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
    _ ≤ ENNReal.ofReal (Real.exp (Λ_cap * (k / Λ_cap - 1) - k * Real.log (k / Λ_cap))) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        rw [hexpθ]
        have h1 := mul_le_mul_of_nonneg_right hΛ_sum (sub_nonneg.mpr hratio_gt1.le)
        dsimp only [θ]; linarith

end CompoundPoissonChernoff

section PolyGaussTail

/-- Alternating Taylor partial sum of `exp (-u)`: `∑_{k < N} (-1)^k u^k / k!`. -/
def altExpSum (N : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * u ^ k / (k.factorial : ℝ)

private theorem altExpSum_zero_eval (N : ℕ) (hN : 0 < N) : altExpSum N 0 = 1 := by
  cases N with
  | zero => omega
  | succ n =>
      unfold altExpSum
      rw [Finset.sum_range_succ']
      have h0 : ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ (k + 1) * (0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp
      rw [h0]; simp

private theorem hasDerivAt_altExpSum_succ (N : ℕ) (u : ℝ) :
    HasDerivAt (altExpSum (N + 1)) (-altExpSum N u) u := by
  have heq : altExpSum (N + 1)
      = fun x => (∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ (k + 1) * x ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1 := by
    funext x; unfold altExpSum; rw [Finset.sum_range_succ']; simp
  rw [heq]
  have hsum : HasDerivAt (fun x => ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ (k + 1) * x ^ (k + 1) / ((k + 1).factorial : ℝ))
      (∑ k ∈ Finset.range N, -((-1 : ℝ) ^ k * u ^ k / (k.factorial : ℝ))) u := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 := ((hasDerivAt_pow (k + 1) u).const_mul ((-1 : ℝ) ^ (k + 1))).div_const
      (((k + 1).factorial : ℕ) : ℝ)
    refine h1.congr_deriv ?_
    have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub, hfac, pow_succ]; field_simp [hne]
  have h1 := hsum.add (hasDerivAt_const u (1 : ℝ))
  refine h1.congr_deriv ?_
  rw [add_zero, Finset.sum_neg_distrib]; rfl

/-- Alternating Taylor bounds for `exp (-u)` on `u ≥ 0`:
`altExpSum (2 * n) u ≤ exp (-u) ≤ altExpSum (2 * n + 1) u` for EVERY `n : ℕ` and `u ≥ 0`. -/
theorem altExpSum_bounds (n : ℕ) :
    ∀ {u : ℝ}, 0 ≤ u → altExpSum (2 * n) u ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ altExpSum (2 * n + 1) u
  := by
  induction n with
  | zero =>
      intro u hu
      refine ⟨by simp [altExpSum, (Real.exp_pos _).le], ?_⟩
      simpa [altExpSum] using Real.exp_le_one_iff.mpr (show -u ≤ 0 by linarith)
  | succ n ih =>
      intro u hu
      have hlo : ∀ {v : ℝ}, 0 ≤ v → altExpSum (2 * (n + 1)) v ≤ Real.exp (-v) := by
        intro v hv
        let f : ℝ → ℝ := fun t => Real.exp (-t) - altExpSum (2 * n + 2) t
        have hfd : ∀ t, HasDerivAt f (altExpSum (2 * n + 1) t - Real.exp (-t)) t := fun t => by
          have hd1 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-t)) t := by
            have := (hasDerivAt_neg t).exp
            simpa using this
          have hd2 := hasDerivAt_altExpSum_succ (2 * n + 1) t
          exact (hd1.sub hd2).congr_deriv (by ring)
        have hmono : MonotoneOn f (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun t _ => (hfd t).continuousAt.continuousWithinAt)
            (fun t _ => (hfd t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hfd t).deriv]; linarith [(ih (interior_subset ht)).2])
        have hf0 : f 0 = 0 := by
          dsimp only [f]; rw [neg_zero, Real.exp_zero, altExpSum_zero_eval _ (by omega), sub_self]
        have hfv : f 0 ≤ f v := hmono (le_refl (0 : ℝ)) hv hv
        rw [hf0] at hfv; dsimp only [f] at hfv
        show altExpSum (2 * n + 2) v ≤ Real.exp (-v); linarith
      refine ⟨hlo hu, ?_⟩
      let g : ℝ → ℝ := fun t => altExpSum (2 * n + 3) t - Real.exp (-t)
      have hgd : ∀ t, HasDerivAt g (Real.exp (-t) - altExpSum (2 * n + 2) t) t := fun t => by
        have hd1 := hasDerivAt_altExpSum_succ (2 * n + 2) t
        have hd2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-t)) t := by
          have := (hasDerivAt_neg t).exp; simpa using this
        exact (hd1.sub hd2).congr_deriv (by ring)
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hgd t).continuousAt.continuousWithinAt)
          (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hgd t).deriv]
            have hle : altExpSum (2 * n + 2) t ≤ Real.exp (-t) := hlo (interior_subset ht)
            linarith)
      have hg0 : g 0 = 0 := by
        dsimp only [g]; rw [neg_zero, Real.exp_zero, altExpSum_zero_eval _ (by omega), sub_self]
      have hgu : g 0 ≤ g u := hmono (le_refl (0 : ℝ)) hu hu
      rw [hg0] at hgu; dsimp only [g] at hgu
      show Real.exp (-u) ≤ altExpSum (2 * n + 3) u; linarith

/-- Antiderivative `∫_0^x altExpSum N (t^2 / 2) dt`. -/
def gaussPolyInt (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))

private theorem hasDerivAt_gaussPolyInt (N : ℕ) (x : ℝ) :
    HasDerivAt (gaussPolyInt N) (altExpSum N (x ^ 2 / 2)) x := by
  unfold gaussPolyInt altExpSum
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 := ((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const
    ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))
  refine h1.congr_deriv ?_
  have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  rw [div_pow, ← pow_mul, mul_comm 2 k]
  push_cast
  field_simp [hne]

private theorem gaussianReal_Ioi_zero : gaussianReal 0 1 (Set.Ioi 0) = 1 / 2 := by
  have hsym : gaussianReal 0 1 (Set.Iic 0) = gaussianReal 0 1 (Set.Ioi 0) := by
    rw [gaussianReal_Iic_eq_Iio, gaussianReal_Iio_eq_Ioi_neg, neg_zero]
  have h1 := gaussianReal_Iic_eq_one_sub_Ioi 0
  rw [hsym] at h1
  set p := gaussianReal 0 1 (Set.Ioi 0)
  have hle1 : p ≤ 1 := prob_le_one
  have hadd : p + p = 1 := by
    have := congrArg (· + p) h1
    rwa [tsub_add_cancel_of_le hle1] at this
  have h2 : (2 : ℝ≥0∞) * p = 1 := by rw [two_mul, hadd]
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc p = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * p) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2top, one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [h2]
    _ = 1 / 2 := by rw [mul_one, one_div]

/-- Elementary alternating-Taylor Gaussian upper tail bound of degree `n : ℕ` (exact to `< 2e-6`
on `[-1.5, 1.5]` already at `n = 4`). -/
def gaussTailPoly (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    max 0 (1 / 2 - gaussPolyInt (2 * n) x / Real.sqrt (2 * Real.pi))
  else
    min 1 (1 / 2 + gaussPolyInt (2 * n + 1) (-x) / Real.sqrt (2 * Real.pi))

/-- Combined elementary upper bound on `P(N(0,1) > x)`: minimum of Komatsu and degree-`n`
alternating Taylor polynomial (exact to `< 2e-4` for ALL `x : ℝ` at `n = 4`). -/
def gaussTailTight (n : ℕ) (x : ℝ) : ℝ :=
  min (komatsuTail x) (gaussTailPoly n x)

private theorem gaussianReal_Ioc_zero_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (gaussPolyInt (2 * n) x / Real.sqrt (2 * Real.pi))
        ≤ gaussianReal 0 1 (Set.Ioc 0 x)
      ∧ gaussianReal 0 1 (Set.Ioc 0 x)
        ≤ ENNReal.ofReal (gaussPolyInt (2 * n + 1) x / Real.sqrt (2 * Real.pi)) := by
  have heq : gaussianReal 0 1 (Set.Ioc 0 x)
      = ENNReal.ofReal (∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc,
      intervalIntegral.integral_of_le hx]
    simp only [gaussianPDF]
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
      (Eventually.of_forall fun _ => gaussianPDFReal_nonneg 0 1 _)]
  have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t
      = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := fun t => by
    unfold gaussianPDFReal; simp only [NNReal.coe_one, mul_one, sub_zero, div_eq_inv_mul]
    ring_nf
  have hint_eq : (∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t)
      = (∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 / 2))) / Real.sqrt (2 * Real.pi) := by
    simp_rw [hpdf]
    rw [intervalIntegral.integral_const_mul, div_eq_inv_mul]
  have hcont_alt : ∀ N : ℕ, Continuous fun t : ℝ => altExpSum N (t ^ 2 / 2) := fun N => by
    unfold altExpSum; fun_prop
  have hpoly_int : ∀ N : ℕ, (∫ t in (0 : ℝ)..x, altExpSum N (t ^ 2 / 2)) = gaussPolyInt N x :=
    fun N => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_gaussPolyInt N t) ((hcont_alt N).intervalIntegrable 0 x)
    have h0 : gaussPolyInt N 0 = 0 := Finset.sum_eq_zero fun k _ => by simp
    rw [hftc, h0, sub_zero]
  have hcont_exp : Continuous fun t : ℝ => Real.exp (-(t ^ 2 / 2)) := by fun_prop
  have hlo_int : gaussPolyInt (2 * n) x ≤ ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 / 2)) := by
    rw [← hpoly_int (2 * n)]
    exact intervalIntegral.integral_mono_on hx ((hcont_alt (2 * n)).intervalIntegrable 0 x)
      (hcont_exp.intervalIntegrable 0 x) fun t _ => (altExpSum_bounds n (by positivity)).1
  have hhi_int : (∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 / 2))) ≤ gaussPolyInt (2 * n + 1) x := by
    rw [← hpoly_int (2 * n + 1)]
    exact intervalIntegral.integral_mono_on hx (hcont_exp.intervalIntegrable 0 x)
      ((hcont_alt (2 * n + 1)).intervalIntegrable 0 x)
      fun t _ => (altExpSum_bounds n (by positivity)).2
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [heq, hint_eq]
  exact ⟨ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hlo_int hsq.le),
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hhi_int hsq.le)⟩

/-- Alternating-Taylor upper bound on `P(N(0,1) > x)` for all `n : ℕ` and `x : ℝ`. -/
theorem gaussianReal_Ioi_le_gaussTailPoly (n : ℕ) (x : ℝ) :
    gaussianReal 0 1 (Set.Ioi x) ≤ ENNReal.ofReal (gaussTailPoly n x) := by
  unfold gaussTailPoly
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 x ∪ Set.Ioi x := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases htx : t ≤ x; exact Or.inl ⟨ht, htx⟩; exact Or.inr (lt_of_not_ge htx)
      · rintro (⟨h1, _⟩ | h2); exact h1; linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    have hadd : gaussianReal 0 1 (Set.Ioc 0 x) + gaussianReal 0 1 (Set.Ioi x) = 1 / 2 := by
      rw [← measure_union hdisj measurableSet_Ioi, ← hsplit, gaussianReal_Ioi_zero]
    have hlo := (gaussianReal_Ioc_zero_bounds n hx).1
    have hsub : gaussianReal 0 1 (Set.Ioi x) = 1 / 2 - gaussianReal 0 1 (Set.Ioc 0 x) := by
      have hne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
      exact ENNReal.eq_sub_of_add_eq' hne (by rwa [add_comm] at hadd)
    rw [hsub]
    refine (tsub_le_tsub_left hlo (1 / 2)).trans ?_
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]
    rw [hhalf]
    by_cases hp : 0 ≤ gaussPolyInt (2 * n) x / Real.sqrt (2 * Real.pi)
    · rw [← ENNReal.ofReal_sub (1 / 2) hp]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · push Not at hp
      rw [ENNReal.ofReal_eq_zero.mpr hp.le, tsub_zero]
      exact ENNReal.ofReal_le_ofReal
        ((by linarith : (1 / 2 : ℝ) ≤ 1 / 2 - _).trans (le_max_right _ _))
  · rw [ite_eq_right hx]
    have hnx : 0 ≤ -x := by linarith
    have hsplit : Set.Ioi x = Set.Ioc x 0 ∪ Set.Ioi 0 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases ht0 : t ≤ 0; exact Or.inl ⟨ht, ht0⟩; exact Or.inr (lt_of_not_ge ht0)
      · rintro (⟨h1, _⟩ | h2); exact h1; linarith
    have hdisj : Disjoint (Set.Ioc x 0) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    have hsym : gaussianReal 0 1 (Set.Ioc x 0) = gaussianReal 0 1 (Set.Ioc 0 (-x)) := by
      have h1 : gaussianReal 0 1 (Set.Ioc x 0) = gaussianReal 0 1 (Set.Ioo x 0) := by
        have hdiff : Set.Ioc x 0 = Set.Ioo x 0 ∪ {0} := by
          ext t; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with rfl | hlt
            exact Or.inr rfl; exact Or.inl ⟨h1, hlt⟩
          · rintro (⟨h1, h2⟩ | rfl); exact ⟨h1, h2.le⟩; exact ⟨by linarith, le_rfl⟩
        have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
            withDensity_apply _ (measurableSet_singleton 0),
            Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
        refine le_antisymm ?_ (measure_mono Set.Ioo_subset_Ioc_self)
        rw [hdiff]
        exact (measure_union_le (μ := gaussianReal 0 1) _ _).trans (by rw [h0, add_zero])
      have h2 : gaussianReal 0 1 (Set.Ioc 0 (-x)) = gaussianReal 0 1 (Set.Ioo 0 (-x)) := by
        have hdiff : Set.Ioc 0 (-x) = Set.Ioo 0 (-x) ∪ {-x} := by
          ext t; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with rfl | hlt
            exact Or.inr rfl; exact Or.inl ⟨h1, hlt⟩
          · rintro (⟨h1, h2⟩ | rfl); exact ⟨h1, h2.le⟩; exact ⟨by linarith, le_rfl⟩
        have h0 : gaussianReal 0 1 ({-x} : Set ℝ) = 0 := by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
            withDensity_apply _ (measurableSet_singleton (-x)),
            Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
        refine le_antisymm ?_ (measure_mono Set.Ioo_subset_Ioc_self)
        rw [hdiff]
        exact (measure_union_le (μ := gaussianReal 0 1) _ _).trans (by rw [h0, add_zero])
      rw [h1, h2]
      have hmap : Measure.map Neg.neg (gaussianReal 0 1) = gaussianReal 0 1 := by
        have hm := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1 : ℝ)
        rw [mul_zero] at hm
        have hv1 : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = 1 := by
          apply NNReal.eq; norm_num
        rw [hv1] at hm
        have hfn : (Neg.neg : ℝ → ℝ) = fun z => (-1 : ℝ) * z := funext fun z => by ring
        rw [hfn, hm]
      have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) (-x) = Set.Ioo x 0 := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;>
          constructor <;> linarith
      calc gaussianReal 0 1 (Set.Ioo x 0)
          = gaussianReal 0 1 (Neg.neg ⁻¹' Set.Ioo (0 : ℝ) (-x)) := by rw [hpre]
        _ = (Measure.map Neg.neg (gaussianReal 0 1)) (Set.Ioo (0 : ℝ) (-x)) :=
            (Measure.map_apply measurable_neg measurableSet_Ioo).symm
        _ = gaussianReal 0 1 (Set.Ioo (0 : ℝ) (-x)) := by rw [hmap]
    have hhi := (gaussianReal_Ioc_zero_bounds n hnx).2
    have hle_sum : gaussianReal 0 1 (Set.Ioi x)
        ≤ ENNReal.ofReal (1 / 2 + gaussPolyInt (2 * n + 1) (-x) / Real.sqrt (2 * Real.pi)) := by
      rw [hsplit, measure_union hdisj measurableSet_Ioi, hsym, gaussianReal_Ioi_zero]
      have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat]
      rw [hhalf, add_comm]
      have hpos_int : 0 ≤ gaussPolyInt (2 * n + 1) (-x) / Real.sqrt (2 * Real.pi) := by
        by_contra hneg; push Not at hneg
        have hle' := hhi
        rw [ENNReal.ofReal_eq_zero.mpr hneg.le] at hle'
        have hgt0 : 0 < gaussianReal 0 1 (Set.Ioc 0 (-x)) := by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc]
          simp only [gaussianPDF]
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
            (Eventually.of_forall fun _ => gaussianPDFReal_nonneg 0 1 _), ENNReal.ofReal_pos]
          refine (setIntegral_pos_iff_support_of_nonneg_ae
            (Eventually.of_forall fun _ => gaussianPDFReal_nonneg 0 1 _)
            (integrable_gaussianPDFReal 0 1).integrableOn).mpr ?_
          have hsup : Function.support (gaussianPDFReal 0 1) = Set.univ := by
            ext t; simp only [Function.mem_support, Set.mem_univ, iff_true]
            exact (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
          rw [hsup, Set.univ_inter, Real.volume_Ioc]
          exact ENNReal.ofReal_pos.mpr (by linarith)
        exact not_lt_of_ge hle' hgt0
      rw [ENNReal.ofReal_add (by norm_num) hpos_int]
      exact add_le_add le_rfl hhi
    rcases le_total (1 : ℝ) (1 / 2 + gaussPolyInt (2 * n + 1) (-x) / Real.sqrt (2 * Real.pi))
      with h | h
    · rw [min_eq_left h, ENNReal.ofReal_one]; exact prob_le_one
    · rw [min_eq_right h]; exact hle_sum

/-- Tight combined Gaussian upper tail bound (`gaussianReal_Ioi_le_gaussTailTight`). -/
theorem gaussianReal_Ioi_le_gaussTailTight (n : ℕ) (x : ℝ) :
    gaussianReal 0 1 (Set.Ioi x) ≤ ENNReal.ofReal (gaussTailTight n x) := by
  unfold gaussTailTight
  rcases le_total (komatsuTail x) (gaussTailPoly n x) with h | h
  · rw [min_eq_left h]; exact gaussianReal_Ioi_le_komatsuTail x
  · rw [min_eq_right h]; exact gaussianReal_Ioi_le_gaussTailPoly n x

theorem gaussTailTight_nonneg (n : ℕ) (x : ℝ) : 0 ≤ gaussTailTight n x := by
  have h0 := gaussianReal_Ioi_le_gaussTailTight n x
  by_contra hneg; push Not at hneg
  rw [ENNReal.ofReal_eq_zero.mpr hneg.le, nonpos_iff_eq_zero] at h0
  have hpos : 0 < gaussianReal 0 1 (Set.Ioi x) := by
    rw [gaussianReal_Ioi_eq_ofReal_integral x, ENNReal.ofReal_pos]
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ => gaussianPDFReal_nonneg 0 1 _)
      (integrable_gaussianPDFReal 0 1).integrableOn).mpr (by
        have hsup : Function.support (gaussianPDFReal 0 1) = Set.univ := by
          ext t; simp only [Function.mem_support, Set.mem_univ, iff_true]
          exact (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
        rw [hsup, Set.univ_inter, Real.volume_Ioi]; exact ENNReal.zero_lt_top)
  exact hpos.ne' h0

end PolyGaussTail

end Unisono.Solutions.Adaptive.Unified
