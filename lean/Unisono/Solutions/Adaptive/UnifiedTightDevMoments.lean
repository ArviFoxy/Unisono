-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Processes.EpisodeCounts
public import Unisono.Solutions.Adaptive.UnifiedTightDevL2
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

/-!
# Closed-Loop Device `L²` Moments & Bounds (`UnifiedTightDevMoments`)

Completes Sections 3–4 of the device `L²` layer on top of `UnifiedTightDevL2`:

1. **Section 1 (`GaussianPow6AndOddSymmetry`):**
   - Exact 6th moment `lintegral_pow6_gaussianReal_eq` (`= 15` via FTC on
     `-(x^5 + 5*x^3 + 15*x) * exp(-x^2 / 2)`) and `lintegral_pow6_stationaryPath_eq`,
   - Pure Young-inequality `L^6`-to-`L²` window-max bound `lintegral_max_sq_le_sum_pow6` directly
     on `ENNReal` `lintegral` (zero convexity/integrability boilerplate),
   - `lintegral_sq_add_gaussian_odd_le`: exact sign-symmetry orthogonality on `ENNReal` `lintegral`
     (`∫⁻ (a + c * f z)^2 = a^2 + c^2 * ∫⁻ f^2` for odd `f`),
   - `unified_hostRegime_sub_lintegral_le`: exact regime-switch count expectation
     `E[hostRegime h τ_hi - hostRegime h τ_lo] ≤ fpHostSwRateMean * W` for independent `τ_lo ≤ τ_hi`.
2. **Section 2 (`DevErrorComponentMoments`):**
   - Closed-form full-prior `L²` and `L^6` bounds for `qErr`, `gpErr`, `pBias`, and `devBiasStep`,
   - Single-block orthogonal playback error bound `unified_devReportClean_orthog_sq_le`,
   - Window-uniform `gpErr` (`L^6` max), `pBias` (regime-switch-exact), and `devBiasEp`
     long-run window-busy probability (`unified_devBiasEp_window_longRun_le`).
3. **Sibling module `UnifiedTightDevClosedLoop`:**
   - Builds `tightHostStateAt_capRef_kept` and the historical population’s `longRun` `L²`
     bounds for `capDev + capRef` (`fpCapDevL2Sq`) and `outDev` (`fpOutDevL2Sq`) on top of this
     module.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Streaming
open Unisono.Spec.Processes
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (longRun_add_le longRun_const_mul_le fpDevBiasLoad fpDevBiasRate fpDevBiasLoad_nonneg fpDevBiasRate_nonneg unified_devBiasEp_inc_and_jump_le lintegral_exp_of_hasLaw_gaussian hasLaw_hyperCoord_fp lintegral_unified_fst lintegral_unified_regimeExp_eq hasLaw_unified_hyperCoord hasLaw_unified_dynCoord indepFun_unified_hyperCoord indepFun_unified_dynCoord fp_measurable_hostRegime)

variable {H : Type} {R : ℕ}

private theorem longRun_mono_eventually' {f g : Time → ℝ≥0∞} (h : ∀ᶠ T in atTop, f T ≤ g T) :
    longRun f ≤ longRun g :=
  Filter.limsup_le_limsup (h.mono fun _ hT => ENNReal.div_le_div_right hT _)

private theorem longRun_ofReal_linear_add_const_le' (a b : ℝ) :
    longRun (fun T : Time => ENNReal.ofReal (a * T + b)) ≤ ENNReal.ofReal a := by
  have h1 : Tendsto (fun T : Time => ENNReal.ofReal (a + b / T)) atTop (nhds (ENNReal.ofReal a)) := by
    have ht : Tendsto (fun T : Time => a + b / T) atTop (nhds a) := by
      simpa [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)))
    exact (ENNReal.continuous_ofReal.tendsto a).comp ht
  have heq : (fun T : Time => ENNReal.ofReal (a * T + b) / ENNReal.ofReal T)
      =ᶠ[atTop] fun T => ENNReal.ofReal (a + b / T) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    rw [← ENNReal.ofReal_div_of_pos hT, add_div, mul_div_cancel_right₀ a hT.ne']
  exact le_of_eq ((Filter.limsup_congr heq).trans h1.limsup_eq)

private theorem lintegral_finset_sum_meas' {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left hfa, ih hft]

private theorem measurable_hyperRegimeEval' {Z : ℤ → HyperSpace H R → ℝ}
    (hZ : ∀ m : ℤ, Measurable (Z m)) {M : UnifiedSpace H R → ℤ} (hM : Measurable M) :
    Measurable fun p : UnifiedSpace H R => Z (M p) p.1 := by
  have hcur : Measurable fun q : ℤ × HyperSpace H R => Z q.1 q.2 :=
    measurable_from_prod_countable_right fun m => hZ m
  exact hcur.comp (hM.prodMk measurable_fst)

/-! ## Section 1: Exact Gaussian 6th Moment, Young `L^6`-to-`L²` Max, Odd Symmetry & Regime Count -/

section GaussianPow6AndOddSymmetry

private theorem tendsto_poly5_mul_exp_neg_sq_div_two_zero :
    Tendsto (fun x : ℝ => -(x ^ 5 + 5 * x ^ 3 + 15 * x) * Real.exp (-(x ^ 2 / 2))) atTop (nhds 0)
    ∧ Tendsto (fun x : ℝ => -(x ^ 5 + 5 * x ^ 3 + 15 * x) * Real.exp (-(x ^ 2 / 2))) atBot (nhds 0) := by
  have hbound : ∀ x : ℝ, 1 ≤ |x| →
      ‖-(x ^ 5 + 5 * x ^ 3 + 15 * x) * Real.exp (-(x ^ 2 / 2))‖ ≤ 8064 / |x| ^ 3 := by
    intro x hx
    have hxpos : 0 < |x| := by linarith
    have hexp_ge : x ^ 8 / 384 ≤ Real.exp (x ^ 2 / 2) := by
      have hfac := Real.pow_div_factorial_le_exp (x ^ 2 / 2) (by positivity) 4
      have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h4] at hfac
      have hpow : (x ^ 2 / 2) ^ 4 / 24 = x ^ 8 / 384 := by ring
      linarith
    have hinv : Real.exp (-(x ^ 2 / 2)) ≤ 384 / |x| ^ 8 := by
      rw [Real.exp_neg]
      have hx8 : 0 < |x| ^ 8 := pow_pos hxpos 8
      have hxe : |x| ^ 8 / 384 ≤ Real.exp (x ^ 2 / 2) := by
        have hsq : |x| ^ 8 = x ^ 8 := by
          rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]
        rwa [hsq]
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_left hxe (show (0 : ℝ) ≤ 384 / |x| ^ 8 by positivity)
      have h2 : (384 / |x| ^ 8) * (|x| ^ 8 / 384) = 1 := by field_simp [hx8.ne']
      linarith
    have hpoly : |x ^ 5 + 5 * x ^ 3 + 15 * x| ≤ 21 * |x| ^ 5 := by
      have h1 : |x| ≤ |x| ^ 5 := by
        have h2 : |x| ^ 1 ≤ |x| ^ 5 := pow_le_pow_right₀ hx (by norm_num)
        simpa using h2
      have h3 : |x| ^ 3 ≤ |x| ^ 5 := pow_le_pow_right₀ hx (by norm_num)
      have htri : |x ^ 5 + 5 * x ^ 3 + 15 * x| ≤ |x| ^ 5 + 5 * |x| ^ 3 + 15 * |x| := by
        calc |x ^ 5 + 5 * x ^ 3 + 15 * x|
            ≤ |x ^ 5 + 5 * x ^ 3| + |15 * x| := abs_add_le _ _
          _ ≤ (|x ^ 5| + |5 * x ^ 3|) + |15 * x| := by gcongr; exact abs_add_le _ _
          _ = |x| ^ 5 + 5 * |x| ^ 3 + 15 * |x| := by
                rw [abs_pow, abs_mul, abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
                  abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15)]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc |x ^ 5 + 5 * x ^ 3 + 15 * x| * Real.exp (-(x ^ 2 / 2))
        ≤ (21 * |x| ^ 5) * (384 / |x| ^ 8) :=
          mul_le_mul hpoly hinv (Real.exp_pos _).le (by positivity)
      _ = 8064 / |x| ^ 3 := by field_simp [hxpos.ne']; ring
  have htop : Tendsto (fun x : ℝ => 8064 / |x| ^ 3) atTop (nhds 0) := by
    have h3 : Tendsto (fun x : ℝ => |x| ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_abs_atTop_atTop
    exact tendsto_const_nhds.div_atTop h3
  have hbot : Tendsto (fun x : ℝ => 8064 / |x| ^ 3) atBot (nhds 0) := by
    have h3 : Tendsto (fun x : ℝ => |x| ^ 3) atBot atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_abs_atBot_atTop
    exact tendsto_const_nhds.div_atTop h3
  refine ⟨squeeze_zero_norm' ?_ htop, squeeze_zero_norm' ?_ hbot⟩
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact hbound x (hx.trans (le_abs_self x))
  · filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with x hx
    exact hbound x (by rw [abs_of_nonpos (by linarith)]; linarith)

/-- Exact 6th moment of a standard normal variable: `∫⁻ x, ofReal (x^6) ∂N(0,1) = ofReal 15`. -/
theorem lintegral_pow6_gaussianReal_eq :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 6) ∂(gaussianReal 0 1) = ENNReal.ofReal 15 := by
  have hmem6 : MemLp (id : ℝ → ℝ) 6 (gaussianReal 0 1) := memLp_id_gaussianReal 6
  have hint6 : Integrable (fun x : ℝ => x ^ 6) (gaussianReal 0 1) := by
    have hnorm : Integrable (fun x : ℝ => ‖(id : ℝ → ℝ) x‖ ^ (6 : ℝ)) (gaussianReal 0 1) :=
      hmem6.integrable_norm_rpow (by norm_num) (by norm_num)
    refine hnorm.congr (Eventually.of_forall fun x => ?_)
    dsimp only [id]
    rw [Real.norm_eq_abs, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hint6 (Eventually.of_forall fun x => by positivity)]
  congr 1
  have hpdf_int : ∀ f : ℝ → ℝ,
      ∫ x : ℝ, f x ∂(gaussianReal 0 1) = ∫ x : ℝ, gaussianPDFReal 0 1 x * f x := fun f => by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [toReal_gaussianPDF, smul_eq_mul]
  have hint_pdf6 : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ 6) volume := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul₀'
      (measurable_gaussianPDF 0 1).aemeasurable
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at hint6
    refine hint6.congr (Eventually.of_forall fun x => ?_)
    dsimp only; rw [toReal_gaussianPDF, smul_eq_mul]
  have hint_pdf1 : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * (15 : ℝ)) volume :=
    (integrable_gaussianPDFReal 0 1).mul_const 15
  have hdiff_int : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * (x ^ 6 - 15)) volume := by
    have hsub := hint_pdf6.sub hint_pdf1
    refine hsub.congr (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.sub_apply]; ring
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let g : ℝ → ℝ := fun x => c * (-(x ^ 5 + 5 * x ^ 3 + 15 * x) * Real.exp (-(x ^ 2 / 2)))
  have hderiv : ∀ x : ℝ, HasDerivAt g (gaussianPDFReal 0 1 x * (x ^ 6 - 15)) x := fun x => by
    have hp : HasDerivAt (fun t : ℝ => -(t ^ 5 + 5 * t ^ 3 + 15 * t))
        (-(5 * x ^ 4 + 15 * x ^ 2 + 15)) x := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 5) (5 * x ^ 4) x := by
        simpa using hasDerivAt_pow 5 x
      have h20 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have h2 : HasDerivAt (fun t : ℝ => 5 * t ^ 3) (5 * (3 * x ^ 2)) x := h20.const_mul 5
      have h3 : HasDerivAt (fun t : ℝ => 15 * t) 15 x := by
        simpa using (hasDerivAt_id x).const_mul (15 : ℝ)
      have hsum := (h1.add h2).add h3
      convert hsum.neg using 1; ring
    have he : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-x)) x := by
      have hsq : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        convert (h2.div_const 2).neg using 1; ring
      exact hsq.exp
    have hprod := (hp.mul he).const_mul c
    convert hprod using 1
    unfold gaussianPDFReal; dsimp only [c]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    ring
  have ht := tendsto_poly5_mul_exp_neg_sq_div_two_zero
  have hgt_top : Tendsto g atTop (nhds 0) := by
    simpa [g] using ht.1.const_mul c
  have hgt_bot : Tendsto g atBot (nhds 0) := by
    simpa [g] using ht.2.const_mul c
  have hzero : ∫ x : ℝ, gaussianPDFReal 0 1 x * (x ^ 6 - 15) = 0 := by
    have hftc := integral_of_hasDerivAt_of_tendsto hderiv hdiff_int hgt_bot hgt_top
    linarith
  have hone : ∫ x : ℝ, gaussianPDFReal 0 1 x = 1 := by
    have h1 := hpdf_int (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
    exact h1.symm
  rw [hpdf_int]
  have hlin : ∫ x : ℝ, gaussianPDFReal 0 1 x * (x ^ 6 - 15)
      = (∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ 6) - (∫ x : ℝ, gaussianPDFReal 0 1 x * 15) := by
    rw [← integral_sub hint_pdf6 hint_pdf1]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [integral_mul_const, hone, one_mul] at hlin
  linarith

/-- Exact 6th moment of a stationary Gaussian process sample at any time `t`. -/
theorem lintegral_pow6_stationaryPath_eq {σ τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∫⁻ y : ℝ≥0 → ℝ, ENNReal.ofReal ((stationaryPath σ τ y t) ^ 6) ∂(stationaryLaw σ τ)
      = ENNReal.ofReal (15 * σ ^ 6) := by
  have hG := (isGaussianProcess_stationaryPath σ hτ).hasGaussianLaw_eval t
  have hL2 : MemLp (fun y => stationaryPath σ τ y t) 2 (stationaryLaw σ τ) := hG.memLp_two
  have hmean : ∫ y, stationaryPath σ τ y t ∂(stationaryLaw σ τ) = 0 := integral_stationaryPath σ hτ t
  have hvar : variance (fun y => stationaryPath σ τ y t) (stationaryLaw σ τ) = σ ^ 2 := by
    have h2 := covariance_stationaryPath σ hτ t t
    rw [covariance_self hL2.aemeasurable] at h2
    simpa using h2
  have hlaw : HasLaw (fun y => stationaryPath σ τ y t)
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (stationaryLaw σ τ) := by
    refine ⟨((measurable_stationaryPath_uncurry σ τ).comp
      (measurable_id.prodMk measurable_const)).aemeasurable, ?_⟩
    rw [hG.map_eq_gaussianReal, hmean, hvar]
    congr 1; ext; exact max_eq_left (sq_nonneg σ)
  have hmeas : Measurable fun y : ℝ≥0 → ℝ => stationaryPath σ τ y t :=
    (measurable_stationaryPath_uncurry σ τ).comp (measurable_id.prodMk measurable_const)
  have hmap := lintegral_map (μ := stationaryLaw σ τ)
    (f := fun z : ℝ => ENNReal.ofReal (z ^ 6)) (by fun_prop) hmeas
  rw [hlaw.map_eq] at hmap; rw [← hmap]
  have hscale : Measure.map (fun z : ℝ => σ * z) (gaussianReal 0 1)
      = gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1; apply NNReal.eq; change σ ^ 2 * 1 = σ ^ 2; ring
  have hmap2 := lintegral_map (μ := gaussianReal 0 1)
    (f := fun z : ℝ => ENNReal.ofReal (z ^ 6)) (g := fun z : ℝ => σ * z) (by fun_prop) (by fun_prop)
  rw [hscale] at hmap2; rw [hmap2]
  have hrew : ∀ z : ℝ, ENNReal.ofReal ((σ * z) ^ 6)
      = ENNReal.ofReal (σ ^ 6) * ENNReal.ofReal (z ^ 6) := fun z => by
    rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hrew]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_pow6_gaussianReal_eq,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Pure algebraic Young inequality for `p = 3`: `x ≤ (2 / 3) * λ + (1 / 3) * x^3 / λ^2`. -/
theorem real_le_young_cube {x lam : ℝ} (hx : 0 ≤ x) (hlam : 0 < lam) :
    x ≤ (2 / 3 : ℝ) * lam + (1 / 3 : ℝ) * (x ^ 3 / lam ^ 2) := by
  have hcube : 0 ≤ (x - lam) ^ 2 * (x + 2 * lam) := mul_nonneg (sq_nonneg _) (by linarith)
  have hmul : 3 * lam ^ 2 * x ≤ 2 * lam ^ 3 + x ^ 3 := by nlinarith
  have hpos : 0 < 3 * lam ^ 2 := by positivity
  rw [show (2 / 3 : ℝ) * lam + (1 / 3 : ℝ) * (x ^ 3 / lam ^ 2)
      = (2 * lam ^ 3 + x ^ 3) / (3 * lam ^ 2) by field_simp [hlam.ne']]
  exact (le_div_iff₀ hpos).mpr (by linarith)

/-- **Pure Young-inequality `L^6`-to-`L²` finite-window maximum bound on `ENNReal` `lintegral`:**
for any finite set `S`, if each `f i` has `∫⁻ ofReal ((f i)^6) ≤ ofReal B`, then
`∫⁻ ofReal (sup_{i ∈ S} (f i)^2) ≤ ofReal ((S.card * B) ^ (1 / 3))` — zero `ConvexOn`,
zero `Integrable` proofs, works directly on `ENNReal`! -/
theorem lintegral_finset_max_sq_le_pow6 {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (S : Finset ι) {f : ι → Ω → ℝ}
    (hf_m : ∀ i ∈ S, Measurable (f i)) {B : ℝ} (hB : 0 < B)
    (hf6 : ∀ i ∈ S, ∫⁻ ω, ENNReal.ofReal ((f i ω) ^ 6) ∂P ≤ ENNReal.ofReal B)
    {M : Ω → ℝ} (_hM_m : Measurable M) (hM_nn : ∀ ω, 0 ≤ M ω)
    (hM_le : ∀ ω, (M ω) ^ 3 ≤ ∑ i ∈ S, (f i ω) ^ 6) :
    ∫⁻ ω, ENNReal.ofReal (M ω) ∂P
      ≤ ENNReal.ofReal (((S.card : ℝ) * B) ^ (1 / 3 : ℝ)) := by
  by_cases hS : S = ∅
  · subst hS
    have hM0 : ∀ ω, M ω = 0 := fun ω => by
      have h1 := hM_le ω; simp only [Finset.sum_empty] at h1
      have h2 := hM_nn ω
      by_contra hne
      have hpos : 0 < M ω := lt_of_le_of_ne h2 (Ne.symm hne)
      have h3 : 0 < (M ω) ^ 3 := pow_pos hpos 3
      linarith
    simp [hM0]
  have hSc : 0 < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS))
  set tot : ℝ := (S.card : ℝ) * B
  have htot : 0 < tot := mul_pos hSc hB
  set lam : ℝ := tot ^ (1 / 3 : ℝ)
  have hlam : 0 < lam := Real.rpow_pos_of_pos htot _
  have hlam3 : lam ^ 3 = tot := by
    dsimp only [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul htot.le]
    norm_num
  have hpt : ∀ ω, ENNReal.ofReal (M ω)
      ≤ ENNReal.ofReal ((2 / 3 : ℝ) * lam)
        + ENNReal.ofReal ((1 / 3 : ℝ) / lam ^ 2)
          * ∑ i ∈ S, ENNReal.ofReal ((f i ω) ^ 6) := fun ω => by
    have hy := real_le_young_cube (hM_nn ω) hlam
    have hsum_nn : 0 ≤ ∑ i ∈ S, (f i ω) ^ 6 := Finset.sum_nonneg fun _ _ => by positivity
    have h1 : M ω ≤ (2 / 3 : ℝ) * lam + ((1 / 3 : ℝ) / lam ^ 2) * ∑ i ∈ S, (f i ω) ^ 6 := by
      have h2 := hM_le ω
      have h3 : (1 / 3 : ℝ) * ((M ω) ^ 3 / lam ^ 2)
          ≤ ((1 / 3 : ℝ) / lam ^ 2) * ∑ i ∈ S, (f i ω) ^ 6 := by
        rw [show (1 / 3 : ℝ) * ((M ω) ^ 3 / lam ^ 2) = ((1 / 3 : ℝ) / lam ^ 2) * (M ω) ^ 3 by ring]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (show 0 ≤ (1 / 3 : ℝ) / lam ^ 2 by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  have hmSum : Measurable fun ω => ∑ i ∈ S, ENNReal.ofReal ((f i ω) ^ 6) :=
    Finset.measurable_sum S fun i hi => ENNReal.measurable_ofReal.comp ((hf_m i hi).pow_const 6)
  calc ∫⁻ ω, ENNReal.ofReal (M ω) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal ((2 / 3 : ℝ) * lam)
          + ENNReal.ofReal ((1 / 3 : ℝ) / lam ^ 2)
            * ∑ i ∈ S, ENNReal.ofReal ((f i ω) ^ 6)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal ((2 / 3 : ℝ) * lam)
          + ENNReal.ofReal ((1 / 3 : ℝ) / lam ^ 2)
            * ∑ i ∈ S, ∫⁻ ω, ENNReal.ofReal ((f i ω) ^ 6) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hmSum,
            lintegral_finset_sum_meas' P S (fun i ω => ENNReal.ofReal ((f i ω) ^ 6)) fun i hi =>
              ENNReal.measurable_ofReal.comp ((hf_m i hi).pow_const 6)]
    _ ≤ ENNReal.ofReal ((2 / 3 : ℝ) * lam)
          + ENNReal.ofReal ((1 / 3 : ℝ) / lam ^ 2) * ∑ _i ∈ S, ENNReal.ofReal B := by
          gcongr with i hi; exact hf6 i hi
    _ = ENNReal.ofReal ((2 / 3 : ℝ) * lam)
          + ENNReal.ofReal ((1 / 3 : ℝ) / lam ^ 2) * ENNReal.ofReal tot := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal lam := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [← hlam3]; field_simp [hlam.ne']; ring

/-- Exact symmetry of standard Gaussian `lintegral` under negation `x ↦ -x`. -/
theorem lintegral_neg_gaussianReal_eq {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : ℝ, g (-x) ∂(gaussianReal 0 1) = ∫⁻ x : ℝ, g x ∂(gaussianReal 0 1) := by
  have hg_neg : Measurable fun x : ℝ => g (-x) := hg.comp measurable_neg
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable hg_neg.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable hg.aemeasurable]
  have hpdf_even : ∀ x : ℝ, gaussianPDF 0 1 x = gaussianPDF 0 1 (-x) := fun x => by
    unfold gaussianPDF gaussianPDFReal; simp
  have hrew : (fun x : ℝ => (gaussianPDF 0 1 * fun y => g (-y)) x)
      = fun x => (fun y => gaussianPDF 0 1 y * g y) (-x) := funext fun x => by
    simp only [Pi.mul_apply]; rw [hpdf_even x]
  rw [hrew]
  have hmap := lintegral_map (μ := (volume : Measure ℝ))
    (f := fun y => gaussianPDF 0 1 y * g y) ((measurable_gaussianPDF 0 1).mul hg) measurable_neg
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
  simpa only [Pi.mul_apply] using hmap.symm

/-- **Sign-symmetry orthogonality directly on `ENNReal` `lintegral`:**
for any odd a.e. function `f` under `N(0, 1)` with `∫⁻ ofReal (f^2) ≤ ofReal M`,
`∫⁻ z, ofReal ((a + c * f z)^2) ∂N(0,1) ≤ ofReal (a^2) + ofReal (c^2) * ofReal M`!
Uses `2 * (a^2 + b^2) = (a + b)^2 + (a - b)^2`, requiring ZERO `Integrable` proofs! -/
theorem lintegral_sq_add_gaussian_odd_le {a c M : ℝ} {f : ℝ → ℝ}
    (hf_m : Measurable f) (hf_odd : ∀ᵐ z ∂(gaussianReal 0 1), f (-z) = -f z)
    (hM : ∫⁻ z : ℝ, ENNReal.ofReal ((f z) ^ 2) ∂(gaussianReal 0 1) ≤ ENNReal.ofReal M) :
    ∫⁻ z : ℝ, ENNReal.ofReal ((a + c * f z) ^ 2) ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal (a ^ 2) + ENNReal.ofReal (c ^ 2) * ENNReal.ofReal M := by
  have hgp_m : Measurable fun z : ℝ => ENNReal.ofReal ((a + c * f z) ^ 2) := by fun_prop
  have hsym : ∫⁻ z : ℝ, ENNReal.ofReal ((a - c * f z) ^ 2) ∂(gaussianReal 0 1)
      = ∫⁻ z : ℝ, ENNReal.ofReal ((a + c * f z) ^ 2) ∂(gaussianReal 0 1) := by
    rw [← lintegral_neg_gaussianReal_eq hgp_m]
    refine lintegral_congr_ae (hf_odd.mono fun z hz => ?_)
    dsimp only; rw [hz]; congr 1; ring
  have h2eq : (2 : ℝ≥0∞) * ∫⁻ z : ℝ, ENNReal.ofReal ((a + c * f z) ^ 2) ∂(gaussianReal 0 1)
      = (2 : ℝ≥0∞) * (ENNReal.ofReal (a ^ 2)
          + ENNReal.ofReal (c ^ 2) * ∫⁻ z : ℝ, ENNReal.ofReal ((f z) ^ 2) ∂(gaussianReal 0 1)) := by
    calc (2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal ((a + c * f z) ^ 2) ∂(gaussianReal 0 1)
        = (∫⁻ z, ENNReal.ofReal ((a + c * f z) ^ 2) ∂(gaussianReal 0 1))
            + (∫⁻ z, ENNReal.ofReal ((a - c * f z) ^ 2) ∂(gaussianReal 0 1)) := by
              rw [two_mul, hsym]
      _ = ∫⁻ z, (ENNReal.ofReal ((a + c * f z) ^ 2)
            + ENNReal.ofReal ((a - c * f z) ^ 2)) ∂(gaussianReal 0 1) :=
              (lintegral_add_left hgp_m _).symm
      _ = ∫⁻ z, (2 : ℝ≥0∞) * (ENNReal.ofReal (a ^ 2)
            + ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ((f z) ^ 2)) ∂(gaussianReal 0 1) := by
              refine lintegral_congr fun z => ?_
              rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
                ← ENNReal.ofReal_mul (sq_nonneg c),
                ← ENNReal.ofReal_add (sq_nonneg a) (by positivity),
                ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
      _ = (2 : ℝ≥0∞) * (ENNReal.ofReal (a ^ 2)
            + ENNReal.ofReal (c ^ 2) * ∫⁻ z, ENNReal.ofReal ((f z) ^ 2) ∂(gaussianReal 0 1)) := by
              have hmf2 : Measurable fun z : ℝ => ENNReal.ofReal ((f z) ^ 2) := by fun_prop
              have hm_in : Measurable fun z : ℝ =>
                  ENNReal.ofReal (a ^ 2) + ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ((f z) ^ 2) :=
                measurable_const.add (measurable_const.mul hmf2)
              rw [lintegral_const_mul _ hm_in, lintegral_add_left measurable_const,
                lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hmf2]
  have h1 : ∫⁻ z : ℝ, ENNReal.ofReal ((a + c * f z) ^ 2) ∂(gaussianReal 0 1)
      = ENNReal.ofReal (a ^ 2)
        + ENNReal.ofReal (c ^ 2) * ∫⁻ z : ℝ, ENNReal.ofReal ((f z) ^ 2) ∂(gaussianReal 0 1) :=
    (ENNReal.mul_right_inj two_ne_zero (by simp)).mp h2eq
  rw [h1]; gcongr

/-- Moment of the Poisson intensity before observing a host or link. -/
def switchMoment (law : Unisono.Spec.Scale ℝ) (n : ℕ) : ℝ :=
  Real.exp ((n : ℝ) * Real.log law.median + ((n : ℝ) * law.logSd)^2 / 2)

theorem switchMoment_pos (law : Unisono.Spec.Scale ℝ) (n : ℕ) :
    0 < switchMoment law n := Real.exp_pos _

theorem switchMoment_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (law : Unisono.Spec.Scale ℝ) {z : Ω → ℝ} (hz : HasLaw z (gaussianReal 0 1) μ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (PathSample.logNorm (Real.log law.median) law.logSd (z ω) ^ n) ∂μ =
      ENNReal.ofReal (switchMoment law n) := by
  let f := fun x : ℝ => ENNReal.ofReal (Real.exp (Real.log law.median + law.logSd * x) ^ n)
  have hm : Measurable f := by unfold f; fun_prop
  exact (hz.lintegral_comp hm.aemeasurable).trans (logNorm_lintegral_pow_eq _ _ n)

set_option linter.concreteInstances false in
def fpHostSwRateMean [population : WorldPrior ℝ] : ℝ := switchMoment population.hostSwitchRate 1

set_option linter.concreteInstances false in
theorem fpHostSwRateMean_nonneg [population : WorldPrior ℝ] : 0 ≤ fpHostSwRateMean :=
  (switchMoment_pos population.hostSwitchRate 1).le

/-- First and second moments of the number of regimes touched in a fixed window. -/
def regimeCountMean (law : Unisono.Spec.Scale ℝ) (W : ℝ) : ℝ :=
  1 + switchMoment law 1 * W

def regimeCountSecond (law : Unisono.Spec.Scale ℝ) (W : ℝ) : ℝ :=
  1 + 3 * switchMoment law 1 * W + switchMoment law 2 * W ^ 2

theorem regimeCountMoments_real (law : Unisono.Spec.Scale ℝ) (W : ℝ) :
    regimeCountMoments law W = (regimeCountMean law W, regimeCountSecond law W) := by
  have two : (sQ 2 1 : ℝ) = 2 := by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num
  have three : (sQ 3 1 : ℝ) = 3 := by change ((3 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 3; norm_num
  unfold regimeCountMoments
  simp only [two, three]
  have mean : scaleDrawK law (sDiv law.logSd 2) = switchMoment law 1 := by
    change Real.exp (Real.log law.median + law.logSd * (law.logSd / 2)) = _
    unfold switchMoment
    push_cast
    congr 1
    ring
  have second : squared (scaleDrawK law law.logSd) = switchMoment law 2 := by
    change Real.exp (Real.log law.median + law.logSd * law.logSd) *
      Real.exp (Real.log law.median + law.logSd * law.logSd) = _
    rw [← Real.exp_add]
    unfold switchMoment
    push_cast
    congr 1
    ring
  rw [mean, second]
  exact Prod.ext rfl (show 1 + 3 * (switchMoment law 1 * W) + switchMoment law 2 * (W * W) =
    regimeCountSecond law W by unfold regimeCountSecond; ring)

theorem lintegral_regimeIdx_sub_eq' {lam s t : ℝ} (hlam : 0 ≤ lam) (hst : s ≤ t) :
    ∫⁻ c, ENNReal.ofReal ((regimeIdx (pausedPath c) lam t - regimeIdx (pausedPath c) lam s : ℤ) : ℝ)
        ∂cellsLaw 1 (Measure.dirac 1)
      = ENNReal.ofReal (lam * (t - s)) := by
  rw [← Unisono.Solutions.Adaptive.Unified.cellsLaw_dirac_one_regimeIdx_sub_lintegral hlam hst]
  refine lintegral_congr fun c => ?_
  have hle : regimeIdx (pausedPath c) lam s ≤ regimeIdx (pausedPath c) lam t :=
    Int.floor_mono (pausedPath_monotone c (mul_le_mul_of_nonneg_left hst hlam))
  rw [← ENNReal.ofReal_natCast, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hle)]

set_option linter.concreteInstances false in
/-- **Expected host regime-switch count on an independent random interval `[τ_lo, τ_hi]` of width `≤ W`:**
`∫⁻ p, ofReal ((hostRegime h (τ_hi p) - hostRegime h (τ_lo p) : ℤ) : ℝ) ≤ ofReal (fpHostSwRateMean * W)`. -/
theorem unified_hostRegime_sub_lintegral_le [population : WorldPrior ℝ] (h : H) {τ_lo τ_hi : UnifiedSpace H R → Time}
    (hlo_m : Measurable τ_lo) (hhi_m : Measurable τ_hi)
    {W : ℝ} (hle : ∀ p, τ_lo p ≤ τ_hi p) (hwid : ∀ p, τ_hi p - τ_lo p ≤ W)
    (hlo_noSw : ∀ θ₁ θ₂ ω, (∀ c ≠ .swHostCells h, θ₁ c = θ₂ c) → τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhi_noSw : ∀ θ₁ θ₂ ω, (∀ c ≠ .swHostCells h, θ₁ c = θ₂ c) → τ_hi (θ₁, ω) = τ_hi (θ₂, ω)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        ((PathSample.hostRegime (extractHyper p.1) h (τ_hi p)
          - PathSample.hostRegime (extractHyper p.1) h (τ_lo p) : ℤ) : ℝ) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpHostSwRateMean * W) := by
  let Z : UnifiedSpace H R → ℝ × ℝ × ℝ := fun p =>
    (PathSample.hostSwRate (extractHyper p.1) h, τ_lo p, τ_hi p)
  have hlam_m : Measurable fun p : UnifiedSpace H R => PathSample.hostSwRate (extractHyper p.1) h := by
    unfold PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord
    dsimp only; fun_prop
  have hZ_m : Measurable Z := hlam_m.prodMk (hlo_m.prodMk hhi_m)
  have hsw_m : Measurable fun p : UnifiedSpace H R => p.1 (.swHostCells h) :=
    (measurable_pi_apply (HyperCoord.swHostCells h : HyperCoord H R)).comp measurable_fst
  have hind : IndepFun Z (fun p : UnifiedSpace H R => p.1 (.swHostCells h)) unifiedMeasure :=
    indepFun_unified_hyperCoord (.swHostCells h) ⟨default⟩ hZ_m fun θ₁ θ₂ ω hne' => by
      have hlam_eq : PathSample.hostSwRate (extractHyper θ₁) h
          = PathSample.hostSwRate (extractHyper θ₂) h := by
        unfold PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord
        dsimp only; rw [hne' (.swHostRateG h) (by simp)]
      exact Prod.ext hlam_eq (Prod.ext (hlo_noSw θ₁ θ₂ ω hne') (hhi_noSw θ₁ θ₂ ω hne'))
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hZ_m.aemeasurable hsw_m.aemeasurable).mp hind
  rw [(hasLaw_unified_hyperCoord (.swHostCells h)).map_eq] at hmap
  change unifiedMeasure.map (fun p => (Z p, p.1 (.swHostCells h)))
    = (unifiedMeasure.map Z).prod (cellsLaw 1 (Measure.dirac (1 : ℝ))) at hmap
  let F : (ℝ × ℝ × ℝ) × Cells → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ((regimeIdx (pausedPath q.2) q.1.1 q.1.2.2
      - regimeIdx (pausedPath q.2) q.1.1 q.1.2.1 : ℤ) : ℝ)
  have hF_m : Measurable F := by
    have h1 : Measurable fun q : (ℝ × ℝ × ℝ) × Cells =>
        regimeIdx (pausedPath q.2) q.1.1 q.1.2.2 :=
      Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).mul
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
    have h2 : Measurable fun q : (ℝ × ℝ × ℝ) × Cells =>
        regimeIdx (pausedPath q.2) q.1.1 q.1.2.1 :=
      Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).mul
          (measurable_fst.comp (measurable_snd.comp measurable_fst)))))
    exact ENNReal.measurable_ofReal.comp
      ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (h1.sub h2))
  have h1 := lintegral_map (μ := unifiedMeasure) hF_m (hZ_m.prodMk hsw_m)
  rw [hmap, lintegral_prod _ hF_m.aemeasurable] at h1
  change ∫⁻ p, F (Z p, p.1 (.swHostCells h)) ∂unifiedMeasure ≤ _
  rw [← h1]
  have hS_m : MeasurableSet {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 - q.2.1 ≤ W} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).inter
        (measurableSet_le ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd))
          measurable_const))
  have hae : ∀ᵐ q ∂(unifiedMeasure.map Z), 0 ≤ q.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 - q.2.1 ≤ W := by
    rw [ae_map_iff hZ_m.aemeasurable hS_m]
    exact Eventually.of_forall fun p =>
      ⟨(PathSample.logNorm_pos _ _ _).le, hle p, hwid p⟩
  have h2 : ∫⁻ q : ℝ × ℝ × ℝ, (∫⁻ c : Cells, F (q, c) ∂cellsLaw 1 (Measure.dirac 1))
        ∂(unifiedMeasure.map Z)
      ≤ ∫⁻ q : ℝ × ℝ × ℝ, ENNReal.ofReal (q.1 * W) ∂(unifiedMeasure.map Z) := by
    refine lintegral_mono_ae (hae.mono fun ⟨lam, s, t⟩ ⟨hlam, hst, hstW⟩ => ?_)
    dsimp only [F]
    rw [lintegral_regimeIdx_sub_eq' hlam hst]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hstW hlam)
  refine h2.trans ?_
  rw [lintegral_map (f := fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (q.1 * W))
    (ENNReal.measurable_ofReal.comp (measurable_fst.mul_const W)) hZ_m]
  have hmean : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (PathSample.hostSwRate (extractHyper p.1) h)
      ∂unifiedMeasure = ENNReal.ofReal fpHostSwRateMean := by
    have hz : HasLaw (fun p : UnifiedSpace H R => (p.1 (.swHostRateG h) : ℝ))
        (gaussianReal 0 1) unifiedMeasure := hasLaw_unified_hyperCoord _
    have me := switchMoment_eq population.hostSwitchRate hz 1
    simp only [pow_one] at me
    exact me
  change ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (PathSample.hostSwRate (extractHyper p.1) h * W)
    ∂unifiedMeasure ≤ _
  have hn : ∀ p : UnifiedSpace H R, 0 ≤ PathSample.hostSwRate (extractHyper p.1) h :=
    fun _ => (PathSample.logNorm_pos _ _ _).le
  simp_rw [ENNReal.ofReal_mul (hn _)]
  rw [lintegral_mul_const _ hlam_m.ennreal_ofReal, hmean, ENNReal.ofReal_mul fpHostSwRateMean_nonneg]

end GaussianPow6AndOddSymmetry

/-! ## Section 2: Full-Prior `L²` / `L^6` Moments of All Device Report Error Components -/

section DevErrorComponentMoments

/-- Exact full-prior `L²` bound on uniform device quantization error `qErr²` (`(0.321 ms)²`). -/
def fpDevQErrSq : ℝ := (1 / 4000 : ℝ) ^ 2 * Real.exp (1 / 2)

/-- Exact full-prior `L²` bound on single-block `gpErr²` (`(0.319 ms)²`). -/
def fpDevGpErrSq : ℝ := (1 / 10000 : ℝ) ^ 2 * Real.exp (58 / 25)

/-- Exact full-prior 6th moment bound on `gpErr^6` (`(0.690 ms)^6`). -/
def fpDevGpErrPow6 : ℝ := 15 * (1 / 10000 : ℝ) ^ 6 * Real.exp (222 / 25)

/-- Exact full-prior `L²` bound on `pBias²` (`≈ 7.07e-5`, dimensionless). -/
def fpDevPBiasSq : ℝ := (1 / 200 : ℝ) ^ 2 * Real.exp (26 / 25)

set_option linter.concreteInstances false in
/-- The magnitude draw is independent of sign and episode activity. -/
def fpDevBiasAmpSq [WorldPrior ℝ] : ℝ := Unisono.Solutions.Adaptive.Unified.biasAmplitudeSq

theorem fpDevQErrSq_pos : 0 < fpDevQErrSq := by unfold fpDevQErrSq; positivity
theorem fpDevGpErrSq_pos : 0 < fpDevGpErrSq := by unfold fpDevGpErrSq; positivity
theorem fpDevGpErrPow6_pos : 0 < fpDevGpErrPow6 := by unfold fpDevGpErrPow6; positivity
theorem fpDevPBiasSq_pos : 0 < fpDevPBiasSq := by unfold fpDevPBiasSq; positivity
set_option linter.concreteInstances false in
theorem fpDevBiasAmpSq_pos [p : WorldPrior ℝ] [TimingSupport p] : 0 < fpDevBiasAmpSq :=
  Unisono.Solutions.Adaptive.Unified.fpDevBias_pos.2.2.2

/-- Time-independent uniform envelope for `|qErr|` on device `x`. -/
def devQErrEnv (p : UnifiedSpace H R) (x : Option (Fin R)) : ℝ :=
  (1 / 4000 : ℝ) * Real.exp ((1 / 2 : ℝ) * p.1 (.devQuantStepG x))

theorem devQErrEnv_nonneg (p : UnifiedSpace H R) (x : Option (Fin R)) :
    0 ≤ devQErrEnv p x := by unfold devQErrEnv; positivity

theorem abs_devQErr_le_env (p : UnifiedSpace H R) (x : Option (Fin R)) (t : Time) :
    let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) ((extractHyper p.1) (.devQuantStepG x))
    |qStep * (Int.fract (t / qStep + (extractDyn p.2) (.devQuantU x 0)) - 1 / 2)|
      ≤ devQErrEnv p x := by
  intro qStep
  rw [abs_mul, abs_of_pos (PathSample.logNorm_pos _ _ _)]
  have hfr : |Int.fract (t / qStep + (extractDyn p.2) (.devQuantU x 0)) - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;>
      linarith [Int.fract_nonneg (t / qStep + (extractDyn p.2) (.devQuantU x 0)),
        Int.fract_lt_one (t / qStep + (extractDyn p.2) (.devQuantU x 0))]
  refine (mul_le_mul_of_nonneg_left hfr (PathSample.logNorm_pos _ _ _).le).trans_eq ?_
  change Real.exp (Real.log (1 / 2000) + (1 / 2 : ℝ) * p.1 (.devQuantStepG x)) * (1 / 2)
    = (1 / 4000 : ℝ) * Real.exp ((1 / 2 : ℝ) * p.1 (.devQuantStepG x))
  rw [Real.exp_add, Real.exp_log (by norm_num)]; ring

theorem unified_devQErrEnv_sq_lintegral_eq (x : Option (Fin R)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((devQErrEnv p x) ^ 2) ∂unifiedMeasure
      = ENNReal.ofReal fpDevQErrSq := by
  have hrew : (fun p : UnifiedSpace H R => ENNReal.ofReal ((devQErrEnv p x) ^ 2))
      = fun p => ENNReal.ofReal ((1 / 4000 : ℝ) ^ 2)
        * ENNReal.ofReal (Real.exp (1 * p.1 (.devQuantStepG x))) := funext fun p => by
    unfold devQErrEnv
    rw [mul_pow, ← Real.exp_natCast_mul, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2; push_cast; ring
  rw [hrew, lintegral_const_mul _ (by fun_prop),
    lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (1 * θ (.devQuantStepG x)))) (by fun_prop),
    lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.devQuantStepG x)) 1,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; unfold fpDevQErrSq; norm_num

/-- Device GP report error at time `t`. -/
def devGpErrAt (dep : Deployment H R) (x : Option (Fin R)) (t : Time) (p : UnifiedSpace H R) : ℝ :=
  let h := PathSample.devHost dep x
  let m := PathSample.hostRegime (extractHyper p.1) h t
  let repStd := PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) ((extractHyper p.1) (.devRegimeParam x 2 m))
  let repVol := sigmoid (-1 / 2 + (1 / 2) * (extractHyper p.1) (.devRegimeParam x 3 m))
  let repTime := PathSample.logNorm (Real.log 2) (3 / 5) ((extractHyper p.1) (.devReportTimeG x))
  repStd * Real.exp (repVol * Real.tanh (PathSample.devGP (extractHyper p.1) x 1 t))
    * (extractDyn p.2) (.devReportGP x) (t / repTime)

/-- Exact full-prior 6th moment bound on `devGpErrAt dep x (τ p) p` at ANY random time `τ`
independent of `devReportGP x` and `devRegimeParam x 2 _`. -/
theorem unified_devGpErr_pow6_le (dep : Deployment H R) (x : Option (Fin R))
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noGP : ∀ θ ω₁ ω₂, (∀ d ≠ .devReportGP x, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂))
    (hτ_noG2 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 2 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((devGpErrAt dep x (τ p) p) ^ 6) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevGpErrPow6 := by
  set h := PathSample.devHost dep x
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let U : UnifiedSpace H R → ℝ := fun p =>
    τ p / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x))
  have hU_m : Measurable U := by
    unfold U PathSample.logNorm
    have : Measurable fun p : UnifiedSpace H R => p.1 (.devReportTimeG x) :=
      (measurable_pi_apply (HyperCoord.devReportTimeG x : HyperCoord H R)).comp measurable_fst
    fun_prop
  let A6 : UnifiedSpace H R → ℝ := fun p =>
    (1 / 10000 : ℝ) ^ 6 * Real.exp (6 + (12 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p)))
  have hA6_m : Measurable A6 := by
    have hg := measurable_hyperRegimeEval'
      (Z := fun m θ => θ (.devRegimeParam x 2 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 2 m : HyperCoord H R)) hM_m
    exact (((hg.const_mul (12 / 5 : ℝ)).const_add (6 : ℝ)).exp).const_mul ((1 / 10000 : ℝ) ^ 6)
  have hpt : ∀ p, ENNReal.ofReal ((devGpErrAt dep x (τ p) p) ^ 6)
      ≤ ENNReal.ofReal (A6 p * (stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)) ^ 6) := fun p => by
    refine ENNReal.ofReal_le_ofReal ?_
    unfold devGpErrAt
    rw [mul_pow, mul_pow]
    have hst := Unisono.Solutions.Adaptive.Unified.sigmoid_mul_tanh_le_one
      (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 (M p)))
      (PathSample.devGP (extractHyper p.1) x 1 (τ p))
    have h1 : (PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (p.1 (.devRegimeParam x 2 (M p)))) ^ 6
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 (M p)))
              * Real.tanh (PathSample.devGP (extractHyper p.1) x 1 (τ p))) ^ 6
        ≤ A6 p := by
      dsimp only [PathSample.logNorm, A6]
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; push_cast
      have hrew : (1 / 10000 : ℝ) ^ 6 * Real.exp (6 + (12 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p)))
          = Real.exp (6 * Real.log (1 / 10000) + 6 + (12 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p))) := by
        rw [show (1 / 10000 : ℝ) ^ 6 = Real.exp (6 * Real.log (1 / 10000)) by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.exp_log (by norm_num)],
          ← Real.exp_add]; congr 1; ring
      rw [hrew]; exact Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  refine (lintegral_mono hpt).trans_eq ?_
  have hmGP : Measurable fun p : UnifiedSpace H R => p.2 (.devReportGP x) :=
    (measurable_pi_apply (DynCoord.devReportGP x : DynCoord H R)).comp measurable_snd
  have hindGP : IndepFun (fun p => (A6 p, U p))
      (fun p : UnifiedSpace H R => p.2 (.devReportGP x)) unifiedMeasure :=
    indepFun_unified_dynCoord (.devReportGP x) ⟨fun _ => 0⟩ (hA6_m.prodMk hU_m)
      fun θ ω₁ ω₂ hne' => by
      have hτ_eq := hτ_noGP θ ω₁ ω₂ hne'
      have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hτ_eq]
      exact Prod.ext (by dsimp only [A6]; rw [hM_eq]) (by dsimp only [U]; rw [hτ_eq])
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hA6_m.prodMk hU_m).aemeasurable
    hmGP.aemeasurable).mp hindGP
  rw [(hasLaw_unified_dynCoord (.devReportGP x)).map_eq] at hmap
  change unifiedMeasure.map (fun p => ((A6 p, U p), p.2 (.devReportGP x)))
    = (unifiedMeasure.map fun p => (A6 p, U p)).prod (stationaryLaw 1 1) at hmap
  let F : (ℝ × ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (q.1.1 * (stationaryPath 1 1 q.2 q.1.2) ^ 6)
  have hF_m : Measurable F :=
    ENNReal.measurable_ofReal.comp ((measurable_fst.comp measurable_fst).mul
      (((measurable_stationaryPath_uncurry 1 1).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).pow_const 6))
  have h1 := lintegral_map (μ := unifiedMeasure) hF_m ((hA6_m.prodMk hU_m).prodMk hmGP)
  rw [hmap, lintegral_prod _ hF_m.aemeasurable] at h1
  change ∫⁻ p, F ((A6 p, U p), p.2 (.devReportGP x)) ∂unifiedMeasure = _
  rw [← h1]
  have hS_m : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1} := measurableSet_le measurable_const measurable_fst
  have hae : ∀ᵐ q ∂(unifiedMeasure.map fun p => (A6 p, U p)), 0 ≤ q.1 := by
    rw [ae_map_iff (hA6_m.prodMk hU_m).aemeasurable hS_m]
    exact Eventually.of_forall fun p => by dsimp only [A6]; positivity
  have h2 : ∫⁻ q : ℝ × ℝ, (∫⁻ y : ℝ≥0 → ℝ, F (q, y) ∂(stationaryLaw 1 1))
        ∂(unifiedMeasure.map fun p => (A6 p, U p))
      = ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (15 * q.1) ∂(unifiedMeasure.map fun p => (A6 p, U p)) := by
    refine lintegral_congr_ae (hae.mono fun ⟨a, u⟩ ha => ?_)
    dsimp only [F]
    have hrew : ∀ y, ENNReal.ofReal (a * (stationaryPath 1 1 y u) ^ 6)
        = ENNReal.ofReal a * ENNReal.ofReal ((stationaryPath 1 1 y u) ^ 6) := fun y =>
      ENNReal.ofReal_mul ha
    simp_rw [hrew]
    have hsp_m : Measurable fun y : ℝ≥0 → ℝ => ENNReal.ofReal ((stationaryPath 1 1 y u) ^ 6) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_stationaryPath_uncurry 1 1).comp (measurable_id.prodMk measurable_const)).pow_const 6)
    rw [lintegral_const_mul _ hsp_m, lintegral_pow6_stationaryPath_eq zero_lt_one u,
      ← ENNReal.ofReal_mul ha]
    congr 1; ring
  rw [h2, lintegral_map (f := fun q : ℝ × ℝ => ENNReal.ofReal (15 * q.1))
    (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst)) (hA6_m.prodMk hU_m)]
  have hsep : ∀ p, ENNReal.ofReal (15 * A6 p)
      = ENNReal.ofReal (15 * (1 / 10000 : ℝ) ^ 6 * Real.exp 6)
        * ENNReal.ofReal (Real.exp ((12 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p)))) := fun p => by
    dsimp only [A6]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
  simp_rw [hsep]
  rw [lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 2 m)
    (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    measurable_const hM_m
    (fun m θ₁ θ₂ ω hne' => by
      have hM_eq : M (θ₁, ω) = M (θ₂, ω) := by
        unfold M PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
        dsimp only
        rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hτ_noG2 m θ₁ θ₂ ω hne']
      exact Prod.ext rfl hM_eq) (12 / 5),
    lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; unfold fpDevGpErrPow6; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Exact full-prior `L²` bound on `pBias` over an entire monotone block window `[t_lo, t_hi]` of
width `≤ W`: `∫⁻ ofReal (sup_{t ∈ [t_lo, t_hi]} pBias(t)^2) ≤ ofReal (fpDevPBiasSq * (1 + fpHostSwRateMean * W))`. -/
theorem unified_devPBias_window_max_sq_le (dep : Deployment H R) (x : Option (Fin R))
    {τ_lo τ_hi : UnifiedSpace H R → Time} (hlo_m : Measurable τ_lo) (hhi_m : Measurable τ_hi)
    {W : ℝ} (hW : 0 ≤ W) (hle : ∀ p, τ_lo p ≤ τ_hi p) (hwid : ∀ p, τ_hi p - τ_lo p ≤ W)
    (hlo_noSw : ∀ θ₁ θ₂ ω, (∀ c ≠ .swHostCells (PathSample.devHost dep x), θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhi_noSw : ∀ θ₁ θ₂ ω, (∀ c ≠ .swHostCells (PathSample.devHost dep x), θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_noXi : ∀ θ₁ θ₂ ω, (∀ c ≠ .xiHostOs (PathSample.devHost dep x), θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhi_noXi : ∀ θ₁ θ₂ ω, (∀ c ≠ .xiHostOs (PathSample.devHost dep x), θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω))
    (hlo_noG6 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 6 m, θ₁ c = θ₂ c) →
      τ_lo (θ₁, ω) = τ_lo (θ₂, ω))
    (hhi_noG6 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 6 m, θ₁ c = θ₂ c) →
      τ_hi (θ₁, ω) = τ_hi (θ₂, ω)) :
    let h := PathSample.devHost dep x
    let mLo := fun p : UnifiedSpace H R => PathSample.hostRegime (extractHyper p.1) h (τ_lo p)
    let mHi := fun p : UnifiedSpace H R => PathSample.hostRegime (extractHyper p.1) h (τ_hi p)
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((1 / 200 : ℝ) ^ 2
        * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))
        * ∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
            Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevPBiasSq * (1 + fpHostSwRateMean * W)) := by
  intro h mLo mHi
  have hmLo_m : Measurable mLo := fp_measurable_hostRegime h hlo_m
  have hmHi_m : Measurable mHi := fp_measurable_hostRegime h hhi_m
  have hcnt_m : Measurable fun p : UnifiedSpace H R => (mHi p - mLo p).toNat + 1 :=
    ((Measurable.of_discrete (f := Int.toNat)).comp (hmHi_m.sub hmLo_m)).add measurable_const
  -- Rewrite finite sum as a `tsum` over `k : ℕ` so `lintegral_tsum` applies cleanly!
  have htsum_eq : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))
        * ∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
            Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ)))))
      = ∑' k : ℕ, (if k < (mHi p - mLo p).toNat + 1 then
          ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          else 0)
        * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))) := by
    intro p
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le), Finset.mul_sum]
    rw [tsum_eq_sum (s := Finset.range ((mHi p - mLo p).toNat + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left (Finset.mem_range.mp hk)]
    · intro k hk
      rw [ite_eq_right (by simpa [Finset.mem_range] using hk), zero_mul]
  simp_rw [htsum_eq]
  have hxi_m : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
    (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
  have hW_m : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      if k < (mHi p - mLo p).toNat + 1 then
        ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
      else 0 := fun k =>
    Measurable.ite (measurableSet_lt measurable_const hcnt_m)
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hxi_m))))
      measurable_const
  have hterm_m : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      (if k < (mHi p - mLo p).toNat + 1 then
        ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
      else 0)
      * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ))))) :=
    fun k => (hW_m k).mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_hyperRegimeEval'
        (Z := fun m θ => θ (.devRegimeParam x 6 m))
        (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 6 m : HyperCoord H R))
        (hmLo_m.add measurable_const)))))
  rw [lintegral_tsum fun k => (hterm_m k).aemeasurable]
  have hstrip : ∀ k : ℕ,
      ∫⁻ p : UnifiedSpace H R,
          (if k < (mHi p - mLo p).toNat + 1 then
            ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          else 0)
          * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (mLo p + (k : ℤ)))))
          ∂unifiedMeasure
        = ENNReal.ofReal (Real.exp (8 / 25))
          * ∫⁻ p : UnifiedSpace H R,
              (if k < (mHi p - mLo p).toNat + 1 then
                ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
              else 0) ∂unifiedMeasure := fun k => by
    have h1 := lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 6 m)
      (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (hW_m k) (hmLo_m.add measurable_const)
      (fun m θ₁ θ₂ ω hne' => by
        have hlo_eq : mLo (θ₁, ω) = mLo (θ₂, ω) := by
          unfold mLo PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
          dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hlo_noG6 m θ₁ θ₂ ω hne']
        have hhi_eq : mHi (θ₁, ω) = mHi (θ₂, ω) := by
          unfold mHi PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
          dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hhi_noG6 m θ₁ θ₂ ω hne']
        refine Prod.ext ?_ (by change mLo (θ₁, ω) + (k : ℤ) = mLo (θ₂, ω) + (k : ℤ); rw [hlo_eq])
        dsimp only; rw [hlo_eq, hhi_eq, hne' (.xiHostOs h) (by simp)]) (4 / 5)
    dsimp only [Pi.add_apply] at h1
    rw [h1, mul_comm]; congr 2; norm_num
  simp_rw [hstrip]
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun k => (hW_m k).aemeasurable]
  have hsum_back : ∀ p : UnifiedSpace H R,
      (∑' k : ℕ, if k < (mHi p - mLo p).toNat + 1 then
          ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
        else 0)
      = ENNReal.ofReal ((1 / 200 : ℝ) ^ 2)
        * (ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          * (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)) := fun p => by
    rw [tsum_eq_sum (s := Finset.range ((mHi p - mLo p).toNat + 1))
      (fun k hk => ite_eq_right (by simpa [Finset.mem_range] using hk))]
    have hcongr : ∑ k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
          (if k < (mHi p - mLo p).toNat + 1 then
            ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          else 0)
        = ∑ _k ∈ Finset.range ((mHi p - mLo p).toNat + 1),
            ENNReal.ofReal ((1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))) :=
      Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.ofReal_mul (by norm_num)]
    ring
  simp_rw [hsum_back]
  have hind_xi : IndepFun (fun p : UnifiedSpace H R => (mHi p - mLo p).toNat + 1)
      (fun p : UnifiedSpace H R => p.1 (.xiHostOs h)) unifiedMeasure :=
    indepFun_unified_hyperCoord (.xiHostOs h) ⟨0⟩ hcnt_m fun θ₁ θ₂ ω hne' => by
      have hlo_eq : mLo (θ₁, ω) = mLo (θ₂, ω) := by
        unfold mLo PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
        dsimp only
        rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hlo_noXi θ₁ θ₂ ω hne']
      have hhi_eq : mHi (θ₁, ω) = mHi (θ₂, ω) := by
        unfold mHi PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
        dsimp only
        rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hhi_noXi θ₁ θ₂ ω hne']
      rw [hlo_eq, hhi_eq]
  have hmap_xi := (indepFun_iff_map_prod_eq_prod_map_map hcnt_m.aemeasurable hxi_m.aemeasurable).mp hind_xi
  rw [(hasLaw_unified_hyperCoord (.xiHostOs h)).map_eq] at hmap_xi
  change unifiedMeasure.map (fun p : UnifiedSpace H R => ((mHi p - mLo p).toNat + 1, p.1 (.xiHostOs h)))
    = (unifiedMeasure.map fun p => (mHi p - mLo p).toNat + 1).prod (gaussianReal 0 1) at hmap_xi
  have hprod_xi : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          * (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      = ENNReal.ofReal (Real.exp (18 / 25))
        * ∫⁻ p : UnifiedSpace H R, (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞) ∂unifiedMeasure := by
    let G : ℕ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * q.2)) * (q.1 : ℝ≥0∞)
    have hG_m : Measurable G :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul measurable_snd))).mul
        ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp measurable_fst)
    have h1 := lintegral_map (μ := unifiedMeasure) hG_m (hcnt_m.prodMk hxi_m)
    rw [hmap_xi, lintegral_prod _ hG_m.aemeasurable] at h1
    change ∫⁻ p, G ((mHi p - mLo p).toNat + 1, p.1 (.xiHostOs h)) ∂unifiedMeasure = _
    rw [← h1]
    have hinner : ∀ n : ℕ, ∫⁻ z : ℝ, G (n, z) ∂(gaussianReal 0 1)
        = ENNReal.ofReal (Real.exp (18 / 25)) * (n : ℝ≥0∞) := fun n => by
      dsimp only [G]
      rw [lintegral_mul_const _ (by fun_prop)]
      have hlid : HasLaw (fun z : ℝ => z) (gaussianReal 0 1) (gaussianReal 0 1) :=
        ⟨aemeasurable_id, Measure.map_id⟩
      rw [lintegral_exp_of_hasLaw_gaussian hlid (6 / 5)]
      congr 2; norm_num
    simp_rw [hinner]
    rw [lintegral_const_mul _ (Measurable.of_discrete),
      lintegral_map (f := (Nat.cast : ℕ → ℝ≥0∞)) Measurable.of_discrete hcnt_m]
  have hcnt_le : ∫⁻ p : UnifiedSpace H R, (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (1 + fpHostSwRateMean * W) := by
    have hpt_c : ∀ p : UnifiedSpace H R,
        (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞)
          = 1 + ENNReal.ofReal ((mHi p - mLo p : ℤ) : ℝ) := fun p => by
      have hnonneg : 0 ≤ mHi p - mLo p := sub_nonneg.mpr (by
        unfold mHi mLo PathSample.hostRegime regimeIdx
        exact Int.floor_mono (pausedPath_monotone _
          (mul_le_mul_of_nonneg_left (hle p) (PathSample.logNorm_pos _ _ _).le)))
      rw [Nat.cast_add, Nat.cast_one, add_comm, ← ENNReal.ofReal_natCast,
        show (((mHi p - mLo p).toNat : ℕ) : ℝ) = ((mHi p - mLo p : ℤ) : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg hnonneg]
    simp_rw [hpt_c]
    have hm_sub : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal ((mHi p - mLo p : ℤ) : ℝ) :=
      ENNReal.measurable_ofReal.comp ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
        (hmHi_m.sub hmLo_m))
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    calc 1 + ∫⁻ p, ENNReal.ofReal ((mHi p - mLo p : ℤ) : ℝ) ∂unifiedMeasure
        ≤ 1 + ENNReal.ofReal (fpHostSwRateMean * W) := by
            gcongr; exact unified_hostRegime_sub_lintegral_le h hlo_m hhi_m hle hwid hlo_noSw hhi_noSw
      _ = ENNReal.ofReal (1 + fpHostSwRateMean * W) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
              (mul_nonneg fpHostSwRateMean_nonneg hW)]
  have hm_prod : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
        * (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul hxi_m))).mul ((Measurable.of_discrete).comp hcnt_m)
  rw [lintegral_const_mul _ hm_prod, hprod_xi]
  calc ENNReal.ofReal (Real.exp (8 / 25))
        * (ENNReal.ofReal ((1 / 200 : ℝ) ^ 2)
          * (ENNReal.ofReal (Real.exp (18 / 25))
            * ∫⁻ p, (((mHi p - mLo p).toNat + 1 : ℕ) : ℝ≥0∞) ∂unifiedMeasure))
      ≤ ENNReal.ofReal (Real.exp (8 / 25))
        * (ENNReal.ofReal ((1 / 200 : ℝ) ^ 2)
          * (ENNReal.ofReal (Real.exp (18 / 25))
            * ENNReal.ofReal (1 + fpHostSwRateMean * W))) := by gcongr
    _ = ENNReal.ofReal (fpDevPBiasSq * (1 + fpHostSwRateMean * W)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1; unfold fpDevPBiasSq
          rw [show Real.exp (8 / 25) * ((1 / 200 : ℝ) ^ 2 * (Real.exp (18 / 25) * (1 + fpHostSwRateMean * W)))
              = (1 / 200 : ℝ) ^ 2 * (Real.exp (8 / 25) * Real.exp (18 / 25))
                * (1 + fpHostSwRateMean * W) by ring, ← Real.exp_add]
          congr 3; norm_num

section BiasPaths

set_option linter.concreteInstances false
variable [population : WorldPrior ℝ] [TimingSupport population]

theorem measurable_devBiasEp_at (dep : Deployment H R) (x : Option (Fin R)) (t : Time) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x t :=
  (measurable_pi_apply t).comp (Unisono.Solutions.Adaptive.Unified.measurable_devBiasEp dep x).1

theorem measurable_backlog_devBiasEp (dep : Deployment H R) (x : Option (Fin R))
    {τ : UnifiedSpace H R → Time} (hτ : Measurable τ) :
    Measurable fun p : UnifiedSpace H R =>
      backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) (τ p) :=
  Unisono.Solutions.Adaptive.Unified.measurable_backlog_devBiasEp dep x measurable_id hτ

end BiasPaths

/-- Generic regime-indexed odd-symmetry orthogonal strip on `unifiedMeasure`. -/
private theorem strip_regime_odd {c : ℤ → HyperCoord H R}
    (toR : ∀ m, (c m).Val → ℝ) (htoR_m : ∀ m, Measurable (toR m))
    (htoR_law : ∀ m, (hyperCoordLaw (c m)).map (toR m) = gaussianReal 0 1)
    (hinh : ∀ m, Nonempty (c m).Val)
    {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_odd : ∀ᵐ z ∂(gaussianReal 0 1), f (-z) = -f z)
    (hf_sq : ∫⁻ z, ENNReal.ofReal ((f z) ^ 2) ∂(gaussianReal 0 1) ≤ ENNReal.ofReal 1)
    {M : UnifiedSpace H R → ℤ} (hM_m : Measurable M)
    {A C : UnifiedSpace H R → ℝ} (hA_m : Measurable A) (hC_m : Measurable C)
    (hAC_ind : ∀ m θ₁ θ₂ ω, (∀ u ≠ c m, θ₁ u = θ₂ u) →
      (A (θ₁, ω), C (θ₁, ω), M (θ₁, ω)) = (A (θ₂, ω), C (θ₂, ω), M (θ₂, ω))) :
    ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((A p + C p * f (toR (M p) (p.1 (c (M p))))) ^ 2) ∂unifiedMeasure
      ≤ (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((A p) ^ 2) ∂unifiedMeasure)
        + (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((C p) ^ 2) ∂unifiedMeasure) := by
  have hsplit : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal ((A p + C p * f (toR (M p) (p.1 (c (M p))))) ^ 2)
      = ∑' m : ℤ, if M p = m then ENNReal.ofReal ((A p + C p * f (toR m (p.1 (c m)))) ^ 2) else 0 := fun p => by
    rw [tsum_eq_single (M p) (fun m hm => ite_eq_right (Ne.symm hm)), ite_eq_left rfl]
  simp_rw [hsplit]
  have hm_t : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
      if M p = m then ENNReal.ofReal ((A p + C p * f (toR m (p.1 (c m)))) ^ 2) else 0 := fun m =>
    Measurable.ite (measurableSet_eq_fun hM_m measurable_const)
      (ENNReal.measurable_ofReal.comp ((hA_m.add (hC_m.mul
        ((hf_m.comp (htoR_m m)).comp ((measurable_pi_apply (c m)).comp measurable_fst)))).pow_const 2))
      measurable_const
  rw [lintegral_tsum fun m => (hm_t m).aemeasurable]
  have hterm_le : ∀ m : ℤ,
      ∫⁻ p : UnifiedSpace H R,
          (if M p = m then ENNReal.ofReal ((A p + C p * f (toR m (p.1 (c m)))) ^ 2) else 0) ∂unifiedMeasure
        ≤ (∫⁻ p : UnifiedSpace H R, (if M p = m then ENNReal.ofReal ((A p) ^ 2) else 0) ∂unifiedMeasure)
          + (∫⁻ p : UnifiedSpace H R, (if M p = m then ENNReal.ofReal ((C p) ^ 2) else 0) ∂unifiedMeasure) := by
    intro m
    let Z : UnifiedSpace H R → ℝ × ℝ × ℤ := fun p => (A p, C p, M p)
    have hZ_m : Measurable Z := hA_m.prodMk (hC_m.prodMk hM_m)
    have hcm_m : Measurable fun p : UnifiedSpace H R => toR m (p.1 (c m)) :=
      (htoR_m m).comp ((measurable_pi_apply (c m)).comp measurable_fst)
    have hind0 : IndepFun Z (fun p : UnifiedSpace H R => p.1 (c m)) unifiedMeasure :=
      indepFun_unified_hyperCoord (c m) (hinh m) hZ_m (hAC_ind m)
    have hind : IndepFun Z (fun p : UnifiedSpace H R => toR m (p.1 (c m))) unifiedMeasure :=
      hind0.comp measurable_id (htoR_m m)
    have hlaw_m : HasLaw (fun p : UnifiedSpace H R => toR m (p.1 (c m))) (gaussianReal 0 1) unifiedMeasure := by
      refine ⟨hcm_m.aemeasurable, ?_⟩
      have hm_c : Measurable fun p : UnifiedSpace H R => p.1 (c m) :=
        (measurable_pi_apply (c m)).comp measurable_fst
      change unifiedMeasure.map (toR m ∘ fun p : UnifiedSpace H R => p.1 (c m)) = gaussianReal 0 1
      rw [← Measure.map_map (htoR_m m) hm_c, (hasLaw_unified_hyperCoord (c m)).map_eq, htoR_law m]
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hZ_m.aemeasurable hcm_m.aemeasurable).mp hind
    rw [hlaw_m.map_eq] at hmap
    let F : (ℝ × ℝ × ℤ) × ℝ → ℝ≥0∞ := fun q =>
      if q.1.2.2 = m then ENNReal.ofReal ((q.1.1 + q.1.2.1 * f q.2) ^ 2) else 0
    have hF_m : Measurable F :=
      Measurable.ite (measurableSet_eq_fun (measurable_snd.comp (measurable_snd.comp measurable_fst))
        measurable_const)
        (ENNReal.measurable_ofReal.comp (((measurable_fst.comp measurable_fst).add
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).mul
            (hf_m.comp measurable_snd))).pow_const 2))
        measurable_const
    have h1 := lintegral_map (μ := unifiedMeasure) hF_m (hZ_m.prodMk hcm_m)
    rw [hmap, lintegral_prod _ hF_m.aemeasurable] at h1
    change ∫⁻ p, F (Z p, toR m (p.1 (c m))) ∂unifiedMeasure ≤ _
    rw [← h1]
    have hinner : ∀ q : ℝ × ℝ × ℤ, ∫⁻ z : ℝ, F (q, z) ∂(gaussianReal 0 1)
        ≤ (if q.2.2 = m then ENNReal.ofReal (q.1 ^ 2) else 0)
          + (if q.2.2 = m then ENNReal.ofReal (q.2.1 ^ 2) else 0) := fun ⟨a, b, k⟩ => by
      by_cases hk : k = m
      · simp only [F, hk, ↓reduceIte]
        simpa only [ENNReal.ofReal_one, mul_one] using
          lintegral_sq_add_gaussian_odd_le hf_m hf_odd hf_sq (a := a) (c := b)
      · simp [F, hk]
    refine (lintegral_mono hinner).trans_eq ?_
    have hmA' : Measurable fun q : ℝ × ℝ × ℤ => if q.2.2 = m then ENNReal.ofReal (q.1 ^ 2) else 0 :=
      Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
        (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)) measurable_const
    have hmC' : Measurable fun q : ℝ × ℝ × ℤ => if q.2.2 = m then ENNReal.ofReal (q.2.1 ^ 2) else 0 :=
      Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
        (ENNReal.measurable_ofReal.comp ((measurable_fst.comp measurable_snd).pow_const 2)) measurable_const
    rw [lintegral_add_left hmA', lintegral_map hmA' hZ_m, lintegral_map hmC' hZ_m]
  have hsumA : ∑' m : ℤ, ∫⁻ p : UnifiedSpace H R,
        (if M p = m then ENNReal.ofReal ((A p) ^ 2) else 0) ∂unifiedMeasure
      = ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((A p) ^ 2) ∂unifiedMeasure := by
    have hmA : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
        if M p = m then ENNReal.ofReal ((A p) ^ 2) else 0 := fun m =>
      Measurable.ite (measurableSet_eq_fun hM_m measurable_const)
        (ENNReal.measurable_ofReal.comp (hA_m.pow_const 2)) measurable_const
    rw [← lintegral_tsum fun m => (hmA m).aemeasurable]
    refine lintegral_congr fun p => ?_
    rw [tsum_eq_single (M p) (fun m hm => ite_eq_right (Ne.symm hm)), ite_eq_left rfl]
  have hsumC : ∑' m : ℤ, ∫⁻ p : UnifiedSpace H R,
        (if M p = m then ENNReal.ofReal ((C p) ^ 2) else 0) ∂unifiedMeasure
      = ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((C p) ^ 2) ∂unifiedMeasure := by
    have hmC : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
        if M p = m then ENNReal.ofReal ((C p) ^ 2) else 0 := fun m =>
      Measurable.ite (measurableSet_eq_fun hM_m measurable_const)
        (ENNReal.measurable_ofReal.comp (hC_m.pow_const 2)) measurable_const
    rw [← lintegral_tsum fun m => (hmC m).aemeasurable]
    refine lintegral_congr fun p => ?_
    rw [tsum_eq_single (M p) (fun m hm => ite_eq_right (Ne.symm hm)), ite_eq_left rfl]
  calc ∑' m : ℤ, ∫⁻ p, (if M p = m then ENNReal.ofReal ((A p + C p * f (toR m (p.1 (c m)))) ^ 2) else 0)
          ∂unifiedMeasure
      ≤ ∑' m : ℤ, ((∫⁻ p, (if M p = m then ENNReal.ofReal ((A p) ^ 2) else 0) ∂unifiedMeasure)
          + (∫⁻ p, (if M p = m then ENNReal.ofReal ((C p) ^ 2) else 0) ∂unifiedMeasure)) :=
        tsum_le_tsum hterm_le
    _ = (∑' m : ℤ, ∫⁻ p, (if M p = m then ENNReal.ofReal ((A p) ^ 2) else 0) ∂unifiedMeasure)
          + (∑' m : ℤ, ∫⁻ p, (if M p = m then ENNReal.ofReal ((C p) ^ 2) else 0) ∂unifiedMeasure) :=
        tsum_add
    _ = (∫⁻ p, ENNReal.ofReal ((A p) ^ 2) ∂unifiedMeasure)
          + (∫⁻ p, ENNReal.ofReal ((C p) ^ 2) ∂unifiedMeasure) := by rw [hsumA, hsumC]

private theorem hostPaused_eq_of_hyper_eq {h : H} {θ₁ θ₂ : HyperSpace H R} {ω : DynSpace H R}
    (hsw : θ₁ (.swHostCells h) = θ₂ (.swHostCells h))
    (hsr : θ₁ (.swHostRateG h) = θ₂ (.swHostRateG h))
    (hxi : θ₁ (.xiHostOs h) = θ₂ (.xiHostOs h))
    (hxn : θ₁ (.xiHostNet h) = θ₂ (.xiHostNet h))
    (hxg : θ₁ .xiGlobalNet = θ₂ .xiGlobalNet)
    (hgp0 : θ₁ (.hostModGP h 0) = θ₂ (.hostModGP h 0))
    (hgt0 : θ₁ (.hostModTimeG h 0) = θ₂ (.hostModTimeG h 0))
    (hgp1 : θ₁ (.hostModGP h 1) = θ₂ (.hostModGP h 1))
    (hgt1 : θ₁ (.hostModTimeG h 1) = θ₂ (.hostModTimeG h 1))
    (hpar : ∀ (idx : Fin 18) (k : ℤ), θ₁ (.hostRegimeParam h idx k) = θ₂ (.hostRegimeParam h idx k)) :
    PathSample.hostPaused (extractHyper θ₁) (extractDyn ω) h
      = PathSample.hostPaused (extractHyper θ₂) (extractDyn ω) h := by
  have hg0 : ∀ t, PathSample.hostGP (extractHyper θ₁) h 0 t
      = PathSample.hostGP (extractHyper θ₂) h 0 t := fun t => by
    simp [PathSample.hostGP, PathSample.logNorm, extractHyper, extractHyperCoord, hgp0, hgt0]
  have hg1 : ∀ t, PathSample.hostGP (extractHyper θ₁) h 1 t
      = PathSample.hostGP (extractHyper θ₂) h 1 t := fun t => by
    simp [PathSample.hostGP, PathSample.logNorm, extractHyper, extractHyperCoord, hgp1, hgt1]
  have hbl : ∀ m t k, PathSample.hostBlockLoad (extractHyper θ₁) h m t k
      = PathSample.hostBlockLoad (extractHyper θ₂) h m t k := fun m t k => by
    unfold PathSample.hostBlockLoad PathSample.xiOs PathSample.xiNet; dsimp only
    congr 1; apply congrFun; congr 1; funext j
    fin_cases j <;> simp [extractHyper, extractHyperCoord, hxi, hxn, hxg, hpar, hg0 t, hg1 t]
  have hm1 : PathSample.hostPauseMean₁ (extractHyper θ₁) h
      = PathSample.hostPauseMean₁ (extractHyper θ₂) h := funext fun m => by
    unfold PathSample.hostPauseMean₁ PathSample.xiOs
    change PathSample.logNorm (Real.log (2 / 1000) + 3 / 5 * θ₁ (.xiHostOs h)) (2 / 5) (θ₁ (.hostRegimeParam h 4 m)) = _
    rw [hxi, hpar 4 m]; rfl
  have hm2 : PathSample.hostPauseMean₂ (extractHyper θ₁) h
      = PathSample.hostPauseMean₂ (extractHyper θ₂) h := funext fun m => by
    unfold PathSample.hostPauseMean₂ PathSample.xiOs
    change PathSample.logNorm (Real.log (12 / 1000) + 3 / 5 * θ₁ (.xiHostOs h)) (2 / 5) (θ₁ (.hostRegimeParam h 5 m)) = _
    rw [hxi, hpar 5 m]; rfl
  have hw : PathSample.hostPauseWeight (extractHyper θ₁) h
      = PathSample.hostPauseWeight (extractHyper θ₂) h := funext fun m => by
    unfold PathSample.hostPauseWeight
    change sigmoid (3 / 2 + 1 / 2 * θ₁ (.hostRegimeParam h 6 m)) = _
    rw [hpar 6 m]; rfl
  have hsr' : PathSample.hostSwRate (extractHyper θ₁) h
      = PathSample.hostSwRate (extractHyper θ₂) h := by
    simp [PathSample.hostSwRate, extractHyper, extractHyperCoord, hsr]
  have hsw' : (extractHyper θ₁) (.swHostCells h) = (extractHyper θ₂) (.swHostCells h) := by
    simp [extractHyper, extractHyperCoord, hsw]
  have hbl' : PathSample.hostBlockLoad (extractHyper θ₁) h
      = PathSample.hostBlockLoad (extractHyper θ₂) h := funext fun m => funext fun t => funext fun k => hbl m t k
  unfold PathSample.hostPaused
  rw [hsw', hsr', hm1, hm2, hw, hbl']

set_option linter.concreteInstances false in
theorem devBiasEp_eq_of_hyper_eq [WorldPrior ℝ] (dep : Deployment H R) (x : Option (Fin R))
    {θ₁ θ₂ : HyperSpace H R} {ω : DynSpace H R}
    (hsw : θ₁ (.swHostCells (PathSample.devHost dep x)) = θ₂ (.swHostCells (PathSample.devHost dep x)))
    (hsr : θ₁ (.swHostRateG (PathSample.devHost dep x)) = θ₂ (.swHostRateG (PathSample.devHost dep x)))
    (hxi : θ₁ (.xiHostOs (PathSample.devHost dep x)) = θ₂ (.xiHostOs (PathSample.devHost dep x)))
    (hb0 : ∀ k : ℤ, θ₁ (.devBiasParam x BiasDraw.load k) = θ₂ (.devBiasParam x BiasDraw.load k))
    (hb1 : ∀ k : ℤ, θ₁ (.devBiasParam x BiasDraw.duration k) = θ₂ (.devBiasParam x BiasDraw.duration k)) :
    PathSample.devBiasEp (extractHyper θ₁) (extractDyn ω) dep x
      = PathSample.devBiasEp (extractHyper θ₂) (extractDyn ω) dep x := by
  have hl : PathSample.devBiasLoad (extractHyper θ₁) dep x
      = PathSample.devBiasLoad (extractHyper θ₂) dep x := funext fun m => by
    simp only [PathSample.devBiasLoad, PathSample.xiOs, extractHyper, extractHyperCoord, id_eq, hxi, hb0]
  have hm : PathSample.devBiasMean (extractHyper θ₁) x
      = PathSample.devBiasMean (extractHyper θ₂) x := funext fun m => by
    simp only [PathSample.devBiasMean, extractHyper, extractHyperCoord, id_eq, hb1]
  have hsr' : PathSample.hostSwRate (extractHyper θ₁) (PathSample.devHost dep x)
      = PathSample.hostSwRate (extractHyper θ₂) (PathSample.devHost dep x) := by
    simp [PathSample.hostSwRate, extractHyper, extractHyperCoord, hsr]
  have hsw' : (extractHyper θ₁) (.swHostCells (PathSample.devHost dep x))
      = (extractHyper θ₂) (.swHostCells (PathSample.devHost dep x)) := by
    simp [extractHyper, extractHyperCoord, hsw]
  unfold PathSample.devBiasEp; dsimp only
  rw [hsw', hsr', hl, hm]

set_option linter.concreteInstances false in
theorem biasAmp_sq [p : WorldPrior ℝ] [hs : TimingSupport p] (z : ℝ) :
    devBiasAmpK z ^ 2 = p.biasSize.median^2 * Real.exp (2 * p.biasSize.logSd * z) := by
  have ha : 0 < p.biasSize.median := hs.positive _ (by simp [WorldPrior.positiveInputs])
  change Real.exp (Real.log p.biasSize.median + p.biasSize.logSd * z) ^ 2 = _
  rw [Real.exp_add, Real.exp_log ha, mul_pow, ← Real.exp_natCast_mul]
  push_cast
  rw [mul_assoc]

/-- Helper: orthogonal strip of `gpErr` (`devReportGP x`) from any independent `A1`. -/
private theorem devReport_strip_gp_le (dep : Deployment H R) (x : Option (Fin R))
    {τ A1 : UnifiedSpace H R → Time} (hτ_m : Measurable τ) (hA1_m : Measurable A1)
    (hτ_noGP : ∀ θ ω₁ ω₂, (∀ d ≠ .devReportGP x, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂))
    (hA1_noGP : ∀ θ ω₁ ω₂, (∀ d ≠ .devReportGP x, ω₁ d = ω₂ d) → A1 (θ, ω₁) = A1 (θ, ω₂))
    (hτ_noG2 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 2 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((A1 p + devGpErrAt dep x (τ p) p) ^ 2) ∂unifiedMeasure
      ≤ (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((A1 p) ^ 2) ∂unifiedMeasure)
        + ENNReal.ofReal fpDevGpErrSq := by
  set h := PathSample.devHost dep x
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let C1 : UnifiedSpace H R → ℝ := fun p =>
    let repStd := PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (p.1 (.devRegimeParam x 2 (M p)))
    let repVol := sigmoid (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 (M p)))
    repStd * Real.exp (repVol * Real.tanh (PathSample.devGP (extractHyper p.1) x 1 (τ p)))
  let U1 : UnifiedSpace H R → ℝ := fun p =>
    τ p / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x))
  have hC1_m : Measurable C1 := by
    have hg2 := measurable_hyperRegimeEval' (Z := fun m θ => θ (.devRegimeParam x 2 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 2 m : HyperCoord H R)) hM_m
    have hg3 := measurable_hyperRegimeEval' (Z := fun m θ => θ (.devRegimeParam x 3 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 3 m : HyperCoord H R)) hM_m
    have hdg : Measurable fun p : UnifiedSpace H R => PathSample.devGP (extractHyper p.1) x 1 (τ p) := by
      unfold PathSample.devGP PathSample.logNorm extractHyper extractHyperCoord; dsimp only
      have hmt : Measurable fun p : UnifiedSpace H R =>
          τ p / Real.exp (Real.log 120 + 3 / 5 * p.1 (.devModTimeG x 1)) :=
        hτ_m.div (Real.measurable_exp.comp (measurable_const.add (measurable_const.mul
          ((measurable_pi_apply (HyperCoord.devModTimeG x 1 : HyperCoord H R)).comp measurable_fst))))
      exact (measurable_stationaryPath_uncurry 1 1).comp
        (((measurable_pi_apply (HyperCoord.devModGP x 1 : HyperCoord H R)).comp
          measurable_fst).prodMk hmt)
    have htanh : Measurable Real.tanh := by
      have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
      rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
    have hsig : Measurable sigmoid := by
      unfold sigmoid; exact (measurable_const.add (Real.measurable_exp.comp measurable_neg)).inv
    exact (Real.measurable_exp.comp (measurable_const.add (measurable_const.mul hg2))).mul
      (Real.measurable_exp.comp ((hsig.comp (measurable_const.add (measurable_const.mul hg3))).mul
        (htanh.comp hdg)))
  have hU1_m : Measurable U1 := by
    unfold U1 PathSample.logNorm
    have : Measurable fun p : UnifiedSpace H R => p.1 (.devReportTimeG x) :=
      (measurable_pi_apply (HyperCoord.devReportTimeG x : HyperCoord H R)).comp measurable_fst
    fun_prop
  have hmGP : Measurable fun p : UnifiedSpace H R => p.2 (.devReportGP x) :=
    (measurable_pi_apply (DynCoord.devReportGP x : DynCoord H R)).comp measurable_snd
  have hindGP : IndepFun (fun p => (A1 p, C1 p, U1 p))
      (fun p : UnifiedSpace H R => p.2 (.devReportGP x)) unifiedMeasure :=
    indepFun_unified_dynCoord (.devReportGP x) ⟨fun _ => 0⟩ (hA1_m.prodMk (hC1_m.prodMk hU1_m))
      fun θ ω₁ ω₂ hne' => by
      have hτ_eq := hτ_noGP θ ω₁ ω₂ hne'
      have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hτ_eq]
      exact Prod.ext (hA1_noGP θ ω₁ ω₂ hne')
        (Prod.ext (by dsimp only [C1]; rw [hM_eq, hτ_eq]) (by dsimp only [U1]; rw [hτ_eq]))
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map
    (hA1_m.prodMk (hC1_m.prodMk hU1_m)).aemeasurable hmGP.aemeasurable).mp hindGP
  rw [(hasLaw_unified_dynCoord (.devReportGP x)).map_eq] at hmap
  change unifiedMeasure.map (fun p => ((A1 p, C1 p, U1 p), p.2 (.devReportGP x)))
    = (unifiedMeasure.map fun p => (A1 p, C1 p, U1 p)).prod (stationaryLaw 1 1) at hmap
  let F : (ℝ × ℝ × ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ((q.1.1 + q.1.2.1 * stationaryPath 1 1 q.2 q.1.2.2) ^ 2)
  have hF_m : Measurable F :=
    ENNReal.measurable_ofReal.comp (((measurable_fst.comp measurable_fst).add
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).mul
        ((measurable_stationaryPath_uncurry 1 1).comp
          (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))))).pow_const 2)
  have h1 := lintegral_map (μ := unifiedMeasure) hF_m
    ((hA1_m.prodMk (hC1_m.prodMk hU1_m)).prodMk hmGP)
  rw [hmap, lintegral_prod _ hF_m.aemeasurable] at h1
  have harg : ∀ p, ENNReal.ofReal ((A1 p + devGpErrAt dep x (τ p) p) ^ 2)
      = F ((A1 p, C1 p, U1 p), p.2 (.devReportGP x)) := fun p => by
    dsimp only [F, C1, U1, devGpErrAt]; rfl
  simp_rw [harg]; rw [← h1]
  have hinner : ∀ q : ℝ × ℝ × ℝ, ∫⁻ y : ℝ≥0 → ℝ, F (q, y) ∂(stationaryLaw 1 1)
      ≤ ENNReal.ofReal (q.1 ^ 2) + ENNReal.ofReal (q.2.1 ^ 2) := fun ⟨a, c0, u⟩ => by
    have hG := (isGaussianProcess_stationaryPath (1 : ℝ) zero_lt_one).hasGaussianLaw_eval u
    have hL2 := hG.memLp_two
    have hmean := integral_stationaryPath (1 : ℝ) zero_lt_one u
    have hvar : variance (fun y => stationaryPath 1 1 y u) (stationaryLaw 1 1) = 1 := by
      have h2 := covariance_stationaryPath (1 : ℝ) zero_lt_one u u
      rw [covariance_self hL2.aemeasurable] at h2; simpa using h2
    have hlaw : HasLaw (fun y => stationaryPath 1 1 y u) (gaussianReal 0 1) (stationaryLaw 1 1) := by
      refine ⟨((measurable_stationaryPath_uncurry 1 1).comp
        (measurable_id.prodMk measurable_const)).aemeasurable, ?_⟩
      rw [hG.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_one]
    have hm_sp : Measurable fun y : ℝ≥0 → ℝ => stationaryPath 1 1 y u :=
      (measurable_stationaryPath_uncurry 1 1).comp (measurable_id.prodMk measurable_const)
    have hmap_sp := lintegral_map (μ := stationaryLaw 1 1)
      (f := fun z : ℝ => ENNReal.ofReal ((a + c0 * z) ^ 2)) (by fun_prop) hm_sp
    rw [hlaw.map_eq] at hmap_sp
    change ∫⁻ y, ENNReal.ofReal ((a + c0 * stationaryPath 1 1 y u) ^ 2) ∂(stationaryLaw 1 1) ≤ _
    rw [← hmap_sp]
    have hsq1 : ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂(gaussianReal 0 1) ≤ ENNReal.ofReal 1 := by
      have hint : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
      have hvar_id : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
        have hv := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral aemeasurable_id] at hv
        simpa [integral_id_gaussianReal] using hv
      rw [hvar_id]
    simpa only [ENNReal.ofReal_one, mul_one, id_eq] using
      lintegral_sq_add_gaussian_odd_le (a := a) (c := c0) (f := id) measurable_id
        (Eventually.of_forall fun _ => rfl) hsq1
  refine (lintegral_mono hinner).trans ?_
  have hm_f1 : Measurable fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (q.1 ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)
  have hm_f2 : Measurable fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (q.2.1 ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_fst.comp measurable_snd).pow_const 2)
  rw [lintegral_add_left hm_f1, lintegral_map hm_f1 (hA1_m.prodMk (hC1_m.prodMk hU1_m)),
    lintegral_map hm_f2 (hA1_m.prodMk (hC1_m.prodMk hU1_m))]
  gcongr
  have hC1_le : ∀ p, ENNReal.ofReal ((C1 p) ^ 2)
      ≤ ENNReal.ofReal ((1 / 10000 : ℝ) ^ 2 * Real.exp 2)
        * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p)))) := fun p => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [C1, PathSample.logNorm]; rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
      ← Real.exp_add]; push_cast
    have hst := Unisono.Solutions.Adaptive.Unified.sigmoid_mul_tanh_le_one
      (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 (M p)))
      (PathSample.devGP (extractHyper p.1) x 1 (τ p))
    rw [show (1 / 10000 : ℝ) ^ 2 * Real.exp 2 * Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p)))
        = Real.exp (2 * Real.log (1 / 10000) + 2 + (4 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p))) by
      rw [show (1 / 10000 : ℝ) ^ 2 = Real.exp (2 * Real.log (1 / 10000)) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.exp_log (by norm_num)],
        ← Real.exp_add, ← Real.exp_add]]
    exact Real.exp_le_exp.mpr (by linarith)
  refine (lintegral_mono hC1_le).trans_eq ?_
  rw [lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 2 m)
    (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    measurable_const hM_m
    (fun m θ₁ θ₂ ω hne' => by
      have hM_eq : M (θ₁, ω) = M (θ₂, ω) := by
        unfold M PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
        dsimp only
        rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hτ_noG2 m θ₁ θ₂ ω hne']
      exact Prod.ext rfl hM_eq) (4 / 5),
    lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; unfold fpDevGpErrSq; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Single-block orthogonal `L²` bound on clean device report error (`unified_devReportClean_orthog_sq_le`):**
for ANY deterministic cap `B ≥ 0` on `backlog (hostPaused h) (q p)` and any random time `τ p`
independent of `(devReportGP x, devRegimeParam x 2 _, devRegimeParam x 6 _, devRegimeParam x 7 _,
devBiasParam x 2 _, devBiasParam x 3 _)`:
`∫⁻ ofReal ((qErr + gpErr + pBias * min bl B + devBiasStep)^2)`
`≤ ofReal (fpDevQErrSq + fpDevGpErrSq + B^2 * fpDevPBiasSq) + ofReal fpDevBiasAmpSq * P(0 < backlog (devBiasEp) (τ p))`! -/
theorem unified_devReportClean_orthog_sq_le (dep : Deployment H R) (x : Option (Fin R))
    {B : ℝ} (hB : 0 ≤ B) {τ q : UnifiedSpace H R → Time}
    (hτ_m : Measurable τ)
    (hτ_noGP : ∀ θ ω₁ ω₂, (∀ d ≠ .devReportGP x, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂))
    (hq_noGP : ∀ θ ω₁ ω₂, (∀ d ≠ .devReportGP x, ω₁ d = ω₂ d) → q (θ, ω₁) = q (θ, ω₂))
    (hτ_noG2 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 2 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noG6 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 6 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noG7 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 7 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hq_noG7 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 7 m, θ₁ c = θ₂ c) → q (θ₁, ω) = q (θ₂, ω))
    (hτ_noB2 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devBiasParam x 2 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noB3 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devBiasParam x 3 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hq_noB3 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devBiasParam x 3 m, θ₁ c = θ₂ c) → q (θ₁, ω) = q (θ₂, ω))
    (hbl_m : Measurable fun p : UnifiedSpace H R =>
      backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x)) (q p)) :
    let h := PathSample.devHost dep x
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((
        let m := PathSample.hostRegime (extractHyper p.1) h (τ p)
        let gpErr := devGpErrAt dep x (τ p) p
        let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) ((extractHyper p.1) (.devQuantStepG x))
        let qErr := qStep * (Int.fract (τ p / qStep + (extractDyn p.2) (.devQuantU x 0)) - 1 / 2)
        let pBias := PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs (extractHyper p.1) h)
          (2 / 5) ((extractHyper p.1) (.devRegimeParam x 6 m))
          * Real.tanh ((extractHyper p.1) (.devRegimeParam x 7 m))
        let bl := min (backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (q p)) B
        qErr + gpErr + pBias * bl + PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep x (τ p)) ^ 2)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevQErrSq + fpDevGpErrSq + B ^ 2 * fpDevPBiasSq)
        + ENNReal.ofReal fpDevBiasAmpSq
          * unifiedMeasure {p : UnifiedSpace H R |
              0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) (τ p)} := by
  intro h
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  have hbias_busy_m : MeasurableSet {p : UnifiedSpace H R |
      0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) (τ p)} :=
    measurableSet_lt measurable_const (measurable_backlog_devBiasEp dep x hτ_m)
  let qErrFn : UnifiedSpace H R → ℝ := fun p =>
    let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (p.1 (.devQuantStepG x))
    qStep * (Int.fract (τ p / qStep + p.2 (.devQuantU x 0)) - 1 / 2)
  have hqErr_m : Measurable qErrFn := by
    unfold qErrFn PathSample.logNorm
    have hq1 : Measurable fun p : UnifiedSpace H R => p.1 (.devQuantStepG x) :=
      (measurable_pi_apply (HyperCoord.devQuantStepG x : HyperCoord H R)).comp measurable_fst
    have hq2 : Measurable fun p : UnifiedSpace H R => p.2 (.devQuantU x 0) :=
      (measurable_pi_apply (DynCoord.devQuantU x 0 : DynCoord H R)).comp measurable_snd
    have hfr : Measurable fun p : UnifiedSpace H R =>
        Int.fract (τ p / Real.exp (Real.log (1 / 2000) + 1 / 2 * p.1 (.devQuantStepG x))
          + p.2 (.devQuantU x 0)) :=
      measurable_fract.comp ((hτ_m.div (by fun_prop)).add hq2)
    exact (by fun_prop : Measurable fun p : UnifiedSpace H R =>
      Real.exp (Real.log (1 / 2000) + 1 / 2 * p.1 (.devQuantStepG x))).mul (hfr.sub measurable_const)
  let pBiasAmp : UnifiedSpace H R → ℝ := fun p =>
    PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * p.1 (.xiHostOs h)) (2 / 5)
      (p.1 (.devRegimeParam x 6 (M p)))
    * min (backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (q p)) B
  have hpBiasAmp_m : Measurable pBiasAmp := by
    have hxi : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
    have hg6 := measurable_hyperRegimeEval' (Z := fun m θ => θ (.devRegimeParam x 6 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 6 m : HyperCoord H R)) hM_m
    exact (Real.measurable_exp.comp
      ((measurable_const.add (measurable_const.mul hxi)).add (measurable_const.mul hg6))).mul
      (hbl_m.min measurable_const)
  let pBiasTerm : UnifiedSpace H R → ℝ := fun p =>
    pBiasAmp p * Real.tanh (p.1 (.devRegimeParam x 7 (M p)))
  have htanh_m : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hpBias_m : Measurable pBiasTerm := by
    have hg7 := measurable_hyperRegimeEval' (Z := fun m θ => θ (.devRegimeParam x 7 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 7 m : HyperCoord H R)) hM_m
    exact hpBiasAmp_m.mul (htanh_m.comp hg7)
  let biasAmp : UnifiedSpace H R → ℝ := fun p =>
    if 0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) (τ p) then
      devBiasAmpK (p.1 (.devBiasParam x 2 (M p)))
    else 0
  have hbiasAmp_m : Measurable biasAmp := by
    have hg2 := measurable_hyperRegimeEval' (Z := fun m θ => θ (.devBiasParam x 2 m))
      (fun m => measurable_pi_apply (HyperCoord.devBiasParam x 2 m : HyperCoord H R)) hM_m
    exact Measurable.ite hbias_busy_m
      (Real.measurable_exp.comp (measurable_const.add (measurable_const.mul hg2))) measurable_const
  let biasTerm : UnifiedSpace H R → ℝ := fun p =>
    biasAmp p * (if 0 ≤ p.1 (.devBiasParam x 3 (M p)) then (1 : ℝ) else -1)
  have hbias_m : Measurable biasTerm := by
    have hg3 := measurable_hyperRegimeEval' (Z := fun m θ => θ (.devBiasParam x 3 m))
      (fun m => measurable_pi_apply (HyperCoord.devBiasParam x 3 m : HyperCoord H R)) hM_m
    exact hbiasAmp_m.mul (Measurable.ite (measurableSet_le measurable_const hg3)
      measurable_const measurable_const)
  -- Step 1: Strip `gpErr`
  have hstep1 : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((qErrFn p + devGpErrAt dep x (τ p) p + pBiasTerm p + biasTerm p) ^ 2)
        ∂unifiedMeasure
      ≤ (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((qErrFn p + pBiasTerm p + biasTerm p) ^ 2) ∂unifiedMeasure)
        + ENNReal.ofReal fpDevGpErrSq := by
    have hreord : ∀ p, (qErrFn p + devGpErrAt dep x (τ p) p + pBiasTerm p + biasTerm p) ^ 2
        = ((qErrFn p + pBiasTerm p + biasTerm p) + devGpErrAt dep x (τ p) p) ^ 2 := fun p => by ring
    simp_rw [hreord]
    refine devReport_strip_gp_le dep x hτ_m ((hqErr_m.add hpBias_m).add hbias_m) hτ_noGP ?_ hτ_noG2
    intro θ ω₁ ω₂ hne'
    have hτ_eq := hτ_noGP θ ω₁ ω₂ hne'
    have hq_eq := hq_noGP θ ω₁ ω₂ hne'
    have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hτ_eq]
    have hqE : qErrFn (θ, ω₁) = qErrFn (θ, ω₂) := by
      dsimp only [qErrFn]; rw [hτ_eq, hne' (.devQuantU x 0) (by simp)]
    have hhp : PathSample.hostPaused (extractHyper θ) (extractDyn ω₁) h
        = PathSample.hostPaused (extractHyper θ) (extractDyn ω₂) h := by
      unfold PathSample.hostPaused; dsimp only
      have hc0 : (fun m => (extractDyn ω₁) (.hostPauseCells h 0 m))
          = fun m => (extractDyn ω₂) (.hostPauseCells h 0 m) := funext fun m => by
        change pausedPath (ω₁ (.hostPauseCells h 0 m)) = pausedPath (ω₂ (.hostPauseCells h 0 m))
        rw [hne' (.hostPauseCells h 0 m) (by simp)]
      have hc1 : (fun m => (extractDyn ω₁) (.hostPauseCells h 1 m))
          = fun m => (extractDyn ω₂) (.hostPauseCells h 1 m) := funext fun m => by
        change pausedPath (ω₁ (.hostPauseCells h 1 m)) = pausedPath (ω₂ (.hostPauseCells h 1 m))
        rw [hne' (.hostPauseCells h 1 m) (by simp)]
      rw [hc0, hc1]
    have hdb : PathSample.devBiasEp (extractHyper θ) (extractDyn ω₁) dep x
        = PathSample.devBiasEp (extractHyper θ) (extractDyn ω₂) dep x := by
      unfold PathSample.devBiasEp; dsimp only
      have hc0 : (fun m => (extractDyn ω₁) (.devBiasCells x 0 m))
          = fun m => (extractDyn ω₂) (.devBiasCells x 0 m) := funext fun m => by
        change pausedPath (ω₁ (.devBiasCells x 0 m)) = pausedPath (ω₂ (.devBiasCells x 0 m))
        rw [hne' (.devBiasCells x 0 m) (by simp)]
      have hc1 : (fun m => (extractDyn ω₁) (.devBiasCells x 1 m))
          = fun m => (extractDyn ω₂) (.devBiasCells x 1 m) := funext fun m => by
        change pausedPath (ω₁ (.devBiasCells x 1 m)) = pausedPath (ω₂ (.devBiasCells x 1 m))
        rw [hne' (.devBiasCells x 1 m) (by simp)]
      rw [hc0, hc1]
    have hpB : pBiasTerm (θ, ω₁) = pBiasTerm (θ, ω₂) := by
      dsimp only [pBiasTerm, pBiasAmp]; rw [hM_eq, hq_eq, hhp]
    have hbT : biasTerm (θ, ω₁) = biasTerm (θ, ω₂) := by
      dsimp only [biasTerm, biasAmp]; rw [hM_eq, hτ_eq, hdb]
    rw [hqE, hpB, hbT]
  -- Step 2: Strip `biasTerm`
  have hstep2 : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((qErrFn p + pBiasTerm p + biasTerm p) ^ 2)
        ∂unifiedMeasure
      ≤ (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((qErrFn p + pBiasTerm p) ^ 2) ∂unifiedMeasure)
        + (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((biasAmp p) ^ 2) ∂unifiedMeasure) := by
    let sgnFn : ℝ → ℝ := fun z => if 0 ≤ z then 1 else -1
    have hsgn_m : Measurable sgnFn :=
      Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
    have hsgn_odd : ∀ᵐ z ∂(gaussianReal 0 1), sgnFn (-z) = -sgnFn z := by
      have h0 : gaussianReal 0 1 {0} = 0 := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0),
          Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
      have hae : ∀ᵐ z ∂(gaussianReal 0 1), z ≠ 0 := by
        rw [ae_iff]
        have hset : {z : ℝ | ¬ z ≠ 0} = {0} := by ext z; simp
        rw [hset]; exact h0
      refine hae.mono fun z hz => ?_
      dsimp only [sgnFn]
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; norm_num
      · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
    have hsgn_sq : ∫⁻ z : ℝ, ENNReal.ofReal ((sgnFn z) ^ 2) ∂(gaussianReal 0 1) ≤ ENNReal.ofReal 1 := by
      have h1 : ∀ z, ENNReal.ofReal ((sgnFn z) ^ 2) = ENNReal.ofReal 1 := fun z => by
        dsimp only [sgnFn]; split_ifs <;> norm_num
      simp_rw [h1]; rw [lintegral_const, measure_univ, mul_one]
    exact strip_regime_odd (c := fun m => .devBiasParam x 3 m)
      (fun _ z => z) (fun _ => measurable_id) (fun _ => Measure.map_id) (fun _ => ⟨0⟩)
      hsgn_m hsgn_odd hsgn_sq hM_m (hqErr_m.add hpBias_m) hbiasAmp_m
      fun m θ₁ θ₂ ω hne' => by
        have hτ_eq := hτ_noB3 m θ₁ θ₂ ω hne'
        have hq_eq := hq_noB3 m θ₁ θ₂ ω hne'
        have hM_eq : M (θ₁, ω) = M (θ₂, ω) := by
          unfold M PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
          dsimp only; rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hτ_eq]
        have hhp := hostPaused_eq_of_hyper_eq (h := h) (ω := ω)
          (hne' (.swHostCells h) (by simp)) (hne' (.swHostRateG h) (by simp))
          (hne' (.xiHostOs h) (by simp)) (hne' (.xiHostNet h) (by simp))
          (hne' .xiGlobalNet (by simp))
          (hne' (.hostModGP h 0) (by simp)) (hne' (.hostModTimeG h 0) (by simp))
          (hne' (.hostModGP h 1) (by simp)) (hne' (.hostModTimeG h 1) (by simp))
          (fun idx k => hne' (.hostRegimeParam h idx k) (by simp))
        have hdb := devBiasEp_eq_of_hyper_eq dep x (ω := ω)
          (hne' (.swHostCells h) (by simp)) (hne' (.swHostRateG h) (by simp))
          (hne' (.xiHostOs h) (by simp)) (fun k => hne' (.devBiasParam x 0 k) (by simp))
          (fun k => hne' (.devBiasParam x 1 k) (by simp))
        have hqE : qErrFn (θ₁, ω) = qErrFn (θ₂, ω) := by
          dsimp only [qErrFn]; rw [hτ_eq, hne' (.devQuantStepG x) (by simp)]
        have hpB : pBiasTerm (θ₁, ω) = pBiasTerm (θ₂, ω) := by
          dsimp only [pBiasTerm, pBiasAmp]; rw [hM_eq, hq_eq, hhp, hne' (.xiHostOs h) (by simp),
            hne' (.devRegimeParam x 6 _) (by simp), hne' (.devRegimeParam x 7 _) (by simp)]
        have hbA : biasAmp (θ₁, ω) = biasAmp (θ₂, ω) := by
          dsimp only [biasAmp]; rw [hM_eq, hτ_eq, hdb, hne' (.devBiasParam x 2 _) (by simp)]
        exact Prod.ext (by rw [hqE, hpB]) (Prod.ext hbA hM_eq)
  -- Step 3: Strip `pBiasTerm`
  have hstep3 : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((qErrFn p + pBiasTerm p) ^ 2) ∂unifiedMeasure
      ≤ (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((qErrFn p) ^ 2) ∂unifiedMeasure)
        + (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((pBiasAmp p) ^ 2) ∂unifiedMeasure) := by
    have htanh_sq : ∫⁻ z : ℝ, ENNReal.ofReal ((Real.tanh z) ^ 2) ∂(gaussianReal 0 1) ≤ ENNReal.ofReal 1 := by
      have h1 : ∀ z, ENNReal.ofReal ((Real.tanh z) ^ 2) ≤ ENNReal.ofReal 1 := fun z =>
        ENNReal.ofReal_le_ofReal (by
          have hsq : |Real.tanh z| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_tanh_lt_one z).le 2
          rwa [sq_abs, one_pow] at hsq)
      exact (lintegral_mono h1).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    exact strip_regime_odd (c := fun m => .devRegimeParam x 7 m)
      (fun _ z => z) (fun _ => measurable_id) (fun _ => Measure.map_id) (fun _ => ⟨0⟩)
      htanh_m (Eventually.of_forall Real.tanh_neg) htanh_sq hM_m hqErr_m hpBiasAmp_m
      fun m θ₁ θ₂ ω hne' => by
        have hτ_eq := hτ_noG7 m θ₁ θ₂ ω hne'
        have hq_eq := hq_noG7 m θ₁ θ₂ ω hne'
        have hM_eq : M (θ₁, ω) = M (θ₂, ω) := by
          unfold M PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
          dsimp only; rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hτ_eq]
        have hhp := hostPaused_eq_of_hyper_eq (h := h) (ω := ω)
          (hne' (.swHostCells h) (by simp)) (hne' (.swHostRateG h) (by simp))
          (hne' (.xiHostOs h) (by simp)) (hne' (.xiHostNet h) (by simp))
          (hne' .xiGlobalNet (by simp))
          (hne' (.hostModGP h 0) (by simp)) (hne' (.hostModTimeG h 0) (by simp))
          (hne' (.hostModGP h 1) (by simp)) (hne' (.hostModTimeG h 1) (by simp))
          (fun idx k => hne' (.hostRegimeParam h idx k) (by simp))
        have hqE : qErrFn (θ₁, ω) = qErrFn (θ₂, ω) := by
          dsimp only [qErrFn]; rw [hτ_eq, hne' (.devQuantStepG x) (by simp)]
        have hpA : pBiasAmp (θ₁, ω) = pBiasAmp (θ₂, ω) := by
          dsimp only [pBiasAmp]; rw [hM_eq, hq_eq, hhp, hne' (.xiHostOs h) (by simp),
            hne' (.devRegimeParam x 6 _) (by simp)]
        exact Prod.ext hqE (Prod.ext hpA hM_eq)
  -- Step 4: Bound each remaining square
  have hQ_bd : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((qErrFn p) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevQErrSq := by
    rw [← unified_devQErrEnv_sq_lintegral_eq x]
    refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_
    have h1 := abs_devQErr_le_env p x (τ p)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at h2
  have hP_bd : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((pBiasAmp p) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (B ^ 2 * fpDevPBiasSq) := by
    have hle_p : ∀ p, ENNReal.ofReal ((pBiasAmp p) ^ 2)
        ≤ ENNReal.ofReal (B ^ 2 * (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (M p)))) := fun p => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [pBiasAmp]; rw [mul_pow]
      have hbl_le : (min (backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (q p)) B) ^ 2
          ≤ B ^ 2 :=
        pow_le_pow_left₀ (le_min (backlog_nonneg _ _) hB) (min_le_right _ _) 2
      have hln : (PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * p.1 (.xiHostOs h)) (2 / 5)
            (p.1 (.devRegimeParam x 6 (M p)))) ^ 2
          = (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))
            * Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (M p))) := by
        unfold PathSample.logNorm; rw [← Real.exp_natCast_mul]; push_cast
        rw [show (2 : ℝ) * (Real.log (1 / 200) + 3 / 5 * p.1 (.xiHostOs h)
              + 2 / 5 * p.1 (.devRegimeParam x 6 (M p)))
            = Real.log ((1 / 200 : ℝ) ^ 2) + (6 / 5 : ℝ) * p.1 (.xiHostOs h)
              + (4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (M p)) by
          rw [Real.log_pow]; push_cast; ring, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
      rw [hln]; nlinarith [Real.exp_pos ((6 / 5 : ℝ) * p.1 (.xiHostOs h)),
        Real.exp_pos ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 6 (M p)))]
    refine (lintegral_mono hle_p).trans_eq ?_
    have hWm : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (B ^ 2 * (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))) := by
      have : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
        (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
      fun_prop
    rw [lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 6 m)
      (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      hWm hM_m
      (fun m θ₁ θ₂ ω hne' => by
        have hM_eq : M (θ₁, ω) = M (θ₂, ω) := by
          unfold M PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
          dsimp only; rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hτ_noG6 m θ₁ θ₂ ω hne']
        exact Prod.ext (by dsimp only; rw [hne' (.xiHostOs h) (by simp)]) hM_eq) (4 / 5)]
    have hxi_int : ∫⁻ p : UnifiedSpace H R,
          ENNReal.ofReal (B ^ 2 * (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          ∂unifiedMeasure
        = ENNReal.ofReal (B ^ 2 * (1 / 200 : ℝ) ^ 2 * Real.exp (18 / 25)) := by
      have hrew : ∀ p : UnifiedSpace H R,
          ENNReal.ofReal (B ^ 2 * (1 / 200 : ℝ) ^ 2 * Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h)))
          = ENNReal.ofReal (B ^ 2 * (1 / 200 : ℝ) ^ 2)
            * ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * p.1 (.xiHostOs h))) := fun p =>
        ENNReal.ofReal_mul (by positivity)
      simp_rw [hrew]
      rw [lintegral_const_mul _ (by fun_prop),
        lintegral_unified_fst (f := fun θ : HyperSpace H R =>
          ENNReal.ofReal (Real.exp ((6 / 5 : ℝ) * θ (.xiHostOs h)))) (by fun_prop),
        lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (6 / 5),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; norm_num
    rw [hxi_int, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold fpDevPBiasSq
    rw [show B ^ 2 * (1 / 200 : ℝ) ^ 2 * Real.exp (18 / 25) * Real.exp ((4 / 5 : ℝ) ^ 2 / 2)
        = B ^ 2 * ((1 / 200 : ℝ) ^ 2 * (Real.exp (18 / 25) * Real.exp ((4 / 5 : ℝ) ^ 2 / 2))) by ring,
      ← Real.exp_add]; congr 3; norm_num
  have hB_bd : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((biasAmp p) ^ 2) ∂unifiedMeasure
      = ENNReal.ofReal fpDevBiasAmpSq
        * unifiedMeasure {p : UnifiedSpace H R |
            0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) (τ p)} := by
    let E : Set (UnifiedSpace H R) := {p |
      0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) (τ p)}
    have hsep : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal ((biasAmp p) ^ 2)
        = E.indicator (fun _ => ENNReal.ofReal ((WorldPrior.biasSize.median : ℝ) ^ 2)) p
          * ENNReal.ofReal (Real.exp (2 * WorldPrior.biasSize.logSd * p.1 (.devBiasParam x 2 (M p)))) := fun p => by
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp]
        have hba : biasAmp p = devBiasAmpK (p.1 (.devBiasParam x 2 (M p))) :=
          ite_eq_left hp
        rw [hba, biasAmp_sq, ENNReal.ofReal_mul (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hp, zero_mul]
        have hba : biasAmp p = 0 := ite_eq_right hp
        rw [hba]; simp
    simp_rw [hsep]
    have hWm : Measurable (E.indicator fun _ : UnifiedSpace H R => ENNReal.ofReal ((WorldPrior.biasSize.median : ℝ) ^ 2)) :=
      measurable_const.indicator hbias_busy_m
    rw [lintegral_unified_regimeExp_eq (c := fun m => .devBiasParam x 2 m)
      (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      hWm hM_m
      (fun m θ₁ θ₂ ω hne' => by
        have hτ_eq := hτ_noB2 m θ₁ θ₂ ω hne'
        have hM_eq : M (θ₁, ω) = M (θ₂, ω) := by
          unfold M PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
          dsimp only; rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hτ_eq]
        have hdb := devBiasEp_eq_of_hyper_eq dep x (ω := ω)
          (hne' (.swHostCells h) (by simp)) (hne' (.swHostRateG h) (by simp))
          (hne' (.xiHostOs h) (by simp)) (fun k => hne' (.devBiasParam x 0 k) (by simp))
          (fun k => hne' (.devBiasParam x 1 k) (by simp))
        refine Prod.ext ?_ hM_eq
        have heff : ((θ₁, ω) ∈ E) ↔ ((θ₂, ω) ∈ E) := by
          change (0 < backlog (PathSample.devBiasEp (extractHyper θ₁) (extractDyn ω) dep x) (τ (θ₁, ω)))
            ↔ (0 < backlog (PathSample.devBiasEp (extractHyper θ₂) (extractDyn ω) dep x) (τ (θ₂, ω)))
          rw [hdb, hτ_eq]
        by_cases hp1 : (θ₁, ω) ∈ E
        · rw [Set.indicator_of_mem hp1, Set.indicator_of_mem (heff.mp hp1)]
        · rw [Set.indicator_of_notMem hp1, Set.indicator_of_notMem (mt heff.mpr hp1)]) (2 * WorldPrior.biasSize.logSd),
      lintegral_indicator_const hbias_busy_m]
    rw [mul_right_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    unfold fpDevBiasAmpSq Unisono.Solutions.Adaptive.Unified.biasAmplitudeSq
    rw [show ((2 : ℝ) * WorldPrior.biasSize.logSd)^2 / 2 = 2 * WorldPrior.biasSize.logSd^2 by ring]
  have hgoal_eq : (fun p : UnifiedSpace H R => ENNReal.ofReal ((
        let m := PathSample.hostRegime (extractHyper p.1) h (τ p)
        let gpErr := devGpErrAt dep x (τ p) p
        let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) ((extractHyper p.1) (.devQuantStepG x))
        let qErr := qStep * (Int.fract (τ p / qStep + (extractDyn p.2) (.devQuantU x 0)) - 1 / 2)
        let pBias := PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs (extractHyper p.1) h)
          (2 / 5) ((extractHyper p.1) (.devRegimeParam x 6 m))
          * Real.tanh ((extractHyper p.1) (.devRegimeParam x 7 m))
        let bl := min (backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (q p)) B
        qErr + gpErr + pBias * bl + PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep x (τ p)) ^ 2))
      = fun p => ENNReal.ofReal ((qErrFn p + devGpErrAt dep x (τ p) p + pBiasTerm p + biasTerm p) ^ 2) :=
    funext fun p => by
      congr 2
      have hq : (let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) ((extractHyper p.1) (.devQuantStepG x))
          qStep * (Int.fract (τ p / qStep + (extractDyn p.2) (.devQuantU x 0)) - 1 / 2)) = qErrFn p := rfl
      have hpb : PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs (extractHyper p.1) h)
            (2 / 5) ((extractHyper p.1) (.devRegimeParam x 6 (M p)))
            * Real.tanh ((extractHyper p.1) (.devRegimeParam x 7 (M p)))
            * min (backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (q p)) B
          = pBiasTerm p := by
        change PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * p.1 (.xiHostOs h)) (2 / 5)
            (p.1 (.devRegimeParam x 6 (M p))) * Real.tanh (p.1 (.devRegimeParam x 7 (M p)))
            * min (backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (q p)) B
          = pBiasAmp p * Real.tanh (p.1 (.devRegimeParam x 7 (M p)))
        dsimp only [pBiasAmp]; ring
      have hbt : PathSample.devBiasStep (extractHyper p.1) (extractDyn p.2) dep x (τ p) = biasTerm p := by
        unfold PathSample.devBiasStep; dsimp only [biasTerm, biasAmp, M]
        by_cases hb : 0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) (τ p)
        · rw [ite_eq_left hb, ite_eq_left hb]
          change (if 0 ≤ p.1 (.devBiasParam x 3 (PathSample.hostRegime (extractHyper p.1) h (τ p)))
              then (1 : ℝ) else -1)
            * devBiasAmpK
                (p.1 (.devBiasParam x 2 (PathSample.hostRegime (extractHyper p.1) h (τ p)))) = _
          ring
        · rw [ite_eq_right hb, ite_eq_right hb]; simp
      dsimp only; rw [hq, hpb, hbt]
  rw [hgoal_eq]
  calc _ ≤ (∫⁻ p, ENNReal.ofReal ((qErrFn p + pBiasTerm p + biasTerm p) ^ 2) ∂unifiedMeasure)
            + ENNReal.ofReal fpDevGpErrSq := hstep1
    _ ≤ ((∫⁻ p, ENNReal.ofReal ((qErrFn p + pBiasTerm p) ^ 2) ∂unifiedMeasure)
            + (∫⁻ p, ENNReal.ofReal ((biasAmp p) ^ 2) ∂unifiedMeasure))
            + ENNReal.ofReal fpDevGpErrSq := by gcongr
    _ ≤ (((∫⁻ p, ENNReal.ofReal ((qErrFn p) ^ 2) ∂unifiedMeasure)
            + (∫⁻ p, ENNReal.ofReal ((pBiasAmp p) ^ 2) ∂unifiedMeasure))
            + (∫⁻ p, ENNReal.ofReal ((biasAmp p) ^ 2) ∂unifiedMeasure))
            + ENNReal.ofReal fpDevGpErrSq := by gcongr
    _ ≤ ((ENNReal.ofReal fpDevQErrSq + ENNReal.ofReal (B ^ 2 * fpDevPBiasSq))
            + ENNReal.ofReal fpDevBiasAmpSq
              * unifiedMeasure {p | 0 < backlog (PathSample.devBiasEp (extractHyper p.1)
                  (extractDyn p.2) dep x) (τ p)})
            + ENNReal.ofReal fpDevGpErrSq := by rw [hB_bd]; gcongr
    _ = ENNReal.ofReal (fpDevQErrSq + fpDevGpErrSq + B ^ 2 * fpDevPBiasSq)
          + ENNReal.ofReal fpDevBiasAmpSq
            * unifiedMeasure {p | 0 < backlog (PathSample.devBiasEp (extractHyper p.1)
                (extractDyn p.2) dep x) (τ p)} := by
          have hq := fpDevQErrSq_pos.le; have hg := fpDevGpErrSq_pos.le; have hp := fpDevPBiasSq_pos.le
          rw [ENNReal.ofReal_add (add_nonneg hq hg) (mul_nonneg (sq_nonneg B) hp),
            ENNReal.ofReal_add hq hg]
          ac_rfl

section BiasWindows

set_option linter.concreteInstances false
variable [population : WorldPrior ℝ] [support : TimingSupport population]

omit support in
private theorem captureAt_zero_eq (dep : Deployment H R) (p : UnifiedSpace H R) :
    PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep 0 = 0 := by
  unfold PathSample.captureAt PathSample.devTimeOf
  rw [Nat.cast_zero, zero_div, add_zero]
  have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2)
    (extractRegular p.1 p.2) dep none
  have hbd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep none
  have hsurj := clockAdvance_surjective hcont
    (clockAdvance_tendsto_atTop_of_bdd hcont hbd)
    (clockAdvance_tendsto_atBot_of_bdd hcont hbd)
  exact (clockAdvance_strictMono hcont).injective (clockAdvance_clockAdvanceTime hsurj _)

private theorem captureBlock_step_le [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R) (b : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b * cfg.capBlock)
      + Real.exp (-maxClockLogRate) * cfg.blockDur
      ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((b + 1) * cfg.capBlock) := by
  intro cfg
  have hle : b * cfg.capBlock ≤ (b + 1) * cfg.capBlock := Nat.mul_le_mul_right _ (Nat.le_succ b)
  have h1 := (Unisono.Solutions.Adaptive.Unified.unifiedWorld_capture_sub_bounds dep p hle).1
  have hdiff : ((((b + 1) * cfg.capBlock : ℕ) : ℝ) - ((b * cfg.capBlock : ℕ) : ℝ)) / dep.rate
      = cfg.blockDur := by
    unfold AlgConfig.blockDur
    change ((((b + 1) * cfg.capBlock : ℕ) : ℝ) - ((b * cfg.capBlock : ℕ) : ℝ)) / dep.rate
      = (cfg.capBlock : ℝ) / dep.rate
    push_cast; ring
  rw [hdiff] at h1
  have h1' : Real.exp (-maxClockLogRate) * cfg.blockDur
      ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((b + 1) * cfg.capBlock)
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b * cfg.capBlock) := h1
  linarith

private theorem captureBlock_horizon_le [DecidableEq H] (dep : Deployment H R) (R_w : ℕ) {T : Time}
    (hT : 0 ≤ T) (p : UnifiedSpace H R) :
    let cfg := AlgConfig.ofDeployment dep
    let M := Nat.ceil (Real.exp maxClockLogRate * T / cfg.blockDur) + 1
    PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((M + R_w) * cfg.capBlock)
      ≤ Real.exp (2 * maxClockLogRate) * T
        + (2 + (R_w : ℝ)) * Real.exp maxClockLogRate * cfg.blockDur := by
  intro cfg M
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right (dep.devBlockSize_pos none)
  have hbd_pos : 0 < cfg.blockDur := by
    unfold AlgConfig.blockDur
    exact div_pos (Nat.cast_pos.mpr (hcb_eq ▸ dep.devBlockSize_pos none)) dep.rate_pos
  have hsub := (Unisono.Solutions.Adaptive.Unified.unifiedWorld_capture_sub_bounds dep p (Nat.zero_le ((M + R_w) * cfg.capBlock))).2
  have h0 : (unifiedWorld dep p).source.capture 0 = 0 := captureAt_zero_eq dep p
  have hcast : ((((M + R_w) * cfg.capBlock : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / dep.rate
      = ((M : ℝ) + (R_w : ℝ)) * cfg.blockDur := by
    unfold AlgConfig.blockDur
    change ((((M + R_w) * cfg.capBlock : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / dep.rate
      = ((M : ℝ) + (R_w : ℝ)) * ((cfg.capBlock : ℝ) / dep.rate)
    push_cast; ring
  rw [h0, sub_zero, hcast] at hsub
  have hM_le : (M : ℝ) ≤ (Real.exp maxClockLogRate / cfg.blockDur) * T + 2 := by
    dsimp only [M]
    have hlt := Nat.ceil_lt_add_one (a := Real.exp maxClockLogRate * T / cfg.blockDur)
      (div_nonneg (mul_nonneg (Real.exp_pos _).le hT) hbd_pos.le)
    have hmul_div : Real.exp maxClockLogRate * T / cfg.blockDur
        = (Real.exp maxClockLogRate / cfg.blockDur) * T := by ring
    push_cast; linarith
  have hMb : ((M : ℝ) + (R_w : ℝ)) * cfg.blockDur
      ≤ Real.exp maxClockLogRate * T + (2 + (R_w : ℝ)) * cfg.blockDur := by
    have h1 := mul_le_mul_of_nonneg_right hM_le hbd_pos.le
    have h2 : ((Real.exp maxClockLogRate / cfg.blockDur) * T + 2) * cfg.blockDur
        = Real.exp maxClockLogRate * T + 2 * cfg.blockDur := by field_simp [hbd_pos.ne']
    linarith
  have hexp2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate = Real.exp (2 * maxClockLogRate) := by
    rw [← Real.exp_add, ← two_mul]
  have h2 : Real.exp maxClockLogRate * (((M : ℝ) + (R_w : ℝ)) * cfg.blockDur)
      ≤ Real.exp (2 * maxClockLogRate) * T
        + (2 + (R_w : ℝ)) * Real.exp maxClockLogRate * cfg.blockDur := by
    have := mul_le_mul_of_nonneg_left hMb (Real.exp_pos maxClockLogRate).le
    calc Real.exp maxClockLogRate * (((M : ℝ) + (R_w : ℝ)) * cfg.blockDur)
        ≤ Real.exp maxClockLogRate * (Real.exp maxClockLogRate * T + (2 + (R_w : ℝ)) * cfg.blockDur) := this
      _ = (Real.exp maxClockLogRate * Real.exp maxClockLogRate) * T
            + (2 + (R_w : ℝ)) * Real.exp maxClockLogRate * cfg.blockDur := by ring
      _ = Real.exp (2 * maxClockLogRate) * T
            + (2 + (R_w : ℝ)) * Real.exp maxClockLogRate * cfg.blockDur := by rw [hexp2]
  exact le_trans hsub h2

/-- Helper: long-run jump-count bound for `devBiasEp dep none` over capture blocks `0 .. M(T) + R_w`. -/
private theorem devBiasEp_jumps_longRun_le [DecidableEq H] (dep : Deployment H R) (L R_w : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let X := fun (p : UnifiedSpace H R) => PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep none
    let t0 := fun (p : UnifiedSpace H R) (b : ℕ) =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b * cfg.capBlock)
    let M : Time → ℕ := fun T => Nat.ceil (Real.exp maxClockLogRate * T / cfg.blockDur) + 1
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (((Finset.range (M T + R_w)).filter fun j => X p (t0 p j) < X p (t0 p (j + 1))).card : ℝ≥0∞)
        * ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur) ∂unifiedMeasure)
      ≤ ENNReal.ofReal (Real.exp (3 * maxClockLogRate)
          * (2 * ((L + R_w : ℕ) : ℝ) * cfg.blockDur * fpDevBiasRate)) := by
  intro cfg X t0 M
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right (dep.devBlockSize_pos none)
  have hbd_pos : 0 < cfg.blockDur := by
    unfold AlgConfig.blockDur
    exact div_pos (Nat.cast_pos.mpr (hcb_eq ▸ dep.devBlockSize_pos none)) dep.rate_pos
  set δ : ℝ := Real.exp (-maxClockLogRate) * cfg.blockDur
  have hδ : 0 < δ := by positivity
  set C_rw : ℝ := (2 + (R_w : ℝ)) * Real.exp maxClockLogRate * cfg.blockDur
  have hEv : ∀ᶠ T : Time in atTop,
      (∫⁻ p, (((Finset.range (M T + R_w)).filter fun j => X p (t0 p j) < X p (t0 p (j + 1))).card : ℝ≥0∞)
        * ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur) ∂unifiedMeasure)
      ≤ ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur
          * (2 * fpDevBiasRate * (Real.exp (2 * maxClockLogRate) * T + C_rw + 2 * δ))) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT1
    have hT0 : 0 ≤ T := by linarith
    set K : ℕ := Nat.ceil ((Real.exp (2 * maxClockLogRate) * T + C_rw) / δ)
    have hK_ge : (Real.exp (2 * maxClockLogRate) * T + C_rw) / δ ≤ (K : ℝ) := Nat.le_ceil _
    have hK_lt : (K : ℝ) < (Real.exp (2 * maxClockLogRate) * T + C_rw) / δ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by dsimp only [C_rw]; positivity) hδ.le)
    have htMR_le : ∀ p, t0 p (M T + R_w) ≤ 0 + (K : ℝ) * δ := fun p => by
      have h1 := captureBlock_horizon_le dep R_w hT0 p
      have hK_mul : Real.exp (2 * maxClockLogRate) * T + C_rw ≤ (K : ℝ) * δ :=
        (div_le_iff₀ hδ).mp hK_ge
      change PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((M T + R_w) * cfg.capBlock) ≤ _
      dsimp only [M, C_rw] at h1 hK_mul ⊢; linarith
    have hK1_mul : ((K + 1 : ℕ) : ℝ) * δ ≤ Real.exp (2 * maxClockLogRate) * T + C_rw + 2 * δ := by
      have h1 := mul_lt_mul_of_pos_right hK_lt hδ
      rw [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne'] at h1
      push_cast; linarith
    have hpt : ∀ p : UnifiedSpace H R,
        (((Finset.range (M T + R_w)).filter fun j => X p (t0 p j) < X p (t0 p (j + 1))).card : ℝ≥0∞)
          ≤ 2 * ∑ k ∈ Finset.range (K + 1),
              ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                (fun _ => (1 : ℝ≥0∞)) p := fun p => by
      have hgrid := card_jump_random_times_le_two_mul_grid (X := X p) (t := t0 p)
        (switchedCox_monotone ..) hδ (by dsimp only [t0]; rw [zero_mul, captureAt_zero_eq dep p])
        (fun b => captureBlock_step_le dep p b) (htMR_le p)
      have hsum_eq : (((Finset.range (K + 1)).filter fun k : ℕ =>
            X p (0 + (k : ℝ) * δ) < X p (0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ≥0∞)
          = ∑ k ∈ Finset.range (K + 1),
              ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                (fun _ => (1 : ℝ≥0∞)) p := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : X p (0 + (k : ℝ) * δ) < X p (0 + ((k + 1 : ℕ) : ℝ) * δ)
        · rw [ite_eq_left hk, Set.indicator_of_mem hk]; simp
        · rw [ite_eq_right hk, Set.indicator_of_notMem hk]; simp
      rw [← hsum_eq]; exact_mod_cast hgrid
    have hm_ind : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
        ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
          (fun _ => (1 : ℝ≥0∞)) p := fun k =>
      measurable_const.indicator (measurableSet_lt (measurable_devBiasEp_at dep none _)
        (measurable_devBiasEp_at dep none _))
    have hmSum : Measurable fun p : UnifiedSpace H R => ∑ k ∈ Finset.range (K + 1),
        ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
          (fun _ => (1 : ℝ≥0∞)) p := Finset.measurable_sum _ fun k _ => hm_ind k
    have hint_sum : 2 * ∫⁻ p, ∑ k ∈ Finset.range (K + 1),
          ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
            (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
        ≤ ENNReal.ofReal (2 * fpDevBiasRate * (Real.exp (2 * maxClockLogRate) * T + C_rw + 2 * δ)) := by
      rw [lintegral_finset_sum_meas' unifiedMeasure _ _ fun k _ => hm_ind k]
      have hterm : ∀ k ∈ Finset.range (K + 1),
          ∫⁻ p, ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
              (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
            ≤ ENNReal.ofReal (fpDevBiasRate * δ) := fun k _ => by
        rw [lintegral_indicator_const (measurableSet_lt (measurable_devBiasEp_at dep none _)
          (measurable_devBiasEp_at dep none _)), one_mul]
        have hstep_k : (0 : ℝ) + (k : ℝ) * δ ≤ 0 + ((k + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
        have hbd := (unified_devBiasEp_inc_and_jump_le dep none hstep_k).2
        refine hbd.trans_eq (congrArg ENNReal.ofReal ?_); push_cast; ring
      calc _ ≤ 2 * ∑ _k ∈ Finset.range (K + 1), ENNReal.ofReal (fpDevBiasRate * δ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le
        _ = ENNReal.ofReal (2 * (fpDevBiasRate * (((K + 1 : ℕ) : ℝ) * δ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_ofNat,
                ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
        _ ≤ ENNReal.ofReal (2 * fpDevBiasRate * (Real.exp (2 * maxClockLogRate) * T + C_rw + 2 * δ)) :=
              ENNReal.ofReal_le_ofReal (by nlinarith [fpDevBiasRate_nonneg])
    calc ∫⁻ p, (((Finset.range (M T + R_w)).filter fun j => X p (t0 p j) < X p (t0 p (j + 1))).card : ℝ≥0∞)
            * ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur) ∂unifiedMeasure
        = ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur)
            * ∫⁻ p, (((Finset.range (M T + R_w)).filter fun j =>
                X p (t0 p j) < X p (t0 p (j + 1))).card : ℝ≥0∞) ∂unifiedMeasure := by
              simp_rw [mul_comm _ (ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur))]
              exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur)
            * (2 * ∫⁻ p, ∑ k ∈ Finset.range (K + 1),
                ({p' : UnifiedSpace H R | X p' (0 + (k : ℝ) * δ) < X p' (0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                  (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure) := by
              gcongr
              exact (lintegral_mono hpt).trans_eq (lintegral_const_mul _ hmSum)
      _ ≤ ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur)
            * ENNReal.ofReal (2 * fpDevBiasRate * (Real.exp (2 * maxClockLogRate) * T + C_rw + 2 * δ)) := by gcongr
      _ = ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur
            * (2 * fpDevBiasRate * (Real.exp (2 * maxClockLogRate) * T + C_rw + 2 * δ))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
  refine (longRun_mono_eventually' hEv).trans ?_
  have hrew : (fun T : Time => ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur
          * (2 * fpDevBiasRate * (Real.exp (2 * maxClockLogRate) * T + C_rw + 2 * δ))))
      = fun T => ENNReal.ofReal ((Real.exp (2 * maxClockLogRate)
            * (2 * ((L + R_w : ℕ) : ℝ) * cfg.blockDur * fpDevBiasRate)) * T
          + (((L + R_w : ℕ) : ℝ) * cfg.blockDur * (2 * fpDevBiasRate * (C_rw + 2 * δ)))) := by
    funext T; congr 1; ring
  rw [hrew]
  refine (longRun_ofReal_linear_add_const_le' _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  have hle : Real.exp (2 * maxClockLogRate) ≤ Real.exp (3 * maxClockLogRate) :=
    Real.exp_le_exp.mpr (by unfold maxClockLogRate; norm_num)
  exact mul_le_mul_of_nonneg_right hle (mul_nonneg (by positivity) fpDevBiasRate_nonneg)

omit support in
/-- Helper: split window-uniform `devBiasEp` busy-block indicator into initial `L` blocks,
per-block busy count, and `(L + R_w)` times jump count. -/
private theorem devBiasEp_window_card_split [DecidableEq H] (dep : Deployment H R) (L R_w : ℕ)
    (p : UnifiedSpace H R) (T : Time) :
    let cfg := AlgConfig.ofDeployment dep
    let X := PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep none
    let t0 := fun b : ℕ => PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b * cfg.capBlock)
    let M : ℕ := Nat.ceil (Real.exp maxClockLogRate * T / cfg.blockDur) + 1
    (((Finset.range M).filter fun b =>
        ∃ b' ∈ Finset.Icc (b - L) (b + R_w), 0 < backlog X (t0 b')).card : ℝ≥0∞)
      ≤ (L : ℝ≥0∞)
        + (((Finset.range M).filter fun b => 0 < backlog X (t0 b)).card : ℝ≥0∞)
        + ((L + R_w : ℕ) : ℝ≥0∞)
          * (((Finset.range (M + R_w)).filter fun j => X (t0 j) < X (t0 (j + 1))).card : ℝ≥0∞) := by
  intro cfg X t0 M
  set A := (Finset.range M).filter fun b => 0 < backlog X (t0 (b - L))
  set B := (Finset.range M).filter fun b =>
    ∃ j ∈ Finset.Ico (b - L) (b + R_w), X (t0 j) < X (t0 (j + 1))
  have hsub : ((Finset.range M).filter fun b =>
        ∃ b' ∈ Finset.Icc (b - L) (b + R_w), 0 < backlog X (t0 b')) ⊆ A ∪ B := by
    intro b hb
    obtain ⟨hbR, b', hb'I, hbl⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_union]
    by_cases h0 : 0 < backlog X (t0 (b - L))
    · exact Or.inl (Finset.mem_filter.mpr ⟨hbR, h0⟩)
    · right; refine Finset.mem_filter.mpr ⟨hbR, ?_⟩
      have hb'1 : b - L ≤ b' := (Finset.mem_Icc.mp hb'I).1
      have hb'2 : b' ≤ b + R_w := (Finset.mem_Icc.mp hb'I).2
      have hbl0 : backlog X (t0 (b - L)) = 0 :=
        le_antisymm (not_lt.mp h0) (backlog_nonneg _ _)
      have htle : t0 (b - L) ≤ t0 b' :=
        (PathSample.captureAt_strictMono _ _ (extractRegular p.1 p.2) dep).monotone
          (Nat.mul_le_mul_right _ hb'1)
      have hinc_pos : X (t0 (b - L)) < X (t0 b') := by
        have hbs := backlog_step_le (X := X) (switchedCox_tame ..) (switchedCox_monotone ..) htle
        rw [hbl0] at hbs
        have hmx : max 0 (0 - (t0 b' - t0 (b - L))) = 0 := max_eq_left (by linarith)
        rw [hmx, zero_add] at hbs; linarith
      by_contra hno; push Not at hno
      have hconst : ∀ k : ℕ, b - L + k ≤ b' → X (t0 (b - L + k)) ≤ X (t0 (b - L)) := fun k => by
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hk
            have hle1 := ih (by omega)
            have hstep_j := hno (b - L + k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            rw [show b - L + (k + 1) = (b - L + k) + 1 by omega]; linarith
      have hfinal := hconst (b' - (b - L)) (by omega)
      rw [Nat.add_sub_of_le hb'1] at hfinal; linarith
  have hA_le : A.card ≤ L + ((Finset.range M).filter fun b => 0 < backlog X (t0 b)).card := by
    have hpart : A ⊆ Finset.range L
        ∪ ((Finset.range M).filter fun b => 0 < backlog X (t0 b)).image (· + L) := by
      intro b hb
      obtain ⟨hbR, hbl⟩ := Finset.mem_filter.mp hb
      rw [Finset.mem_union]
      by_cases hlt : b < L
      · exact Or.inl (Finset.mem_range.mpr hlt)
      · right; rw [Finset.mem_image]
        refine ⟨b - L, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hbR; omega), hbl⟩, by omega⟩
    exact (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans (by
      rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_image_le _))
  have hB_le : B.card ≤ (L + R_w)
      * ((Finset.range (M + R_w)).filter fun j => X (t0 j) < X (t0 (j + 1))).card := by
    set J := (Finset.range (M + R_w)).filter fun j => X (t0 j) < X (t0 (j + 1))
    have hB_sub : B ⊆ J.biUnion fun j => Finset.Ico (j + 1 - R_w) (j + L + 1) := by
      intro b hb
      obtain ⟨hbR, j, hjI, hjlt⟩ := Finset.mem_filter.mp hb
      have hbM := Finset.mem_range.mp hbR
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hjI
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjlt⟩,
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    refine (Finset.card_le_card hB_sub).trans (Finset.card_biUnion_le.trans ?_)
    have hcard_ico : ∀ j ∈ J, (Finset.Ico (j + 1 - R_w) (j + L + 1)).card ≤ L + R_w := fun j _ => by
      rw [Nat.card_Ico]; omega
    exact (Finset.sum_le_sum hcard_ico).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hnat : ((Finset.range M).filter fun b =>
        ∃ b' ∈ Finset.Icc (b - L) (b + R_w), 0 < backlog X (t0 b')).card
      ≤ L + ((Finset.range M).filter fun b => 0 < backlog X (t0 b)).card
        + (L + R_w)
          * ((Finset.range (M + R_w)).filter fun j => X (t0 j) < X (t0 (j + 1))).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (Nat.add_le_add hA_le hB_le))
  exact_mod_cast hnat

/-- Helper: long-run per-block busy-fraction bound for `devBiasEp dep none` over capture blocks. -/
private theorem devBiasEp_busy_longRun_le [DecidableEq H] (dep : Deployment H R) :
    let cfg := AlgConfig.ofDeployment dep
    let X := fun (p : UnifiedSpace H R) => PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep none
    let t0 := fun (p : UnifiedSpace H R) (b : ℕ) =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b * cfg.capBlock)
    let M : Time → ℕ := fun T => Nat.ceil (Real.exp maxClockLogRate * T / cfg.blockDur) + 1
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (((Finset.range (M T)).filter fun b => 0 < backlog (X p) (t0 p b)).card : ℝ≥0∞)
        * ENNReal.ofReal cfg.blockDur ∂unifiedMeasure)
      ≤ ENNReal.ofReal (Real.exp (3 * maxClockLogRate)
          * (fpDevBiasLoad + 2 * cfg.blockDur * fpDevBiasRate)) := by
  intro cfg X t0 M
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right (dep.devBlockSize_pos none)
  have hbd_pos : 0 < cfg.blockDur := by
    unfold AlgConfig.blockDur
    exact div_pos (Nat.cast_pos.mpr (hcb_eq ▸ dep.devBlockSize_pos none)) dep.rate_pos
  set δ : ℝ := Real.exp (-maxClockLogRate) * cfg.blockDur
  have hδ : 0 < δ := by positivity
  have hrew : (fun T => ∫⁻ p,
        (((Finset.range (M T)).filter fun b => 0 < backlog (X p) (t0 p b)).card : ℝ≥0∞)
        * ENNReal.ofReal cfg.blockDur ∂unifiedMeasure)
      = fun T => ENNReal.ofReal cfg.blockDur * ∫⁻ p,
        (((Finset.range (M T)).filter fun b => 0 < backlog (X p) (t0 p b)).card : ℝ≥0∞)
        ∂unifiedMeasure := funext fun T => by
    simp_rw [mul_comm _ (ENNReal.ofReal cfg.blockDur)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hrew]
  refine (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans ?_
  have hM_le : ∀ T : Time, 0 ≤ T → (M T : ℝ) ≤ (Real.exp maxClockLogRate / cfg.blockDur) * T + 2 := by
    intro T hT; dsimp only [M]
    have hlt := Nat.ceil_lt_add_one (a := Real.exp maxClockLogRate * T / cfg.blockDur)
      (div_nonneg (mul_nonneg (Real.exp_pos _).le hT) hbd_pos.le)
    have hmd : Real.exp maxClockLogRate * T / cfg.blockDur
        = (Real.exp maxClockLogRate / cfg.blockDur) * T := by ring
    push_cast; linarith
  have htM_le : ∀ T : Time, 0 ≤ T → ∀ p,
      t0 p (M T) ≤ 0 + Real.exp (2 * maxClockLogRate) * T + 2 * Real.exp maxClockLogRate * cfg.blockDur := by
    intro T hT p
    have h1 := captureBlock_horizon_le dep 0 hT p
    change PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (M T * cfg.capBlock) ≤ _
    dsimp only [M] at h1 ⊢
    rw [add_zero, Nat.cast_zero, add_zero] at h1
    linarith
  have ht0_eq : ∀ p, t0 p 0 = 0 := fun p => by
    dsimp only [t0]; rw [zero_mul, captureAt_zero_eq dep p]
  have hcox := longRun_cox_busy_of_inc_jump (P := unifiedMeasure)
    (fun _ => switchedCox_tame ..) (fun _ => switchedCox_monotone ..)
    (fun s => measurable_devBiasEp_at dep none s) (t := t0) (t0 := 0) (C_init := 0) (δ := δ)
    le_rfl hδ (measurable_backlog_devBiasEp dep none measurable_const)
    (fun p => (ht0_eq p).ge) (fun p => by rw [ht0_eq p, add_zero])
    (fun p b => captureBlock_step_le dep p b)
    (M := M) (c_M := Real.exp maxClockLogRate / cfg.blockDur) (C_M := 2)
    (α_hi := Real.exp (2 * maxClockLogRate)) (C_hi := 2 * Real.exp maxClockLogRate * cfg.blockDur)
    (by positivity) (by norm_num) (by positivity) (by positivity) hM_le htM_le
    fpDevBiasLoad_nonneg fpDevBiasRate_nonneg
    (fun s u hsu => unified_devBiasEp_inc_and_jump_le dep none hsu)
  refine (mul_le_mul_of_nonneg_left hcox zero_le).trans ?_
  rw [← ENNReal.ofReal_mul hbd_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiv : cfg.blockDur / δ = Real.exp maxClockLogRate := by
    dsimp only [δ]; rw [mul_comm (Real.exp (-maxClockLogRate)), div_mul_eq_div_div,
      div_self hbd_pos.ne', one_div, Real.exp_neg, inv_inv]
  have hrew1 : cfg.blockDur * (Real.exp (2 * maxClockLogRate)
        * (fpDevBiasLoad / δ + 2 * fpDevBiasRate))
      = Real.exp (2 * maxClockLogRate)
        * (Real.exp maxClockLogRate * fpDevBiasLoad + 2 * cfg.blockDur * fpDevBiasRate) := by
    rw [show cfg.blockDur * (Real.exp (2 * maxClockLogRate) * (fpDevBiasLoad / δ + 2 * fpDevBiasRate))
        = Real.exp (2 * maxClockLogRate) * ((cfg.blockDur / δ) * fpDevBiasLoad
          + 2 * cfg.blockDur * fpDevBiasRate) by ring, hdiv]
  have h1le : (1 : ℝ) ≤ Real.exp maxClockLogRate := Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hexp3 : Real.exp (3 * maxClockLogRate)
      = Real.exp (2 * maxClockLogRate) * Real.exp maxClockLogRate := by
    rw [← Real.exp_add]; congr 1; ring
  have hrate_nn : 0 ≤ 2 * cfg.blockDur * fpDevBiasRate := mul_nonneg (by positivity) fpDevBiasRate_nonneg
  have hstep_r : 2 * cfg.blockDur * fpDevBiasRate
      ≤ Real.exp maxClockLogRate * (2 * cfg.blockDur * fpDevBiasRate) :=
    le_mul_of_one_le_left hrate_nn h1le
  have hinner : Real.exp maxClockLogRate * fpDevBiasLoad + 2 * cfg.blockDur * fpDevBiasRate
      ≤ Real.exp maxClockLogRate * (fpDevBiasLoad + 2 * cfg.blockDur * fpDevBiasRate) := by
    linarith
  have h3 := mul_le_mul_of_nonneg_left hinner (Real.exp_pos (2 * maxClockLogRate)).le
  calc cfg.blockDur * (Real.exp (2 * maxClockLogRate)
          * (fpDevBiasLoad / δ + 2 * fpDevBiasRate))
      = Real.exp (2 * maxClockLogRate)
          * (Real.exp maxClockLogRate * fpDevBiasLoad + 2 * cfg.blockDur * fpDevBiasRate) := hrew1
    _ ≤ Real.exp (2 * maxClockLogRate)
          * (Real.exp maxClockLogRate * (fpDevBiasLoad + 2 * cfg.blockDur * fpDevBiasRate)) := h3
    _ = Real.exp (3 * maxClockLogRate)
          * (fpDevBiasLoad + 2 * cfg.blockDur * fpDevBiasRate) := by rw [hexp3]; ring

/-- **Window-uniform `longRun` `devBiasEp` busy-fraction bound:**
for any capture-block lookback `L` and lookahead `R_w`,
the long-run fraction of capture blocks `b_n` for which SOME `b' ∈ [b_n - L, b_n + R_w]` has
`0 < backlog (devBiasEp dep none) (captureAt (b' * capBlock))` is bounded by
`exp(3κ) * (fpDevBiasLoad + 2 * (L + R_w + 1) * blockDur * fpDevBiasRate)`. -/
theorem unified_devBiasEp_window_longRun_le [DecidableEq H] (dep : Deployment H R) (L R_w : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let X := fun (p : UnifiedSpace H R) => PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep none
    let t0 := fun (p : UnifiedSpace H R) (b : ℕ) =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b * cfg.capBlock)
    let M : Time → ℕ := fun T => Nat.ceil (Real.exp maxClockLogRate * T / cfg.blockDur) + 1
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (((Finset.range (M T)).filter fun b =>
          ∃ b' ∈ Finset.Icc (b - L) (b + R_w), 0 < backlog (X p) (t0 p b')).card : ℝ≥0∞)
        * ENNReal.ofReal cfg.blockDur ∂unifiedMeasure)
      ≤ ENNReal.ofReal (Real.exp (3 * maxClockLogRate)
          * (fpDevBiasLoad + 2 * ((L + R_w + 1 : ℕ) : ℝ) * cfg.blockDur * fpDevBiasRate)) := by
  intro cfg X t0 M
  let f0 : Time → ℝ≥0∞ := fun _ => ENNReal.ofReal ((L : ℝ) * cfg.blockDur)
  let f1 : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (((Finset.range (M T)).filter fun b => 0 < backlog (X p) (t0 p b)).card : ℝ≥0∞)
      * ENNReal.ofReal cfg.blockDur ∂unifiedMeasure
  let f2 : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (((Finset.range (M T + R_w)).filter fun j => X p (t0 p j) < X p (t0 p (j + 1))).card : ℝ≥0∞)
      * ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur) ∂unifiedMeasure
  have hpart1 : longRun f1 ≤ ENNReal.ofReal (Real.exp (3 * maxClockLogRate)
      * (fpDevBiasLoad + 2 * cfg.blockDur * fpDevBiasRate)) := devBiasEp_busy_longRun_le dep
  have hpart2 : longRun f2 ≤ ENNReal.ofReal (Real.exp (3 * maxClockLogRate)
      * (2 * ((L + R_w : ℕ) : ℝ) * cfg.blockDur * fpDevBiasRate)) := devBiasEp_jumps_longRun_le dep L R_w
  have hEv_all : ∀ T : Time,
      (∫⁻ p, (((Finset.range (M T)).filter fun b =>
            ∃ b' ∈ Finset.Icc (b - L) (b + R_w), 0 < backlog (X p) (t0 p b')).card : ℝ≥0∞)
          * ENNReal.ofReal cfg.blockDur ∂unifiedMeasure)
        ≤ f0 T + f1 T + f2 T := fun T => by
    have hpt : ∀ p : UnifiedSpace H R,
        (((Finset.range (M T)).filter fun b =>
            ∃ b' ∈ Finset.Icc (b - L) (b + R_w), 0 < backlog (X p) (t0 p b')).card : ℝ≥0∞)
          * ENNReal.ofReal cfg.blockDur
        ≤ ENNReal.ofReal ((L : ℝ) * cfg.blockDur)
          + (((Finset.range (M T)).filter fun b => 0 < backlog (X p) (t0 p b)).card : ℝ≥0∞)
            * ENNReal.ofReal cfg.blockDur
          + (((Finset.range (M T + R_w)).filter fun j => X p (t0 p j) < X p (t0 p (j + 1))).card : ℝ≥0∞)
            * ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur) := fun p => by
      have h1 := mul_le_mul_of_nonneg_right (devBiasEp_window_card_split dep L R_w p T) zero_le
        (a := ENNReal.ofReal cfg.blockDur)
      refine h1.trans_eq ?_
      have hc1 : (L : ℝ≥0∞) * ENNReal.ofReal cfg.blockDur = ENNReal.ofReal ((L : ℝ) * cfg.blockDur) := by
        rw [← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_mul (Nat.cast_nonneg L)]
      have hc2 : ((L + R_w : ℕ) : ℝ≥0∞) * ENNReal.ofReal cfg.blockDur
          = ENNReal.ofReal (((L + R_w : ℕ) : ℝ) * cfg.blockDur) := by
        rw [← ENNReal.ofReal_natCast (L + R_w), ← ENNReal.ofReal_mul (Nat.cast_nonneg (L + R_w))]
      rw [add_mul, add_mul, hc1]; congr 1
      rw [mul_comm (((L + R_w : ℕ) : ℝ≥0∞)), mul_assoc, hc2]
    have hm_t1 : Measurable fun p : UnifiedSpace H R =>
        (((Finset.range (M T)).filter fun b => 0 < backlog (X p) (t0 p b)).card : ℝ≥0∞)
        * ENNReal.ofReal cfg.blockDur := by
      have hrew : (fun p : UnifiedSpace H R =>
            (((Finset.range (M T)).filter fun b => 0 < backlog (X p) (t0 p b)).card : ℝ≥0∞))
          = fun p => ∑ b ∈ Finset.range (M T),
              ({p' : UnifiedSpace H R | 0 < backlog (X p') (t0 p' b)}).indicator (fun _ => (1 : ℝ≥0∞)) p :=
        funext fun p => by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases h : 0 < backlog (X p) (t0 p b)
          · rw [ite_eq_left h, Set.indicator_of_mem h]; simp
          · rw [ite_eq_right h, Set.indicator_of_notMem h]; simp
      have hm_cap : ∀ b : ℕ, Measurable fun p : UnifiedSpace H R => t0 p b := fun b =>
        (Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep).capture (b * cfg.capBlock)
      exact ((hrew ▸ Finset.measurable_sum _ fun b _ => measurable_const.indicator
        (measurableSet_lt measurable_const (measurable_backlog_devBiasEp dep none (hm_cap b))))).mul
        measurable_const
    refine (lintegral_mono hpt).trans_eq ?_
    have hm01 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal ((L : ℝ) * cfg.blockDur)
          + (((Finset.range (M T)).filter fun b => 0 < backlog (X p) (t0 p b)).card : ℝ≥0∞)
            * ENNReal.ofReal cfg.blockDur := measurable_const.add hm_t1
    rw [lintegral_add_left hm01, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one]
  have hconst0 : longRun f0 ≤ 0 := by
    have hrew : f0 = fun T => ENNReal.ofReal (0 * T + (L : ℝ) * cfg.blockDur) := by funext T; simp [f0]
    rw [hrew]
    simpa only [ENNReal.ofReal_zero] using
      longRun_ofReal_linear_add_const_le' (0 : ℝ) ((L : ℝ) * cfg.blockDur)
  have hadd1 : longRun (fun T => f0 T + f1 T + f2 T) ≤ longRun (fun T => f0 T + f1 T) + longRun f2 :=
    longRun_add_le (fun T => f0 T + f1 T) f2
  have hadd2 : longRun (fun T => f0 T + f1 T) ≤ longRun f0 + longRun f1 := longRun_add_le f0 f1
  have hbd : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (((Finset.range (M T)).filter fun b =>
          ∃ b' ∈ Finset.Icc (b - L) (b + R_w), 0 < backlog (X p) (t0 p b')).card : ℝ≥0∞)
        * ENNReal.ofReal cfg.blockDur ∂unifiedMeasure)
      ≤ 0 + ENNReal.ofReal (Real.exp (3 * maxClockLogRate)
              * (fpDevBiasLoad + 2 * cfg.blockDur * fpDevBiasRate))
          + ENNReal.ofReal (Real.exp (3 * maxClockLogRate)
              * (2 * ((L + R_w : ℕ) : ℝ) * cfg.blockDur * fpDevBiasRate)) :=
    (longRun_mono_eventually' (Eventually.of_forall hEv_all)).trans
      (hadd1.trans ((add_le_add hadd2 le_rfl).trans (add_le_add (add_le_add hconst0 hpart1) hpart2)))
  refine hbd.trans_eq ?_
  have hbd_nn : 0 ≤ cfg.blockDur := div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  rw [zero_add, ← ENNReal.ofReal_add (by have := fpDevBiasLoad_nonneg; have := fpDevBiasRate_nonneg; positivity)
    (by have := fpDevBiasRate_nonneg; positivity)]
  congr 1; push_cast; ring

end BiasWindows

end DevErrorComponentMoments

end Unisono.Solutions.Tight
