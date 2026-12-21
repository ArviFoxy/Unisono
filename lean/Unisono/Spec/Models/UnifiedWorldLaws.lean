-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Models.UnifiedWorld
public import Unisono.Spec.Processes.MeasurableDelay
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Foundational probability, tameness, non-degeneracy, and moment laws for `UnifiedWorld`

This module establishes the core analytic and measure-theoretic laws of the unified hierarchical
Bayesian world model (`Unisono.Spec.Models.UnifiedWorld`):

1. **Measurability of path extraction:** `extractHyper`, `extractDyn`, and their product map are
   measurable, and both `pausedPath` and `stationaryPath` are jointly measurable in `(outcome, t)`.
2. **Exact Gaussian, Log-Normal, Exponential, compound-Poisson, and Logit-Normal laws:**
   finite moments of all orders for Log-Normal and `unitExp`, exact mean/second-moment/variance of
   `unitExp` and `pauseLaw c unitExp`, exact Logit-Normal pushforward density, score derivative,
   and closed-form Fisher information `logitNormalFisher ν`.
3. **Almost-sure tameness of all eight regime-switched Cox processes:** a single general theorem
   `switchedCoxRaw_ae_tame` (conditional variance bound + Chebyshev + geometric Borel–Cantelli)
   instantiated for `hostPaused`, `mediumStorm`, `linkPaused`, `outage`, `stormLoss`,
   `channelStorm`, `macHolPaused` and `devBiasEp`. The guarded and raw paths agree almost surely.
4. **Finite expectations, non-degeneracy, and `unifiedWorld_wellPosed` / `exists_unifiedWorld`:**
   finite expectations for `baseRtt`, `targetLatencyAt`, `pktJitter`, and `devCbJitter`, strictly
   positive probability of nonzero backlog at time `0` for pauses/outages/storms, and the packaged
   well-posedness theorem for any supported law and arbitrary finite deployments `dep : Deployment H R`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.UnifiedWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec
open Unisono.Spec.Processes
  (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero pausedPath_monotone
   pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub
   Tame backlog isBacklog_backlog valueAfter valueAfter_eq measurable_valueAfter
   lintegral_natCast_poisson hasSum_natCast_poisson pairOf)

variable {H : Type} {R : ℕ}

/-! ## 1. Measurability of path extraction and joint path evaluation -/

theorem measurable_pausedPath_pi : Measurable pausedPath :=
  measurable_pi_iff.mpr measurable_pausedPath

theorem measurable_pausedPath_uncurry :
    Measurable fun p : Cells × Time => pausedPath p.1 p.2 := by
  have h : (fun p : Cells × Time => pausedPath p.1 p.2)
      = (fun q : (Time → ℝ) × ℝ => valueAfter q.1 q.2) ∘
          fun p : Cells × Time => (pausedPath p.1, p.2) := by
    funext ⟨ω, t⟩
    exact (valueAfter_eq (pausedPath_rightContinuous ω t)).symm
  rw [h]
  exact measurable_valueAfter.comp
    ((measurable_pausedPath_pi.comp measurable_fst).prodMk measurable_snd)

theorem measurable_stationaryPath_uncurry (σ τ : ℝ) :
    Measurable fun p : (ℝ≥0 → ℝ) × Time => stationaryPath σ τ p.1 p.2 := by
  have h : (fun p : (ℝ≥0 → ℝ) × Time => stationaryPath σ τ p.1 p.2)
      = (fun q : (Time → ℝ) × ℝ => valueAfter q.1 q.2) ∘
          fun p : (ℝ≥0 → ℝ) × Time => (stationaryPath σ τ p.1, p.2) := by
    funext ⟨y, t⟩
    exact (valueAfter_eq (continuous_stationaryPath σ τ y).continuousAt.continuousWithinAt).symm
  rw [h]
  exact measurable_valueAfter.comp
    (((measurable_stationaryPath σ τ).comp measurable_fst).prodMk measurable_snd)

theorem measurable_extractHyperCoord (c : HyperCoord H R) :
    Measurable (extractHyperCoord c) := by
  cases c with
  | swHostCells _ | swLinkCells _ _ | swChannelCells | swTargetCells =>
      exact measurable_pausedPath_pi
  | hostModGP _ _ | linkModGP _ _ _ | pairModGP _ | devModGP _ _ | chModGP =>
      exact measurable_stationaryPath 1 1
  | _ => exact measurable_id

theorem measurable_extractHyper : Measurable (extractHyper (H := H) (R := R)) :=
  measurable_pi_iff.mpr fun c =>
    (measurable_extractHyperCoord c).comp (measurable_pi_apply c)

theorem measurable_extractDynCoord (c : DynCoord H R) :
    Measurable (extractDynCoord c) := by
  cases c with
  | hostWanderGP _ _ | devWanderGP _ _ | devReportGP _ =>
      exact measurable_stationaryPath 1 1
  | txJitCount _ | rxJitCount _ | ownJitCount _ _ | routeJumpCount _ _
  | hostPauseCells _ _ _ | hostStormCells _ _ _ | linkPauseCells _ _ _ _
  | outageCells _ _ _ _ | stormLossCells _ _ _ _ | chStormCells _ _
  | devBiasCells _ _ _ | macHolCells _ _ _ _ =>
      exact measurable_pausedPath_pi
  | _ => exact measurable_id

theorem measurable_extractDyn : Measurable (extractDyn (H := H) (R := R)) :=
  measurable_pi_iff.mpr fun c =>
    (measurable_extractDynCoord c).comp (measurable_pi_apply c)

theorem measurable_extract :
    Measurable (fun p : UnifiedSpace H R => (extractHyper p.1, extractDyn p.2)) :=
  (measurable_extractHyper.comp measurable_fst).prodMk
    (measurable_extractDyn.comp measurable_snd)

/-! ## 2. Exact Gaussian, Log-Normal, Exponential, Compound-Poisson & Logit-Normal laws -/

/-! ### 2.1 Gaussian exponential tilts and Log-Normal moments -/

private theorem exp_mul_gaussianPDFReal_zero_one (a g : ℝ) :
    Real.exp (a * g) * gaussianPDFReal 0 1 g
      = Real.exp (a ^ 2 / 2) * gaussianPDFReal a 1 g := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [show Real.exp (a * g) * ((√(2 * Real.pi))⁻¹ * Real.exp (-g ^ 2 / 2))
      = (√(2 * Real.pi))⁻¹ * (Real.exp (a * g) * Real.exp (-g ^ 2 / 2)) by ring,
    show Real.exp (a ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(g - a) ^ 2 / 2))
      = (√(2 * Real.pi))⁻¹ * (Real.exp (a ^ 2 / 2) * Real.exp (-(g - a) ^ 2 / 2)) by ring,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

theorem integral_exp_mul_gaussianReal (a : ℝ) :
    ∫ g, Real.exp (a * g) ∂(gaussianReal 0 1) = Real.exp (a ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
  simpa [mgf] using h

private theorem integrable_mul_exp_gaussianReal_of_integrable {f : ℝ → ℝ} (a : ℝ)
    (hf : Integrable f (gaussianReal a 1)) :
    Integrable (fun g => f g * Real.exp (a * g)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul₀'
    (measurable_gaussianPDF 0 1).aemeasurable (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  rw [gaussianReal_of_var_ne_zero a one_ne_zero, integrable_withDensity_iff_integrable_smul₀'
    (measurable_gaussianPDF a 1).aemeasurable (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
  have hcongr : (fun g => (gaussianPDF 0 1 g).toReal • (f g * Real.exp (a * g)))
      = fun g => Real.exp (a ^ 2 / 2) • ((gaussianPDF a 1 g).toReal • f g) := by
    funext g
    simp only [toReal_gaussianPDF, smul_eq_mul]
    have h := exp_mul_gaussianPDFReal_zero_one a g
    linear_combination f g * h
  rw [hcongr]
  exact hf.smul (Real.exp (a ^ 2 / 2))

private theorem integral_mul_exp_gaussianReal_eq {f : ℝ → ℝ} (a : ℝ) :
    ∫ g, f g * Real.exp (a * g) ∂(gaussianReal 0 1)
      = Real.exp (a ^ 2 / 2) * ∫ g, f g ∂(gaussianReal a 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  congr 1 with g
  simp only [smul_eq_mul]
  have h := exp_mul_gaussianPDFReal_zero_one a g
  linear_combination f g * h

theorem integrable_id_mul_exp_gaussianReal (a : ℝ) :
    Integrable (fun g => g * Real.exp (a * g)) (gaussianReal 0 1) :=
  integrable_mul_exp_gaussianReal_of_integrable a
    ((memLp_id_gaussianReal 1).integrable le_rfl)

theorem integrable_sq_mul_exp_gaussianReal (a : ℝ) :
    Integrable (fun g => g ^ 2 * Real.exp (a * g)) (gaussianReal 0 1) :=
  integrable_mul_exp_gaussianReal_of_integrable a (memLp_id_gaussianReal 2).integrable_sq

theorem integral_id_mul_exp_gaussianReal (a : ℝ) :
    ∫ g, g * Real.exp (a * g) ∂(gaussianReal 0 1) = a * Real.exp (a ^ 2 / 2) := by
  rw [integral_mul_exp_gaussianReal_eq (f := fun g => g) a]
  have hid : ∫ g, g ∂(gaussianReal a 1) = a := integral_id_gaussianReal
  rw [hid]
  ring

theorem integral_sq_gaussianReal (a : ℝ) :
    ∫ g, g ^ 2 ∂(gaussianReal a 1) = 1 + a ^ 2 := by
  have hL2 : MemLp (fun g : ℝ => g) 2 (gaussianReal a 1) := memLp_id_gaussianReal 2
  have hv := variance_eq_sub hL2
  rw [variance_fun_id_gaussianReal] at hv
  have hid : ∫ g, g ∂(gaussianReal a 1) = a := integral_id_gaussianReal
  simp only [NNReal.coe_one, Pi.pow_apply, hid] at hv
  linarith

theorem integral_sq_mul_exp_gaussianReal (a : ℝ) :
    ∫ g, g ^ 2 * Real.exp (a * g) ∂(gaussianReal 0 1) = (1 + a ^ 2) * Real.exp (a ^ 2 / 2) := by
  rw [integral_mul_exp_gaussianReal_eq (f := fun g => g ^ 2) a, integral_sq_gaussianReal a]
  ring

theorem logNorm_lintegral_pow_eq (μ σ : ℝ) (p : ℕ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (μ + σ * g) ^ p) ∂(gaussianReal 0 1)
      = ENNReal.ofReal (Real.exp ((p : ℝ) * μ + ((p : ℝ) * σ) ^ 2 / 2)) := by
  have hfun : (fun g : ℝ => Real.exp (μ + σ * g) ^ p)
      = fun g => Real.exp ((p : ℝ) * μ) * Real.exp (((p : ℝ) * σ) * g) := by
    funext g
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  have hint : Integrable (fun g : ℝ => Real.exp (μ + σ * g) ^ p) (gaussianReal 0 1) := by
    rw [hfun]
    exact (integrable_exp_mul_gaussianReal ((p : ℝ) * σ)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => by positivity), hfun, integral_const_mul,
    integral_exp_mul_gaussianReal, ← Real.exp_add]

theorem logNorm_lintegral_pow_lt_top (μ σ : ℝ) (p : ℕ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (μ + σ * g) ^ p) ∂(gaussianReal 0 1) < ⊤ := by
  rw [logNorm_lintegral_pow_eq]
  exact ENNReal.ofReal_lt_top

theorem integrable_logNorm_pow (μ σ : ℝ) (p : ℕ) :
    Integrable (fun g : ℝ => Real.exp (μ + σ * g) ^ p) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
  exact logNorm_lintegral_pow_lt_top μ σ p

/-! ### 2.2 Exact `unitExp` and `pauseLaw c unitExp` moments and tail positivity -/

theorem unitExp_Iic_zero : unitExp (Set.Iic 0) = 0 := by
  unfold unitExp expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Iic]
  have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one 0
  simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self,
    ENNReal.ofReal_zero] at h
  exact h

theorem unitExp_ae_pos : ∀ᵐ x ∂unitExp, 0 < x := by
  rw [ae_iff]
  simpa [Set.Iic] using unitExp_Iic_zero

theorem unitExp_ae_nonneg : ∀ᵐ x ∂unitExp, 0 ≤ x :=
  unitExp_ae_pos.mono fun _ hx => hx.le

theorem unitExp_Ioi {a : ℝ} (ha : 0 ≤ a) :
    unitExp (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  have hcompl : Set.Ioi a = (Set.Iic a)ᶜ := by ext x; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic]
  have hIic : unitExp (Set.Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
    unfold unitExp expMeasure gammaMeasure
    rw [withDensity_apply _ measurableSet_Iic]
    have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one a
    simp only [ha, ↓reduceIte, one_mul] at h
    exact h
  rw [hIic, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  congr 1
  ring

theorem unitExp_lintegral_pow (p : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((max 0 x) ^ p) ∂unitExp = ENNReal.ofReal (p.factorial : ℝ) := by
  unfold unitExp expMeasure gammaMeasure
  have hm1 : AEMeasurable (gammaPDF 1 1) volume :=
    ((measurable_gammaPDFReal 1 1).ennreal_ofReal : Measurable (gammaPDF 1 1)).aemeasurable
  have hm2 : AEMeasurable (fun x : ℝ => ENNReal.ofReal ((max 0 x) ^ p)) volume := by
    fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul₀ hm1 hm2]
  have hpt : ∀ x : ℝ, gammaPDF 1 1 x * ENNReal.ofReal ((max 0 x) ^ p)
      = ENNReal.ofReal (p.factorial : ℝ) * gammaPDF ((p : ℝ) + 1) 1 x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [max_eq_right hx, Real.Gamma_nat_eq_factorial p]
      simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul,
        add_sub_cancel_right, Real.rpow_natCast]
      have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      field_simp [hfac]
    · have hlt : x < 0 := not_le.mp hx
      rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
  simp only [Pi.mul_apply, hpt]
  have hm3 : Measurable (gammaPDF ((p : ℝ) + 1) 1) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [lintegral_const_mul _ hm3,
    lintegral_gammaPDF_eq_one (by positivity) zero_lt_one, mul_one]

theorem unitExp_lintegral_pow_lt_top (p : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((max 0 x) ^ p) ∂unitExp < ⊤ := by
  rw [unitExp_lintegral_pow p]
  exact ENNReal.ofReal_lt_top

theorem integrable_id_unitExp : Integrable (fun x : ℝ => x) unitExp := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal unitExp_ae_nonneg]
  have hcongr : (fun x : ℝ => ENNReal.ofReal x)
      =ᵐ[unitExp] fun x => ENNReal.ofReal ((max 0 x) ^ 1) := by
    filter_upwards [unitExp_ae_nonneg] with x hx
    rw [pow_one, max_eq_right hx]
  rw [lintegral_congr_ae hcongr]
  exact unitExp_lintegral_pow_lt_top 1

theorem integrable_sq_unitExp : Integrable (fun x : ℝ => x ^ 2) unitExp := by
  refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  have hcongr : (fun x : ℝ => ENNReal.ofReal (x ^ 2))
      =ᵐ[unitExp] fun x => ENNReal.ofReal ((max 0 x) ^ 2) := by
    filter_upwards [unitExp_ae_nonneg] with x hx
    rw [max_eq_right hx]
  rw [lintegral_congr_ae hcongr]
  exact unitExp_lintegral_pow_lt_top 2

theorem memLp_two_id_unitExp : MemLp (fun x : ℝ => x) 2 unitExp :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr integrable_sq_unitExp

theorem integral_id_unitExp : ∫ x, x ∂unitExp = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae unitExp_ae_nonneg measurable_id.aestronglyMeasurable]
  have hcongr : (fun x : ℝ => ENNReal.ofReal x)
      =ᵐ[unitExp] fun x => ENNReal.ofReal ((max 0 x) ^ 1) := by
    filter_upwards [unitExp_ae_nonneg] with x hx
    rw [pow_one, max_eq_right hx]
  rw [lintegral_congr_ae hcongr, unitExp_lintegral_pow 1]
  simp

theorem integral_sq_unitExp : ∫ x, x ^ 2 ∂unitExp = 2 := by
  have hm : Measurable fun x : ℝ => x ^ 2 := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hm.aestronglyMeasurable]
  have hcongr : (fun x : ℝ => ENNReal.ofReal (x ^ 2))
      =ᵐ[unitExp] fun x => ENNReal.ofReal ((max 0 x) ^ 2) := by
    filter_upwards [unitExp_ae_nonneg] with x hx
    rw [max_eq_right hx]
  rw [lintegral_congr_ae hcongr, unitExp_lintegral_pow 2]
  norm_num [Nat.factorial]

theorem variance_id_unitExp : Var[fun x : ℝ => x; unitExp] = 1 := by
  rw [variance_eq_sub memLp_two_id_unitExp]
  simp only [Pi.pow_apply, integral_sq_unitExp, integral_id_unitExp]
  norm_num

/-! ### Exact moments and tail positivity of `pauseLaw c unitExp` -/

private theorem sumLaw_isProbabilityMeasure (F : Measure ℝ) [IsProbabilityMeasure F] (n : ℕ) :
    IsProbabilityMeasure (sumLaw F n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  | succ n ih =>
    have : IsProbabilityMeasure (sumLaw F n) := ih
    exact inferInstanceAs (IsProbabilityMeasure (sumLaw F n ∗ F))

private theorem sumLaw_unitExp_ae_nonneg (n : ℕ) : ∀ᵐ x ∂sumLaw unitExp n, 0 ≤ x := by
  induction n with
  | zero => simp [sumLaw]
  | succ n ih =>
    have : IsProbabilityMeasure (sumLaw unitExp n) := sumLaw_isProbabilityMeasure unitExp n
    have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    change ∀ᵐ x ∂((sumLaw unitExp n).prod unitExp).map (fun p : ℝ × ℝ => p.1 + p.2), 0 ≤ x
    rw [ae_map_iff hadd.aemeasurable measurableSet_Ici]
    have hprod : ∀ᵐ p : ℝ × ℝ ∂(sumLaw unitExp n).prod unitExp, 0 ≤ p.1 ∧ 0 ≤ p.2 :=
      (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => 0 ≤ p.1 ∧ 0 ≤ p.2)
        ((measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_const measurable_snd))).mpr
        (ih.mono fun x hx => unitExp_ae_nonneg.mono fun y hy => ⟨hx, hy⟩)
    exact hprod.mono fun p hp => add_nonneg hp.1 hp.2

private theorem sumLaw_unitExp_lintegral_id (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal x ∂sumLaw unitExp n = ENNReal.ofReal (n : ℝ) := by
  induction n with
  | zero => simp [sumLaw]
  | succ n ih =>
    have : IsProbabilityMeasure (sumLaw unitExp n) := sumLaw_isProbabilityMeasure unitExp n
    have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    have h1 : ∫⁻ y, ENNReal.ofReal y ∂unitExp = ENNReal.ofReal 1 := by
      have hc : (fun y : ℝ => ENNReal.ofReal y)
          =ᵐ[unitExp] fun y => ENNReal.ofReal ((max 0 y) ^ 1) :=
        unitExp_ae_nonneg.mono fun y hy => by dsimp only; rw [pow_one, max_eq_right hy]
      rw [lintegral_congr_ae hc, unitExp_lintegral_pow 1]; simp
    change ∫⁻ z, ENNReal.ofReal z
      ∂((sumLaw unitExp n).prod unitExp).map (fun p : ℝ × ℝ => p.1 + p.2) = _
    rw [lintegral_map ENNReal.measurable_ofReal hadd,
      lintegral_prod _
        (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 + p.2)).aemeasurable]
    have hinner : ∀ᵐ x ∂sumLaw unitExp n,
        ∫⁻ y, ENNReal.ofReal (x + y) ∂unitExp = ENNReal.ofReal x + ENNReal.ofReal 1 := by
      filter_upwards [sumLaw_unitExp_ae_nonneg n] with x hx
      have hadd' : (fun y : ℝ => ENNReal.ofReal (x + y))
          =ᵐ[unitExp] fun y => ENNReal.ofReal x + ENNReal.ofReal y :=
        unitExp_ae_nonneg.mono fun y hy => ENNReal.ofReal_add hx hy
      rw [lintegral_congr_ae hadd', lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one, h1]
    rw [lintegral_congr_ae hinner, lintegral_add_right _ measurable_const, ih, lintegral_const,
      measure_univ, mul_one, ← ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]
    push_cast
    rfl

private theorem sumLaw_unitExp_lintegral_sq (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂sumLaw unitExp n = ENNReal.ofReal ((n : ℝ) * ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp [sumLaw]
  | succ n ih =>
    have : IsProbabilityMeasure (sumLaw unitExp n) := sumLaw_isProbabilityMeasure unitExp n
    have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    have hsq_m : Measurable fun z : ℝ => ENNReal.ofReal (z ^ 2) := by fun_prop
    have h1 : ∫⁻ y, ENNReal.ofReal y ∂unitExp = ENNReal.ofReal 1 := by
      have hc : (fun y : ℝ => ENNReal.ofReal y)
          =ᵐ[unitExp] fun y => ENNReal.ofReal ((max 0 y) ^ 1) :=
        unitExp_ae_nonneg.mono fun y hy => by dsimp only; rw [pow_one, max_eq_right hy]
      rw [lintegral_congr_ae hc, unitExp_lintegral_pow 1]; simp
    have h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂unitExp = ENNReal.ofReal 2 := by
      have hc : (fun y : ℝ => ENNReal.ofReal (y ^ 2))
          =ᵐ[unitExp] fun y => ENNReal.ofReal ((max 0 y) ^ 2) :=
        unitExp_ae_nonneg.mono fun y hy => by dsimp only; rw [max_eq_right hy]
      rw [lintegral_congr_ae hc, unitExp_lintegral_pow 2]; norm_num [Nat.factorial]
    change ∫⁻ z, ENNReal.ofReal (z ^ 2)
      ∂((sumLaw unitExp n).prod unitExp).map (fun p : ℝ × ℝ => p.1 + p.2) = _
    rw [lintegral_map hsq_m hadd,
      lintegral_prod _
        (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 + p.2) ^ 2)).aemeasurable]
    have hinner : ∀ᵐ x ∂sumLaw unitExp n,
        ∫⁻ y, ENNReal.ofReal ((x + y) ^ 2) ∂unitExp
          = ENNReal.ofReal (x ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal x + ENNReal.ofReal 2 := by
      filter_upwards [sumLaw_unitExp_ae_nonneg n] with x hx
      have hsq : (fun y : ℝ => ENNReal.ofReal ((x + y) ^ 2))
          =ᵐ[unitExp] fun y => ENNReal.ofReal (x ^ 2)
            + (ENNReal.ofReal 2 * ENNReal.ofReal x * ENNReal.ofReal y
              + ENNReal.ofReal (y ^ 2)) := by
        filter_upwards [unitExp_ae_nonneg] with y hy
        rw [show (x + y) ^ 2 = x ^ 2 + (2 * x * y + y ^ 2) by ring,
          ENNReal.ofReal_add (sq_nonneg x) (by positivity),
          ENNReal.ofReal_add (by positivity) (sq_nonneg y),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
      rw [lintegral_congr_ae hsq, lintegral_add_left measurable_const,
        lintegral_add_left (by fun_prop : Measurable fun y : ℝ =>
          ENNReal.ofReal 2 * ENNReal.ofReal x * ENNReal.ofReal y),
        lintegral_const, lintegral_const_mul _ ENNReal.measurable_ofReal, measure_univ, mul_one,
        h1, h2, ENNReal.ofReal_one, mul_one, add_assoc]
    rw [lintegral_congr_ae hinner,
      lintegral_add_right _ measurable_const,
      lintegral_add_left hsq_m,
      lintegral_const_mul _ ENNReal.measurable_ofReal,
      ih, sumLaw_unitExp_lintegral_id n, lintegral_const, measure_univ, mul_one,
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    congr 1
    push_cast
    ring

private theorem hasSum_mul_succ_poisson (c : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-c) * (c : ℝ) ^ n / (n.factorial : ℝ)
      * ((n : ℝ) * ((n : ℝ) + 1))) ((c : ℝ) ^ 2 + 2 * (c : ℝ)) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  have h1 := hasSum_natCast_poisson c
  have h2 := (hasSum_one_poissonMeasure c).mul_right (2 : ℝ)
  have h3 := (h1.add h2).mul_left (c : ℝ)
  convert h3 using 1
  · funext k
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · simp; ring

theorem pauseLaw_unitExp_ae_nonneg (c : ℝ≥0) : ∀ᵐ x ∂pauseLaw c unitExp, 0 ≤ x := by
  unfold pauseLaw
  have hmeas : MeasurableSet {a : ℝ | ¬ 0 ≤ a} :=
    (measurableSet_le measurable_const measurable_id).compl
  rw [ae_iff, Measure.sum_apply _ hmeas]
  refine tsum_eq_zero_iff.mpr fun n => ?_
  simp only [smul_apply, smul_eq_mul]
  have h0 : sumLaw unitExp n {x : ℝ | ¬ 0 ≤ x} = 0 := ae_iff.mp (sumLaw_unitExp_ae_nonneg n)
  rw [h0, mul_zero]

theorem pauseLaw_unitExp_lintegral_id (c : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal x ∂pauseLaw c unitExp = ENNReal.ofReal (c : ℝ) := by
  unfold pauseLaw
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal x ∂(poissonMeasure c {n} • sumLaw unitExp n)
      = (n : ℝ≥0∞) * poissonMeasure c {n} := by
    intro n
    rw [lintegral_smul_measure, sumLaw_unitExp_lintegral_id n, smul_eq_mul,
      ENNReal.ofReal_natCast, mul_comm]
  simp_rw [hterm]
  rw [← lintegral_countable', lintegral_natCast_poisson c]

theorem pauseLaw_unitExp_lintegral_sq (c : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂pauseLaw c unitExp
      = ENNReal.ofReal ((c : ℝ) ^ 2 + 2 * (c : ℝ)) := by
  unfold pauseLaw
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(poissonMeasure c {n} • sumLaw unitExp n)
      = ENNReal.ofReal (Real.exp (-c) * (c : ℝ) ^ n / (n.factorial : ℝ)
          * ((n : ℝ) * ((n : ℝ) + 1))) := by
    intro n
    rw [lintegral_smul_measure, sumLaw_unitExp_lintegral_sq n, smul_eq_mul,
      poissonMeasure_singleton, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm]
  have hsum := hasSum_mul_succ_poisson c
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq]

theorem integrable_id_pauseLaw_unitExp (c : ℝ≥0) :
    Integrable (fun x : ℝ => x) (pauseLaw c unitExp) := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (pauseLaw_unitExp_ae_nonneg c), pauseLaw_unitExp_lintegral_id]
  exact ENNReal.ofReal_lt_top

theorem integrable_sq_pauseLaw_unitExp (c : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (pauseLaw c unitExp) := by
  refine ⟨(by fun_prop : Measurable fun x : ℝ => x ^ 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),
    pauseLaw_unitExp_lintegral_sq]
  exact ENNReal.ofReal_lt_top

theorem memLp_two_id_pauseLaw_unitExp (c : ℝ≥0) :
    MemLp (fun x : ℝ => x) 2 (pauseLaw c unitExp) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_sq_pauseLaw_unitExp c)

theorem integral_id_pauseLaw_unitExp (c : ℝ≥0) :
    ∫ x, x ∂pauseLaw c unitExp = (c : ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (pauseLaw_unitExp_ae_nonneg c)
    measurable_id.aestronglyMeasurable, pauseLaw_unitExp_lintegral_id,
    ENNReal.toReal_ofReal c.coe_nonneg]

theorem integral_sq_pauseLaw_unitExp (c : ℝ≥0) :
    ∫ x, x ^ 2 ∂pauseLaw c unitExp = (c : ℝ) ^ 2 + 2 * (c : ℝ) := by
  have hm : Measurable fun x : ℝ => x ^ 2 := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hm.aestronglyMeasurable, pauseLaw_unitExp_lintegral_sq,
    ENNReal.toReal_ofReal (by positivity)]

theorem variance_id_pauseLaw_unitExp (c : ℝ≥0) :
    Var[fun x : ℝ => x; pauseLaw c unitExp] = 2 * (c : ℝ) := by
  rw [variance_eq_sub (memLp_two_id_pauseLaw_unitExp c)]
  simp only [Pi.pow_apply, integral_sq_pauseLaw_unitExp, integral_id_pauseLaw_unitExp]
  ring

theorem pauseLaw_unitExp_Ioi_pos {c : ℝ≥0} (hc : 0 < c) {a : ℝ} (ha : 0 ≤ a) :
    0 < pauseLaw c unitExp (Set.Ioi a) := by
  unfold pauseLaw
  rw [Measure.sum_apply _ measurableSet_Ioi]
  have h1 : (poissonMeasure c {1} • sumLaw unitExp 1) (Set.Ioi a)
      ≤ ∑' n : ℕ, (poissonMeasure c {n} • sumLaw unitExp n) (Set.Ioi a) :=
    le_tsum (f := fun n : ℕ => (poissonMeasure c {n} • sumLaw unitExp n) (Set.Ioi a)) 1
  refine lt_of_lt_of_le ?_ h1
  have hsum1 : sumLaw unitExp 1 = unitExp := by simp [sumLaw]
  rw [smul_apply, hsum1, smul_eq_mul, poissonMeasure_singleton, unitExp_Ioi ha]
  have hc' : (0 : ℝ) < (c : ℝ) := hc
  refine ENNReal.mul_pos ?_ ?_
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (-a))).ne'

theorem pauseLaw_dirac_one_zero_pos (c : ℝ≥0) :
    0 < pauseLaw c (Measure.dirac (1 : ℝ)) {0} := by
  unfold pauseLaw
  rw [Measure.sum_apply _ (measurableSet_singleton 0)]
  have h0 : (poissonMeasure c {0} • sumLaw (Measure.dirac (1 : ℝ)) 0) {0}
      ≤ ∑' n : ℕ, (poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n) {0} :=
    le_tsum (f := fun n : ℕ => (poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n) {0}) 0
  refine lt_of_lt_of_le ?_ h0
  rw [smul_apply, smul_eq_mul, sumLaw, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ)),
    mul_one, poissonMeasure_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-! ### 2.3 Exact Logit-Normal density, score derivative, and Fisher information -/

/-- Exact probability density of `s = sigmoid (ν * g)` (`g ~ gaussianReal 0 1`, `ν > 0`) on
`(0, 1)`, zero outside `(0, 1)`. -/
def logitNormalPDFReal (ν s : ℝ) : ℝ :=
  if s ∈ Set.Ioo (0 : ℝ) 1 then
    gaussianPDFReal 0 1 (Real.log (s / (1 - s)) / ν) / (ν * s * (1 - s))
  else 0

/-- Exact Logit-Normal location score evaluated at `s = sigmoid (ν * g)`:
`d/ds log f_ν(s)|_{s = sigmoid (ν * g)}`. -/
def logitNormalScore (ν g : ℝ) : ℝ :=
  -(g / ν) * (2 + Real.exp (ν * g) + Real.exp (-ν * g)) + (Real.exp (ν * g) - Real.exp (-ν * g))

/-- Exact Logit-Normal location Fisher information `E[(logitNormalScore ν g)^2]`. -/
def logitNormalFisher (ν : ℝ) : ℝ :=
  (6 + 8 * Real.exp (ν ^ 2 / 2) + 2 * Real.exp (2 * ν ^ 2)) / ν ^ 2
    + 2 * (Real.exp (2 * ν ^ 2) - 1)

theorem logitNormalFisher_pos {ν : ℝ} (hν : ν ≠ 0) : 0 < logitNormalFisher ν := by
  unfold logitNormalFisher
  have hsq : 0 < ν ^ 2 := sq_pos_of_ne_zero hν
  have h1 : 0 < (6 + 8 * Real.exp (ν ^ 2 / 2) + 2 * Real.exp (2 * ν ^ 2)) / ν ^ 2 := by
    positivity
  have h2 : 0 < 2 * (Real.exp (2 * ν ^ 2) - 1) := by
    have : 1 < Real.exp (2 * ν ^ 2) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  linarith

private theorem one_sub_sigmoid (x : ℝ) : 1 - sigmoid x = Real.exp (-x) * sigmoid x := by
  unfold sigmoid
  have hpos : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  field_simp [hpos.ne']
  ring

private theorem logit_sigmoid (x : ℝ) : Real.log (sigmoid x / (1 - sigmoid x)) = x := by
  rw [one_sub_sigmoid x]
  have hsp : sigmoid x ≠ 0 := (sigmoid_pos x).ne'
  have hexp : Real.exp (-x) ≠ 0 := (Real.exp_pos (-x)).ne'
  rw [show sigmoid x / (Real.exp (-x) * sigmoid x) = (Real.exp (-x))⁻¹ by
      field_simp [hsp, hexp],
    ← Real.exp_neg, neg_neg, Real.log_exp]

private theorem hasDerivAt_sigmoid_mul (ν g : ℝ) :
    HasDerivAt (fun x => sigmoid (ν * x))
      (ν * sigmoid (ν * g) * (1 - sigmoid (ν * g))) g := by
  have h1 : HasDerivAt (fun x => -(ν * x)) (-ν) g := by
    have h0 : HasDerivAt (fun x : ℝ => (-ν) * x) (-ν) g := by
      simpa using (hasDerivAt_id g).const_mul (-ν)
    exact h0.congr_of_eventuallyEq (Eventually.of_forall fun x => by ring)
  have h2 : HasDerivAt (fun x => 1 + Real.exp (-(ν * x))) (-ν * Real.exp (-(ν * g))) g := by
    simpa [mul_comm] using (h1.exp).const_add (1 : ℝ)
  have hne : 1 + Real.exp (-(ν * g)) ≠ 0 := by linarith [Real.exp_pos (-(ν * g))]
  have h3 : HasDerivAt (fun x => (1 + Real.exp (-(ν * x)))⁻¹)
      (-(-ν * Real.exp (-(ν * g))) / (1 + Real.exp (-(ν * g))) ^ 2) g := h2.inv hne
  refine h3.congr_deriv ?_
  rw [one_sub_sigmoid (ν * g)]
  unfold sigmoid
  field_simp [hne]

theorem map_sigmoid_mul_gaussianReal {ν : ℝ} (hν : 0 < ν) :
    (gaussianReal 0 1).map (fun g => sigmoid (ν * g))
      = volume.withDensity (fun s => ENNReal.ofReal (logitNormalPDFReal ν s)) := by
  let f : ℝ → ℝ := fun g => sigmoid (ν * g)
  have hf_cont : Continuous f := continuous_sigmoid.comp (continuous_const.mul continuous_id)
  have hf_strictMono : StrictMono f := by
    intro a b hab
    unfold f sigmoid
    have hlt : Real.exp (-(ν * b)) < Real.exp (-(ν * a)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact inv_strictAnti₀ (by linarith [Real.exp_pos (-(ν * b))]) (by linarith)
  have hf_range : Set.range f = Set.Ioo (0 : ℝ) 1 := by
    ext s
    constructor
    · rintro ⟨g, rfl⟩
      exact sigmoid_mem (ν * g)
    · rintro ⟨hs0, hs1⟩
      refine ⟨Real.log (s / (1 - s)) / ν, ?_⟩
      unfold f sigmoid
      rw [mul_div_cancel₀ _ hν.ne', Real.exp_neg, Real.exp_log (div_pos hs0 (sub_pos.mpr hs1))]
      have hsne : s ≠ 0 := hs0.ne'
      have h1sne : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
      field_simp [hsne, h1sne]
      ring
  ext A hA
  rw [Measure.map_apply hf_cont.measurable hA, withDensity_apply _ hA,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hf_cont.measurable hA)]
  have hsplit : ∫⁻ s in A, ENNReal.ofReal (logitNormalPDFReal ν s)
      = ∫⁻ s in A ∩ Set.Ioo 0 1, ENNReal.ofReal (logitNormalPDFReal ν s) := by
    have hEq : Set.indicator A (fun s => ENNReal.ofReal (logitNormalPDFReal ν s))
        = Set.indicator (A ∩ Set.Ioo 0 1) (fun s => ENNReal.ofReal (logitNormalPDFReal ν s)) := by
      funext s
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
      · by_cases hAs : s ∈ A <;> simp [hAs, hs]
      · have hzero : logitNormalPDFReal ν s = 0 := by
          unfold logitNormalPDFReal; exact ite_eq_right hs
        simp [hzero, hs]
    rw [← lintegral_indicator hA, ← lintegral_indicator (hA.inter measurableSet_Ioo), hEq]
  have himg : f '' (f ⁻¹' A) = A ∩ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.image_preimage_eq_inter_range, hf_range]
  rw [hsplit, ← himg,
    lintegral_image_eq_lintegral_abs_deriv_mul (hf_cont.measurable hA)
      (fun g _ => (hasDerivAt_sigmoid_mul ν g).hasDerivWithinAt)
      hf_strictMono.injective.injOn]
  refine setLIntegral_congr_fun (hf_cont.measurable hA) fun g _ => ?_
  have hfg : f g ∈ Set.Ioo (0 : ℝ) 1 := sigmoid_mem (ν * g)
  have hf'_pos : 0 < ν * f g * (1 - f g) := mul_pos (mul_pos hν hfg.1) (sub_pos.mpr hfg.2)
  rw [abs_of_pos hf'_pos, gaussianPDF_def, ← ENNReal.ofReal_mul hf'_pos.le]
  dsimp only
  congr 1
  unfold logitNormalPDFReal
  rw [ite_eq_left hfg, show Real.log (f g / (1 - f g)) / ν = g by
    rw [logit_sigmoid (ν * g), mul_div_cancel_left₀ g hν.ne']]
  change gaussianPDFReal 0 1 g
    = (ν * f g * (1 - f g)) * (gaussianPDFReal 0 1 g / (ν * f g * (1 - f g)))
  rw [mul_div_cancel₀ _ hf'_pos.ne']

theorem hasDerivAt_log_logitNormalPDFReal {ν : ℝ} (hν : 0 < ν) (g : ℝ) :
    HasDerivAt (fun s => Real.log (logitNormalPDFReal ν s))
      (logitNormalScore ν g) (sigmoid (ν * g)) := by
  set s₀ := sigmoid (ν * g)
  have hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1 := sigmoid_mem (ν * g)
  have h1s₀ : 0 < 1 - s₀ := sub_pos.mpr hs₀.2
  have hloc : (fun s => Real.log (logitNormalPDFReal ν s))
      =ᶠ[𝓝 s₀] fun s =>
        Real.log ((√(2 * Real.pi))⁻¹ / ν) - Real.log s - Real.log (1 - s)
          - (Real.log (s / (1 - s)) / ν) ^ 2 / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hs₀] with s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hpi : 0 < (√(2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hc : 0 < (√(2 * Real.pi))⁻¹ / ν := div_pos hpi hν
    have hexp : 0 < Real.exp (-(Real.log (s / (1 - s)) / ν) ^ 2 / 2) := Real.exp_pos _
    have hnum : 0 < ((√(2 * Real.pi))⁻¹ / ν)
        * Real.exp (-(Real.log (s / (1 - s)) / ν) ^ 2 / 2) := mul_pos hc hexp
    unfold logitNormalPDFReal
    rw [ite_eq_left hs]
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    have hrew : (√(2 * Real.pi))⁻¹ * Real.exp (-(Real.log (s / (1 - s)) / ν) ^ 2 / 2)
          / (ν * s * (1 - s))
        = ((√(2 * Real.pi))⁻¹ / ν) * Real.exp (-(Real.log (s / (1 - s)) / ν) ^ 2 / 2)
          / s / (1 - s) := by
      field_simp [hν.ne', hs.1.ne', h1s.ne']
    rw [hrew, Real.log_div (div_pos hnum hs.1).ne' h1s.ne', Real.log_div hnum.ne' hs.1.ne',
      Real.log_mul hc.ne' hexp.ne', Real.log_exp]
    ring
  have hd_log_s : HasDerivAt Real.log s₀⁻¹ s₀ := Real.hasDerivAt_log hs₀.1.ne'
  have hd_log_1s : HasDerivAt (fun s => Real.log (1 - s)) (-(1 - s₀)⁻¹) s₀ := by
    have h1 := ((hasDerivAt_id s₀).const_sub (1 : ℝ)).log h1s₀.ne'
    simpa [div_eq_mul_inv] using h1
  have hd_ratio : HasDerivAt (fun s => s / (1 - s)) (1 / (1 - s₀) ^ 2) s₀ := by
    have h1 : HasDerivAt (fun s : ℝ => s / (1 - s))
        ((1 * (1 - s₀) - s₀ * (-1)) / (1 - s₀) ^ 2) s₀ :=
      (hasDerivAt_id s₀).div ((hasDerivAt_id s₀).const_sub (1 : ℝ)) h1s₀.ne'
    refine h1.congr_deriv ?_
    field_simp [h1s₀.ne']
    ring
  have hd_logit : HasDerivAt (fun s => Real.log (s / (1 - s)) / ν)
      (1 / (ν * s₀ * (1 - s₀))) s₀ := by
    have h1 := (hd_ratio.log (div_pos hs₀.1 h1s₀).ne').div_const ν
    convert h1 using 1
    field_simp [hν.ne', hs₀.1.ne', h1s₀.ne']
  have hd_sq : HasDerivAt (fun s => (Real.log (s / (1 - s)) / ν) ^ 2 / 2)
      ((Real.log (s₀ / (1 - s₀)) / ν) * (1 / (ν * s₀ * (1 - s₀)))) s₀ := by
    have h1 := (hd_logit.pow 2).div_const 2
    convert h1 using 1
    ring
  have hd_rhs : HasDerivAt (fun s =>
      Real.log ((√(2 * Real.pi))⁻¹ / ν) - Real.log s - Real.log (1 - s)
        - (Real.log (s / (1 - s)) / ν) ^ 2 / 2)
      (0 - s₀⁻¹ - -(1 - s₀)⁻¹
        - (Real.log (s₀ / (1 - s₀)) / ν) * (1 / (ν * s₀ * (1 - s₀)))) s₀ :=
    (((hasDerivAt_const s₀ _).sub hd_log_s).sub hd_log_1s).sub hd_sq
  refine (hd_rhs.congr_of_eventuallyEq hloc).congr_deriv ?_
  have hlog : Real.log (s₀ / (1 - s₀)) / ν = g := by
    rw [logit_sigmoid (ν * g), mul_div_cancel_left₀ g hν.ne']
  rw [hlog]
  have hinv_s : s₀⁻¹ = 1 + Real.exp (-(ν * g)) := by
    show (sigmoid (ν * g))⁻¹ = 1 + Real.exp (-(ν * g))
    unfold sigmoid
    rw [inv_inv]
  have hinv_1s : (1 - s₀)⁻¹ = 1 + Real.exp (ν * g) := by
    have h1 : 1 - s₀ = sigmoid (-(ν * g)) := by
      have := sigmoid_add_neg (ν * g)
      linarith
    rw [h1]
    unfold sigmoid
    rw [neg_neg, inv_inv]
  have hinv_prod : (s₀ * (1 - s₀))⁻¹ = 2 + Real.exp (ν * g) + Real.exp (-ν * g) := by
    rw [mul_inv, hinv_s, hinv_1s]
    have hexp : Real.exp (-(ν * g)) * Real.exp (ν * g) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show -(ν * g) = -ν * g by ring] at hexp ⊢
    linear_combination hexp
  have h1 : 1 / (ν * s₀ * (1 - s₀)) = (s₀ * (1 - s₀))⁻¹ / ν := by
    field_simp [hν.ne', hs₀.1.ne', h1s₀.ne']
  rw [h1, hinv_prod, hinv_s, hinv_1s]
  unfold logitNormalScore
  rw [show -(ν * g) = -ν * g by ring]
  ring

private theorem logitNormalScore_sq_expand (ν g : ℝ) :
    (logitNormalScore ν g) ^ 2
      = (6 / ν ^ 2) * (g ^ 2 * Real.exp (0 * g))
        + (4 / ν ^ 2) * (g ^ 2 * Real.exp (ν * g))
        + (4 / ν ^ 2) * (g ^ 2 * Real.exp ((-ν) * g))
        + (1 / ν ^ 2) * (g ^ 2 * Real.exp ((2 * ν) * g))
        + (1 / ν ^ 2) * (g ^ 2 * Real.exp ((-2 * ν) * g))
        - (4 / ν) * (g * Real.exp (ν * g))
        + (4 / ν) * (g * Real.exp ((-ν) * g))
        - (2 / ν) * (g * Real.exp ((2 * ν) * g))
        + (2 / ν) * (g * Real.exp ((-2 * ν) * g))
        + Real.exp ((2 * ν) * g)
        + Real.exp ((-2 * ν) * g)
        - 2 := by
  unfold logitNormalScore
  have he1 : Real.exp (ν * g) * Real.exp (-ν * g) = 1 := by
    rw [← Real.exp_add, show ν * g + -ν * g = 0 by ring, Real.exp_zero]
  have he2 : Real.exp (ν * g) * Real.exp (ν * g) = Real.exp ((2 * ν) * g) := by
    rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (-ν * g) * Real.exp (-ν * g) = Real.exp ((-2 * ν) * g) := by
    rw [← Real.exp_add]; congr 1; ring
  have he0 : Real.exp (0 * g) = 1 := by simp
  rw [he0, show (-ν) * g = -ν * g by ring]
  linear_combination
    (2 * g ^ 2 / ν ^ 2 - 2) * he1
    + (g ^ 2 / ν ^ 2 - 2 * g / ν + 1) * he2
    + (g ^ 2 / ν ^ 2 + 2 * g / ν + 1) * he3

theorem integrable_sq_logitNormalScore (ν : ℝ) :
    Integrable (fun g => (logitNormalScore ν g) ^ 2) (gaussianReal 0 1) := by
  have hfun : (fun g => (logitNormalScore ν g) ^ 2) = fun g =>
      (6 / ν ^ 2) * (g ^ 2 * Real.exp (0 * g))
      + (4 / ν ^ 2) * (g ^ 2 * Real.exp (ν * g))
      + (4 / ν ^ 2) * (g ^ 2 * Real.exp ((-ν) * g))
      + (1 / ν ^ 2) * (g ^ 2 * Real.exp ((2 * ν) * g))
      + (1 / ν ^ 2) * (g ^ 2 * Real.exp ((-2 * ν) * g))
      - (4 / ν) * (g * Real.exp (ν * g))
      + (4 / ν) * (g * Real.exp ((-ν) * g))
      - (2 / ν) * (g * Real.exp ((2 * ν) * g))
      + (2 / ν) * (g * Real.exp ((-2 * ν) * g))
      + Real.exp ((2 * ν) * g)
      + Real.exp ((-2 * ν) * g)
      - 2 := funext fun g => logitNormalScore_sq_expand ν g
  rw [hfun]
  exact ((((((((((((integrable_sq_mul_exp_gaussianReal 0).const_mul _).add
    ((integrable_sq_mul_exp_gaussianReal ν).const_mul _)).add
    ((integrable_sq_mul_exp_gaussianReal (-ν)).const_mul _)).add
    ((integrable_sq_mul_exp_gaussianReal (2 * ν)).const_mul _)).add
    ((integrable_sq_mul_exp_gaussianReal (-2 * ν)).const_mul _)).sub
    ((integrable_id_mul_exp_gaussianReal ν).const_mul _)).add
    ((integrable_id_mul_exp_gaussianReal (-ν)).const_mul _)).sub
    ((integrable_id_mul_exp_gaussianReal (2 * ν)).const_mul _)).add
    ((integrable_id_mul_exp_gaussianReal (-2 * ν)).const_mul _)).add
    (integrable_exp_mul_gaussianReal (2 * ν))).add
    (integrable_exp_mul_gaussianReal (-2 * ν))).sub
    (integrable_const 2)

theorem integral_sq_logitNormalScore {ν : ℝ} (hν : ν ≠ 0) :
    ∫ g, (logitNormalScore ν g) ^ 2 ∂(gaussianReal 0 1) = logitNormalFisher ν := by
  have hfun : (fun g => (logitNormalScore ν g) ^ 2) = fun g =>
      (6 / ν ^ 2) * (g ^ 2 * Real.exp (0 * g))
      + (4 / ν ^ 2) * (g ^ 2 * Real.exp (ν * g))
      + (4 / ν ^ 2) * (g ^ 2 * Real.exp ((-ν) * g))
      + (1 / ν ^ 2) * (g ^ 2 * Real.exp ((2 * ν) * g))
      + (1 / ν ^ 2) * (g ^ 2 * Real.exp ((-2 * ν) * g))
      - (4 / ν) * (g * Real.exp (ν * g))
      + (4 / ν) * (g * Real.exp ((-ν) * g))
      - (2 / ν) * (g * Real.exp ((2 * ν) * g))
      + (2 / ν) * (g * Real.exp ((-2 * ν) * g))
      + Real.exp ((2 * ν) * g)
      + Real.exp ((-2 * ν) * g)
      - 2 := funext fun g => logitNormalScore_sq_expand ν g
  rw [hfun]
  have i0 : Integrable (fun g => (6 / ν ^ 2) * (g ^ 2 * Real.exp (0 * g))) (gaussianReal 0 1) :=
    (integrable_sq_mul_exp_gaussianReal 0).const_mul (6 / ν ^ 2)
  have i1 : Integrable (fun g => (4 / ν ^ 2) * (g ^ 2 * Real.exp (ν * g))) (gaussianReal 0 1) :=
    (integrable_sq_mul_exp_gaussianReal ν).const_mul (4 / ν ^ 2)
  have i2 : Integrable (fun g => (4 / ν ^ 2) * (g ^ 2 * Real.exp ((-ν) * g))) (gaussianReal 0 1) :=
    (integrable_sq_mul_exp_gaussianReal (-ν)).const_mul (4 / ν ^ 2)
  have i3 : Integrable (fun g => (1 / ν ^ 2) * (g ^ 2 * Real.exp ((2 * ν) * g)))
      (gaussianReal 0 1) :=
    (integrable_sq_mul_exp_gaussianReal (2 * ν)).const_mul (1 / ν ^ 2)
  have i4 : Integrable (fun g => (1 / ν ^ 2) * (g ^ 2 * Real.exp ((-2 * ν) * g)))
      (gaussianReal 0 1) :=
    (integrable_sq_mul_exp_gaussianReal (-2 * ν)).const_mul (1 / ν ^ 2)
  have i5 : Integrable (fun g => (4 / ν) * (g * Real.exp (ν * g))) (gaussianReal 0 1) :=
    (integrable_id_mul_exp_gaussianReal ν).const_mul (4 / ν)
  have i6 : Integrable (fun g => (4 / ν) * (g * Real.exp ((-ν) * g))) (gaussianReal 0 1) :=
    (integrable_id_mul_exp_gaussianReal (-ν)).const_mul (4 / ν)
  have i7 : Integrable (fun g => (2 / ν) * (g * Real.exp ((2 * ν) * g))) (gaussianReal 0 1) :=
    (integrable_id_mul_exp_gaussianReal (2 * ν)).const_mul (2 / ν)
  have i8 : Integrable (fun g => (2 / ν) * (g * Real.exp ((-2 * ν) * g))) (gaussianReal 0 1) :=
    (integrable_id_mul_exp_gaussianReal (-2 * ν)).const_mul (2 / ν)
  have i9 : Integrable (fun g => Real.exp ((2 * ν) * g)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * ν)
  have i10 : Integrable (fun g => Real.exp ((-2 * ν) * g)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-2 * ν)
  have i11 : Integrable (fun _ : ℝ => (2 : ℝ)) (gaussianReal 0 1) := integrable_const 2
  have hsub_int : ∀ {f g : ℝ → ℝ}, Integrable f (gaussianReal 0 1) →
      Integrable g (gaussianReal 0 1) → Integrable (fun x => f x - g x) (gaussianReal 0 1) :=
    fun hf hg => hf.sub hg
  have s1 := i0.fun_add i1
  have s2 := s1.fun_add i2
  have s3 := s2.fun_add i3
  have s4 := s3.fun_add i4
  have s5 := hsub_int s4 i5
  have s6 := s5.fun_add i6
  have s7 := hsub_int s6 i7
  have s8 := s7.fun_add i8
  have s9 := s8.fun_add i9
  have s10 := s9.fun_add i10
  rw [integral_sub s10 i11, integral_add s9 i10, integral_add s8 i9, integral_add s7 i8,
    integral_sub s6 i7, integral_add s5 i6, integral_sub s4 i5, integral_add s3 i4,
    integral_add s2 i3, integral_add s1 i2, integral_add i0 i1]
  simp only [integral_const_mul, integral_sq_mul_exp_gaussianReal,
    integral_id_mul_exp_gaussianReal, integral_exp_mul_gaussianReal, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  unfold logitNormalFisher
  have h0 : Real.exp (0 ^ 2 / 2) = 1 := by norm_num
  have h1 : (-ν) ^ 2 / 2 = ν ^ 2 / 2 := by ring
  have h2 : (2 * ν) ^ 2 / 2 = 2 * ν ^ 2 := by ring
  have h3 : (-2 * ν) ^ 2 / 2 = 2 * ν ^ 2 := by ring
  rw [h0, h1, h2, h3]
  field_simp [hν]
  ring

/-! ## 3. Almost-sure tameness of regime-switched Cox processes -/

/-! ### 3.1 Geometric sequence and Borel–Cantelli bridging to `Tame` -/

-- A geometric grid in real time avoids rounding the observation times.
-- The next grid point covers the entire preceding interval at unit capacity.
private theorem tame_of_eventually_geomSeq {X : Time → ℝ} (h0 : X 0 = 0) (hmono : Monotone X)
    {q : ℝ} (hq : 1 < q) (hev : ∀ᶠ k : ℕ in atTop, -X (-(q ^ k)) ≤ q⁻¹ * q ^ k) :
    Tame X := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine ⟨⌈-X (-(q ^ K))⌉₊, fun n => ?_⟩
  rw [h0, zero_sub]
  by_cases hn : (n : ℝ) ≤ q ^ K
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans
      ((neg_le_neg (hmono (neg_le_neg hn))).trans (Nat.le_ceil _))
  have hk : q ^ K < (n : ℝ) := not_le.mp hn
  obtain ⟨k, hkn, hnk⟩ := exists_nat_pow_near ((one_le_pow₀ hq.le).trans hk.le) hq
  have hKk : K ≤ k + 1 := by
    by_contra! h
    exact (hnk.trans_le (pow_le_pow_right₀ hq.le h.le)).not_ge hk.le
  have hb := hK (k+1) hKk
  rw [pow_succ', inv_mul_cancel_left₀ (zero_lt_one.trans hq).ne'] at hb
  rw [pow_succ'] at hnk
  have hle : -X (-(n : ℝ)) ≤ n :=
    (neg_le_neg (hmono (neg_le_neg hnk.le))).trans (hb.trans hkn)
  exact (sub_nonpos.mpr hle).trans (Nat.cast_nonneg _)

private theorem tsum_inv_geomSeq_lt_top {q : ℝ} (hq : 1 < q) :
    (∑' k : ℕ, ENNReal.ofReal (1 / q ^ k)) < ⊤ := by
  have h0 := zero_lt_one.trans hq
  simp_rw [one_div, ← inv_pow, ENNReal.ofReal_pow (inv_nonneg.mpr h0.le)]
  rw [ENNReal.tsum_geometric]
  apply ENNReal.inv_lt_top.mpr
  apply tsub_pos_of_lt
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  exact inv_lt_one_of_one_lt₀ hq

/-! ### 3.2 Fixed-`θ` moments, variance, and Chebyshev bound -/

private theorem pausedPath_neg_moments {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {cell : Ω → Cells} (hcell : HasLaw cell (cellsLaw 1 unitExp) μΩ)
    {m a : ℝ} (ha : 0 ≤ a) :
    let Z : Ω → ℝ := fun ω => m * (-pausedPath (cell ω) (-a))
    MemLp Z 2 μΩ ∧ (∫ ω, Z ω ∂μΩ = m * a) ∧ Var[Z; μΩ] = 2 * m ^ 2 * a := by
  intro Z
  have hsub_law : HasLaw (fun ω => -pausedPath (cell ω) (-a))
      (pauseLaw (Real.toNNReal a) unitExp) μΩ := by
    have h1 := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero (neg_nonpos.mpr ha)
    have h2 : (fun c : Cells => pausedPath c 0 - pausedPath c (-a))
        = fun c => -pausedPath c (-a) := by
      funext c; rw [pausedPath_zero, zero_sub]
    rw [h2, NNReal.coe_one, one_mul, zero_sub, neg_neg] at h1
    exact h1.comp hcell
  have hmem0 : MemLp (fun ω => -pausedPath (cell ω) (-a)) 2 μΩ := by
    have h := memLp_two_id_pauseLaw_unitExp (Real.toNNReal a)
    rw [← hsub_law.map_eq] at h
    exact (memLp_map_measure_iff h.aestronglyMeasurable hsub_law.aemeasurable).mp h
  have hmemZ : MemLp Z 2 μΩ := hmem0.const_mul m
  have hint0 : ∫ ω, (-pausedPath (cell ω) (-a)) ∂μΩ = a := by
    have h := hsub_law.integral_comp (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    dsimp only [Function.comp_apply] at h
    rw [h, integral_id_pauseLaw_unitExp, Real.coe_toNNReal a ha]
  have hintZ : ∫ ω, Z ω ∂μΩ = m * a := by
    show ∫ ω, m * (-pausedPath (cell ω) (-a)) ∂μΩ = m * a
    rw [integral_const_mul, hint0]
  have hvar0 : Var[fun ω => -pausedPath (cell ω) (-a); μΩ] = 2 * a := by
    rw [← variance_id_map hsub_law.aemeasurable, hsub_law.map_eq]
    show Var[fun x : ℝ => x; pauseLaw (Real.toNNReal a) unitExp] = 2 * a
    rw [variance_id_pauseLaw_unitExp, Real.coe_toNNReal a ha]
  have hvarZ : Var[Z; μΩ] = 2 * m ^ 2 * a := by
    show Var[fun ω => m * (-pausedPath (cell ω) (-a)); μΩ] = 2 * m ^ 2 * a
    rw [variance_const_mul, hvar0]
    ring
  exact ⟨hmemZ, hintZ, hvarZ⟩

private theorem regimeCumIntensity_neg_eq {sw : Time → ℝ} {lamSw : ℝ}
    {rate : ℤ → Time → ℝ} (m : ℤ) (T : ℝ) :
    -regimeCumIntensity sw lamSw rate m (-T)
      = ∫ u in (-T)..(0 : ℝ), if regimeIdx sw lamSw u = m then rate m u else 0 := by
  unfold regimeCumIntensity
  rw [intervalIntegral.integral_symm, neg_neg]

private theorem sq_load_le_sum {m₁ m₂ r₁ r₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hload : m₁ * r₁ + m₂ * r₂ ≤ 1) :
    m₁ ^ 2 * r₁ + m₂ ^ 2 * r₂ ≤ m₁ + m₂ := by
  have hb₁ : 0 ≤ m₁ * r₁ := mul_nonneg hm₁ hr₁
  have hb₂ : 0 ≤ m₂ * r₂ := mul_nonneg hm₂ hr₂
  nlinarith [mul_nonneg hm₁ hb₂, mul_nonneg hm₂ hb₁]

private theorem switchedCoxRaw_chebyshev_fixed {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ]
    {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cap a : ℝ} (hcap : cap < 1) (ha : cap < a)
    (hload : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ cap)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {T : ℝ} (hT : 0 < T) :
    μΩ {ω | a * T < -switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) (-T)}
      ≤ ENNReal.ofReal (2 / (a - cap) ^ 2 / T ^ 2) * ∑' m : ℤ,
          ENNReal.ofReal (mean₁ m + mean₂ m)
            * volume {u ∈ Set.Ioc (-T) 0 | regimeIdx sw lamSw u = m} := by
  have hmargin := sub_pos.mpr ha
  let S : Finset ℤ := Finset.Icc (min 0 (regimeIdx sw lamSw (-T)))
    (max 0 (regimeIdx sw lamSw (-T)))
  let I₁ : ℤ → ℝ := fun m => -regimeCumIntensity sw lamSw rate₁ m (-T)
  let I₂ : ℤ → ℝ := fun m => -regimeCumIntensity sw lamSw rate₂ m (-T)
  have hI₁_nn : ∀ m, 0 ≤ I₁ m := fun m => by
    change 0 ≤ -regimeCumIntensity sw lamSw rate₁ m (-T)
    rw [regimeCumIntensity_neg_eq]
    exact intervalIntegral.integral_nonneg (by linarith) fun u _ => by
      split_ifs <;> [exact hnn₁ m u; exact le_rfl]
  have hI₂_nn : ∀ m, 0 ≤ I₂ m := fun m => by
    change 0 ≤ -regimeCumIntensity sw lamSw rate₂ m (-T)
    rw [regimeCumIntensity_neg_eq]
    exact intervalIntegral.integral_nonneg (by linarith) fun u _ => by
      split_ifs <;> [exact hnn₂ m u; exact le_rfl]
  let Z : Fin 2 × ℤ → Ω → ℝ := fun k ω =>
    if k.1 = 0 then mean₁ k.2 * (-pausedPath (cell₁ ω k.2) (-I₁ k.2))
    else mean₂ k.2 * (-pausedPath (cell₂ ω k.2) (-I₂ k.2))
  let K : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ S
  have hY_eq : ∀ ω : Ω, -switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) (-T)
      = ∑ k ∈ K, Z k ω := by
    intro ω
    unfold switchedCoxRaw
    rw [Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Z, I₁, I₂, neg_neg, ↓reduceIte, h10]
    ring
  have hZ_mom : ∀ k : Fin 2 × ℤ, MemLp (Z k) 2 μΩ
      ∧ (∫ ω, Z k ω ∂μΩ = if k.1 = 0 then mean₁ k.2 * I₁ k.2 else mean₂ k.2 * I₂ k.2)
      ∧ Var[Z k; μΩ] = if k.1 = 0 then 2 * mean₁ k.2 ^ 2 * I₁ k.2
          else 2 * mean₂ k.2 ^ 2 * I₂ k.2 := by
    intro ⟨ph, m⟩
    fin_cases ph
    · simpa [Z] using pausedPath_neg_moments (hlaw₁ m) (hI₁_nn m) (m := mean₁ m)
    · simpa [Z] using pausedPath_neg_moments (hlaw₂ m) (hI₂_nn m) (m := mean₂ m)
  have hZ_ind : iIndepFun Z μΩ := by
    let g : (k : Fin 2 × ℤ) → Cells → ℝ := fun k c =>
      if k.1 = 0 then mean₁ k.2 * (-pausedPath c (-I₁ k.2))
      else mean₂ k.2 * (-pausedPath c (-I₂ k.2))
    have hg : ∀ k, Measurable (g k) := fun k => by
      unfold g; split_ifs
      · exact measurable_const.mul (measurable_pausedPath _).neg
      · exact measurable_const.mul (measurable_pausedPath _).neg
    have hcomp := hind.comp g hg
    have heq : (fun k => g k ∘ fun ω => if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) = Z := by
      funext ⟨ph, m⟩ ω
      fin_cases ph <;> rfl
    rwa [heq] at hcomp
  let Y : Ω → ℝ := ∑ k ∈ K, Z k
  have hY_L2 : MemLp Y 2 μΩ := memLp_finsetSum' K fun k _ => (hZ_mom k).1
  have hY_mean : ∫ ω, Y ω ∂μΩ ≤ cap * T := by
    have hsum_int : ∫ ω, Y ω ∂μΩ
        = ∑ m ∈ S, (mean₁ m * I₁ m + mean₂ m * I₂ m) := by
      simp_rw [Y, Finset.sum_apply]
      rw [integral_finsetSum K fun k _ => (hZ_mom k).1.integrable one_le_two]
      rw [Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h0 := (hZ_mom (0, m)).2.1
      have h1 := (hZ_mom (1, m)).2.1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10] at h0 h1
      rw [h0, h1]
    rw [hsum_int]
    have hterm : ∀ m ∈ S, mean₁ m * I₁ m + mean₂ m * I₂ m
        = ∫ u in (-T)..(0 : ℝ),
            if regimeIdx sw lamSw u = m then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0 := by
      intro m _
      have hi1 := intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) (-T) 0
      have hi2 := intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) (-T) 0
      dsimp only [I₁, I₂]
      rw [regimeCumIntensity_neg_eq, regimeCumIntensity_neg_eq,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      split_ifs <;> ring
    have hint_m : ∀ m ∈ S, IntervalIntegrable
        (fun u => if regimeIdx sw lamSw u = m then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0)
        volume (-T) 0 := fun m _ => by
      have hi1 := (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
        (-T) 0).const_mul (mean₁ m)
      have hi2 := (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
        (-T) 0).const_mul (mean₂ m)
      refine (hi1.add hi2).congr fun v _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_m]
    have hmono_int : ∫ u in (-T)..(0 : ℝ),
          ∑ m ∈ S, (if regimeIdx sw lamSw u = m
            then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0)
        ≤ ∫ _ in (-T)..(0 : ℝ), cap := by
      have hsum_int : IntervalIntegrable (fun u => ∑ m ∈ S,
          if regimeIdx sw lamSw u = m then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0)
          volume (-T) 0 := by
        convert IntervalIntegrable.sum S hint_m using 1
        funext u
        rw [Finset.sum_apply]
      refine intervalIntegral.integral_mono_on (by linarith)
        hsum_int intervalIntegrable_const fun u hu => ?_
      have hmem : regimeIdx sw lamSw u ∈ S := by
        rw [Finset.mem_Icc]
        have h1 : regimeIdx sw lamSw (-T) ≤ regimeIdx sw lamSw u :=
          regimeIdx_mono hswm hlam hu.1
        have h2 : regimeIdx sw lamSw u ≤ 0 := by
          rw [← regimeIdx_zero hsw0 lamSw]
          exact regimeIdx_mono hswm hlam hu.2
        exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
      rw [Finset.sum_ite_eq S (regimeIdx sw lamSw u), ite_eq_left hmem]
      exact hload (regimeIdx sw lamSw u) u
    refine hmono_int.trans_eq ?_
    rw [intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul]
    ring
  have hY_var : ENNReal.ofReal (Var[Y; μΩ] / 2)
      ≤ ∑' m : ℤ, ENNReal.ofReal (mean₁ m + mean₂ m)
          * volume {u ∈ Set.Ioc (-T) 0 | regimeIdx sw lamSw u = m} := by
    have hvar_eq : Var[Y; μΩ] = ∑ m ∈ S, (2 * mean₁ m ^ 2 * I₁ m + 2 * mean₂ m ^ 2 * I₂ m) := by
      have hv := IndepFun.variance_sum (s := K) (fun k _ => (hZ_mom k).1)
        (fun k _ k' _ hne => hZ_ind.indepFun hne)
      rw [hv, Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h0 := (hZ_mom (0, m)).2.2
      have h1 := (hZ_mom (1, m)).2.2
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10] at h0 h1
      rw [h0, h1]
    have hvar_le : Var[Y; μΩ] / 2
        ≤ ∑ m ∈ S, (mean₁ m + mean₂ m)
            * (volume {u ∈ Set.Ioc (-T) 0 | regimeIdx sw lamSw u = m}).toReal := by
      rw [hvar_eq, Finset.sum_div]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [show (2 * mean₁ m ^ 2 * I₁ m + 2 * mean₂ m ^ 2 * I₂ m) / 2 =
          mean₁ m ^ 2 * I₁ m + mean₂ m ^ 2 * I₂ m by ring]
      have hi1 := (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
        (-T) 0).const_mul (mean₁ m ^ 2)
      have hi2 := (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
        (-T) 0).const_mul (mean₂ m ^ 2)
      have hlhs : mean₁ m ^ 2 * I₁ m + mean₂ m ^ 2 * I₂ m
          = ∫ u in (-T)..(0 : ℝ), if regimeIdx sw lamSw u = m
              then mean₁ m ^ 2 * rate₁ m u + mean₂ m ^ 2 * rate₂ m u else 0 := by
        dsimp only [I₁, I₂]
        rw [regimeCumIntensity_neg_eq, regimeCumIntensity_neg_eq,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun u _ => ?_
        split_ifs <;> ring
      have hms : MeasurableSet {u : Time | regimeIdx sw lamSw u = m} :=
        measurableSet_regimeIdx_eq hswm hlam m
      have hi_rhs : IntervalIntegrable
          (fun u => if regimeIdx sw lamSw u = m then mean₁ m + mean₂ m else 0) volume (-T) 0 :=
        intervalIntegrable_regimeRate hswm hlam m continuous_const
          (fun _ => add_nonneg (hm₁ m) (hm₂ m)) (fun _ => le_rfl) (-T) 0
      have hrhs : ∫ u in (-T)..(0 : ℝ),
            (if regimeIdx sw lamSw u = m then mean₁ m + mean₂ m else 0)
          = (mean₁ m + mean₂ m)
              * (volume {u ∈ Set.Ioc (-T) 0 | regimeIdx sw lamSw u = m}).toReal := by
        rw [intervalIntegral.integral_of_le (by linarith : -T ≤ 0)]
        have hind_eq : (fun u => if regimeIdx sw lamSw u = m then mean₁ m + mean₂ m else 0)
            = {u : Time | regimeIdx sw lamSw u = m}.indicator (fun _ => mean₁ m + mean₂ m) := by
          funext u; simp [Set.indicator]
        have hset : {u : Time | regimeIdx sw lamSw u = m} ∩ Set.Ioc (-T) 0
            = {u ∈ Set.Ioc (-T) 0 | regimeIdx sw lamSw u = m} := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]
        rw [hind_eq, integral_indicator_const _ hms, Measure.real_def,
          Measure.restrict_apply hms, hset, smul_eq_mul, mul_comm]
      rw [hlhs, ← hrhs]
      refine intervalIntegral.integral_mono_on (by linarith) ((hi1.add hi2).congr fun v _ => ?_)
        hi_rhs fun u _ => ?_
      · split_ifs <;> ring
      · split_ifs
        · exact sq_load_le_sum (hm₁ m) (hm₂ m) (hnn₁ m u) (hnn₂ m u)
            ((hload m u).trans hcap.le)
        · exact le_rfl
    calc ENNReal.ofReal (Var[Y; μΩ] / 2)
        ≤ ENNReal.ofReal (∑ m ∈ S, (mean₁ m + mean₂ m)
            * (volume {u ∈ Set.Ioc (-T) 0 | regimeIdx sw lamSw u = m}).toReal) :=
          ENNReal.ofReal_le_ofReal hvar_le
      _ = ∑ m ∈ S, ENNReal.ofReal (mean₁ m + mean₂ m)
            * volume {u ∈ Set.Ioc (-T) 0 | regimeIdx sw lamSw u = m} := by
          rw [ENNReal.ofReal_sum_of_nonneg fun m _ =>
            mul_nonneg (add_nonneg (hm₁ m) (hm₂ m)) ENNReal.toReal_nonneg]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hfin : volume {u ∈ Set.Ioc (-T) 0 | regimeIdx sw lamSw u = m} ≠ ⊤ :=
            ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
              (measure_mono fun u hu => hu.1)
          rw [ENNReal.ofReal_mul (add_nonneg (hm₁ m) (hm₂ m)), ENNReal.ofReal_toReal hfin]
      _ ≤ ∑' m : ℤ, ENNReal.ofReal (mean₁ m + mean₂ m)
            * volume {u ∈ Set.Ioc (-T) 0 | regimeIdx sw lamSw u = m} :=
          sum_le_tsum S
  have hsub : {ω | a * T < -switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) (-T)}
      ⊆ {ω | (a - cap) * T ≤ |Y ω - ∫ x, Y x ∂μΩ|} := by
    intro ω hω
    have hYω : Y ω = -switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) (-T) := by
      simpa [Y, Finset.sum_apply] using (hY_eq ω).symm
    have h1 : (a - cap) * T ≤ Y ω - ∫ x, Y x ∂μΩ := by
      have : a * T < Y ω := by rwa [hYω]
      linarith only [this, hY_mean]
    exact h1.trans (le_abs_self _)
  calc μΩ {ω | a * T < -switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
          (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m)) (-T)}
      ≤ μΩ {ω | (a - cap) * T ≤ |Y ω - ∫ x, Y x ∂μΩ|} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Var[Y; μΩ] / ((a - cap) * T) ^ 2) :=
        meas_ge_le_variance_div_sq hY_L2 (by positivity)
    _ = ENNReal.ofReal (2 / (a - cap) ^ 2 / T ^ 2) * ENNReal.ofReal (Var[Y; μΩ] / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hT.ne', hmargin.ne']
    _ ≤ ENNReal.ofReal (2 / (a - cap) ^ 2 / T ^ 2) * ∑' m : ℤ,
          ENNReal.ofReal (mean₁ m + mean₂ m)
            * volume {u ∈ Set.Ioc (-T) 0 | regimeIdx sw lamSw u = m} :=
        mul_le_mul_right hY_var _

/-! ### 3.3 Joint measurability and the general `switchedCoxRaw_ae_tame` theorem -/

theorem measurable_regimeIdx_uncurry {Θ : Type*} [MeasurableSpace Θ]
    {sw : Θ → Time → ℝ} {lamSw : Θ → ℝ}
    (hsw_m : ∀ t, Measurable fun θ => sw θ t)
    (hsw_rc : ∀ θ t, ContinuousWithinAt (sw θ) (Set.Ici t) t)
    (hlam_m : Measurable lamSw) :
    Measurable fun p : Θ × Time => regimeIdx (sw p.1) (lamSw p.1) p.2 := by
  have hsw_pi : Measurable sw := measurable_pi_iff.mpr hsw_m
  have harg : Measurable fun p : Θ × Time => (sw p.1, lamSw p.1 * p.2) :=
    (hsw_pi.comp measurable_fst).prodMk ((hlam_m.comp measurable_fst).mul measurable_snd)
  have heq : (fun p : Θ × Time => sw p.1 (lamSw p.1 * p.2))
      = (fun q : (Time → ℝ) × ℝ => valueAfter q.1 q.2) ∘
          fun p : Θ × Time => (sw p.1, lamSw p.1 * p.2) := by
    funext ⟨θ, u⟩
    exact (valueAfter_eq (hsw_rc θ (lamSw θ * u))).symm
  unfold regimeIdx
  exact Int.measurable_floor.comp (heq ▸ measurable_valueAfter.comp harg)

theorem measurable_dwellVolume {Θ : Type*} [MeasurableSpace Θ]
    {sw : Θ → Time → ℝ} {lamSw : Θ → ℝ}
    (hsw_m : ∀ t, Measurable fun θ => sw θ t)
    (hsw_rc : ∀ θ t, ContinuousWithinAt (sw θ) (Set.Ici t) t)
    (hlam_m : Measurable lamSw) (m : ℤ) (T : ℝ) :
    Measurable fun θ : Θ => volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m} := by
  have hreg := measurable_regimeIdx_uncurry hsw_m hsw_rc hlam_m
  let A : Set (Θ × Time) := {p | p.2 ∈ Set.Ioc (-T) 0 ∧ regimeIdx (sw p.1) (lamSw p.1) p.2 = m}
  have hA : MeasurableSet A :=
    (measurableSet_Ioc.preimage measurable_snd).inter
      ((measurableSet_singleton m).preimage hreg)
  have hmeas_ind : Measurable (A.indicator (fun _ : Θ × Time => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hA
  have heq : (fun θ : Θ => volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m})
      = fun θ => ∫⁻ u, A.indicator (fun _ => (1 : ℝ≥0∞)) (θ, u) ∂volume := by
    funext θ
    have hsec : MeasurableSet {u : Time | u ∈ Set.Ioc (-T) 0 ∧ regimeIdx (sw θ) (lamSw θ) u = m} :=
      measurableSet_Ioc.inter ((measurableSet_singleton m).preimage
        (hreg.comp (measurable_const.prodMk measurable_id)))
    have hind : (fun u => A.indicator (fun _ => (1 : ℝ≥0∞)) (θ, u))
        = {u : Time | u ∈ Set.Ioc (-T) 0 ∧ regimeIdx (sw θ) (lamSw θ) u = m}.indicator 1 := by
      funext u
      by_cases hu : u ∈ Set.Ioc (-T) 0 ∧ regimeIdx (sw θ) (lamSw θ) u = m
      · have hA_mem : (θ, u) ∈ A := hu
        rw [Set.indicator_of_mem hA_mem, Set.indicator_of_mem hu, Pi.one_apply]
      · have hA_nmem : (θ, u) ∉ A := hu
        rw [Set.indicator_of_notMem hA_nmem, Set.indicator_of_notMem hu]
    rw [hind, lintegral_indicator_one hsec]
  rw [heq]
  exact hmeas_ind.lintegral_prod_right'

private theorem measurable_regimeCumIntensity_nonpos {Θ : Type*} [MeasurableSpace Θ]
    {sw : Θ → Time → ℝ} {lamSw : Θ → ℝ} {rate : Θ → ℤ → Time → ℝ}
    (hsw_m : ∀ t, Measurable fun θ => sw θ t)
    (hsw_rc : ∀ θ t, ContinuousWithinAt (sw θ) (Set.Ici t) t)
    (hlam_m : Measurable lamSw)
    (hrate_m : ∀ m, Measurable fun p : Θ × Time => rate p.1 m p.2)
    (m : ℤ) {t : Time} (ht : t ≤ 0) :
    Measurable fun θ : Θ => regimeCumIntensity (sw θ) (lamSw θ) (rate θ) m t := by
  have hreg := measurable_regimeIdx_uncurry hsw_m hsw_rc hlam_m
  have hms : MeasurableSet {p : Θ × Time | regimeIdx (sw p.1) (lamSw p.1) p.2 = m} :=
    (measurableSet_singleton m).preimage hreg
  have hint_m : Measurable fun p : Θ × Time =>
      if regimeIdx (sw p.1) (lamSw p.1) p.2 = m then rate p.1 m p.2 else 0 :=
    (hrate_m m).ite hms measurable_const
  have heq : (fun θ : Θ => regimeCumIntensity (sw θ) (lamSw θ) (rate θ) m t)
      = fun θ => -(∫ u, (if regimeIdx (sw θ) (lamSw θ) u = m then rate θ m u else 0)
          ∂(volume.restrict (Set.Ioc t 0))) := by
    funext θ
    unfold regimeCumIntensity
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
  rw [heq]
  exact (hint_m.stronglyMeasurable.integral_prod_right').measurable.neg

private theorem measurable_switchedCoxRaw_nonpos {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω]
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
    {t : Time} (ht : t ≤ 0) :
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
          (regimeCumIntensity (sw p.1) (lamSw p.1) (rate₂ p.1) m t) := by
    intro m
    have hI₁ := measurable_regimeCumIntensity_nonpos hsw_m hsw_rc hlam_m hrate₁_m m ht
    have hI₂ := measurable_regimeCumIntensity_nonpos hsw_m hsw_rc hlam_m hrate₂_m m ht
    have harg₁ : Measurable fun p : Θ × Ω =>
        (cell₁ p.2 m, regimeCumIntensity (sw p.1) (lamSw p.1) (rate₁ p.1) m t) :=
      ((hcell₁_m m).comp measurable_snd).prodMk (hI₁.comp measurable_fst)
    have harg₂ : Measurable fun p : Θ × Ω =>
        (cell₂ p.2 m, regimeCumIntensity (sw p.1) (lamSw p.1) (rate₂ p.1) m t) :=
      ((hcell₂_m m).comp measurable_snd).prodMk (hI₂.comp measurable_fst)
    have hp₁ : Measurable fun p : Θ × Ω =>
        pausedPath (cell₁ p.2 m) (regimeCumIntensity (sw p.1) (lamSw p.1) (rate₁ p.1) m t) :=
      measurable_pausedPath_uncurry.comp harg₁
    have hp₂ : Measurable fun p : Θ × Ω =>
        pausedPath (cell₂ p.2 m) (regimeCumIntensity (sw p.1) (lamSw p.1) (rate₂ p.1) m t) :=
      measurable_pausedPath_uncurry.comp harg₂
    exact (((hmean₁_m m).comp measurable_fst).mul hp₁).add
      (((hmean₂_m m).comp measurable_fst).mul hp₂)
  let F : ℤ × (Θ × Ω) → ℝ := fun q =>
    ∑ m ∈ Finset.Icc (min 0 q.1) (max 0 q.1),
      (mean₁ q.2.1 m * pausedPath (cell₁ q.2.2 m)
          (regimeCumIntensity (sw q.2.1) (lamSw q.2.1) (rate₁ q.2.1) m t)
        + mean₂ q.2.1 m * pausedPath (cell₂ q.2.2 m)
          (regimeCumIntensity (sw q.2.1) (lamSw q.2.1) (rate₂ q.2.1) m t))
  have hF : Measurable F :=
    measurable_from_prod_countable_right fun k => by
      show Measurable fun y : Θ × Ω => ∑ m ∈ Finset.Icc (min 0 k) (max 0 k),
        (mean₁ y.1 m * pausedPath (cell₁ y.2 m)
            (regimeCumIntensity (sw y.1) (lamSw y.1) (rate₁ y.1) m t)
          + mean₂ y.1 m * pausedPath (cell₂ y.2 m)
            (regimeCumIntensity (sw y.1) (lamSw y.1) (rate₂ y.1) m t))
      exact Finset.measurable_sum _ fun m _ => hterm m
  have hcomp : (fun p : Θ × Ω =>
        switchedCoxRaw (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
          (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)) t)
      = F ∘ fun p : Θ × Ω => (regimeIdx (sw p.1) (lamSw p.1) t, p) := rfl
  rw [hcomp]
  exact hF.comp (hreg_t.prodMk measurable_id)

/-- **General almost-sure tameness of regime-switched two-phase hyper-exponential Cox processes:**
whenever the instantaneous total load `mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u ≤ cap < 1`
everywhere, the per-regime mean durations have a finite uniform expectation `≤ C < ⊤` and are
independent of the switching skeleton `(sw, lamSw)`, and the underlying unit-rate `Exp(1)`
compound-Poisson cell processes are mutually independent, `switchedCoxRaw` is almost surely `Tame`
under `μΘ.prod μΩ` (by conditional variance + Chebyshev + geometric Borel–Cantelli). -/
theorem switchedCoxRaw_ae_tame {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {μΘ : Measure Θ} {μΩ : Measure Ω} [IsProbabilityMeasure μΘ] [IsProbabilityMeasure μΩ]
    {sw : Θ → Time → ℝ} {lamSw : Θ → ℝ}
    {rate₁ rate₂ : Θ → ℤ → Time → ℝ} {mean₁ mean₂ : Θ → ℤ → ℝ} {M₁ M₂ : Θ → ℤ → ℝ}
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hsw0 : ∀ θ, sw θ 0 = 0) (hswm : ∀ θ, Monotone (sw θ))
    (hsw_rc : ∀ θ t, ContinuousWithinAt (sw θ) (Set.Ici t) t)
    (hsw_m : ∀ t, Measurable fun θ => sw θ t)
    (hlam_nn : ∀ θ, 0 ≤ lamSw θ) (hlam_m : Measurable lamSw)
    (hcont₁ : ∀ θ m, Continuous (rate₁ θ m)) (hcont₂ : ∀ θ m, Continuous (rate₂ θ m))
    (hnn₁ : ∀ θ m u, 0 ≤ rate₁ θ m u) (hnn₂ : ∀ θ m u, 0 ≤ rate₂ θ m u)
    (hbdd₁ : ∀ θ m u, rate₁ θ m u ≤ M₁ θ m) (hbdd₂ : ∀ θ m u, rate₂ θ m u ≤ M₂ θ m)
    (hrate₁_m : ∀ m, Measurable fun p : Θ × Time => rate₁ p.1 m p.2)
    (hrate₂_m : ∀ m, Measurable fun p : Θ × Time => rate₂ p.1 m p.2)
    (hm₁ : ∀ θ m, 0 ≤ mean₁ θ m) (hm₂ : ∀ θ m, 0 ≤ mean₂ θ m)
    (hmean₁_m : ∀ m, Measurable fun θ => mean₁ θ m)
    (hmean₂_m : ∀ m, Measurable fun θ => mean₂ θ m)
    {cap : ℝ} (hcap : cap ∈ Set.Ioo (0 : ℝ) 1)
    (hload : ∀ θ m u, mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u ≤ cap)
    {C : ℝ≥0∞} (hC_top : C ≠ ⊤)
    (hC_bound : ∀ m : ℤ, ∫⁻ θ, ENNReal.ofReal (mean₁ θ m + mean₂ θ m) ∂μΘ ≤ C)
    (hind_sw : ∀ (m : ℤ) (T : ℝ), 0 < T →
      IndepFun (fun θ => ENNReal.ofReal (mean₁ θ m + mean₂ θ m))
        (fun θ => volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m}) μΘ)
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind_cell : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ) :
    ∀ᵐ p ∂(μΘ.prod μΩ),
      Tame (switchedCoxRaw (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))) := by
  let raw : Θ × Ω → Time → ℝ := fun p =>
    switchedCoxRaw (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
      (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
  -- Place the test threshold strictly between the load and service rate.
  let q := ((1 + cap) / 2)⁻¹
  have hq : 1 < q := (one_lt_inv₀ (by linarith only [hcap.1] :
    0 < (1 + cap) / 2)).mpr (by linarith only [hcap.2])
  have ha : cap < q⁻¹ := by
    unfold q
    rw [inv_inv]
    linarith only [hcap.2]
  let Ctail := 2 / (q⁻¹ - cap) ^ 2
  have htail : 0 ≤ Ctail := div_nonneg (by norm_num) (sq_nonneg _)
  let E : ℕ → Set (Θ × Ω) := fun k =>
    {p | q⁻¹ * (q ^ k) < -raw p (-(q ^ k))}
  have hE_bound : ∀ k : ℕ,
      (μΘ.prod μΩ) (E k) ≤ ENNReal.ofReal Ctail * C * ENNReal.ofReal (1 / (q ^ k)) := by
    intro k
    let T : ℝ := (q ^ k)
    have hT : 0 < T := pow_pos (zero_lt_one.trans hq) _
    have hEm : MeasurableSet (E k) :=
      measurableSet_lt measurable_const
        (measurable_switchedCoxRaw_nonpos hsw_m hsw_rc hlam_m hrate₁_m hrate₂_m
          hmean₁_m hmean₂_m hcell₁_m hcell₂_m (neg_nonpos.mpr hT.le)).neg
    have hdwell_m : ∀ m : ℤ, Measurable fun θ : Θ =>
        volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m} := fun m =>
      measurable_dwellVolume hsw_m hsw_rc hlam_m m T
    have hmean_m : ∀ m : ℤ, Measurable fun θ : Θ =>
        ENNReal.ofReal (mean₁ θ m + mean₂ θ m) := fun m =>
      ENNReal.measurable_ofReal.comp ((hmean₁_m m).add (hmean₂_m m))
    rw [Measure.prod_apply hEm]
    have hpt : ∀ θ : Θ, μΩ (Prod.mk θ ⁻¹' E k)
        ≤ ENNReal.ofReal (Ctail / T ^ 2) * ∑' m : ℤ,
            ENNReal.ofReal (mean₁ θ m + mean₂ θ m)
              * volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m} := fun θ =>
      switchedCoxRaw_chebyshev_fixed (hsw0 θ) (hswm θ) (hlam_nn θ) (hcont₁ θ) (hcont₂ θ)
        (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ) (hm₁ θ) (hm₂ θ) hcap.2 ha (hload θ)
        hind_cell hlaw₁ hlaw₂ hT
    have hprod_m : ∀ m : ℤ, Measurable fun θ : Θ =>
        ENNReal.ofReal (mean₁ θ m + mean₂ θ m)
          * volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m} := fun m =>
      (hmean_m m).mul (hdwell_m m)
    calc ∫⁻ θ, μΩ (Prod.mk θ ⁻¹' E k) ∂μΘ
        ≤ ∫⁻ θ, ENNReal.ofReal (Ctail / T ^ 2) * ∑' m : ℤ,
            ENNReal.ofReal (mean₁ θ m + mean₂ θ m)
              * volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m} ∂μΘ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (Ctail / T ^ 2) * ∫⁻ θ, ∑' m : ℤ,
            ENNReal.ofReal (mean₁ θ m + mean₂ θ m)
              * volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m} ∂μΘ :=
          lintegral_const_mul'' _ (Measurable.tsum hprod_m).aemeasurable
      _ = ENNReal.ofReal (Ctail / T ^ 2) * ∑' m : ℤ, ∫⁻ θ,
            ENNReal.ofReal (mean₁ θ m + mean₂ θ m)
              * volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m} ∂μΘ := by
          congr 1
          exact lintegral_tsum fun m => (hprod_m m).aemeasurable
      _ = ENNReal.ofReal (Ctail / T ^ 2) * ∑' m : ℤ,
            (∫⁻ θ, ENNReal.ofReal (mean₁ θ m + mean₂ θ m) ∂μΘ)
              * ∫⁻ θ, volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m} ∂μΘ := by
          congr 1
          refine tsum_congr fun m => ?_
          exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
            (hmean_m m) (hdwell_m m) (hind_sw m T hT)
      _ ≤ ENNReal.ofReal (Ctail / T ^ 2) * ∑' m : ℤ,
            C * ∫⁻ θ, volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m} ∂μΘ := by
          refine mul_le_mul_right (tsum_le_tsum fun m => ?_) _
          exact mul_le_mul_left (hC_bound m) _
      _ = ENNReal.ofReal (Ctail / T ^ 2) * C * ∫⁻ θ,
            ∑' m : ℤ, volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m} ∂μΘ := by
          rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun m => (hdwell_m m).aemeasurable, mul_assoc]
      _ = ENNReal.ofReal (Ctail / T ^ 2) * C * ENNReal.ofReal T := by
          have hpart : ∀ θ : Θ,
              (∑' m : ℤ, volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m})
                = ENNReal.ofReal T := by
            intro θ
            have hdisj : Pairwise (Function.onFun Disjoint fun m : ℤ =>
                {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m}) := by
              intro m₁ m₂ hne
              refine Set.disjoint_left.mpr fun u h1 h2 => hne (h1.2.symm.trans h2.2)
            have hmset : ∀ m : ℤ, MeasurableSet
                {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m} := fun m =>
              measurableSet_Ioc.inter (measurableSet_regimeIdx_eq (hswm θ) (hlam_nn θ) m)
            rw [← measure_iUnion hdisj hmset]
            have hunion : (⋃ m : ℤ, {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m})
                = Set.Ioc (-T) 0 := by
              ext u
              simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
              exact ⟨fun ⟨_, hu, _⟩ => hu, fun hu => ⟨regimeIdx (sw θ) (lamSw θ) u, hu, rfl⟩⟩
            rw [hunion, Real.volume_Ioc, sub_neg_eq_add, zero_add]
          simp_rw [hpart]
          rw [lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal Ctail * C * ENNReal.ofReal (1 / T) := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
            show Ctail / T ^ 2 * T = Ctail * (1 / T) by field_simp [hT.ne'],
            ENNReal.ofReal_mul htail, mul_right_comm]
  have htsum_ne_top : (∑' k : ℕ, (μΘ.prod μΩ) (E k)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE_bound)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC_top)
      (tsum_inv_geomSeq_lt_top hq).ne
  filter_upwards [ae_eventually_notMem htsum_ne_top] with p hp
  have hraw0 : raw p 0 = 0 :=
    switchedCoxRaw_zero _ _ _ _ _ (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
  have hrawm : Monotone (raw p) :=
    switchedCoxRaw_monotone (hsw0 p.1) (hswm p.1) (hlam_nn p.1) (hcont₁ p.1) (hcont₂ p.1)
      (hnn₁ p.1) (hnn₂ p.1) (hbdd₁ p.1) (hbdd₂ p.1) (hm₁ p.1) (hm₂ p.1)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  exact tame_of_eventually_geomSeq hraw0 hrawm hq (hp.mono fun k hk => not_lt.mp hk)

/-! ### 3.4 Shared `UnifiedWorld` independence, moment bounds, and two-phase Cox helpers -/

/-- Switch-process coordinates of `HyperCoord H R`, disjoint from all macro fields and per-regime
hyperparameters. -/
def isSwitchCoord : HyperCoord H R → Prop
  | .swHostRateG _ | .swHostCells _ | .swLinkRateG _ _ | .swLinkCells _ _
  | .swChannelRateG | .swChannelCells | .swTargetRateG | .swTargetCells => True
  | _ => False

private abbrev NonSwSpace (H : Type) (R : ℕ) :=
  (c : ({c : HyperCoord H R | ¬ isSwitchCoord c} : Set (HyperCoord H R))) → c.1.Val

private abbrev SwSpace (H : Type) (R : ℕ) :=
  (c : ({c : HyperCoord H R | isSwitchCoord c} : Set (HyperCoord H R))) → c.1.Val

private theorem indepFun_nonSwitch_switch {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : HyperSpace H R → α} {g : HyperSpace H R → β}
    {f' : NonSwSpace H R → α} {g' : SwSpace H R → β}
    (hf_eq : ∀ θ, f θ = f' fun c => θ c.1) (hg_eq : ∀ θ, g θ = g' fun c => θ c.1)
    (hf' : Measurable f') (hg' : Measurable g') :
    IndepFun f g (hyperMeasure (H := H) (R := R)) := by
  have hind_all : iIndepFun (fun (c : HyperCoord H R) (θ : HyperSpace H R) => θ c)
      (hyperMeasure (H := H) (R := R)) :=
    iIndepFun_infinitePi (P := hyperCoordLaw (H := H) (R := R))
      (X := fun _ x => x) (fun _ => measurable_id)
  have hdisj : Disjoint {c : HyperCoord H R | ¬ isSwitchCoord c}
      {c : HyperCoord H R | isSwitchCoord c} :=
    Set.disjoint_left.mpr fun _ h1 h2 => h1 h2
  have hind := hind_all.indepFun_set _ _ hdisj (fun c => measurable_pi_apply c)
  have hcomp := hind.comp hf' hg'
  have hfe : f' ∘ (fun θ (c : ({c : HyperCoord H R | ¬ isSwitchCoord c} : Set _)) => θ c.1) = f :=
    funext fun θ => (hf_eq θ).symm
  have hge : g' ∘ (fun θ (c : ({c : HyperCoord H R | isSwitchCoord c} : Set _)) => θ c.1) = g :=
    funext fun θ => (hg_eq θ).symm
  rwa [hfe, hge] at hcomp

private def swEval (c : HyperCoord H R) (hc : isSwitchCoord c) (s : SwSpace H R) : c.Val :=
  s ⟨c, hc⟩

private theorem measurable_swEval (c : HyperCoord H R) (hc : isSwitchCoord c) :
    Measurable (swEval c hc) :=
  measurable_pi_apply (⟨c, hc⟩ : ({c : HyperCoord H R | isSwitchCoord c} : Set _))

private def nonSwEval (c : HyperCoord H R) (hc : ¬ isSwitchCoord c) (s : NonSwSpace H R) :
    c.Val :=
  s ⟨c, hc⟩

private theorem measurable_nonSwEval (c : HyperCoord H R) (hc : ¬ isSwitchCoord c) :
    Measurable (nonSwEval c hc) :=
  measurable_pi_apply (⟨c, hc⟩ : ({c : HyperCoord H R | ¬ isSwitchCoord c} : Set _))

private theorem hasLaw_hyperEval (c : HyperCoord H R) :
    HasLaw (fun θ : HyperSpace H R => θ c) (hyperCoordLaw c) hyperMeasure :=
  ⟨(measurable_pi_apply c).aemeasurable, Measure.infinitePi_map_eval hyperCoordLaw c⟩

private theorem hasLaw_dynEval (c : DynCoord H R) :
    HasLaw (fun ω : DynSpace H R => ω c) (dynCoordLaw c) dynMeasure :=
  ⟨(measurable_pi_apply c).aemeasurable, Measure.infinitePi_map_eval dynCoordLaw c⟩

private theorem lintegral_ofReal_mul_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_m : Measurable f)
    (hf2 : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ < ⊤)
    (hg2 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ < ⊤) :
    ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ < ⊤ := by
  have hle : ∀ x, ENNReal.ofReal (f x * g x)
      ≤ ENNReal.ofReal (f x ^ 2) + ENNReal.ofReal (g x ^ 2) := fun x => by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f x - g x)])
  have hm : Measurable fun x => ENNReal.ofReal (f x ^ 2) := by fun_prop
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_add_left hm]
  exact ENNReal.add_lt_top.mpr ⟨hf2, hg2⟩

private theorem lintegral_ofReal_mul_le_sq_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_m : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ
      ≤ (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) + ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
  have hle : ∀ x, ENNReal.ofReal (f x * g x)
      ≤ ENNReal.ofReal (f x ^ 2) + ENNReal.ofReal (g x ^ 2) := fun x => by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f x - g x)])
  have hm : Measurable fun x => ENNReal.ofReal (f x ^ 2) := by fun_prop
  refine (lintegral_mono hle).trans_eq ?_
  exact lintegral_add_left hm (fun x => ENNReal.ofReal (g x ^ 2))

private theorem lintegral_logNorm_hasLaw_pow_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : HasLaw g (gaussianReal 0 1) μ) (loc σ : ℝ) (p : ℕ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (loc + σ * g x) ^ p) ∂μ
      = ENNReal.ofReal (Real.exp ((p : ℝ) * loc + ((p : ℝ) * σ) ^ 2 / 2)) := by
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (loc + σ * z) ^ p) := by fun_prop
  rw [hg.lintegral_comp hm.aemeasurable, logNorm_lintegral_pow_eq]

private theorem lintegral_logNorm_hasLaw_pow_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : HasLaw g (gaussianReal 0 1) μ) (loc σ : ℝ) (p : ℕ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (loc + σ * g x) ^ p) ∂μ < ⊤ := by
  rw [lintegral_logNorm_hasLaw_pow_eq hg loc σ p]
  exact ENNReal.ofReal_lt_top

section PopulationScores
set_option linter.concreteInstances false
variable [population : WorldPrior ℝ]

private theorem lintegral_exp_xiNet_pow_lt_top (h : H) (a : ℝ) (p : ℕ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) h) ^ p)
      ∂hyperMeasure < ⊤ := by
  have hrew : ∀ θ : HyperSpace H R,
      Real.exp (a * PathSample.xiNet (extractHyper θ) h) ^ p
        = Real.exp (0 + ((p : ℝ) * a * population.sharedNetwork) * θ .xiGlobalNet)
          * Real.exp (0 + ((p : ℝ) * a * population.privateNetwork) * θ (.xiHostNet h)) := fun θ => by
    show Real.exp (a * (population.sharedNetwork * θ .xiGlobalNet + population.privateNetwork * θ (.xiHostNet h))) ^ p = _
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1; ring
  simp_rw [hrew]
  refine lintegral_ofReal_mul_lt_top
    (by fun_prop : Measurable fun θ : HyperSpace H R =>
      Real.exp (0 + (p : ℝ) * a * population.sharedNetwork * θ .xiGlobalNet)) ?_ ?_
  · exact lintegral_logNorm_hasLaw_pow_lt_top (hasLaw_hyperEval .xiGlobalNet) _ _ 2
  · exact lintegral_logNorm_hasLaw_pow_lt_top (hasLaw_hyperEval (.xiHostNet h)) _ _ 2

private theorem lintegral_exp_xiPairNet_pow_lt_top (i j : H) (a : ℝ) (p : ℕ) :
    ∫⁻ θ : HyperSpace H R,
      ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j) ^ p)
      ∂hyperMeasure < ⊤ := by
  have hle : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j) ^ p)
        ≤ ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) i) ^ p)
          + ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) j) ^ p) := fun θ => by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.xiPairNet
    rcases max_choice (PathSample.xiNet (extractHyper θ) i)
        (PathSample.xiNet (extractHyper θ) j) with hmax | hmax
    · rw [hmax]; linarith [pow_nonneg (Real.exp_pos (a * PathSample.xiNet (extractHyper θ) j)).le p]
    · rw [hmax]; linarith [pow_nonneg (Real.exp_pos (a * PathSample.xiNet (extractHyper θ) i)).le p]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  have hm : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) i) ^ p) := by
    show Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (a * (population.sharedNetwork * θ .xiGlobalNet + population.privateNetwork * θ (.xiHostNet i))) ^ p)
    fun_prop
  rw [lintegral_add_left hm]
  exact ENNReal.add_lt_top.mpr
    ⟨lintegral_exp_xiNet_pow_lt_top i a p, lintegral_exp_xiNet_pow_lt_top j a p⟩

end PopulationScores

private theorem lintegral_macro_logNorm_le {A : HyperSpace H R → ℝ}
    (hAm : Measurable A)
    {g : HyperSpace H R → ℝ} (hg : HasLaw g (gaussianReal 0 1) hyperMeasure)
    (loc σ : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (A θ * Real.exp (loc + σ * g θ)) ∂hyperMeasure
      ≤ (∫⁻ θ, ENNReal.ofReal (A θ ^ 2) ∂hyperMeasure)
        + ENNReal.ofReal (Real.exp (2 * loc + (2 * σ) ^ 2 / 2)) := by
  refine (lintegral_ofReal_mul_le_sq_add hAm).trans_eq ?_
  congr 1
  simpa using lintegral_logNorm_hasLaw_pow_eq hg loc σ 2

section PopulationPaths
set_option linter.concreteInstances false
variable [population : WorldPrior ℝ]

private theorem measurable_hostGP_uncurry (h : H) (idx : HostGP) :
    Measurable fun p : HyperSpace H R × Time => PathSample.hostGP (extractHyper p.1) h idx p.2 := by
  show Measurable fun p : HyperSpace H R × Time =>
    stationaryPath 1 1 (p.1 (.hostModGP h idx))
      (p.2 / Real.exp (Real.log population.hostModulationTime.median + population.hostModulationTime.logSd * p.1 (.hostModTimeG h idx)))
  have h1 : Measurable fun p : HyperSpace H R × Time => p.1 (.hostModGP h idx) :=
    (measurable_pi_apply (HyperCoord.hostModGP h idx)).comp measurable_fst
  have h2 : Measurable fun p : HyperSpace H R × Time =>
      p.2 / Real.exp (Real.log population.hostModulationTime.median + population.hostModulationTime.logSd * p.1 (.hostModTimeG h idx)) := by fun_prop
  exact (measurable_stationaryPath_uncurry 1 1).comp (h1.prodMk h2)

private theorem measurable_linkGP_uncurry (i j : H) (idx : LinkGP) :
    Measurable fun p : HyperSpace H R × Time =>
      PathSample.linkGP (extractHyper p.1) i j idx p.2 := by
  show Measurable fun p : HyperSpace H R × Time =>
    stationaryPath 1 1 (p.1 (.linkModGP i j idx))
      (p.2 / Real.exp (Real.log population.linkModulationTime.median + population.linkModulationTime.logSd * p.1 (.linkModTimeG i j idx)))
  have h1 : Measurable fun p : HyperSpace H R × Time => p.1 (.linkModGP i j idx) :=
    (measurable_pi_apply (HyperCoord.linkModGP i j idx)).comp measurable_fst
  have h2 : Measurable fun p : HyperSpace H R × Time =>
      p.2 / Real.exp (Real.log population.linkModulationTime.median + population.linkModulationTime.logSd * p.1 (.linkModTimeG i j idx)) := by fun_prop
  exact (measurable_stationaryPath_uncurry 1 1).comp (h1.prodMk h2)

private theorem measurable_chGP_uncurry :
    Measurable fun p : HyperSpace H R × Time => PathSample.chGP (extractHyper p.1) p.2 := by
  show Measurable fun p : HyperSpace H R × Time =>
    stationaryPath 1 1 (p.1 .chModGP)
      (p.2 / Real.exp (Real.log population.channelModulationTime.median + population.channelModulationTime.logSd * p.1 .chModTimeG))
  have h1 : Measurable fun p : HyperSpace H R × Time => p.1 .chModGP :=
    (measurable_pi_apply (HyperCoord.chModGP (H := H) (R := R))).comp measurable_fst
  have h2 : Measurable fun p : HyperSpace H R × Time =>
      p.2 / Real.exp (Real.log population.channelModulationTime.median + population.channelModulationTime.logSd * p.1 .chModTimeG) := by fun_prop
  exact (measurable_stationaryPath_uncurry 1 1).comp (h1.prodMk h2)

private theorem continuous_hostGP (h : H) (idx : HostGP) (θ : HyperSpace H R) :
    Continuous (PathSample.hostGP (extractHyper θ) h idx) :=
  (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)

private theorem continuous_linkGP (i j : H) (idx : LinkGP) (θ : HyperSpace H R) :
    Continuous (PathSample.linkGP (extractHyper θ) i j idx) :=
  (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)

private theorem continuous_chGP (θ : HyperSpace H R) :
    Continuous (PathSample.chGP (extractHyper θ)) :=
  (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)

end PopulationPaths

private theorem continuous_softmaxLoad_fin2 {a : Time → Fin 2 → ℝ}
    (ha0 : Continuous fun t => a t 0) (ha1 : Continuous fun t => a t 1) (k : Fin 2) :
    Continuous fun t => softmaxLoad (a t) k := by
  unfold softmaxLoad
  simp_rw [Fin.sum_univ_two]
  have hnum : Continuous fun t => Real.exp (a t k) := by
    fin_cases k
    · exact Real.continuous_exp.comp ha0
    · exact Real.continuous_exp.comp ha1
  exact hnum.div (continuous_const.add ((Real.continuous_exp.comp ha0).add
    (Real.continuous_exp.comp ha1))) fun t => by
      have := Real.exp_pos (a t 0); have := Real.exp_pos (a t 1); linarith

private theorem measurable_softmaxLoad_fin2 {α : Type*} [MeasurableSpace α] {a : α → Fin 2 → ℝ}
    (ha0 : Measurable fun x => a x 0) (ha1 : Measurable fun x => a x 1) (k : Fin 2) :
    Measurable fun x => softmaxLoad (a x) k := by
  unfold softmaxLoad
  simp_rw [Fin.sum_univ_two]
  have hnum : Measurable fun x => Real.exp (a x k) := by
    fin_cases k
    · exact ha0.exp
    · exact ha1.exp
  exact hnum.div (measurable_const.add (ha0.exp.add ha1.exp))

/-- Shared two-phase hyper-exponential Cox tameness wrapper on `UnifiedWorld`: reduces any of the
eight `UnifiedWorld` Cox processes directly to `switchedCoxRaw_ae_tame`, yielding both a.s. tameness
of `switchedCoxRaw` and a.s. equality `switchedCox = switchedCoxRaw`. -/
private theorem unified_twoPhase_ae_tame
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    {sw' : SwSpace H R → Time → ℝ} {lamSw' : SwSpace H R → ℝ}
    (hsw_eq : ∀ θ, sw θ = sw' fun c => θ c.1)
    (hlam_eq : ∀ θ, lamSw θ = lamSw' fun c => θ c.1)
    (hsw0 : ∀ θ, sw θ 0 = 0) (hswm : ∀ θ, Monotone (sw θ))
    (hsw_rc : ∀ θ t, ContinuousWithinAt (sw θ) (Set.Ici t) t)
    (hsw'_rc : ∀ s t, ContinuousWithinAt (sw' s) (Set.Ici t) t)
    (hsw'_m : ∀ t, Measurable fun s => sw' s t)
    (hlam_nn : ∀ θ, 0 ≤ lamSw θ) (hlam'_m : Measurable lamSw')
    {load : HyperSpace H R → ℤ → Time → ℝ}
    (hload_cont : ∀ θ m, Continuous (load θ m))
    (hload_nn : ∀ θ m u, 0 ≤ load θ m u)
    {cap : ℝ} (hcap : cap ∈ Set.Ioo (0 : ℝ) 1)
    (hload_le : ∀ θ m u, load θ m u ≤ cap)
    (hload_m : ∀ m, Measurable fun p : HyperSpace H R × Time => load p.1 m p.2)
    {mean₁ mean₂ : HyperSpace H R → ℤ → ℝ}
    {mean₁' mean₂' : NonSwSpace H R → ℤ → ℝ}
    (hm₁_eq : ∀ θ m, mean₁ θ m = mean₁' (fun c => θ c.1) m)
    (hm₂_eq : ∀ θ m, mean₂ θ m = mean₂' (fun c => θ c.1) m)
    (hm₁_pos : ∀ θ m, 0 < mean₁ θ m) (hm₂_pos : ∀ θ m, 0 < mean₂ θ m)
    (hm₁'_m : ∀ m, Measurable fun s => mean₁' s m)
    (hm₂'_m : ∀ m, Measurable fun s => mean₂' s m)
    {C : ℝ≥0∞} (hC_top : C ≠ ⊤)
    (hC_bound : ∀ m : ℤ, ∫⁻ θ, ENNReal.ofReal (mean₁ θ m + mean₂ θ m) ∂hyperMeasure ≤ C)
    {w : HyperSpace H R → ℤ → ℝ}
    (hw_pos : ∀ θ m, 0 < w θ m) (hw_lt : ∀ θ m, w θ m < 1)
    (hw_m : ∀ m, Measurable fun θ => w θ m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind_cell : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) dynMeasure)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) dynMeasure)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) dynMeasure) :
    let r₁ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
      w θ m * load θ m t / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m)
    let r₂ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
      (1 - w θ m) * load θ m t / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m)
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (switchedCoxRaw (sw p.1) (lamSw p.1) (r₁ p.1) (r₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)))) ∧
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      switchedCox (sw p.1) (lamSw p.1) (r₁ p.1) (r₂ p.1) (mean₁ p.1) (mean₂ p.1)
          (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
        = switchedCoxRaw (sw p.1) (lamSw p.1) (r₁ p.1) (r₂ p.1) (mean₁ p.1) (mean₂ p.1)
            (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))) := by
  intro r₁ r₂
  have hμ_pos : ∀ θ m, 0 < w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m := fun θ m =>
    add_pos (mul_pos (hw_pos θ m) (hm₁_pos θ m))
      (mul_pos (sub_pos.mpr (hw_lt θ m)) (hm₂_pos θ m))
  have hsw_m : ∀ t, Measurable fun θ => sw θ t := fun t => by
    have : (fun θ => sw θ t) = (fun s => sw' s t) ∘ fun θ c => θ c.1 :=
      funext fun θ => congrFun (hsw_eq θ) t
    rw [this]
    exact (hsw'_m t).comp (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)
  have hlam_m : Measurable lamSw := by
    have : lamSw = lamSw' ∘ fun θ c => θ c.1 := funext hlam_eq
    rw [this]
    exact hlam'_m.comp (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)
  have hmean₁_m : ∀ m, Measurable fun θ => mean₁ θ m := fun m => by
    have : (fun θ => mean₁ θ m) = (fun s => mean₁' s m) ∘ fun θ c => θ c.1 :=
      funext fun θ => hm₁_eq θ m
    rw [this]
    exact (hm₁'_m m).comp (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)
  have hmean₂_m : ∀ m, Measurable fun θ => mean₂ θ m := fun m => by
    have : (fun θ => mean₂ θ m) = (fun s => mean₂' s m) ∘ fun θ c => θ c.1 :=
      funext fun θ => hm₂_eq θ m
    rw [this]
    exact (hm₂'_m m).comp (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)
  have hcont₁ : ∀ θ m, Continuous (r₁ θ m) := fun θ m =>
    (continuous_const.mul (hload_cont θ m)).div_const _
  have hcont₂ : ∀ θ m, Continuous (r₂ θ m) := fun θ m =>
    (continuous_const.mul (hload_cont θ m)).div_const _
  have hnn₁ : ∀ θ m u, 0 ≤ r₁ θ m u := fun θ m u =>
    div_nonneg (mul_nonneg (hw_pos θ m).le (hload_nn θ m u)) (hμ_pos θ m).le
  have hnn₂ : ∀ θ m u, 0 ≤ r₂ θ m u := fun θ m u =>
    div_nonneg (mul_nonneg (sub_pos.mpr (hw_lt θ m)).le (hload_nn θ m u)) (hμ_pos θ m).le
  have hbdd₁ : ∀ θ m u,
      r₁ θ m u ≤ w θ m * cap / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m) :=
    fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_le θ m u) (hw_pos θ m).le) (hμ_pos θ m).le
  have hbdd₂ : ∀ θ m u,
      r₂ θ m u ≤ (1 - w θ m) * cap / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m) :=
    fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_le θ m u) (sub_pos.mpr (hw_lt θ m)).le) (hμ_pos θ m).le
  have hrate₁_m : ∀ m, Measurable fun p : HyperSpace H R × Time => r₁ p.1 m p.2 := fun m =>
    (((hw_m m).comp measurable_fst).mul (hload_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hmean₁_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hmean₂_m m).comp measurable_fst)))
  have hrate₂_m : ∀ m, Measurable fun p : HyperSpace H R × Time => r₂ p.1 m p.2 := fun m =>
    ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul (hload_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hmean₁_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hmean₂_m m).comp measurable_fst)))
  have hload_tot : ∀ θ m u, mean₁ θ m * r₁ θ m u + mean₂ θ m * r₂ θ m u ≤ cap := fun θ m u => by
    have hne := (hμ_pos θ m).ne'
    have heq : mean₁ θ m * r₁ θ m u + mean₂ θ m * r₂ θ m u = load θ m u := by
      dsimp only [r₁, r₂]
      rw [mul_div_assoc', mul_div_assoc', ← add_div,
        show mean₁ θ m * (w θ m * load θ m u) + mean₂ θ m * ((1 - w θ m) * load θ m u)
          = (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m) * load θ m u by ring,
        mul_div_cancel_left₀ _ hne]
    rw [heq]
    exact hload_le θ m u
  have hind_sw : ∀ (m : ℤ) (T : ℝ), 0 < T →
      IndepFun (fun θ => ENNReal.ofReal (mean₁ θ m + mean₂ θ m))
        (fun θ => volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw θ) (lamSw θ) u = m}) hyperMeasure :=
    fun m T _ => indepFun_nonSwitch_switch
      (f' := fun s => ENNReal.ofReal (mean₁' s m + mean₂' s m))
      (g' := fun s => volume {u ∈ Set.Ioc (-T) 0 | regimeIdx (sw' s) (lamSw' s) u = m})
      (fun θ => by rw [hm₁_eq, hm₂_eq])
      (fun θ => by rw [hsw_eq, hlam_eq])
      (ENNReal.measurable_ofReal.comp ((hm₁'_m m).add (hm₂'_m m)))
      (measurable_dwellVolume hsw'_m hsw'_rc hlam'_m m T)
  have htame : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (switchedCoxRaw (sw p.1) (lamSw p.1) (r₁ p.1) (r₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))) :=
    switchedCoxRaw_ae_tame hsw0 hswm hsw_rc hsw_m hlam_nn hlam_m hcont₁ hcont₂ hnn₁ hnn₂
      hbdd₁ hbdd₂ hrate₁_m hrate₂_m (fun θ m => (hm₁_pos θ m).le) (fun θ m => (hm₂_pos θ m).le)
      hmean₁_m hmean₂_m hcap hload_tot hC_top hC_bound hind_sw hcell₁_m hcell₂_m hind_cell
      hlaw₁ hlaw₂
  refine ⟨htame, ?_⟩
  filter_upwards [htame] with p hp
  exact switchedCox_eq_raw hp
    (switchedCoxRaw_monotone (hsw0 p.1) (hswm p.1) (hlam_nn p.1) (hcont₁ p.1)
      (hcont₂ p.1) (hnn₁ p.1) (hnn₂ p.1) (hbdd₁ p.1) (hbdd₂ p.1)
      (fun m => (hm₁_pos p.1 m).le) (fun m => (hm₂_pos p.1 m).le)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _))

/-! ### 3.5 Raw Cox paths and a.s. tameness for all eight `UnifiedWorld` processes -/

section RawQueues
set_option linter.concreteInstances false
variable [population : WorldPrior ℝ]

/-- Raw (untamed) host OS scheduling pause path matching `PathSample.hostPaused`. -/
def hostPausedRaw (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) : Time → ℝ :=
  let r₁ : ℤ → Time → ℝ := fun m t =>
    let w := PathSample.hostPauseWeight θ h m
    let μ := w * PathSample.hostPauseMean₁ θ h m + (1 - w) * PathSample.hostPauseMean₂ θ h m
    w * PathSample.hostBlockLoad θ h m t 0 / μ
  let r₂ : ℤ → Time → ℝ := fun m t =>
    let w := PathSample.hostPauseWeight θ h m
    let μ := w * PathSample.hostPauseMean₁ θ h m + (1 - w) * PathSample.hostPauseMean₂ θ h m
    (1 - w) * PathSample.hostBlockLoad θ h m t 0 / μ
  switchedCoxRaw (θ (.swHostCells h)) (PathSample.hostSwRate θ h) r₁ r₂
    (PathSample.hostPauseMean₁ θ h) (PathSample.hostPauseMean₂ θ h)
    (fun m => ω (.hostPauseCells h 0 m)) (fun m => ω (.hostPauseCells h 1 m))

/-- Raw (untamed) host shared-medium storm path matching `PathSample.mediumStorm`. -/
def mediumStormRaw (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) : Time → ℝ :=
  let r₁ : ℤ → Time → ℝ := fun m t =>
    let w := PathSample.hostStormWeight θ h m
    let μ := w * PathSample.hostStormMean₁ θ h m + (1 - w) * PathSample.hostStormMean₂ θ h m
    w * PathSample.hostBlockLoad θ h m t 1 / μ
  let r₂ : ℤ → Time → ℝ := fun m t =>
    let w := PathSample.hostStormWeight θ h m
    let μ := w * PathSample.hostStormMean₁ θ h m + (1 - w) * PathSample.hostStormMean₂ θ h m
    (1 - w) * PathSample.hostBlockLoad θ h m t 1 / μ
  switchedCoxRaw (θ (.swHostCells h)) (PathSample.hostSwRate θ h) r₁ r₂
    (PathSample.hostStormMean₁ θ h) (PathSample.hostStormMean₂ θ h)
    (fun m => ω (.hostStormCells h 0 m)) (fun m => ω (.hostStormCells h 1 m))

/-- Raw (untamed) directed-link FIFO pause path matching `PathSample.linkPaused`. -/
def linkPausedRaw (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) : Time → ℝ :=
  let r₁ : ℤ → Time → ℝ := fun m t =>
    let w := PathSample.linkPauseWeight θ i j m
    let μ := w * PathSample.linkPauseMean₁ θ i j m + (1 - w) * PathSample.linkPauseMean₂ θ i j m
    w * PathSample.linkBlockLoad θ i j m t 0 / μ
  let r₂ : ℤ → Time → ℝ := fun m t =>
    let w := PathSample.linkPauseWeight θ i j m
    let μ := w * PathSample.linkPauseMean₁ θ i j m + (1 - w) * PathSample.linkPauseMean₂ θ i j m
    (1 - w) * PathSample.linkBlockLoad θ i j m t 0 / μ
  switchedCoxRaw (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) r₁ r₂
    (PathSample.linkPauseMean₁ θ i j) (PathSample.linkPauseMean₂ θ i j)
    (fun m => ω (.linkPauseCells i j 0 m)) (fun m => ω (.linkPauseCells i j 1 m))

/-- Raw (untamed) directed-link burst outage path matching `PathSample.outage`. -/
def outageRaw (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) : Time → ℝ :=
  let r₁ : ℤ → Time → ℝ := fun m t =>
    let w := PathSample.outageWeight θ i j m
    let μ := w * PathSample.outageMean₁ θ i j m + (1 - w) * PathSample.outageMean₂ θ i j m
    w * PathSample.linkBlockLoad θ i j m t 1 / μ
  let r₂ : ℤ → Time → ℝ := fun m t =>
    let w := PathSample.outageWeight θ i j m
    let μ := w * PathSample.outageMean₁ θ i j m + (1 - w) * PathSample.outageMean₂ θ i j m
    (1 - w) * PathSample.linkBlockLoad θ i j m t 1 / μ
  switchedCoxRaw (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) r₁ r₂
    (PathSample.outageMean₁ θ i j) (PathSample.outageMean₂ θ i j)
    (fun m => ω (.outageCells i j 0 m)) (fun m => ω (.outageCells i j 1 m))

/-- Raw (untamed) directed-link storm-gated burst loss path matching `PathSample.stormLoss`. -/
def stormLossRaw (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) : Time → ℝ :=
  let load := PathSample.lossLoadAt θ i j
  let d₁ := PathSample.lossMean₁ θ i j
  let d₂ := PathSample.lossMean₂ θ i j
  let w := PathSample.lossWeight θ i j
  let r₁ : ℤ → Time → ℝ := fun m t => w m * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  let r₂ : ℤ → Time → ℝ := fun m t => (1 - w m) * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  switchedCoxRaw (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) r₁ r₂ d₁ d₂
    (fun m => ω (.stormLossCells i j 0 m)) (fun m => ω (.stormLossCells i j 1 m))

/-- Raw (untamed) shared-RF-channel storm path matching `PathSample.channelStorm`. -/
def channelStormRaw (θ : HyperPaths H R) (ω : DynPaths H R) : Time → ℝ :=
  let load := PathSample.channelLoadAt θ
  let d₁ := PathSample.channelMean₁ θ
  let d₂ := PathSample.channelMean₂ θ
  let w := PathSample.channelWeight θ
  let r₁ : ℤ → Time → ℝ := fun m t => w m * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  let r₂ : ℤ → Time → ℝ := fun m t => (1 - w m) * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  switchedCoxRaw (θ .swChannelCells) (PathSample.chSwRate θ) r₁ r₂ d₁ d₂
    (fun m => ω (.chStormCells 0 m)) (fun m => ω (.chStormCells 1 m))

/-- Link-layer head-of-line work before the backlog guard. -/
def macHolPausedRaw (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) : Time → ℝ :=
  let rate := fun m (_ : Time) => PathSample.macHolLoad θ i j m / (2 * PathSample.macHolMean θ i j m)
  switchedCoxRaw (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) rate rate
    (PathSample.macHolMean θ i j) (PathSample.macHolMean θ i j)
    (fun m => ω (.macHolCells i j 0 m)) (fun m => ω (.macHolCells i j 1 m))

/-- Device timestamp-bias work before the backlog guard. -/
def devBiasEpRaw (θ : HyperPaths H R) (ω : DynPaths H R) (dep : Deployment H R)
    (x : Option (Fin R)) : Time → ℝ :=
  let h := PathSample.devHost dep x
  let rate := fun m (_ : Time) => PathSample.devBiasLoad θ dep x m / (2 * PathSample.devBiasMean θ x m)
  switchedCoxRaw (θ (.swHostCells h)) (PathSample.hostSwRate θ h) rate rate
    (PathSample.devBiasMean θ x) (PathSample.devBiasMean θ x)
    (fun m => ω (.devBiasCells x 0 m)) (fun m => ω (.devBiasCells x 1 m))

end RawQueues

section PopulationLoads
set_option linter.concreteInstances false
variable [population : WorldPrior ℝ]

private theorem network_measurable (i : H) :
    Measurable fun p : HyperSpace H R × Time => PathSample.xiNet (extractHyper p.1) i :=
  (measurable_const.mul ((measurable_pi_apply
    (HyperCoord.xiGlobalNet (H := H) (R := R))).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply
      (HyperCoord.xiHostNet i (R := R))).comp measurable_fst))

theorem continuous_hostBlockLoad (h : H) (θ : HyperSpace H R) (m : ℤ) (k : Fin 2) :
    Continuous fun t => PathSample.hostBlockLoad (extractHyper θ) h m t k := by
  unfold PathSample.hostBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2 ?_ ?_ k)
  · simp only [↓reduceIte]
    exact continuous_const.add
      (continuous_const.mul (Streaming.continuous_tanh.comp (continuous_hostGP h 0 θ)))
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    exact continuous_const.add
      (continuous_const.mul (Streaming.continuous_tanh.comp (continuous_hostGP h 1 θ)))

theorem measurable_hostBlockLoad (h : H) (m : ℤ) (k : Fin 2) :
    Measurable fun x : HyperSpace H R × Time =>
      PathSample.hostBlockLoad (extractHyper x.1) h m x.2 k := by
  have hz (i) : Measurable fun x : HyperSpace H R × Time => x.1 (.hostRegimeParam h i m) :=
    (measurable_pi_apply (HyperCoord.hostRegimeParam h i m : HyperCoord H R)).comp measurable_fst
  have hg (i) := Streaming.continuous_tanh.measurable.comp (measurable_hostGP_uncurry (R := R) h i)
  unfold PathSample.hostBlockLoad
  refine measurable_const.mul (measurable_softmaxLoad_fin2 ?_ ?_ k)
  · have hx : Measurable fun x : HyperSpace H R × Time => x.1 (.xiHostOs h) :=
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
    exact ((measurable_const.add (measurable_const.mul hx)).add
      (measurable_const.mul (hz HostDraw.pauseLoad))).add
      ((measurable_sigmoid.comp (measurable_const.mul (hz HostDraw.pauseModulation))).mul
        (hg HostGP.pause))
  · have hx : Measurable fun x : HyperSpace H R × Time => PathSample.xiNet (extractHyper x.1) h :=
      network_measurable h
    exact ((measurable_const.add (measurable_const.mul hx)).add
      (measurable_const.mul (hz HostDraw.stormLoad))).add
      ((measurable_sigmoid.comp (measurable_const.mul (hz HostDraw.stormModulation))).mul
        (hg HostGP.storm))

theorem hostBlockLoad_mem [support : TimingSupport population]
    (θ : HyperPaths H R) (h : H) (m : ℤ) (t : Time) (k : Fin 2) :
    PathSample.hostBlockLoad θ h m t k ∈ Set.Ioo (0 : ℝ) population.hostLoadCap := by
  have hc := (support.fractions population.hostLoadCap (by simp [WorldPrior.fractions])).1
  exact ⟨mul_pos hc (softmaxLoad_pos _ k), mul_lt_of_lt_one_right hc (softmaxLoad_lt_one _ k)⟩

theorem continuous_linkBlockLoad (i j : H) (θ : HyperSpace H R) (m : ℤ) (k : Fin 2) :
    Continuous fun t => PathSample.linkBlockLoad (extractHyper θ) i j m t k := by
  unfold PathSample.linkBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2 ?_ ?_ k)
  · simp only [↓reduceIte]
    exact continuous_const.add
      (continuous_const.mul (Streaming.continuous_tanh.comp (continuous_linkGP i j 0 θ)))
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    exact continuous_const.add
      (continuous_const.mul (Streaming.continuous_tanh.comp (continuous_linkGP i j 1 θ)))

theorem measurable_linkBlockLoad (i j : H) (m : ℤ) (k : Fin 2) :
    Measurable fun x : HyperSpace H R × Time =>
      PathSample.linkBlockLoad (extractHyper x.1) i j m x.2 k := by
  have hz (d) : Measurable fun x : HyperSpace H R × Time => x.1 (.linkRegimeParam i j d m) :=
    (measurable_pi_apply (HyperCoord.linkRegimeParam i j d m : HyperCoord H R)).comp measurable_fst
  have hg (d) := Streaming.continuous_tanh.measurable.comp (measurable_linkGP_uncurry (R := R) i j d)
  have hx : Measurable fun x : HyperSpace H R × Time =>
      PathSample.xiPairNet (extractHyper x.1) i j := (network_measurable i).max (network_measurable j)
  unfold PathSample.linkBlockLoad
  refine measurable_const.mul (measurable_softmaxLoad_fin2 ?_ ?_ k)
  · exact ((measurable_const.add (measurable_const.mul hx)).add
      (measurable_const.mul (hz LinkDraw.pauseLoad))).add
      ((measurable_sigmoid.comp (measurable_const.mul (hz LinkDraw.pauseModulation))).mul
        (hg LinkGP.pause))
  · exact ((measurable_const.add (measurable_const.mul hx)).add
      (measurable_const.mul (hz LinkDraw.outageLoad))).add
      ((measurable_sigmoid.comp (measurable_const.mul (hz LinkDraw.outageModulation))).mul
        (hg LinkGP.outage))

theorem linkBlockLoad_mem [support : TimingSupport population]
    (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) (k : Fin 2) :
    PathSample.linkBlockLoad θ i j m t k ∈ Set.Ioo (0 : ℝ) population.linkLoadCap := by
  have hc := (support.fractions population.linkLoadCap (by simp [WorldPrior.fractions])).1
  exact ⟨mul_pos hc (softmaxLoad_pos _ k), mul_lt_of_lt_one_right hc (softmaxLoad_lt_one _ k)⟩

theorem continuous_channelLoadAt (θ : HyperSpace H R) (m : ℤ) :
    Continuous (PathSample.channelLoadAt (extractHyper θ) m) :=
  continuous_const.mul (continuous_sigmoid.comp (continuous_const.add
    (continuous_const.mul (Streaming.continuous_tanh.comp (continuous_chGP θ)))))

theorem measurable_channelLoadAt (m : ℤ) :
    Measurable fun x : HyperSpace H R × Time =>
      PathSample.channelLoadAt (extractHyper x.1) m x.2 := by
  have hx : Measurable fun x : HyperSpace H R × Time => x.1 .xiChannel :=
    (measurable_pi_apply (HyperCoord.xiChannel : HyperCoord H R)).comp measurable_fst
  have hz (i) : Measurable fun x : HyperSpace H R × Time => x.1 (.chRegimeParam i m) :=
    (measurable_pi_apply (HyperCoord.chRegimeParam i m : HyperCoord H R)).comp measurable_fst
  exact measurable_const.mul (measurable_sigmoid.comp
    (((measurable_const.add (measurable_const.mul hx)).add (measurable_const.mul (hz .load))).add
      ((measurable_sigmoid.comp (measurable_const.mul (hz .modulation))).mul
        (Streaming.continuous_tanh.measurable.comp measurable_chGP_uncurry))))

theorem channelLoadAt_mem [support : TimingSupport population]
    (θ : HyperPaths H R) (m : ℤ) (t : Time) :
    PathSample.channelLoadAt θ m t ∈ Set.Ioo (0 : ℝ) population.channelLoadCap := by
  have hc := (support.fractions population.channelLoadCap (by simp [WorldPrior.fractions])).1
  exact ⟨mul_pos hc (sigmoid_pos _), mul_lt_of_lt_one_right hc (sigmoid_lt_one _)⟩

theorem measurable_channelWeight (m : ℤ) :
    Measurable fun θ : HyperSpace H R => PathSample.channelWeight (extractHyper θ) m :=
  measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul
    (measurable_pi_apply (HyperCoord.xiChannel : HyperCoord H R)))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.chRegimeParam ChannelDraw.mixture m : HyperCoord H R))))

theorem continuous_lossLoadAt (i j : H) (θ : HyperSpace H R) (m : ℤ) :
    Continuous (PathSample.lossLoadAt (extractHyper θ) i j m) :=
  continuous_const.mul (continuous_sigmoid.comp (continuous_const.add
    (continuous_const.mul (Streaming.continuous_tanh.comp (continuous_linkGP i j LinkGP.loss θ)))))

theorem measurable_lossLoadAt (i j : H) (m : ℤ) :
    Measurable fun x : HyperSpace H R × Time =>
      PathSample.lossLoadAt (extractHyper x.1) i j m x.2 := by
  have hz (d) : Measurable fun x : HyperSpace H R × Time => x.1 (.linkRegimeParam i j d m) :=
    (measurable_pi_apply (HyperCoord.linkRegimeParam i j d m : HyperCoord H R)).comp measurable_fst
  have hx : Measurable fun x : HyperSpace H R × Time =>
      PathSample.xiPairNet (extractHyper x.1) i j := (network_measurable i).max (network_measurable j)
  exact measurable_const.mul (measurable_sigmoid.comp
    (((measurable_const.add (measurable_const.mul hx)).add
      (measurable_const.mul (hz LinkDraw.lossLoad))).add
      ((measurable_sigmoid.comp (measurable_const.mul (hz LinkDraw.lossModulation))).mul
        (Streaming.continuous_tanh.measurable.comp (measurable_linkGP_uncurry i j LinkGP.loss)))))

theorem lossLoadAt_mem [support : TimingSupport population]
    (θ : HyperPaths H R) (i j : H) (m : ℤ) (t : Time) :
    PathSample.lossLoadAt θ i j m t ∈ Set.Ioo (0 : ℝ) population.lossLoadCap := by
  have hc := (support.fractions population.lossLoadCap (by simp [WorldPrior.fractions])).1
  exact ⟨mul_pos hc (sigmoid_pos _), mul_lt_of_lt_one_right hc (sigmoid_lt_one _)⟩

end PopulationLoads

private theorem iIndepFun_dynCells_pair {idx : Fin 2 → ℤ → DynCoord H R}
    (hval : ∀ ph m, (idx ph m).Val = Cells)
    (hinj : Function.Injective fun k : Fin 2 × ℤ => idx k.1 k.2)
    (cell₁ cell₂ : DynSpace H R → ℤ → Cells)
    (heq₁ : ∀ ω m, cell₁ ω m = cast (hval 0 m) (ω (idx 0 m)))
    (heq₂ : ∀ ω m, cell₂ ω m = cast (hval 1 m) (ω (idx 1 m)))
    (hcast_m : ∀ ph m, Measurable (fun x : (idx ph m).Val => cast (hval ph m) x)) :
    iIndepFun (fun (k : Fin 2 × ℤ) ω => if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
      dynMeasure := by
  have hpi : iIndepFun (fun (c : DynCoord H R) (ω : DynSpace H R) => ω c) dynMeasure :=
    iIndepFun_infinitePi (P := dynCoordLaw (H := H) (R := R))
      (X := fun _ x => x) (fun _ => measurable_id)
  have hcomp := (hpi.precomp hinj).comp
    (fun k : Fin 2 × ℤ => fun x : (idx k.1 k.2).Val => cast (hval k.1 k.2) x)
    (fun k => hcast_m k.1 k.2)
  have hfun : (fun k : Fin 2 × ℤ => (fun x : (idx k.1 k.2).Val => cast (hval k.1 k.2) x)
        ∘ fun ω : DynSpace H R => ω (idx k.1 k.2))
      = fun k ω => if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2 := by
    funext ⟨ph, m⟩ ω
    fin_cases ph
    · exact (heq₁ ω m).symm
    · exact (heq₂ ω m).symm
  rwa [hfun] at hcomp

private theorem lintegral_sum_macro_logNorm_bound {x : HyperSpace H R → ℝ}
    (hx : Measurable x) (hA2 : ∫⁻ θ, ENNReal.ofReal (Real.exp (x θ) ^ 2) ∂hyperMeasure < ⊤)
    (loc₁ loc₂ σ₁ σ₂ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (g₁ g₂ : HyperSpace H R → ℝ),
      HasLaw g₁ (gaussianReal 0 1) hyperMeasure → HasLaw g₂ (gaussianReal 0 1) hyperMeasure →
      ∫⁻ θ, ENNReal.ofReal
          (PathSample.logNorm (loc₁ + x θ) σ₁ (g₁ θ) +
            PathSample.logNorm (loc₂ + x θ) σ₂ (g₂ θ))
          ∂hyperMeasure ≤ C := by
  let A := fun θ => Real.exp (x θ)
  have hAm : Measurable A := hx.exp
  let I : ℝ≥0∞ := ∫⁻ θ, ENNReal.ofReal (A θ ^ 2) ∂hyperMeasure
  let C : ℝ≥0∞ := (I + ENNReal.ofReal (Real.exp (2 * loc₁ + (2 * σ₁) ^ 2 / 2)))
    + (I + ENNReal.ofReal (Real.exp (2 * loc₂ + (2 * σ₂) ^ 2 / 2)))
  refine ⟨C, ?_, fun g₁ g₂ hg₁ hg₂ => ?_⟩
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hA2.ne, ENNReal.ofReal_ne_top⟩,
      ENNReal.add_ne_top.mpr ⟨hA2.ne, ENNReal.ofReal_ne_top⟩⟩
  · have factor (θ : HyperSpace H R) (l σ g : ℝ) :
        PathSample.logNorm (l + x θ) σ g = A θ * Real.exp (l + σ * g) := by
      unfold PathSample.logNorm A
      rw [← Real.exp_add, add_comm l, add_assoc]
    simp_rw [factor]
    have hle : ∀ θ, ENNReal.ofReal
        (A θ * Real.exp (loc₁ + σ₁ * g₁ θ) + A θ * Real.exp (loc₂ + σ₂ * g₂ θ))
        ≤ ENNReal.ofReal (A θ * Real.exp (loc₁ + σ₁ * g₁ θ))
          + ENNReal.ofReal (A θ * Real.exp (loc₂ + σ₂ * g₂ θ)) := fun θ =>
      ENNReal.ofReal_add_le
    refine (lintegral_mono hle).trans ?_
    have hm1 : AEMeasurable (fun θ => ENNReal.ofReal (A θ * Real.exp (loc₁ + σ₁ * g₁ θ)))
        hyperMeasure :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (hAm.aemeasurable.mul ((aemeasurable_const.add (aemeasurable_const.mul
          hg₁.aemeasurable)).exp)))
    rw [lintegral_add_left' hm1]
    exact add_le_add (lintegral_macro_logNorm_le hAm hg₁ loc₁ σ₁)
      (lintegral_macro_logNorm_le hAm hg₂ loc₂ σ₂)

section PopulationTameness
set_option linter.concreteInstances false
variable [population : WorldPrior ℝ]

private def networkNonSw (h : H) (s : NonSwSpace H R) : ℝ :=
  population.sharedNetwork * nonSwEval .xiGlobalNet (by simp [isSwitchCoord]) s +
    population.privateNetwork * nonSwEval (.xiHostNet h) (by simp [isSwitchCoord]) s

private theorem measurable_networkNonSw (h : H) :
    Measurable (networkNonSw (R := R) h) :=
  (measurable_const.mul (measurable_nonSwEval .xiGlobalNet (by simp [isSwitchCoord]))).add
    (measurable_const.mul (measurable_nonSwEval (.xiHostNet h) (by simp [isSwitchCoord])))

private theorem measurable_networkScore (h : H) :
    Measurable fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h :=
  (measurable_const.mul (measurable_pi_apply (HyperCoord.xiGlobalNet : HyperCoord H R))).add
    (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostNet h : HyperCoord H R)))

variable [support : TimingSupport population]

/-- Almost-sure tameness of `hostPausedRaw` and a.s. equality `hostPaused = hostPausedRaw`. -/
theorem hostPausedRaw_ae_tame_and_eq (h : H) :
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (hostPausedRaw (extractHyper p.1) (extractDyn p.2) h)) ∧
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
        = hostPausedRaw (extractHyper p.1) (extractDyn p.2) h) := by
  let d := population.osPause
  let x := fun θ : HyperSpace H R => d.slope * θ (.xiHostOs h)
  have hx : Measurable x := measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R))
  have h2 : ∫⁻ θ, ENNReal.ofReal (Real.exp (x θ) ^ 2) ∂hyperMeasure < ⊤ := by
    simpa only [zero_add] using
      lintegral_logNorm_hasLaw_pow_lt_top (hasLaw_hyperEval (H := H) (R := R) (.xiHostOs h)) 0 d.slope 2
  obtain ⟨C, hC_top, hC_gen⟩ := lintegral_sum_macro_logNorm_bound hx h2
    (Real.log d.first) (Real.log d.second) d.logSd d.logSd
  have hC_bound (m : ℤ) :
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        (PathSample.hostPauseMean₁ (extractHyper θ) h m +
          PathSample.hostPauseMean₂ (extractHyper θ) h m) ∂hyperMeasure ≤ C :=
    hC_gen _ _ (hasLaw_hyperEval (.hostRegimeParam h HostDraw.pauseFirst m))
      (hasLaw_hyperEval (.hostRegimeParam h HostDraw.pauseSecond m))
  have hc := support.fractions population.hostLoadCap (by simp [WorldPrior.fractions])
  unfold PathSample.hostPaused hostPausedRaw
  exact unified_twoPhase_ae_tame (hcap := hc)
    (sw := fun θ => extractHyper θ (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (sw' := fun s => pausedPath (swEval (.swHostCells h) trivial s))
    (lamSw' := fun s => PathSample.logNorm (Real.log population.hostSwitchRate.median)
      population.hostSwitchRate.logSd
      (swEval (.swHostRateG h) trivial s))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _) (fun _ => pausedPath_rightContinuous _)
    (fun t => (measurable_pausedPath t).comp (measurable_swEval (.swHostCells h) trivial))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (((measurable_swEval (.swHostRateG h) trivial).const_mul _).const_add _).exp
    (load := fun θ m t => PathSample.hostBlockLoad (extractHyper θ) h m t 0)
    (fun θ m => continuous_hostBlockLoad h θ m 0)
    (fun θ m t => (hostBlockLoad_mem (extractHyper θ) h m t 0).1.le)
    (fun θ m t => (hostBlockLoad_mem (extractHyper θ) h m t 0).2.le)
    (fun m => measurable_hostBlockLoad h m 0)
    (mean₁ := fun θ => PathSample.hostPauseMean₁ (extractHyper θ) h)
    (mean₂ := fun θ => PathSample.hostPauseMean₂ (extractHyper θ) h)
    (mean₁' := fun s m => PathSample.logNorm
      (Real.log d.first + d.slope * nonSwEval (.xiHostOs h) (by simp [isSwitchCoord]) s)
      d.logSd (nonSwEval (.hostRegimeParam h HostDraw.pauseFirst m) (by simp [isSwitchCoord]) s))
    (mean₂' := fun s m => PathSample.logNorm
      (Real.log d.second + d.slope * nonSwEval (.xiHostOs h) (by simp [isSwitchCoord]) s)
      d.logSd (nonSwEval (.hostRegimeParam h HostDraw.pauseSecond m) (by simp [isSwitchCoord]) s))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (fun m => ((measurable_const.add (measurable_const.mul (measurable_nonSwEval (.xiHostOs h) (by simp [isSwitchCoord])))).add
      (measurable_const.mul (measurable_nonSwEval
        (.hostRegimeParam h HostDraw.pauseFirst m) (by simp [isSwitchCoord])))).exp)
    (fun m => ((measurable_const.add (measurable_const.mul (measurable_nonSwEval (.xiHostOs h) (by simp [isSwitchCoord])))).add
      (measurable_const.mul (measurable_nonSwEval
        (.hostRegimeParam h HostDraw.pauseSecond m) (by simp [isSwitchCoord])))).exp)
    hC_top hC_bound
    (w := fun θ => PathSample.hostPauseWeight (extractHyper θ) h)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.hostRegimeParam h HostDraw.pauseMix m : HyperCoord H R)))))
    (cell₁ := fun ω m => ω (.hostPauseCells h 0 m))
    (cell₂ := fun ω m => ω (.hostPauseCells h 1 m))
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 0 m))
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 1 m))
    (iIndepFun_dynCells_pair (idx := fun ph m => .hostPauseCells h ph m) (fun _ _ => rfl)
      (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => measurable_id))
    (fun m => hasLaw_dynEval (.hostPauseCells h 0 m))
    (fun m => hasLaw_dynEval (.hostPauseCells h 1 m))

theorem hostPausedRaw_ae_tame (h : H) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (hostPausedRaw (extractHyper p.1) (extractDyn p.2) h) :=
  (hostPausedRaw_ae_tame_and_eq h).1

theorem hostPaused_ae_eq_raw (h : H) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
        = hostPausedRaw (extractHyper p.1) (extractDyn p.2) h :=
  (hostPausedRaw_ae_tame_and_eq h).2

/-- Almost-sure tameness of `mediumStormRaw` and a.s. equality `mediumStorm = mediumStormRaw`. -/
theorem mediumStormRaw_ae_tame_and_eq (h : H) :
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (mediumStormRaw (extractHyper p.1) (extractDyn p.2) h)) ∧
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h
        = mediumStormRaw (extractHyper p.1) (extractDyn p.2) h) := by
  let d := population.mediumStorm
  let x := fun θ : HyperSpace H R => d.slope * PathSample.xiNet (extractHyper θ) h
  have hx : Measurable x := measurable_const.mul (measurable_networkScore h)
  have h2 : ∫⁻ θ, ENNReal.ofReal (Real.exp (x θ) ^ 2) ∂hyperMeasure < ⊤ := by
    exact lintegral_exp_xiNet_pow_lt_top h d.slope 2
  obtain ⟨C, hC_top, hC_gen⟩ := lintegral_sum_macro_logNorm_bound hx h2
    (Real.log d.first) (Real.log d.second) d.logSd d.logSd
  have hC_bound (m : ℤ) :
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        (PathSample.hostStormMean₁ (extractHyper θ) h m +
          PathSample.hostStormMean₂ (extractHyper θ) h m) ∂hyperMeasure ≤ C :=
    hC_gen _ _ (hasLaw_hyperEval (.hostRegimeParam h HostDraw.stormFirst m))
      (hasLaw_hyperEval (.hostRegimeParam h HostDraw.stormSecond m))
  have hc := support.fractions population.hostLoadCap (by simp [WorldPrior.fractions])
  unfold PathSample.mediumStorm mediumStormRaw
  exact unified_twoPhase_ae_tame (hcap := hc)
    (sw := fun θ => extractHyper θ (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (sw' := fun s => pausedPath (swEval (.swHostCells h) trivial s))
    (lamSw' := fun s => PathSample.logNorm (Real.log population.hostSwitchRate.median)
      population.hostSwitchRate.logSd
      (swEval (.swHostRateG h) trivial s))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _) (fun _ => pausedPath_rightContinuous _)
    (fun t => (measurable_pausedPath t).comp (measurable_swEval (.swHostCells h) trivial))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (((measurable_swEval (.swHostRateG h) trivial).const_mul _).const_add _).exp
    (load := fun θ m t => PathSample.hostBlockLoad (extractHyper θ) h m t 1)
    (fun θ m => continuous_hostBlockLoad h θ m 1)
    (fun θ m t => (hostBlockLoad_mem (extractHyper θ) h m t 1).1.le)
    (fun θ m t => (hostBlockLoad_mem (extractHyper θ) h m t 1).2.le)
    (fun m => measurable_hostBlockLoad h m 1)
    (mean₁ := fun θ => PathSample.hostStormMean₁ (extractHyper θ) h)
    (mean₂ := fun θ => PathSample.hostStormMean₂ (extractHyper θ) h)
    (mean₁' := fun s m => PathSample.logNorm
      (Real.log d.first + d.slope * networkNonSw h s)
      d.logSd (nonSwEval (.hostRegimeParam h HostDraw.stormFirst m) (by simp [isSwitchCoord]) s))
    (mean₂' := fun s m => PathSample.logNorm
      (Real.log d.second + d.slope * networkNonSw h s)
      d.logSd (nonSwEval (.hostRegimeParam h HostDraw.stormSecond m) (by simp [isSwitchCoord]) s))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (fun m => ((measurable_const.add (measurable_const.mul (measurable_networkNonSw h))).add
      (measurable_const.mul (measurable_nonSwEval
        (.hostRegimeParam h HostDraw.stormFirst m) (by simp [isSwitchCoord])))).exp)
    (fun m => ((measurable_const.add (measurable_const.mul (measurable_networkNonSw h))).add
      (measurable_const.mul (measurable_nonSwEval
        (.hostRegimeParam h HostDraw.stormSecond m) (by simp [isSwitchCoord])))).exp)
    hC_top hC_bound
    (w := fun θ => PathSample.hostStormWeight (extractHyper θ) h)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul (measurable_networkScore h))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.hostRegimeParam h HostDraw.stormMix m : HyperCoord H R)))))
    (cell₁ := fun ω m => ω (.hostStormCells h 0 m))
    (cell₂ := fun ω m => ω (.hostStormCells h 1 m))
    (fun m => measurable_pi_apply (DynCoord.hostStormCells h 0 m))
    (fun m => measurable_pi_apply (DynCoord.hostStormCells h 1 m))
    (iIndepFun_dynCells_pair (idx := fun ph m => .hostStormCells h ph m) (fun _ _ => rfl)
      (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => measurable_id))
    (fun m => hasLaw_dynEval (.hostStormCells h 0 m))
    (fun m => hasLaw_dynEval (.hostStormCells h 1 m))

theorem mediumStormRaw_ae_tame (h : H) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (mediumStormRaw (extractHyper p.1) (extractDyn p.2) h) :=
  (mediumStormRaw_ae_tame_and_eq h).1

theorem mediumStorm_ae_eq_raw (h : H) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h
        = mediumStormRaw (extractHyper p.1) (extractDyn p.2) h :=
  (mediumStormRaw_ae_tame_and_eq h).2

/-- Almost-sure tameness of `linkPausedRaw` and a.s. equality `linkPaused = linkPausedRaw`. -/
theorem linkPausedRaw_ae_tame_and_eq (i j : H) :
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (linkPausedRaw (extractHyper p.1) (extractDyn p.2) i j)) ∧
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j
        = linkPausedRaw (extractHyper p.1) (extractDyn p.2) i j) := by
  let d := population.linkPause
  let x := fun θ : HyperSpace H R => d.slope * PathSample.xiPairNet (extractHyper θ) i j
  have hx : Measurable x := measurable_const.mul ((measurable_networkScore i).max (measurable_networkScore j))
  have h2 : ∫⁻ θ, ENNReal.ofReal (Real.exp (x θ) ^ 2) ∂hyperMeasure < ⊤ := by
    exact lintegral_exp_xiPairNet_pow_lt_top i j d.slope 2
  obtain ⟨C, hC_top, hC_gen⟩ := lintegral_sum_macro_logNorm_bound hx h2
    (Real.log d.first) (Real.log d.second) d.logSd d.logSd
  have hC_bound (m : ℤ) :
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        (PathSample.linkPauseMean₁ (extractHyper θ) i j m +
          PathSample.linkPauseMean₂ (extractHyper θ) i j m) ∂hyperMeasure ≤ C :=
    hC_gen _ _ (hasLaw_hyperEval (.linkRegimeParam i j LinkDraw.pauseFirst m))
      (hasLaw_hyperEval (.linkRegimeParam i j LinkDraw.pauseSecond m))
  have hc := support.fractions population.linkLoadCap (by simp [WorldPrior.fractions])
  unfold PathSample.linkPaused linkPausedRaw
  exact unified_twoPhase_ae_tame (hcap := hc)
    (sw := fun θ => extractHyper θ (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (sw' := fun s => pausedPath (swEval (.swLinkCells i j) trivial s))
    (lamSw' := fun s => PathSample.logNorm (Real.log population.linkSwitchRate.median)
      population.linkSwitchRate.logSd
      (swEval (.swLinkRateG i j) trivial s))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _) (fun _ => pausedPath_rightContinuous _)
    (fun t => (measurable_pausedPath t).comp (measurable_swEval (.swLinkCells i j) trivial))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (((measurable_swEval (.swLinkRateG i j) trivial).const_mul _).const_add _).exp
    (load := fun θ m t => PathSample.linkBlockLoad (extractHyper θ) i j m t 0)
    (fun θ m => continuous_linkBlockLoad i j θ m 0)
    (fun θ m t => (linkBlockLoad_mem (extractHyper θ) i j m t 0).1.le)
    (fun θ m t => (linkBlockLoad_mem (extractHyper θ) i j m t 0).2.le)
    (fun m => measurable_linkBlockLoad i j m 0)
    (mean₁ := fun θ => PathSample.linkPauseMean₁ (extractHyper θ) i j)
    (mean₂ := fun θ => PathSample.linkPauseMean₂ (extractHyper θ) i j)
    (mean₁' := fun s m => PathSample.logNorm
      (Real.log d.first + d.slope * max (networkNonSw i s) (networkNonSw j s))
      d.logSd (nonSwEval (.linkRegimeParam i j LinkDraw.pauseFirst m) (by simp [isSwitchCoord]) s))
    (mean₂' := fun s m => PathSample.logNorm
      (Real.log d.second + d.slope * max (networkNonSw i s) (networkNonSw j s))
      d.logSd (nonSwEval (.linkRegimeParam i j LinkDraw.pauseSecond m) (by simp [isSwitchCoord]) s))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (fun m => ((measurable_const.add (measurable_const.mul ((measurable_networkNonSw i).max (measurable_networkNonSw j)))).add
      (measurable_const.mul (measurable_nonSwEval
        (.linkRegimeParam i j LinkDraw.pauseFirst m) (by simp [isSwitchCoord])))).exp)
    (fun m => ((measurable_const.add (measurable_const.mul ((measurable_networkNonSw i).max (measurable_networkNonSw j)))).add
      (measurable_const.mul (measurable_nonSwEval
        (.linkRegimeParam i j LinkDraw.pauseSecond m) (by simp [isSwitchCoord])))).exp)
    hC_top hC_bound
    (w := fun θ => PathSample.linkPauseWeight (extractHyper θ) i j)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.pauseMix m : HyperCoord H R)))))
    (cell₁ := fun ω m => ω (.linkPauseCells i j 0 m))
    (cell₂ := fun ω m => ω (.linkPauseCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.linkPauseCells i j 0 m))
    (fun m => measurable_pi_apply (DynCoord.linkPauseCells i j 1 m))
    (iIndepFun_dynCells_pair (idx := fun ph m => .linkPauseCells i j ph m) (fun _ _ => rfl)
      (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => measurable_id))
    (fun m => hasLaw_dynEval (.linkPauseCells i j 0 m))
    (fun m => hasLaw_dynEval (.linkPauseCells i j 1 m))

theorem linkPausedRaw_ae_tame (i j : H) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (linkPausedRaw (extractHyper p.1) (extractDyn p.2) i j) :=
  (linkPausedRaw_ae_tame_and_eq i j).1

theorem linkPaused_ae_eq_raw (i j : H) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j
        = linkPausedRaw (extractHyper p.1) (extractDyn p.2) i j :=
  (linkPausedRaw_ae_tame_and_eq i j).2

/-- A change of the shared fields preserves the outage argument if the
score still has a finite exponential moment and uses no switch data.
The switch coordinates and the two duration marks keep their original
laws. This lets the unconditional and disintegrated calculations share
the same queue proof. -/
private theorem outage_tame_with_scores (i j : H)
    (ρ : HyperSpace H R → HyperSpace H R) (hρ : Measurable ρ)
    (hcell : ∀ θ, ρ θ (.swLinkCells i j) = θ (.swLinkCells i j))
    (hrate : ∀ θ, ρ θ (.swLinkRateG i j) = θ (.swLinkRateG i j))
    (hmark : ∀ θ k m, ρ θ (.linkRegimeParam i j k m) = θ (.linkRegimeParam i j k m))
    (score : NonSwSpace H R → ℝ) (hs : Measurable score)
    (he : ∀ θ, PathSample.xiPairNet (extractHyper (ρ θ)) i j = score fun c => θ c.1)
    (h2 : ∫⁻ θ, ENNReal.ofReal
        (Real.exp (population.outage.slope * PathSample.xiPairNet (extractHyper (ρ θ)) i j) ^ 2)
        ∂hyperMeasure < ⊤) :
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (outageRaw (extractHyper (ρ p.1)) (extractDyn p.2) i j)) ∧
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.outage (extractHyper (ρ p.1)) (extractDyn p.2) i j
        = outageRaw (extractHyper (ρ p.1)) (extractDyn p.2) i j) := by
  let d := population.outage
  let x := fun θ => d.slope * PathSample.xiPairNet (extractHyper (ρ θ)) i j
  have hnet : Measurable (fun θ => PathSample.xiPairNet (extractHyper (ρ θ)) i j) :=
    ((measurable_networkScore i).max (measurable_networkScore j)).comp hρ
  have hx : Measurable x := measurable_const.mul hnet
  have hmarkLaw (k) (m) : HasLaw (fun θ => ρ θ (.linkRegimeParam i j k m))
      (gaussianReal 0 1) hyperMeasure := by
    simp_rw [hmark]
    exact hasLaw_hyperEval (.linkRegimeParam i j k m)
  obtain ⟨C, hC_top, hC_gen⟩ := lintegral_sum_macro_logNorm_bound hx h2
    (Real.log d.first) (Real.log d.second) d.logSd d.logSd
  have hC_bound (m : ℤ) :
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        (PathSample.outageMean₁ (extractHyper (ρ θ)) i j m +
          PathSample.outageMean₂ (extractHyper (ρ θ)) i j m) ∂hyperMeasure ≤ C :=
    hC_gen (fun θ => ρ θ (.linkRegimeParam i j LinkDraw.outageFirst m))
      (fun θ => ρ θ (.linkRegimeParam i j LinkDraw.outageSecond m)) (hmarkLaw LinkDraw.outageFirst m)
      (hmarkLaw LinkDraw.outageSecond m)
  have hc := support.fractions population.linkLoadCap (by simp [WorldPrior.fractions])
  unfold PathSample.outage outageRaw
  refine unified_twoPhase_ae_tame (H := H) (R := R) (hcap := hc)
    (sw := fun θ => extractHyper (ρ θ) (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper (ρ θ)) i j)
    (sw' := fun s => pausedPath (swEval (.swLinkCells i j) trivial s))
    (lamSw' := fun s => PathSample.logNorm (Real.log population.linkSwitchRate.median)
      population.linkSwitchRate.logSd
      (swEval (.swLinkRateG i j) trivial s))
    (fun θ => congrArg pausedPath (hcell θ))
    (fun θ => congrArg (PathSample.logNorm (Real.log population.linkSwitchRate.median)
      population.linkSwitchRate.logSd) (hrate θ))
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _) (fun _ => pausedPath_rightContinuous _)
    (fun t => (measurable_pausedPath t).comp (measurable_swEval (.swLinkCells i j) trivial))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (((measurable_swEval (.swLinkRateG i j) trivial).const_mul _).const_add _).exp
    (load := fun θ m t => PathSample.linkBlockLoad (extractHyper (ρ θ)) i j m t 1)
    (fun θ m => continuous_linkBlockLoad i j (ρ θ) m 1)
    (fun θ m t => (linkBlockLoad_mem (extractHyper (ρ θ)) i j m t 1).1.le)
    (fun θ m t => (linkBlockLoad_mem (extractHyper (ρ θ)) i j m t 1).2.le)
    (fun m => (measurable_linkBlockLoad (R := R) i j m 1).comp
      (f := fun p : HyperSpace H R × Time => (ρ p.1, p.2))
      ((hρ.comp measurable_fst).prodMk measurable_snd))
    (mean₁ := fun θ => PathSample.outageMean₁ (extractHyper (ρ θ)) i j)
    (mean₂ := fun θ => PathSample.outageMean₂ (extractHyper (ρ θ)) i j)
    (mean₁' := fun s m => PathSample.logNorm
      (Real.log d.first + d.slope * score s)
      d.logSd (nonSwEval (.linkRegimeParam i j LinkDraw.outageFirst m) (by simp [isSwitchCoord]) s))
    (mean₂' := fun s m => PathSample.logNorm
      (Real.log d.second + d.slope * score s)
      d.logSd (nonSwEval (.linkRegimeParam i j LinkDraw.outageSecond m) (by simp [isSwitchCoord]) s))
    ?_ ?_
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (fun m => ((measurable_const.add (measurable_const.mul hs)).add
      (measurable_const.mul (measurable_nonSwEval
        (.linkRegimeParam i j LinkDraw.outageFirst m) (by simp [isSwitchCoord])))).exp)
    (fun m => ((measurable_const.add (measurable_const.mul hs)).add
      (measurable_const.mul (measurable_nonSwEval
        (.linkRegimeParam i j LinkDraw.outageSecond m) (by simp [isSwitchCoord])))).exp)
    hC_top hC_bound
    (w := fun θ => PathSample.outageWeight (extractHyper (ρ θ)) i j)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul hnet)).add
      (measurable_const.mul ((measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.outageMix m : HyperCoord H R)).comp hρ))))
    (cell₁ := fun ω m => ω (.outageCells i j 0 m))
    (cell₂ := fun ω m => ω (.outageCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.outageCells i j 0 m))
    (fun m => measurable_pi_apply (DynCoord.outageCells i j 1 m))
    (iIndepFun_dynCells_pair (idx := fun ph m => .outageCells i j ph m) (fun _ _ => rfl)
      (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => measurable_id))
    (fun m => hasLaw_dynEval (.outageCells i j 0 m))
    (fun m => hasLaw_dynEval (.outageCells i j 1 m))
  · intro θ m
    unfold PathSample.outageMean₁
    rw [he]
    exact congrArg (PathSample.logNorm _ _) (hmark θ LinkDraw.outageFirst m)
  · intro θ m
    unfold PathSample.outageMean₂
    rw [he]
    exact congrArg (PathSample.logNorm _ _) (hmark θ LinkDraw.outageSecond m)

/-- Almost-sure tameness of `outageRaw` and a.s. equality `outage = outageRaw`. -/
theorem outageRaw_ae_tame_and_eq (i j : H) :
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (outageRaw (extractHyper p.1) (extractDyn p.2) i j)) ∧
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.outage (extractHyper p.1) (extractDyn p.2) i j
        = outageRaw (extractHyper p.1) (extractDyn p.2) i j) := by
  exact outage_tame_with_scores i j id measurable_id (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun s => max (networkNonSw i s) (networkNonSw j s))
    ((measurable_networkNonSw i).max (measurable_networkNonSw j)) (fun _ => rfl)
    (lintegral_exp_xiPairNet_pow_lt_top i j population.outage.slope 2)

/-- Reuse the full queue law when disintegrating over fixed macro fields.
Only the three groups of coordinates actually used by the proof need to
be preserved. -/
theorem outageRaw_ae_tame_of_fixed_score (i j : H)
    (ρ : HyperSpace H R → HyperSpace H R) (hρ : Measurable ρ)
    (hcell : ∀ θ, ρ θ (.swLinkCells i j) = θ (.swLinkCells i j))
    (hrate : ∀ θ, ρ θ (.swLinkRateG i j) = θ (.swLinkRateG i j))
    (hmark : ∀ θ k m, ρ θ (.linkRegimeParam i j k m) = θ (.linkRegimeParam i j k m))
    (x : ℝ) (he : ∀ θ, PathSample.xiPairNet (extractHyper (ρ θ)) i j = x) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (outageRaw (extractHyper (ρ p.1)) (extractDyn p.2) i j) := by
  refine (outage_tame_with_scores i j ρ hρ hcell hrate hmark (fun _ => x)
    measurable_const he ?_).1
  simp only [he, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_lt_top]

theorem outageRaw_ae_tame (i j : H) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (outageRaw (extractHyper p.1) (extractDyn p.2) i j) :=
  (outageRaw_ae_tame_and_eq i j).1

theorem outage_ae_eq_raw (i j : H) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.outage (extractHyper p.1) (extractDyn p.2) i j
        = outageRaw (extractHyper p.1) (extractDyn p.2) i j :=
  (outageRaw_ae_tame_and_eq i j).2

/-- Almost-sure tameness of `stormLossRaw` and a.s. equality `stormLoss = stormLossRaw`. -/
theorem stormLossRaw_ae_tame_and_eq (i j : H) :
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (stormLossRaw (extractHyper p.1) (extractDyn p.2) i j)) ∧
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.stormLoss (extractHyper p.1) (extractDyn p.2) i j
        = stormLossRaw (extractHyper p.1) (extractDyn p.2) i j) := by
  let d₁ := population.lossShort
  let d₂ := population.lossLong
  obtain ⟨C, hC_top, hC_gen⟩ := lintegral_sum_macro_logNorm_bound
    (x := fun _ : HyperSpace H R => 0) measurable_const (by simp)
    (Real.log d₁.median) (Real.log d₂.median) d₁.logSd d₂.logSd
  simp only [add_zero] at hC_gen
  have hC_bound (m : ℤ) :
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        (PathSample.lossMean₁ (extractHyper θ) i j m +
          PathSample.lossMean₂ (extractHyper θ) i j m) ∂hyperMeasure ≤ C :=
    hC_gen _ _ (hasLaw_hyperEval (.linkRegimeParam i j LinkDraw.lossFirst m))
      (hasLaw_hyperEval (.linkRegimeParam i j LinkDraw.lossSecond m))
  have hc := support.fractions population.lossLoadCap (by simp [WorldPrior.fractions])
  unfold PathSample.stormLoss stormLossRaw
  exact unified_twoPhase_ae_tame (hcap := hc)
    (sw := fun θ => extractHyper θ (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (sw' := fun s => pausedPath (swEval (.swLinkCells i j) trivial s))
    (lamSw' := fun s => PathSample.logNorm (Real.log population.linkSwitchRate.median)
      population.linkSwitchRate.logSd
      (swEval (.swLinkRateG i j) trivial s))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _) (fun _ => pausedPath_rightContinuous _)
    (fun t => (measurable_pausedPath t).comp (measurable_swEval (.swLinkCells i j) trivial))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (((measurable_swEval (.swLinkRateG i j) trivial).const_mul _).const_add _).exp
    (load := fun θ => PathSample.lossLoadAt (extractHyper θ) i j)
    (continuous_lossLoadAt i j)
    (fun θ m t => (lossLoadAt_mem (extractHyper θ) i j m t).1.le)
    (fun θ m t => (lossLoadAt_mem (extractHyper θ) i j m t).2.le)
    (measurable_lossLoadAt i j)
    (mean₁ := fun θ => PathSample.lossMean₁ (extractHyper θ) i j)
    (mean₂ := fun θ => PathSample.lossMean₂ (extractHyper θ) i j)
    (mean₁' := fun s m => PathSample.logNorm (Real.log d₁.median) d₁.logSd
      (nonSwEval (.linkRegimeParam i j LinkDraw.lossFirst m) (by simp [isSwitchCoord]) s))
    (mean₂' := fun s m => PathSample.logNorm (Real.log d₂.median) d₂.logSd
      (nonSwEval (.linkRegimeParam i j LinkDraw.lossSecond m) (by simp [isSwitchCoord]) s))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (fun m => (measurable_const.add
      (measurable_const.mul (measurable_nonSwEval
        (.linkRegimeParam i j LinkDraw.lossFirst m) (by simp [isSwitchCoord])))).exp)
    (fun m => (measurable_const.add
      (measurable_const.mul (measurable_nonSwEval
        (.linkRegimeParam i j LinkDraw.lossSecond m) (by simp [isSwitchCoord])))).exp)
    hC_top hC_bound
    (w := fun θ => PathSample.lossWeight (extractHyper θ) i j)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.lossMix m : HyperCoord H R)))))
    (cell₁ := fun ω m => ω (.stormLossCells i j 0 m))
    (cell₂ := fun ω m => ω (.stormLossCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.stormLossCells i j 0 m))
    (fun m => measurable_pi_apply (DynCoord.stormLossCells i j 1 m))
    (iIndepFun_dynCells_pair (idx := fun ph m => .stormLossCells i j ph m) (fun _ _ => rfl)
      (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => measurable_id))
    (fun m => hasLaw_dynEval (.stormLossCells i j 0 m))
    (fun m => hasLaw_dynEval (.stormLossCells i j 1 m))

theorem stormLossRaw_ae_tame (i j : H) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (stormLossRaw (extractHyper p.1) (extractDyn p.2) i j) :=
  (stormLossRaw_ae_tame_and_eq i j).1

theorem stormLoss_ae_eq_raw (i j : H) :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.stormLoss (extractHyper p.1) (extractDyn p.2) i j
        = stormLossRaw (extractHyper p.1) (extractDyn p.2) i j :=
  (stormLossRaw_ae_tame_and_eq i j).2

/-- Almost-sure tameness of `channelStormRaw` and a.s. equality
`channelStorm = channelStormRaw`. -/
theorem channelStormRaw_ae_tame_and_eq :
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (channelStormRaw (extractHyper p.1) (extractDyn p.2))) ∧
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.channelStorm (extractHyper p.1) (extractDyn p.2)
        = channelStormRaw (extractHyper p.1) (extractDyn p.2)) := by
  let d := population.channelStorm
  let x := fun θ : HyperSpace H R => d.slope * θ .xiChannel
  have hx : Measurable x := measurable_const.mul (measurable_pi_apply (HyperCoord.xiChannel : HyperCoord H R))
  have h2 : ∫⁻ θ, ENNReal.ofReal (Real.exp (x θ) ^ 2) ∂hyperMeasure < ⊤ := by
    simpa only [zero_add] using
      lintegral_logNorm_hasLaw_pow_lt_top (hasLaw_hyperEval (H := H) (R := R) .xiChannel) 0 d.slope 2
  obtain ⟨C, hC_top, hC_gen⟩ := lintegral_sum_macro_logNorm_bound hx h2
    (Real.log d.first) (Real.log d.second) d.logSd d.logSd
  have hC_bound (m : ℤ) :
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        (PathSample.channelMean₁ (extractHyper θ) m +
          PathSample.channelMean₂ (extractHyper θ) m) ∂hyperMeasure ≤ C :=
    hC_gen _ _ (hasLaw_hyperEval (.chRegimeParam ChannelDraw.firstDuration m))
      (hasLaw_hyperEval (.chRegimeParam ChannelDraw.secondDuration m))
  have hc := support.fractions population.channelLoadCap (by simp [WorldPrior.fractions])
  unfold PathSample.channelStorm channelStormRaw
  exact unified_twoPhase_ae_tame (hcap := hc)
    (sw := fun θ => extractHyper θ .swChannelCells)
    (lamSw := fun θ => PathSample.chSwRate (extractHyper θ))
    (sw' := fun s => pausedPath (swEval .swChannelCells trivial s))
    (lamSw' := fun s => PathSample.logNorm (Real.log population.channelSwitchRate.median)
      population.channelSwitchRate.logSd
      (swEval .swChannelRateG trivial s))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _) (fun _ => pausedPath_rightContinuous _)
    (fun t => (measurable_pausedPath t).comp (measurable_swEval .swChannelCells trivial))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (((measurable_swEval .swChannelRateG trivial).const_mul _).const_add _).exp
    (load := fun θ => PathSample.channelLoadAt (extractHyper θ))
    continuous_channelLoadAt
    (fun θ m t => (channelLoadAt_mem (extractHyper θ) m t).1.le)
    (fun θ m t => (channelLoadAt_mem (extractHyper θ) m t).2.le)
    measurable_channelLoadAt
    (mean₁ := fun θ => PathSample.channelMean₁ (extractHyper θ))
    (mean₂ := fun θ => PathSample.channelMean₂ (extractHyper θ))
    (mean₁' := fun s m => PathSample.logNorm
      (Real.log d.first + d.slope * nonSwEval .xiChannel (by simp [isSwitchCoord]) s)
      d.logSd (nonSwEval (.chRegimeParam ChannelDraw.firstDuration m) (by simp [isSwitchCoord]) s))
    (mean₂' := fun s m => PathSample.logNorm
      (Real.log d.second + d.slope * nonSwEval .xiChannel (by simp [isSwitchCoord]) s)
      d.logSd (nonSwEval (.chRegimeParam ChannelDraw.secondDuration m) (by simp [isSwitchCoord]) s))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (fun m => ((measurable_const.add (measurable_const.mul (measurable_nonSwEval .xiChannel (by simp [isSwitchCoord])))).add
      (measurable_const.mul (measurable_nonSwEval
        (.chRegimeParam ChannelDraw.firstDuration m) (by simp [isSwitchCoord])))).exp)
    (fun m => ((measurable_const.add (measurable_const.mul (measurable_nonSwEval .xiChannel (by simp [isSwitchCoord])))).add
      (measurable_const.mul (measurable_nonSwEval
        (.chRegimeParam ChannelDraw.secondDuration m) (by simp [isSwitchCoord])))).exp)
    hC_top hC_bound
    (w := fun θ => PathSample.channelWeight (extractHyper θ))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    measurable_channelWeight
    (cell₁ := fun ω m => ω (.chStormCells 0 m))
    (cell₂ := fun ω m => ω (.chStormCells 1 m))
    (fun m => measurable_pi_apply (DynCoord.chStormCells 0 m))
    (fun m => measurable_pi_apply (DynCoord.chStormCells 1 m))
    (iIndepFun_dynCells_pair (idx := fun ph m => .chStormCells ph m) (fun _ _ => rfl)
      (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => measurable_id))
    (fun m => hasLaw_dynEval (.chStormCells 0 m))
    (fun m => hasLaw_dynEval (.chStormCells 1 m))

theorem channelStormRaw_ae_tame :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (channelStormRaw (extractHyper p.1) (extractDyn p.2)) :=
  channelStormRaw_ae_tame_and_eq.1

theorem channelStorm_ae_eq_raw :
    ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.channelStorm (extractHyper p.1) (extractDyn p.2)
        = channelStormRaw (extractHyper p.1) (extractDyn p.2) :=
  channelStormRaw_ae_tame_and_eq.2

end PopulationTameness

/-! ## 4. Finite expectations, non-degeneracy, and `unifiedWorld_wellPosed` -/

/-! ### 4.1 Finite expectations of `baseRtt`, `targetLatencyAt`, `pktJitter`, `devCbJitter` -/

private theorem lintegral_regimeIndexed_le {reg : HyperSpace H R → ℤ} {reg' : SwSpace H R → ℤ}
    (hreg_eq : ∀ θ, reg θ = reg' fun c => θ c.1) (hreg'_m : Measurable reg')
    {f : ℤ → HyperSpace H R → ℝ≥0∞} {f' : ℤ → NonSwSpace H R → ℝ≥0∞}
    (hf_eq : ∀ m θ, f m θ = f' m fun c => θ c.1) (hf'_m : ∀ m, Measurable (f' m))
    {C : ℝ≥0∞} (hC : ∀ m : ℤ, ∫⁻ θ, f m θ ∂hyperMeasure ≤ C) :
    ∫⁻ θ, f (reg θ) θ ∂hyperMeasure ≤ C := by
  have hreg_m : Measurable reg := by
    have : reg = reg' ∘ fun θ c => θ c.1 := funext hreg_eq
    rw [this]
    exact hreg'_m.comp (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)
  have hf_m : ∀ m, Measurable (f m) := fun m => by
    have : f m = f' m ∘ fun θ c => θ c.1 := funext (hf_eq m)
    rw [this]
    exact (hf'_m m).comp (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)
  have hpt : ∀ θ : HyperSpace H R,
      f (reg θ) θ = ∑' m : ℤ, f m θ * ({θ' : HyperSpace H R | reg θ' = m}.indicator 1 θ) := by
    intro θ
    rw [tsum_eq_single (reg θ)]
    · simp
    · intro m hm
      rw [Set.indicator_of_notMem (show θ ∉ {θ' | reg θ' = m} from fun h => hm h.symm), mul_zero]
  have hind_m : ∀ m : ℤ,
      Measurable ({θ' : HyperSpace H R | reg θ' = m}.indicator (1 : HyperSpace H R → ℝ≥0∞)) :=
    fun m => measurable_const.indicator ((measurableSet_singleton m).preimage hreg_m)
  have hind_m' : ∀ m : ℤ,
      Measurable ({s : SwSpace H R | reg' s = m}.indicator (1 : SwSpace H R → ℝ≥0∞)) :=
    fun m => measurable_const.indicator ((measurableSet_singleton m).preimage hreg'_m)
  have hind_eq : ∀ (m : ℤ) (θ : HyperSpace H R),
      ({θ' : HyperSpace H R | reg θ' = m}.indicator (1 : HyperSpace H R → ℝ≥0∞)) θ
        = ({s : SwSpace H R | reg' s = m}.indicator (1 : SwSpace H R → ℝ≥0∞))
            (fun c => θ c.1) := fun m θ => by
    by_cases hm : reg θ = m
    · have hm' : reg' (fun c => θ c.1) = m := by rwa [← hreg_eq θ]
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm', Pi.one_apply, Pi.one_apply]
    · have hm' : reg' (fun c => θ c.1) ≠ m := by rwa [← hreg_eq θ]
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']
  have hprod_m : ∀ m : ℤ,
      Measurable fun θ : HyperSpace H R =>
        f m θ * ({θ' : HyperSpace H R | reg θ' = m}.indicator 1 θ) := fun m =>
    (hf_m m).mul (hind_m m)
  simp_rw [hpt]
  rw [lintegral_tsum fun m => (hprod_m m).aemeasurable]
  have hterm : ∀ m : ℤ,
      ∫⁻ θ, f m θ * ({θ' : HyperSpace H R | reg θ' = m}.indicator 1 θ) ∂hyperMeasure
        ≤ C * hyperMeasure {θ' : HyperSpace H R | reg θ' = m} := fun m => by
    have hind := indepFun_nonSwitch_switch (hf_eq m) (hind_eq m) (hf'_m m) (hind_m' m)
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hf_m m) (hind_m m) hind
    dsimp only [Pi.mul_apply] at hmul
    have hset_m : MeasurableSet {θ' : HyperSpace H R | reg θ' = m} :=
      (measurableSet_singleton m).preimage hreg_m
    rw [hmul, lintegral_indicator_one hset_m]
    exact mul_le_mul_left (hC m) _
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℤ => {θ' : HyperSpace H R | reg θ' = m}) :=
    fun m₁ m₂ hne => Set.disjoint_left.mpr fun θ h1 h2 => hne (h1.symm.trans h2)
  have hmset : ∀ m : ℤ, MeasurableSet {θ' : HyperSpace H R | reg θ' = m} := fun m =>
    (measurableSet_singleton m).preimage hreg_m
  rw [← measure_iUnion hdisj hmset]
  have hunion : (⋃ m : ℤ, {θ' : HyperSpace H R | reg θ' = m}) = Set.univ := by
    ext θ; simp
  rw [hunion, measure_univ, mul_one]

section PopulationMoments
set_option linter.concreteInstances false
variable [population : WorldPrior ℝ]

private theorem measurable_hostRegime (h : H) (t : Time) :
    Measurable fun θ : HyperSpace H R => PathSample.hostRegime (extractHyper θ) h t := by
  have heq : (fun θ : HyperSpace H R => PathSample.hostRegime (extractHyper θ) h t)
      = (fun p : HyperSpace H R × Time =>
          regimeIdx (pausedPath (p.1 (.swHostCells h)))
            (Real.exp (Real.log population.hostSwitchRate.median + population.hostSwitchRate.logSd * p.1 (.swHostRateG h))) p.2)
          ∘ fun θ => (θ, t) := rfl
  rw [heq]
  have h1 := measurable_regimeIdx_uncurry (Θ := HyperSpace H R)
    (sw := fun θ => pausedPath (θ (.swHostCells h)))
    (lamSw := fun θ => Real.exp (Real.log population.hostSwitchRate.median + population.hostSwitchRate.logSd * θ (.swHostRateG h)))
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swHostCells h)))
    (fun _ => pausedPath_rightContinuous _)
    (by fun_prop)
  exact h1.comp (measurable_id.prodMk measurable_const)

private theorem measurable_linkRegime (i j : H) (t : Time) :
    Measurable fun θ : HyperSpace H R => PathSample.linkRegime (extractHyper θ) i j t := by
  have heq : (fun θ : HyperSpace H R => PathSample.linkRegime (extractHyper θ) i j t)
      = (fun p : HyperSpace H R × Time =>
          regimeIdx (pausedPath (p.1 (.swLinkCells i j)))
            (Real.exp (Real.log population.linkSwitchRate.median + population.linkSwitchRate.logSd * p.1 (.swLinkRateG i j))) p.2)
          ∘ fun θ => (θ, t) := rfl
  rw [heq]
  have h1 := measurable_regimeIdx_uncurry (Θ := HyperSpace H R)
    (sw := fun θ => pausedPath (θ (.swLinkCells i j)))
    (lamSw := fun θ => Real.exp (Real.log population.linkSwitchRate.median + population.linkSwitchRate.logSd * θ (.swLinkRateG i j)))
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swLinkCells i j)))
    (fun _ => pausedPath_rightContinuous _)
    (by fun_prop)
  exact h1.comp (measurable_id.prodMk measurable_const)

private theorem measurable_targetRegime (t : Time) :
    Measurable fun θ : HyperSpace H R => PathSample.targetRegime (extractHyper θ) t := by
  have heq : (fun θ : HyperSpace H R => PathSample.targetRegime (extractHyper θ) t)
      = (fun p : HyperSpace H R × Time =>
          regimeIdx (pausedPath (p.1 .swTargetCells))
            (Real.exp (Real.log population.targetSwitchRate.median + population.targetSwitchRate.logSd * p.1 .swTargetRateG)) p.2)
          ∘ fun θ => (θ, t) := rfl
  rw [heq]
  have h1 := measurable_regimeIdx_uncurry (Θ := HyperSpace H R)
    (sw := fun θ => pausedPath (θ .swTargetCells))
    (lamSw := fun θ => Real.exp (Real.log population.targetSwitchRate.median + population.targetSwitchRate.logSd * θ .swTargetRateG))
    (fun u => (measurable_pausedPath u).comp
      (measurable_pi_apply (HyperCoord.swTargetCells (H := H) (R := R))))
    (fun _ => pausedPath_rightContinuous _)
    (by fun_prop)
  exact h1.comp (measurable_id.prodMk measurable_const)

theorem measurable_baseRtt [DecidableEq H] (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.baseRtt (extractHyper p.1) i j := by
  unfold PathSample.baseRtt
  by_cases h : i = j
  · simp only [h, ↓reduceDIte]; exact measurable_const
  · simp only [h, ↓reduceDIte]
    set z := pairOf i j h
    have hn := (measurable_networkScore (R := R) i).max (measurable_networkScore j)
    have hr : Measurable fun θ : HyperSpace H R => θ (.xiPairRoute z) :=
      measurable_pi_apply (HyperCoord.xiPairRoute z : HyperCoord H R)
    have hb : Measurable fun θ : HyperSpace H R => θ (.pairBaseRttG z) :=
      measurable_pi_apply (HyperCoord.pairBaseRttG z : HyperCoord H R)
    exact (((measurable_const.add (measurable_const.mul
      (hn.add (measurable_const.mul hr)))).add (measurable_const.mul hb)).exp).comp measurable_fst

theorem lintegral_baseRtt_lt_top [DecidableEq H] (i j : H) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (PathSample.baseRtt (extractHyper p.1) i j)
      ∂unifiedMeasure < ⊤ := by
  have hm : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (PathSample.baseRtt (extractHyper p.1) i j) :=
    ENNReal.measurable_ofReal.comp (measurable_baseRtt i j)
  unfold unifiedMeasure
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  unfold PathSample.baseRtt
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte]
    set z := pairOf i j h
    have hrew : ∀ θ : HyperSpace H R,
        PathSample.logNorm
            (Real.log population.rtt.median + population.rtt.slope * (PathSample.xiPairNet (extractHyper θ) i j
              + population.routeRtt * extractHyper θ (.xiPairRoute z)))
            population.rtt.logSd (extractHyper θ (.pairBaseRttG z))
          = (Real.exp (Real.log population.rtt.median)
              * Real.exp (population.rtt.slope * PathSample.xiPairNet (extractHyper θ) i j))
            * (Real.exp (0 + (population.rtt.slope * population.routeRtt) * θ (.xiPairRoute z))
              * Real.exp (0 + population.rtt.logSd * θ (.pairBaseRttG z))) := fun θ => by
      unfold PathSample.logNorm
      dsimp only [extractHyper, extractHyperCoord, id]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    simp_rw [hrew]
    refine lintegral_ofReal_mul_lt_top ?_ ?_ ?_
    · show Measurable fun θ : HyperSpace H R =>
        Real.exp (Real.log population.rtt.median) * Real.exp (population.rtt.slope *
          max (population.sharedNetwork * θ .xiGlobalNet + population.privateNetwork * θ (.xiHostNet i))
            (population.sharedNetwork * θ .xiGlobalNet + population.privateNetwork * θ (.xiHostNet j)))
      fun_prop
    · have h1 : ∀ θ : HyperSpace H R,
          (Real.exp (Real.log population.rtt.median)
            * Real.exp (population.rtt.slope * PathSample.xiPairNet (extractHyper θ) i j)) ^ 2
          = Real.exp (Real.log population.rtt.median) ^ 2
            * Real.exp (population.rtt.slope * PathSample.xiPairNet (extractHyper θ) i j) ^ 2 := fun _ =>
        mul_pow _ _ 2
      simp_rw [h1, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [lintegral_const_mul'' _ (by
        show AEMeasurable (fun θ : HyperSpace H R =>
          ENNReal.ofReal (Real.exp (population.rtt.slope *
            max (population.sharedNetwork * θ .xiGlobalNet + population.privateNetwork * θ (.xiHostNet i))
              (population.sharedNetwork * θ .xiGlobalNet + population.privateNetwork * θ (.xiHostNet j))) ^ 2)) hyperMeasure
        fun_prop)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_exp_xiPairNet_pow_lt_top i j population.rtt.slope 2)
    · have h2 : ∀ θ : HyperSpace H R,
          (Real.exp (0 + (population.rtt.slope * population.routeRtt) * θ (.xiPairRoute z))
            * Real.exp (0 + population.rtt.logSd * θ (.pairBaseRttG z))) ^ 2
          = Real.exp (0 + (population.rtt.slope * population.routeRtt) * θ (.xiPairRoute z)) ^ 2
            * Real.exp (0 + population.rtt.logSd * θ (.pairBaseRttG z)) ^ 2 := fun _ => mul_pow _ _ 2
      simp_rw [h2]
      refine lintegral_ofReal_mul_lt_top (by fun_prop) ?_ ?_
      · have hsq : ∀ θ : HyperSpace H R,
            (Real.exp (0 + (population.rtt.slope * population.routeRtt) * θ (.xiPairRoute z)) ^ 2) ^ 2
              = Real.exp (0 + (population.rtt.slope * population.routeRtt) * θ (.xiPairRoute z)) ^ 4 := fun _ => by ring
        simp_rw [hsq]
        exact lintegral_logNorm_hasLaw_pow_lt_top (hasLaw_hyperEval (.xiPairRoute z)) 0 (population.rtt.slope * population.routeRtt) 4
      · have hsq : ∀ θ : HyperSpace H R,
            (Real.exp (0 + population.rtt.logSd * θ (.pairBaseRttG z)) ^ 2) ^ 2
              = Real.exp (0 + population.rtt.logSd * θ (.pairBaseRttG z)) ^ 4 := fun _ => by ring
        simp_rw [hsq]
        exact lintegral_logNorm_hasLaw_pow_lt_top (hasLaw_hyperEval (.pairBaseRttG z)) 0 population.rtt.logSd 4

theorem integrable_baseRtt [TimingSupport population] [DecidableEq H] (i j : H) :
    Integrable (fun p : UnifiedSpace H R => PathSample.baseRtt (extractHyper p.1) i j)
      unifiedMeasure := by
  refine ⟨(measurable_baseRtt i j).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun p => (PathSample.baseRtt_pos _ i j).le)]
  exact lintegral_baseRtt_lt_top i j

/-- **Within-regime strict FIFO ordering of periodic beacon power-save buffering:**
because `beaconAmp < beaconCap < 1`, the map `t ↦ t + beaconWait i j t` is strictly increasing within
every link regime (compressing packets arriving during sleep into an in-order beacon-aligned burst
with zero reordering). -/
theorem add_beaconWait_strictMono_within_regime [support : TimingSupport population]
    (θ : HyperPaths H R) (ω : DynPaths H R)
    (i j : H) {t₁ t₂ : Time} (hlt : t₁ < t₂)
    (hreg : PathSample.linkRegime θ i j t₁ = PathSample.linkRegime θ i j t₂) :
    t₁ + PathSample.beaconWait θ ω i j t₁ < t₂ + PathSample.beaconWait θ ω i j t₂ := by
  unfold PathSample.beaconWait
  rw [← hreg]
  set T := PathSample.beaconPeriod θ i j
  set a := PathSample.beaconAmp θ i j (PathSample.linkRegime θ i j t₁)
  set φ := ω (.linkBeaconPhaseU i j)
  have hT : 0 < T := PathSample.logNorm_pos _ _ _
  have hcap := support.fractions population.beaconCap (by simp [WorldPrior.fractions])
  have ha0 : 0 < a := mul_pos hcap.1 (sigmoid_pos _)
  have ha1 : a < 1 :=
    (mul_lt_of_lt_one_right hcap.1 (sigmoid_lt_one _)).trans hcap.2
  have hxlt : t₁ / T + φ < t₂ / T + φ := by linarith [div_lt_div_of_pos_right hlt hT]
  have hfl : ⌊t₁ / T + φ⌋ ≤ ⌊t₂ / T + φ⌋ := Int.floor_mono hxlt.le
  have hdiff : Int.fract (t₂ / T + φ) - Int.fract (t₁ / T + φ) ≤ (t₂ - t₁) / T := by
    have hflR : (⌊t₁ / T + φ⌋ : ℝ) ≤ (⌊t₂ / T + φ⌋ : ℝ) := Int.cast_le.mpr hfl
    have h1 : Int.fract (t₁ / T + φ) = t₁ / T + φ - (⌊t₁ / T + φ⌋ : ℝ) := rfl
    have h2 : Int.fract (t₂ / T + φ) = t₂ / T + φ - (⌊t₂ / T + φ⌋ : ℝ) := rfl
    rw [h1, h2, sub_div]; linarith
  have hmul : a * T * (Int.fract (t₂ / T + φ) - Int.fract (t₁ / T + φ)) ≤ a * (t₂ - t₁) := by
    have h1 := mul_le_mul_of_nonneg_left hdiff (mul_pos ha0 hT).le
    have h2 : a * T * ((t₂ - t₁) / T) = a * (t₂ - t₁) := by field_simp [hT.ne']
    linarith
  nlinarith

theorem measurable_targetLatencyAt (t : Time) :
    Measurable fun p : UnifiedSpace H R => PathSample.targetLatencyAt (extractHyper p.1) t := by
  have hreg := measurable_targetRegime (H := H) (R := R) t
  let F : ℤ × HyperSpace H R → ℝ := fun q =>
    PathSample.logNorm (Real.log population.target.median) population.target.logSd (q.2 (.targetRegimeParam q.1))
  have hF : Measurable F := measurable_from_prod_countable_right fun m =>
    by dsimp only [F, PathSample.logNorm]; fun_prop
  have hcomp : (fun p : UnifiedSpace H R => PathSample.targetLatencyAt (extractHyper p.1) t)
      = (F ∘ fun θ : HyperSpace H R => (PathSample.targetRegime (extractHyper θ) t, θ))
          ∘ Prod.fst := rfl
  rw [hcomp]
  exact (hF.comp (hreg.prodMk measurable_id)).comp measurable_fst

theorem lintegral_targetLatencyAt_lt_top (t : Time) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) t)
      ∂unifiedMeasure < ⊤ := by
  have hm := (measurable_targetLatencyAt (H := H) (R := R) t).ennreal_ofReal
  unfold unifiedMeasure
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  let C := ENNReal.ofReal (Real.exp (1 * Real.log population.target.median + (1 * population.target.logSd) ^ 2 / 2))
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top : C < ⊤)
  exact lintegral_regimeIndexed_le
    (reg := fun θ => PathSample.targetRegime (extractHyper θ) t)
    (reg' := fun s => regimeIdx (pausedPath (swEval .swTargetCells trivial s))
      (PathSample.logNorm (Real.log population.targetSwitchRate.median) population.targetSwitchRate.logSd (swEval .swTargetRateG trivial s)) t)
    (fun _ => rfl)
    ((measurable_regimeIdx_uncurry
      (fun u => (measurable_pausedPath u).comp (measurable_swEval .swTargetCells trivial))
      (fun _ => pausedPath_rightContinuous _)
      (((measurable_swEval .swTargetRateG trivial).const_mul population.targetSwitchRate.logSd).const_add _).exp).comp
      (measurable_id.prodMk measurable_const))
    (f := fun m θ => ENNReal.ofReal (PathSample.logNorm (Real.log population.target.median) population.target.logSd
      (θ (.targetRegimeParam m))))
    (f' := fun m s => ENNReal.ofReal (PathSample.logNorm (Real.log population.target.median) population.target.logSd
      (nonSwEval (.targetRegimeParam m) (by simp [isSwitchCoord]) s)))
    (fun _ _ => rfl)
    (fun m => ENNReal.measurable_ofReal.comp ((((measurable_nonSwEval (.targetRegimeParam m)
      (by simp [isSwitchCoord])).const_mul population.target.logSd).const_add _).exp))
    fun m => le_of_eq (by
      simpa [C, PathSample.logNorm] using
        lintegral_logNorm_hasLaw_pow_eq (hasLaw_hyperEval (.targetRegimeParam m))
          (Real.log population.target.median) population.target.logSd 1)

theorem integrable_targetLatencyAt (t : Time) :
    Integrable (fun p : UnifiedSpace H R => PathSample.targetLatencyAt (extractHyper p.1) t)
      unifiedMeasure := by
  refine ⟨(measurable_targetLatencyAt t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun p => (PathSample.targetLatencyAt_pos _ t).le)]
  exact lintegral_targetLatencyAt_lt_top t

theorem measurable_pktJitter (i j : H) (t : Time) (q : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.pktJitter (extractHyper p.1) (extractDyn p.2) i j t q := by
  have hreg := measurable_linkRegime (H := H) (R := R) i j t
  have hgp : Measurable fun θ : HyperSpace H R => PathSample.linkGP (extractHyper θ) i j LinkGP.packet t :=
    (measurable_linkGP_uncurry i j LinkGP.packet).comp (measurable_id.prodMk measurable_const)
  let F : ℤ × HyperSpace H R → ℝ := fun z =>
    PathSample.logNorm
        (Real.log population.packetJitter.median + population.packetJitter.slope * PathSample.xiPairNet (extractHyper z.2) i j)
        population.packetJitter.logSd (z.2 (.linkRegimeParam i j LinkDraw.packetScale z.1))
      * Real.exp (sigmoid (population.volatilityCenter + population.volatilityWidth * z.2 (.linkRegimeParam i j LinkDraw.packetVolatility z.1))
          * Real.tanh (PathSample.linkGP (extractHyper z.2) i j LinkGP.packet t))
  have hF : Measurable F := measurable_from_prod_countable_right fun m => by
    have hg : Measurable fun θ : HyperSpace H R => θ .xiGlobalNet :=
      measurable_pi_apply (HyperCoord.xiGlobalNet (H := H) (R := R))
    have hi : Measurable fun θ : HyperSpace H R => θ (.xiHostNet i) :=
      measurable_pi_apply (HyperCoord.xiHostNet i)
    have hj : Measurable fun θ : HyperSpace H R => θ (.xiHostNet j) :=
      measurable_pi_apply (HyperCoord.xiHostNet j)
    have hscale : Measurable fun θ : HyperSpace H R => θ (.linkRegimeParam i j LinkDraw.packetScale m) :=
      measurable_pi_apply (HyperCoord.linkRegimeParam i j LinkDraw.packetScale m)
    have hvolatility : Measurable fun θ : HyperSpace H R => θ (.linkRegimeParam i j LinkDraw.packetVolatility m) :=
      measurable_pi_apply (HyperCoord.linkRegimeParam i j LinkDraw.packetVolatility m)
    have hm1 : Measurable fun θ : HyperSpace H R =>
        PathSample.logNorm (Real.log population.packetJitter.median
          + population.packetJitter.slope * PathSample.xiPairNet (extractHyper θ) i j) population.packetJitter.logSd
          (θ (.linkRegimeParam i j LinkDraw.packetScale m)) :=
      (((((hg.const_mul population.sharedNetwork).add (hi.const_mul population.privateNetwork)).max
        ((hg.const_mul population.sharedNetwork).add (hj.const_mul population.privateNetwork))).const_mul population.packetJitter.slope |>.const_add _).add
        (hscale.const_mul population.packetJitter.logSd)).exp
    have hm2 : Measurable fun θ : HyperSpace H R =>
        sigmoid (population.volatilityCenter + population.volatilityWidth * θ (.linkRegimeParam i j LinkDraw.packetVolatility m)) :=
      measurable_sigmoid.comp ((hvolatility.const_mul population.volatilityWidth).const_add _)
    exact hm1.mul ((hm2.mul (Streaming.continuous_tanh.measurable.comp hgp)).exp)
  have hθ_m : Measurable fun p : UnifiedSpace H R =>
      F (PathSample.linkRegime (extractHyper p.1) i j t, p.1) :=
    (hF.comp (hreg.prodMk measurable_id)).comp measurable_fst
  have hω_m : Measurable fun p : UnifiedSpace H R => max (0 : ℝ) (p.2 (.pktJitExp i j q)) :=
    measurable_const.max ((measurable_pi_apply (DynCoord.pktJitExp i j q)).comp measurable_snd)
  exact hθ_m.mul hω_m

theorem lintegral_pktJitter_lt_top (i j : H) (t : Time) (q : ℕ) :
    ∫⁻ p : UnifiedSpace H R,
      ENNReal.ofReal (PathSample.pktJitter (extractHyper p.1) (extractDyn p.2) i j t q)
      ∂unifiedMeasure < ⊤ := by
  let A : HyperSpace H R → ℝ := fun θ =>
    Real.exp (population.packetJitter.slope * PathSample.xiPairNet (extractHyper θ) i j)
  have hAm : Measurable A := by
    show Measurable fun θ : HyperSpace H R =>
      Real.exp (population.packetJitter.slope * max (population.sharedNetwork * θ .xiGlobalNet + population.privateNetwork * θ (.xiHostNet i))
        (population.sharedNetwork * θ .xiGlobalNet + population.privateNetwork * θ (.xiHostNet j)))
    fun_prop
  have hA2 : ∫⁻ θ, ENNReal.ofReal (A θ ^ 2) ∂hyperMeasure < ⊤ :=
    lintegral_exp_xiPairNet_pow_lt_top i j population.packetJitter.slope 2
  let scale : ℤ → HyperSpace H R → ℝ := fun m θ =>
    PathSample.logNorm (Real.log population.packetJitter.median + population.packetJitter.slope * PathSample.xiPairNet (extractHyper θ) i j)
      population.packetJitter.logSd (θ (.linkRegimeParam i j LinkDraw.packetScale m))
  have hle : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal (PathSample.pktJitter (extractHyper p.1) (extractDyn p.2) i j t q)
        ≤ ENNReal.ofReal (Real.exp 1)
          * (ENNReal.ofReal (scale (PathSample.linkRegime (extractHyper p.1) i j t) p.1)
            * ENNReal.ofReal (max 0 (p.2 (.pktJitExp i j q)))) := by
    intro p
    set m := PathSample.linkRegime (extractHyper p.1) i j t
    rw [← ENNReal.ofReal_mul (PathSample.logNorm_pos _ _ _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.pktJitter
    dsimp only [scale, extractHyper, extractHyperCoord, extractDyn, extractDynCoord, id]
    have hvol : sigmoid (population.volatilityCenter + population.volatilityWidth * p.1 (.linkRegimeParam i j LinkDraw.packetVolatility m)) < 1 :=
      sigmoid_lt_one _
    have hvol0 : 0 < sigmoid (population.volatilityCenter + population.volatilityWidth * p.1 (.linkRegimeParam i j LinkDraw.packetVolatility m)) :=
      sigmoid_pos _
    have htanh : Real.tanh (PathSample.linkGP (extractHyper p.1) i j LinkGP.packet t) ≤ 1 :=
      (abs_le.mp (Streaming.abs_tanh_le_one _)).2
    have hexp : Real.exp (sigmoid (population.volatilityCenter + population.volatilityWidth * p.1 (.linkRegimeParam i j LinkDraw.packetVolatility m))
        * Real.tanh (PathSample.linkGP (extractHyper p.1) i j LinkGP.packet t)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hvol0.le (sub_nonneg.mpr htanh)])
    have hsc := (PathSample.logNorm_pos (Real.log population.packetJitter.median
      + population.packetJitter.slope * PathSample.xiPairNet (extractHyper p.1) i j) population.packetJitter.logSd
      (p.1 (.linkRegimeParam i j LinkDraw.packetScale m))).le
    have hlv : 0 ≤ max (0 : ℝ) (p.2 (.pktJitExp i j q)) := le_max_left _ _
    have h1 := mul_le_mul_of_nonneg_left hexp hsc
    have h2 := mul_le_mul_of_nonneg_right h1 hlv
    linarith
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  have hreg_m := measurable_linkRegime (H := H) (R := R) i j t
  have hsc_m : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (scale (PathSample.linkRegime (extractHyper θ) i j t) θ) := by
    let F : ℤ × HyperSpace H R → ℝ≥0∞ := fun z => ENNReal.ofReal (scale z.1 z.2)
    have hF : Measurable F := measurable_from_prod_countable_right fun m => by
      have hg : Measurable fun θ : HyperSpace H R => θ .xiGlobalNet :=
        measurable_pi_apply (HyperCoord.xiGlobalNet (H := H) (R := R))
      have hi : Measurable fun θ : HyperSpace H R => θ (.xiHostNet i) :=
        measurable_pi_apply (HyperCoord.xiHostNet i)
      have hj : Measurable fun θ : HyperSpace H R => θ (.xiHostNet j) :=
        measurable_pi_apply (HyperCoord.xiHostNet j)
      have hscale : Measurable fun θ : HyperSpace H R => θ (.linkRegimeParam i j LinkDraw.packetScale m) :=
        measurable_pi_apply (HyperCoord.linkRegimeParam i j LinkDraw.packetScale m)
      exact ENNReal.measurable_ofReal.comp
        ((((((hg.const_mul population.sharedNetwork).add (hi.const_mul population.privateNetwork)).max
          ((hg.const_mul population.sharedNetwork).add (hj.const_mul population.privateNetwork))).const_mul population.packetJitter.slope |>.const_add
            _).add (hscale.const_mul population.packetJitter.logSd)).exp)
    have hcomp : (fun θ : HyperSpace H R =>
          ENNReal.ofReal (scale (PathSample.linkRegime (extractHyper θ) i j t) θ))
        = F ∘ fun θ => (PathSample.linkRegime (extractHyper θ) i j t, θ) := rfl
    rw [hcomp]
    exact hF.comp (hreg_m.prodMk measurable_id)
  have hlv_m : Measurable fun ω : DynSpace H R => ENNReal.ofReal (max 0 (ω (.pktJitExp i j q))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.max
      (measurable_pi_apply (DynCoord.pktJitExp i j q)))
  have hpm : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (Real.exp 1)
        * (ENNReal.ofReal (scale (PathSample.linkRegime (extractHyper p.1) i j t) p.1)
          * ENNReal.ofReal (max 0 (p.2 (.pktJitExp i j q)))) :=
    measurable_const.mul ((hsc_m.comp measurable_fst).mul (hlv_m.comp measurable_snd))
  unfold unifiedMeasure
  rw [lintegral_prod _ hpm.aemeasurable]
  have hinner : ∀ θ : HyperSpace H R,
      ∫⁻ ω, ENNReal.ofReal (Real.exp 1)
          * (ENNReal.ofReal (scale (PathSample.linkRegime (extractHyper θ) i j t) θ)
            * ENNReal.ofReal (max 0 (ω (.pktJitExp i j q)))) ∂dynMeasure
        = ENNReal.ofReal (Real.exp 1)
          * ENNReal.ofReal (scale (PathSample.linkRegime (extractHyper θ) i j t) θ) := fun θ => by
    simp_rw [← mul_assoc]
    rw [lintegral_const_mul _ hlv_m]
    have hlv1 : ∫⁻ ω : DynSpace H R, ENNReal.ofReal (max 0 (ω (.pktJitExp i j q)))
        ∂dynMeasure = 1 := by
      have hm : Measurable fun x : ℝ => ENNReal.ofReal (max 0 x) := by fun_prop
      rw [(hasLaw_dynEval (.pktJitExp i j q)).lintegral_comp hm.aemeasurable]
      change ∫⁻ x : ℝ, ENNReal.ofReal (max 0 x) ∂unitExp = 1
      simpa using unitExp_lintegral_pow 1
    rw [hlv1, mul_one]
  simp_rw [hinner]
  rw [lintegral_const_mul _ hsc_m]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  let C : ℝ≥0∞ := (∫⁻ θ, ENNReal.ofReal (A θ ^ 2) ∂hyperMeasure)
    + ENNReal.ofReal (Real.exp (2 * Real.log population.packetJitter.median + (2 * population.packetJitter.logSd) ^ 2 / 2))
  have hC_lt : C < ⊤ := ENNReal.add_lt_top.mpr ⟨hA2, ENNReal.ofReal_lt_top⟩
  refine lt_of_le_of_lt ?_ hC_lt
  let xiPN' : NonSwSpace H R → ℝ := fun s => max (networkNonSw i s) (networkNonSw j s)
  have hxiPN'_m : Measurable xiPN' :=
    (measurable_networkNonSw i).max (measurable_networkNonSw j)
  refine lintegral_regimeIndexed_le
    (reg := fun θ => PathSample.linkRegime (extractHyper θ) i j t)
    (reg' := fun s => regimeIdx (pausedPath (swEval (.swLinkCells i j) trivial s))
      (PathSample.logNorm (Real.log population.linkSwitchRate.median) population.linkSwitchRate.logSd
        (swEval (.swLinkRateG i j) trivial s)) t)
    (fun _ => rfl)
    ((measurable_regimeIdx_uncurry
      (fun u => (measurable_pausedPath u).comp (measurable_swEval (.swLinkCells i j) trivial))
      (fun _ => pausedPath_rightContinuous _)
      (((measurable_swEval (.swLinkRateG i j) trivial).const_mul population.linkSwitchRate.logSd).const_add _).exp).comp
      (measurable_id.prodMk measurable_const))
    (f := fun m θ => ENNReal.ofReal (scale m θ))
    (f' := fun m s => ENNReal.ofReal (PathSample.logNorm
      (Real.log population.packetJitter.median + population.packetJitter.slope * xiPN' s) population.packetJitter.logSd
      (nonSwEval (.linkRegimeParam i j LinkDraw.packetScale m) (by simp [isSwitchCoord]) s)))
    (fun _ _ => rfl)
    (fun m => ENNReal.measurable_ofReal.comp
      (((hxiPN'_m.const_mul population.packetJitter.slope).const_add _).add
        ((measurable_nonSwEval (.linkRegimeParam i j LinkDraw.packetScale m) (by simp [isSwitchCoord])).const_mul
          population.packetJitter.logSd) |>.exp))
    fun m => ?_
  have heq : ∀ θ : HyperSpace H R,
      scale m θ = A θ * Real.exp (Real.log population.packetJitter.median
        + population.packetJitter.logSd * θ (.linkRegimeParam i j LinkDraw.packetScale m)) := by
    intro θ
    dsimp only [scale, A, PathSample.logNorm]
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [heq]
  exact lintegral_macro_logNorm_le hAm (hasLaw_hyperEval (.linkRegimeParam i j LinkDraw.packetScale m))
    (Real.log population.packetJitter.median) population.packetJitter.logSd

theorem integrable_pktJitter (i j : H) (t : Time) (q : ℕ) :
    Integrable (fun p : UnifiedSpace H R =>
      PathSample.pktJitter (extractHyper p.1) (extractDyn p.2) i j t q) unifiedMeasure := by
  refine ⟨(measurable_pktJitter i j t q).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun p => PathSample.pktJitter_nonneg _ _ i j t q)]
  exact lintegral_pktJitter_lt_top i j t q

private theorem measurable_devGP_uncurry (x : Option (Fin R)) (idx : DeviceGP) :
    Measurable fun p : HyperSpace H R × Time => PathSample.devGP (extractHyper p.1) x idx p.2 := by
  show Measurable fun p : HyperSpace H R × Time =>
    stationaryPath 1 1 (p.1 (.devModGP x idx))
      (p.2 / Real.exp (Real.log population.deviceModulationTime.median + population.deviceModulationTime.logSd * p.1 (.devModTimeG x idx)))
  have h1 : Measurable fun p : HyperSpace H R × Time => p.1 (.devModGP x idx) :=
    (measurable_pi_apply (HyperCoord.devModGP x idx)).comp measurable_fst
  have h2 : Measurable fun p : HyperSpace H R × Time =>
      p.2 / Real.exp (Real.log population.deviceModulationTime.median + population.deviceModulationTime.logSd * p.1 (.devModTimeG x idx)) := by fun_prop
  exact (measurable_stationaryPath_uncurry 1 1).comp (h1.prodMk h2)

theorem measurable_devCbJitter (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ) (t : Time) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t := by
  let h := PathSample.devHost dep x
  have hreg := measurable_hostRegime (H := H) (R := R) h t
  have hgp : Measurable fun θ : HyperSpace H R => PathSample.devGP (extractHyper θ) x DeviceGP.callback t :=
    (measurable_devGP_uncurry x DeviceGP.callback).comp (measurable_id.prodMk measurable_const)
  let F : ℤ × HyperSpace H R → ℝ := fun z =>
    PathSample.logNorm (Real.log population.callback.median + population.callback.slope * z.2 (.xiHostOs h)) population.callback.logSd
        (z.2 (.devRegimeParam x DeviceDraw.callbackScale z.1))
      * Real.exp (sigmoid (population.volatilityCenter + population.volatilityWidth * z.2 (.devRegimeParam x DeviceDraw.callbackVolatility z.1))
          * Real.tanh (PathSample.devGP (extractHyper z.2) x DeviceGP.callback t))
  have hF : Measurable F := measurable_from_prod_countable_right fun m => by
    have hos : Measurable fun θ : HyperSpace H R => θ (.xiHostOs h) :=
      measurable_pi_apply (HyperCoord.xiHostOs h)
    have h0 : Measurable fun θ : HyperSpace H R => θ (.devRegimeParam x DeviceDraw.callbackScale m) :=
      measurable_pi_apply (HyperCoord.devRegimeParam x DeviceDraw.callbackScale m)
    have h1 : Measurable fun θ : HyperSpace H R => θ (.devRegimeParam x DeviceDraw.callbackVolatility m) :=
      measurable_pi_apply (HyperCoord.devRegimeParam x DeviceDraw.callbackVolatility m)
    have hm1 : Measurable fun θ : HyperSpace H R =>
        PathSample.logNorm (Real.log population.callback.median + population.callback.slope * θ (.xiHostOs h)) population.callback.logSd
          (θ (.devRegimeParam x DeviceDraw.callbackScale m)) :=
      (((hos.const_mul population.callback.slope).const_add _).add (h0.const_mul population.callback.logSd)).exp
    have hm2 : Measurable fun θ : HyperSpace H R =>
        sigmoid (population.volatilityCenter + population.volatilityWidth * θ (.devRegimeParam x DeviceDraw.callbackVolatility m)) :=
      measurable_sigmoid.comp ((h1.const_mul population.volatilityWidth).const_add _)
    exact hm1.mul ((hm2.mul (Streaming.continuous_tanh.measurable.comp hgp)).exp)
  have hθ_m : Measurable fun p : UnifiedSpace H R =>
      F (PathSample.hostRegime (extractHyper p.1) h t, p.1) :=
    (hF.comp (hreg.prodMk measurable_id)).comp measurable_fst
  have hω_m : Measurable fun p : UnifiedSpace H R => max (0 : ℝ) (p.2 (.devCbExp x b)) :=
    measurable_const.max ((measurable_pi_apply (DynCoord.devCbExp x b)).comp measurable_snd)
  exact hθ_m.mul hω_m

theorem lintegral_devCbJitter_lt_top (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ)
    (t : Time) :
    ∫⁻ p : UnifiedSpace H R,
      ENNReal.ofReal (PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t)
      ∂unifiedMeasure < ⊤ := by
  let h := PathSample.devHost dep x
  let A : HyperSpace H R → ℝ := fun θ => Real.exp (0 + population.callback.slope * θ (.xiHostOs h))
  have hAm : Measurable A := by fun_prop
  have hA2 : ∫⁻ θ, ENNReal.ofReal (A θ ^ 2) ∂hyperMeasure < ⊤ :=
    lintegral_logNorm_hasLaw_pow_lt_top (hasLaw_hyperEval (.xiHostOs h)) 0 population.callback.slope 2
  let scale : ℤ → HyperSpace H R → ℝ := fun m θ =>
    PathSample.logNorm (Real.log population.callback.median + population.callback.slope * θ (.xiHostOs h)) population.callback.logSd
      (θ (.devRegimeParam x DeviceDraw.callbackScale m))
  have hle : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal (PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t)
        ≤ ENNReal.ofReal (Real.exp 1)
          * (ENNReal.ofReal (scale (PathSample.hostRegime (extractHyper p.1) h t) p.1)
            * ENNReal.ofReal (max 0 (p.2 (.devCbExp x b)))) := by
    intro p
    set m := PathSample.hostRegime (extractHyper p.1) h t
    rw [← ENNReal.ofReal_mul (PathSample.logNorm_pos _ _ _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.devCbJitter PathSample.xiOs
    dsimp only [scale, h, extractHyper, extractHyperCoord, extractDyn, extractDynCoord, id]
    have hvol := sigmoid_lt_one (population.volatilityCenter + population.volatilityWidth * p.1 (.devRegimeParam x DeviceDraw.callbackVolatility m))
    have hvol0 := sigmoid_pos (population.volatilityCenter + population.volatilityWidth * p.1 (.devRegimeParam x DeviceDraw.callbackVolatility m))
    have htanh : Real.tanh (PathSample.devGP (extractHyper p.1) x DeviceGP.callback t) ≤ 1 :=
      (abs_le.mp (Streaming.abs_tanh_le_one _)).2
    have hexp : Real.exp (sigmoid (population.volatilityCenter + population.volatilityWidth * p.1 (.devRegimeParam x DeviceDraw.callbackVolatility m))
        * Real.tanh (PathSample.devGP (extractHyper p.1) x DeviceGP.callback t)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hvol0.le (sub_nonneg.mpr htanh)])
    have hsc := (PathSample.logNorm_pos (Real.log population.callback.median + population.callback.slope * p.1 (.xiHostOs h))
      population.callback.logSd (p.1 (.devRegimeParam x DeviceDraw.callbackScale m))).le
    have hlv : 0 ≤ max (0 : ℝ) (p.2 (.devCbExp x b)) := le_max_left _ _
    have h1 := mul_le_mul_of_nonneg_left hexp hsc
    have h2 := mul_le_mul_of_nonneg_right h1 hlv
    have hm_eq : PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) t = m := rfl
    rw [hm_eq]
    linarith
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  have hreg_m := measurable_hostRegime (H := H) (R := R) h t
  have hsc_m : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (scale (PathSample.hostRegime (extractHyper θ) h t) θ) := by
    let F : ℤ × HyperSpace H R → ℝ≥0∞ := fun z => ENNReal.ofReal (scale z.1 z.2)
    have hF : Measurable F := measurable_from_prod_countable_right fun m => by
      change Measurable fun θ : HyperSpace H R => ENNReal.ofReal (scale m θ)
      unfold scale PathSample.logNorm
      fun_prop
    have hcomp : (fun θ : HyperSpace H R =>
          ENNReal.ofReal (scale (PathSample.hostRegime (extractHyper θ) h t) θ))
        = F ∘ fun θ => (PathSample.hostRegime (extractHyper θ) h t, θ) := rfl
    rw [hcomp]
    exact hF.comp (hreg_m.prodMk measurable_id)
  have hlv_m : Measurable fun ω : DynSpace H R => ENNReal.ofReal (max 0 (ω (.devCbExp x b))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.max
      (measurable_pi_apply (DynCoord.devCbExp x b)))
  have hpm : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (Real.exp 1)
        * (ENNReal.ofReal (scale (PathSample.hostRegime (extractHyper p.1) h t) p.1)
          * ENNReal.ofReal (max 0 (p.2 (.devCbExp x b)))) :=
    measurable_const.mul ((hsc_m.comp measurable_fst).mul (hlv_m.comp measurable_snd))
  unfold unifiedMeasure
  rw [lintegral_prod _ hpm.aemeasurable]
  have hinner : ∀ θ : HyperSpace H R,
      ∫⁻ ω, ENNReal.ofReal (Real.exp 1)
          * (ENNReal.ofReal (scale (PathSample.hostRegime (extractHyper θ) h t) θ)
            * ENNReal.ofReal (max 0 (ω (.devCbExp x b)))) ∂dynMeasure
        = ENNReal.ofReal (Real.exp 1)
          * ENNReal.ofReal (scale (PathSample.hostRegime (extractHyper θ) h t) θ) := fun θ => by
    simp_rw [← mul_assoc]
    rw [lintegral_const_mul _ hlv_m]
    have hlv1 : ∫⁻ ω : DynSpace H R, ENNReal.ofReal (max 0 (ω (.devCbExp x b)))
        ∂dynMeasure = 1 := by
      have hm : Measurable fun z : ℝ => ENNReal.ofReal (max 0 z) := by fun_prop
      rw [(hasLaw_dynEval (.devCbExp x b)).lintegral_comp hm.aemeasurable]
      change ∫⁻ z : ℝ, ENNReal.ofReal (max 0 z) ∂unitExp = 1
      simpa using unitExp_lintegral_pow 1
    rw [hlv1, mul_one]
  simp_rw [hinner]
  rw [lintegral_const_mul _ hsc_m]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  let C : ℝ≥0∞ := (∫⁻ θ, ENNReal.ofReal (A θ ^ 2) ∂hyperMeasure)
    + ENNReal.ofReal (Real.exp (2 * Real.log population.callback.median + (2 * population.callback.logSd) ^ 2 / 2))
  have hC_lt : C < ⊤ := ENNReal.add_lt_top.mpr ⟨hA2, ENNReal.ofReal_lt_top⟩
  refine lt_of_le_of_lt ?_ hC_lt
  refine lintegral_regimeIndexed_le
    (reg := fun θ => PathSample.hostRegime (extractHyper θ) h t)
    (reg' := fun s => regimeIdx (pausedPath (swEval (.swHostCells h) trivial s))
      (PathSample.logNorm (Real.log population.hostSwitchRate.median) population.hostSwitchRate.logSd
        (swEval (.swHostRateG h) trivial s)) t)
    (fun _ => rfl)
    ((measurable_regimeIdx_uncurry
      (fun u => (measurable_pausedPath u).comp (measurable_swEval (.swHostCells h) trivial))
      (fun _ => pausedPath_rightContinuous _)
      (((measurable_swEval (.swHostRateG h) trivial).const_mul population.hostSwitchRate.logSd).const_add _).exp).comp
      (measurable_id.prodMk measurable_const))
    (f := fun m θ => ENNReal.ofReal (scale m θ))
    (f' := fun m s => ENNReal.ofReal (PathSample.logNorm
      (Real.log population.callback.median + population.callback.slope * nonSwEval (.xiHostOs h) (by simp [isSwitchCoord]) s)
      population.callback.logSd (nonSwEval (.devRegimeParam x DeviceDraw.callbackScale m) (by simp [isSwitchCoord]) s)))
    (fun _ _ => rfl)
    (fun m => ENNReal.measurable_ofReal.comp
      ((((measurable_nonSwEval (.xiHostOs h) (by simp [isSwitchCoord])).const_mul
        population.callback.slope).const_add _).add
        ((measurable_nonSwEval (.devRegimeParam x DeviceDraw.callbackScale m) (by simp [isSwitchCoord])).const_mul
          population.callback.logSd) |>.exp))
    fun m => ?_
  have heq : ∀ θ : HyperSpace H R,
      scale m θ = A θ * Real.exp (Real.log population.callback.median + population.callback.logSd * θ (.devRegimeParam x DeviceDraw.callbackScale m)) := by
    intro θ
    dsimp only [scale, A, PathSample.logNorm]
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [heq]
  exact lintegral_macro_logNorm_le hAm (hasLaw_hyperEval (.devRegimeParam x DeviceDraw.callbackScale m))
    (Real.log population.callback.median) population.callback.logSd

theorem integrable_devCbJitter (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ) (t : Time) :
    Integrable (fun p : UnifiedSpace H R =>
      PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t) unifiedMeasure := by
  refine ⟨(measurable_devCbJitter dep x b t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun p => PathSample.devCbJitter_nonneg _ _ dep x b t)]
  exact lintegral_devCbJitter_lt_top dep x b t

end PopulationMoments

/-! ### 4.2 Non-degeneracy: strictly positive probability of nonzero backlogs at time `0` -/

private theorem gaussianReal_Iic_pos (a : ℝ) : 0 < (gaussianReal 0 1) (Set.Iic a) := by
  refine lt_of_lt_of_le ?_ (measure_mono (show Set.Icc (a - 1) a ⊆ Set.Iic a from fun _ hx => hx.2))
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  rw [lintegral_pos_iff_support (measurable_gaussianPDF 0 1), Measure.restrict_apply']
  · have hsupp : Function.support (gaussianPDF 0 1) = Set.univ := by
      ext x; simp
    rw [hsupp, Set.univ_inter, Real.volume_Icc, sub_sub_cancel]
    exact ENNReal.ofReal_pos.mpr zero_lt_one
  · exact measurableSet_Icc

private theorem hyperMeasure_sw_zero_pos
    {swCells : HyperSpace H R → Cells} {swRateG : HyperSpace H R → ℝ}
    (hind : IndepFun swCells swRateG hyperMeasure)
    (hlaw_c : HasLaw swCells (cellsLaw 1 (Measure.dirac (1 : ℝ))) hyperMeasure)
    (hlaw_r : HasLaw swRateG (gaussianReal 0 1) hyperMeasure)
    (μ_sw : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < hyperMeasure {θ : HyperSpace H R |
      pausedPath (swCells θ) (-(PathSample.logNorm μ_sw σ (swRateG θ))) = 0} := by
  have hsub : swCells ⁻¹' {c : Cells | pausedPath c (-1) = 0} ∩ swRateG ⁻¹' Set.Iic (-μ_sw / σ)
      ⊆ {θ : HyperSpace H R |
          pausedPath (swCells θ) (-(PathSample.logNorm μ_sw σ (swRateG θ))) = 0} := by
    intro θ ⟨hc, hr⟩
    have hlam_pos : 0 < PathSample.logNorm μ_sw σ (swRateG θ) := PathSample.logNorm_pos _ _ _
    have hlam_le : PathSample.logNorm μ_sw σ (swRateG θ) ≤ 1 := by
      unfold PathSample.logNorm
      exact Real.exp_le_one_iff.mpr (by
        have hz := (le_div_iff₀ hσ).mp (Set.mem_Iic.mp hr)
        linarith only [hz])
    have hle1 : pausedPath (swCells θ) (-1)
        ≤ pausedPath (swCells θ) (-(PathSample.logNorm μ_sw σ (swRateG θ))) :=
      pausedPath_monotone _ (by linarith)
    have hle2 : pausedPath (swCells θ) (-(PathSample.logNorm μ_sw σ (swRateG θ)))
        ≤ pausedPath (swCells θ) 0 :=
      pausedPath_monotone _ (by linarith)
    rw [pausedPath_zero] at hle2
    have hc0 : pausedPath (swCells θ) (-1) = 0 := hc
    show pausedPath (swCells θ) (-(PathSample.logNorm μ_sw σ (swRateG θ))) = 0
    linarith
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have hm_c : MeasurableSet {c : Cells | pausedPath c (-1) = 0} :=
    (measurableSet_singleton 0).preimage (measurable_pausedPath (-1))
  have hmap_c : hyperMeasure (swCells ⁻¹' {c : Cells | pausedPath c (-1) = 0})
      = (cellsLaw 1 (Measure.dirac (1 : ℝ))) {c : Cells | pausedPath c (-1) = 0} := by
    rw [← hlaw_c.map_eq, Measure.map_apply_of_aemeasurable hlaw_c.aemeasurable hm_c]
  have hmap_r : hyperMeasure (swRateG ⁻¹' Set.Iic (-μ_sw / σ))
      = (gaussianReal 0 1) (Set.Iic (-μ_sw / σ)) := by
    rw [← hlaw_r.map_eq, Measure.map_apply_of_aemeasurable hlaw_r.aemeasurable measurableSet_Iic]
  have h1_eq : (cellsLaw 1 (Measure.dirac (1 : ℝ))) {c : Cells | pausedPath c (-1) = 0}
      = pauseLaw 1 (Measure.dirac (1 : ℝ)) {0} := by
    have hdirac : (Measure.dirac (1 : ℝ)) (Set.Iic 0) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ Set.Iic 0)]
    have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) hdirac
      (by norm_num : (-1 : ℝ) ≤ 0)
    have hset : {c : Cells | pausedPath c (-1) = 0}
        = (fun c : Cells => pausedPath c 0 - pausedPath c (-1)) ⁻¹' {0} := by
      ext c; simp [pausedPath_zero]
    rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
      hlaw.map_eq]
    simp
  rw [hind.measure_inter_preimage_eq_mul _ _ hm_c measurableSet_Iic, hmap_c, h1_eq, hmap_r]
  exact ENNReal.mul_pos (pauseLaw_dirac_one_zero_pos 1).ne' (gaussianReal_Iic_pos (-μ_sw / σ)).ne'

private theorem unified_twoPhase_backlog_pos
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    (hsw0 : ∀ θ, sw θ 0 = 0) (hswm : ∀ θ, Monotone (sw θ))
    (hsw_rc : ∀ θ t, ContinuousWithinAt (sw θ) (Set.Ici t) t)
    (hsw_m : ∀ t, Measurable fun θ => sw θ t)
    (hlam_nn : ∀ θ, 0 ≤ lamSw θ) (hlam_m : Measurable lamSw)
    (hsw_zero_pos : 0 < hyperMeasure {θ : HyperSpace H R | sw θ (-lamSw θ) = 0})
    {load : HyperSpace H R → ℤ → Time → ℝ}
    (hload_cont : ∀ θ m, Continuous (load θ m))
    (hload_pos : ∀ θ m u, 0 < load θ m u)
    {cap : ℝ} (hload_le : ∀ θ m u, load θ m u ≤ cap)
    (hload0_m : Measurable fun p : HyperSpace H R × Time => load p.1 0 p.2)
    {mean₁ mean₂ : HyperSpace H R → ℤ → ℝ}
    (hm₁_pos : ∀ θ m, 0 < mean₁ θ m) (hm₂_pos : ∀ θ m, 0 < mean₂ θ m)
    (hm₁0_m : Measurable fun θ => mean₁ θ 0) (hm₂0_m : Measurable fun θ => mean₂ θ 0)
    {w : HyperSpace H R → ℤ → ℝ}
    (hw_pos : ∀ θ m, 0 < w θ m) (hw_lt : ∀ θ m, w θ m < 1)
    (hw0_m : Measurable fun θ => w θ 0)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell₁0_m : Measurable fun ω => cell₁ ω 0)
    (hcell₁0_law : HasLaw (fun ω => cell₁ ω 0) (cellsLaw 1 unitExp) dynMeasure)
    (htame : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (switchedCoxRaw (sw p.1) (lamSw p.1)
        (fun m t => w p.1 m * load p.1 m t / (w p.1 m * mean₁ p.1 m + (1 - w p.1 m) * mean₂ p.1 m))
        (fun m t => (1 - w p.1 m) * load p.1 m t
          / (w p.1 m * mean₁ p.1 m + (1 - w p.1 m) * mean₂ p.1 m))
        (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)))) :
    let r₁ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
      w θ m * load θ m t / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m)
    let r₂ : HyperSpace H R → ℤ → Time → ℝ := fun θ m t =>
      (1 - w θ m) * load θ m t / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m)
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (switchedCox (sw p.1) (lamSw p.1) (r₁ p.1) (r₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))) 0} := by
  intro r₁ r₂
  have hμ_pos : ∀ θ m, 0 < w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m := fun θ m =>
    add_pos (mul_pos (hw_pos θ m) (hm₁_pos θ m))
      (mul_pos (sub_pos.mpr (hw_lt θ m)) (hm₂_pos θ m))
  have hr₁_cont : ∀ θ m, Continuous (r₁ θ m) := fun θ m =>
    (continuous_const.mul (hload_cont θ m)).div_const _
  have hr₂_cont : ∀ θ m, Continuous (r₂ θ m) := fun θ m =>
    (continuous_const.mul (hload_cont θ m)).div_const _
  have hr₁_pos : ∀ θ m u, 0 < r₁ θ m u := fun θ m u =>
    div_pos (mul_pos (hw_pos θ m) (hload_pos θ m u)) (hμ_pos θ m)
  have hr₂_nn : ∀ θ m u, 0 ≤ r₂ θ m u := fun θ m u =>
    div_nonneg (mul_nonneg (sub_pos.mpr (hw_lt θ m)).le (hload_pos θ m u).le) (hμ_pos θ m).le
  have hbdd₁ : ∀ θ m u,
      r₁ θ m u ≤ w θ m * cap / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m) :=
    fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_le θ m u) (hw_pos θ m).le) (hμ_pos θ m).le
  have hbdd₂ : ∀ θ m u,
      r₂ θ m u ≤ (1 - w θ m) * cap / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m) :=
    fun θ m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_le θ m u) (sub_pos.mpr (hw_lt θ m)).le) (hμ_pos θ m).le
  let I₁ : HyperSpace H R → ℝ := fun θ => -regimeCumIntensity (sw θ) (lamSw θ) (r₁ θ) 0 (-1)
  have hr₁0_m : Measurable fun p : HyperSpace H R × Time => r₁ p.1 0 p.2 :=
    ((hw0_m.comp measurable_fst).mul hload0_m).div
      (((hw0_m.comp measurable_fst).mul (hm₁0_m.comp measurable_fst)).add
        ((measurable_const.sub (hw0_m.comp measurable_fst)).mul (hm₂0_m.comp measurable_fst)))
  have hI₁_m : Measurable I₁ := by
    have hreg := measurable_regimeIdx_uncurry hsw_m hsw_rc hlam_m
    have hms : MeasurableSet {p : HyperSpace H R × Time | regimeIdx (sw p.1) (lamSw p.1) p.2 = 0} :=
      (measurableSet_singleton 0).preimage hreg
    have hint_m : Measurable fun p : HyperSpace H R × Time =>
        if regimeIdx (sw p.1) (lamSw p.1) p.2 = 0 then r₁ p.1 0 p.2 else 0 :=
      hr₁0_m.ite hms measurable_const
    have heq : I₁ = fun θ => ∫ u, (if regimeIdx (sw θ) (lamSw θ) u = 0 then r₁ θ 0 u else 0)
        ∂(volume.restrict (Set.Ioc (-1 : ℝ) 0)) := by
      funext θ
      dsimp only [I₁]
      rw [regimeCumIntensity_neg_eq, intervalIntegral.integral_of_le (by norm_num)]
    rw [heq]
    exact hint_m.stronglyMeasurable.integral_prod_right'.measurable
  let A : Set (UnifiedSpace H R) :=
    {p | 1 < mean₁ p.1 0 * (-pausedPath (cell₁ p.2 0) (-I₁ p.1))}
  have hA_m : MeasurableSet A := by
    have harg : Measurable fun p : UnifiedSpace H R => (cell₁ p.2 0, -I₁ p.1) :=
      (hcell₁0_m.comp measurable_snd).prodMk (hI₁_m.neg.comp measurable_fst)
    exact measurableSet_lt measurable_const
      ((hm₁0_m.comp measurable_fst).mul (measurable_pausedPath_uncurry.comp harg).neg)
  have hA_pos : 0 < unifiedMeasure A := by
    unfold unifiedMeasure
    rw [Measure.prod_apply hA_m, lintegral_pos_iff_support (measurable_measure_prodMk_left hA_m)]
    refine lt_of_lt_of_le hsw_zero_pos (measure_mono fun θ hθ => ?_)
    show dynMeasure (Prod.mk θ ⁻¹' A) ≠ 0
    have hI₁_pos : 0 < I₁ θ := by
      dsimp only [I₁]
      rw [regimeCumIntensity_neg_eq]
      have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 0,
          (if regimeIdx (sw θ) (lamSw θ) u = 0 then r₁ θ 0 u else 0) = r₁ θ 0 u := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num)] at hu
        have h1 : sw θ (-lamSw θ) ≤ sw θ (lamSw θ * u) :=
          hswm θ (by nlinarith [hlam_nn θ, hu.1])
        have h2 : sw θ (lamSw θ * u) ≤ sw θ 0 :=
          hswm θ (by nlinarith [hlam_nn θ, hu.2])
        have hsw_u : sw θ (lamSw θ * u) = 0 := by
          have h0' : sw θ (-lamSw θ) = 0 := hθ
          linarith [hsw0 θ]
        have hreg_u : regimeIdx (sw θ) (lamSw θ) u = 0 := by
          unfold regimeIdx; rw [hsw_u]; simp
        rw [ite_eq_left hreg_u]
      rw [intervalIntegral.integral_congr hcongr]
      exact intervalIntegral.integral_pos (by norm_num) (hr₁_cont θ 0).continuousOn
        (fun u _ => (hr₁_pos θ 0 u).le) ⟨0, by norm_num, hr₁_pos θ 0 0⟩
    have hsub_law : HasLaw (fun ω => -pausedPath (cell₁ ω 0) (-I₁ θ))
        (pauseLaw (Real.toNNReal (I₁ θ)) unitExp) dynMeasure := by
      have h1 := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero (neg_nonpos.mpr hI₁_pos.le)
      have h2 : (fun c : Cells => pausedPath c 0 - pausedPath c (-I₁ θ))
          = fun c => -pausedPath c (-I₁ θ) := by
        funext c; rw [pausedPath_zero, zero_sub]
      rw [h2, NNReal.coe_one, one_mul, zero_sub, neg_neg] at h1
      dsimp only [I₁]
      rw [neg_neg]
      exact h1.fun_comp hcell₁0_law
    have hsec : Prod.mk θ ⁻¹' A
        = (fun ω => -pausedPath (cell₁ ω 0) (-I₁ θ)) ⁻¹' Set.Ioi (1 / mean₁ θ 0) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ioi, A, Set.mem_ofPred_eq]
      rw [div_lt_iff₀' (hm₁_pos θ 0)]
    rw [hsec, ← Measure.map_apply_of_aemeasurable hsub_law.aemeasurable measurableSet_Ioi,
      hsub_law.map_eq]
    have hnn_pos : 0 < Real.toNNReal (I₁ θ) := Real.toNNReal_pos.mpr hI₁_pos
    exact (pauseLaw_unitExp_Ioi_pos hnn_pos (div_nonneg zero_le_one (hm₁_pos θ 0).le)).ne'
  let raw : UnifiedSpace H R → Time → ℝ := fun p =>
    switchedCoxRaw (sw p.1) (lamSw p.1) (r₁ p.1) (r₂ p.1) (mean₁ p.1) (mean₂ p.1)
      (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
  have hsub : A ∩ {p | Tame (raw p)}
      ⊆ {p : UnifiedSpace H R |
          0 < backlog (switchedCox (sw p.1) (lamSw p.1) (r₁ p.1) (r₂ p.1) (mean₁ p.1) (mean₂ p.1)
            (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))) 0} := by
    rintro p ⟨hpA, hpt⟩
    have hmono_p : Monotone (raw p) :=
      switchedCoxRaw_monotone (hsw0 p.1) (hswm p.1) (hlam_nn p.1) (hr₁_cont p.1) (hr₂_cont p.1)
        (fun m u => (hr₁_pos p.1 m u).le) (hr₂_nn p.1) (hbdd₁ p.1) (hbdd₂ p.1)
        (fun m => (hm₁_pos p.1 m).le) (fun m => (hm₂_pos p.1 m).le)
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
        (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
    have heq_p := switchedCox_eq_raw hpt hmono_p
    show 0 < backlog (switchedCox (sw p.1) (lamSw p.1) (r₁ p.1) (r₂ p.1) (mean₁ p.1) (mean₂ p.1)
      (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))) 0
    rw [heq_p]
    have hbl := (isBacklog_backlog hpt hmono_p 0).1 ⟨-1, by norm_num, rfl⟩
    have hraw0 : raw p 0 = 0 :=
      switchedCoxRaw_zero _ _ _ _ _ (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
    have hraw_ge : mean₁ p.1 0 * (-pausedPath (cell₁ p.2 0) (-I₁ p.1)) ≤ -raw p (-1) := by
      unfold raw switchedCoxRaw
      rw [← Finset.sum_neg_distrib]
      have h0mem : (0 : ℤ) ∈ Finset.Icc (min 0 (regimeIdx (sw p.1) (lamSw p.1) (-1)))
          (max 0 (regimeIdx (sw p.1) (lamSw p.1) (-1))) :=
        Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩
      have hterm_nn : ∀ m : ℤ,
          0 ≤ -(mean₁ p.1 m * pausedPath (cell₁ p.2 m)
              (regimeCumIntensity (sw p.1) (lamSw p.1) (r₁ p.1) m (-1))
            + mean₂ p.1 m * pausedPath (cell₂ p.2 m)
              (regimeCumIntensity (sw p.1) (lamSw p.1) (r₂ p.1) m (-1))) := fun m => by
        have hI1_le : regimeCumIntensity (sw p.1) (lamSw p.1) (r₁ p.1) m (-1) ≤ 0 := by
          rw [← regimeCumIntensity_zero (sw p.1) (lamSw p.1) (r₁ p.1) m]
          exact regimeCumIntensity_mono (hswm p.1) (hlam_nn p.1) m (hr₁_cont p.1 m)
            (fun u => (hr₁_pos p.1 m u).le) (hbdd₁ p.1 m) (by norm_num)
        have hI2_le : regimeCumIntensity (sw p.1) (lamSw p.1) (r₂ p.1) m (-1) ≤ 0 := by
          rw [← regimeCumIntensity_zero (sw p.1) (lamSw p.1) (r₂ p.1) m]
          exact regimeCumIntensity_mono (hswm p.1) (hlam_nn p.1) m (hr₂_cont p.1 m)
            (hr₂_nn p.1 m) (hbdd₂ p.1 m) (by norm_num)
        have hp1_le : pausedPath (cell₁ p.2 m)
            (regimeCumIntensity (sw p.1) (lamSw p.1) (r₁ p.1) m (-1)) ≤ 0 := by
          rw [← pausedPath_zero (cell₁ p.2 m)]; exact pausedPath_monotone _ hI1_le
        have hp2_le : pausedPath (cell₂ p.2 m)
            (regimeCumIntensity (sw p.1) (lamSw p.1) (r₂ p.1) m (-1)) ≤ 0 := by
          rw [← pausedPath_zero (cell₂ p.2 m)]; exact pausedPath_monotone _ hI2_le
        nlinarith [hm₁_pos p.1 m, hm₂_pos p.1 m]
      have hsingle := Finset.single_le_sum (fun m _ => hterm_nn m) h0mem
      have h2_nn : 0 ≤ -(mean₂ p.1 0 * pausedPath (cell₂ p.2 0)
          (regimeCumIntensity (sw p.1) (lamSw p.1) (r₂ p.1) 0 (-1))) := by
        have hI2_le : regimeCumIntensity (sw p.1) (lamSw p.1) (r₂ p.1) 0 (-1) ≤ 0 := by
          rw [← regimeCumIntensity_zero (sw p.1) (lamSw p.1) (r₂ p.1) 0]
          exact regimeCumIntensity_mono (hswm p.1) (hlam_nn p.1) 0 (hr₂_cont p.1 0)
            (hr₂_nn p.1 0) (hbdd₂ p.1 0) (by norm_num)
        have hp2_le : pausedPath (cell₂ p.2 0)
            (regimeCumIntensity (sw p.1) (lamSw p.1) (r₂ p.1) 0 (-1)) ≤ 0 := by
          rw [← pausedPath_zero (cell₂ p.2 0)]; exact pausedPath_monotone _ hI2_le
        nlinarith [hm₂_pos p.1 0]
      dsimp only [I₁]
      rw [neg_neg]
      linarith
    have hA' : 1 < mean₁ p.1 0 * (-pausedPath (cell₁ p.2 0) (-I₁ p.1)) := hpA
    linarith
  have hnull : unifiedMeasure {p : UnifiedSpace H R | Tame (raw p)}ᶜ = 0 := ae_iff.mp htame
  have hA_le : unifiedMeasure A ≤ unifiedMeasure (A ∩ {p | Tame (raw p)}) := by
    have hcov : A ⊆ (A ∩ {p | Tame (raw p)}) ∪ {p | Tame (raw p)}ᶜ := fun p hp => by
      by_cases ht : Tame (raw p)
      · exact Or.inl ⟨hp, ht⟩
      · exact Or.inr ht
    calc unifiedMeasure A ≤ unifiedMeasure ((A ∩ {p | Tame (raw p)}) ∪ {p | Tame (raw p)}ᶜ) :=
          measure_mono hcov
      _ ≤ unifiedMeasure (A ∩ {p | Tame (raw p)}) + unifiedMeasure {p | Tame (raw p)}ᶜ :=
          measure_union_le _ _
      _ = unifiedMeasure (A ∩ {p | Tame (raw p)}) := by rw [hnull, add_zero]
  exact lt_of_lt_of_le (lt_of_lt_of_le hA_pos hA_le) (measure_mono hsub)

private theorem indepFun_hyperCoords {c₁ c₂ : HyperCoord H R} (hne : c₁ ≠ c₂) :
    IndepFun (fun θ : HyperSpace H R => θ c₁) (fun θ : HyperSpace H R => θ c₂) hyperMeasure :=
  (iIndepFun_infinitePi (P := hyperCoordLaw (H := H) (R := R))
    (X := fun _ x => x) (fun _ => measurable_id)).indepFun hne

-- Two identical exponential phases receive equal shares of the load.
-- The half comes from splitting one intensity between two independent cells.
private theorem half_rate (l d : ℝ) :
    1 / 2 * l / (1 / 2 * d + 1 / 2 * d) = l / (2 * d) := by
  rw [show 1 / 2 * d + 1 / 2 * d = d by ring, div_mul_eq_div_div]
  ring

set_option linter.concreteInstances false
variable [population : WorldPrior ℝ] [support : TimingSupport population]

theorem macHolPausedRaw_laws (i j : H) :
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (macHolPausedRaw (extractHyper p.1) (extractDyn p.2) i j)) ∧
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2) i j =
        macHolPausedRaw (extractHyper p.1) (extractDyn p.2) i j) ∧
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2) i j) 0} := by
  let d := population.stallDuration
  let load := fun (θ : HyperSpace H R) m (_ : Time) => PathSample.macHolLoad (extractHyper θ) i j m
  let mean := fun (θ : HyperSpace H R) m => PathSample.macHolMean (extractHyper θ) i j m
  let mean' := fun (s : NonSwSpace H R) m => PathSample.logNorm (Real.log d.median) d.logSd
    (nonSwEval (.linkMacHolParam i j StallDraw.duration m) (by simp [isSwitchCoord]) s)
  have hc := support.fractions population.stallCap (by simp [WorldPrior.fractions])
  have hl (θ m t) : load θ m t ∈ Set.Ioo (0 : ℝ) population.stallCap :=
    ⟨mul_pos hc.1 (sigmoid_pos _), mul_lt_of_lt_one_right hc.1 (sigmoid_lt_one _)⟩
  have hm (m) : Measurable fun p : HyperSpace H R × Time => load p.1 m p.2 :=
    (measurable_const.mul (measurable_sigmoid.comp
      ((measurable_const.add (measurable_const.mul ((measurable_networkScore i).max (measurable_networkScore j)))).add
        (measurable_const.mul (measurable_pi_apply
          (HyperCoord.linkMacHolParam i j StallDraw.load m : HyperCoord H R)))))).comp measurable_fst
  have hd (m) : Measurable fun s => mean' s m :=
    (measurable_const.add (measurable_const.mul (measurable_nonSwEval
      (.linkMacHolParam i j StallDraw.duration m) (by simp [isSwitchCoord])))).exp
  obtain ⟨C, hC, hbound⟩ := lintegral_sum_macro_logNorm_bound
    (x := fun _ : HyperSpace H R => 0) measurable_const (by simp)
    (Real.log d.median) (Real.log d.median) d.logSd d.logSd
  simp only [add_zero] at hbound
  have hmean (m : ℤ) :
      ∫⁻ θ, ENNReal.ofReal (mean θ m + mean θ m) ∂hyperMeasure ≤ C :=
    hbound _ _ (hasLaw_hyperEval (.linkMacHolParam i j StallDraw.duration m))
      (hasLaw_hyperEval (.linkMacHolParam i j StallDraw.duration m))
  have ht := unified_twoPhase_ae_tame (H := H) (R := R) (hcap := hc)
    (sw := fun θ => extractHyper θ (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (sw' := fun s => pausedPath (swEval (.swLinkCells i j) trivial s))
    (lamSw' := fun s => PathSample.logNorm (Real.log population.linkSwitchRate.median)
      population.linkSwitchRate.logSd (swEval (.swLinkRateG i j) trivial s))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _) (fun _ => pausedPath_rightContinuous _)
    (fun t => (measurable_pausedPath t).comp (measurable_swEval (.swLinkCells i j) trivial))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (((measurable_swEval (.swLinkRateG i j) trivial).const_mul _).const_add _).exp
    (load := load) (fun _ _ => continuous_const)
    (fun θ m t => (hl θ m t).1.le) (fun θ m t => (hl θ m t).2.le) hm
    (mean₁ := mean) (mean₂ := mean) (mean₁' := mean') (mean₂' := mean')
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    hd hd hC hmean (w := fun _ _ => 1 / 2)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ => measurable_const)
    (cell₁ := fun ω m => ω (.macHolCells i j 0 m)) (cell₂ := fun ω m => ω (.macHolCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.macHolCells i j 0 m))
    (fun m => measurable_pi_apply (DynCoord.macHolCells i j 1 m))
    (iIndepFun_dynCells_pair (idx := fun ph m => .macHolCells i j ph m) (fun _ _ => rfl)
      (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => measurable_id))
    (fun m => hasLaw_dynEval (.macHolCells i j 0 m)) (fun m => hasLaw_dynEval (.macHolCells i j 1 m))
  have hσ := support.positive population.linkSwitchRate.logSd (by
    simp only [WorldPrior.positiveInputs, List.mem_cons, or_true, true_or])
  have hd0 : Measurable fun θ => mean θ 0 :=
    (measurable_const.add (measurable_const.mul (measurable_pi_apply
      (HyperCoord.linkMacHolParam i j StallDraw.duration 0 : HyperCoord H R)))).exp
  have hp := unified_twoPhase_backlog_pos (H := H) (R := R) (cap := population.stallCap)
    (sw := fun θ => extractHyper θ (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swLinkCells i j)))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    ((measurable_const.add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.swLinkRateG i j : HyperCoord H R)))).exp)
    (hyperMeasure_sw_zero_pos (indepFun_hyperCoords (by intro he; cases he))
      (hasLaw_hyperEval (.swLinkCells i j)) (hasLaw_hyperEval (.swLinkRateG i j))
      (Real.log population.linkSwitchRate.median) hσ)
    (load := load) (fun _ _ => continuous_const)
    (fun θ m t => (hl θ m t).1) (fun θ m t => (hl θ m t).2.le) (hm 0)
    (mean₁ := mean) (mean₂ := mean)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    hd0 hd0 (w := fun _ _ => 1 / 2)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) measurable_const
    (cell₁ := fun ω m => ω (.macHolCells i j 0 m)) (cell₂ := fun ω m => ω (.macHolCells i j 1 m))
    (measurable_pi_apply (DynCoord.macHolCells i j 0 0))
    (hasLaw_dynEval (.macHolCells i j 0 0)) ht.1
  simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, half_rate] at ht hp
  exact ⟨ht.1, ht.2, hp⟩

theorem devBiasEpRaw_laws (dep : Deployment H R) (x : Option (Fin R)) :
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      Tame (devBiasEpRaw (extractHyper p.1) (extractDyn p.2) dep x)) ∧
    (∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
      PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x =
        devBiasEpRaw (extractHyper p.1) (extractDyn p.2) dep x) ∧
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) 0} := by
  let h := PathSample.devHost dep x
  let d := population.biasDuration
  let load := fun (θ : HyperSpace H R) m (_ : Time) => PathSample.devBiasLoad (extractHyper θ) dep x m
  let mean := fun (θ : HyperSpace H R) m => PathSample.devBiasMean (extractHyper θ) x m
  let mean' := fun (s : NonSwSpace H R) m => PathSample.logNorm (Real.log d.median) d.logSd
    (nonSwEval (.devBiasParam x BiasDraw.duration m) (by simp [isSwitchCoord]) s)
  have hc := support.fractions population.biasCap (by simp [WorldPrior.fractions])
  have hl (θ m t) : load θ m t ∈ Set.Ioo (0 : ℝ) population.biasCap :=
    ⟨mul_pos hc.1 (sigmoid_pos _), mul_lt_of_lt_one_right hc.1 (sigmoid_lt_one _)⟩
  have hos : Measurable fun θ : HyperSpace H R => θ (.xiHostOs h) :=
    measurable_pi_apply (HyperCoord.xiHostOs h)
  have hm (m) : Measurable fun p : HyperSpace H R × Time => load p.1 m p.2 :=
    (measurable_const.mul (measurable_sigmoid.comp
      ((measurable_const.add (measurable_const.mul hos)).add
        (measurable_const.mul (measurable_pi_apply
          (HyperCoord.devBiasParam x BiasDraw.load m : HyperCoord H R)))))).comp measurable_fst
  have hd (m) : Measurable fun s => mean' s m :=
    (measurable_const.add (measurable_const.mul (measurable_nonSwEval
      (.devBiasParam x BiasDraw.duration m) (by simp [isSwitchCoord])))).exp
  obtain ⟨C, hC, hbound⟩ := lintegral_sum_macro_logNorm_bound
    (x := fun _ : HyperSpace H R => 0) measurable_const (by simp)
    (Real.log d.median) (Real.log d.median) d.logSd d.logSd
  simp only [add_zero] at hbound
  have hmean (m : ℤ) :
      ∫⁻ θ, ENNReal.ofReal (mean θ m + mean θ m) ∂hyperMeasure ≤ C :=
    hbound _ _ (hasLaw_hyperEval (.devBiasParam x BiasDraw.duration m))
      (hasLaw_hyperEval (.devBiasParam x BiasDraw.duration m))
  have ht := unified_twoPhase_ae_tame (H := H) (R := R) (hcap := hc)
    (sw := fun θ => extractHyper θ (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (sw' := fun s => pausedPath (swEval (.swHostCells h) trivial s))
    (lamSw' := fun s => PathSample.logNorm (Real.log population.hostSwitchRate.median)
      population.hostSwitchRate.logSd (swEval (.swHostRateG h) trivial s))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _) (fun _ => pausedPath_rightContinuous _)
    (fun t => (measurable_pausedPath t).comp (measurable_swEval (.swHostCells h) trivial))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (((measurable_swEval (.swHostRateG h) trivial).const_mul _).const_add _).exp
    (load := load) (fun _ _ => continuous_const)
    (fun θ m t => (hl θ m t).1.le) (fun θ m t => (hl θ m t).2.le) hm
    (mean₁ := mean) (mean₂ := mean) (mean₁' := mean') (mean₂' := mean')
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    hd hd hC hmean (w := fun _ _ => 1 / 2)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ => measurable_const)
    (cell₁ := fun ω m => ω (.devBiasCells x 0 m)) (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
    (fun m => measurable_pi_apply (DynCoord.devBiasCells x 0 m))
    (fun m => measurable_pi_apply (DynCoord.devBiasCells x 1 m))
    (iIndepFun_dynCells_pair (idx := fun ph m => .devBiasCells x ph m) (fun _ _ => rfl)
      (fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => measurable_id))
    (fun m => hasLaw_dynEval (.devBiasCells x 0 m)) (fun m => hasLaw_dynEval (.devBiasCells x 1 m))
  have hσ := support.positive population.hostSwitchRate.logSd (by
    simp only [WorldPrior.positiveInputs, List.mem_cons, or_true, true_or])
  have hd0 : Measurable fun θ => mean θ 0 :=
    (measurable_const.add (measurable_const.mul (measurable_pi_apply
      (HyperCoord.devBiasParam x BiasDraw.duration 0 : HyperCoord H R)))).exp
  have hp := unified_twoPhase_backlog_pos (H := H) (R := R) (cap := population.biasCap)
    (sw := fun θ => extractHyper θ (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swHostCells h)))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    ((measurable_const.add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.swHostRateG h : HyperCoord H R)))).exp)
    (hyperMeasure_sw_zero_pos (indepFun_hyperCoords (by intro he; cases he))
      (hasLaw_hyperEval (.swHostCells h)) (hasLaw_hyperEval (.swHostRateG h))
      (Real.log population.hostSwitchRate.median) hσ)
    (load := load) (fun _ _ => continuous_const)
    (fun θ m t => (hl θ m t).1) (fun θ m t => (hl θ m t).2.le) (hm 0)
    (mean₁ := mean) (mean₂ := mean)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    hd0 hd0 (w := fun _ _ => 1 / 2)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) measurable_const
    (cell₁ := fun ω m => ω (.devBiasCells x 0 m)) (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
    (measurable_pi_apply (DynCoord.devBiasCells x 0 0))
    (hasLaw_dynEval (.devBiasCells x 0 0)) ht.1
  simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, half_rate] at ht hp
  exact ⟨ht.1, ht.2, hp⟩

/-- Strictly positive probability that host `h` has a nonzero OS pause backlog at time `0`. -/
theorem hostPaused_backlog_zero_pos (h : H) :
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) 0} := by
  unfold PathSample.hostPaused
  have hσ := support.positive population.hostSwitchRate.logSd (by
    simp only [WorldPrior.positiveInputs, List.mem_cons, or_true, true_or])
  exact unified_twoPhase_backlog_pos (cap := population.hostLoadCap)
    (sw := fun θ => extractHyper θ (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swHostCells h)))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    ((measurable_const.add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.swHostRateG h : HyperCoord H R)))).exp)
    (hyperMeasure_sw_zero_pos (indepFun_hyperCoords (by intro he; cases he))
      (hasLaw_hyperEval (.swHostCells h)) (hasLaw_hyperEval (.swHostRateG h))
      (Real.log population.hostSwitchRate.median) hσ)
    (load := fun θ m t => PathSample.hostBlockLoad (extractHyper θ) h m t 0)
    (fun θ m => continuous_hostBlockLoad h θ m 0)
    (fun θ m t => (hostBlockLoad_mem (extractHyper θ) h m t 0).1)
    (fun θ m t => (hostBlockLoad_mem (extractHyper θ) h m t 0).2.le)
    (measurable_hostBlockLoad h 0 0)
    (mean₁ := fun θ => PathSample.hostPauseMean₁ (extractHyper θ) h)
    (mean₂ := fun θ => PathSample.hostPauseMean₂ (extractHyper θ) h)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.hostRegimeParam h HostDraw.pauseFirst 0 : HyperCoord H R)))).exp)
    (((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.hostRegimeParam h HostDraw.pauseSecond 0 : HyperCoord H R)))).exp)
    (w := fun θ => PathSample.hostPauseWeight (extractHyper θ) h)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.hostRegimeParam h HostDraw.pauseMix 0 : HyperCoord H R)))))
    (cell₁ := fun ω m => ω (.hostPauseCells h 0 m))
    (cell₂ := fun ω m => ω (.hostPauseCells h 1 m))
    (measurable_pi_apply (DynCoord.hostPauseCells h 0 0))
    (hasLaw_dynEval (.hostPauseCells h 0 0))
    (hostPausedRaw_ae_tame h)

/-- Strictly positive probability that host `h` has a nonzero shared-medium storm backlog at `0`. -/
theorem mediumStorm_backlog_zero_pos (h : H) :
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h) 0} := by
  unfold PathSample.mediumStorm
  have hσ := support.positive population.hostSwitchRate.logSd (by
    simp only [WorldPrior.positiveInputs, List.mem_cons, or_true, true_or])
  exact unified_twoPhase_backlog_pos (cap := population.hostLoadCap)
    (sw := fun θ => extractHyper θ (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swHostCells h)))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    ((measurable_const.add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.swHostRateG h : HyperCoord H R)))).exp)
    (hyperMeasure_sw_zero_pos (indepFun_hyperCoords (by intro he; cases he))
      (hasLaw_hyperEval (.swHostCells h)) (hasLaw_hyperEval (.swHostRateG h))
      (Real.log population.hostSwitchRate.median) hσ)
    (load := fun θ m t => PathSample.hostBlockLoad (extractHyper θ) h m t 1)
    (fun θ m => continuous_hostBlockLoad h θ m 1)
    (fun θ m t => (hostBlockLoad_mem (extractHyper θ) h m t 1).1)
    (fun θ m t => (hostBlockLoad_mem (extractHyper θ) h m t 1).2.le)
    (measurable_hostBlockLoad h 0 1)
    (mean₁ := fun θ => PathSample.hostStormMean₁ (extractHyper θ) h)
    (mean₂ := fun θ => PathSample.hostStormMean₂ (extractHyper θ) h)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (((measurable_const.add (measurable_const.mul (measurable_networkScore h))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.hostRegimeParam h HostDraw.stormFirst 0 : HyperCoord H R)))).exp)
    (((measurable_const.add (measurable_const.mul (measurable_networkScore h))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.hostRegimeParam h HostDraw.stormSecond 0 : HyperCoord H R)))).exp)
    (w := fun θ => PathSample.hostStormWeight (extractHyper θ) h)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul (measurable_networkScore h))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.hostRegimeParam h HostDraw.stormMix 0 : HyperCoord H R)))))
    (cell₁ := fun ω m => ω (.hostStormCells h 0 m))
    (cell₂ := fun ω m => ω (.hostStormCells h 1 m))
    (measurable_pi_apply (DynCoord.hostStormCells h 0 0))
    (hasLaw_dynEval (.hostStormCells h 0 0))
    (mediumStormRaw_ae_tame h)

/-- Strictly positive probability that link `(i, j)` has a nonzero FIFO pause backlog at `0`. -/
theorem linkPaused_backlog_zero_pos (i j : H) :
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j) 0} := by
  unfold PathSample.linkPaused
  have hσ := support.positive population.linkSwitchRate.logSd (by
    simp only [WorldPrior.positiveInputs, List.mem_cons, or_true, true_or])
  exact unified_twoPhase_backlog_pos (cap := population.linkLoadCap)
    (sw := fun θ => extractHyper θ (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swLinkCells i j)))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    ((measurable_const.add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.swLinkRateG i j : HyperCoord H R)))).exp)
    (hyperMeasure_sw_zero_pos (indepFun_hyperCoords (by intro he; cases he))
      (hasLaw_hyperEval (.swLinkCells i j)) (hasLaw_hyperEval (.swLinkRateG i j))
      (Real.log population.linkSwitchRate.median) hσ)
    (load := fun θ m t => PathSample.linkBlockLoad (extractHyper θ) i j m t 0)
    (fun θ m => continuous_linkBlockLoad i j θ m 0)
    (fun θ m t => (linkBlockLoad_mem (extractHyper θ) i j m t 0).1)
    (fun θ m t => (linkBlockLoad_mem (extractHyper θ) i j m t 0).2.le)
    (measurable_linkBlockLoad i j 0 0)
    (mean₁ := fun θ => PathSample.linkPauseMean₁ (extractHyper θ) i j)
    (mean₂ := fun θ => PathSample.linkPauseMean₂ (extractHyper θ) i j)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (((measurable_const.add (measurable_const.mul ((measurable_networkScore i).max (measurable_networkScore j)))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.pauseFirst 0 : HyperCoord H R)))).exp)
    (((measurable_const.add (measurable_const.mul ((measurable_networkScore i).max (measurable_networkScore j)))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.pauseSecond 0 : HyperCoord H R)))).exp)
    (w := fun θ => PathSample.linkPauseWeight (extractHyper θ) i j)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.pauseMix 0 : HyperCoord H R)))))
    (cell₁ := fun ω m => ω (.linkPauseCells i j 0 m))
    (cell₂ := fun ω m => ω (.linkPauseCells i j 1 m))
    (measurable_pi_apply (DynCoord.linkPauseCells i j 0 0))
    (hasLaw_dynEval (.linkPauseCells i j 0 0))
    (linkPausedRaw_ae_tame i j)

/-- Strictly positive probability that link `(i, j)` has a nonzero burst-outage backlog at `0`. -/
theorem outage_backlog_zero_pos (i j : H) :
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.outage (extractHyper p.1) (extractDyn p.2) i j) 0} := by
  unfold PathSample.outage
  have hσ := support.positive population.linkSwitchRate.logSd (by
    simp only [WorldPrior.positiveInputs, List.mem_cons, or_true, true_or])
  exact unified_twoPhase_backlog_pos (cap := population.linkLoadCap)
    (sw := fun θ => extractHyper θ (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swLinkCells i j)))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    ((measurable_const.add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.swLinkRateG i j : HyperCoord H R)))).exp)
    (hyperMeasure_sw_zero_pos (indepFun_hyperCoords (by intro he; cases he))
      (hasLaw_hyperEval (.swLinkCells i j)) (hasLaw_hyperEval (.swLinkRateG i j))
      (Real.log population.linkSwitchRate.median) hσ)
    (load := fun θ m t => PathSample.linkBlockLoad (extractHyper θ) i j m t 1)
    (fun θ m => continuous_linkBlockLoad i j θ m 1)
    (fun θ m t => (linkBlockLoad_mem (extractHyper θ) i j m t 1).1)
    (fun θ m t => (linkBlockLoad_mem (extractHyper θ) i j m t 1).2.le)
    (measurable_linkBlockLoad i j 0 1)
    (mean₁ := fun θ => PathSample.outageMean₁ (extractHyper θ) i j)
    (mean₂ := fun θ => PathSample.outageMean₂ (extractHyper θ) i j)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (((measurable_const.add (measurable_const.mul ((measurable_networkScore i).max (measurable_networkScore j)))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.outageFirst 0 : HyperCoord H R)))).exp)
    (((measurable_const.add (measurable_const.mul ((measurable_networkScore i).max (measurable_networkScore j)))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.outageSecond 0 : HyperCoord H R)))).exp)
    (w := fun θ => PathSample.outageWeight (extractHyper θ) i j)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul ((measurable_networkScore i).max (measurable_networkScore j)))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.outageMix 0 : HyperCoord H R)))))
    (cell₁ := fun ω m => ω (.outageCells i j 0 m))
    (cell₂ := fun ω m => ω (.outageCells i j 1 m))
    (measurable_pi_apply (DynCoord.outageCells i j 0 0))
    (hasLaw_dynEval (.outageCells i j 0 0))
    (outageRaw_ae_tame i j)

/-- Strictly positive probability that link `(i, j)` has a nonzero storm-loss backlog at `0`. -/
theorem stormLoss_backlog_zero_pos (i j : H) :
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.stormLoss (extractHyper p.1) (extractDyn p.2) i j) 0} := by
  unfold PathSample.stormLoss
  have hσ := support.positive population.linkSwitchRate.logSd (by
    simp only [WorldPrior.positiveInputs, List.mem_cons, or_true, true_or])
  exact unified_twoPhase_backlog_pos (cap := population.lossLoadCap)
    (sw := fun θ => extractHyper θ (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swLinkCells i j)))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    ((measurable_const.add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.swLinkRateG i j : HyperCoord H R)))).exp)
    (hyperMeasure_sw_zero_pos (indepFun_hyperCoords (by intro he; cases he))
      (hasLaw_hyperEval (.swLinkCells i j)) (hasLaw_hyperEval (.swLinkRateG i j))
      (Real.log population.linkSwitchRate.median) hσ)
    (load := fun θ => PathSample.lossLoadAt (extractHyper θ) i j)
    (continuous_lossLoadAt i j)
    (fun θ m t => (lossLoadAt_mem (extractHyper θ) i j m t).1)
    (fun θ m t => (lossLoadAt_mem (extractHyper θ) i j m t).2.le)
    (measurable_lossLoadAt i j 0)
    (mean₁ := fun θ => PathSample.lossMean₁ (extractHyper θ) i j)
    (mean₂ := fun θ => PathSample.lossMean₂ (extractHyper θ) i j)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    ((measurable_const.add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.lossFirst 0 : HyperCoord H R)))).exp)
    ((measurable_const.add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.lossSecond 0 : HyperCoord H R)))).exp)
    (w := fun θ => PathSample.lossWeight (extractHyper θ) i j)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.linkRegimeParam i j LinkDraw.lossMix 0 : HyperCoord H R)))))
    (cell₁ := fun ω m => ω (.stormLossCells i j 0 m))
    (cell₂ := fun ω m => ω (.stormLossCells i j 1 m))
    (measurable_pi_apply (DynCoord.stormLossCells i j 0 0))
    (hasLaw_dynEval (.stormLossCells i j 0 0))
    (stormLossRaw_ae_tame i j)

/-- Strictly positive probability that the shared RF channel has a nonzero storm backlog at `0`. -/
theorem channelStorm_backlog_zero_pos :
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.channelStorm (extractHyper p.1) (extractDyn p.2)) 0} := by
  unfold PathSample.channelStorm
  have hσ := support.positive population.channelSwitchRate.logSd (by
    simp only [WorldPrior.positiveInputs, List.mem_cons, or_true, true_or])
  exact unified_twoPhase_backlog_pos (cap := population.channelLoadCap)
    (sw := fun θ => extractHyper θ .swChannelCells)
    (lamSw := fun θ => PathSample.chSwRate (extractHyper θ))
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => pausedPath_rightContinuous _)
    (fun u => (measurable_pausedPath u).comp
      (measurable_pi_apply (HyperCoord.swChannelCells (H := H) (R := R))))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    ((measurable_const.add (measurable_const.mul
      (measurable_pi_apply (HyperCoord.swChannelRateG : HyperCoord H R)))).exp)
    (hyperMeasure_sw_zero_pos (indepFun_hyperCoords (by intro he; cases he))
      (hasLaw_hyperEval (.swChannelCells)) (hasLaw_hyperEval (.swChannelRateG))
      (Real.log population.channelSwitchRate.median) hσ)
    (load := fun θ => PathSample.channelLoadAt (extractHyper θ))
    continuous_channelLoadAt
    (fun θ m t => (channelLoadAt_mem (extractHyper θ) m t).1)
    (fun θ m t => (channelLoadAt_mem (extractHyper θ) m t).2.le)
    (measurable_channelLoadAt 0)
    (mean₁ := fun θ => PathSample.channelMean₁ (extractHyper θ))
    (mean₂ := fun θ => PathSample.channelMean₂ (extractHyper θ))
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiChannel : HyperCoord H R)))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.chRegimeParam ChannelDraw.firstDuration 0 : HyperCoord H R)))).exp)
    (((measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.xiChannel : HyperCoord H R)))).add
      (measurable_const.mul (measurable_pi_apply
        (HyperCoord.chRegimeParam ChannelDraw.secondDuration 0 : HyperCoord H R)))).exp)
    (w := fun θ => PathSample.channelWeight (extractHyper θ))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (measurable_channelWeight 0)
    (cell₁ := fun ω m => ω (.chStormCells 0 m))
    (cell₂ := fun ω m => ω (.chStormCells 1 m))
    (measurable_pi_apply (DynCoord.chStormCells 0 0))
    (hasLaw_dynEval (.chStormCells 0 0))
    channelStormRaw_ae_tame

/-! ### 4.3 Well-posedness package `unifiedWorld_wellPosed` and `exists_unifiedWorld` -/

/-- Well-posedness, moment finiteness, almost-sure tameness, and non-degeneracy of
`(UnifiedSpace H R, unifiedMeasure, unifiedWorld dep)` for an arbitrary finite deployment `dep`. -/
structure UnifiedWorldWellPosed [DecidableEq H] [Fintype H] (dep : Deployment H R) : Prop where
  prob : IsProbabilityMeasure (unifiedMeasure (H := H) (R := R))
  deployment_contract : ∀ p : UnifiedSpace H R,
    (unifiedWorld dep p).rate = dep.rate
      ∧ (unifiedWorld dep p).sender = dep.sender
      ∧ (unifiedWorld dep p).host = dep.host
  hostLogRate_bdd : ∀ (p : UnifiedSpace H R) (h : H) (t : Time),
    |PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h t| ≤ maxClockLogRate
  devLogRate_bdd : ∀ (p : UnifiedSpace H R) (x : Option (Fin R)) (t : Time),
    |PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep x t| ≤ maxClockLogRate
  baseRtt_lt_top : ∀ i j : H,
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (PathSample.baseRtt (extractHyper p.1) i j)
      ∂unifiedMeasure < ⊤
  targetLatencyAt_lt_top : ∀ t : Time,
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) t)
      ∂unifiedMeasure < ⊤
  pktJitter_lt_top : ∀ (i j : H) (t : Time) (q : ℕ),
    ∫⁻ p : UnifiedSpace H R,
      ENNReal.ofReal (PathSample.pktJitter (extractHyper p.1) (extractDyn p.2) i j t q)
      ∂unifiedMeasure < ⊤
  devCbJitter_lt_top : ∀ (x : Option (Fin R)) (b : ℕ) (t : Time),
    ∫⁻ p : UnifiedSpace H R,
      ENNReal.ofReal (PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t)
      ∂unifiedMeasure < ⊤
  baseRtt_integrable : ∀ i j : H,
    Integrable (fun p : UnifiedSpace H R => PathSample.baseRtt (extractHyper p.1) i j)
      unifiedMeasure
  targetLatencyAt_integrable : ∀ t : Time,
    Integrable (fun p : UnifiedSpace H R => PathSample.targetLatencyAt (extractHyper p.1) t)
      unifiedMeasure
  pktJitter_integrable : ∀ (i j : H) (t : Time) (q : ℕ),
    Integrable (fun p : UnifiedSpace H R =>
      PathSample.pktJitter (extractHyper p.1) (extractDyn p.2) i j t q) unifiedMeasure
  devCbJitter_integrable : ∀ (x : Option (Fin R)) (b : ℕ) (t : Time),
    Integrable (fun p : UnifiedSpace H R =>
      PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b t) unifiedMeasure
  ae_tame_all : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
    (∀ h : H, Tame (hostPausedRaw (extractHyper p.1) (extractDyn p.2) h))
      ∧ (∀ h : H, Tame (mediumStormRaw (extractHyper p.1) (extractDyn p.2) h))
      ∧ (∀ i j : H, Tame (linkPausedRaw (extractHyper p.1) (extractDyn p.2) i j))
      ∧ (∀ i j : H, Tame (outageRaw (extractHyper p.1) (extractDyn p.2) i j))
      ∧ (∀ i j : H, Tame (stormLossRaw (extractHyper p.1) (extractDyn p.2) i j))
      ∧ (∀ i j : H, Tame (macHolPausedRaw (extractHyper p.1) (extractDyn p.2) i j))
      ∧ (∀ x : Option (Fin R), Tame (devBiasEpRaw (extractHyper p.1) (extractDyn p.2) dep x))
      ∧ Tame (channelStormRaw (extractHyper p.1) (extractDyn p.2))
  ae_eq_raw_all : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
    (∀ h : H, PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
        = hostPausedRaw (extractHyper p.1) (extractDyn p.2) h)
      ∧ (∀ h : H, PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h
        = mediumStormRaw (extractHyper p.1) (extractDyn p.2) h)
      ∧ (∀ i j : H, PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j
        = linkPausedRaw (extractHyper p.1) (extractDyn p.2) i j)
      ∧ (∀ i j : H, PathSample.outage (extractHyper p.1) (extractDyn p.2) i j
        = outageRaw (extractHyper p.1) (extractDyn p.2) i j)
      ∧ (∀ i j : H, PathSample.stormLoss (extractHyper p.1) (extractDyn p.2) i j
        = stormLossRaw (extractHyper p.1) (extractDyn p.2) i j)
      ∧ (∀ i j : H, PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2) i j
        = macHolPausedRaw (extractHyper p.1) (extractDyn p.2) i j)
      ∧ (∀ x : Option (Fin R), PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x
        = devBiasEpRaw (extractHyper p.1) (extractDyn p.2) dep x)
      ∧ PathSample.channelStorm (extractHyper p.1) (extractDyn p.2)
        = channelStormRaw (extractHyper p.1) (extractDyn p.2)
  hostPaused_backlog_pos : ∀ h : H,
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) 0}
  mediumStorm_backlog_pos : ∀ h : H,
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h) 0}
  linkPaused_backlog_pos : ∀ i j : H,
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j) 0}
  outage_backlog_pos : ∀ i j : H,
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.outage (extractHyper p.1) (extractDyn p.2) i j) 0}
  stormLoss_backlog_pos : ∀ i j : H,
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.stormLoss (extractHyper p.1) (extractDyn p.2) i j) 0}
  macHolPaused_backlog_pos : ∀ i j : H,
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2) i j) 0}
  devBiasEp_backlog_pos : ∀ x : Option (Fin R),
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) 0}
  channelStorm_backlog_pos :
    0 < unifiedMeasure {p : UnifiedSpace H R |
      0 < backlog (PathSample.channelStorm (extractHyper p.1) (extractDyn p.2)) 0}

/-- **Well-posedness of `UnifiedWorld`:** for every finite deployment `dep : Deployment H R`,
`(UnifiedSpace H R, unifiedMeasure, unifiedWorld dep)` is a well-posed, non-degenerate probability
space with bounded physical clock rates, finite expectations of delays/target/jitter, almost-sure
tameness of all eight regime-switched Cox processes simultaneously across hosts, links and devices, and
strictly positive probability of a backlog in each process. -/
theorem unifiedWorld_wellPosed [DecidableEq H] [Fintype H] (dep : Deployment H R) :
    UnifiedWorldWellPosed dep where
  prob := isProbabilityMeasure_unifiedMeasure
  deployment_contract _ := ⟨rfl, rfl, rfl⟩
  hostLogRate_bdd p h t := PathSample.abs_hostLogRateAt_le (extractHyper p.1) (extractDyn p.2) h t
  devLogRate_bdd p x t :=
    PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep x t
  baseRtt_lt_top := lintegral_baseRtt_lt_top
  targetLatencyAt_lt_top := lintegral_targetLatencyAt_lt_top
  pktJitter_lt_top := lintegral_pktJitter_lt_top
  devCbJitter_lt_top := lintegral_devCbJitter_lt_top dep
  baseRtt_integrable := integrable_baseRtt
  targetLatencyAt_integrable := integrable_targetLatencyAt
  pktJitter_integrable := integrable_pktJitter
  devCbJitter_integrable := integrable_devCbJitter dep
  ae_tame_all := by
    have h1 : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
        ∀ h : H, Tame (hostPausedRaw (extractHyper p.1) (extractDyn p.2) h) :=
      ae_all_iff.mpr hostPausedRaw_ae_tame
    have h2 : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
        ∀ h : H, Tame (mediumStormRaw (extractHyper p.1) (extractDyn p.2) h) :=
      ae_all_iff.mpr mediumStormRaw_ae_tame
    have h3 : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
        ∀ i j : H, Tame (linkPausedRaw (extractHyper p.1) (extractDyn p.2) i j) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => linkPausedRaw_ae_tame i j
    have h4 : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
        ∀ i j : H, Tame (outageRaw (extractHyper p.1) (extractDyn p.2) i j) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => outageRaw_ae_tame i j
    have h5 : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
        ∀ i j : H, Tame (stormLossRaw (extractHyper p.1) (extractDyn p.2) i j) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => stormLossRaw_ae_tame i j
    have h6 := channelStormRaw_ae_tame (H := H) (R := R)
    refine h1.and (h2.and (h3.and (h4.and (h5.and ?_))))
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ h6)
    · exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (macHolPausedRaw_laws i j).1
    · exact ae_all_iff.mpr fun x => (devBiasEpRaw_laws dep x).1
  ae_eq_raw_all := by
    have h1 : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
        ∀ h : H, PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
          = hostPausedRaw (extractHyper p.1) (extractDyn p.2) h :=
      ae_all_iff.mpr hostPaused_ae_eq_raw
    have h2 : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
        ∀ h : H, PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h
          = mediumStormRaw (extractHyper p.1) (extractDyn p.2) h :=
      ae_all_iff.mpr mediumStorm_ae_eq_raw
    have h3 : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
        ∀ i j : H, PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j
          = linkPausedRaw (extractHyper p.1) (extractDyn p.2) i j :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => linkPaused_ae_eq_raw i j
    have h4 : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
        ∀ i j : H, PathSample.outage (extractHyper p.1) (extractDyn p.2) i j
          = outageRaw (extractHyper p.1) (extractDyn p.2) i j :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => outage_ae_eq_raw i j
    have h5 : ∀ᵐ p ∂(unifiedMeasure (H := H) (R := R)),
        ∀ i j : H, PathSample.stormLoss (extractHyper p.1) (extractDyn p.2) i j
          = stormLossRaw (extractHyper p.1) (extractDyn p.2) i j :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => stormLoss_ae_eq_raw i j
    have h6 := channelStorm_ae_eq_raw (H := H) (R := R)
    refine h1.and (h2.and (h3.and (h4.and (h5.and ?_))))
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ h6)
    · exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (macHolPausedRaw_laws i j).2.1
    · exact ae_all_iff.mpr fun x => (devBiasEpRaw_laws dep x).2.1
  hostPaused_backlog_pos := hostPaused_backlog_zero_pos
  mediumStorm_backlog_pos := mediumStorm_backlog_zero_pos
  linkPaused_backlog_pos := linkPaused_backlog_zero_pos
  outage_backlog_pos := outage_backlog_zero_pos
  stormLoss_backlog_pos := stormLoss_backlog_zero_pos
  macHolPaused_backlog_pos i j := (macHolPausedRaw_laws i j).2.2
  devBiasEp_backlog_pos x := (devBiasEpRaw_laws dep x).2.2
  channelStorm_backlog_pos := channelStorm_backlog_zero_pos

/-- **Existence of the non-degenerate unified stochastic world** for every finite deployment
`dep : Deployment H R`. -/
theorem exists_unifiedWorld [DecidableEq H] [Fintype H] (dep : Deployment H R) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World H R),
      IsProbabilityMeasure P
        ∧ (∀ p, (world p).rate = dep.rate ∧ (world p).sender = dep.sender
            ∧ (world p).host = dep.host)
        ∧ UnifiedWorldWellPosed dep :=
  ⟨UnifiedSpace H R, inferInstance, unifiedMeasure, unifiedWorld dep,
    isProbabilityMeasure_unifiedMeasure, fun _ => ⟨rfl, rfl, rfl⟩, unifiedWorld_wellPosed dep⟩

end Unisono.Spec.UnifiedWorld
