-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedPlayoutBound
public import Unisono.Spec.Models.UnifiedWorldLaws
public import Unisono.Spec.Models.UnifiedWorldKernelBridge
public import Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld

variable {H : Type} {R : ℕ}

set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [TimingSupport pop]

section AccruedLinearBounds

/-- Deterministic count bound on output samples leaving before `T` on `UnifiedWorld`. -/
theorem unifiedWorld_outCount_le [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) {T : Time} (hT : 0 ≤ T) :
    (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0)
      ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate
          * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1) := by
  set w := unifiedWorld dep p
  set B : ℝ := dep.rate * Real.exp maxClockLogRate
    * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
    (add_nonneg hT (le_max_left _ _))
  set K : ℕ := ⌈B⌉₊
  have hsupp : ∀ k : ℕ, k ∉ Finset.range K →
      (if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hge : ¬ (w.speaker r).out k < T := fun hlt => by
      have hbd := unifiedWorld_out_lt_bound dep p r hlt
      have h1 : T - PathSample.devStartTime (extractDyn p.2) (dep.device r)
          ≤ T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
        have := le_max_right (0 : ℝ) (-PathSample.devStartTime (extractDyn p.2) (dep.device r))
        linarith
      have h2 : dep.rate * Real.exp maxClockLogRate
            * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
      have hK : B ≤ (K : ℝ) := Nat.le_ceil B
      have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    simp [hge]
  rw [tsum_eq_sum hsupp]
  calc ∑ k ∈ Finset.range K, (if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _k ∈ Finset.range K, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
    _ = (K : ℝ≥0∞) := by simp
    _ = ENNReal.ofReal (K : ℝ) := (ENNReal.ofReal_natCast K).symm
    _ ≤ ENNReal.ofReal (B + 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact (Nat.ceil_lt_add_one hB0).le

omit pop in
private theorem normalPositiveMean :
    (∫⁻ x : ℝ, ENNReal.ofReal x ∂gaussianReal 0 1) = ENNReal.ofReal (√(2 * π))⁻¹ := by
  let f := fun x : ℝ => x * Real.exp (-(1/2) * x ^ 2)
  have hint : Integrable f := integrable_mul_exp_neg_mul_sq (by norm_num)
  have hf : (∫ x in Set.Ioi 0, f x) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [f, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
    rw [integral_mul_cexp_neg_mul_sq (by norm_num)]
    norm_num
  have hpos : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ f x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  calc
    _ = ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (√(2 * π))⁻¹ * ENNReal.ofReal (f x) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x => ?_
      rw [Pi.mul_apply]
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem hx]
        simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, f]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show -(x ^ 2) / 2 = -(1/2) * x ^ 2 by ring]
        ring
      · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_of_nonpos (le_of_not_gt hx), mul_zero]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn hpos, hf,
        ENNReal.ofReal_one, mul_one]

omit [TimingSupport pop] in
theorem meanEarlyStart_eq :
    meanEarlyStart π = pop.startupStd * (√(2 * π))⁻¹ := by
  change pop.startupStd * (1 / √((sQ 2 1 : ℝ) * π)) = _
  have two : (sQ 2 1 : ℝ) = 2 := by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num
  rw [two, one_div]

theorem meanEarlyStart_nonneg : 0 ≤ meanEarlyStart π := by
  have hs := TimingSupport.positive (p := pop) pop.startupStd (by simp [WorldPrior.positiveInputs])
  rw [meanEarlyStart_eq]
  positivity

/-- The expected amount of playback before time zero in seconds. -/
theorem lintegral_neg_devStartTime (d : Fin R) :
    ∫⁻ ω : DynSpace H R, ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn ω) d))
        ∂dynMeasure = ENNReal.ofReal (meanEarlyStart π) := by
  have hg : MeasurePreserving (fun ω : DynSpace H R => ω (.devStartG d))
      dynMeasure (gaussianReal 0 1) := measurePreserving_eval_infinitePi dynCoordLaw (.devStartG d)
  have hn : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  have h := (hn.comp hg).lintegral_comp (f := fun z : ℝ => ENNReal.ofReal z) (by fun_prop)
  have hs := TimingSupport.positive (p := pop) pop.startupStd (by simp [WorldPrior.positiveInputs])
  rw [meanEarlyStart_eq, ENNReal.ofReal_mul hs.le, ← normalPositiveMean, ← h,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  change ENNReal.ofReal (max 0 (-(pop.startupStd * ω (.devStartG d)))) = _
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le,
    ← ENNReal.ofReal_mul hs.le, ← mul_neg]
  rfl

theorem earlyStartMean (d : Fin R) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (-PathSample.devStartTime (extractDyn p.2) d)
      ∂unifiedMeasure) = ENNReal.ofReal (meanEarlyStart π) := by
  have hm : Measurable fun ω : DynSpace H R =>
      ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn ω) d)) := by
    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (max 0 (-(pop.startupStd * ω (.devStartG d))))
    fun_prop
  have proj : MeasurePreserving (Prod.snd : UnifiedSpace H R → DynSpace H R)
      unifiedMeasure dynMeasure := measurePreserving_snd
  simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le, Function.comp_def]
    using (proj.lintegral_comp hm).trans (lintegral_neg_devStartTime d)

/-- Expected output-count envelope per device. No independence between
the start time and a playback decision is needed. -/
theorem outputEnvelope_mean (d : Fin R) {rate t : ℝ} (hr : 0 ≤ rate) (ht : 0 ≤ t) :
    ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rate *
        (t + max 0 (-PathSample.devStartTime (extractDyn ω) d)) + 1) ∂dynMeasure =
      ENNReal.ofReal (rate * t + rate * meanEarlyStart π + 1) := by
  have split : ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal (rate * (t + a) + 1) =
      ENNReal.ofReal (rate * t + 1) + ENNReal.ofReal rate * ENNReal.ofReal a := by
    intro a ha
    rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hr ha)]
    congr 1
    ring
  simp_rw [split _ (le_max_left _ _)]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_neg_devStartTime,
    ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hr meanEarlyStart_nonneg)]
  congr 1
  ring

/-- Constant term in the output-count bound at time N + 1. -/
def outputIntercept (rate : ℝ) := (1 + meanEarlyStart π) * rate + 1

theorem outputEnvelope_mean_nat (d : Fin R) {rate : ℝ} (hr : 0 ≤ rate) (N : ℕ) :
    ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rate *
        ((N : ℝ) + 1 + max 0 (-PathSample.devStartTime (extractDyn ω) d)) + 1) ∂dynMeasure =
      ENNReal.ofReal rate * (N : ℝ≥0∞) + ENNReal.ofReal (outputIntercept rate) := by
  have h : 0 ≤ outputIntercept rate := by
    unfold outputIntercept
    have := meanEarlyStart_nonneg
    positivity
  rw [outputEnvelope_mean d hr (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hr,
    ← ENNReal.ofReal_add (by positivity) h]
  unfold outputIntercept
  congr 1
  ring

theorem outputEnvelope_average_le (dep : Deployment H R) {rate : ℝ} (hr : 0 ≤ rate) (N : ℕ) :
    ∫⁻ ω : DynSpace H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        ENNReal.ofReal (rate * (max 0 ((N : ℝ) + 1)
          + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1) ∂dynMeasure
      ≤ ENNReal.ofReal rate * (N : ℝ≥0∞) + ENNReal.ofReal (outputIntercept rate) := by
  by_cases hR : R = 0
  · subst R; simp
  have hR0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR0), lintegral_finsetSum _ fun r _ => by
    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rate * (max 0 ((N : ℝ) + 1)
      + max 0 (-(pop.startupStd * ω (.devStartG (dep.device r))))) + 1)
    fun_prop]
  simp_rw [max_eq_right (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1), outputEnvelope_mean_nat _ hr N]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hR0 (ENNReal.natCast_ne_top R), one_mul]

/-- Uniform over the hyperparameters. Only the startup term is additive. -/
theorem unifiedWorld_outCount_lintegral_le [DecidableEq H] (dep : Deployment H R)
    (θ : HyperSpace H R) (r : Fin R) (N : ℕ) :
    ∫⁻ ω : DynSpace H R,
        (∑' k : ℕ, if ((Sample.buildWorld θ ω dep).speaker r).out k < (N : ℝ) + 1
          then (1 : ℝ≥0∞) else 0) ∂dynMeasure
      ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
        + ENNReal.ofReal (outputIntercept (dep.rate * Real.exp maxClockLogRate)) := by
  have hrp : 0 < dep.rate := dep.rate_pos
  refine (lintegral_mono fun ω => unifiedWorld_outCount_le dep (θ, ω) r
    (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)).trans_eq ?_
  exact outputEnvelope_mean_nat (dep.device r) (by positivity) N

end AccruedLinearBounds

end Unisono.Solutions.Adaptive.Unified
