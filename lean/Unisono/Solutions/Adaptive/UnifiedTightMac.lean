/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldKernelBridge
public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevProb
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Background MAC exhaustion at the actual packet release

The regime can be chosen by the release time. Its Gaussian mark remains
independent of each endpoint's network quality. Complete the square in
the density of the resulting score and integrate the fifth power of the
sigmoid against the exponential factor that remains.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Exposure

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (densityLossCaps)
open Unisono.Spec.UnifiedWorldKernel (sQ)

private def mean : ℝ := -16 / 5 + 5 / 6
private def variance : ℝ≥0 := ⟨17 / 4, by norm_num⟩
private def peak : ℝ := Real.exp (-29 / 120) / Real.sqrt (2 * Real.pi * (17 / 4))

private theorem sigmoid_cont : Continuous Real.sigmoid :=
  continuous_iff_continuousAt.mpr fun x => (Real.hasDerivAt_sigmoid x).continuousAt

private theorem sigmoid_integral :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x) * Real.sigmoid x ^ 5)) =
      ENNReal.ofReal (1 / 4) := by
  let f (x : ℝ) := Real.sigmoid x ^ 4 / 4
  let g (x : ℝ) := Real.exp (-x) * Real.sigmoid x ^ 5
  have hg : Continuous g := (continuous_neg.rexp).mul (sigmoid_cont.pow 5)
  have hn (x : ℝ) : 0 ≤ g x :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.sigmoid_nonneg _) _)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    convert ((Real.hasDerivAt_sigmoid x).pow 4).div_const 4 using 1
    unfold g
    rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg]
    norm_num
    ring
  have hbot : Tendsto f atBot (𝓝 0) := by
    simpa [f] using (Real.tendsto_sigmoid_atBot.pow 4).div_const 4
  have htop : Tendsto f atTop (𝓝 (1 / 4)) := by
    simpa [f] using (Real.tendsto_sigmoid_atTop.pow 4).div_const 4
  have hi : Integrable g := by
    refine integrable_of_intervalIntegral_norm_tendsto (1 / 4 - 0)
      (fun _ => hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id ?_
    refine (htop.sub (hbot.comp tendsto_neg_atTop_atBot)).congr' ?_
    filter_upwards with x
    simp only [Real.norm_of_nonneg (hn _), Function.comp_apply, id_eq]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (hg.intervalIntegrable _ _)).symm
  change (∫⁻ x, ENNReal.ofReal (g x)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    integral_of_hasDerivAt_of_tendsto hd hi hbot htop, sub_zero]

private theorem density_le (x : ℝ) :
    gaussianPDFReal mean variance x ≤ peak * Real.exp (-x) := by
  unfold gaussianPDFReal mean variance peak
  change (Real.sqrt (2 * Real.pi * (17 / 4)))⁻¹ *
    Real.exp (-(x - (-16 / 5 + 5 / 6)) ^ 2 / (2 * (17 / 4))) ≤ _
  rw [div_eq_mul_inv (Real.exp _), mul_comm (Real.exp _), mul_assoc _ (Real.exp _) _, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [div_le_iff₀ (by norm_num)]
  nlinarith only [sq_nonneg (x - (113 / 60))]

private theorem fifth_moment :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.sigmoid x ^ 5) ∂gaussianReal mean variance) ≤
      ENNReal.ofReal (peak * (1 / 4)) := by
  have hv : variance ≠ 0 :=
    fun h => (show (17 : ℝ) / 4 ≠ 0 by norm_num) (congrArg NNReal.toReal h)
  have hp : 0 ≤ peak := by unfold peak; positivity
  rw [gaussianReal_of_var_ne_zero _ hv, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF _ _) (sigmoid_cont.measurable.pow_const _).ennreal_ofReal,
    ENNReal.ofReal_mul hp, ← sigmoid_integral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [Pi.mul_apply, gaussianPDF_def]
  simp only
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul hp, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (density_le x)
    (pow_nonneg (Real.sigmoid_nonneg _) _))

/-- Selection may correlate with X. It suffices for each mark separately
to be independent of (X, M), with the same marginal law for every index. -/
private theorem selected_mark {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {M : Ω → ℤ} {Z : ℤ → Ω → ℝ}
    {μ : Measure ℝ} (hx : Measurable X) (hm : Measurable M)
    (hz : ∀ m, Measurable (Z m)) (hl : ∀ m, HasLaw (Z m) μ P)
    (hi : ∀ m, IndepFun (fun p => (X p, M p)) (Z m) P) :
    HasLaw (fun p => Z (M p) p) μ P ∧ IndepFun X (fun p => Z (M p) p) P := by
  let Y (p : Ω) := Z (M p) p
  have hy : Measurable Y :=
    (measurable_from_prod_countable_right (f := fun q : ℤ × Ω => Z q.1 q.2) hz).comp
      (hm.prodMk measurable_id)
  have factor (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      P (X ⁻¹' s ∩ Y ⁻¹' t) = P (X ⁻¹' s) * μ t := by
    let A : Ω → ℝ≥0∞ := (X ⁻¹' s).indicator 1
    have ha : Measurable A := measurable_one.indicator (hx hs)
    have hind (m : ℤ) : IndepFun (fun p => (A p, M p)) (Z m) P :=
      (hi m).comp (φ := fun q : ℝ × ℤ => (s.indicator (1 : ℝ → ℝ≥0∞) q.1, q.2))
        ((measurable_one.indicator hs |>.comp measurable_fst).prodMk measurable_snd) measurable_id
    have h := lintegral_regimeCoord ha hm hz hl hind
      (F := t.indicator 1) (measurable_one.indicator ht)
    have he : (fun p => A p * t.indicator (1 : ℝ → ℝ≥0∞) (Z (M p) p)) =
        (X ⁻¹' s ∩ Y ⁻¹' t).indicator 1 := by
      funext p
      by_cases a : X p ∈ s <;> by_cases b : Y p ∈ t <;>
        simp [A, Set.indicator, a, b, show Z (M p) p = Y p from rfl]
    rw [he, lintegral_indicator_one ((hx hs).inter (hy ht)), lintegral_indicator_one ht] at h
    exact h.trans (congrArg (· * μ t) (lintegral_indicator_one (hx hs)))
  have law (t : Set ℝ) (ht : MeasurableSet t) : P (Y ⁻¹' t) = μ t := by
    simpa only [Set.preimage_univ, Set.univ_inter, measure_univ, one_mul] using
      factor Set.univ t MeasurableSet.univ ht
  refine ⟨⟨hy.aemeasurable, Measure.ext fun t ht => (Measure.map_apply hy ht).trans (law t ht)⟩,
    indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_⟩
  intro s t hs ht
  exact (factor s t hs ht).trans (congrArg (P (X ⁻¹' s) * ·) (law t ht).symm)

variable {H : Type} {R : ℕ}

private def score (i j h : H) (rel : UnifiedSpace H R → Time) (p : UnifiedSpace H R) : ℝ :=
  mean + (2 * PathSample.xiNet (extractHyper p.1) h +
    1 / 2 * p.1 (.linkRegimeParam i j 28 (PathSample.linkRegime (extractHyper p.1) i j (rel p))))

private theorem score_law (i j h : H) {rel : UnifiedSpace H R → Time} (hr : Measurable rel)
    (off : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 28 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω)) :
    Measurable (score i j h rel) ∧
      HasLaw (score i j h rel) (gaussianReal mean variance) unifiedMeasure := by
  let X (p : UnifiedSpace H R) := PathSample.xiNet (extractHyper p.1) h
  let M (p : UnifiedSpace H R) := PathSample.linkRegime (extractHyper p.1) i j (rel p)
  let Z (m : ℤ) (p : UnifiedSpace H R) : ℝ := p.1 (.linkRegimeParam i j 28 m)
  have hx : Measurable X := by
    unfold X PathSample.xiNet extractHyper extractHyperCoord
    dsimp only
    fun_prop
  have hm : Measurable M := fp_measurable_linkRegime i j hr
  have hz (m : ℤ) : Measurable (Z m) :=
    (measurable_pi_apply (HyperCoord.linkRegimeParam i j 28 m : HyperCoord H R)).comp measurable_fst
  have hl (m : ℤ) : HasLaw (Z m) (gaussianReal 0 1) unifiedMeasure :=
    hasLaw_unified_hyperCoord (.linkRegimeParam i j 28 m)
  have hi (m : ℤ) : IndepFun (fun p => (X p, M p)) (Z m) unifiedMeasure := by
    refine indepFun_unified_hyperCoord (.linkRegimeParam i j 28 m) ⟨0⟩ (hx.prodMk hm) ?_
    intro θ₁ θ₂ ω he
    have ht := off m θ₁ θ₂ ω he
    simp (disch := simp) only [X, M, PathSample.xiNet, PathSample.linkRegime, PathSample.linkSwRate,
      extractHyper, extractHyperCoord, he, ht]
  constructor
  · have hy : Measurable (fun p => Z (M p) p) :=
      (measurable_from_prod_countable_right (f := fun q : ℤ × UnifiedSpace H R =>
        Z q.1 q.2) hz).comp (hm.prodMk measurable_id)
    exact measurable_const.add ((measurable_const.mul hx).add (measurable_const.mul hy))
  have hfst : HasLaw (fun p : UnifiedSpace H R => p.1) hyperMeasure unifiedMeasure :=
    ⟨measurable_fst.aemeasurable, by
      unfold unifiedMeasure; rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hxlaw : HasLaw X (gaussianReal 0 1) unifiedMeasure := (fp_hasLaw_xiNet h).comp hfst
  obtain ⟨hy, hind⟩ := selected_mark hx hm hz hl hi
  have hs := gaussianReal_const_add (fp_hasLaw_gaussian_linear hxlaw hy hind 2 (1/2)) mean
  have hv : NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg _) * 1 +
      NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * 1 = variance := by
    apply NNReal.eq
    change (2 : ℝ)^2 * 1 + (1/2 : ℝ)^2 * 1 = 17 / 4
    norm_num
  rw [hv, zero_add] at hs
  exact hs

private def endpoint (i j h : H) (rel : UnifiedSpace H R → Time) (p : UnifiedSpace H R) : ℝ :=
  (3/5 : ℝ)^5 * Real.sigmoid (score i j h rel p)^5

private theorem endpoint_nonneg (i j h : H) (rel : UnifiedSpace H R → Time) (p : UnifiedSpace H R) :
    0 ≤ endpoint i j h rel p :=
  mul_nonneg (by norm_num) (pow_nonneg (Real.sigmoid_nonneg _) _)

private theorem endpoint_bound (i j h : H) {rel : UnifiedSpace H R → Time} (hr : Measurable rel)
    (off : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 28 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω)) :
    Measurable (endpoint i j h rel) ∧
    (∫⁻ p, ENNReal.ofReal (endpoint i j h rel p) ∂unifiedMeasure) ≤
      ENNReal.ofReal ((3/5 : ℝ)^5 * (peak * (1/4))) := by
  obtain ⟨hm, hl⟩ := score_law i j h hr off
  have hsig := sigmoid_cont.measurable.pow_const (5 : ℕ)
  refine ⟨measurable_const.mul (hsig.comp hm), ?_⟩
  have hp : 0 ≤ (3/5 : ℝ)^5 := by norm_num
  simp only [endpoint, ENNReal.ofReal_mul hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hl.lintegral_comp hsig.ennreal_ofReal.aemeasurable]
  exact mul_le_mul_right fifth_moment _

private theorem quiet_le_endpoint (i j h : H) (rel : UnifiedSpace H R → Time)
    (p : UnifiedSpace H R) (ct : Time)
    (he : PathSample.xiPairNet (extractHyper p.1) i j = PathSample.xiNet (extractHyper p.1) h) :
    PathSample.macFailProb (extractHyper p.1) i j (rel p) ct 0 0 ^ 5 ≤
      endpoint i j h rel p := by
  unfold PathSample.macFailProb endpoint
  simp only [lt_irrefl, ↓reduceIte, add_zero, mul_pow, he]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sigmoid_pos _).le ?_ 5) (by norm_num)
  apply Real.sigmoid_le
  have ht₁ := (abs_le.mp (StreamingWorld.abs_tanh_lt_one
    (PathSample.linkGP (extractHyper p.1) i j 6 (rel p))).le).2
  have ht₂ := (abs_le.mp (StreamingWorld.abs_tanh_lt_one
    (PathSample.chGP (extractHyper p.1) ct)).le).2
  unfold score mean
  have heq : (extractHyper p.1) (.linkRegimeParam i j 28
      (PathSample.linkRegime (extractHyper p.1) i j (rel p))) =
      p.1 (.linkRegimeParam i j 28 (PathSample.linkRegime (extractHyper p.1) i j (rel p))) := rfl
  rw [heq]
  linarith only [ht₁, ht₂]

theorem densityLossCaps_mac :
    (densityLossCaps Real.pi).2 =
      (3/5 : ℝ)^5 * (Real.exp (-29 / 120) / Real.sqrt (2 * Real.pi * (17/4)) / 2) := by
  have h (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = (n : ℝ) / (d : ℝ) := rfl
  unfold densityLossCaps
  simp only [h, Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat, Nat.cast_one]
  change (3/5 : ℝ) * (3/5) * (3/5 * (3/5)) * (3/5) *
    (Real.exp (-29/120) / Real.sqrt (2/1 * Real.pi * (17/4)) / (2/1)) = _
  norm_num

/-- A measurable majorant for quiet MAC failure on the full network prior.
No independence between the endpoint qualities or between consecutive
packet releases is required. -/
theorem mac_envelope (i j : H) {rel ct : UnifiedSpace H R → Time} (hr : Measurable rel)
    (off : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 28 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω)) :
    ∃ f : UnifiedSpace H R → ℝ, Measurable f ∧
      (∀ p, PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^ 5 ≤ f p) ∧
      (∫⁻ p, ENNReal.ofReal (f p) ∂unifiedMeasure) ≤ ENNReal.ofReal (densityLossCaps Real.pi).2 := by
  obtain ⟨mi, bi⟩ := endpoint_bound i j i hr off
  obtain ⟨mj, bj⟩ := endpoint_bound i j j hr off
  refine ⟨fun p => endpoint i j i rel p + endpoint i j j rel p, mi.add mj, ?_, ?_⟩
  · intro p
    rcases le_total (PathSample.xiNet (extractHyper p.1) i)
        (PathSample.xiNet (extractHyper p.1) j) with h|h
    · exact (quiet_le_endpoint i j j rel p _ (max_eq_right h)).trans
        (le_add_of_nonneg_left (endpoint_nonneg _ _ _ _ _))
    · exact (quiet_le_endpoint i j i rel p _ (max_eq_left h)).trans
        (le_add_of_nonneg_right (endpoint_nonneg _ _ _ _ _))
  simp only [ENNReal.ofReal_add (endpoint_nonneg i j i rel _) (endpoint_nonneg i j j rel _)]
  rw [lintegral_add_left mi.ennreal_ofReal, densityLossCaps_mac]
  refine (add_le_add bi bj).trans_eq ?_
  unfold peak
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Unisono.Solutions.Tight.Exposure
