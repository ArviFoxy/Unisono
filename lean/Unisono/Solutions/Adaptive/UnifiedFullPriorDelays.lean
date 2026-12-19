/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedFullPriorDisturbances
public import Unisono.Solutions.Adaptive.UnifiedSliceNoise
public import Unisono.Spec.Models.UnifiedWorldLaws

/-!
# Unconditional Full-Prior Non-Cox Loss, Forward Delay, Device, & Target Moments

Companion to `UnifiedFullPriorDisturbances`, completing the full-prior moment inventory over
`unifiedMeasure` (zero static boxing, zero prior-slice conditioning) for every remaining physical
disturbance in `UnifiedWorld`:

1. **Core integration & single-coordinate independence helpers (`Section 1`):**
   - `unitUniform_Iio_le_fp`, `lintegral_ofReal_max_zero_unitExp`,
     `lintegral_ofReal_macRetryBackoff_le`, `lintegral_ofReal_sigmoid_mul_gaussian`.
   - `indepFun_unified_hyperCoord`, `indepFun_unified_dynCoord`, `hasLaw_unified_hyperCoord`,
     `hasLaw_unified_dynCoord`, `measure_lt_of_indepFun_unitUniform`,
     `lintegral_unified_regimeExp_eq`, `lintegral_unified_randomExp_eq`.
2. **Full-prior non-Cox packet loss (`Section 2`):**
   - `unified_dropProb_lt_prob_le` (`≤ fpDropProbCap`),
   - `unified_macExhaust_lt_prob_le` (`≤ fpMacExhaustCap`),
   - `unified_nonCoxLoss_prob_le` (`≤ fpDropProbCap + fpMacExhaustCap`).
3. **All 10 storm-free non-Cox forward delay envelopes & Markov tail (`Section 3`):**
   - `unified_nonCoxForwardDelay_lintegral_and_tail_le` (`≤ fpNonCoxDelayMean ≈ 14.05 ms` and
     Markov tail `≤ fpNonCoxDelayMean / G` without GP measurability).
4. **Full-prior device, clock-wander, & target-switch moments (`Section 4`):**
   - `unified_devCbJitter_lintegral_le`, `unified_devOut_prob_le`,
     `unified_devReportNonOut_lintegral_le`, `unified_hostWanderLip_lintegral_eq`,
     `unified_targetSwRate_lintegral_eq`, `unified_targetLatencyAt_lintegral_eq`,
     `unified_targetSw_jump_prob_le`, `unified_targetLatency_jump_abs_lintegral_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pausedPath pausedPath_zero pausedPath_monotone
  pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub pairOf)
open Unisono.Spec.UnifiedWorld (measurable_pausedPath_uncurry measurable_stationaryPath_uncurry)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Elementary `unitUniform` / `unitExp` / Gaussian & coordinate independence -/

section CoreDelaysHelpers

private theorem d_measurable_xiNet (h : H) :
    Measurable fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h := by
  unfold PathSample.xiNet extractHyper extractHyperCoord; dsimp only
  exact (measurable_const.mul (measurable_pi_apply
      (HyperCoord.xiGlobalNet : HyperCoord H R))).add
    (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostNet h : HyperCoord H R)))

private theorem d_measurable_xiPairNet (i j : H) :
    Measurable fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j :=
  (d_measurable_xiNet i).max (d_measurable_xiNet j)

private theorem d_measurable_xiNet_u (h : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.xiNet (extractHyper p.1) h :=
  (d_measurable_xiNet h).comp measurable_fst

private theorem d_measurable_xiPairNet_u (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.xiPairNet (extractHyper p.1) i j :=
  (d_measurable_xiPairNet i j).comp measurable_fst

private theorem xiNet_eq_of_ne {h : H} {c₀ : HyperCoord H R}
    (h1 : HyperCoord.xiGlobalNet ≠ c₀) (h2 : HyperCoord.xiHostNet h ≠ c₀)
    {θ₁ θ₂ : HyperSpace H R} (hne : ∀ c ≠ c₀, θ₁ c = θ₂ c) :
    PathSample.xiNet (extractHyper θ₁) h = PathSample.xiNet (extractHyper θ₂) h := by
  unfold PathSample.xiNet extractHyper extractHyperCoord; dsimp only
  rw [hne _ h1, hne _ h2]

private theorem xiPairNet_eq_of_ne {i j : H} {c₀ : HyperCoord H R}
    (h1 : HyperCoord.xiGlobalNet ≠ c₀) (h2 : HyperCoord.xiHostNet i ≠ c₀)
    (h3 : HyperCoord.xiHostNet j ≠ c₀)
    {θ₁ θ₂ : HyperSpace H R} (hne : ∀ c ≠ c₀, θ₁ c = θ₂ c) :
    PathSample.xiPairNet (extractHyper θ₁) i j = PathSample.xiPairNet (extractHyper θ₂) i j := by
  unfold PathSample.xiPairNet
  rw [xiNet_eq_of_ne h1 h2 hne, xiNet_eq_of_ne h1 h3 hne]

private theorem hostRegime_eq_of_ne {h : H} {c₀ : HyperCoord H R}
    (h1 : HyperCoord.swHostCells h ≠ c₀) (h2 : HyperCoord.swHostRateG h ≠ c₀)
    {θ₁ θ₂ : HyperSpace H R} (hne : ∀ c ≠ c₀, θ₁ c = θ₂ c) {t₁ t₂ : Time} (ht : t₁ = t₂) :
    PathSample.hostRegime (extractHyper θ₁) h t₁
      = PathSample.hostRegime (extractHyper θ₂) h t₂ := by
  unfold PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
  rw [hne _ h1, hne _ h2, ht]

private theorem linkRegime_eq_of_ne {i j : H} {c₀ : HyperCoord H R}
    (h1 : HyperCoord.swLinkCells i j ≠ c₀) (h2 : HyperCoord.swLinkRateG i j ≠ c₀)
    {θ₁ θ₂ : HyperSpace H R} (hne : ∀ c ≠ c₀, θ₁ c = θ₂ c) {t₁ t₂ : Time} (ht : t₁ = t₂) :
    PathSample.linkRegime (extractHyper θ₁) i j t₁
      = PathSample.linkRegime (extractHyper θ₂) i j t₂ := by
  unfold PathSample.linkRegime PathSample.linkSwRate extractHyper extractHyperCoord; dsimp only
  rw [hne _ h1, hne _ h2, ht]

private theorem sigmoid_mono {a b : ℝ} (h : a ≤ b) : sigmoid a ≤ sigmoid b := by
  unfold sigmoid
  have hpos : (0 : ℝ) < 1 + Real.exp (-b) := by positivity
  exact inv_anti₀ hpos (by linarith [Real.exp_le_exp.mpr (neg_le_neg h)])

private theorem d_lintegral_const_exp_add {X Z : HyperSpace H R → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hind : IndepFun X Z hyperMeasure)
    (hZ_law : HasLaw Z (gaussianReal 0 1) hyperMeasure)
    {c μ a b M_X : ℝ} (hc : 0 ≤ c) (hMX_nn : 0 ≤ M_X)
    (hMX : ∫⁻ θ, ENNReal.ofReal (Real.exp (a * X θ)) ∂hyperMeasure ≤ ENNReal.ofReal M_X) :
    ∫⁻ θ, ENNReal.ofReal (c * Real.exp (μ + a * X θ + b * Z θ)) ∂hyperMeasure
      ≤ ENNReal.ofReal (c * M_X * Real.exp (μ + b ^ 2 / 2)) := by
  have hsep : ∀ θ, ENNReal.ofReal (c * Real.exp (μ + a * X θ + b * Z θ))
      = ENNReal.ofReal (c * Real.exp μ)
        * (ENNReal.ofReal (Real.exp (a * X θ)) * ENNReal.ofReal (Real.exp (b * Z θ))) := fun θ => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  simp_rw [hsep]
  have hmX : Measurable fun θ => ENNReal.ofReal (Real.exp (a * X θ)) := by fun_prop
  have hmZ : Measurable fun θ => ENNReal.ofReal (Real.exp (b * Z θ)) := by fun_prop
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_mul_of_indepFun hmX hmZ (hind.comp
      (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (a * x)))
      (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (b * z)))),
    lintegral_exp_of_hasLaw_gaussian hZ_law b]
  calc _ ≤ ENNReal.ofReal (c * Real.exp μ)
          * (ENNReal.ofReal M_X * ENNReal.ofReal (Real.exp (b ^ 2 / 2))) := by
        gcongr
    _ = ENNReal.ofReal (c * M_X * Real.exp (μ + b ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul hMX_nn, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [show c * Real.exp μ * (M_X * Real.exp (b ^ 2 / 2))
          = c * M_X * (Real.exp μ * Real.exp (b ^ 2 / 2)) by ring, ← Real.exp_add]

private theorem d_lintegral_const_exp_add2 {X Z₁ Z₂ : HyperSpace H R → ℝ}
    (hX : Measurable X) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hind1 : IndepFun X Z₁ hyperMeasure)
    (hind2 : IndepFun (fun θ => (X θ, Z₁ θ)) Z₂ hyperMeasure)
    (hZ₁_law : HasLaw Z₁ (gaussianReal 0 1) hyperMeasure)
    (hZ₂_law : HasLaw Z₂ (gaussianReal 0 1) hyperMeasure)
    {c μ a b₁ b₂ M_X : ℝ} (hc : 0 ≤ c) (hMX_nn : 0 ≤ M_X)
    (hMX : ∫⁻ θ, ENNReal.ofReal (Real.exp (a * X θ)) ∂hyperMeasure ≤ ENNReal.ofReal M_X) :
    ∫⁻ θ, ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ + b₂ * Z₂ θ)) ∂hyperMeasure
      ≤ ENNReal.ofReal (c * M_X * Real.exp (μ + b₁ ^ 2 / 2 + b₂ ^ 2 / 2)) := by
  have hsep : ∀ θ, ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ + b₂ * Z₂ θ))
      = ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ))
        * ENNReal.ofReal (Real.exp (b₂ * Z₂ θ)) := fun θ => by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  simp_rw [hsep]
  have hm1 : Measurable fun θ => ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ)) := by
    fun_prop
  have hm2 : Measurable fun θ => ENNReal.ofReal (Real.exp (b₂ * Z₂ θ)) := by fun_prop
  have hi2 : IndepFun (fun θ => ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ)))
      (fun θ => ENNReal.ofReal (Real.exp (b₂ * Z₂ θ))) hyperMeasure :=
    hind2.comp
      (by fun_prop : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal (c * Real.exp (μ + a * q.1 + b₁ * q.2)))
      (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (b₂ * z)))
  rw [lintegral_mul_of_indepFun hm1 hm2 hi2, lintegral_exp_of_hasLaw_gaussian hZ₂_law b₂]
  calc _ ≤ ENNReal.ofReal (c * M_X * Real.exp (μ + b₁ ^ 2 / 2))
          * ENNReal.ofReal (Real.exp (b₂ ^ 2 / 2)) := by
        gcongr; exact d_lintegral_const_exp_add hX hZ₁ hind1 hZ₁_law hc hMX_nn hMX
    _ = ENNReal.ofReal (c * M_X * Real.exp (μ + b₁ ^ 2 / 2 + b₂ ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [mul_assoc, ← Real.exp_add]

theorem unitUniform_Iio_le_fp (p : ℝ) : unitUniform (Set.Iio p) ≤ ENNReal.ofReal p := by
  unfold unitUniform
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    inv_one, one_mul]
  calc volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio p)
      ≤ volume (Set.Ioo (0 : ℝ) p) := measure_mono fun x hx => ⟨hx.1.1, hx.2⟩
    _ = ENNReal.ofReal p := by rw [Real.volume_Ioo, sub_zero]

theorem lintegral_ofReal_max_zero_unitExp :
    ∫⁻ x : ℝ, ENNReal.ofReal (max 0 x) ∂unitExp = 1 := by
  have hlc := lintegral_eq_lintegral_meas_lt unitExp (Eventually.of_forall fun x => le_max_left 0 x)
    (by fun_prop : Measurable fun x : ℝ => max (0 : ℝ) x).aemeasurable
  rw [hlc]
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      unitExp {x : ℝ | t < max 0 x} = ENNReal.ofReal (Real.exp (-t)) := fun t ht => by
    have hset : {x : ℝ | t < max 0 x} = Set.Ioi t := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_max_iff]
      exact ⟨fun h => h.elim (fun h0 => absurd ht (not_lt.mpr h0.le)) id, Or.inr⟩
    rw [hset, unitExp_Ioi_eq ht.le]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hint : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) = 1 := by
    simpa only [neg_mul, one_mul] using integral_exp_neg_Ioi_zero
  rw [hint, ENNReal.ofReal_one]

/-- Exact indicator decomposition & expectation cap for IEEE 802.11 binary-exponential backoff:
for `0 ≤ p ≤ 3 / 5`, `E[macRetryBackoff p U] ≤ (16 / 5) * p`. -/
theorem lintegral_ofReal_macRetryBackoff_le {p : ℝ} (hp0 : 0 ≤ p) (hp35 : p ≤ 3 / 5) :
    ∫⁻ u : ℝ, ENNReal.ofReal (macRetryBackoff p u) ∂unitUniform
      ≤ ENNReal.ofReal ((16 / 5) * p) := by
  have hp1 : p ≤ 1 := hp35.trans (by norm_num)
  have h43 : p ^ 4 ≤ p ^ 3 := pow_le_pow_of_le_one hp0 hp1 (by norm_num : (3 : ℕ) ≤ 4)
  have h32 : p ^ 3 ≤ p ^ 2 := pow_le_pow_of_le_one hp0 hp1 (by norm_num : (2 : ℕ) ≤ 3)
  have h21 : p ^ 2 ≤ p := by
    simpa only [pow_one] using pow_le_pow_of_le_one hp0 hp1 (by norm_num : (1 : ℕ) ≤ 2)
  let I₁ : ℝ → ℝ≥0∞ := Set.indicator (Set.Iio p) fun _ => 1
  let I₂ : ℝ → ℝ≥0∞ := Set.indicator (Set.Iio (p ^ 2)) fun _ => 1
  let I₃ : ℝ → ℝ≥0∞ := Set.indicator (Set.Iio (p ^ 3)) fun _ => 2
  let I₄ : ℝ → ℝ≥0∞ := Set.indicator (Set.Iio (p ^ 4)) fun _ => 4
  have hpt : ∀ u : ℝ, ENNReal.ofReal (macRetryBackoff p u)
      ≤ I₁ u + I₂ u + I₃ u + I₄ u := fun u => by
    unfold macRetryBackoff I₁ I₂ I₃ I₄
    by_cases h4 : u < p ^ 4
    · have h3 : u < p ^ 3 := lt_of_lt_of_le h4 h43
      have h2 : u < p ^ 2 := lt_of_lt_of_le h3 h32
      have h1 : u < p := lt_of_lt_of_le h2 h21
      rw [ite_eq_left h4, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        Set.indicator_of_mem h3, Set.indicator_of_mem h4]; norm_num
    · rw [ite_eq_right h4]
      by_cases h3 : u < p ^ 3
      · have h2 : u < p ^ 2 := lt_of_lt_of_le h3 h32
        have h1 : u < p := lt_of_lt_of_le h2 h21
        rw [ite_eq_left h3, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem h3, Set.indicator_of_notMem h4]; norm_num
      · rw [ite_eq_right h3]
        by_cases h2 : u < p ^ 2
        · have h1 : u < p := lt_of_lt_of_le h2 h21
          rw [ite_eq_left h2, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
            Set.indicator_of_notMem h3, Set.indicator_of_notMem h4]; norm_num
        · rw [ite_eq_right h2]
          by_cases h1 : u < p
          · rw [ite_eq_left h1, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem h3, Set.indicator_of_notMem h4]; norm_num
          · rw [ite_eq_right h1, ENNReal.ofReal_zero]; exact bot_le
  have hm₁ : Measurable I₁ := measurable_const.indicator measurableSet_Iio
  have hm₂ : Measurable I₂ := measurable_const.indicator measurableSet_Iio
  have hm₃ : Measurable I₃ := measurable_const.indicator measurableSet_Iio
  calc ∫⁻ u, ENNReal.ofReal (macRetryBackoff p u) ∂unitUniform
      ≤ ∫⁻ u, (I₁ u + I₂ u + I₃ u + I₄ u) ∂unitUniform := lintegral_mono hpt
    _ = (∫⁻ u, I₁ u ∂unitUniform) + (∫⁻ u, I₂ u ∂unitUniform)
          + (∫⁻ u, I₃ u ∂unitUniform) + (∫⁻ u, I₄ u ∂unitUniform) := by
        rw [lintegral_add_left (f := fun u => I₁ u + I₂ u + I₃ u) ((hm₁.add hm₂).add hm₃),
          lintegral_add_left (f := fun u => I₁ u + I₂ u) (hm₁.add hm₂),
          lintegral_add_left (f := I₁) hm₁]
    _ = 1 * unitUniform (Set.Iio p) + 1 * unitUniform (Set.Iio (p ^ 2))
          + 2 * unitUniform (Set.Iio (p ^ 3)) + 4 * unitUniform (Set.Iio (p ^ 4)) := by
        unfold I₁ I₂ I₃ I₄
        rw [lintegral_indicator measurableSet_Iio, lintegral_indicator measurableSet_Iio,
          lintegral_indicator measurableSet_Iio, lintegral_indicator measurableSet_Iio,
          setLIntegral_const, setLIntegral_const, setLIntegral_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal p + ENNReal.ofReal (p ^ 2)
          + ENNReal.ofReal 2 * ENNReal.ofReal (p ^ 3)
          + ENNReal.ofReal 4 * ENNReal.ofReal (p ^ 4) := by
        simp only [one_mul, ENNReal.ofReal_ofNat]
        gcongr <;> exact unitUniform_Iio_le_fp _
    _ = ENNReal.ofReal (p + p ^ 2 + 2 * p ^ 3 + 4 * p ^ 4) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add hp0 (sq_nonneg p),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((16 / 5) * p) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hp2 : p ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith
        have hp3 : p ^ 3 ≤ (3 / 5 : ℝ) ^ 3 := by nlinarith [sq_nonneg p]
        nlinarith

/-- By Gaussian symmetry `g ↦ -g` and `sigmoid x + sigmoid (-x) = 1`,
`∫⁻ g, ofReal (sigmoid (a * g)) ∂(gaussianReal 0 1) = ofReal (1 / 2)` for every `a : ℝ`. -/
theorem lintegral_ofReal_sigmoid_mul_gaussian (a : ℝ) :
    ∫⁻ g : ℝ, ENNReal.ofReal (sigmoid (a * g)) ∂(gaussianReal 0 1) = ENNReal.ofReal (1 / 2) := by
  let I : ℝ≥0∞ := ∫⁻ g : ℝ, ENNReal.ofReal (sigmoid (a * g)) ∂(gaussianReal 0 1)
  have hneg_law : Measure.map (fun g : ℝ => -g) (gaussianReal 0 1) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hI_neg : ∫⁻ g : ℝ, ENNReal.ofReal (sigmoid (-(a * g))) ∂(gaussianReal 0 1) = I := by
    have h := lintegral_map (μ := gaussianReal 0 1)
      (f := fun g : ℝ => ENNReal.ofReal (sigmoid (a * g)))
      (g := fun g : ℝ => -g)
      (ENNReal.measurable_ofReal.comp (continuous_sigmoid.measurable.comp
        (measurable_const.mul measurable_id))) measurable_neg
    rw [hneg_law] at h
    simpa only [Function.comp_apply, mul_neg] using h.symm
  have hm_sig : Measurable fun g : ℝ => ENNReal.ofReal (sigmoid (a * g)) :=
    ENNReal.measurable_ofReal.comp (continuous_sigmoid.measurable.comp
      (measurable_const.mul measurable_id))
  have hsum : I + I = 1 := by
    calc I + I
        = (∫⁻ g, ENNReal.ofReal (sigmoid (a * g)) ∂(gaussianReal 0 1))
          + (∫⁻ g, ENNReal.ofReal (sigmoid (-(a * g))) ∂(gaussianReal 0 1)) := by rw [hI_neg]
      _ = ∫⁻ g, (ENNReal.ofReal (sigmoid (a * g))
            + ENNReal.ofReal (sigmoid (-(a * g)))) ∂(gaussianReal 0 1) := by
          rw [← lintegral_add_left hm_sig]
      _ = ∫⁻ _g, (1 : ℝ≥0∞) ∂(gaussianReal 0 1) := by
          refine lintegral_congr fun g => ?_
          rw [← ENNReal.ofReal_add (sigmoid_pos _).le (sigmoid_pos _).le, sigmoid_add_neg,
            ENNReal.ofReal_one]
      _ = 1 := by simp [measure_univ]
  have h2I : (2 : ℝ≥0∞) * I = 1 := by rw [two_mul, hsum]
  calc I = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * I) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ := by rw [h2I, mul_one]
    _ = ENNReal.ofReal (1 / 2) := by rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; simp

theorem hasLaw_unified_hyperCoord (c : HyperCoord H R) :
    HasLaw (fun p : UnifiedSpace H R => p.1 c) (hyperCoordLaw c) unifiedMeasure := by
  have h1 : HasLaw (fun p : UnifiedSpace H R => p.1) hyperMeasure unifiedMeasure :=
    ⟨measurable_fst.aemeasurable, by
      unfold unifiedMeasure; rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact (hasLaw_hyperCoord_fp c).comp h1

theorem hasLaw_unified_dynCoord (c : DynCoord H R) :
    HasLaw (fun p : UnifiedSpace H R => p.2 c) (dynCoordLaw c) unifiedMeasure := by
  have h1 : HasLaw (fun p : UnifiedSpace H R => p.2) dynMeasure unifiedMeasure :=
    ⟨measurable_snd.aemeasurable, by
      unfold unifiedMeasure; rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  exact (hasLaw_dynCoord_fp c).comp h1

theorem lintegral_unified_fst {f : HyperSpace H R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : UnifiedSpace H R, f p.1 ∂unifiedMeasure = ∫⁻ θ : HyperSpace H R, f θ ∂hyperMeasure := by
  unfold unifiedMeasure
  rw [lintegral_prod (f := fun p : UnifiedSpace H R => f p.1) (hf.comp measurable_fst).aemeasurable]
  simp [measure_univ]

/-- Reusable full-prior integral of `c * exp (μ + a * xiNet θ h)` on `UnifiedSpace H R`. -/
private theorem d_lintegral_unified_xiNet (h : H) {c μ a : ℝ} (hc : 0 ≤ c) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (c * Real.exp (μ + a * PathSample.xiNet (extractHyper p.1) h)) ∂unifiedMeasure
      = ENNReal.ofReal (c * Real.exp (μ + a ^ 2 / 2)) := by
  rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ENNReal.ofReal (c * Real.exp (μ + a * PathSample.xiNet (extractHyper θ) h)))
    (by have := d_measurable_xiNet (R := R) h; fun_prop)]
  have h0 : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (c * Real.exp (μ + a * PathSample.xiNet (extractHyper θ) h))
        = ENNReal.ofReal (c * Real.exp μ)
          * ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) h)) := fun θ => by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  simp_rw [h0]
  rw [lintegral_const_mul _ (by have := d_measurable_xiNet (R := R) h; fun_prop),
    lintegral_exp_xiNet, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [mul_assoc, ← Real.exp_add]

/-- Reusable full-prior upper bound on `c * exp (μ + a * xiPairNet θ i j)` on `UnifiedSpace H R`. -/
private theorem d_lintegral_unified_xiPairNet_le (i j : H) {c μ a : ℝ} (hc : 0 ≤ c) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (c * Real.exp (μ + a * PathSample.xiPairNet (extractHyper p.1) i j)) ∂unifiedMeasure
      ≤ ENNReal.ofReal (c * 2 * Real.exp (μ + a ^ 2 / 2)) := by
  rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ENNReal.ofReal (c * Real.exp (μ + a * PathSample.xiPairNet (extractHyper θ) i j)))
    (by have := d_measurable_xiPairNet (R := R) i j; fun_prop)]
  have h0 : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (c * Real.exp (μ + a * PathSample.xiPairNet (extractHyper θ) i j))
        = ENNReal.ofReal (c * Real.exp μ)
          * ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j)) := fun θ => by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  simp_rw [h0]
  rw [lintegral_const_mul _ (by have := d_measurable_xiPairNet (R := R) i j; fun_prop)]
  calc ENNReal.ofReal (c * Real.exp μ)
        * ∫⁻ θ, ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j))
            ∂hyperMeasure
      ≤ ENNReal.ofReal (c * Real.exp μ) * ENNReal.ofReal (2 * Real.exp (a ^ 2 / 2)) := by
        gcongr; exact lintegral_exp_xiPairNet_le i j a
    _ = ENNReal.ofReal (c * 2 * Real.exp (μ + a ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [show c * Real.exp μ * (2 * Real.exp (a ^ 2 / 2))
          = c * 2 * (Real.exp μ * Real.exp (a ^ 2 / 2)) by ring, ← Real.exp_add]

/-- **Master single-coordinate independence on `UnifiedSpace H R` (hyper coordinate):**
any measurable `f : UnifiedSpace H R → β` that does not depend on `p.1 c₀` is independent of
`p ↦ p.1 c₀` under `unifiedMeasure`. -/
theorem indepFun_unified_hyperCoord {β : Type*} [MeasurableSpace β] (c₀ : HyperCoord H R)
    (hv : Nonempty c₀.Val) {f : UnifiedSpace H R → β} (hf : Measurable f)
    (hind : ∀ θ₁ θ₂ ω, (∀ c ≠ c₀, θ₁ c = θ₂ c) → f (θ₁, ω) = f (θ₂, ω)) :
    IndepFun f (fun p : UnifiedSpace H R => p.1 c₀) unifiedMeasure := by
  classical
  let P : HyperCoord H R → Prop := fun c => c = c₀
  let U₁ := (c : {c : HyperCoord H R // P c}) → c.1.Val
  let U₂ := (c : {c : HyperCoord H R // ¬ P c}) → c.1.Val
  let e := splitPiEquiv P (fun c : HyperCoord H R => c.Val)
  let μ₁ : Measure U₁ := Measure.infinitePi fun c => hyperCoordLaw c.1
  let μ₂ : Measure U₂ := Measure.infinitePi fun c => hyperCoordLaw c.1
  have hmp : MeasurePreserving e hyperMeasure (μ₁.prod μ₂) :=
    measurePreserving_splitPiEquiv P (hyperCoordLaw (H := H) (R := R))
  have hmp_e : MeasurePreserving (fun p : UnifiedSpace H R => (e p.1, p.2))
      unifiedMeasure ((μ₁.prod μ₂).prod dynMeasure) :=
    hmp.prod (MeasurePreserving.id dynMeasure)
  let v₀ : c₀.Val := Classical.choice hv
  let u₀ : U₁ := fun c => c.2 ▸ v₀
  let g : U₂ × DynSpace H R → β := fun q => f (e.symm (u₀, q.1), q.2)
  have hg_m : Measurable g :=
    hf.comp ((e.symm.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)
  have hf_eq : f = fun p : UnifiedSpace H R => g ((e p.1).2, p.2) := by
    funext ⟨θ, ω⟩
    refine hind θ (e.symm (u₀, (e θ).2)) ω fun c hc => ?_
    have h1 : e.symm (u₀, (e θ).2) c = (e θ).2 ⟨c, hc⟩ := dite_eq_right hc
    rw [h1]; rfl
  have hc_eq : (fun p : UnifiedSpace H R => p.1 c₀)
      = (fun u : U₁ => u ⟨c₀, rfl⟩) ∘ (fun p => (e p.1).1) := rfl
  have hind_pair : IndepFun (fun p : UnifiedSpace H R => ((e p.1).2, p.2))
      (fun p : UnifiedSpace H R => (e p.1).1) unifiedMeasure := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hS : MeasurableSet {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A ∧ q.1.1 ∈ B} :=
      (hA.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).inter
        (hB.preimage (measurable_fst.comp measurable_fst))
    have hSA : MeasurableSet {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A} :=
      hA.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hSB : MeasurableSet {q : (U₁ × U₂) × DynSpace H R | q.1.1 ∈ B} :=
      hB.preimage (measurable_fst.comp measurable_fst)
    have hpre : (fun p : UnifiedSpace H R => ((e p.1).2, p.2)) ⁻¹' A
          ∩ (fun p : UnifiedSpace H R => (e p.1).1) ⁻¹' B
        = (fun p : UnifiedSpace H R => (e p.1, p.2)) ⁻¹'
            {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A ∧ q.1.1 ∈ B} := rfl
    have hpreA : (fun p : UnifiedSpace H R => ((e p.1).2, p.2)) ⁻¹' A
        = (fun p : UnifiedSpace H R => (e p.1, p.2)) ⁻¹'
            {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A} := rfl
    have hpreB : (fun p : UnifiedSpace H R => (e p.1).1) ⁻¹' B
        = (fun p : UnifiedSpace H R => (e p.1, p.2)) ⁻¹'
            {q : (U₁ × U₂) × DynSpace H R | q.1.1 ∈ B} := rfl
    rw [hpre, hpreA, hpreB, hmp_e.measure_preimage hS.nullMeasurableSet,
      hmp_e.measure_preimage hSA.nullMeasurableSet, hmp_e.measure_preimage hSB.nullMeasurableSet,
      Measure.prod_apply hS, Measure.prod_apply hSA, Measure.prod_apply hSB]
    have hsec : ∀ u : U₁ × U₂,
        dynMeasure (Prod.mk u ⁻¹' {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A ∧ q.1.1 ∈ B})
          = Set.indicator B (fun _ => (1 : ℝ≥0∞)) u.1
              * dynMeasure (Prod.mk u.2 ⁻¹' A) := fun u => by
      by_cases hu : u.1 ∈ B
      · rw [Set.indicator_of_mem hu, one_mul]; congr 1; ext ω; simp [hu]
      · rw [Set.indicator_of_notMem hu, zero_mul]
        have he : Prod.mk u ⁻¹'
            {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A ∧ q.1.1 ∈ B} = ∅ := by
          ext ω; simp [hu]
        rw [he, measure_empty]
    have hsecA : ∀ u : U₁ × U₂,
        dynMeasure (Prod.mk u ⁻¹' {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A})
          = dynMeasure (Prod.mk u.2 ⁻¹' A) := fun _ => rfl
    have hsecB : ∀ u : U₁ × U₂,
        dynMeasure (Prod.mk u ⁻¹' {q : (U₁ × U₂) × DynSpace H R | q.1.1 ∈ B})
          = Set.indicator B (fun _ => (1 : ℝ≥0∞)) u.1 := fun u => by
      by_cases hu : u.1 ∈ B
      · rw [Set.indicator_of_mem hu]
        have he : Prod.mk u ⁻¹' {q : (U₁ × U₂) × DynSpace H R | q.1.1 ∈ B} = Set.univ := by
          ext ω; simp [hu]
        rw [he, measure_univ]
      · rw [Set.indicator_of_notMem hu]
        have he : Prod.mk u ⁻¹' {q : (U₁ × U₂) × DynSpace H R | q.1.1 ∈ B} = ∅ := by
          ext ω; simp [hu]
        rw [he, measure_empty]
    simp_rw [hsec, hsecA, hsecB]
    have hm1 : Measurable fun u₁ : U₁ => Set.indicator B (fun _ => (1 : ℝ≥0∞)) u₁ :=
      measurable_const.indicator hB
    have hm2 : Measurable fun u₂ : U₂ => dynMeasure (Prod.mk u₂ ⁻¹' A) :=
      measurable_measure_prodMk_left hA
    rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable,
      lintegral_prod (f := fun u : U₁ × U₂ => dynMeasure (Prod.mk u.2 ⁻¹' A))
        (hm2.comp measurable_snd).aemeasurable,
      lintegral_prod (f := fun u : U₁ × U₂ => Set.indicator B (fun _ => (1 : ℝ≥0∞)) u.1)
        (hm1.comp measurable_fst).aemeasurable]
    simp [measure_univ, mul_comm]
  rw [hf_eq, hc_eq]
  exact hind_pair.comp hg_m (measurable_pi_apply (⟨c₀, rfl⟩ : {c : HyperCoord H R // P c}))

/-- **Master single-coordinate independence on `UnifiedSpace H R` (dynamic coordinate):**
any measurable `f : UnifiedSpace H R → β` that does not depend on `p.2 d₀` is independent of
`p ↦ p.2 d₀` under `unifiedMeasure`. -/
theorem indepFun_unified_dynCoord {β : Type*} [MeasurableSpace β] (d₀ : DynCoord H R)
    (hv : Nonempty d₀.Val) {f : UnifiedSpace H R → β} (hf : Measurable f)
    (hind : ∀ θ ω₁ ω₂, (∀ d ≠ d₀, ω₁ d = ω₂ d) → f (θ, ω₁) = f (θ, ω₂)) :
    IndepFun f (fun p : UnifiedSpace H R => p.2 d₀) unifiedMeasure := by
  classical
  let P : DynCoord H R → Prop := fun d => d = d₀
  let U₁ := (d : {d : DynCoord H R // P d}) → d.1.Val
  let U₂ := (d : {d : DynCoord H R // ¬ P d}) → d.1.Val
  let e := splitPiEquiv P (fun d : DynCoord H R => d.Val)
  let μ₁ : Measure U₁ := Measure.infinitePi fun d => dynCoordLaw d.1
  let μ₂ : Measure U₂ := Measure.infinitePi fun d => dynCoordLaw d.1
  have hmp : MeasurePreserving e dynMeasure (μ₁.prod μ₂) :=
    measurePreserving_splitPiEquiv P (dynCoordLaw (H := H) (R := R))
  have hmp_e : MeasurePreserving (fun p : UnifiedSpace H R => (p.1, e p.2))
      unifiedMeasure (hyperMeasure.prod (μ₁.prod μ₂)) :=
    (MeasurePreserving.id hyperMeasure).prod hmp
  let v₀ : d₀.Val := Classical.choice hv
  let u₀ : U₁ := fun d => d.2 ▸ v₀
  let g : HyperSpace H R × U₂ → β := fun q => f (q.1, e.symm (u₀, q.2))
  have hg_m : Measurable g :=
    hf.comp (measurable_fst.prodMk
      (e.symm.measurable.comp (measurable_const.prodMk measurable_snd)))
  have hf_eq : f = fun p : UnifiedSpace H R => g (p.1, (e p.2).2) := by
    funext ⟨θ, ω⟩
    refine hind θ ω (e.symm (u₀, (e ω).2)) fun d hd => ?_
    have h1 : e.symm (u₀, (e ω).2) d = (e ω).2 ⟨d, hd⟩ := dite_eq_right hd
    rw [h1]; rfl
  have hd_eq : (fun p : UnifiedSpace H R => p.2 d₀)
      = (fun u : U₁ => u ⟨d₀, rfl⟩) ∘ (fun p => (e p.2).1) := rfl
  have hind_pair : IndepFun (fun p : UnifiedSpace H R => (p.1, (e p.2).2))
      (fun p : UnifiedSpace H R => (e p.2).1) unifiedMeasure := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hS : MeasurableSet {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A ∧ q.2.1 ∈ B} :=
      (hA.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).inter
        (hB.preimage (measurable_fst.comp measurable_snd))
    have hSA : MeasurableSet {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A} :=
      hA.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hSB : MeasurableSet {q : HyperSpace H R × (U₁ × U₂) | q.2.1 ∈ B} :=
      hB.preimage (measurable_fst.comp measurable_snd)
    have hpre : (fun p : UnifiedSpace H R => (p.1, (e p.2).2)) ⁻¹' A
          ∩ (fun p : UnifiedSpace H R => (e p.2).1) ⁻¹' B
        = (fun p : UnifiedSpace H R => (p.1, e p.2)) ⁻¹'
            {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A ∧ q.2.1 ∈ B} := rfl
    have hpreA : (fun p : UnifiedSpace H R => (p.1, (e p.2).2)) ⁻¹' A
        = (fun p : UnifiedSpace H R => (p.1, e p.2)) ⁻¹'
            {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A} := rfl
    have hpreB : (fun p : UnifiedSpace H R => (e p.2).1) ⁻¹' B
        = (fun p : UnifiedSpace H R => (p.1, e p.2)) ⁻¹'
            {q : HyperSpace H R × (U₁ × U₂) | q.2.1 ∈ B} := rfl
    rw [hpre, hpreA, hpreB, hmp_e.measure_preimage hS.nullMeasurableSet,
      hmp_e.measure_preimage hSA.nullMeasurableSet, hmp_e.measure_preimage hSB.nullMeasurableSet,
      Measure.prod_apply hS, Measure.prod_apply hSA, Measure.prod_apply hSB]
    have hsec : ∀ θ : HyperSpace H R,
        (μ₁.prod μ₂) (Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) |
            (q.1, q.2.2) ∈ A ∧ q.2.1 ∈ B})
          = μ₁ B * μ₂ (Prod.mk θ ⁻¹' A) := fun θ => by
      have hset : Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A ∧ q.2.1 ∈ B}
          = B ×ˢ (Prod.mk θ ⁻¹' A) := by ext ⟨u₁, u₂⟩; simp [and_comm]
      rw [hset, Measure.prod_prod]
    have hsecA : ∀ θ : HyperSpace H R,
        (μ₁.prod μ₂) (Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A})
          = μ₂ (Prod.mk θ ⁻¹' A) := fun θ => by
      have hset : Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A}
          = Set.univ ×ˢ (Prod.mk θ ⁻¹' A) := by ext ⟨u₁, u₂⟩; simp
      rw [hset, Measure.prod_prod, measure_univ, one_mul]
    have hsecB : ∀ θ : HyperSpace H R,
        (μ₁.prod μ₂) (Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) | q.2.1 ∈ B})
          = μ₁ B := fun θ => by
      have hset : Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) | q.2.1 ∈ B}
          = B ×ˢ Set.univ := by ext ⟨u₁, u₂⟩; simp
      rw [hset, Measure.prod_prod, measure_univ, mul_one]
    simp_rw [hsec, hsecA, hsecB]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left hA),
      lintegral_const, measure_univ, mul_one, mul_comm]
  rw [hf_eq, hd_eq]
  exact hind_pair.comp hg_m (measurable_pi_apply (⟨d₀, rfl⟩ : {d : DynCoord H R // P d}))

/-- If `U` has law `unitUniform` and is independent of a measurable threshold `p : Ω → ℝ`, then
`P(U < p) ≤ ∫⁻ ω, ofReal (p ω) ∂P`. -/
theorem measure_lt_of_indepFun_unitUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p U : Ω → ℝ} (hp : Measurable p) (hU : Measurable U)
    (hU_law : HasLaw U unitUniform P) (hind : IndepFun p U P) :
    P {ω | U ω < p ω} ≤ ∫⁻ ω, ENNReal.ofReal (p ω) ∂P := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} := measurableSet_lt measurable_snd measurable_fst
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hU.aemeasurable).mp hind
  rw [hU_law.map_eq] at hmap
  have hpre : {ω | U ω < p ω} = (fun ω => (p ω, U ω)) ⁻¹' {q : ℝ × ℝ | q.2 < q.1} := rfl
  rw [hpre, ← Measure.map_apply (hp.prodMk hU) hS, hmap, Measure.prod_apply hS]
  calc ∫⁻ x, unitUniform (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.2 < q.1}) ∂(P.map p)
      ≤ ∫⁻ x, ENNReal.ofReal x ∂(P.map p) :=
        lintegral_mono fun x => unitUniform_Iio_le_fp x
    _ = ∫⁻ ω, ENNReal.ofReal (p ω) ∂P :=
        lintegral_map ENNReal.measurable_ofReal hp

/-- Joint measurability of `hostRegime θ h (τ p)` for any measurable random time `τ`. -/
theorem fp_measurable_hostRegime (h : H) {τ : UnifiedSpace H R → Time} (hτ : Measurable τ) :
    Measurable fun p : UnifiedSpace H R => PathSample.hostRegime (extractHyper p.1) h (τ p) := by
  have hsw : Measurable fun p : UnifiedSpace H R => p.1 (.swHostCells h) :=
    (measurable_pi_apply (HyperCoord.swHostCells h : HyperCoord H R)).comp measurable_fst
  have hlam : Measurable fun p : UnifiedSpace H R =>
      PathSample.hostSwRate (extractHyper p.1) h := by
    unfold PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    exact (((measurable_pi_apply (HyperCoord.swHostRateG h : HyperCoord H R)).comp
      measurable_fst).const_mul _).const_add _ |>.exp
  exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp (hsw.prodMk (hlam.mul hτ)))

/-- Joint measurability of `linkRegime θ i j (τ p)` for any measurable random time `τ`. -/
theorem fp_measurable_linkRegime (i j : H) {τ : UnifiedSpace H R → Time} (hτ : Measurable τ) :
    Measurable fun p : UnifiedSpace H R => PathSample.linkRegime (extractHyper p.1) i j (τ p) := by
  have hsw : Measurable fun p : UnifiedSpace H R => p.1 (.swLinkCells i j) :=
    (measurable_pi_apply (HyperCoord.swLinkCells i j : HyperCoord H R)).comp measurable_fst
  have hlam : Measurable fun p : UnifiedSpace H R =>
      PathSample.linkSwRate (extractHyper p.1) i j := by
    unfold PathSample.linkSwRate PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    exact (((measurable_pi_apply (HyperCoord.swLinkRateG i j : HyperCoord H R)).comp
      measurable_fst).const_mul _).const_add _ |>.exp
  exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp (hsw.prodMk (hlam.mul hτ)))

/-- Joint measurability of `targetRegime θ (τ p)` for any measurable random time `τ`. -/
theorem fp_measurable_targetRegime {τ : UnifiedSpace H R → Time} (hτ : Measurable τ) :
    Measurable fun p : UnifiedSpace H R => PathSample.targetRegime (extractHyper p.1) (τ p) := by
  have hsw : Measurable fun p : UnifiedSpace H R => p.1 .swTargetCells :=
    (measurable_pi_apply (HyperCoord.swTargetCells : HyperCoord H R)).comp measurable_fst
  have hlam : Measurable fun p : UnifiedSpace H R =>
      PathSample.targetSwRate (extractHyper p.1) := by
    unfold PathSample.targetSwRate PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    exact (((measurable_pi_apply (HyperCoord.swTargetRateG : HyperCoord H R)).comp
      measurable_fst).const_mul _).const_add _ |>.exp
  exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp (hsw.prodMk (hlam.mul hτ)))

/-- Cast-free helper: integrate `A p * exp (b * eval (M p) (p.1 (c (M p))))` when each
`eval m (p.1 (c m))` has law `gaussianReal 0 1` and `(A, M)` does not depend on `p.1 (c m)`. -/
theorem lintegral_unified_regimeExp_eq {c : ℤ → HyperCoord H R}
    (eval : ∀ m, (c m).Val → ℝ) (hval_m : ∀ m, Measurable (eval m))
    (hv : ∀ m, Nonempty (c m).Val)
    (hLaw : ∀ m, (hyperCoordLaw (c m)).map (eval m) = gaussianReal 0 1)
    {A : UnifiedSpace H R → ℝ≥0∞} {M : UnifiedSpace H R → ℤ}
    (hA : Measurable A) (hM : Measurable M)
    (hind : ∀ m θ₁ θ₂ ω, (∀ k ≠ c m, θ₁ k = θ₂ k) →
      (A (θ₁, ω), M (θ₁, ω)) = (A (θ₂, ω), M (θ₂, ω))) (b : ℝ) :
    ∫⁻ p : UnifiedSpace H R,
        A p * ENNReal.ofReal (Real.exp (b * eval (M p) (p.1 (c (M p))))) ∂unifiedMeasure
      = (∫⁻ p : UnifiedSpace H R, A p ∂unifiedMeasure)
          * ENNReal.ofReal (Real.exp (b ^ 2 / 2)) := by
  let Z : ℤ → UnifiedSpace H R → ℝ := fun m p => eval m (p.1 (c m))
  have hZ_m : ∀ m, Measurable (Z m) := fun m =>
    (hval_m m).comp ((measurable_pi_apply (c m)).comp measurable_fst)
  have hZ_law : ∀ m, HasLaw (Z m) (gaussianReal 0 1) unifiedMeasure := fun m => by
    refine ⟨(hZ_m m).aemeasurable, ?_⟩
    have hm : Measurable fun p : UnifiedSpace H R => p.1 (c m) :=
      (measurable_pi_apply (c m)).comp measurable_fst
    have h1 := hasLaw_unified_hyperCoord (c m)
    change unifiedMeasure.map ((eval m) ∘ fun p : UnifiedSpace H R => p.1 (c m)) = gaussianReal 0 1
    rw [← Measure.map_map (hval_m m) hm, h1.map_eq, hLaw m]
  have hZ_ind : ∀ m, IndepFun (fun p => (A p, M p)) (Z m) unifiedMeasure := fun m =>
    (indepFun_unified_hyperCoord (c m) (hv m) (hA.prodMk hM) (hind m)).comp
      measurable_id (hval_m m)
  rw [lintegral_regimeCoord (F := fun z => ENNReal.ofReal (Real.exp (b * z)))
    hA hM hZ_m hZ_law hZ_ind (by fun_prop)]
  congr 1
  have hG : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact lintegral_exp_of_hasLaw_gaussian hG b

/-- Cast-free helper: integrate `A p * max 0 (eval (K p) (p.2 (c (K p))))` when each
`eval k (p.2 (c k))` has law `unitExp` and `(A, K)` does not depend on `p.2 (c k)`. -/
theorem lintegral_unified_randomExp_eq {c : ℤ → DynCoord H R}
    (eval : ∀ k, (c k).Val → ℝ) (hval_m : ∀ k, Measurable (eval k))
    (hv : ∀ k, Nonempty (c k).Val)
    (hLaw : ∀ k, (dynCoordLaw (c k)).map (eval k) = unitExp)
    {A : UnifiedSpace H R → ℝ≥0∞} {K : UnifiedSpace H R → ℤ}
    (hA : Measurable A) (hK : Measurable K)
    (hind : ∀ k θ ω₁ ω₂, (∀ d ≠ c k, ω₁ d = ω₂ d) →
      (A (θ, ω₁), K (θ, ω₁)) = (A (θ, ω₂), K (θ, ω₂))) :
    ∫⁻ p : UnifiedSpace H R,
        A p * ENNReal.ofReal (max 0 (eval (K p) (p.2 (c (K p))))) ∂unifiedMeasure
      = ∫⁻ p : UnifiedSpace H R, A p ∂unifiedMeasure := by
  let Z : ℤ → UnifiedSpace H R → ℝ := fun k p => eval k (p.2 (c k))
  have hZ_m : ∀ k, Measurable (Z k) := fun k =>
    (hval_m k).comp ((measurable_pi_apply (c k)).comp measurable_snd)
  have hZ_law : ∀ k, HasLaw (Z k) unitExp unifiedMeasure := fun k => by
    refine ⟨(hZ_m k).aemeasurable, ?_⟩
    have hm : Measurable fun p : UnifiedSpace H R => p.2 (c k) :=
      (measurable_pi_apply (c k)).comp measurable_snd
    have h1 := hasLaw_unified_dynCoord (c k)
    change unifiedMeasure.map ((eval k) ∘ fun p : UnifiedSpace H R => p.2 (c k)) = unitExp
    rw [← Measure.map_map (hval_m k) hm, h1.map_eq, hLaw k]
  have hZ_ind : ∀ k, IndepFun (fun p => (A p, K p)) (Z k) unifiedMeasure := fun k =>
    (indepFun_unified_dynCoord (c k) (hv k) (hA.prodMk hK) (hind k)).comp
      measurable_id (hval_m k)
  rw [lintegral_regimeCoord (F := fun z => ENNReal.ofReal (max 0 z))
    hA hK hZ_m hZ_law hZ_ind (by fun_prop), lintegral_ofReal_max_zero_unitExp, mul_one]

/-- Helper: measurable evaluation of a `ℤ`-indexed real hyper-coordinate at a measurable random
index `M : UnifiedSpace H R → ℤ`. -/
private theorem measurable_hyperRegimeEval {Z : ℤ → HyperSpace H R → ℝ}
    (hZ : ∀ m, Measurable (Z m)) {M : UnifiedSpace H R → ℤ} (hM : Measurable M) :
    Measurable fun p : UnifiedSpace H R => Z (M p) p.1 :=
  (measurable_from_prod_countable_right (f := fun q : ℤ × HyperSpace H R => Z q.1 q.2) hZ).comp
    (hM.prodMk measurable_fst)

private theorem measurable_dynRegimeEval {Z : ℤ → DynSpace H R → ℝ}
    (hZ : ∀ k, Measurable (Z k)) {K : UnifiedSpace H R → ℤ} (hK : Measurable K) :
    Measurable fun p : UnifiedSpace H R => Z (K p) p.2 :=
  (measurable_from_prod_countable_right (f := fun q : ℤ × DynSpace H R => Z q.1 q.2) hZ).comp
    (hK.prodMk measurable_snd)

end CoreDelaysHelpers

/-! ## Section 2: Full-prior non-Cox packet loss (`dropProbAt` & storm-free MAC exhaustion) -/

section NonCoxLoss

theorem unified_dropProb_envelope (i j : H) {rel : UnifiedSpace H R → Time}
    (hrel_m : Measurable rel)
    (hrel_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 26 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω)) :
    ∃ f : UnifiedSpace H R → ℝ, Measurable f ∧
      (∀ p, PathSample.dropProbAt (extractHyper p.1) i j (rel p) ≤ f p) ∧
      (∀ p p', p.1 = p'.1 → rel p = rel p' → f p = f p') ∧
      (∫⁻ p, ENNReal.ofReal (f p) ∂unifiedMeasure) ≤ ENNReal.ofReal fpDropProbCap := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.linkRegime (extractHyper p.1) i j (rel p)
  have hM_m : Measurable M := fp_measurable_linkRegime i j hrel_m
  let pCap : UnifiedSpace H R → ℝ := fun p =>
    Real.exp (-23 / 2 + 3 * PathSample.xiPairNet (extractHyper p.1) i j
      + (4 / 5) * p.1 (.linkRegimeParam i j 26 (M p)))
  have hdp_le : ∀ p, PathSample.dropProbAt (extractHyper p.1) i j (rel p) ≤ pCap p := fun p => by
    unfold PathSample.dropProbAt pCap M
    have hst := sigmoid_mul_tanh_le_one
      ((1 / 2) * (extractHyper p.1) (.linkRegimeParam i j 27
        (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
      (PathSample.linkGP (extractHyper p.1) i j 6 (rel p))
    refine (sigmoid_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    have hg : (extractHyper p.1) (.linkRegimeParam i j 26
        (PathSample.linkRegime (extractHyper p.1) i j (rel p)))
      = p.1 (.linkRegimeParam i j 26 (PathSample.linkRegime (extractHyper p.1) i j (rel p))) := rfl
    rw [hg]; linarith
  have hpCap_m : Measurable pCap := by
    have hxi := d_measurable_xiPairNet_u (R := R) i j
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.linkRegimeParam i j 26 m))
      (fun m => measurable_pi_apply (HyperCoord.linkRegimeParam i j 26 m : HyperCoord H R)) hM_m
    exact (((hxi.const_mul (3 : ℝ)).const_add (-23 / 2 : ℝ)).add (hg.const_mul (4 / 5 : ℝ))).exp
  refine ⟨pCap, hpCap_m, hdp_le, ?_, ?_⟩
  · intro p p' hθ ht
    dsimp only [pCap, M]
    rw [hθ, ht]
  calc (∫⁻ p, ENNReal.ofReal (pCap p) ∂unifiedMeasure)
    = ∫⁻ p, ENNReal.ofReal (1 * Real.exp (-23 / 2
            + 3 * PathSample.xiPairNet (extractHyper p.1) i j))
          * ENNReal.ofReal (Real.exp ((4 / 5) * p.1 (.linkRegimeParam i j 26 (M p))))
          ∂unifiedMeasure := by
        refine lintegral_congr fun p => ?_
        dsimp only [pCap]; rw [one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    _ = (∫⁻ p, ENNReal.ofReal (1 * Real.exp (-23 / 2
            + 3 * PathSample.xiPairNet (extractHyper p.1) i j)) ∂unifiedMeasure)
          * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) ^ 2 / 2)) :=
        lintegral_unified_regimeExp_eq (c := fun m => .linkRegimeParam i j 26 m)
          (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
          (by have := d_measurable_xiPairNet_u (R := R) i j; fun_prop) hM_m
          (fun m θ₁ θ₂ ω hne => Prod.ext
            (by rw [xiPairNet_eq_of_ne (by simp) (by simp) (by simp) hne])
            (linkRegime_eq_of_ne (by simp) (by simp) hne (hrel_noG m θ₁ θ₂ ω hne))) (4 / 5)
    _ ≤ ENNReal.ofReal (1 * 2 * Real.exp (-23 / 2 + (3 : ℝ) ^ 2 / 2))
          * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) ^ 2 / 2)) := by
        gcongr; exact d_lintegral_unified_xiPairNet_le i j zero_le_one
    _ = ENNReal.ofReal fpDropProbCap := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold fpDropProbCap; rw [one_mul, mul_assoc, ← Real.exp_add]

/-- **Full-prior independent drop probability bound** at any measurable random time `rel`
independent of `pktDropU i j q` and `linkRegimeParam i j 26 _`:
`unifiedMeasure {p | ω (.pktDropU i j q) < dropProbAt θ i j (rel p)} ≤ ofReal fpDropProbCap`. -/
theorem unified_dropProb_lt_prob_le (i j : H) (q : ℕ) {rel : UnifiedSpace H R → Time}
    (hrel_m : Measurable rel)
    (hrel_noU : ∀ θ ω₁ ω₂, (∀ d ≠ .pktDropU i j q, ω₁ d = ω₂ d) → rel (θ, ω₁) = rel (θ, ω₂))
    (hrel_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 26 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω)) :
    unifiedMeasure {p : UnifiedSpace H R |
        p.2 (.pktDropU i j q) < PathSample.dropProbAt (extractHyper p.1) i j (rel p)}
      ≤ ENNReal.ofReal fpDropProbCap := by
  obtain ⟨pCap, hpCap_m, hdp_le, he, hb⟩ :=
    unified_dropProb_envelope i j hrel_m hrel_noG
  have hindU : IndepFun pCap (fun p : UnifiedSpace H R => p.2 (.pktDropU i j q)) unifiedMeasure :=
    indepFun_unified_dynCoord (.pktDropU i j q) ⟨0⟩ hpCap_m fun θ ω₁ ω₂ hne => by
      exact he _ _ rfl (hrel_noU θ ω₁ ω₂ hne)
  calc unifiedMeasure {p | p.2 (.pktDropU i j q)
          < PathSample.dropProbAt (extractHyper p.1) i j (rel p)}
      ≤ unifiedMeasure {p | p.2 (.pktDropU i j q) < pCap p} :=
        measure_mono fun p hp => lt_of_lt_of_le hp (hdp_le p)
    _ ≤ ∫⁻ p, ENNReal.ofReal (pCap p) ∂unifiedMeasure :=
        measure_lt_of_indepFun_unitUniform hpCap_m
          ((measurable_pi_apply (DynCoord.pktDropU i j q : DynCoord H R)).comp measurable_snd)
          (hasLaw_unified_dynCoord (.pktDropU i j q)) hindU
    _ ≤ _ := hb

theorem unified_macExhaust_envelope (i j : H) {rel ct : UnifiedSpace H R → Time}
    (hrel_m : Measurable rel)
    (hrel_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 28 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω)) :
    ∃ f : UnifiedSpace H R → ℝ, Measurable f ∧
      (∀ p, PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^ 5 ≤ f p) ∧
      (∀ p p', p.1 = p'.1 → rel p = rel p' → f p = f p') ∧
      (∫⁻ p, ENNReal.ofReal (f p) ∂unifiedMeasure) ≤ ENNReal.ofReal fpMacExhaustCap := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.linkRegime (extractHyper p.1) i j (rel p)
  have hM_m : Measurable M := fp_measurable_linkRegime i j hrel_m
  let pCap : UnifiedSpace H R → ℝ := fun p =>
    (3 / 5 : ℝ) ^ 5 * (256 / 3125) * Real.exp (-16 / 5 + 5 / 6
      + 2 * PathSample.xiPairNet (extractHyper p.1) i j
      + (1 / 2) * p.1 (.linkRegimeParam i j 28 (M p)))
  have hmf_le : ∀ p, PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^ 5
      ≤ pCap p := fun p => by
    unfold PathSample.macFailProb pCap M
    have h0 : ¬ (0 : Time) < 0 := lt_irrefl 0
    simp only [h0, ↓reduceIte, add_zero]
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have ht1 : Real.tanh (PathSample.linkGP (extractHyper p.1) i j 6 (rel p)) ≤ 1 :=
      (abs_le.mp (StreamingWorld.abs_tanh_lt_one _).le).2
    have ht2 : Real.tanh (PathSample.chGP (extractHyper p.1) (ct p)) ≤ 1 :=
      (abs_le.mp (StreamingWorld.abs_tanh_lt_one _).le).2
    have hg : (extractHyper p.1) (.linkRegimeParam i j 28
        (PathSample.linkRegime (extractHyper p.1) i j (rel p)))
      = p.1 (.linkRegimeParam i j 28 (PathSample.linkRegime (extractHyper p.1) i j (rel p))) := rfl
    have hsig_le : sigmoid ((-16 / 5 + 2 * PathSample.xiPairNet (extractHyper p.1) i j
          + (1 / 2) * (extractHyper p.1) (.linkRegimeParam i j 28
              (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
          + (1 / 2) * Real.tanh (PathSample.linkGP (extractHyper p.1) i j 6 (rel p))
          + (1 / 3) * Real.tanh (PathSample.chGP (extractHyper p.1) (ct p)))
        ≤ sigmoid (-16 / 5 + 5 / 6 + 2 * PathSample.xiPairNet (extractHyper p.1) i j
          + (1 / 2) * p.1 (.linkRegimeParam i j 28
              (PathSample.linkRegime (extractHyper p.1) i j (rel p)))) := by
      refine sigmoid_mono ?_; rw [hg]; linarith
    exact (pow_le_pow_left₀ (sigmoid_pos _).le hsig_le 5).trans (sigmoid_pow_five_le_exp _)
  have hpCap_m : Measurable pCap := by
    have hxi := d_measurable_xiPairNet_u (R := R) i j
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.linkRegimeParam i j 28 m))
      (fun m => measurable_pi_apply (HyperCoord.linkRegimeParam i j 28 m : HyperCoord H R)) hM_m
    exact ((((hxi.const_mul (2 : ℝ)).const_add (-16 / 5 + 5 / 6 : ℝ)).add
      (hg.const_mul (1 / 2 : ℝ))).exp).const_mul _
  refine ⟨pCap, hpCap_m, hmf_le, ?_, ?_⟩
  · intro p p' hθ ht
    dsimp only [pCap, M]
    rw [hθ, ht]
  calc (∫⁻ p, ENNReal.ofReal (pCap p) ∂unifiedMeasure)
    = ∫⁻ p, ENNReal.ofReal ((3 / 5 : ℝ) ^ 5 * (256 / 3125) * Real.exp (-16 / 5 + 5 / 6
            + 2 * PathSample.xiPairNet (extractHyper p.1) i j))
          * ENNReal.ofReal (Real.exp ((1 / 2) * p.1 (.linkRegimeParam i j 28 (M p))))
          ∂unifiedMeasure := by
        refine lintegral_congr fun p => ?_
        dsimp only [pCap]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [Real.exp_add (-16 / 5 + 5 / 6 + 2 * PathSample.xiPairNet (extractHyper p.1) i j)]
        ring
    _ = (∫⁻ p, ENNReal.ofReal ((3 / 5 : ℝ) ^ 5 * (256 / 3125) * Real.exp (-16 / 5 + 5 / 6
            + 2 * PathSample.xiPairNet (extractHyper p.1) i j)) ∂unifiedMeasure)
          * ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) ^ 2 / 2)) :=
        lintegral_unified_regimeExp_eq (c := fun m => .linkRegimeParam i j 28 m)
          (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
          (by have := d_measurable_xiPairNet_u (R := R) i j; fun_prop) hM_m
          (fun m θ₁ θ₂ ω hne => Prod.ext
            (by rw [xiPairNet_eq_of_ne (by simp) (by simp) (by simp) hne])
            (linkRegime_eq_of_ne (by simp) (by simp) hne (hrel_noG m θ₁ θ₂ ω hne))) (1 / 2)
    _ ≤ ENNReal.ofReal ((3 / 5 : ℝ) ^ 5 * (256 / 3125) * 2
            * Real.exp (-16 / 5 + 5 / 6 + (2 : ℝ) ^ 2 / 2))
          * ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) ^ 2 / 2)) := by
        gcongr; exact d_lintegral_unified_xiPairNet_le i j (by positivity)
    _ = ENNReal.ofReal fpMacExhaustCap := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold fpMacExhaustCap; rw [mul_assoc, ← Real.exp_add]

/-- **Full-prior storm-free MAC retry-exhaustion probability bound** at any measurable random times
`rel, ct` independent of `pktMacU i j q` and `linkRegimeParam i j 28 _`:
`unifiedMeasure {p | ω (.pktMacU i j q) < macFailProb θ i j (rel p) (ct p) 0 0 ^ 5}` is at most
`ENNReal.ofReal fpMacExhaustCap`. -/
theorem unified_macExhaust_lt_prob_le (i j : H) (q : ℕ) {rel ct : UnifiedSpace H R → Time}
    (hrel_m : Measurable rel)
    (hrel_noU : ∀ θ ω₁ ω₂, (∀ d ≠ .pktMacU i j q, ω₁ d = ω₂ d) → rel (θ, ω₁) = rel (θ, ω₂))
    (hrel_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 28 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω)) :
    unifiedMeasure {p : UnifiedSpace H R |
        p.2 (.pktMacU i j q)
          < PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^ 5}
      ≤ ENNReal.ofReal fpMacExhaustCap := by
  obtain ⟨pCap, hpCap_m, hmf_le, he, hb⟩ :=
    unified_macExhaust_envelope (ct := ct) i j hrel_m hrel_noG
  have hindU : IndepFun pCap (fun p : UnifiedSpace H R => p.2 (.pktMacU i j q)) unifiedMeasure :=
    indepFun_unified_dynCoord (.pktMacU i j q) ⟨0⟩ hpCap_m fun θ ω₁ ω₂ hne => by
      exact he _ _ rfl (hrel_noU θ ω₁ ω₂ hne)
  calc unifiedMeasure {p | p.2 (.pktMacU i j q)
          < PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^ 5}
      ≤ unifiedMeasure {p | p.2 (.pktMacU i j q) < pCap p} :=
        measure_mono fun p hp => lt_of_lt_of_le hp (hmf_le p)
    _ ≤ ∫⁻ p, ENNReal.ofReal (pCap p) ∂unifiedMeasure :=
        measure_lt_of_indepFun_unitUniform hpCap_m
          ((measurable_pi_apply (DynCoord.pktMacU i j q : DynCoord H R)).comp measurable_snd)
          (hasLaw_unified_dynCoord (.pktMacU i j q)) hindU
    _ ≤ _ := hb

/-- **Combined full-prior non-Cox packet loss bound** (`fpDropProbCap + fpMacExhaustCap`). -/
theorem unified_nonCoxLoss_prob_le (i j : H) (q : ℕ) {rel ct : UnifiedSpace H R → Time}
    (hrel_m : Measurable rel)
    (hrel_noDropU : ∀ θ ω₁ ω₂, (∀ d ≠ .pktDropU i j q, ω₁ d = ω₂ d) → rel (θ, ω₁) = rel (θ, ω₂))
    (hrel_noMacU : ∀ θ ω₁ ω₂, (∀ d ≠ .pktMacU i j q, ω₁ d = ω₂ d) → rel (θ, ω₁) = rel (θ, ω₂))
    (hrel_noG26 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 26 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω))
    (hrel_noG28 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 28 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω)) :
    unifiedMeasure {p : UnifiedSpace H R |
        p.2 (.pktDropU i j q) < PathSample.dropProbAt (extractHyper p.1) i j (rel p)
          ∨ p.2 (.pktMacU i j q)
              < PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^ 5}
      ≤ ENNReal.ofReal (fpDropProbCap + fpMacExhaustCap) := by
  have hunion : {p : UnifiedSpace H R |
        p.2 (.pktDropU i j q) < PathSample.dropProbAt (extractHyper p.1) i j (rel p)
          ∨ p.2 (.pktMacU i j q)
              < PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^ 5}
      = {p | p.2 (.pktDropU i j q) < PathSample.dropProbAt (extractHyper p.1) i j (rel p)}
        ∪ {p | p.2 (.pktMacU i j q)
              < PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^ 5} := rfl
  rw [hunion, ENNReal.ofReal_add fpDropProbCap_nonneg fpMacExhaustCap_nonneg]
  exact (measure_union_le _ _).trans (add_le_add
    (unified_dropProb_lt_prob_le i j q hrel_m hrel_noDropU hrel_noG26)
    (unified_macExhaust_lt_prob_le i j q hrel_m hrel_noMacU hrel_noG28))

end NonCoxLoss

/-! ## Section 3: All 10 storm-free non-Cox forward delay envelopes & Markov tail -/

section NonCoxForwardDelay

/-- Measurable upper envelope for a nonnegative real random variable on `UnifiedSpace H R`. -/
private def HasDelayEnvelope (f : UnifiedSpace H R → ℝ) (C : ℝ) : Prop :=
  ∃ E : UnifiedSpace H R → ℝ≥0∞, Measurable E ∧ (∀ p, ENNReal.ofReal (f p) ≤ E p)
    ∧ ∫⁻ p, E p ∂unifiedMeasure ≤ ENNReal.ofReal C

private theorem HasDelayEnvelope.add {f g : UnifiedSpace H R → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : HasDelayEnvelope f C₁) (hg : HasDelayEnvelope g C₂) :
    HasDelayEnvelope (fun p => f p + g p) (C₁ + C₂) := by
  rcases hf with ⟨E₁, hE₁_m, hE₁_le, hE₁_int⟩
  rcases hg with ⟨E₂, hE₂_m, hE₂_le, hE₂_int⟩
  refine ⟨fun p => E₁ p + E₂ p, hE₁_m.add hE₂_m, fun p =>
    ENNReal.ofReal_add_le.trans (add_le_add (hE₁_le p) (hE₂_le p)), ?_⟩
  rw [lintegral_add_left hE₁_m, ENNReal.ofReal_add hC₁ hC₂]
  exact add_le_add hE₁_int hE₂_int

/-- **(1) `baseSplit * baseRtt`** envelope for distinct hosts `i ≠ j`. -/
private theorem env_baseSplit_mul_baseRtt [DecidableEq H] {i j : H} (hne : i ≠ j) :
    HasDelayEnvelope (fun p : UnifiedSpace H R =>
        PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j
          * PathSample.baseRtt (extractHyper p.1) i j)
      ((1 / 1000) * Real.exp
          ((7 / 5 : ℝ) ^ 2 / 2 + (49 / 100 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
  let z := pairOf i j hne
  have hm_prod : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal
      (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j
        * PathSample.baseRtt (extractHyper p.1) i j) := by
    have hbr : Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
      unfold PathSample.baseRtt PathSample.logNorm; simp_rw [dite_eq_right hne]
      have := d_measurable_xiPairNet (R := R) i j
      have h1 : Measurable fun θ : HyperSpace H R => θ (.xiPairRoute z) :=
        measurable_pi_apply (HyperCoord.xiPairRoute z : HyperCoord H R)
      have h2 : Measurable fun θ : HyperSpace H R => θ (.pairBaseRttG z) :=
        measurable_pi_apply (HyperCoord.pairBaseRttG z : HyperCoord H R)
      change Measurable fun θ : HyperSpace H R => Real.exp (Real.log (1 / 1000)
        + (7 / 5) * (PathSample.xiPairNet (extractHyper θ) i j + (7 / 20) * θ (.xiPairRoute z))
        + (7 / 20) * θ (.pairBaseRttG z))
      fun_prop
    have hsp : Measurable fun θ : HyperSpace H R =>
        PathSample.splitSpread (extractHyper θ) i j := by
      unfold PathSample.splitSpread; simp_rw [dite_eq_right hne]
      have hxi := d_measurable_xiPairNet (R := R) i j
      have h1 : Measurable fun θ : HyperSpace H R => θ (.xiPairRoute z) :=
        measurable_pi_apply (HyperCoord.xiPairRoute z : HyperCoord H R)
      have h2 : Measurable fun θ : HyperSpace H R => θ (.pairSplitSpreadG z) :=
        measurable_pi_apply (HyperCoord.pairSplitSpreadG z : HyperCoord H R)
      change Measurable fun θ : HyperSpace H R => (9 / 10) * sigmoid (-6 / 5
        + (7 / 5) * (PathSample.xiPairNet (extractHyper θ) i j + (2 / 5) * θ (.xiPairRoute z))
        + (3 / 10) * θ (.pairSplitSpreadG z))
      exact measurable_const.mul (measurable_sigmoid.comp (by fun_prop))
    have hbs : Measurable fun p : UnifiedSpace H R =>
        PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j := by
      unfold PathSample.baseSplit; simp_rw [dite_eq_right hne]
      have hg : Measurable fun p : UnifiedSpace H R => p.2 (.pairSplitG z) :=
        (measurable_pi_apply (DynCoord.pairSplitG z : DynCoord H R)).comp measurable_snd
      by_cases hor : (Unisono.Spec.GenerativeWorld.refOrientation H (pairOf i j hne)).1 = (i, j)
      · simp_rw [ite_eq_left hor]
        exact measurable_sigmoid.comp ((hsp.comp measurable_fst).mul hg)
      · simp_rw [ite_eq_right hor]
        exact measurable_sigmoid.comp ((hsp.comp measurable_fst).mul hg).neg
    exact ENNReal.measurable_ofReal.comp (hbs.mul (hbr.comp measurable_fst))
  refine ⟨_, hm_prod, fun _ => le_rfl, ?_⟩
  have hsplit_int : ∀ θ : HyperSpace H R,
      ∫⁻ ω : DynSpace H R, ENNReal.ofReal
          (PathSample.baseSplit (extractHyper θ) (extractDyn ω) i j) ∂dynMeasure
        = ENNReal.ofReal (1 / 2) := fun θ => by
    let sp := PathSample.splitSpread (extractHyper θ) i j
    let a : ℝ := if (Unisono.Spec.GenerativeWorld.refOrientation H z).1 = (i, j) then sp else -sp
    have heq : ∀ ω : DynSpace H R,
        PathSample.baseSplit (extractHyper θ) (extractDyn ω) i j
          = sigmoid (a * ω (.pairSplitG z)) := fun ω => by
      unfold PathSample.baseSplit; rw [dite_eq_right hne]; dsimp only [a, sp, z]
      by_cases hor : (Unisono.Spec.GenerativeWorld.refOrientation H (pairOf i j hne)).1 = (i, j)
      · rw [ite_eq_left hor, ite_eq_left hor]; rfl
      · rw [ite_eq_right hor, ite_eq_right hor, neg_mul]; rfl
    simp_rw [heq]
    have hlaw : HasLaw (fun ω : DynSpace H R => ω (.pairSplitG z)) (gaussianReal 0 1) dynMeasure :=
      hasLaw_dynCoord_fp (.pairSplitG z)
    rw [← lintegral_map (f := fun g : ℝ => ENNReal.ofReal (sigmoid (a * g)))
      (ENNReal.measurable_ofReal.comp
        (continuous_sigmoid.measurable.comp (measurable_const.mul measurable_id)))
      (measurable_pi_apply (DynCoord.pairSplitG z : DynCoord H R)), hlaw.map_eq]
    exact lintegral_ofReal_sigmoid_mul_gaussian a
  have hstep1 : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j
          * PathSample.baseRtt (extractHyper p.1) i j) ∂unifiedMeasure
      = ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((1 / 2) * PathSample.baseRtt (extractHyper θ) i j)
          ∂hyperMeasure := by
    unfold unifiedMeasure
    rw [lintegral_prod _ hm_prod.aemeasurable]
    refine lintegral_congr fun θ => ?_
    have hsplit_m : Measurable fun ω : DynSpace H R =>
        ENNReal.ofReal (PathSample.baseSplit (extractHyper θ) (extractDyn ω) i j) := by
      unfold PathSample.baseSplit; simp_rw [dite_eq_right hne]
      have hg : Measurable fun ω : DynSpace H R => ω (.pairSplitG z) :=
        measurable_pi_apply (DynCoord.pairSplitG z : DynCoord H R)
      by_cases hor : (Unisono.Spec.GenerativeWorld.refOrientation H (pairOf i j hne)).1 = (i, j)
      · simp_rw [ite_eq_left hor]
        exact ENNReal.measurable_ofReal.comp (measurable_sigmoid.comp (measurable_const.mul hg))
      · simp_rw [ite_eq_right hor]
        exact ENNReal.measurable_ofReal.comp
          (measurable_sigmoid.comp (measurable_const.mul hg).neg)
    have hrew : ∀ ω, ENNReal.ofReal (PathSample.baseSplit (extractHyper θ) (extractDyn ω) i j
          * PathSample.baseRtt (extractHyper θ) i j)
        = ENNReal.ofReal (PathSample.baseRtt (extractHyper θ) i j)
          * ENNReal.ofReal (PathSample.baseSplit (extractHyper θ) (extractDyn ω) i j) := fun ω => by
      rw [mul_comm, ENNReal.ofReal_mul (PathSample.baseRtt_pos _ _ _).le]
    simp_rw [hrew]
    rw [lintegral_const_mul _ hsplit_m, hsplit_int θ,
      ← ENNReal.ofReal_mul (PathSample.baseRtt_pos _ _ _).le, mul_comm]
  rw [hstep1]
  have hbr_eq : ∀ θ : HyperSpace H R,
      (1 / 2) * PathSample.baseRtt (extractHyper θ) i j
        = (1 / 2000) * Real.exp (0 + (7 / 5) * PathSample.xiPairNet (extractHyper θ) i j
            + (49 / 100) * θ (.xiPairRoute z) + (7 / 20) * θ (.pairBaseRttG z)) := fun θ => by
    unfold PathSample.baseRtt PathSample.logNorm; rw [dite_eq_right hne]; dsimp only [z]
    change (1 / 2) * Real.exp (Real.log (1 / 1000) + (7 / 5)
        * (PathSample.xiPairNet (extractHyper θ) i j + (7 / 20) * θ (.xiPairRoute z))
        + (7 / 20) * θ (.pairBaseRttG z)) = _
    rw [show Real.log (1 / 1000) + (7 / 5)
          * (PathSample.xiPairNet (extractHyper θ) i j + (7 / 20) * θ (.xiPairRoute z))
          + (7 / 20) * θ (.pairBaseRttG z)
        = Real.log (1 / 1000) + (0 + (7 / 5) * PathSample.xiPairNet (extractHyper θ) i j
          + (49 / 100) * θ (.xiPairRoute z) + (7 / 20) * θ (.pairBaseRttG z)) by ring,
      Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
    ring
  simp_rw [hbr_eq]
  have hind1 : IndepFun (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
      (fun θ : HyperSpace H R => θ (.xiPairRoute z)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j})
      (T := {.xiPairRoute z}) (by rw [Set.disjoint_singleton_right]; simp)
      (f' := fun u => max
        ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
          + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
        ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
          + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr rfl)⟩))
      (g' := fun v => v ⟨.xiPairRoute z, rfl⟩)
      (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
  have hind2 : IndepFun
      (fun θ : HyperSpace H R => (PathSample.xiPairNet (extractHyper θ) i j, θ (.xiPairRoute z)))
      (fun θ : HyperSpace H R => θ (.pairBaseRttG z)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .xiPairRoute z})
      (T := {.pairBaseRttG z}) (by rw [Set.disjoint_singleton_right]; simp)
      (f' := fun u => (max
        ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
          + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
        ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
          + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩),
        u ⟨.xiPairRoute z, Or.inr (Or.inr (Or.inr rfl))⟩))
      (g' := fun v => v ⟨.pairBaseRttG z, rfl⟩)
      (fun _ => rfl) (fun _ => rfl)
      ((by fun_prop : Measurable _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)
  have hb := d_lintegral_const_exp_add2 (d_measurable_xiPairNet i j)
    (measurable_pi_apply (HyperCoord.xiPairRoute z : HyperCoord H R))
    (measurable_pi_apply (HyperCoord.pairBaseRttG z : HyperCoord H R)) hind1 hind2
    (hasLaw_hyperCoord_fp (.xiPairRoute z)) (hasLaw_hyperCoord_fp (.pairBaseRttG z))
    (c := 1 / 2000) (μ := 0) (a := 7 / 5) (b₁ := 49 / 100) (b₂ := 7 / 20)
    (M_X := 2 * Real.exp ((7 / 5 : ℝ) ^ 2 / 2)) (by norm_num) (by positivity)
    (lintegral_exp_xiPairNet_le i j (7 / 5))
  refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [show (1 / 2000 : ℝ) * (2 * Real.exp ((7 / 5 : ℝ) ^ 2 / 2))
      * Real.exp (0 + (49 / 100 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
    = (1 / 1000) * (Real.exp ((7 / 5 : ℝ) ^ 2 / 2)
      * Real.exp ((49 / 100 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) by rw [zero_add]; ring,
    ← Real.exp_add]
  congr 2; ring

/-- **(2) `txNicBase i + rxNicBase j`** envelope. -/
private theorem env_txNicBase_add_rxNicBase (i j : H) :
    HasDelayEnvelope (fun p : UnifiedSpace H R =>
        PathSample.txNicBase (extractHyper p.1) (extractDyn p.2) i
          + PathSample.rxNicBase (extractHyper p.1) (extractDyn p.2) j)
      ((1 / 40000) * Real.exp ((1 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) := by
  have hm_one : ∀ (h : H) (sgn : ℝ), Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((1 / 2) * PathSample.hostNicScale (extractHyper p.1) h
        * sigmoid (sgn * p.2 (.hostNicSplitG h))) := fun h sgn => by
    unfold PathSample.hostNicScale PathSample.logNorm
    have hxi := d_measurable_xiNet_u (R := R) h
    have h1 : Measurable fun p : UnifiedSpace H R => p.1 (.hostNicScaleG h) :=
      (measurable_pi_apply (HyperCoord.hostNicScaleG h : HyperCoord H R)).comp measurable_fst
    have h2 : Measurable fun p : UnifiedSpace H R => p.2 (.hostNicSplitG h) :=
      (measurable_pi_apply (DynCoord.hostNicSplitG h : DynCoord H R)).comp measurable_snd
    change Measurable fun p : UnifiedSpace H R => ENNReal.ofReal ((1 / 2)
      * Real.exp (Real.log (1 / 20000) + (1 / 2) * PathSample.xiNet (extractHyper p.1) h
          + (2 / 5) * p.1 (.hostNicScaleG h)) * sigmoid (sgn * p.2 (.hostNicSplitG h)))
    exact ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable _).mul
      (measurable_sigmoid.comp (by fun_prop)))
  have hone : ∀ (h : H) (sgn : ℝ),
      ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
          ((1 / 2) * PathSample.hostNicScale (extractHyper p.1) h
          * sigmoid (sgn * p.2 (.hostNicSplitG h))) ∂unifiedMeasure
        = ENNReal.ofReal ((1 / 80000)
            * Real.exp ((1 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) := fun h sgn => by
    have hm_sc : Measurable fun θ : HyperSpace H R =>
        (1 / 2) * PathSample.hostNicScale (extractHyper θ) h := by
      unfold PathSample.hostNicScale PathSample.logNorm
      have := d_measurable_xiNet (R := R) h
      have h2 : Measurable fun θ : HyperSpace H R => θ (.hostNicScaleG h) :=
        measurable_pi_apply (HyperCoord.hostNicScaleG h : HyperCoord H R)
      change Measurable fun θ : HyperSpace H R => (1 / 2) * Real.exp (Real.log (1 / 20000)
        + (1 / 2) * PathSample.xiNet (extractHyper θ) h + (2 / 5) * θ (.hostNicScaleG h))
      fun_prop
    have hm_sig : Measurable fun ω : DynSpace H R =>
        ENNReal.ofReal (sigmoid (sgn * ω (.hostNicSplitG h))) :=
      ENNReal.measurable_ofReal.comp (measurable_sigmoid.comp (measurable_const.mul
        (measurable_pi_apply (DynCoord.hostNicSplitG h : DynCoord H R))))
    have hrew : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal ((1 / 2) * PathSample.hostNicScale (extractHyper p.1) h
            * sigmoid (sgn * p.2 (.hostNicSplitG h)))
          = ENNReal.ofReal ((1 / 2) * PathSample.hostNicScale (extractHyper p.1) h)
            * ENNReal.ofReal (sigmoid (sgn * p.2 (.hostNicSplitG h))) := fun p =>
      ENNReal.ofReal_mul (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le)
    simp_rw [hrew]
    unfold unifiedMeasure
    rw [lintegral_prod_mul (f := fun θ : HyperSpace H R =>
          ENNReal.ofReal ((1 / 2) * PathSample.hostNicScale (extractHyper θ) h))
        (g := fun ω : DynSpace H R => ENNReal.ofReal (sigmoid (sgn * ω (.hostNicSplitG h))))
        (ENNReal.measurable_ofReal.comp hm_sc).aemeasurable hm_sig.aemeasurable]
    have hsig_eq : ∫⁻ ω : DynSpace H R, ENNReal.ofReal (sigmoid (sgn * ω (.hostNicSplitG h)))
        ∂dynMeasure = ENNReal.ofReal (1 / 2) := by
      have hlaw : HasLaw (fun ω : DynSpace H R => ω (.hostNicSplitG h))
          (gaussianReal 0 1) dynMeasure := hasLaw_dynCoord_fp (.hostNicSplitG h)
      rw [← lintegral_map (f := fun g : ℝ => ENNReal.ofReal (sigmoid (sgn * g)))
        (ENNReal.measurable_ofReal.comp (continuous_sigmoid.measurable.comp
          (measurable_const.mul measurable_id)))
        (measurable_pi_apply (DynCoord.hostNicSplitG h : DynCoord H R)), hlaw.map_eq]
      exact lintegral_ofReal_sigmoid_mul_gaussian sgn
    rw [hsig_eq]
    have hsc_eq : ∀ θ : HyperSpace H R, (1 / 2) * PathSample.hostNicScale (extractHyper θ) h
        = (1 / 40000) * Real.exp (0 + (1 / 2) * PathSample.xiNet (extractHyper θ) h
            + (2 / 5) * θ (.hostNicScaleG h)) := fun θ => by
      unfold PathSample.hostNicScale PathSample.logNorm
      change (1 / 2) * Real.exp (Real.log (1 / 20000) + (1 / 2)
          * PathSample.xiNet (extractHyper θ) h + (2 / 5) * θ (.hostNicScaleG h)) = _
      rw [show Real.log (1 / 20000) + (1 / 2) * PathSample.xiNet (extractHyper θ) h
            + (2 / 5) * θ (.hostNicScaleG h)
          = Real.log (1 / 20000) + (0 + (1 / 2) * PathSample.xiNet (extractHyper θ) h
            + (2 / 5) * θ (.hostNicScaleG h)) by ring, Real.exp_add (Real.log _),
        Real.exp_log (by norm_num)]
      ring
    simp_rw [hsc_eq]
    have hind : IndepFun (fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h)
        (fun θ : HyperSpace H R => θ (.hostNicScaleG h)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet h}) (T := {.hostNicScaleG h})
        (by rw [Set.disjoint_singleton_right]; simp)
        (f' := fun u => (4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
          + (3 / 5) * u ⟨.xiHostNet h, Or.inr rfl⟩)
        (g' := fun v => v ⟨.hostNicScaleG h, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
    have hm1 : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal ((1 / 40000)
          * Real.exp (0 + (1 / 2) * PathSample.xiNet (extractHyper θ) h)) := by
      have := d_measurable_xiNet (R := R) h; fun_prop
    have hm2 : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostNicScaleG h))) := by fun_prop
    have hsep : ∀ θ : HyperSpace H R, ENNReal.ofReal ((1 / 40000) * Real.exp (0
          + (1 / 2) * PathSample.xiNet (extractHyper θ) h + (2 / 5) * θ (.hostNicScaleG h)))
        = ENNReal.ofReal ((1 / 40000)
            * Real.exp (0 + (1 / 2) * PathSample.xiNet (extractHyper θ) h))
          * ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostNicScaleG h))) := fun θ => by
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    simp_rw [hsep]
    rw [lintegral_mul_of_indepFun hm1 hm2
      (hind.comp
        (by fun_prop : Measurable fun x : ℝ =>
          ENNReal.ofReal ((1 / 40000) * Real.exp (0 + (1 / 2) * x)))
        (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp ((2 / 5) * z)))),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.hostNicScaleG h)) (2 / 5)]
    have hxi_int : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((1 / 40000)
          * Real.exp (0 + (1 / 2) * PathSample.xiNet (extractHyper θ) h)) ∂hyperMeasure
        = ENNReal.ofReal ((1 / 40000) * Real.exp ((1 / 2 : ℝ) ^ 2 / 2)) := by
      have h0 : ∀ θ : HyperSpace H R, ENNReal.ofReal ((1 / 40000)
            * Real.exp (0 + (1 / 2) * PathSample.xiNet (extractHyper θ) h))
          = ENNReal.ofReal (1 / 40000)
            * ENNReal.ofReal (Real.exp ((1 / 2) * PathSample.xiNet (extractHyper θ) h)) :=
        fun θ => by rw [zero_add, ENNReal.ofReal_mul (by norm_num)]
      simp_rw [h0]
      rw [lintegral_const_mul _ (by have := d_measurable_xiNet (R := R) h; fun_prop),
        lintegral_exp_xiNet, ← ENNReal.ofReal_mul (by norm_num)]
    rw [hxi_int, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.exp_add]; ring
  refine ⟨fun p => ENNReal.ofReal ((1 / 2) * PathSample.hostNicScale (extractHyper p.1) i
      * sigmoid ((1 / 2) * p.2 (.hostNicSplitG i)))
    + ENNReal.ofReal ((1 / 2) * PathSample.hostNicScale (extractHyper p.1) j
      * sigmoid ((-(1 / 2)) * p.2 (.hostNicSplitG j))),
    (hm_one i (1 / 2)).add (hm_one j (-(1 / 2))), fun p => ?_, ?_⟩
  · dsimp only
    have hr : PathSample.rxNicBase (extractHyper p.1) (extractDyn p.2) j
        = (1 / 2) * PathSample.hostNicScale (extractHyper p.1) j
          * sigmoid ((-(1 / 2)) * p.2 (.hostNicSplitG j)) := by
      unfold PathSample.rxNicBase; rfl
    rw [hr]; exact ENNReal.ofReal_add_le
  · rw [lintegral_add_left (hm_one i (1 / 2)), hone i (1 / 2), hone j (-(1 / 2)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- **(3) `beaconWait`** envelope. -/
private theorem env_beaconWait (i j : H) {hol : UnifiedSpace H R → Time} (hhol_m : Measurable hol)
    (hhol_noAmp : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkBeaconAmpParam i j m, θ₁ c = θ₂ c) →
      hol (θ₁, ω) = hol (θ₂, ω)) :
    HasDelayEnvelope (fun p : UnifiedSpace H R =>
        PathSample.beaconWait (extractHyper p.1) (extractDyn p.2) i j (hol p))
      ((9 / 100) * Real.exp
          (-6 + (2 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 2 / 2)) := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.linkRegime (extractHyper p.1) i j (hol p)
  have hM_m : Measurable M := fp_measurable_linkRegime i j hhol_m
  let E : UnifiedSpace H R → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((9 / 200) * Real.exp (-6 + 2 * PathSample.xiPairNet (extractHyper p.1) i j)
      * Real.exp ((1 / 5) * p.1 (.linkBeaconPerG i j)))
    * ENNReal.ofReal (Real.exp ((1 / 5) * p.1 (.linkBeaconAmpParam i j (M p))))
  have hE_m : Measurable E := by
    have hxi := d_measurable_xiPairNet_u (R := R) i j
    have h2 : Measurable fun p : UnifiedSpace H R => p.1 (.linkBeaconPerG i j) :=
      (measurable_pi_apply (HyperCoord.linkBeaconPerG i j : HyperCoord H R)).comp measurable_fst
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.linkBeaconAmpParam i j m))
      (fun m => measurable_pi_apply (HyperCoord.linkBeaconAmpParam i j m : HyperCoord H R)) hM_m
    have hA : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal
        ((9 / 200) * Real.exp (-6 + 2 * PathSample.xiPairNet (extractHyper p.1) i j)
          * Real.exp ((1 / 5) * p.1 (.linkBeaconPerG i j))) :=
      ENNReal.measurable_ofReal.comp
        (((((hxi.const_mul (2 : ℝ)).const_add (-6 : ℝ)).exp).const_mul (9 / 200 : ℝ)).mul
          ((h2.const_mul (1 / 5 : ℝ)).exp))
    exact hA.mul (ENNReal.measurable_ofReal.comp ((hg.const_mul (1 / 5 : ℝ)).exp))
  refine ⟨E, hE_m, fun p => ?_, ?_⟩
  · unfold E; rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.beaconWait PathSample.beaconAmp PathSample.beaconPeriod PathSample.logNorm
    have hfr : 1 - Int.fract (hol p / Real.exp (Real.log (1 / 10)
        + (1 / 5) * (extractHyper p.1) (.linkBeaconPerG i j))
        + (extractDyn p.2) (.linkBeaconPhaseU i j)) ≤ 1 := by
      linarith [Int.fract_nonneg (hol p / Real.exp (Real.log (1 / 10)
        + (1 / 5) * (extractHyper p.1) (.linkBeaconPerG i j))
        + (extractDyn p.2) (.linkBeaconPhaseU i j))]
    have hfac : 0 ≤ (9 / 10 : ℝ) * sigmoid (-12 + 4 * PathSample.xiPairNet (extractHyper p.1) i j
        + (2 / 5) * (extractHyper p.1) (.linkBeaconAmpParam i j
            (PathSample.linkRegime (extractHyper p.1) i j (hol p))))
        * Real.exp (Real.log (1 / 10) + (1 / 5) * (extractHyper p.1) (.linkBeaconPerG i j)) :=
      mul_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le) (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left hfr hfac
    rw [mul_one] at h1; refine h1.trans ?_
    have hsig : sigmoid (-12 + 4 * PathSample.xiPairNet (extractHyper p.1) i j
          + (2 / 5) * p.1 (.linkBeaconAmpParam i j (M p)))
        ≤ (1 / 2) * Real.exp (-6 + 2 * PathSample.xiPairNet (extractHyper p.1) i j
          + (1 / 5) * p.1 (.linkBeaconAmpParam i j (M p))) := by
      refine (sigmoid_le_half_exp_half _).trans_eq ?_; congr 2; ring
    have hper : Real.exp (Real.log (1 / 10) + (1 / 5) * p.1 (.linkBeaconPerG i j))
        = (1 / 10) * Real.exp ((1 / 5) * p.1 (.linkBeaconPerG i j)) := by
      rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
    change (9 / 10) * sigmoid (-12 + 4 * PathSample.xiPairNet (extractHyper p.1) i j
          + (2 / 5) * p.1 (.linkBeaconAmpParam i j (M p)))
        * Real.exp (Real.log (1 / 10) + (1 / 5) * p.1 (.linkBeaconPerG i j)) ≤ _
    rw [hper]
    calc _ ≤ (9 / 10) * ((1 / 2) * Real.exp (-6 + 2 * PathSample.xiPairNet (extractHyper p.1) i j
            + (1 / 5) * p.1 (.linkBeaconAmpParam i j (M p))))
          * ((1 / 10) * Real.exp ((1 / 5) * p.1 (.linkBeaconPerG i j))) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring
  · dsimp only [E]
    rw [lintegral_unified_regimeExp_eq (c := fun m => .linkBeaconAmpParam i j m)
      (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (by have := d_measurable_xiPairNet_u (R := R) i j
          have : Measurable fun p : UnifiedSpace H R => p.1 (.linkBeaconPerG i j) :=
            (measurable_pi_apply (HyperCoord.linkBeaconPerG i j : HyperCoord H R)).comp
              measurable_fst
          fun_prop) hM_m
      (fun m θ₁ θ₂ ω hne => Prod.ext
        (by dsimp only; rw [xiPairNet_eq_of_ne (by simp) (by simp) (by simp) hne,
          hne (.linkBeaconPerG i j) (by simp)])
        (linkRegime_eq_of_ne (by simp) (by simp) hne (hhol_noAmp m θ₁ θ₂ ω hne))) (1 / 5)]
    calc _ ≤ ENNReal.ofReal ((9 / 100) * Real.exp (-6 + (2 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 2 / 2))
            * ENNReal.ofReal (Real.exp ((1 / 5 : ℝ) ^ 2 / 2)) := by
          gcongr
          rw [lintegral_unified_fst (f := fun θ : HyperSpace H R => ENNReal.ofReal ((9 / 200)
              * Real.exp (-6 + 2 * PathSample.xiPairNet (extractHyper θ) i j)
              * Real.exp ((1 / 5) * θ (.linkBeaconPerG i j)))) (by
            have := d_measurable_xiPairNet (R := R) i j
            have : Measurable fun θ : HyperSpace H R => θ (.linkBeaconPerG i j) :=
              measurable_pi_apply (HyperCoord.linkBeaconPerG i j : HyperCoord H R)
            fun_prop)]
          have hrew : ∀ θ : HyperSpace H R,
              (9 / 200) * Real.exp (-6 + 2 * PathSample.xiPairNet (extractHyper θ) i j)
                * Real.exp ((1 / 5) * θ (.linkBeaconPerG i j))
              = (9 / 200) * Real.exp (-6 + 2 * PathSample.xiPairNet (extractHyper θ) i j
                  + (1 / 5) * θ (.linkBeaconPerG i j)) := fun θ => by
            rw [mul_assoc, ← Real.exp_add]
          simp_rw [hrew]
          have hind : IndepFun (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
              (fun θ : HyperSpace H R => θ (.linkBeaconPerG i j)) hyperMeasure :=
            indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j})
              (T := {.linkBeaconPerG i j}) (by rw [Set.disjoint_singleton_right]; simp)
              (f' := fun u => max
                ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
                  + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
                ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
                  + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr rfl)⟩))
              (g' := fun v => v ⟨.linkBeaconPerG i j, rfl⟩)
              (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
          have hb := d_lintegral_const_exp_add (d_measurable_xiPairNet i j)
            (measurable_pi_apply (HyperCoord.linkBeaconPerG i j : HyperCoord H R)) hind
            (hasLaw_hyperCoord_fp (.linkBeaconPerG i j)) (c := 9 / 200) (μ := -6) (a := 2)
            (b := 1 / 5) (M_X := 2 * Real.exp ((2 : ℝ) ^ 2 / 2)) (by norm_num) (by positivity)
            (lintegral_exp_xiPairNet_le i j 2)
          refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
          rw [show (9 / 200 : ℝ) * (2 * Real.exp ((2 : ℝ) ^ 2 / 2))
              * Real.exp (-6 + (1 / 5 : ℝ) ^ 2 / 2)
            = (9 / 100) * (Real.exp ((2 : ℝ) ^ 2 / 2) * Real.exp (-6 + (1 / 5 : ℝ) ^ 2 / 2))
              by ring, ← Real.exp_add]; congr 2; ring
      _ = ENNReal.ofReal ((9 / 100) * Real.exp
            (-6 + (2 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_assoc, ← Real.exp_add]

/-- **(4) `dynBaseDelay`** envelope for `i ≠ j`. -/
private theorem env_dynBaseDelay [DecidableEq H] {i j : H} (hne : i ≠ j)
    {rel ct : UnifiedSpace H R → Time} (hrel_m : Measurable rel)
    (hK_m : Measurable fun p : UnifiedSpace H R =>
      ⌊(extractDyn p.2) (.routeJumpCount i j)
        (cumIntensity ((extractHyper p.1) (.swLinkCells i j))
          (PathSample.linkSwRate (extractHyper p.1) i j)
          (PathSample.routeJumpRate (extractHyper p.1) i j) (rel p))⌋)
    (hrel_noG : ∀ idx : Fin 30, idx = 15 ∨ idx = 16 ∨ idx = 18 →
      ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j idx m, θ₁ c = θ₂ c) →
        rel (θ₁, ω) = rel (θ₂, ω))
    (hrel_noExp : ∀ k θ ω₁ ω₂, (∀ d ≠ .routeJumpExp i j k, ω₁ d = ω₂ d) →
      rel (θ, ω₁) = rel (θ, ω₂)) :
    HasDelayEnvelope (fun p : UnifiedSpace H R =>
        PathSample.dynBaseDelay (extractHyper p.1) (extractDyn p.2) i j (rel p) (ct p))
      ((4 / 100000) * 2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
        + (2 / 100000) * 2
            * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (12 / 25 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
        + (4 / 100000) * 2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.linkRegime (extractHyper p.1) i j (rel p)
  have hM_m : Measurable M := fp_measurable_linkRegime i j hrel_m
  let K : UnifiedSpace H R → ℤ := fun p =>
    ⌊(extractDyn p.2) (.routeJumpCount i j)
      (cumIntensity ((extractHyper p.1) (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper p.1) i j)
        (PathSample.routeJumpRate (extractHyper p.1) i j) (rel p))⌋
  let z := pairOf i j hne
  let A₁ : UnifiedSpace H R → ℝ := fun p =>
    (4 / 100000) * Real.exp (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
      + (7 / 20) * p.1 (.linkRegimeParam i j 15 (M p)))
  let A₂ : UnifiedSpace H R → ℝ := fun p =>
    (2 / 100000) * Real.exp (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
      + (12 / 25) * p.1 (.xiPairRoute z) + (7 / 20) * p.1 (.linkRegimeParam i j 16 (M p)))
  let A₃ : UnifiedSpace H R → ℝ := fun p =>
    (4 / 100000) * Real.exp (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
      + (7 / 20) * p.1 (.linkRegimeParam i j 18 (M p)))
  have hreg_m : ∀ idx : Fin 30, Measurable fun p : UnifiedSpace H R =>
      p.1 (.linkRegimeParam i j idx (M p)) := fun idx =>
    measurable_hyperRegimeEval (Z := fun m θ => θ (.linkRegimeParam i j idx m))
      (fun m => measurable_pi_apply (HyperCoord.linkRegimeParam i j idx m : HyperCoord H R)) hM_m
  have hA₁_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A₁ p) :=
    ENNReal.measurable_ofReal.comp
      (((((d_measurable_xiPairNet_u (R := R) i j).const_mul (8 / 5 : ℝ)).const_add (0 : ℝ)).add
        ((hreg_m 15).const_mul (7 / 20 : ℝ))).exp.const_mul (4 / 100000 : ℝ))
  have hA₂_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A₂ p) := by
    have hrt : Measurable fun p : UnifiedSpace H R => p.1 (.xiPairRoute z) :=
      (measurable_pi_apply (HyperCoord.xiPairRoute z : HyperCoord H R)).comp measurable_fst
    exact ENNReal.measurable_ofReal.comp
      ((((((d_measurable_xiPairNet_u (R := R) i j).const_mul (8 / 5 : ℝ)).const_add (0 : ℝ)).add
        (hrt.const_mul (12 / 25 : ℝ))).add
          ((hreg_m 16).const_mul (7 / 20 : ℝ))).exp.const_mul (2 / 100000 : ℝ))
  have hA₃_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A₃ p) :=
    ENNReal.measurable_ofReal.comp
      (((((d_measurable_xiPairNet_u (R := R) i j).const_mul (8 / 5 : ℝ)).const_add (0 : ℝ)).add
        ((hreg_m 18).const_mul (7 / 20 : ℝ))).exp.const_mul (4 / 100000 : ℝ))
  have hExp_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (max 0 (p.2 (.routeJumpExp i j (K p)))) := by
    have := measurable_dynRegimeEval (Z := fun k ω => ω (.routeJumpExp i j k))
      (fun k => measurable_pi_apply (DynCoord.routeJumpExp i j k : DynCoord H R)) hK_m
    fun_prop
  refine ⟨fun p => ENNReal.ofReal (A₁ p) + ENNReal.ofReal (A₂ p)
      + ENNReal.ofReal (A₃ p) * ENNReal.ofReal (max 0 (p.2 (.routeJumpExp i j (K p)))),
    (hA₁_m.add hA₂_m).add (hA₃_m.mul hExp_m), fun p => ?_, ?_⟩
  · dsimp only
    rw [← ENNReal.ofReal_mul (by dsimp only [A₃]; positivity),
      ← ENNReal.ofReal_add (by dsimp only [A₁]; positivity) (by dsimp only [A₂]; positivity),
      ← ENNReal.ofReal_add (by dsimp only [A₁, A₂]; positivity)
        (mul_nonneg (by dsimp only [A₃]; positivity) (le_max_left _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.dynBaseDelay PathSample.logNorm PathSample.xiPair A₁ A₂ A₃ M K
    rw [dite_eq_right hne]
    have h1 : Real.exp (Real.log (4 / 100000)
          + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (7 / 20) * p.1 (.linkRegimeParam i j 15
              (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
        = (4 / 100000) * Real.exp (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (7 / 20) * p.1 (.linkRegimeParam i j 15
              (PathSample.linkRegime (extractHyper p.1) i j (rel p)))) := by
      rw [zero_add, add_assoc, Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
    have h2 : Real.exp (Real.log (2 / 100000)
          + (8 / 5) * (PathSample.xiPairNet (extractHyper p.1) i j
            + (3 / 10) * p.1 (.xiPairRoute z))
          + (7 / 20) * p.1 (.linkRegimeParam i j 16
              (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
        = (2 / 100000) * Real.exp (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (12 / 25) * p.1 (.xiPairRoute z) + (7 / 20) * p.1 (.linkRegimeParam i j 16
              (PathSample.linkRegime (extractHyper p.1) i j (rel p)))) := by
      rw [show Real.log (2 / 100000) + (8 / 5) * (PathSample.xiPairNet (extractHyper p.1) i j
            + (3 / 10) * p.1 (.xiPairRoute z))
          + (7 / 20) * p.1 (.linkRegimeParam i j 16
              (PathSample.linkRegime (extractHyper p.1) i j (rel p)))
        = Real.log (2 / 100000) + (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (12 / 25) * p.1 (.xiPairRoute z) + (7 / 20) * p.1 (.linkRegimeParam i j 16
              (PathSample.linkRegime (extractHyper p.1) i j (rel p)))) by ring,
        Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
    have h3 : Real.exp (Real.log (4 / 100000)
          + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (7 / 20) * p.1 (.linkRegimeParam i j 18
              (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
        = (4 / 100000) * Real.exp (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (7 / 20) * p.1 (.linkRegimeParam i j 18
              (PathSample.linkRegime (extractHyper p.1) i j (rel p)))) := by
      rw [zero_add, add_assoc, Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
    change Real.exp (Real.log (4 / 100000) + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (7 / 20) * p.1 (.linkRegimeParam i j 15
              (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
        * unitMod (PathSample.pairGP (extractHyper p.1) i j (ct p))
      + Real.exp (Real.log (2 / 100000) + (8 / 5) * (PathSample.xiPairNet (extractHyper p.1) i j
            + (3 / 10) * p.1 (.xiPairRoute z))
          + (7 / 20) * p.1 (.linkRegimeParam i j 16
              (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
        * unitMod (PathSample.linkGP (extractHyper p.1) i j 3 (rel p))
      + Real.exp (Real.log (4 / 100000) + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (7 / 20) * p.1 (.linkRegimeParam i j 18
              (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
        * max 0 (p.2 (.routeJumpExp i j (K p))) ≤ _
    rw [h1, h2, h3]
    have hu1 := (unitMod_lt_one (PathSample.pairGP (extractHyper p.1) i j (ct p))).le
    have hu2 := (unitMod_lt_one (PathSample.linkGP (extractHyper p.1) i j 3 (rel p))).le
    nlinarith [Real.exp_pos (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
        + (7 / 20) * p.1 (.linkRegimeParam i j 15
            (PathSample.linkRegime (extractHyper p.1) i j (rel p)))),
      Real.exp_pos (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
        + (12 / 25) * p.1 (.xiPairRoute z) + (7 / 20) * p.1 (.linkRegimeParam i j 16
            (PathSample.linkRegime (extractHyper p.1) i j (rel p))))]
  · have hint_plain : ∀ idx : Fin 30, (idx = 15 ∨ idx = 16 ∨ idx = 18) →
        ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((4 / 100000)
            * Real.exp (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
              + (7 / 20) * p.1 (.linkRegimeParam i j idx (M p)))) ∂unifiedMeasure
          ≤ ENNReal.ofReal ((4 / 100000) * 2
              * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := fun idx hidx => by
      have hsep : ∀ p : UnifiedSpace H R, ENNReal.ofReal ((4 / 100000)
            * Real.exp (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
              + (7 / 20) * p.1 (.linkRegimeParam i j idx (M p))))
          = ENNReal.ofReal ((4 / 100000)
              * Real.exp (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j))
            * ENNReal.ofReal (Real.exp ((7 / 20) * p.1 (.linkRegimeParam i j idx (M p)))) :=
        fun p => by rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
      simp_rw [hsep]
      rw [lintegral_unified_regimeExp_eq (c := fun m => .linkRegimeParam i j idx m)
        (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
        (by have := d_measurable_xiPairNet_u (R := R) i j; fun_prop) hM_m
        (fun m θ₁ θ₂ ω hne' => Prod.ext
          (by rw [xiPairNet_eq_of_ne (by simp) (by simp) (by simp) hne'])
          (linkRegime_eq_of_ne (by simp) (by simp) hne' (hrel_noG idx hidx m θ₁ θ₂ ω hne')))
        (7 / 20)]
      calc _ ≤ ENNReal.ofReal ((4 / 100000) * 2 * Real.exp (0 + (8 / 5 : ℝ) ^ 2 / 2))
              * ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) ^ 2 / 2)) := by
            gcongr; exact d_lintegral_unified_xiPairNet_le i j (by norm_num)
        _ = ENNReal.ofReal ((4 / 100000) * 2
              * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [zero_add, mul_assoc, ← Real.exp_add]
    have hint2 : ∫⁻ p, ENNReal.ofReal (A₂ p) ∂unifiedMeasure
        ≤ ENNReal.ofReal ((2 / 100000) * 2
            * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (12 / 25 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
      have hsep : ∀ p, ENNReal.ofReal (A₂ p)
          = ENNReal.ofReal ((2 / 100000)
              * Real.exp (0 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
                + (12 / 25) * p.1 (.xiPairRoute z)))
            * ENNReal.ofReal (Real.exp ((7 / 20) * p.1 (.linkRegimeParam i j 16 (M p)))) :=
        fun p => by
          dsimp only [A₂]; rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
      simp_rw [hsep]
      rw [lintegral_unified_regimeExp_eq (c := fun m => .linkRegimeParam i j 16 m)
        (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
        (by have := d_measurable_xiPairNet_u (R := R) i j
            have : Measurable fun p : UnifiedSpace H R => p.1 (.xiPairRoute z) :=
              (measurable_pi_apply (HyperCoord.xiPairRoute z : HyperCoord H R)).comp measurable_fst
            fun_prop) hM_m
        (fun m θ₁ θ₂ ω hne' => Prod.ext
          (by dsimp only; rw [xiPairNet_eq_of_ne (by simp) (by simp) (by simp) hne',
            hne' (.xiPairRoute z) (by simp)])
          (linkRegime_eq_of_ne (by simp) (by simp) hne'
            (hrel_noG 16 (Or.inr (Or.inl rfl)) m θ₁ θ₂ ω hne'))) (7 / 20)]
      rw [lintegral_unified_fst (f := fun θ : HyperSpace H R => ENNReal.ofReal ((2 / 100000)
          * Real.exp (0 + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j
            + (12 / 25) * θ (.xiPairRoute z)))) (by
        have := d_measurable_xiPairNet (R := R) i j
        have : Measurable fun θ : HyperSpace H R => θ (.xiPairRoute z) :=
          measurable_pi_apply (HyperCoord.xiPairRoute z : HyperCoord H R)
        fun_prop)]
      have hind : IndepFun (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
          (fun θ : HyperSpace H R => θ (.xiPairRoute z)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j})
          (T := {.xiPairRoute z}) (by rw [Set.disjoint_singleton_right]; simp)
          (f' := fun u => max
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr rfl)⟩))
          (g' := fun v => v ⟨.xiPairRoute z, rfl⟩)
          (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
      have hb := d_lintegral_const_exp_add (d_measurable_xiPairNet i j)
        (measurable_pi_apply (HyperCoord.xiPairRoute z : HyperCoord H R)) hind
        (hasLaw_hyperCoord_fp (.xiPairRoute z)) (c := 2 / 100000) (μ := 0) (a := 8 / 5)
        (b := 12 / 25) (M_X := 2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2)) (by norm_num) (by positivity)
        (lintegral_exp_xiPairNet_le i j (8 / 5))
      calc _ ≤ ENNReal.ofReal ((2 / 100000) * (2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2))
                * Real.exp (0 + (12 / 25 : ℝ) ^ 2 / 2))
              * ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) ^ 2 / 2)) := by gcongr
        _ = ENNReal.ofReal ((2 / 100000) * 2
              * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (12 / 25 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [show (2 / 100000 : ℝ) * (2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2))
                * Real.exp (0 + (12 / 25 : ℝ) ^ 2 / 2) * Real.exp ((7 / 20 : ℝ) ^ 2 / 2)
              = (2 / 100000) * 2 * (Real.exp ((8 / 5 : ℝ) ^ 2 / 2)
                * Real.exp (0 + (12 / 25 : ℝ) ^ 2 / 2) * Real.exp ((7 / 20 : ℝ) ^ 2 / 2)) by ring,
              ← Real.exp_add, ← Real.exp_add]
            congr 2; ring
    have hint3 : ∫⁻ p, ENNReal.ofReal (A₃ p)
          * ENNReal.ofReal (max 0 (p.2 (.routeJumpExp i j (K p)))) ∂unifiedMeasure
        ≤ ENNReal.ofReal ((4 / 100000) * 2
            * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
      rw [lintegral_unified_randomExp_eq (c := fun k => .routeJumpExp i j k)
        (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
        hA₃_m hK_m (fun k θ ω₁ ω₂ hne' => by
          have hrel_eq := hrel_noExp k θ ω₁ ω₂ hne'
          have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hrel_eq]
          have hK_eq : K (θ, ω₁) = K (θ, ω₂) := by
            unfold K extractDyn extractDynCoord; dsimp only
            rw [hne' (.routeJumpCount i j) (by simp), hrel_eq]
          exact Prod.ext (by dsimp only [A₃]; rw [hM_eq]) hK_eq)]
      exact hint_plain 18 (Or.inr (Or.inr rfl))
    rw [lintegral_add_left (f := fun p => ENNReal.ofReal (A₁ p) + ENNReal.ofReal (A₂ p))
        (hA₁_m.add hA₂_m), lintegral_add_left (f := fun p => ENNReal.ofReal (A₁ p)) hA₁_m,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (add_le_add (hint_plain 15 (Or.inl rfl)) hint2) hint3

/-- **(5a) `txJitter h`** envelope. -/
private theorem env_txJitter (h : H) {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hK_m : Measurable fun p : UnifiedSpace H R =>
      ⌊(extractDyn p.2) (.txJitCount h)
        (cumIntensity ((extractHyper p.1) (.swHostCells h))
          (PathSample.hostSwRate (extractHyper p.1) h)
          (PathSample.txJitRate (extractHyper p.1) h) (τ p))⌋)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .hostRegimeParam h 11 m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noExp : ∀ k θ ω₁ ω₂, (∀ d ≠ .txJitExp h k, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂)) :
    HasDelayEnvelope (fun p : UnifiedSpace H R =>
        PathSample.txJitter (extractHyper p.1) (extractDyn p.2) h (τ p))
      ((8 / 100000) * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let K : UnifiedSpace H R → ℤ := fun p =>
    ⌊(extractDyn p.2) (.txJitCount h)
      (cumIntensity ((extractHyper p.1) (.swHostCells h))
        (PathSample.hostSwRate (extractHyper p.1) h)
        (PathSample.txJitRate (extractHyper p.1) h) (τ p))⌋
  let A : UnifiedSpace H R → ℝ := fun p =>
    (8 / 100000) * Real.exp (1 + (8 / 5) * PathSample.xiNet (extractHyper p.1) h
      + (7 / 20) * p.1 (.hostRegimeParam h 11 (M p)))
  have hA_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A p) := by
    have hxi := d_measurable_xiNet_u (R := R) h
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.hostRegimeParam h 11 m))
      (fun m => measurable_pi_apply (HyperCoord.hostRegimeParam h 11 m : HyperCoord H R)) hM_m
    exact ENNReal.measurable_ofReal.comp
      (((((hxi.const_mul (8 / 5 : ℝ)).const_add (1 : ℝ)).add
        (hg.const_mul (7 / 20 : ℝ))).exp).const_mul (8 / 100000 : ℝ))
  have hE_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (max 0 (p.2 (.txJitExp h (K p)))) := by
    have := measurable_dynRegimeEval (Z := fun k ω => ω (.txJitExp h k))
      (fun k => measurable_pi_apply (DynCoord.txJitExp h k : DynCoord H R)) hK_m
    fun_prop
  refine ⟨fun p => ENNReal.ofReal (A p) * ENNReal.ofReal (max 0 (p.2 (.txJitExp h (K p)))),
    hA_m.mul hE_m, fun p => ?_, ?_⟩
  · dsimp only
    rw [← ENNReal.ofReal_mul (by dsimp only [A]; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.txJitter PathSample.logNorm A M K
    have hst := sigmoid_mul_tanh_le_one
      (-1 / 2 + (1 / 2) * (extractHyper p.1) (.hostRegimeParam h 12
        (PathSample.hostRegime (extractHyper p.1) h (τ p))))
      (PathSample.hostGP (extractHyper p.1) h 2 (τ p))
    refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
    change Real.exp (Real.log (8 / 100000) + (8 / 5) * PathSample.xiNet (extractHyper p.1) h
        + (7 / 20) * p.1 (.hostRegimeParam h 11 (PathSample.hostRegime (extractHyper p.1) h (τ p))))
      * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (extractHyper p.1) (.hostRegimeParam h 12
          (PathSample.hostRegime (extractHyper p.1) h (τ p))))
        * Real.tanh (PathSample.hostGP (extractHyper p.1) h 2 (τ p))) ≤ _
    rw [← Real.exp_add, show (8 / 100000 : ℝ) * Real.exp (1
          + (8 / 5) * PathSample.xiNet (extractHyper p.1) h
          + (7 / 20) * p.1 (.hostRegimeParam h 11
              (PathSample.hostRegime (extractHyper p.1) h (τ p))))
        = Real.exp (Real.log (8 / 100000) + (1 + (8 / 5) * PathSample.xiNet (extractHyper p.1) h
          + (7 / 20) * p.1 (.hostRegimeParam h 11
            (PathSample.hostRegime (extractHyper p.1) h (τ p))))) by
      rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [lintegral_unified_randomExp_eq (c := fun k => .txJitExp h k)
      (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      hA_m hK_m (fun k θ ω₁ ω₂ hne' => by
        have hτ_eq := hτ_noExp k θ ω₁ ω₂ hne'
        have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hτ_eq]
        have hK_eq : K (θ, ω₁) = K (θ, ω₂) := by
          unfold K extractDyn extractDynCoord; dsimp only
          rw [hne' (.txJitCount h) (by simp), hτ_eq]
        exact Prod.ext (by dsimp only [A]; rw [hM_eq]) hK_eq)]
    have hsep : ∀ p, ENNReal.ofReal (A p)
        = ENNReal.ofReal ((8 / 100000)
            * Real.exp (1 + (8 / 5) * PathSample.xiNet (extractHyper p.1) h))
          * ENNReal.ofReal (Real.exp ((7 / 20) * p.1 (.hostRegimeParam h 11 (M p)))) := fun p => by
      dsimp only [A]; rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    simp_rw [hsep]
    rw [lintegral_unified_regimeExp_eq (c := fun m => .hostRegimeParam h 11 m)
      (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (by have := d_measurable_xiNet_u (R := R) h; fun_prop) hM_m
      (fun m θ₁ θ₂ ω hne' => Prod.ext
        (by rw [xiNet_eq_of_ne (by simp) (by simp) hne'])
        (hostRegime_eq_of_ne (by simp) (by simp) hne' (hτ_noG m θ₁ θ₂ ω hne'))) (7 / 20),
      d_lintegral_unified_xiNet h (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [mul_assoc, ← Real.exp_add]

/-- **(5b) `rxJitter h`** envelope. -/
private theorem env_rxJitter (h : H) {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hK_m : Measurable fun p : UnifiedSpace H R =>
      ⌊(extractDyn p.2) (.rxJitCount h)
        (cumIntensity ((extractHyper p.1) (.swHostCells h))
          (PathSample.hostSwRate (extractHyper p.1) h)
          (PathSample.rxJitRate (extractHyper p.1) h) (τ p))⌋)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .hostRegimeParam h 14 m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noExp : ∀ k θ ω₁ ω₂, (∀ d ≠ .rxJitExp h k, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂)) :
    HasDelayEnvelope (fun p : UnifiedSpace H R =>
        PathSample.rxJitter (extractHyper p.1) (extractDyn p.2) h (τ p))
      ((8 / 100000) * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let K : UnifiedSpace H R → ℤ := fun p =>
    ⌊(extractDyn p.2) (.rxJitCount h)
      (cumIntensity ((extractHyper p.1) (.swHostCells h))
        (PathSample.hostSwRate (extractHyper p.1) h)
        (PathSample.rxJitRate (extractHyper p.1) h) (τ p))⌋
  let A : UnifiedSpace H R → ℝ := fun p =>
    (8 / 100000) * Real.exp (1 + (8 / 5) * PathSample.xiNet (extractHyper p.1) h
      + (7 / 20) * p.1 (.hostRegimeParam h 14 (M p)))
  have hA_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A p) := by
    have hxi := d_measurable_xiNet_u (R := R) h
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.hostRegimeParam h 14 m))
      (fun m => measurable_pi_apply (HyperCoord.hostRegimeParam h 14 m : HyperCoord H R)) hM_m
    exact ENNReal.measurable_ofReal.comp
      (((((hxi.const_mul (8 / 5 : ℝ)).const_add (1 : ℝ)).add
        (hg.const_mul (7 / 20 : ℝ))).exp).const_mul (8 / 100000 : ℝ))
  have hE_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (max 0 (p.2 (.rxJitExp h (K p)))) := by
    have := measurable_dynRegimeEval (Z := fun k ω => ω (.rxJitExp h k))
      (fun k => measurable_pi_apply (DynCoord.rxJitExp h k : DynCoord H R)) hK_m
    fun_prop
  refine ⟨fun p => ENNReal.ofReal (A p) * ENNReal.ofReal (max 0 (p.2 (.rxJitExp h (K p)))),
    hA_m.mul hE_m, fun p => ?_, ?_⟩
  · dsimp only
    rw [← ENNReal.ofReal_mul (by dsimp only [A]; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.rxJitter PathSample.logNorm A M K
    have hst := sigmoid_mul_tanh_le_one
      (-1 / 2 + (1 / 2) * (extractHyper p.1) (.hostRegimeParam h 15
        (PathSample.hostRegime (extractHyper p.1) h (τ p))))
      (PathSample.hostGP (extractHyper p.1) h 3 (τ p))
    refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
    change Real.exp (Real.log (8 / 100000) + (8 / 5) * PathSample.xiNet (extractHyper p.1) h
        + (7 / 20) * p.1 (.hostRegimeParam h 14 (PathSample.hostRegime (extractHyper p.1) h (τ p))))
      * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (extractHyper p.1) (.hostRegimeParam h 15
          (PathSample.hostRegime (extractHyper p.1) h (τ p))))
        * Real.tanh (PathSample.hostGP (extractHyper p.1) h 3 (τ p))) ≤ _
    rw [← Real.exp_add, show (8 / 100000 : ℝ) * Real.exp (1
          + (8 / 5) * PathSample.xiNet (extractHyper p.1) h
          + (7 / 20) * p.1 (.hostRegimeParam h 14
              (PathSample.hostRegime (extractHyper p.1) h (τ p))))
        = Real.exp (Real.log (8 / 100000) + (1 + (8 / 5) * PathSample.xiNet (extractHyper p.1) h
          + (7 / 20) * p.1 (.hostRegimeParam h 14
            (PathSample.hostRegime (extractHyper p.1) h (τ p))))) by
      rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [lintegral_unified_randomExp_eq (c := fun k => .rxJitExp h k)
      (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      hA_m hK_m (fun k θ ω₁ ω₂ hne' => by
        have hτ_eq := hτ_noExp k θ ω₁ ω₂ hne'
        have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hτ_eq]
        have hK_eq : K (θ, ω₁) = K (θ, ω₂) := by
          unfold K extractDyn extractDynCoord; dsimp only
          rw [hne' (.rxJitCount h) (by simp), hτ_eq]
        exact Prod.ext (by dsimp only [A]; rw [hM_eq]) hK_eq)]
    have hsep : ∀ p, ENNReal.ofReal (A p)
        = ENNReal.ofReal ((8 / 100000)
            * Real.exp (1 + (8 / 5) * PathSample.xiNet (extractHyper p.1) h))
          * ENNReal.ofReal (Real.exp ((7 / 20) * p.1 (.hostRegimeParam h 14 (M p)))) := fun p => by
      dsimp only [A]; rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    simp_rw [hsep]
    rw [lintegral_unified_regimeExp_eq (c := fun m => .hostRegimeParam h 14 m)
      (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (by have := d_measurable_xiNet_u (R := R) h; fun_prop) hM_m
      (fun m θ₁ θ₂ ω hne' => Prod.ext
        (by rw [xiNet_eq_of_ne (by simp) (by simp) hne'])
        (hostRegime_eq_of_ne (by simp) (by simp) hne' (hτ_noG m θ₁ θ₂ ω hne'))) (7 / 20),
      d_lintegral_unified_xiNet h (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [mul_assoc, ← Real.exp_add]

/-- **(6a) `ownJitter i j`** envelope. -/
private theorem env_ownJitter (i j : H) {rel : UnifiedSpace H R → Time} (hrel_m : Measurable rel)
    (hK_m : Measurable fun p : UnifiedSpace H R =>
      ⌊(extractDyn p.2) (.ownJitCount i j)
        (cumIntensity ((extractHyper p.1) (.swLinkCells i j))
          (PathSample.linkSwRate (extractHyper p.1) i j)
          (PathSample.ownJitRate (extractHyper p.1) i j) (rel p))⌋)
    (hrel_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 20 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω))
    (hrel_noExp : ∀ k θ ω₁ ω₂, (∀ d ≠ .ownJitExp i j k, ω₁ d = ω₂ d) →
      rel (θ, ω₁) = rel (θ, ω₂)) :
    HasDelayEnvelope (fun p : UnifiedSpace H R =>
        PathSample.ownJitter (extractHyper p.1) (extractDyn p.2) i j (rel p))
      ((10 / 100000) * 2 * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.linkRegime (extractHyper p.1) i j (rel p)
  have hM_m : Measurable M := fp_measurable_linkRegime i j hrel_m
  let K : UnifiedSpace H R → ℤ := fun p =>
    ⌊(extractDyn p.2) (.ownJitCount i j)
      (cumIntensity ((extractHyper p.1) (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper p.1) i j)
        (PathSample.ownJitRate (extractHyper p.1) i j) (rel p))⌋
  let A : UnifiedSpace H R → ℝ := fun p =>
    (10 / 100000) * Real.exp (1 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
      + (7 / 20) * p.1 (.linkRegimeParam i j 20 (M p)))
  have hA_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A p) := by
    have hxi := d_measurable_xiPairNet_u (R := R) i j
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.linkRegimeParam i j 20 m))
      (fun m => measurable_pi_apply (HyperCoord.linkRegimeParam i j 20 m : HyperCoord H R)) hM_m
    exact ENNReal.measurable_ofReal.comp
      (((((hxi.const_mul (8 / 5 : ℝ)).const_add (1 : ℝ)).add
        (hg.const_mul (7 / 20 : ℝ))).exp).const_mul (10 / 100000 : ℝ))
  have hE_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (max 0 (p.2 (.ownJitExp i j (K p)))) := by
    have := measurable_dynRegimeEval (Z := fun k ω => ω (.ownJitExp i j k))
      (fun k => measurable_pi_apply (DynCoord.ownJitExp i j k : DynCoord H R)) hK_m
    fun_prop
  refine ⟨fun p => ENNReal.ofReal (A p) * ENNReal.ofReal (max 0 (p.2 (.ownJitExp i j (K p)))),
    hA_m.mul hE_m, fun p => ?_, ?_⟩
  · dsimp only
    rw [← ENNReal.ofReal_mul (by dsimp only [A]; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.ownJitter PathSample.logNorm A M K
    have hst := sigmoid_mul_tanh_le_one
      (-1 / 2 + (1 / 2) * (extractHyper p.1) (.linkRegimeParam i j 21
        (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
      (PathSample.linkGP (extractHyper p.1) i j 4 (rel p))
    refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
    change Real.exp (Real.log (1 / 10000) + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
        + (7 / 20) * p.1 (.linkRegimeParam i j 20
            (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
      * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (extractHyper p.1) (.linkRegimeParam i j 21
          (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
        * Real.tanh (PathSample.linkGP (extractHyper p.1) i j 4 (rel p))) ≤ _
    rw [← Real.exp_add, show (10 / 100000 : ℝ) * Real.exp (1
          + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (7 / 20) * p.1 (.linkRegimeParam i j 20
            (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
        = Real.exp (Real.log (1 / 10000) + (1
          + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (7 / 20) * p.1 (.linkRegimeParam i j 20
            (PathSample.linkRegime (extractHyper p.1) i j (rel p))))) by
      rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [lintegral_unified_randomExp_eq (c := fun k => .ownJitExp i j k)
      (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      hA_m hK_m (fun k θ ω₁ ω₂ hne' => by
        have hrel_eq := hrel_noExp k θ ω₁ ω₂ hne'
        have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hrel_eq]
        have hK_eq : K (θ, ω₁) = K (θ, ω₂) := by
          unfold K extractDyn extractDynCoord; dsimp only
          rw [hne' (.ownJitCount i j) (by simp), hrel_eq]
        exact Prod.ext (by dsimp only [A]; rw [hM_eq]) hK_eq)]
    have hsep : ∀ p, ENNReal.ofReal (A p)
        = ENNReal.ofReal ((10 / 100000)
            * Real.exp (1 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j))
          * ENNReal.ofReal (Real.exp ((7 / 20) * p.1 (.linkRegimeParam i j 20 (M p)))) :=
      fun p => by
      dsimp only [A]; rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    simp_rw [hsep]
    rw [lintegral_unified_regimeExp_eq (c := fun m => .linkRegimeParam i j 20 m)
      (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (by have := d_measurable_xiPairNet_u (R := R) i j; fun_prop) hM_m
      (fun m θ₁ θ₂ ω hne' => Prod.ext
        (by rw [xiPairNet_eq_of_ne (by simp) (by simp) (by simp) hne'])
        (linkRegime_eq_of_ne (by simp) (by simp) hne' (hrel_noG m θ₁ θ₂ ω hne'))) (7 / 20)]
    calc _ ≤ ENNReal.ofReal ((10 / 100000) * 2 * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2))
            * ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) ^ 2 / 2)) := by
          gcongr; exact d_lintegral_unified_xiPairNet_le i j (by norm_num)
      _ = ENNReal.ofReal ((10 / 100000) * 2
            * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_assoc, ← Real.exp_add]

/-- **(6b) `pktJitter i j`** envelope. -/
private theorem env_pktJitter (i j : H) (q : ℕ) {rel : UnifiedSpace H R → Time}
    (hrel_m : Measurable rel)
    (hrel_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 22 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω))
    (hrel_noExp : ∀ θ ω₁ ω₂, (∀ d ≠ .pktJitExp i j q, ω₁ d = ω₂ d) →
      rel (θ, ω₁) = rel (θ, ω₂)) :
    HasDelayEnvelope (fun p : UnifiedSpace H R =>
        PathSample.pktJitter (extractHyper p.1) (extractDyn p.2) i j (rel p) q)
      ((8 / 100000) * 2 * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.linkRegime (extractHyper p.1) i j (rel p)
  have hM_m : Measurable M := fp_measurable_linkRegime i j hrel_m
  let A : UnifiedSpace H R → ℝ := fun p =>
    (8 / 100000) * Real.exp (1 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
      + (7 / 20) * p.1 (.linkRegimeParam i j 22 (M p)))
  have hA_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A p) := by
    have hxi := d_measurable_xiPairNet_u (R := R) i j
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.linkRegimeParam i j 22 m))
      (fun m => measurable_pi_apply (HyperCoord.linkRegimeParam i j 22 m : HyperCoord H R)) hM_m
    exact ENNReal.measurable_ofReal.comp
      (((((hxi.const_mul (8 / 5 : ℝ)).const_add (1 : ℝ)).add
        (hg.const_mul (7 / 20 : ℝ))).exp).const_mul (8 / 100000 : ℝ))
  have hE_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (max 0 (p.2 (.pktJitExp i j q))) :=
    (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (max 0 x)).comp
      ((measurable_pi_apply (DynCoord.pktJitExp i j q : DynCoord H R)).comp measurable_snd)
  refine ⟨fun p => ENNReal.ofReal (A p) * ENNReal.ofReal (max 0 (p.2 (.pktJitExp i j q))),
    hA_m.mul hE_m, fun p => ?_, ?_⟩
  · dsimp only
    rw [← ENNReal.ofReal_mul (by dsimp only [A]; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.pktJitter PathSample.logNorm A M
    have hst := sigmoid_mul_tanh_le_one
      (-1 / 2 + (1 / 2) * (extractHyper p.1) (.linkRegimeParam i j 23
        (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
      (PathSample.linkGP (extractHyper p.1) i j 5 (rel p))
    refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
    change Real.exp (Real.log (8 / 100000) + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
        + (7 / 20) * p.1 (.linkRegimeParam i j 22
            (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
      * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (extractHyper p.1) (.linkRegimeParam i j 23
          (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
        * Real.tanh (PathSample.linkGP (extractHyper p.1) i j 5 (rel p))) ≤ _
    rw [← Real.exp_add, show (8 / 100000 : ℝ) * Real.exp (1
          + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (7 / 20) * p.1 (.linkRegimeParam i j 22
            (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
        = Real.exp (Real.log (8 / 100000) + (1
          + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (7 / 20) * p.1 (.linkRegimeParam i j 22
            (PathSample.linkRegime (extractHyper p.1) i j (rel p))))) by
      rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hindE : IndepFun (fun p => ENNReal.ofReal (A p))
        (fun p : UnifiedSpace H R => ENNReal.ofReal (max 0 (p.2 (.pktJitExp i j q))))
        unifiedMeasure :=
      (indepFun_unified_dynCoord (.pktJitExp i j q) ⟨0⟩ hA_m fun θ ω₁ ω₂ hne' => by
        dsimp only [A, M]; rw [hrel_noExp θ ω₁ ω₂ hne']).comp
        measurable_id (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (max 0 x))
    rw [lintegral_mul_of_indepFun hA_m hE_m hindE]
    have hlaw := hasLaw_unified_dynCoord (H := H) (R := R) (.pktJitExp i j q)
    have hmP : Measurable fun p : UnifiedSpace H R => p.2 (.pktJitExp i j q) :=
      (measurable_pi_apply (DynCoord.pktJitExp i j q : DynCoord H R)).comp measurable_snd
    rw [← lintegral_map (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (max 0 x)) hmP,
      hlaw.map_eq]
    change (∫⁻ p, ENNReal.ofReal (A p) ∂unifiedMeasure)
      * (∫⁻ x : ℝ, ENNReal.ofReal (max 0 x) ∂unitExp) ≤ _
    rw [lintegral_ofReal_max_zero_unitExp, mul_one]
    have hsep : ∀ p, ENNReal.ofReal (A p)
        = ENNReal.ofReal ((8 / 100000)
            * Real.exp (1 + (8 / 5) * PathSample.xiPairNet (extractHyper p.1) i j))
          * ENNReal.ofReal (Real.exp ((7 / 20) * p.1 (.linkRegimeParam i j 22 (M p)))) :=
      fun p => by
      dsimp only [A]; rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    simp_rw [hsep]
    rw [lintegral_unified_regimeExp_eq (c := fun m => .linkRegimeParam i j 22 m)
      (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (by have := d_measurable_xiPairNet_u (R := R) i j; fun_prop) hM_m
      (fun m θ₁ θ₂ ω hne' => Prod.ext
        (by rw [xiPairNet_eq_of_ne (by simp) (by simp) (by simp) hne'])
        (linkRegime_eq_of_ne (by simp) (by simp) hne' (hrel_noG m θ₁ θ₂ ω hne'))) (7 / 20)]
    calc _ ≤ ENNReal.ofReal ((8 / 100000) * 2 * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2))
            * ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) ^ 2 / 2)) := by
          gcongr; exact d_lintegral_unified_xiPairNet_le i j (by norm_num)
      _ = ENNReal.ofReal ((8 / 100000) * 2
            * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_assoc, ← Real.exp_add]

/-- **(7) Storm-free `macRetryDelay i j` (`sb = 0, chb = 0`)** envelope. -/
private theorem env_macRetryDelay (i j : H) (q : ℕ) {rel ct : UnifiedSpace H R → Time}
    (hrel_m : Measurable rel)
    (hrel_noU : ∀ θ ω₁ ω₂, (∀ d ≠ .pktMacU i j q, ω₁ d = ω₂ d) → rel (θ, ω₁) = rel (θ, ω₂))
    (hrel_noExp : ∀ θ ω₁ ω₂, (∀ d ≠ .pktMacExp i j q, ω₁ d = ω₂ d) → rel (θ, ω₁) = rel (θ, ω₂))
    (hrel_noG28 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 28 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω))
    (hrel_noG29 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 29 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω)) :
    HasDelayEnvelope (fun p : UnifiedSpace H R =>
        PathSample.macRetryDelay (extractHyper p.1) (extractDyn p.2) i j (rel p) (ct p) 0 0 q)
      ((3 / 10000) * (16 / 5) * Real.exp ((-16 / 5 + 5 / 6) / 2
          + (21 / 10 : ℝ) ^ 2 / 2 + (1 / 4 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.linkRegime (extractHyper p.1) i j (rel p)
  have hM_m : Measurable M := fp_measurable_linkRegime i j hrel_m
  let pUp : UnifiedSpace H R → ℝ := fun p =>
    (3 / 5) * sigmoid (-16 / 5 + 5 / 6 + 2 * PathSample.xiPairNet (extractHyper p.1) i j
      + (1 / 2) * p.1 (.linkRegimeParam i j 28 (M p)))
  let slot : UnifiedSpace H R → ℝ := fun p =>
    PathSample.macRetrySlot (extractHyper p.1) i j (rel p)
  have hmf_le : ∀ p, PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ≤ pUp p := by
    intro p; unfold PathSample.macFailProb pUp M
    have h0 : ¬ (0 : Time) < 0 := lt_irrefl 0
    simp only [h0, ↓reduceIte, add_zero]
    refine mul_le_mul_of_nonneg_left (sigmoid_mono ?_) (by norm_num)
    have ht1 : Real.tanh (PathSample.linkGP (extractHyper p.1) i j 6 (rel p)) ≤ 1 :=
      (abs_le.mp (StreamingWorld.abs_tanh_lt_one _).le).2
    have ht2 : Real.tanh (PathSample.chGP (extractHyper p.1) (ct p)) ≤ 1 :=
      (abs_le.mp (StreamingWorld.abs_tanh_lt_one _).le).2
    have hg : (extractHyper p.1) (.linkRegimeParam i j 28
        (PathSample.linkRegime (extractHyper p.1) i j (rel p)))
      = p.1 (.linkRegimeParam i j 28 (PathSample.linkRegime (extractHyper p.1) i j (rel p))) := rfl
    rw [hg]; linarith
  have hbo_mono : ∀ {a b u : ℝ}, 0 ≤ a → a ≤ b →
      macRetryBackoff a u ≤ macRetryBackoff b u := fun {a b u} ha hab => by
    have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha hab 3
    have h4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha hab 4
    unfold macRetryBackoff; split_ifs <;> linarith
  have hpUp_nn : ∀ p, 0 ≤ pUp p := fun p => mul_nonneg (by norm_num) (sigmoid_pos _).le
  have hpUp_le35 : ∀ p, pUp p ≤ 3 / 5 := fun p => by
    unfold pUp; linarith [sigmoid_lt_one (-16 / 5 + 5 / 6
      + 2 * PathSample.xiPairNet (extractHyper p.1) i j
      + (1 / 2) * p.1 (.linkRegimeParam i j 28 (M p)))]
  have hreg_m : ∀ idx : Fin 30, Measurable fun p : UnifiedSpace H R =>
      p.1 (.linkRegimeParam i j idx (M p)) := fun idx =>
    measurable_hyperRegimeEval (Z := fun m θ => θ (.linkRegimeParam i j idx m))
      (fun m => measurable_pi_apply (HyperCoord.linkRegimeParam i j idx m : HyperCoord H R)) hM_m
  have hpUp_m : Measurable pUp := by
    have hxi := d_measurable_xiPairNet_u (R := R) i j
    have hg := hreg_m 28
    exact measurable_const.mul (measurable_sigmoid.comp
      (((hxi.const_mul (2 : ℝ)).const_add (-16 / 5 + 5 / 6 : ℝ)).add (hg.const_mul (1 / 2 : ℝ))))
  have hslot_m : Measurable slot := by
    unfold slot PathSample.macRetrySlot PathSample.logNorm
    have hxi := d_measurable_xiPairNet_u (R := R) i j
    have hg := hreg_m 29
    exact (((hxi.const_mul (11 / 10 : ℝ)).const_add (Real.log (5 / 10000))).add
      (hg.const_mul (7 / 20 : ℝ))).exp
  have hbo_m : Measurable fun q : ℝ × ℝ => macRetryBackoff q.1 q.2 := by
    unfold macRetryBackoff
    exact Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.pow_const 4))
      measurable_const (Measurable.ite (measurableSet_lt measurable_snd
        (measurable_fst.pow_const 3))
      measurable_const (Measurable.ite (measurableSet_lt measurable_snd
        (measurable_fst.pow_const 2))
      measurable_const (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      measurable_const measurable_const)))
  have hboSlot_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (macRetryBackoff (pUp p) (p.2 (.pktMacU i j q)) * slot p) :=
    ENNReal.measurable_ofReal.comp
      ((hbo_m.comp (hpUp_m.prodMk
        ((measurable_pi_apply (DynCoord.pktMacU i j q : DynCoord H R)).comp
          measurable_snd))).mul hslot_m)
  have hExp_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (max 0 (p.2 (.pktMacExp i j q))) :=
    (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (max 0 x)).comp
      ((measurable_pi_apply (DynCoord.pktMacExp i j q : DynCoord H R)).comp measurable_snd)
  refine ⟨fun p => ENNReal.ofReal (macRetryBackoff (pUp p) (p.2 (.pktMacU i j q)) * slot p)
      * ENNReal.ofReal (max 0 (p.2 (.pktMacExp i j q))),
    hboSlot_m.mul hExp_m, fun p => ?_, ?_⟩
  · dsimp only
    rw [← ENNReal.ofReal_mul (mul_nonneg (macRetryBackoff_nonneg _ _)
      (by unfold slot; exact (PathSample.logNorm_pos _ _ _).le))]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.macRetryDelay
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hbo_mono (mul_nonneg (by norm_num) (sigmoid_pos _).le) (hmf_le p))
      (PathSample.logNorm_pos _ _ _).le) (le_max_left _ _)
  · have hindExp : IndepFun
        (fun p => ENNReal.ofReal (macRetryBackoff (pUp p) (p.2 (.pktMacU i j q)) * slot p))
        (fun p : UnifiedSpace H R => ENNReal.ofReal (max 0 (p.2 (.pktMacExp i j q))))
        unifiedMeasure :=
      (indepFun_unified_dynCoord (.pktMacExp i j q) ⟨0⟩ hboSlot_m fun θ ω₁ ω₂ hne' => by
        have hrel_eq := hrel_noExp θ ω₁ ω₂ hne'
        have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hrel_eq]
        have hU_eq : ω₁ (.pktMacU i j q) = ω₂ (.pktMacU i j q) := hne' (.pktMacU i j q) (by simp)
        dsimp only [pUp, slot, PathSample.macRetrySlot]; rw [hM_eq, hU_eq, hrel_eq]).comp
        measurable_id (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (max 0 x))
    rw [lintegral_mul_of_indepFun hboSlot_m hExp_m hindExp]
    have hlawExp := hasLaw_unified_dynCoord (H := H) (R := R) (.pktMacExp i j q)
    have hmExp : Measurable fun p : UnifiedSpace H R => p.2 (.pktMacExp i j q) :=
      (measurable_pi_apply (DynCoord.pktMacExp i j q : DynCoord H R)).comp measurable_snd
    rw [← lintegral_map (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (max 0 x)) hmExp,
      hlawExp.map_eq]
    change (∫⁻ p, ENNReal.ofReal (macRetryBackoff (pUp p) (p.2 (.pktMacU i j q)) * slot p)
      ∂unifiedMeasure) * (∫⁻ x : ℝ, ENNReal.ofReal (max 0 x) ∂unitExp) ≤ _
    rw [lintegral_ofReal_max_zero_unitExp, mul_one]
    have hindU : IndepFun (fun p => (pUp p, slot p))
        (fun p : UnifiedSpace H R => p.2 (.pktMacU i j q)) unifiedMeasure :=
      indepFun_unified_dynCoord (.pktMacU i j q) ⟨0⟩ (hpUp_m.prodMk hslot_m) fun θ ω₁ ω₂ hne' => by
        have hrel_eq := hrel_noU θ ω₁ ω₂ hne'
        have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hrel_eq]
        exact Prod.ext (by dsimp only [pUp]; rw [hM_eq])
          (by dsimp only [slot, PathSample.macRetrySlot]; rw [hrel_eq])
    have hstep2 : ∫⁻ p, ENNReal.ofReal (macRetryBackoff (pUp p) (p.2 (.pktMacU i j q)) * slot p)
            ∂unifiedMeasure
        ≤ ∫⁻ p, ENNReal.ofReal ((16 / 5) * pUp p * slot p) ∂unifiedMeasure := by
      have hmU : Measurable fun p : UnifiedSpace H R => p.2 (.pktMacU i j q) :=
        (measurable_pi_apply (DynCoord.pktMacU i j q : DynCoord H R)).comp measurable_snd
      have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hpUp_m.prodMk hslot_m).aemeasurable
        hmU.aemeasurable).mp hindU
      rw [(hasLaw_unified_dynCoord (.pktMacU i j q)).map_eq] at hmap
      change unifiedMeasure.map (fun p => ((pUp p, slot p), p.2 (.pktMacU i j q)))
        = (unifiedMeasure.map fun p => (pUp p, slot p)).prod unitUniform at hmap
      let F : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (macRetryBackoff x.1.1 x.2 * x.1.2)
      have hF_m : Measurable F :=
        ENNReal.measurable_ofReal.comp
          ((hbo_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
            (measurable_snd.comp measurable_fst))
      have h1 := lintegral_map (μ := unifiedMeasure) hF_m ((hpUp_m.prodMk hslot_m).prodMk hmU)
      rw [hmap, lintegral_prod _ hF_m.aemeasurable] at h1
      change ∫⁻ p, F ((pUp p, slot p), p.2 (.pktMacU i j q)) ∂unifiedMeasure ≤ _
      rw [← h1]
      have h2 : ∫⁻ q : ℝ × ℝ, (∫⁻ u : ℝ, F (q, u) ∂unitUniform)
            ∂(unifiedMeasure.map fun p => (pUp p, slot p))
          ≤ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal ((16 / 5) * q.1 * q.2)
              ∂(unifiedMeasure.map fun p => (pUp p, slot p)) := by
        have hS_m : MeasurableSet {q : ℝ × ℝ | (0 ≤ q.1 ∧ q.1 ≤ 3 / 5) ∧ 0 ≤ q.2} :=
          ((measurableSet_le measurable_const measurable_fst).inter
            (measurableSet_le measurable_fst measurable_const)).inter
            (measurableSet_le measurable_const measurable_snd)
        have hae : ∀ᵐ q ∂(unifiedMeasure.map fun p => (pUp p, slot p)),
            (0 ≤ q.1 ∧ q.1 ≤ 3 / 5) ∧ 0 ≤ q.2 := by
          rw [ae_map_iff (hpUp_m.prodMk hslot_m).aemeasurable hS_m]
          exact Eventually.of_forall fun p =>
            ⟨⟨hpUp_nn p, hpUp_le35 p⟩, (PathSample.logNorm_pos _ _ _).le⟩
        refine lintegral_mono_ae (hae.mono fun ⟨a, s⟩ hmem => ?_)
        obtain ⟨⟨ha0, ha35⟩, hs0⟩ := hmem
        dsimp only [F]
        have hrew : ∀ u, ENNReal.ofReal (macRetryBackoff a u * s)
            = ENNReal.ofReal s * ENNReal.ofReal (macRetryBackoff a u) := fun u => by
          rw [mul_comm, ENNReal.ofReal_mul hs0]
        simp_rw [hrew]
        have hbo_a_m : Measurable fun u : ℝ => ENNReal.ofReal (macRetryBackoff a u) :=
          ENNReal.measurable_ofReal.comp (hbo_m.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_const_mul _ hbo_a_m]
        calc ENNReal.ofReal s * ∫⁻ u, ENNReal.ofReal (macRetryBackoff a u) ∂unitUniform
            ≤ ENNReal.ofReal s * ENNReal.ofReal ((16 / 5) * a) := by
              gcongr; exact lintegral_ofReal_macRetryBackoff_le ha0 ha35
          _ = ENNReal.ofReal ((16 / 5) * a * s) := by
              rw [← ENNReal.ofReal_mul hs0]; congr 1; ring
      exact h2.trans_eq (lintegral_map (by fun_prop) (hpUp_m.prodMk hslot_m))
    have hpt3 : ∀ p, (16 / 5) * pUp p * slot p
        ≤ (3 / 20000) * (16 / 5) * Real.exp ((-16 / 5 + 5 / 6) / 2
            + (21 / 10) * PathSample.xiPairNet (extractHyper p.1) i j)
          * Real.exp ((1 / 4) * p.1 (.linkRegimeParam i j 28 (M p)))
          * Real.exp ((7 / 20) * p.1 (.linkRegimeParam i j 29 (M p))) := fun p => by
      unfold pUp slot PathSample.macRetrySlot PathSample.logNorm
      have hsig : sigmoid (-16 / 5 + 5 / 6 + 2 * PathSample.xiPairNet (extractHyper p.1) i j
            + (1 / 2) * p.1 (.linkRegimeParam i j 28 (M p)))
          ≤ (1 / 2) * Real.exp ((-16 / 5 + 5 / 6) / 2
            + 1 * PathSample.xiPairNet (extractHyper p.1) i j
            + (1 / 4) * p.1 (.linkRegimeParam i j 28 (M p))) := by
        refine (sigmoid_le_half_exp_half _).trans_eq ?_; congr 2; ring
      have hsl : Real.exp (Real.log (5 / 10000)
            + (11 / 10) * PathSample.xiPairNet (extractHyper p.1) i j
            + (7 / 20) * p.1 (.linkRegimeParam i j 29 (M p)))
          = (5 / 10000) * Real.exp ((11 / 10) * PathSample.xiPairNet (extractHyper p.1) i j)
            * Real.exp ((7 / 20) * p.1 (.linkRegimeParam i j 29 (M p))) := by
        rw [Real.exp_add, Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
      change (16 / 5) * ((3 / 5) * sigmoid (-16 / 5 + 5 / 6
          + 2 * PathSample.xiPairNet (extractHyper p.1) i j
          + (1 / 2) * p.1 (.linkRegimeParam i j 28 (M p))))
        * Real.exp (Real.log (5 / 10000) + (11 / 10) * PathSample.xiPairNet (extractHyper p.1) i j
          + (7 / 20) * p.1 (.linkRegimeParam i j 29 (M p))) ≤ _
      rw [hsl]
      calc _ ≤ (16 / 5) * ((3 / 5) * ((1 / 2) * Real.exp ((-16 / 5 + 5 / 6) / 2
                + 1 * PathSample.xiPairNet (extractHyper p.1) i j
                + (1 / 4) * p.1 (.linkRegimeParam i j 28 (M p)))))
              * ((5 / 10000) * Real.exp ((11 / 10) * PathSample.xiPairNet (extractHyper p.1) i j)
                * Real.exp ((7 / 20) * p.1 (.linkRegimeParam i j 29 (M p)))) := by gcongr
        _ = _ := by
            rw [Real.exp_add ((-16 / 5 + 5 / 6) / 2
                + 1 * PathSample.xiPairNet (extractHyper p.1) i j),
              show Real.exp ((-16 / 5 + 5 / 6) / 2
                  + (21 / 10) * PathSample.xiPairNet (extractHyper p.1) i j)
                = Real.exp ((-16 / 5 + 5 / 6) / 2
                    + 1 * PathSample.xiPairNet (extractHyper p.1) i j)
                  * Real.exp ((11 / 10) * PathSample.xiPairNet (extractHyper p.1) i j) by
                rw [← Real.exp_add]; congr 1; ring]
            ring
    refine hstep2.trans ?_
    have hA28_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal ((3 / 20000) * (16 / 5) * Real.exp ((-16 / 5 + 5 / 6) / 2
            + (21 / 10) * PathSample.xiPairNet (extractHyper p.1) i j)
          * Real.exp ((1 / 4) * p.1 (.linkRegimeParam i j 28 (M p)))) :=
      ENNReal.measurable_ofReal.comp
        ((((((d_measurable_xiPairNet_u (R := R) i j).const_mul (21 / 10 : ℝ)).const_add
          ((-16 / 5 + 5 / 6) / 2 : ℝ)).exp).const_mul ((3 / 20000) * (16 / 5) : ℝ)).mul
          (((hreg_m 28).const_mul (1 / 4 : ℝ)).exp))
    have hind29 : ∀ (m : ℤ) (θ₁ θ₂ : HyperSpace H R) (ω : DynSpace H R),
        (∀ k ≠ .linkRegimeParam i j 29 m, θ₁ k = θ₂ k) →
        (ENNReal.ofReal ((3 / 20000) * (16 / 5) * Real.exp ((-16 / 5 + 5 / 6) / 2
            + (21 / 10) * PathSample.xiPairNet (extractHyper θ₁) i j)
          * Real.exp ((1 / 4) * θ₁ (.linkRegimeParam i j 28 (M (θ₁, ω))))), M (θ₁, ω))
        = (ENNReal.ofReal ((3 / 20000) * (16 / 5) * Real.exp ((-16 / 5 + 5 / 6) / 2
            + (21 / 10) * PathSample.xiPairNet (extractHyper θ₂) i j)
          * Real.exp ((1 / 4) * θ₂ (.linkRegimeParam i j 28 (M (θ₂, ω))))), M (θ₂, ω)) := by
      intro m θ₁ θ₂ ω hne'
      have hM_eq : M (θ₁, ω) = M (θ₂, ω) :=
        linkRegime_eq_of_ne (by simp) (by simp) hne' (hrel_noG29 m θ₁ θ₂ ω hne')
      have hg28 : θ₁ (.linkRegimeParam i j 28 (M (θ₁, ω)))
          = θ₂ (.linkRegimeParam i j 28 (M (θ₂, ω))) := by
        rw [hM_eq]; exact hne' (.linkRegimeParam i j 28 _) (by intro h; cases h)
      have hxi_eq := xiPairNet_eq_of_ne (i := i) (j := j) (by simp) (by simp) (by simp) hne'
      exact Prod.ext (by rw [hxi_eq, hg28]) hM_eq
    calc ∫⁻ p, ENNReal.ofReal ((16 / 5) * pUp p * slot p) ∂unifiedMeasure
        ≤ ∫⁻ p, ENNReal.ofReal ((3 / 20000) * (16 / 5) * Real.exp ((-16 / 5 + 5 / 6) / 2
              + (21 / 10) * PathSample.xiPairNet (extractHyper p.1) i j)
            * Real.exp ((1 / 4) * p.1 (.linkRegimeParam i j 28 (M p))))
            * ENNReal.ofReal (Real.exp ((7 / 20) * p.1 (.linkRegimeParam i j 29 (M p))))
            ∂unifiedMeasure := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt3 p)
      _ = (∫⁻ p, ENNReal.ofReal ((3 / 20000) * (16 / 5) * Real.exp ((-16 / 5 + 5 / 6) / 2
                + (21 / 10) * PathSample.xiPairNet (extractHyper p.1) i j))
              * ENNReal.ofReal (Real.exp ((1 / 4) * p.1 (.linkRegimeParam i j 28 (M p))))
              ∂unifiedMeasure) * ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) ^ 2 / 2)) := by
          rw [lintegral_unified_regimeExp_eq (c := fun m => .linkRegimeParam i j 29 m)
            (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
            hA28_m hM_m hind29 (7 / 20)]
          congr 1; refine lintegral_congr fun p => ENNReal.ofReal_mul (by positivity)
      _ = (∫⁻ p, ENNReal.ofReal ((3 / 20000) * (16 / 5) * Real.exp ((-16 / 5 + 5 / 6) / 2
                + (21 / 10) * PathSample.xiPairNet (extractHyper p.1) i j)) ∂unifiedMeasure)
            * ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) ^ 2 / 2))
            * ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) ^ 2 / 2)) := by
          congr 1
          exact lintegral_unified_regimeExp_eq (c := fun m => .linkRegimeParam i j 28 m)
            (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
            (by have := d_measurable_xiPairNet_u (R := R) i j; fun_prop) hM_m
            (fun m θ₁ θ₂ ω hne' => Prod.ext
              (by rw [xiPairNet_eq_of_ne (by simp) (by simp) (by simp) hne'])
              (linkRegime_eq_of_ne (by simp) (by simp) hne' (hrel_noG28 m θ₁ θ₂ ω hne'))) (1 / 4)
      _ ≤ ENNReal.ofReal (((3 / 20000) * (16 / 5)) * 2
              * Real.exp ((-16 / 5 + 5 / 6) / 2 + (21 / 10 : ℝ) ^ 2 / 2))
            * ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) ^ 2 / 2))
            * ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) ^ 2 / 2)) := by
          gcongr; exact d_lintegral_unified_xiPairNet_le i j (by norm_num)
      _ = ENNReal.ofReal ((3 / 10000) * (16 / 5)
            * Real.exp ((-16 / 5 + 5 / 6) / 2 + (21 / 10 : ℝ) ^ 2 / 2
              + (1 / 4 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (3 / 20000 : ℝ) * (16 / 5) * 2
              * Real.exp ((-16 / 5 + 5 / 6) / 2 + (21 / 10 : ℝ) ^ 2 / 2)
              * Real.exp ((1 / 4 : ℝ) ^ 2 / 2) * Real.exp ((7 / 20 : ℝ) ^ 2 / 2)
            = (3 / 10000) * (16 / 5) * (Real.exp ((-16 / 5 + 5 / 6) / 2 + (21 / 10 : ℝ) ^ 2 / 2)
              * Real.exp ((1 / 4 : ℝ) ^ 2 / 2) * Real.exp ((7 / 20 : ℝ) ^ 2 / 2)) by ring,
            ← Real.exp_add, ← Real.exp_add]

/-- **Combined storm-free non-Cox forward delay sum** for a packet `q` on link `(i, j)` (`i ≠ j`)
at random times `lv, rel, hol, ct, arr`. -/
def nonCoxForwardDelay [DecidableEq H] (i j : H) (q : ℕ)
    (lv rel hol ct arr : UnifiedSpace H R → Time) (p : UnifiedSpace H R) : ℝ :=
  PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j
      * PathSample.baseRtt (extractHyper p.1) i j
    + (PathSample.txNicBase (extractHyper p.1) (extractDyn p.2) i
      + PathSample.rxNicBase (extractHyper p.1) (extractDyn p.2) j)
    + PathSample.beaconWait (extractHyper p.1) (extractDyn p.2) i j (hol p)
    + PathSample.dynBaseDelay (extractHyper p.1) (extractDyn p.2) i j (rel p) (ct p)
    + (PathSample.txJitter (extractHyper p.1) (extractDyn p.2) i (lv p)
      + PathSample.rxJitter (extractHyper p.1) (extractDyn p.2) j (arr p))
    + (PathSample.ownJitter (extractHyper p.1) (extractDyn p.2) i j (rel p)
      + PathSample.pktJitter (extractHyper p.1) (extractDyn p.2) i j (rel p) q)
    + PathSample.macRetryDelay (extractHyper p.1) (extractDyn p.2) i j (rel p) (ct p) 0 0 q

private theorem fpNonCoxDelayMean_combine (e1 e2 e3 e4 e5 e6 e7 : ℝ) :
    ((((((1 / 1000 * e1 + 1 / 40000 * e2) + 9 / 100 * e3)
      + (4 / 100000 * 2 * e4 + 2 / 100000 * 2 * e5 + 4 / 100000 * 2 * e4))
      + (8 / 100000 * e6 + 8 / 100000 * e6))
      + (10 / 100000 * 2 * e6 + 8 / 100000 * 2 * e6))
      + 3 / 10000 * (16 / 5) * e7)
    = 1 / 1000 * e1 + 1 / 40000 * e2 + 9 / 100 * e3
      + 4 / 100000 * 2 * e4 + 2 / 100000 * 2 * e5 + 4 / 100000 * 2 * e4
      + 2 * (8 / 100000) * e6 + 18 / 100000 * 2 * e6 + 3 / 10000 * (16 / 5) * e7 := by ring

theorem nonCoxForwardDelay_nonneg [DecidableEq H] (i j : H) (q : ℕ)
    (lv rel hol ct arr : UnifiedSpace H R → Time) (p : UnifiedSpace H R) :
    0 ≤ nonCoxForwardDelay i j q lv rel hol ct arr p := by
  unfold nonCoxForwardDelay
  have h1 := mul_nonneg (PathSample.baseSplit_pos (extractHyper p.1) (extractDyn p.2) i j).le
    (PathSample.baseRtt_pos (extractHyper p.1) i j).le
  have h2 := (PathSample.txNicBase_pos (extractHyper p.1) (extractDyn p.2) i).le
  have h3 := (PathSample.rxNicBase_pos (extractHyper p.1) (extractDyn p.2) j).le
  have h4 := PathSample.beaconWait_nonneg (extractHyper p.1) (extractDyn p.2) i j (hol p)
  have h5 := PathSample.dynBaseDelay_nonneg (extractHyper p.1) (extractDyn p.2) i j (rel p) (ct p)
  have h6 := PathSample.txJitter_nonneg (extractHyper p.1) (extractDyn p.2) i (lv p)
  have h7 := PathSample.rxJitter_nonneg (extractHyper p.1) (extractDyn p.2) j (arr p)
  have h8 := PathSample.ownJitter_nonneg (extractHyper p.1) (extractDyn p.2) i j (rel p)
  have h9 := PathSample.pktJitter_nonneg (extractHyper p.1) (extractDyn p.2) i j (rel p) q
  have h10 := PathSample.macRetryDelay_nonneg (extractHyper p.1) (extractDyn p.2) i j (rel p)
    (ct p) 0 0 q
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg h1 (add_nonneg h2 h3)) h4) h5) (add_nonneg h6 h7)) (add_nonneg h8 h9)) h10

/-- **Full-prior expectation & Markov tail bound for all 10 storm-free non-Cox forward delay terms
combined** (`≤ fpNonCoxDelayMean ≈ 14.05 ms`). Requires zero GP measurability because every term
is bounded by an explicit measurable upper envelope. -/
theorem unified_nonCoxForwardDelay_lintegral_and_tail_le [DecidableEq H] {i j : H} (hne : i ≠ j)
    (q : ℕ) {lv rel hol ct arr : UnifiedSpace H R → Time}
    (hlv_m : Measurable lv) (hrel_m : Measurable rel) (hhol_m : Measurable hol)
    (harr_m : Measurable arr)
    (hK_rj : Measurable fun p : UnifiedSpace H R =>
      ⌊(extractDyn p.2) (.routeJumpCount i j)
        (cumIntensity ((extractHyper p.1) (.swLinkCells i j))
          (PathSample.linkSwRate (extractHyper p.1) i j)
          (PathSample.routeJumpRate (extractHyper p.1) i j) (rel p))⌋)
    (hK_tx : Measurable fun p : UnifiedSpace H R =>
      ⌊(extractDyn p.2) (.txJitCount i)
        (cumIntensity ((extractHyper p.1) (.swHostCells i))
          (PathSample.hostSwRate (extractHyper p.1) i)
          (PathSample.txJitRate (extractHyper p.1) i) (lv p))⌋)
    (hK_rx : Measurable fun p : UnifiedSpace H R =>
      ⌊(extractDyn p.2) (.rxJitCount j)
        (cumIntensity ((extractHyper p.1) (.swHostCells j))
          (PathSample.hostSwRate (extractHyper p.1) j)
          (PathSample.rxJitRate (extractHyper p.1) j) (arr p))⌋)
    (hK_own : Measurable fun p : UnifiedSpace H R =>
      ⌊(extractDyn p.2) (.ownJitCount i j)
        (cumIntensity ((extractHyper p.1) (.swLinkCells i j))
          (PathSample.linkSwRate (extractHyper p.1) i j)
          (PathSample.ownJitRate (extractHyper p.1) i j) (rel p))⌋)
    (hhol_noAmp : ∀ (m : ℤ) (θ₁ θ₂ : HyperSpace H R) (ω : DynSpace H R),
      (∀ c : HyperCoord H R, c ≠ .linkBeaconAmpParam i j m → θ₁ c = θ₂ c) →
      hol (θ₁, ω) = hol (θ₂, ω))
    (hrel_noG : ∀ idx : Fin 30,
      idx = 15 ∨ idx = 16 ∨ idx = 18 ∨ idx = 20 ∨ idx = 22 ∨ idx = 28 ∨ idx = 29 →
      ∀ (m : ℤ) (θ₁ θ₂ : HyperSpace H R) (ω : DynSpace H R),
      (∀ c : HyperCoord H R, c ≠ .linkRegimeParam i j idx m → θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω))
    (hrel_noRjExp : ∀ (k : ℤ) (θ : HyperSpace H R) (ω₁ ω₂ : DynSpace H R),
      (∀ d : DynCoord H R, d ≠ .routeJumpExp i j k → ω₁ d = ω₂ d) →
      rel (θ, ω₁) = rel (θ, ω₂))
    (hrel_noOwnExp : ∀ (k : ℤ) (θ : HyperSpace H R) (ω₁ ω₂ : DynSpace H R),
      (∀ d : DynCoord H R, d ≠ .ownJitExp i j k → ω₁ d = ω₂ d) →
      rel (θ, ω₁) = rel (θ, ω₂))
    (hrel_noPktExp : ∀ (θ : HyperSpace H R) (ω₁ ω₂ : DynSpace H R),
      (∀ d : DynCoord H R, d ≠ .pktJitExp i j q → ω₁ d = ω₂ d) →
      rel (θ, ω₁) = rel (θ, ω₂))
    (hrel_noMacU : ∀ (θ : HyperSpace H R) (ω₁ ω₂ : DynSpace H R),
      (∀ d : DynCoord H R, d ≠ .pktMacU i j q → ω₁ d = ω₂ d) →
      rel (θ, ω₁) = rel (θ, ω₂))
    (hrel_noMacExp : ∀ (θ : HyperSpace H R) (ω₁ ω₂ : DynSpace H R),
      (∀ d : DynCoord H R, d ≠ .pktMacExp i j q → ω₁ d = ω₂ d) →
      rel (θ, ω₁) = rel (θ, ω₂))
    (hlv_noG11 : ∀ (m : ℤ) (θ₁ θ₂ : HyperSpace H R) (ω : DynSpace H R),
      (∀ c : HyperCoord H R, c ≠ .hostRegimeParam i 11 m → θ₁ c = θ₂ c) →
      lv (θ₁, ω) = lv (θ₂, ω))
    (hlv_noTxExp : ∀ (k : ℤ) (θ : HyperSpace H R) (ω₁ ω₂ : DynSpace H R),
      (∀ d : DynCoord H R, d ≠ .txJitExp i k → ω₁ d = ω₂ d) →
      lv (θ, ω₁) = lv (θ, ω₂))
    (harr_noG14 : ∀ (m : ℤ) (θ₁ θ₂ : HyperSpace H R) (ω : DynSpace H R),
      (∀ c : HyperCoord H R, c ≠ .hostRegimeParam j 14 m → θ₁ c = θ₂ c) →
      arr (θ₁, ω) = arr (θ₂, ω))
    (harr_noRxExp : ∀ (k : ℤ) (θ : HyperSpace H R) (ω₁ ω₂ : DynSpace H R),
      (∀ d : DynCoord H R, d ≠ .rxJitExp j k → ω₁ d = ω₂ d) →
      arr (θ, ω₁) = arr (θ, ω₂)) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (nonCoxForwardDelay i j q lv rel hol ct arr p)
        ∂unifiedMeasure ≤ ENNReal.ofReal fpNonCoxDelayMean)
    ∧ (∀ {G : ℝ}, 0 < G →
        unifiedMeasure {p : UnifiedSpace H R | G < nonCoxForwardDelay i j q lv rel hol ct arr p}
          ≤ ENNReal.ofReal (fpNonCoxDelayMean / G)) := by
  have he1 := env_baseSplit_mul_baseRtt (R := R) hne
  have he2 := env_txNicBase_add_rxNicBase (R := R) i j
  have he3 := env_beaconWait i j hhol_m hhol_noAmp
  have he4 := env_dynBaseDelay hne (ct := ct) hrel_m hK_rj
    (fun idx hidx => hrel_noG idx (by rcases hidx with rfl | rfl | rfl <;> simp)) hrel_noRjExp
  have he5a := env_txJitter i hlv_m hK_tx hlv_noG11 hlv_noTxExp
  have he5b := env_rxJitter j harr_m hK_rx harr_noG14 harr_noRxExp
  have he6a := env_ownJitter i j hrel_m hK_own (hrel_noG 20 (by simp)) hrel_noOwnExp
  have he6b := env_pktJitter i j q hrel_m (hrel_noG 22 (by simp)) hrel_noPktExp
  have he7 := env_macRetryDelay i j q (ct := ct) hrel_m
    hrel_noMacU hrel_noMacExp (hrel_noG 28 (by simp)) (hrel_noG 29 (by simp))
  have hnn1 : 0 ≤ (1 / 1000 : ℝ) * Real.exp ((7 / 5 : ℝ) ^ 2 / 2
      + (49 / 100 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2) :=
    mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have hnn2 : 0 ≤ (1 / 40000 : ℝ) * Real.exp ((1 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2) :=
    mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have hnn3 : 0 ≤ (9 / 100 : ℝ) * Real.exp (-6 + (2 : ℝ) ^ 2 / 2
      + (1 / 5 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 2 / 2) :=
    mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have hnn4 : 0 ≤ (4 / 100000 : ℝ) * 2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
      + (2 / 100000 : ℝ) * 2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (12 / 25 : ℝ) ^ 2 / 2
          + (7 / 20 : ℝ) ^ 2 / 2)
      + (4 / 100000 : ℝ) * 2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2) :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
      (mul_nonneg (by norm_num) (Real.exp_nonneg _)))
      (mul_nonneg (by norm_num) (Real.exp_nonneg _))
  have hnn5a : 0 ≤ (8 / 100000 : ℝ) * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2) :=
    mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have hnn6a : 0 ≤ (10 / 100000 : ℝ) * 2
      * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2) :=
    mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have hnn6b : 0 ≤ (8 / 100000 : ℝ) * 2
      * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2) :=
    mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have hnn7 : 0 ≤ (3 / 10000 : ℝ) * (16 / 5) * Real.exp ((-16 / 5 + 5 / 6) / 2
      + (21 / 10 : ℝ) ^ 2 / 2 + (1 / 4 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2) :=
    mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have he5 := he5a.add hnn5a hnn5a he5b
  have he6 := he6a.add hnn6a hnn6b he6b
  have he12 := he1.add hnn1 hnn2 he2
  have he123 := he12.add (add_nonneg hnn1 hnn2) hnn3 he3
  have he1234 := he123.add (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4 he4
  have he12345 := he1234.add (add_nonneg (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4)
    (add_nonneg hnn5a hnn5a) he5
  have he123456 := he12345.add
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4)
      (add_nonneg hnn5a hnn5a))
    (add_nonneg hnn6a hnn6b) he6
  have heTot := he123456.add
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4)
      (add_nonneg hnn5a hnn5a)) (add_nonneg hnn6a hnn6b))
    hnn7 he7
  rcases heTot with ⟨E, hE_m, hE_le, hE_int⟩
  have hC_eq :
      ((((((1 / 1000
          * Real.exp ((7 / 5 : ℝ) ^ 2 / 2 + (49 / 100 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
        + 1 / 40000 * Real.exp ((1 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2))
        + 9 / 100 * Real.exp (-6 + (2 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 2 / 2))
        + (4 / 100000 * 2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
          + 2 / 100000 * 2
              * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (12 / 25 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
          + 4 / 100000 * 2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)))
        + (8 / 100000 * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
          + 8 / 100000 * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)))
        + (10 / 100000 * 2 * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
          + 8 / 100000 * 2 * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)))
        + 3 / 10000 * (16 / 5) * Real.exp ((-16 / 5 + 5 / 6) / 2
          + (21 / 10 : ℝ) ^ 2 / 2 + (1 / 4 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2))
      = fpNonCoxDelayMean := by
    unfold fpNonCoxDelayMean
    exact fpNonCoxDelayMean_combine _ _ _ _ _ _ _
  rw [hC_eq] at hE_int
  have hE_le' : ∀ p, ENNReal.ofReal (nonCoxForwardDelay i j q lv rel hol ct arr p) ≤ E p :=
    fun p => hE_le p
  refine ⟨(lintegral_mono hE_le').trans hE_int, fun {G} hG => ?_⟩
  have hsub : {p : UnifiedSpace H R | G < nonCoxForwardDelay i j q lv rel hol ct arr p}
      ⊆ {p : UnifiedSpace H R | ENNReal.ofReal G ≤ E p} := fun p hp =>
    (ENNReal.ofReal_le_ofReal (le_of_lt hp)).trans (hE_le' p)
  have hmk := mul_meas_ge_le_lintegral₀ (μ := unifiedMeasure) hE_m.aemeasurable (ENNReal.ofReal G)
  have hG_ne0 : ENNReal.ofReal G ≠ 0 := (ENNReal.ofReal_pos.mpr hG).ne'
  have hG_neTop : ENNReal.ofReal G ≠ ⊤ := ENNReal.ofReal_ne_top
  calc unifiedMeasure {p | G < nonCoxForwardDelay i j q lv rel hol ct arr p}
      ≤ unifiedMeasure {p | ENNReal.ofReal G ≤ E p} := measure_mono hsub
    _ ≤ (∫⁻ p, E p ∂unifiedMeasure) / ENNReal.ofReal G :=
        ENNReal.le_div_iff_mul_le (Or.inl hG_ne0) (Or.inl hG_neTop) |>.mpr
          (by rw [mul_comm]; exact hmk)
    _ ≤ ENNReal.ofReal fpNonCoxDelayMean / ENNReal.ofReal G := ENNReal.div_le_div_right hE_int _
    _ = ENNReal.ofReal (fpNonCoxDelayMean / G) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.ofReal_mul fpNonCoxDelayMean_nonneg,
          ENNReal.ofReal_inv_of_pos hG]

end NonCoxForwardDelay

/-! ## Section 4: Full-prior device, clock-wander, & target-switch moments -/

section DeviceWanderTarget

/-- **Full-prior `devCbJitter` expectation bound** at any measurable random time `τ` independent of
`devRegimeParam x 0 _` and `devCbExp x b` (`≤ fpDevCbJitterMean ≈ 0.334 ms`). -/
theorem unified_devCbJitter_lintegral_le (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ)
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noExp : ∀ θ ω₁ ω₂, (∀ d ≠ .devCbExp x b, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p)) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevCbJitterMean := by
  let h := PathSample.devHost dep x
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let A : UnifiedSpace H R → ℝ := fun p =>
    (1 / 10000) * Real.exp (1 + (1 / 2) * p.1 (.xiHostOs h)
      + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))
  have hpt : ∀ p, PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p)
      ≤ A p * max 0 (p.2 (.devCbExp x b)) := fun p => by
    unfold PathSample.devCbJitter PathSample.logNorm PathSample.xiOs A M h
    have hst := sigmoid_mul_tanh_le_one
      (-1 / 2 + (1 / 2) * (extractHyper p.1) (.devRegimeParam x 1
        (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ p))))
      (PathSample.devGP (extractHyper p.1) x 0 (τ p))
    refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
    change Real.exp (Real.log (1 / 10000) + (1 / 2) * p.1 (.xiHostOs (PathSample.devHost dep x))
        + (2 / 5) * p.1 (.devRegimeParam x 0
            (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ p))))
      * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (extractHyper p.1) (.devRegimeParam x 1
          (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ p))))
        * Real.tanh (PathSample.devGP (extractHyper p.1) x 0 (τ p))) ≤ _
    rw [← Real.exp_add, show (1 / 10000 : ℝ) * Real.exp (1
          + (1 / 2) * p.1 (.xiHostOs (PathSample.devHost dep x))
          + (2 / 5) * p.1 (.devRegimeParam x 0
            (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ p))))
        = Real.exp (Real.log (1 / 10000) + (1
          + (1 / 2) * p.1 (.xiHostOs (PathSample.devHost dep x))
          + (2 / 5) * p.1 (.devRegimeParam x 0
            (PathSample.hostRegime (extractHyper p.1) (PathSample.devHost dep x) (τ p))))) by
      rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.mpr (by linarith)
  have hA_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A p) := by
    have hos : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.devRegimeParam x 0 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)) hM_m
    exact ENNReal.measurable_ofReal.comp
      (((((hos.const_mul (1 / 2 : ℝ)).const_add (1 : ℝ)).add
        (hg.const_mul (2 / 5 : ℝ))).exp).const_mul (1 / 10000 : ℝ))
  have hE_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (max 0 (p.2 (.devCbExp x b))) :=
    (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (max 0 z)).comp
      ((measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd)
  have hindE : IndepFun (fun p => ENNReal.ofReal (A p))
      (fun p : UnifiedSpace H R => ENNReal.ofReal (max 0 (p.2 (.devCbExp x b)))) unifiedMeasure :=
    (indepFun_unified_dynCoord (.devCbExp x b) ⟨0⟩ hA_m fun θ ω₁ ω₂ hne' => by
      dsimp only [A, M]; rw [hτ_noExp θ ω₁ ω₂ hne']).comp
      measurable_id (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (max 0 z))
  calc ∫⁻ p, ENNReal.ofReal
          (PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p))
          ∂unifiedMeasure
      ≤ ∫⁻ p, ENNReal.ofReal (A p) * ENNReal.ofReal (max 0 (p.2 (.devCbExp x b)))
          ∂unifiedMeasure := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_mul (by dsimp only [A]; positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt p)
    _ = ∫⁻ p, ENNReal.ofReal (A p) ∂unifiedMeasure := by
        rw [lintegral_mul_of_indepFun hA_m hE_m hindE]
        have hlaw := hasLaw_unified_dynCoord (H := H) (R := R) (.devCbExp x b)
        have hmD : Measurable fun p : UnifiedSpace H R => p.2 (.devCbExp x b) :=
          (measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd
        rw [← lintegral_map (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (max 0 z)) hmD,
          hlaw.map_eq]
        change (∫⁻ p, ENNReal.ofReal (A p) ∂unifiedMeasure)
          * (∫⁻ z : ℝ, ENNReal.ofReal (max 0 z) ∂unitExp) = _
        rw [lintegral_ofReal_max_zero_unitExp, mul_one]
    _ = (∫⁻ p, ENNReal.ofReal ((1 / 10000) * Real.exp (1 + (1 / 2) * p.1 (.xiHostOs h)))
            ∂unifiedMeasure) * ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) ^ 2 / 2)) := by
        have hsep : ∀ p, ENNReal.ofReal (A p)
            = ENNReal.ofReal ((1 / 10000) * Real.exp (1 + (1 / 2) * p.1 (.xiHostOs h)))
              * ENNReal.ofReal (Real.exp ((2 / 5) * p.1 (.devRegimeParam x 0 (M p)))) := fun p => by
          dsimp only [A]; rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
        simp_rw [hsep]
        exact lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 0 m)
          (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
          (by have : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
                (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
              fun_prop) hM_m
          (fun m θ₁ θ₂ ω hne' => Prod.ext
            (by dsimp only; rw [hne' (.xiHostOs h) (by simp)])
            (hostRegime_eq_of_ne (by simp) (by simp) hne' (hτ_noG m θ₁ θ₂ ω hne'))) (2 / 5)
    _ = ENNReal.ofReal fpDevCbJitterMean := by
        rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
          ENNReal.ofReal ((1 / 10000) * Real.exp (1 + (1 / 2) * θ (.xiHostOs h)))) (by fun_prop)]
        have h0 : ∀ θ : HyperSpace H R,
            ENNReal.ofReal ((1 / 10000) * Real.exp (1 + (1 / 2) * θ (.xiHostOs h)))
            = ENNReal.ofReal ((1 / 10000) * Real.exp 1)
              * ENNReal.ofReal (Real.exp ((1 / 2) * θ (.xiHostOs h))) := fun θ => by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
        simp_rw [h0]
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (1 / 2),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold fpDevCbJitterMean
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- **Full-prior device outlier trigger probability bound** (`≤ fpDevOutProbCap ≈ 0.00626`) at any
measurable random time `τ` independent of `devOutU x b` and `devRegimeParam x 4 _`. -/
theorem unified_devOut_prob_le (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ)
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noU : ∀ θ ω₁ ω₂, (∀ d ≠ .devOutU x b, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂))
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 4 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω)) :
    let h := PathSample.devHost dep x
    unifiedMeasure {p : UnifiedSpace H R |
        p.2 (.devOutU x b) < (1 / 2) * sigmoid ((-5 + (2 / 5) * p.1 (.xiHostOs h)
          + (3 / 10) * p.1 (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper p.1) h (τ p))))
          + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper p.1) x 2 (τ p)))}
      ≤ ENNReal.ofReal fpDevOutProbCap := by
  intro h
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let pCap : UnifiedSpace H R → ℝ := fun p =>
    (1 / 2) * Real.exp (-9 / 2 + (2 / 5) * p.1 (.xiHostOs h)
      + (3 / 10) * p.1 (.devRegimeParam x 4 (M p)))
  have hp_le : ∀ p, (1 / 2) * sigmoid ((-5 + (2 / 5) * p.1 (.xiHostOs h)
          + (3 / 10) * p.1 (.devRegimeParam x 4 (M p)))
          + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper p.1) x 2 (τ p)))
        ≤ pCap p := fun p => by
    have ht : Real.tanh (PathSample.devGP (extractHyper p.1) x 2 (τ p)) ≤ 1 :=
      (abs_le.mp (StreamingWorld.abs_tanh_lt_one _).le).2
    refine mul_le_mul_of_nonneg_left ((sigmoid_le_exp _).trans (Real.exp_le_exp.mpr (by linarith)))
      (by norm_num)
  have hpCap_m : Measurable pCap := by
    have hos : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.devRegimeParam x 4 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 4 m : HyperCoord H R)) hM_m
    exact ((((hos.const_mul (2 / 5 : ℝ)).const_add (-9 / 2 : ℝ)).add
      (hg.const_mul (3 / 10 : ℝ))).exp).const_mul (1 / 2 : ℝ)
  have hindU : IndepFun pCap (fun p : UnifiedSpace H R => p.2 (.devOutU x b)) unifiedMeasure :=
    indepFun_unified_dynCoord (.devOutU x b) ⟨0⟩ hpCap_m fun θ ω₁ ω₂ hne' => by
      dsimp only [pCap, M]; rw [hτ_noU θ ω₁ ω₂ hne']
  calc _ ≤ unifiedMeasure {p | p.2 (.devOutU x b) < pCap p} :=
        measure_mono fun p hp => lt_of_lt_of_le hp (hp_le p)
    _ ≤ ∫⁻ p, ENNReal.ofReal (pCap p) ∂unifiedMeasure :=
        measure_lt_of_indepFun_unitUniform hpCap_m
          ((measurable_pi_apply (DynCoord.devOutU x b : DynCoord H R)).comp measurable_snd)
          (hasLaw_unified_dynCoord (.devOutU x b)) hindU
    _ = (∫⁻ p, ENNReal.ofReal ((1 / 2) * Real.exp (-9 / 2 + (2 / 5) * p.1 (.xiHostOs h)))
            ∂unifiedMeasure) * ENNReal.ofReal (Real.exp ((3 / 10 : ℝ) ^ 2 / 2)) := by
        have hsep : ∀ p, ENNReal.ofReal (pCap p)
            = ENNReal.ofReal ((1 / 2) * Real.exp (-9 / 2 + (2 / 5) * p.1 (.xiHostOs h)))
              * ENNReal.ofReal (Real.exp ((3 / 10) * p.1 (.devRegimeParam x 4 (M p)))) :=
          fun p => by
            dsimp only [pCap]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            rw [mul_assoc, ← Real.exp_add]
        simp_rw [hsep]
        exact lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 4 m)
          (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
          (by have : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
                (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
              fun_prop) hM_m
          (fun m θ₁ θ₂ ω hne' => Prod.ext
            (by dsimp only; rw [hne' (.xiHostOs h) (by simp)])
            (hostRegime_eq_of_ne (by simp) (by simp) hne' (hτ_noG m θ₁ θ₂ ω hne'))) (3 / 10)
    _ = ENNReal.ofReal fpDevOutProbCap := by
        rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
          ENNReal.ofReal ((1 / 2) * Real.exp (-9 / 2 + (2 / 5) * θ (.xiHostOs h)))) (by fun_prop)]
        have h0 : ∀ θ : HyperSpace H R,
            ENNReal.ofReal ((1 / 2) * Real.exp (-9 / 2 + (2 / 5) * θ (.xiHostOs h)))
            = ENNReal.ofReal ((1 / 2) * Real.exp (-9 / 2))
              * ENNReal.ofReal (Real.exp ((2 / 5) * θ (.xiHostOs h))) := fun θ => by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
        simp_rw [h0]
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (2 / 5),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold fpDevOutProbCap
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- **Full-prior non-outlier device report error expectation bound** (`|gpErr| + |qErr|`,
`≤ fpDevReportErrMean ≈ 0.56 ms`) at any measurable random time `τ` independent of `devReportGP x`,
`devRegimeParam x 2 _`, and `devQuantStepG x`. -/
theorem unified_devReportNonOut_lintegral_le (dep : Deployment H R) (x : Option (Fin R))
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noGP : ∀ θ ω₁ ω₂, (∀ d ≠ .devReportGP x, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂))
    (hτ_noG2 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 2 m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω)) :
    let h := PathSample.devHost dep x
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (
        let m := PathSample.hostRegime (extractHyper p.1) h (τ p)
        let repStd := PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
          (p.1 (.devRegimeParam x 2 m))
        let repVol := sigmoid (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 m))
        let repTime := PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x))
        let gpErr := repStd
          * Real.exp (repVol * Real.tanh (PathSample.devGP (extractHyper p.1) x 1 (τ p)))
          * (extractDyn p.2) (.devReportGP x) (τ p / repTime)
        let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (p.1 (.devQuantStepG x))
        let qErr := qStep * (Int.fract (τ p / qStep + p.2 (.devQuantU x 0)) - 1 / 2)
        |gpErr| + |qErr|) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevReportErrMean := by
  intro h
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let U : UnifiedSpace H R → ℝ := fun p =>
    τ p / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x))
  have hU_m : Measurable U := by
    unfold U PathSample.logNorm
    have : Measurable fun p : UnifiedSpace H R => p.1 (.devReportTimeG x) :=
      (measurable_pi_apply (HyperCoord.devReportTimeG x : HyperCoord H R)).comp measurable_fst
    fun_prop
  let A : UnifiedSpace H R → ℝ := fun p =>
    (1 / 10000) * Real.exp (1 + (2 / 5) * p.1 (.devRegimeParam x 2 (M p)))
  have hA_m : Measurable A := by
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.devRegimeParam x 2 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 2 m : HyperCoord H R)) hM_m
    exact (((hg.const_mul (2 / 5 : ℝ)).const_add (1 : ℝ)).exp).const_mul (1 / 10000 : ℝ)
  let Q : UnifiedSpace H R → ℝ := fun p =>
    (1 / 4000) * Real.exp ((1 / 2) * p.1 (.devQuantStepG x))
  have hGP_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (A p * |stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)|) := by
    have hs : Measurable fun p : UnifiedSpace H R =>
        stationaryPath 1 1 (p.2 (.devReportGP x)) (U p) :=
      (measurable_stationaryPath_uncurry 1 1).comp
        (((measurable_pi_apply (DynCoord.devReportGP x : DynCoord H R)).comp
          measurable_snd).prodMk hU_m)
    exact ENNReal.measurable_ofReal.comp (hA_m.mul hs.abs)
  have hpt : ∀ p, ENNReal.ofReal (
        let m := M p
        let repStd := PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
          (p.1 (.devRegimeParam x 2 m))
        let repVol := sigmoid (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 m))
        let repTime := PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x))
        let gpErr := repStd
          * Real.exp (repVol * Real.tanh (PathSample.devGP (extractHyper p.1) x 1 (τ p)))
          * (extractDyn p.2) (.devReportGP x) (τ p / repTime)
        let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (p.1 (.devQuantStepG x))
        let qErr := qStep * (Int.fract (τ p / qStep + p.2 (.devQuantU x 0)) - 1 / 2)
        |gpErr| + |qErr|)
      ≤ ENNReal.ofReal (A p * |stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)|)
        + ENNReal.ofReal (Q p) := fun p => by
    refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_)
      (ENNReal.ofReal_le_ofReal ?_))
    · rw [abs_mul, abs_of_pos (mul_pos (PathSample.logNorm_pos _ _ _) (Real.exp_pos _))]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hst := sigmoid_mul_tanh_le_one
        (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 (M p)))
        (PathSample.devGP (extractHyper p.1) x 1 (τ p))
      unfold PathSample.logNorm A
      rw [← Real.exp_add, show (1 / 10000 : ℝ)
            * Real.exp (1 + (2 / 5) * p.1 (.devRegimeParam x 2 (M p)))
          = Real.exp (Real.log (1 / 10000) + (1 + (2 / 5) * p.1 (.devRegimeParam x 2 (M p)))) by
        rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [abs_mul, abs_of_pos (PathSample.logNorm_pos _ _ _)]
      have hfr : |Int.fract (τ p / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
            (p.1 (.devQuantStepG x)) + p.2 (.devQuantU x 0)) - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [Int.fract_nonneg (τ p / PathSample.logNorm (Real.log (1 / 2000))
          (1 / 2) (p.1 (.devQuantStepG x)) + p.2 (.devQuantU x 0)),
          Int.fract_lt_one (τ p / PathSample.logNorm (Real.log (1 / 2000))
          (1 / 2) (p.1 (.devQuantStepG x)) + p.2 (.devQuantU x 0))]
      have hqs : PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (p.1 (.devQuantStepG x)) * (1 / 2)
          = Q p := by
        unfold PathSample.logNorm Q
        rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]; ring
      exact (mul_le_mul_of_nonneg_left hfr (PathSample.logNorm_pos _ _ _).le).trans_eq hqs
  have hQ_int : ∫⁻ p, ENNReal.ofReal (Q p) ∂unifiedMeasure
      = ENNReal.ofReal ((1 / 4000) * Real.exp ((1 / 2 : ℝ) ^ 2 / 2)) := by
    rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ENNReal.ofReal ((1 / 4000) * Real.exp ((1 / 2) * θ (.devQuantStepG x)))) (by fun_prop)]
    have h0 : ∀ θ : HyperSpace H R,
        ENNReal.ofReal ((1 / 4000) * Real.exp ((1 / 2) * θ (.devQuantStepG x)))
        = ENNReal.ofReal (1 / 4000) * ENNReal.ofReal (Real.exp ((1 / 2) * θ (.devQuantStepG x))) :=
      fun θ => ENNReal.ofReal_mul (by norm_num)
    simp_rw [h0]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.devQuantStepG x)) (1 / 2),
      ← ENNReal.ofReal_mul (by norm_num)]
  have hGP_int : ∫⁻ p, ENNReal.ofReal (A p * |stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)|)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal ((1 / 10000) * Real.exp (1 + (2 / 5 : ℝ) ^ 2 / 2)) := by
    have hmGP : Measurable fun p : UnifiedSpace H R => p.2 (.devReportGP x) :=
      (measurable_pi_apply (DynCoord.devReportGP x : DynCoord H R)).comp measurable_snd
    have hindGP : IndepFun (fun p => (A p, U p))
        (fun p : UnifiedSpace H R => p.2 (.devReportGP x)) unifiedMeasure :=
      indepFun_unified_dynCoord (.devReportGP x) ⟨fun _ => 0⟩ (hA_m.prodMk hU_m)
        fun θ ω₁ ω₂ hne' => by
        have hτ_eq := hτ_noGP θ ω₁ ω₂ hne'
        have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hτ_eq]
        exact Prod.ext (by dsimp only [A]; rw [hM_eq]) (by dsimp only [U]; rw [hτ_eq])
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hA_m.prodMk hU_m).aemeasurable
      hmGP.aemeasurable).mp hindGP
    rw [(hasLaw_unified_dynCoord (.devReportGP x)).map_eq] at hmap
    change unifiedMeasure.map (fun p => ((A p, U p), p.2 (.devReportGP x)))
      = (unifiedMeasure.map fun p => (A p, U p)).prod (stationaryLaw 1 1) at hmap
    let F : (ℝ × ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun q =>
      ENNReal.ofReal (q.1.1 * |stationaryPath 1 1 q.2 q.1.2|)
    have hF_m : Measurable F :=
      ENNReal.measurable_ofReal.comp ((measurable_fst.comp measurable_fst).mul
        ((measurable_stationaryPath_uncurry 1 1).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).abs)
    have h1 := lintegral_map (μ := unifiedMeasure) hF_m ((hA_m.prodMk hU_m).prodMk hmGP)
    rw [hmap, lintegral_prod _ hF_m.aemeasurable] at h1
    change ∫⁻ p, F ((A p, U p), p.2 (.devReportGP x)) ∂unifiedMeasure ≤ _
    rw [← h1]
    have h2 : ∫⁻ q : ℝ × ℝ, (∫⁻ y : ℝ≥0 → ℝ, F (q, y) ∂(stationaryLaw 1 1))
          ∂(unifiedMeasure.map fun p => (A p, U p))
        ≤ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal q.1 ∂(unifiedMeasure.map fun p => (A p, U p)) := by
      have hS_m : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1} :=
        measurableSet_le measurable_const measurable_fst
      have hae : ∀ᵐ q ∂(unifiedMeasure.map fun p => (A p, U p)), 0 ≤ q.1 := by
        rw [ae_map_iff (hA_m.prodMk hU_m).aemeasurable hS_m]
        exact Eventually.of_forall fun p => by dsimp only [A]; positivity
      refine lintegral_mono_ae (hae.mono fun ⟨a, u⟩ ha => ?_)
      dsimp only [F]
      have hrew : ∀ y, ENNReal.ofReal (a * |stationaryPath 1 1 y u|)
          = ENNReal.ofReal a * ENNReal.ofReal |stationaryPath 1 1 y u| := fun y =>
        ENNReal.ofReal_mul ha
      simp_rw [hrew]
      have hsp_m : Measurable fun y : ℝ≥0 → ℝ => ENNReal.ofReal |stationaryPath 1 1 y u| :=
        ENNReal.measurable_ofReal.comp
          ((measurable_stationaryPath_uncurry 1 1).comp (measurable_id.prodMk measurable_const)).abs
      rw [lintegral_const_mul _ hsp_m]
      calc ENNReal.ofReal a * ∫⁻ y, ENNReal.ofReal |stationaryPath 1 1 y u| ∂(stationaryLaw 1 1)
          ≤ ENNReal.ofReal a * ENNReal.ofReal ((1 + (1 : ℝ) ^ 2) / 2) := by
            gcongr; exact lintegral_abs_stationaryPath_le 1 zero_lt_one u
        _ = ENNReal.ofReal a := by norm_num
    refine h2.trans ?_
    rw [lintegral_map (f := fun q : ℝ × ℝ => ENNReal.ofReal q.1)
      (ENNReal.measurable_ofReal.comp measurable_fst) (hA_m.prodMk hU_m)]
    have hsep : ∀ p, ENNReal.ofReal (A p)
        = ENNReal.ofReal ((1 / 10000) * Real.exp 1)
          * ENNReal.ofReal (Real.exp ((2 / 5) * p.1 (.devRegimeParam x 2 (M p)))) := fun p => by
      dsimp only [A]; rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    simp_rw [hsep]
    rw [lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 2 m)
      (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      measurable_const hM_m
      (fun m θ₁ θ₂ ω hne' => Prod.ext rfl
        (hostRegime_eq_of_ne (by simp) (by simp) hne' (hτ_noG2 m θ₁ θ₂ ω hne'))) (2 / 5),
      lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [mul_assoc, ← Real.exp_add]
  calc _ ≤ ∫⁻ p, (ENNReal.ofReal (A p * |stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)|)
          + ENNReal.ofReal (Q p)) ∂unifiedMeasure := lintegral_mono hpt
    _ = (∫⁻ p, ENNReal.ofReal (A p * |stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)|)
            ∂unifiedMeasure) + (∫⁻ p, ENNReal.ofReal (Q p) ∂unifiedMeasure) :=
        lintegral_add_left hGP_m _
    _ ≤ ENNReal.ofReal ((1 / 10000) * Real.exp (1 + (2 / 5 : ℝ) ^ 2 / 2))
          + ENNReal.ofReal ((1 / 4000) * Real.exp ((1 / 2 : ℝ) ^ 2 / 2)) :=
        add_le_add hGP_int (le_of_eq hQ_int)
    _ = ENNReal.ofReal fpDevReportErrMean := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; rfl

/-- **Full-prior clock-wander Lipschitz expectation** (`∑ k : Fin 2, amp / time`,
`= fpHostWanderLipMean ≈ 2.45e-8 / s`). -/
theorem unified_hostWanderLip_lintegral_eq (h : H) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        (∑ k : Fin 2, PathSample.hostWanderAmp (extractHyper θ) h k
          / PathSample.hostWanderTime (extractHyper θ) h k) ∂hyperMeasure
      = ENNReal.ofReal fpHostWanderLipMean := by
  have hone : ∀ (k : Fin 2) (T : ℝ), 0 < T →
      (if k = 0 then Real.log 300 else Real.log 1200) = Real.log T →
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
          (PathSample.hostWanderAmp (extractHyper θ) h k
            / PathSample.hostWanderTime (extractHyper θ) h k) ∂hyperMeasure
        = ENNReal.ofReal ((1 / 200000) * (1 / T)
            * Real.exp ((2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) := fun k T hT hlog => by
    have hrew : ∀ θ : HyperSpace H R,
        ENNReal.ofReal (PathSample.hostWanderAmp (extractHyper θ) h k
            / PathSample.hostWanderTime (extractHyper θ) h k)
          = ENNReal.ofReal ((1 / 200000) * (1 / T))
            * (ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostWanderAmpG h k)))
              * ENNReal.ofReal (Real.exp ((-2 / 5) * θ (.hostWanderTimeG h k)))) := fun θ => by
      unfold PathSample.hostWanderAmp PathSample.hostWanderTime PathSample.logNorm
      rw [hlog, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
        / Real.exp (Real.log T + (2 / 5) * θ (.hostWanderTimeG h k)) = _
      rw [Real.exp_add (Real.log _), Real.exp_add (Real.log _),
        Real.exp_log (by norm_num), Real.exp_log hT, div_eq_mul_inv, mul_inv, ← Real.exp_neg]
      have hneg : -((2 / 5 : ℝ) * θ (.hostWanderTimeG h k))
          = (-2 / 5) * θ (.hostWanderTimeG h k) := by ring
      rw [hneg]; ring
    simp_rw [hrew]
    have hind : IndepFun (fun θ : HyperSpace H R => θ (.hostWanderAmpG h k))
        (fun θ : HyperSpace H R => θ (.hostWanderTimeG h k)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.hostWanderAmpG h k}) (T := {.hostWanderTimeG h k})
        (by rw [Set.disjoint_singleton_right]; simp)
        (f' := fun u => u ⟨.hostWanderAmpG h k, rfl⟩)
        (g' := fun v => v ⟨.hostWanderTimeG h k, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
    have hind' : IndepFun
        (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostWanderAmpG h k))))
        (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((-2 / 5) * θ (.hostWanderTimeG h k))))
        hyperMeasure :=
      hind.comp
        (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp ((2 / 5) * x)))
        (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp ((-2 / 5) * y)))
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_mul_of_indepFun (by fun_prop) (by fun_prop) hind',
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.hostWanderAmpG h k)) (2 / 5),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.hostWanderTimeG h k)) (-2 / 5),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    congr 1; congr 1; congr 1; ring
  have hsum : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (∑ k : Fin 2, PathSample.hostWanderAmp (extractHyper θ) h k
          / PathSample.hostWanderTime (extractHyper θ) h k)
        = ENNReal.ofReal (PathSample.hostWanderAmp (extractHyper θ) h 0
            / PathSample.hostWanderTime (extractHyper θ) h 0)
          + ENNReal.ofReal (PathSample.hostWanderAmp (extractHyper θ) h 1
            / PathSample.hostWanderTime (extractHyper θ) h 1) := fun θ => by
    rw [Fin.sum_univ_two]
    exact ENNReal.ofReal_add
      (div_nonneg (by unfold PathSample.hostWanderAmp; exact (PathSample.logNorm_pos _ _ _).le)
        (by unfold PathSample.hostWanderTime; exact (PathSample.logNorm_pos _ _ _).le))
      (div_nonneg (by unfold PathSample.hostWanderAmp; exact (PathSample.logNorm_pos _ _ _).le)
        (by unfold PathSample.hostWanderTime; exact (PathSample.logNorm_pos _ _ _).le))
  simp_rw [hsum]
  have hm0 : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (PathSample.hostWanderAmp (extractHyper θ) h 0
        / PathSample.hostWanderTime (extractHyper θ) h 0) := by
    unfold PathSample.hostWanderAmp PathSample.hostWanderTime PathSample.logNorm
    change Measurable fun θ : HyperSpace H R => ENNReal.ofReal
      (Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h 0))
        / Real.exp ((if (0 : Fin 2) = 0 then Real.log 300 else Real.log 1200)
          + (2 / 5) * θ (.hostWanderTimeG h 0)))
    fun_prop
  rw [lintegral_add_left hm0,
    hone 0 300 (by norm_num) (by simp),
    hone 1 1200 (by norm_num) (by rw [ite_eq_right (fun h => absurd h (by decide))]),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; unfold fpHostWanderLipMean; ring

/-- **Full-prior `targetSwRate` exact expectation** (`= fpTargetSwRateMean ≈ 0.00275 / s`). -/
theorem unified_targetSwRate_lintegral_eq :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ)) ∂hyperMeasure
      = ENNReal.ofReal fpTargetSwRateMean := by
  have hrew : ∀ θ : HyperSpace H R, ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ))
      = ENNReal.ofReal (1 / 600) * ENNReal.ofReal (Real.exp (1 * θ .swTargetRateG)) := fun θ => by
    unfold PathSample.targetSwRate PathSample.logNorm
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; change Real.exp (Real.log (1 / 600) + 1 * θ .swTargetRateG) = _
    rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
  simp_rw [hrew]
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp .swTargetRateG) 1,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; unfold fpTargetSwRateMean; norm_num

/-- **Full-prior `targetLatencyAt` exact expectation** (`= fpTargetLatMean ≈ 53.2 ms`) at any
measurable random time `τ` independent of `targetRegimeParam 0 _`. -/
theorem unified_targetLatencyAt_lintegral_eq {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .targetRegimeParam 0 m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) (τ p))
        ∂unifiedMeasure
      = ENNReal.ofReal fpTargetLatMean := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.targetRegime (extractHyper p.1) (τ p)
  have hM_m : Measurable M := fp_measurable_targetRegime hτ_m
  have hrew : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) (τ p))
        = ENNReal.ofReal (1 / 20)
          * ENNReal.ofReal (Real.exp ((7 / 20) * p.1 (.targetRegimeParam 0 (M p)))) := fun p => by
    unfold PathSample.targetLatencyAt PathSample.logNorm M
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    change Real.exp (Real.log (1 / 20) + (7 / 20) * p.1 (.targetRegimeParam 0
      (PathSample.targetRegime (extractHyper p.1) (τ p)))) = _
    rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
  simp_rw [hrew]
  rw [lintegral_unified_regimeExp_eq (c := fun m => .targetRegimeParam 0 m)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    measurable_const hM_m
    (fun m θ₁ θ₂ ω hne' => by
      have hM_eq : M (θ₁, ω) = M (θ₂, ω) := by
        unfold M PathSample.targetRegime PathSample.targetSwRate extractHyper extractHyperCoord
        dsimp only
        rw [hne' .swTargetCells (by simp), hne' .swTargetRateG (by simp), hτ_noG m θ₁ θ₂ ω hne']
      exact Prod.ext rfl hM_eq) (7 / 20),
    lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by norm_num)]
  rfl

/-- **Full-prior target-regime jump probability** over `[s, t]` (`s ≤ t`):
`unifiedMeasure {p | targetRegime θ s ≠ targetRegime θ t} ≤ ofReal (fpTargetSwRateMean * (t - s))`.
-/
theorem unified_targetSw_jump_prob_le {s t : Time} (hst : s ≤ t) :
    unifiedMeasure {p : UnifiedSpace H R |
        PathSample.targetRegime (extractHyper p.1) s
          ≠ PathSample.targetRegime (extractHyper p.1) t}
      ≤ ENNReal.ofReal (fpTargetSwRateMean * (t - s)) := by
  have hsub : {p : UnifiedSpace H R |
        PathSample.targetRegime (extractHyper p.1) s
          ≠ PathSample.targetRegime (extractHyper p.1) t}
      ⊆ {p : UnifiedSpace H R |
        0 < pausedPath (p.1 .swTargetCells) (PathSample.targetSwRate (extractHyper p.1) * t)
          - pausedPath (p.1 .swTargetCells) (PathSample.targetSwRate (extractHyper p.1) * s)} := by
    intro p hne
    change 0 < pausedPath (p.1 .swTargetCells) (PathSample.targetSwRate (extractHyper p.1) * t)
      - pausedPath (p.1 .swTargetCells) (PathSample.targetSwRate (extractHyper p.1) * s)
    have hle : pausedPath (p.1 .swTargetCells) (PathSample.targetSwRate (extractHyper p.1) * s)
        ≤ pausedPath (p.1 .swTargetCells) (PathSample.targetSwRate (extractHyper p.1) * t) :=
      pausedPath_monotone _ (mul_le_mul_of_nonneg_left hst (PathSample.logNorm_pos _ _ _).le)
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith
    · exfalso; apply hne
      unfold PathSample.targetRegime regimeIdx
      exact congrArg Int.floor heq
  refine (measure_mono hsub).trans ?_
  have hlam_m : Measurable fun p : UnifiedSpace H R =>
      PathSample.targetSwRate (extractHyper p.1) := by
    unfold PathSample.targetSwRate PathSample.logNorm extractHyper extractHyperCoord
    dsimp only; fun_prop
  have hind : IndepFun (fun p : UnifiedSpace H R => PathSample.targetSwRate (extractHyper p.1))
      (fun p : UnifiedSpace H R => p.1 .swTargetCells) unifiedMeasure :=
    indepFun_unified_hyperCoord .swTargetCells ⟨default⟩ hlam_m
      (fun θ₁ θ₂ ω hne' => by
        unfold PathSample.targetSwRate PathSample.logNorm extractHyper extractHyperCoord
        dsimp only; rw [hne' .swTargetRateG (by simp)])
  have hS : MeasurableSet {q : ℝ × Cells |
      0 < pausedPath q.2 (q.1 * t) - pausedPath q.2 (q.1 * s)} :=
    measurableSet_lt measurable_const
      ((measurable_pausedPath_uncurry.comp (measurable_snd.prodMk (measurable_fst.mul_const t))).sub
        (measurable_pausedPath_uncurry.comp (measurable_snd.prodMk (measurable_fst.mul_const s))))
  have hsw_m : Measurable fun p : UnifiedSpace H R => p.1 .swTargetCells :=
    (measurable_pi_apply (HyperCoord.swTargetCells : HyperCoord H R)).comp measurable_fst
  have hmap :=
    (indepFun_iff_map_prod_eq_prod_map_map hlam_m.aemeasurable hsw_m.aemeasurable).mp hind
  rw [(hasLaw_unified_hyperCoord .swTargetCells).map_eq] at hmap
  change unifiedMeasure.map (fun p : UnifiedSpace H R =>
      (PathSample.targetSwRate (extractHyper p.1), p.1 .swTargetCells))
    = (unifiedMeasure.map fun p : UnifiedSpace H R =>
        PathSample.targetSwRate (extractHyper p.1)).prod
        (cellsLaw 1 (Measure.dirac (1 : ℝ))) at hmap
  have hpre : {p : UnifiedSpace H R |
        0 < pausedPath (p.1 .swTargetCells) (PathSample.targetSwRate (extractHyper p.1) * t)
          - pausedPath (p.1 .swTargetCells) (PathSample.targetSwRate (extractHyper p.1) * s)}
      = (fun p => (PathSample.targetSwRate (extractHyper p.1), p.1 .swTargetCells)) ⁻¹'
          {q : ℝ × Cells | 0 < pausedPath q.2 (q.1 * t) - pausedPath q.2 (q.1 * s)} := rfl
  rw [hpre, ← Measure.map_apply (hlam_m.prodMk hsw_m) hS, hmap, Measure.prod_apply hS]
  have hae : ∀ᵐ lam ∂(unifiedMeasure.map fun p : UnifiedSpace H R =>
        PathSample.targetSwRate (extractHyper p.1)),
      0 ≤ lam := by
    rw [ae_map_iff hlam_m.aemeasurable measurableSet_Ici]
    exact Eventually.of_forall fun p => (PathSample.logNorm_pos _ _ _).le
  calc ∫⁻ lam, (cellsLaw 1 (Measure.dirac (1 : ℝ))) (Prod.mk lam ⁻¹' {q : ℝ × Cells |
            0 < pausedPath q.2 (q.1 * t) - pausedPath q.2 (q.1 * s)})
          ∂(unifiedMeasure.map fun p : UnifiedSpace H R =>
            PathSample.targetSwRate (extractHyper p.1))
      ≤ ∫⁻ lam, ENNReal.ofReal (lam * (t - s))
          ∂(unifiedMeasure.map fun p : UnifiedSpace H R =>
            PathSample.targetSwRate (extractHyper p.1)) := by
        refine lintegral_mono_ae (hae.mono fun lam hlam => ?_)
        have hab : lam * s ≤ lam * t := mul_le_mul_of_nonneg_left hst hlam
        have hdir : (Measure.dirac (1 : ℝ)) (Set.Iic 0) = 0 := by simp
        have hlaw_sub := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) hdir hab
        rw [NNReal.coe_one, one_mul] at hlaw_sub
        let c : ℝ≥0 := Real.toNNReal (lam * t - lam * s)
        have hpos_eq : (cellsLaw 1 (Measure.dirac (1 : ℝ))) {x : Cells |
              0 < pausedPath x (lam * t) - pausedPath x (lam * s)}
            = GenerativeWorld.pauseLaw c (Measure.dirac (1 : ℝ)) (Set.Ioi 0) := by
          have h1 := Measure.map_apply
            (f := fun ω : Cells => pausedPath ω (lam * t) - pausedPath ω (lam * s))
            ((measurable_pausedPath (lam * t)).sub (measurable_pausedPath (lam * s)))
            (measurableSet_Ioi (a := (0 : ℝ))) (μ := cellsLaw 1 (Measure.dirac (1 : ℝ)))
          rw [hlaw_sub.map_eq] at h1; exact h1.symm
        change (cellsLaw 1 (Measure.dirac (1 : ℝ))) {x : Cells |
            0 < pausedPath x (lam * t) - pausedPath x (lam * s)} ≤ _
        rw [hpos_eq]
        have : IsProbabilityMeasure (GenerativeWorld.pauseLaw c (Measure.dirac (1 : ℝ))) :=
          ⟨GenerativeWorld.pauseLaw_univ c (Measure.dirac (1 : ℝ))⟩
        have hzero := StreamingWorld.pauseLaw_singleton_zero (count := c) hdir
        calc GenerativeWorld.pauseLaw c (Measure.dirac (1 : ℝ)) (Set.Ioi 0)
            ≤ GenerativeWorld.pauseLaw c (Measure.dirac (1 : ℝ)) ({0}ᶜ) :=
              measure_mono fun x hx => ne_of_gt hx
          _ = 1 - GenerativeWorld.pauseLaw c (Measure.dirac (1 : ℝ)) {0} :=
              prob_compl_eq_one_sub (measurableSet_singleton 0)
          _ = ENNReal.ofReal (1 - Real.exp (-(c : ℝ))) := by
              rw [hzero, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
          _ ≤ ENNReal.ofReal (c : ℝ) :=
              ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(c : ℝ))])
          _ = ENNReal.ofReal (lam * (t - s)) := by
              congr 1; dsimp only [c]; rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)]; ring
    _ = ∫⁻ p, ENNReal.ofReal (PathSample.targetSwRate (extractHyper p.1) * (t - s))
          ∂unifiedMeasure := lintegral_map (by fun_prop) hlam_m
    _ = (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ))
            ∂hyperMeasure)
          * ENNReal.ofReal (t - s) := by
        have hts_m : Measurable fun θ : HyperSpace H R =>
            PathSample.targetSwRate (extractHyper θ) := by
          unfold PathSample.targetSwRate PathSample.logNorm extractHyper extractHyperCoord
          dsimp only; fun_prop
        have hts_e : Measurable fun θ : HyperSpace H R =>
            ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ)) :=
          ENNReal.measurable_ofReal.comp hts_m
        rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
          ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ) * (t - s)))
          (ENNReal.measurable_ofReal.comp (hts_m.mul_const _))]
        have hrew : ∀ θ : HyperSpace H R,
            ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ) * (t - s))
              = ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ))
                  * ENNReal.ofReal (t - s) :=
          fun θ => ENNReal.ofReal_mul (PathSample.logNorm_pos _ _ _).le
        simp_rw [hrew]
        rw [lintegral_mul_const _ hts_e]
    _ = ENNReal.ofReal (fpTargetSwRateMean * (t - s)) := by
        rw [unified_targetSwRate_lintegral_eq,
          ← ENNReal.ofReal_mul (by unfold fpTargetSwRateMean; positivity)]

/-- **Full-prior expected `|targetLatencyAt t - targetLatencyAt s|`** over `[s, t]` (`s ≤ t`):
at most `2 * fpTargetLatMean * fpTargetSwRateMean * (t - s)`. -/
theorem unified_targetLatency_jump_abs_lintegral_le {s t : Time} (hst : s ≤ t) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        |PathSample.targetLatencyAt (extractHyper p.1) t
          - PathSample.targetLatencyAt (extractHyper p.1) s| ∂unifiedMeasure
      ≤ ENNReal.ofReal (2 * fpTargetLatMean * fpTargetSwRateMean * (t - s)) := by
  let Ms : UnifiedSpace H R → ℤ := fun p => PathSample.targetRegime (extractHyper p.1) s
  let Mt : UnifiedSpace H R → ℤ := fun p => PathSample.targetRegime (extractHyper p.1) t
  have hMs_m : Measurable Ms := fp_measurable_targetRegime measurable_const
  have hMt_m : Measurable Mt := fp_measurable_targetRegime measurable_const
  let J : Set (UnifiedSpace H R) := {p | Ms p ≠ Mt p}
  have hJ_m : MeasurableSet J := (measurableSet_eq_fun hMs_m hMt_m).compl
  let I : UnifiedSpace H R → ℝ≥0∞ := Set.indicator J fun _ => 1
  have hI_m : Measurable I := measurable_const.indicator hJ_m
  have hpt : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal |PathSample.targetLatencyAt (extractHyper p.1) t
          - PathSample.targetLatencyAt (extractHyper p.1) s|
        ≤ I p * ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) t)
          + I p * ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) s) := fun p => by
    by_cases hne : p ∈ J
    · dsimp only [I]
      rw [Set.indicator_of_mem hne, one_mul, one_mul,
        ← ENNReal.ofReal_add (PathSample.targetLatencyAt_pos _ _).le
          (PathSample.targetLatencyAt_pos _ _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := PathSample.targetLatencyAt_pos (extractHyper p.1) t
      have h2 := PathSample.targetLatencyAt_pos (extractHyper p.1) s
      rw [abs_le]; constructor <;> linarith
    · have heq : Ms p = Mt p := not_not.mp hne
      have hlt_eq : PathSample.targetLatencyAt (extractHyper p.1) t
          = PathSample.targetLatencyAt (extractHyper p.1) s := by
        unfold PathSample.targetLatencyAt
        change PathSample.logNorm _ _ (p.1 (.targetRegimeParam 0 (Mt p)))
          = PathSample.logNorm _ _ (p.1 (.targetRegimeParam 0 (Ms p))); rw [heq]
      rw [hlt_eq, sub_self, abs_zero, ENNReal.ofReal_zero]; exact bot_le
  have hone : ∀ u : Time,
      ∫⁻ p : UnifiedSpace H R,
          I p * ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) u) ∂unifiedMeasure
        ≤ ENNReal.ofReal (fpTargetLatMean * fpTargetSwRateMean * (t - s)) := fun u => by
    let Mu : UnifiedSpace H R → ℤ := fun p => PathSample.targetRegime (extractHyper p.1) u
    have hMu_m : Measurable Mu := fp_measurable_targetRegime measurable_const
    have hrew : ∀ p, I p * ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) u)
        = (I p * ENNReal.ofReal (1 / 20))
          * ENNReal.ofReal (Real.exp ((7 / 20) * p.1 (.targetRegimeParam 0 (Mu p)))) := fun p => by
      unfold PathSample.targetLatencyAt PathSample.logNorm Mu
      rw [mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      congr 2; change Real.exp (Real.log (1 / 20) + (7 / 20) * p.1 (.targetRegimeParam 0 _)) = _
      rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
    simp_rw [hrew]
    rw [lintegral_unified_regimeExp_eq (c := fun m => .targetRegimeParam 0 m)
      (A := fun p => I p * ENNReal.ofReal (1 / 20))
      (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      (hI_m.mul_const _) hMu_m
      (fun m θ₁ θ₂ ω hne' => by
        have hreg : ∀ v, PathSample.targetRegime (extractHyper θ₁) v
            = PathSample.targetRegime (extractHyper θ₂) v := fun v => by
          unfold PathSample.targetRegime PathSample.targetSwRate extractHyper extractHyperCoord
          dsimp only; rw [hne' .swTargetCells (by simp), hne' .swTargetRateG (by simp)]
        have hI_eq : I (θ₁, ω) = I (θ₂, ω) := by
          have hiff : (θ₁, ω) ∈ J ↔ (θ₂, ω) ∈ J := by
            change PathSample.targetRegime (extractHyper θ₁) s
                ≠ PathSample.targetRegime (extractHyper θ₁) t
              ↔ PathSample.targetRegime (extractHyper θ₂) s
                ≠ PathSample.targetRegime (extractHyper θ₂) t
            rw [hreg s, hreg t]
          unfold I
          by_cases hm : (θ₁, ω) ∈ J
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mp hm)]
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.mpr hm)]
        exact Prod.ext (by rw [hI_eq]) (hreg u)) (7 / 20)]
    rw [lintegral_mul_const _ hI_m, lintegral_indicator hJ_m, setLIntegral_const, one_mul]
    calc unifiedMeasure J * ENNReal.ofReal (1 / 20)
            * ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) ^ 2 / 2))
        ≤ ENNReal.ofReal (fpTargetSwRateMean * (t - s)) * ENNReal.ofReal (1 / 20)
            * ENNReal.ofReal (Real.exp ((7 / 20 : ℝ) ^ 2 / 2)) := by
          gcongr; exact unified_targetSw_jump_prob_le hst
      _ = ENNReal.ofReal (fpTargetLatMean * fpTargetSwRateMean * (t - s)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (by unfold fpTargetSwRateMean; positivity)
              (sub_nonneg.mpr hst)),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by unfold fpTargetSwRateMean; positivity)
              (sub_nonneg.mpr hst)) (by norm_num))]
          congr 1; unfold fpTargetLatMean; ring
  have hm_t : Measurable fun p : UnifiedSpace H R =>
      I p * ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) t) :=
    hI_m.mul (ENNReal.measurable_ofReal.comp (measurable_targetLatencyAt t))
  calc _ ≤ ∫⁻ p, (I p * ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) t)
          + I p * ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) s))
          ∂unifiedMeasure := lintegral_mono hpt
    _ = (∫⁻ p, I p * ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) t)
            ∂unifiedMeasure)
          + (∫⁻ p, I p * ENNReal.ofReal (PathSample.targetLatencyAt (extractHyper p.1) s)
            ∂unifiedMeasure) := lintegral_add_left hm_t _
    _ ≤ ENNReal.ofReal (fpTargetLatMean * fpTargetSwRateMean * (t - s))
          + ENNReal.ofReal (fpTargetLatMean * fpTargetSwRateMean * (t - s)) :=
        add_le_add (hone t) (hone s)
    _ = ENNReal.ofReal (2 * fpTargetLatMean * fpTargetSwRateMean * (t - s)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by unfold fpTargetLatMean; positivity)
            (by unfold fpTargetSwRateMean; positivity)) (sub_nonneg.mpr hst))
          (mul_nonneg (mul_nonneg (by unfold fpTargetLatMean; positivity)
            (by unfold fpTargetSwRateMean; positivity)) (sub_nonneg.mpr hst))]
        congr 1; ring

end DeviceWanderTarget

end Unisono.Solutions.Adaptive.Unified
