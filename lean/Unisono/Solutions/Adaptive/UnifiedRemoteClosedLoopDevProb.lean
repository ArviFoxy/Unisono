/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedFullPriorDelays
public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopBridge
public import Unisono.Solutions.Adaptive.UnifiedMeasurable
public import Unisono.Spec.Models.UnifiedWorldLower
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Full-Prior Device, Host-Pause, Regime-Switch, and Hyperprior Bounds
(`UnifiedRemoteClosedLoopDevProb`)

Unconditional full-prior probability and expectation bounds over `unifiedMeasure` for all
non-network components feeding into `unifiedSolution_multihost_clamped_mute_count_le`
(`UnifiedRemoteClosedLoopBridge`):

1. **Section 1 (`GaussianAndExpTails`):** exact standard-Gaussian tail `fpGaussTail`, linear
   combination law `fp_hasLaw_gaussian_linear`, static hyperprior tails `fp_baseRtt_gt_prob_le`,
   `fp_hostWanderLip_gt_prob_le`, and `fp_targetLatencyAt_gt_prob_le`, plus the exact `unitExp`
   cover-function MGF `fp_unitExp_exp_cover_lintegral`.
2. **Section 2 (`CoordSplitAndHostPaused`):** coordinate-split freezing lemmas
   (`lintegral_unified_split_frozen_le`, `measure_unified_split_countable_le`), `toMeasurable`
   indicator-sum helper `lintegral_finset_sum_indicator_le`, clock/device coordinate predicates
   (`isClockDevHyperCoord`, `isClockDevDynCoord`), exact 4th-moment callback jitter bound
   `unified_devCbJitter_pow4_lintegral_le`, telescoping FIFO spill-in tail
   `unified_fifoMax_spill_prob_le`, universal pathwise `hostPaused` global-sum bounds
   (`hostPaused_busy_blocks_card_le`, `hostPaused_pos_blocks_card_le`), random-time `hostPaused`
   increment & jump bounds, and exact global xrun / capture-overflow expectations
   (`unified_xrun_count_lintegral_le`, `unified_source_unkept_count_lintegral_le`).
3. **Section 3 (`RegimeSwitchCounts`):** exact `pauseLaw c (Measure.dirac 1)` mean/integrality,
   `unified_targetSw_count_lintegral_le`, `unified_hostSw_count_lintegral_eq`, and the filtered
   bad-scale regime count `unified_hostRegime_badDevScale_lintegral_le`.
4. **Section 4 (`CoverSumChernoff`):** i.i.d. `unitExp` Chernoff tail
   `unified_devCb_cover_sum_prob_le`, dominated-convergence initial-backlog helper
   `tendsto_div_K_lintegral_min_zero`, and `unified_epochId_count_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ}

/-! ## Section 1: Exact Gaussian Tails, Static Hyperprior Tails, & `unitExp` Cover MGF -/

section GaussianAndExpTails

/-- Explicit elementary upper bound on `Φ(-a) = gaussianReal 0 1 (Set.Ioi a)`. -/
def fpGaussTail (a : ℝ) : ℝ :=
  if a ≤ 0 then 1 else min (1 / 2) (41 / 100 / a) * Real.exp (-(a ^ 2 / 2))

theorem fpGaussTail_nonneg (a : ℝ) : 0 ≤ fpGaussTail a := by
  unfold fpGaussTail; split_ifs with ha
  · norm_num
  · have hpos : 0 < a := lt_of_not_ge ha
    exact mul_nonneg (le_min (by norm_num) (by positivity)) (Real.exp_pos _).le

theorem fpGaussTail_le_one (a : ℝ) : fpGaussTail a ≤ 1 := by
  unfold fpGaussTail; split_ifs with ha
  · exact le_rfl
  · have hpos : 0 < a := lt_of_not_ge ha
    have h1 : min (1 / 2 : ℝ) (41 / 100 / a) ≤ 1 / 2 := min_le_left _ _
    have h2 : Real.exp (-(a ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg a])
    have h0 : 0 ≤ min (1 / 2 : ℝ) (41 / 100 / a) := le_min (by norm_num) (by positivity)
    nlinarith [Real.exp_pos (-(a ^ 2 / 2))]

private theorem fp_gaussianReal_Ioi_le_inv {a : ℝ} (ha : 0 < a) :
    gaussianReal 0 1 (Set.Ioi a) ≤ ENNReal.ofReal ((41 / 100 / a) * Real.exp (-(a ^ 2 / 2))) := by
  have hsqrt : (√(2 * Real.pi))⁻¹ ≤ 41 / 100 := by
    have h1 : (100 / 41 : ℝ) < √(2 * Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100 / 41)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [Real.pi_gt_three])
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioi]
  have hdom : ∀ x ∈ Set.Ioi a, gaussianPDF 0 1 x
      ≤ ENNReal.ofReal ((41 / 100 / a) * (x * Real.exp (-(x ^ 2 / 2)))) := fun x hx => by
    have hxa : a < x := hx
    rw [gaussianPDF, gaussianPDFReal]; refine ENNReal.ofReal_le_ofReal ?_
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hxa1 : 1 ≤ x / a := (one_le_div ha).mpr hxa.le
    rw [show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
    have h1 := mul_le_mul hsqrt hxa1 (by norm_num) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x ^ 2 / 2)).le
    linarith [show (41 / 100) * (x / a) * Real.exp (-x ^ 2 / 2)
      = 41 / 100 / a * (x * Real.exp (-x ^ 2 / 2)) by ring]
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
      ≤ ∫⁻ x in Set.Ioi a, ENNReal.ofReal ((41 / 100 / a) * (x * Real.exp (-(x ^ 2 / 2))))
          ∂volume := setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hdom)
    _ = ENNReal.ofReal (∫ x in Set.Ioi a, (41 / 100 / a) * (x * Real.exp (-(x ^ 2 / 2)))) :=
        (ofReal_integral_eq_lintegral_ofReal (hint_x.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
            have : 0 < x := lt_trans ha hx; positivity)).symm
    _ = ENNReal.ofReal ((41 / 100 / a) * Real.exp (-(a ^ 2 / 2))) := by
        rw [integral_const_mul, heval]

private theorem fp_gaussianReal_Ioi_le_half {a : ℝ} (ha : 0 ≤ a) :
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
  have hhalf : ∫⁻ u in Set.Ioi 0, gaussianPDF 0 1 u ∂volume = ENNReal.ofReal (1 / 2) := by
    have hsym : gaussianReal 0 1 (Set.Iio 0) = gaussianReal 0 1 (Set.Ioi 0) := by
      have hmap := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1); rw [neg_zero] at hmap
      have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext x; simp
      rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ioi, hmap]
    have hzero : gaussianReal 0 1 {0} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton 0),
        setLIntegral_measure_zero _ _ (by simp)]
    have hsum : gaussianReal 0 1 (Set.Iio 0) + gaussianReal 0 1 (Set.Ioi 0) = 1 := by
      have hunion : Set.Iio (0 : ℝ) ∪ Set.Ioi 0 = ({0} : Set ℝ)ᶜ := by
        ext x
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        exact lt_or_lt_iff_ne
      rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2) measurableSet_Ioi,
        hunion, prob_compl_eq_one_sub (measurableSet_singleton 0), hzero, tsub_zero]
    have h2 : gaussianReal 0 1 (Set.Ioi 0) = ENNReal.ofReal (1 / 2) := by
      rw [hsym] at hsum
      have heq : (2 : ℝ≥0∞) * gaussianReal 0 1 (Set.Ioi 0) = 1 := by rw [two_mul, hsum]
      have hmul : gaussianReal 0 1 (Set.Ioi 0) = 2⁻¹ := by
        calc gaussianReal 0 1 (Set.Ioi 0) = 2⁻¹ * (2 * gaussianReal 0 1 (Set.Ioi 0)) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
          _ = 2⁻¹ := by rw [heq, mul_one]
      rw [hmul, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        one_div]
    rwa [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioi] at h2
  rw [hhalf, mul_comm, ← ENNReal.ofReal_mul (by norm_num)] at h1
  exact h1

/-- Standard Gaussian upper tail bound `gaussianReal 0 1 (Set.Ioi a) ≤ ofReal (fpGaussTail a)`. -/
theorem fp_gaussianReal_Ioi_le (a : ℝ) :
    gaussianReal 0 1 (Set.Ioi a) ≤ ENNReal.ofReal (fpGaussTail a) := by
  unfold fpGaussTail; split_ifs with ha
  · rw [ENNReal.ofReal_one]; exact prob_le_one
  · have hpos : 0 < a := lt_of_not_ge ha
    rcases le_total (1 / 2 : ℝ) (41 / 100 / a) with hm | hm
    · rw [min_eq_left hm]; exact fp_gaussianReal_Ioi_le_half hpos.le
    · rw [min_eq_right hm]; exact fp_gaussianReal_Ioi_le_inv hpos

/-- Linear combination law for independent centered Gaussians with arbitrary variances `v₁, v₂`. -/
theorem fp_hasLaw_gaussian_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {v₁ v₂ : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v₁) P) (hY : HasLaw Y (gaussianReal 0 v₂) P)
    (hind : IndepFun X Y P) (a b : ℝ) :
    HasLaw (fun ω => a * X ω + b * Y ω)
      (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * v₁
        + NNReal.mk (b ^ 2) (sq_nonneg b) * v₂)) P := by
  have ha : HasLaw (fun ω => a * X ω)
      (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * v₁)) P := by
    refine ⟨hX.aemeasurable.const_mul a, ?_⟩
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v₁) a
    rw [mul_zero] at h1
    have hc : (fun ω => a * X ω) = (fun x => a * x) ∘ X := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul a).aemeasurable
      hX.aemeasurable, hX.map_eq, h1]
  have hb : HasLaw (fun ω => b * Y ω)
      (gaussianReal 0 (NNReal.mk (b ^ 2) (sq_nonneg b) * v₂)) P := by
    refine ⟨hY.aemeasurable.const_mul b, ?_⟩
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v₂) b
    rw [mul_zero] at h1
    have hc : (fun ω => b * Y ω) = (fun x => b * x) ∘ Y := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul b).aemeasurable
      hY.aemeasurable, hY.map_eq, h1]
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
    (v₁ := NNReal.mk (a ^ 2) (sq_nonneg a) * v₁) (v₂ := NNReal.mk (b ^ 2) (sq_nonneg b) * v₂)
  rw [add_zero] at hconv; exact hconv

/-- Upper tail bound for any centered Gaussian random variable with variance `v > 0`. -/
theorem fp_prob_gaussian_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (hX : HasLaw X (gaussianReal 0 v) P) (t : ℝ) :
    P {ω | t < X ω} ≤ ENNReal.ofReal (fpGaussTail (t / Real.sqrt (v : ℝ))) := by
  set s := Real.sqrt (v : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  have hsc : HasLaw (fun ω => X ω / s) (gaussianReal 0 1) P := by
    refine ⟨hX.aemeasurable.div_const s, ?_⟩
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) s⁻¹
    rw [mul_zero] at h1
    have hv1 : NNReal.mk (s⁻¹ ^ 2) (sq_nonneg s⁻¹) * v = 1 := by
      apply NNReal.eq; change (s⁻¹) ^ 2 * (v : ℝ) = 1
      rw [inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
    rw [hv1] at h1
    have hc : (fun ω => X ω / s) = (fun x => s⁻¹ * x) ∘ X :=
      funext fun ω => div_eq_inv_mul _ _
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul s⁻¹).aemeasurable
      hX.aemeasurable, hX.map_eq, h1]
  have hset : {ω | t < X ω} = (fun ω => X ω / s) ⁻¹' Set.Ioi (t / s) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi,
      div_lt_div_iff_of_pos_right hs]
  rw [hset, ← Measure.map_apply_of_aemeasurable hsc.aemeasurable measurableSet_Ioi, hsc.map_eq]
  exact fp_gaussianReal_Ioi_le (t / s)

/-- `xiNet h` is standard Gaussian `N(0, 1)` under `hyperMeasure`. -/
theorem fp_hasLaw_xiNet (h : H) :
    HasLaw (fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h)
      (gaussianReal 0 1) hyperMeasure := by
  have hind : IndepFun (fun θ : HyperSpace H R => θ .xiGlobalNet)
      (fun θ : HyperSpace H R => θ (.xiHostNet h)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet}) (T := {.xiHostNet h}) (by simp)
      (f' := fun u => u ⟨.xiGlobalNet, rfl⟩) (g' := fun v => v ⟨.xiHostNet h, rfl⟩)
      (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
  have hl := fp_hasLaw_gaussian_linear (hasLaw_hyperCoord_fp .xiGlobalNet)
    (hasLaw_hyperCoord_fp (.xiHostNet h)) hind (4 / 5) (3 / 5)
  have hv : NNReal.mk ((4 / 5 : ℝ) ^ 2) (sq_nonneg _) * 1
      + NNReal.mk ((3 / 5 : ℝ) ^ 2) (sq_nonneg _) * 1 = 1 := by
    apply NNReal.eq; change (4 / 5 : ℝ) ^ 2 * 1 + (3 / 5 : ℝ) ^ 2 * 1 = 1; norm_num
  rw [hv] at hl; exact hl

/-- Exact full-prior upper tail for `baseRtt i j` (`i ≠ j`):
`P(baseRtt i j > R) ≤ 2 * fpGaussTail (log (1000 * R) / √(23226 / 10000))`. -/
theorem fp_baseRtt_gt_prob_le [DecidableEq H] {i j : H} (hne : i ≠ j) {R_cut : ℝ} (hR : 0 < R_cut) :
    unifiedMeasure {p : UnifiedSpace H R |
        R_cut < PathSample.baseRtt (extractHyper p.1) i j}
      ≤ ENNReal.ofReal (2 * fpGaussTail (Real.log (1000 * R_cut) / Real.sqrt (23226 / 10000))) := by
  let z := pairOf i j hne
  let L : H → HyperSpace H R → ℝ := fun h θ =>
    (7 / 5) * PathSample.xiNet (extractHyper θ) h
      + (49 / 100) * θ (.xiPairRoute z) + (7 / 20) * θ (.pairBaseRttG z)
  have hL_tail : ∀ h : H, hyperMeasure {θ : HyperSpace H R | Real.log (1000 * R_cut) < L h θ}
      ≤ ENNReal.ofReal (fpGaussTail (Real.log (1000 * R_cut) / Real.sqrt (23226 / 10000))) := by
    intro h
    have hind1 : IndepFun (fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h)
        (fun θ : HyperSpace H R => θ (.xiPairRoute z)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet h}) (T := {.xiPairRoute z})
        (by simp)
        (f' := fun u => (4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
          + (3 / 5) * u ⟨.xiHostNet h, Or.inr rfl⟩)
        (g' := fun v => v ⟨.xiPairRoute z, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
    have hl1 := fp_hasLaw_gaussian_linear (fp_hasLaw_xiNet h)
      (hasLaw_hyperCoord_fp (.xiPairRoute z)) hind1 (7 / 5) (49 / 100)
    have hind2 : IndepFun
        (fun θ : HyperSpace H R => (7 / 5) * PathSample.xiNet (extractHyper θ) h
          + (49 / 100) * θ (.xiPairRoute z))
        (fun θ : HyperSpace H R => θ (.pairBaseRttG z)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet h, .xiPairRoute z})
        (T := {.pairBaseRttG z}) (by simp)
        (f' := fun u => (7 / 5) * ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet h, Or.inr (Or.inl rfl)⟩)
          + (49 / 100) * u ⟨.xiPairRoute z, Or.inr (Or.inr rfl)⟩)
        (g' := fun v => v ⟨.pairBaseRttG z, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
    have hl2_raw := fp_hasLaw_gaussian_linear hl1 (hasLaw_hyperCoord_fp (.pairBaseRttG z)) hind2
      1 (7 / 20)
    have hl2 : HasLaw (L h) (gaussianReal 0 ⟨23226 / 10000, by norm_num⟩) hyperMeasure := by
      have hL_eq : L h = fun θ => 1 * ((7 / 5) * PathSample.xiNet (extractHyper θ) h
          + (49 / 100) * θ (.xiPairRoute z)) + (7 / 20) * θ (.pairBaseRttG z) := by
        funext θ; dsimp only [L]; ring
      have hv : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg _)
            * (NNReal.mk ((7 / 5 : ℝ) ^ 2) (sq_nonneg _) * 1
              + NNReal.mk ((49 / 100 : ℝ) ^ 2) (sq_nonneg _) * 1)
          + NNReal.mk ((7 / 20 : ℝ) ^ 2) (sq_nonneg _) * 1 = ⟨23226 / 10000, by norm_num⟩ := by
        apply NNReal.eq
        change (1 : ℝ) ^ 2 * ((7 / 5) ^ 2 * 1 + (49 / 100) ^ 2 * 1) + (7 / 20) ^ 2 * 1
          = 23226 / 10000
        norm_num
      rw [hL_eq]; rw [hv] at hl2_raw; exact hl2_raw
    exact fp_prob_gaussian_gt (v := ⟨23226 / 10000, by norm_num⟩)
      (by change (0 : ℝ) < 23226 / 10000; norm_num) hl2 _
  have hsub : {p : UnifiedSpace H R | R_cut < PathSample.baseRtt (extractHyper p.1) i j}
      ⊆ {p | Real.log (1000 * R_cut) < L i p.1} ∪ {p | Real.log (1000 * R_cut) < L j p.1} := by
    intro p hgt
    have hgt' : R_cut < PathSample.baseRtt (extractHyper p.1) i j := hgt
    unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet at hgt'
    rw [dite_eq_right hne] at hgt'; dsimp only at hgt'
    have hlog : Real.log R_cut < Real.log (1 / 1000)
        + (7 / 5) * (max (PathSample.xiNet (extractHyper p.1) i)
            (PathSample.xiNet (extractHyper p.1) j) + (7 / 20) * p.1 (.xiPairRoute z))
        + (7 / 20) * p.1 (.pairBaseRttG z) := by
      rwa [← Real.exp_lt_exp, Real.exp_log hR]
    have hlog1000 : Real.log (1000 * R_cut) = Real.log R_cut - Real.log (1 / 1000) := by
      rw [Real.log_mul (by norm_num) hR.ne', Real.log_div one_ne_zero (by norm_num),
        Real.log_one]; ring
    rcases le_total (PathSample.xiNet (extractHyper p.1) i)
        (PathSample.xiNet (extractHyper p.1) j) with hle | hle
    · right; show Real.log (1000 * R_cut) < L j p.1
      rw [max_eq_right hle] at hlog; dsimp only [L]; linarith
    · left; show Real.log (1000 * R_cut) < L i p.1
      rw [max_eq_left hle] at hlog; dsimp only [L]; linarith
  have hlift : ∀ h : H, unifiedMeasure {p : UnifiedSpace H R | Real.log (1000 * R_cut) < L h p.1}
      = hyperMeasure {θ : HyperSpace H R | Real.log (1000 * R_cut) < L h θ} := fun h => by
    have hset : {p : UnifiedSpace H R | Real.log (1000 * R_cut) < L h p.1}
        = {θ : HyperSpace H R | Real.log (1000 * R_cut) < L h θ} ×ˢ Set.univ := by ext p; simp
    unfold unifiedMeasure; rw [hset, Measure.prod_prod, measure_univ, mul_one]
  calc unifiedMeasure {p | R_cut < PathSample.baseRtt (extractHyper p.1) i j}
      ≤ unifiedMeasure {p | Real.log (1000 * R_cut) < L i p.1}
          + unifiedMeasure {p | Real.log (1000 * R_cut) < L j p.1} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (fpGaussTail (Real.log (1000 * R_cut) / Real.sqrt (23226 / 10000)))
          + ENNReal.ofReal (fpGaussTail (Real.log (1000 * R_cut) / Real.sqrt (23226 / 10000))) := by
        rw [hlift i, hlift j]; exact add_le_add (hL_tail i) (hL_tail j)
    _ = ENNReal.ofReal (2 * fpGaussTail (Real.log (1000 * R_cut) / Real.sqrt (23226 / 10000))) := by
        rw [← ENNReal.ofReal_add (fpGaussTail_nonneg _) (fpGaussTail_nonneg _), two_mul]

/-- Exact full-prior upper tail for `hostWanderLip h`. -/
theorem fp_hostWanderLip_gt_prob_le (h : H) {L_cut : ℝ} (hL : 0 < L_cut) :
    unifiedMeasure {p : UnifiedSpace H R |
        L_cut < ∑ k : Fin 2, PathSample.hostWanderAmp (extractHyper p.1) h k
          / PathSample.hostWanderTime (extractHyper p.1) h k}
      ≤ ENNReal.ofReal (fpGaussTail (Real.log (30000000 * L_cut) / Real.sqrt (8 / 25))
          + fpGaussTail (Real.log (120000000 * L_cut) / Real.sqrt (8 / 25))) := by
  have hterm : ∀ (k : Fin 2) (T : ℝ), 0 < T →
      (if k = 0 then Real.log 300 else Real.log 1200) = Real.log T →
      hyperMeasure {θ : HyperSpace H R |
          L_cut / 2 < PathSample.hostWanderAmp (extractHyper θ) h k
            / PathSample.hostWanderTime (extractHyper θ) h k}
        ≤ ENNReal.ofReal (fpGaussTail (Real.log (100000 * T * L_cut) / Real.sqrt (8 / 25))) := by
    intro k T hT hlogT
    have hind : IndepFun (fun θ : HyperSpace H R => θ (.hostWanderAmpG h k))
        (fun θ : HyperSpace H R => θ (.hostWanderTimeG h k)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.hostWanderAmpG h k}) (T := {.hostWanderTimeG h k})
        (by rw [Set.disjoint_singleton_right]; simp)
        (f' := fun u => u ⟨.hostWanderAmpG h k, rfl⟩)
        (g' := fun v => v ⟨.hostWanderTimeG h k, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
    have hl_raw := fp_hasLaw_gaussian_linear (hasLaw_hyperCoord_fp (.hostWanderAmpG h k))
      (hasLaw_hyperCoord_fp (.hostWanderTimeG h k)) hind (2 / 5) (-2 / 5)
    have hl : HasLaw (fun θ : HyperSpace H R =>
          (2 / 5) * θ (.hostWanderAmpG h k) + (-2 / 5) * θ (.hostWanderTimeG h k))
        (gaussianReal 0 ⟨8 / 25, by norm_num⟩) hyperMeasure := by
      have hv : NNReal.mk ((2 / 5 : ℝ) ^ 2) (sq_nonneg _) * 1
          + NNReal.mk ((-2 / 5 : ℝ) ^ 2) (sq_nonneg _) * 1 = ⟨8 / 25, by norm_num⟩ := by
        apply NNReal.eq; change (2 / 5 : ℝ) ^ 2 * 1 + (-2 / 5 : ℝ) ^ 2 * 1 = 8 / 25; norm_num
      rw [hv] at hl_raw; exact hl_raw
    have hset : {θ : HyperSpace H R | L_cut / 2 < PathSample.hostWanderAmp (extractHyper θ) h k
          / PathSample.hostWanderTime (extractHyper θ) h k}
        ⊆ {θ : HyperSpace H R | Real.log (100000 * T * L_cut)
          < (2 / 5) * θ (.hostWanderAmpG h k) + (-2 / 5) * θ (.hostWanderTimeG h k)} := by
      intro θ hgt
      change L_cut / 2 < Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
        / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
          + (2 / 5) * θ (.hostWanderTimeG h k)) at hgt
      rw [hlogT, ← Real.exp_sub] at hgt
      have h1 : Real.log (L_cut / 2) < Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k)
          - (Real.log T + (2 / 5) * θ (.hostWanderTimeG h k)) := by
        rwa [← Real.exp_lt_exp, Real.exp_log (by positivity)]
      have h2 : Real.log (100000 * T * L_cut)
          = Real.log (L_cut / 2) - Real.log (1 / 200000) + Real.log T := by
        rw [Real.log_div hL.ne' two_ne_zero, Real.log_div one_ne_zero (by norm_num), Real.log_one,
          Real.log_mul (by positivity) hL.ne', Real.log_mul (by norm_num) hT.ne',
          show (200000 : ℝ) = 2 * 100000 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
        ring
      show Real.log (100000 * T * L_cut) < _
      linarith
    exact (measure_mono hset).trans
      (fp_prob_gaussian_gt (v := ⟨8 / 25, by norm_num⟩) (by change (0 : ℝ) < 8 / 25; norm_num) hl _)
  have hsub : {p : UnifiedSpace H R |
        L_cut < ∑ k : Fin 2, PathSample.hostWanderAmp (extractHyper p.1) h k
          / PathSample.hostWanderTime (extractHyper p.1) h k}
      ⊆ {p | L_cut / 2 < PathSample.hostWanderAmp (extractHyper p.1) h 0
            / PathSample.hostWanderTime (extractHyper p.1) h 0}
        ∪ {p | L_cut / 2 < PathSample.hostWanderAmp (extractHyper p.1) h 1
            / PathSample.hostWanderTime (extractHyper p.1) h 1} := by
    intro p hgt; change L_cut < _ at hgt; rw [Fin.sum_univ_two] at hgt
    by_cases h0 : L_cut / 2 < PathSample.hostWanderAmp (extractHyper p.1) h 0
        / PathSample.hostWanderTime (extractHyper p.1) h 0
    · exact Or.inl h0
    · right; show L_cut / 2 < _; linarith [not_lt.mp h0]
  have hlift : ∀ k : Fin 2,
      unifiedMeasure {p : UnifiedSpace H R |
          L_cut / 2 < PathSample.hostWanderAmp (extractHyper p.1) h k
            / PathSample.hostWanderTime (extractHyper p.1) h k}
        = hyperMeasure {θ : HyperSpace H R |
          L_cut / 2 < PathSample.hostWanderAmp (extractHyper θ) h k
            / PathSample.hostWanderTime (extractHyper θ) h k} := fun k => by
    have hset : {p : UnifiedSpace H R |
          L_cut / 2 < PathSample.hostWanderAmp (extractHyper p.1) h k
            / PathSample.hostWanderTime (extractHyper p.1) h k}
        = {θ : HyperSpace H R |
          L_cut / 2 < PathSample.hostWanderAmp (extractHyper θ) h k
            / PathSample.hostWanderTime (extractHyper θ) h k} ×ˢ Set.univ := by ext p; simp
    unfold unifiedMeasure; rw [hset, Measure.prod_prod, measure_univ, mul_one]
  calc unifiedMeasure _
      ≤ unifiedMeasure {p | L_cut / 2 < PathSample.hostWanderAmp (extractHyper p.1) h 0
            / PathSample.hostWanderTime (extractHyper p.1) h 0}
          + unifiedMeasure {p | L_cut / 2 < PathSample.hostWanderAmp (extractHyper p.1) h 1
            / PathSample.hostWanderTime (extractHyper p.1) h 1} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (fpGaussTail (Real.log (100000 * 300 * L_cut) / Real.sqrt (8 / 25)))
          + ENNReal.ofReal (fpGaussTail (Real.log (100000 * 1200 * L_cut) / Real.sqrt (8 / 25)))
        := by
        rw [hlift 0, hlift 1]
        exact add_le_add (hterm 0 300 (by norm_num) (by simp))
          (hterm 1 1200 (by norm_num) (by rw [ite_eq_right (by decide)]))
    _ = ENNReal.ofReal (fpGaussTail (Real.log (30000000 * L_cut) / Real.sqrt (8 / 25))
          + fpGaussTail (Real.log (120000000 * L_cut) / Real.sqrt (8 / 25))) := by
        rw [← ENNReal.ofReal_add (fpGaussTail_nonneg _) (fpGaussTail_nonneg _)]
        congr 1; norm_num

/-- The active target coordinate is still standard Gaussian at a measurable
time that ignores every individual target value. The switch index may depend
on the switch process and on this time. -/
theorem fp_activeTarget_hasLaw {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .targetRegimeParam 0 m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω)) :
    HasLaw (fun p : UnifiedSpace H R =>
      p.1 (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper p.1) (τ p))))
      (gaussianReal 0 1) unifiedMeasure := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.targetRegime (extractHyper p.1) (τ p)
  have hM_m : Measurable M := fp_measurable_targetRegime hτ_m
  let Z (m : ℤ) (p : UnifiedSpace H R) := p.1 (.targetRegimeParam 0 m)
  have hm (m : ℤ) : Measurable (Z m) :=
    (measurable_pi_apply (HyperCoord.targetRegimeParam 0 m : HyperCoord H R)).comp measurable_fst
  have hF : Measurable (fun q : ℤ × UnifiedSpace H R => Z q.1 q.2) :=
    measurable_from_prod_countable_right hm
  have hz : Measurable (fun p => Z (M p) p) := hF.comp (hM_m.prodMk measurable_id)
  refine ⟨hz.aemeasurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hz hA]
  have heq : (fun p => Z (M p) p) ⁻¹' A = ⋃ m : ℤ, M ⁻¹' {m} ∩ Z m ⁻¹' A := by
    ext p
    simp
  have hterm (m : ℤ) : unifiedMeasure (M ⁻¹' {m} ∩ Z m ⁻¹' A) =
      unifiedMeasure (M ⁻¹' {m}) * gaussianReal 0 1 A := by
    have hind : IndepFun M (fun p : UnifiedSpace H R => p.1 (.targetRegimeParam 0 m))
        unifiedMeasure :=
      indepFun_unified_hyperCoord (.targetRegimeParam 0 m) ⟨0⟩ hM_m fun θ₁ θ₂ ω hne' => by
        unfold M PathSample.targetRegime PathSample.targetSwRate extractHyper extractHyperCoord
        dsimp only
        rw [hne' .swTargetCells (by simp), hne' .swTargetRateG (by simp), hτ_noG m θ₁ θ₂ ω hne']
    have hlaw : HasLaw (Z m) (gaussianReal 0 1) unifiedMeasure :=
      hasLaw_unified_hyperCoord (.targetRegimeParam 0 m)
    rw [hind.measure_inter_preimage_eq_mul {m} A (measurableSet_singleton m) hA,
      ← Measure.map_apply (hm m) hA, hlaw.map_eq]
  have hdisj : Pairwise fun m₁ m₂ : ℤ => Disjoint (M ⁻¹' {m₁}) (M ⁻¹' {m₂}) :=
    fun _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.symm.trans h2)
  have hsum_one : ∑' m : ℤ, unifiedMeasure (M ⁻¹' {m}) = 1 := by
    rw [← measure_iUnion hdisj fun m => hM_m (measurableSet_singleton m)]
    have huniv : ⋃ m : ℤ, M ⁻¹' {m} = Set.univ := by ext p; simp
    rw [huniv, measure_univ]
  have hd : Pairwise fun i j : ℤ => Disjoint (M ⁻¹' {i} ∩ Z i ⁻¹' A) (M ⁻¹' {j} ∩ Z j ⁻¹' A) :=
    fun i j hne => (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [heq, measure_iUnion hd fun m => (hM_m (measurableSet_singleton m)).inter (hm m hA)]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, hsum_one, one_mul]

/-- Full-prior upper tail bound for `targetLatencyAt (τ p)` at ANY measurable random time `τ`
independent of `targetRegimeParam 0 _`. -/
theorem fp_targetLatencyAt_gt_prob_le {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .targetRegimeParam 0 m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω))
    {T_cap : ℝ} (hT : 0 < T_cap) :
    unifiedMeasure {p : UnifiedSpace H R |
        T_cap < PathSample.targetLatencyAt (extractHyper p.1) (τ p)}
      ≤ ENNReal.ofReal (fpGaussTail (Real.log (20 * T_cap) / (7 / 20))) := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.targetRegime (extractHyper p.1) (τ p)
  let z_cut : ℝ := Real.log (20 * T_cap) / (7 / 20)
  have hsub : {p : UnifiedSpace H R | T_cap < PathSample.targetLatencyAt (extractHyper p.1) (τ p)}
      ⊆ {p : UnifiedSpace H R | z_cut < p.1 (.targetRegimeParam 0 (M p))} := by
    intro p hgt
    change z_cut < p.1 (.targetRegimeParam 0 (M p))
    change T_cap < Real.exp (Real.log (1 / 20) + (7 / 20) * p.1 (.targetRegimeParam 0 (M p))) at hgt
    have h1 : Real.log T_cap < Real.log (1 / 20) + (7 / 20) * p.1 (.targetRegimeParam 0 (M p)) := by
      rwa [← Real.exp_lt_exp, Real.exp_log hT]
    have h2 : Real.log (20 * T_cap) = Real.log T_cap - Real.log (1 / 20) := by
      rw [Real.log_mul (by norm_num) hT.ne', Real.log_div one_ne_zero (by norm_num),
        Real.log_one]; ring
    dsimp only [z_cut]; rw [div_lt_iff₀ (by norm_num)]; linarith
  have hz := fp_activeTarget_hasLaw hτ_m hτ_noG
  refine (measure_mono hsub).trans ?_
  change unifiedMeasure ((fun p => p.1 (.targetRegimeParam 0 (M p))) ⁻¹' Set.Ioi z_cut) ≤ _
  rw [← Measure.map_apply_of_aemeasurable hz.aemeasurable measurableSet_Ioi, hz.map_eq]
  exact fp_gaussianReal_Ioi_le z_cut

/-- Number of blocks in a window covered by one callback jitter sample `c * max 0 z` above `δ`. -/
def devCoverFun (c δ D_eff z : ℝ) : ℝ :=
  if δ < c * max 0 z then 1 + (c * max 0 z - δ) / D_eff else 0

/-- Exact MGF `E[exp (t * devCoverFun c δ D_eff E)]` for `E ~ unitExp` (`t * c < D_eff`). -/
def devCoverMgf (c δ D_eff t : ℝ) : ℝ :=
  (1 - Real.exp (-(δ / c))) + Real.exp (-(δ / c)) * Real.exp t / (1 - t * c / D_eff)

theorem devCoverFun_nonneg {c δ D_eff : ℝ} (hD : 0 < D_eff) (z : ℝ) :
    0 ≤ devCoverFun c δ D_eff z := by
  unfold devCoverFun; split_ifs with h
  · have : 0 ≤ (c * max 0 z - δ) / D_eff := div_nonneg (by linarith) hD.le; linarith
  · exact le_rfl

theorem devCoverMgf_pos {c δ D_eff t : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) (hD : 0 < D_eff)
    (htc : t * c < D_eff) : 0 < devCoverMgf c δ D_eff t := by
  unfold devCoverMgf
  have h1 : 0 ≤ 1 - Real.exp (-(δ / c)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by have : 0 ≤ δ / c := div_nonneg hδ hc.le; linarith))
  have hden : 0 < 1 - t * c / D_eff := by rw [sub_pos, div_lt_one hD]; exact htc
  have h2 : 0 < Real.exp (-(δ / c)) * Real.exp t / (1 - t * c / D_eff) := by positivity
  linarith

/-- Exact Lebesgue integral of `exp (t * devCoverFun c δ D_eff z)` under `unitExp`. -/
theorem fp_unitExp_exp_cover_lintegral {c δ D_eff t : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (hD : 0 < D_eff) (htc : t * c < D_eff) :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (t * devCoverFun c δ D_eff z)) ∂unitExp
      = ENNReal.ofReal (devCoverMgf c δ D_eff t) := by
  set a := δ / c
  have ha0 : 0 ≤ a := div_nonneg hδ hc.le
  set β := 1 - t * c / D_eff
  have hβ : 0 < β := by dsimp only [β]; rw [sub_pos, div_lt_one hD]; exact htc
  have hcf_m : Measurable fun z : ℝ => devCoverFun c δ D_eff z := by
    unfold devCoverFun
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_lt measurable_const
      (measurable_const.mul (measurable_const.max measurable_id))
  have hf_m : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (t * devCoverFun c δ D_eff z)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul hcf_m))
  have hsplit : ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (t * devCoverFun c δ D_eff z)) ∂unitExp
      = (∫⁻ z in Set.Iic a, ENNReal.ofReal (Real.exp (t * devCoverFun c δ D_eff z)) ∂unitExp)
        + ∫⁻ z in Set.Ioi a, ENNReal.ofReal (Real.exp (t * devCoverFun c δ D_eff z)) ∂unitExp := by
    rw [← setLIntegral_univ, ← Set.Iic_union_Ioi (a := a),
      Measure.restrict_union (Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h2 h1)
        measurableSet_Ioi, lintegral_add_measure]
  rw [hsplit]
  have hleft : ∫⁻ z in Set.Iic a, ENNReal.ofReal (Real.exp (t * devCoverFun c δ D_eff z)) ∂unitExp
      = ENNReal.ofReal (1 - Real.exp (-a)) := by
    have hcon : Set.EqOn (fun z => ENNReal.ofReal (Real.exp (t * devCoverFun c δ D_eff z)))
        (fun _ => 1) (Set.Iic a) := fun z hz => by
      have hle : c * max 0 z ≤ δ := by
        have hza : max 0 z ≤ a := max_le ha0 hz
        calc c * max 0 z ≤ c * a := mul_le_mul_of_nonneg_left hza hc.le
          _ = δ := mul_div_cancel₀ δ hc.ne'
      unfold devCoverFun; dsimp only
      rw [ite_eq_right (not_lt.mpr hle), mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun measurableSet_Iic hcon, setLIntegral_const, one_mul]
    have hcompl : Set.Iic a = (Set.Ioi a)ᶜ := by ext x; simp
    rw [hcompl, prob_compl_eq_one_sub measurableSet_Ioi, unitExp_Ioi ha0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
  have hright : ∫⁻ z in Set.Ioi a, ENNReal.ofReal (Real.exp (t * devCoverFun c δ D_eff z)) ∂unitExp
      = ENNReal.ofReal (Real.exp (-a) * Real.exp t / β) := by
    have hcon : Set.EqOn (fun z => ENNReal.ofReal (Real.exp (t * devCoverFun c δ D_eff z)))
        (fun z => ENNReal.ofReal (Real.exp (t - t * δ / D_eff) * Real.exp ((t * c / D_eff) * z)))
        (Set.Ioi a) := fun z hz => by
      have hz0 : 0 < z := lt_of_le_of_lt ha0 hz
      have hgt : δ < c * max 0 z := by
        rw [max_eq_right hz0.le]
        calc δ = c * a := (mul_div_cancel₀ δ hc.ne').symm
          _ < c * z := mul_lt_mul_of_pos_left hz hc
      unfold devCoverFun; dsimp only
      rw [ite_eq_left hgt, max_eq_right hz0.le, ← Real.exp_add]
      congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcon, ← lintegral_indicator measurableSet_Ioi]
    unfold unitExp expMeasure gammaMeasure
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (show AEMeasurable (gammaPDF 1 1) volume from
        (measurable_gammaPDFReal 1 1).ennreal_ofReal.aemeasurable)
      ((by fun_prop : Measurable fun z : ℝ =>
        ENNReal.ofReal (Real.exp (t - t * δ / D_eff) * Real.exp ((t * c / D_eff) * z))
        ).indicator measurableSet_Ioi).aemeasurable]
    have hcon2 : ∀ z : ℝ, gammaPDF 1 1 z
          * (Set.Ioi a).indicator
              (fun z => ENNReal.ofReal (Real.exp (t - t * δ / D_eff)
                * Real.exp ((t * c / D_eff) * z))) z
        = (Set.Ioi a).indicator
            (fun z => ENNReal.ofReal (Real.exp (t - t * δ / D_eff) * Real.exp (-β * z))) z := by
      intro z; by_cases hz : z ∈ Set.Ioi a
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
        have hz0 : 0 ≤ z := le_trans ha0 (le_of_lt hz)
        rw [gammaPDF_of_nonneg hz0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
          one_mul, mul_one]
        rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp only [β]; ring
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
    simp_rw [Pi.mul_apply, hcon2]
    rw [lintegral_indicator measurableSet_Ioi]
    have hint : IntegrableOn (fun z : ℝ => Real.exp (-β * z)) (Set.Ioi a) volume :=
      integrableOn_exp_mul_Ioi (a := -β) (by linarith) a
    have heval : ∫ z in Set.Ioi a, Real.exp (-β * z) = Real.exp (-β * a) / β := by
      have hd : ∀ x ∈ Set.Ici a, HasDerivAt (fun u : ℝ => -(Real.exp (-β * u) / β))
          (Real.exp (-β * x)) x := fun x _ => by
        have h0 : HasDerivAt (fun u : ℝ => -β * u) (-β) x := by
          simpa using (hasDerivAt_id x).const_mul (-β)
        have h1 := (((Real.hasDerivAt_exp _).comp x h0).div_const β).neg
        exact h1.congr_deriv (by field_simp [hβ.ne'])
      have hlim : Tendsto (fun u : ℝ => -(Real.exp (-β * u) / β)) atTop (nhds 0) := by
        have hneg : Tendsto (fun u : ℝ => -β * u) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hβ tendsto_id)).congr
            fun u => by dsimp only [Function.comp_def, id_eq]; ring
        simpa using ((Real.tendsto_exp_atBot.comp hneg).div_const β).neg
      linarith [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => by positivity),
      integral_const_mul, heval]
    congr 1
    rw [mul_div_assoc', ← Real.exp_add, ← Real.exp_add]
    congr 2; dsimp only [β, a]; field_simp [hc.ne', hD.ne']; ring
  rw [hleft, hright, ← ENNReal.ofReal_add
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by positivity)]
  rfl

end GaussianAndExpTails

/-! ## Section 2: Coordinate-Split Freezing, Callback Jitter, `hostPaused` Global Sums, & Xruns -/

section CoordSplitAndHostPaused

/-- Measurability-free indicator-sum bound via `toMeasurable`. -/
theorem lintegral_finset_sum_indicator_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (S : ι → Set Ω) :
    ∫⁻ ω, (∑ i ∈ s, Set.indicator (S i) (1 : Ω → ℝ≥0∞) ω) ∂μ ≤ ∑ i ∈ s, μ (S i) := by
  calc ∫⁻ ω, (∑ i ∈ s, Set.indicator (S i) (1 : Ω → ℝ≥0∞) ω) ∂μ
      ≤ ∫⁻ ω, (∑ i ∈ s, Set.indicator (toMeasurable μ (S i)) (1 : Ω → ℝ≥0∞) ω) ∂μ :=
        lintegral_mono fun ω => Finset.sum_le_sum fun i _ =>
          Set.indicator_le_indicator_of_subset (subset_toMeasurable μ (S i))
            (fun _ => zero_le_one) ω
    _ = ∑ i ∈ s, ∫⁻ ω, Set.indicator (toMeasurable μ (S i)) (1 : Ω → ℝ≥0∞) ω ∂μ :=
        lintegral_finsetSum s fun i _ =>
          measurable_const.indicator (measurableSet_toMeasurable μ (S i))
    _ = ∑ i ∈ s, μ (S i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_indicator_one (measurableSet_toMeasurable μ (S i)), measure_toMeasurable]

/-- Product-of-products commutation equivalence `(α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ)`. -/
def prodProdProdCommEquiv {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] :
    ((α × β) × (γ × δ)) ≃ᵐ ((α × γ) × (β × δ)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private theorem measurePreserving_prodProdProdCommEquiv {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ)
    [IsProbabilityMeasure μα] [IsProbabilityMeasure μβ]
    [IsProbabilityMeasure μγ] [IsProbabilityMeasure μδ] :
    MeasurePreserving (prodProdProdCommEquiv (α := α) (β := β) (γ := γ) (δ := δ))
      ((μα.prod μβ).prod (μγ.prod μδ)) ((μα.prod μγ).prod (μβ.prod μδ)) := by
  refine ⟨prodProdProdCommEquiv.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun S₁ S₂ hS₁ hS₂ => ?_
  rw [Measure.map_apply prodProdProdCommEquiv.measurable (hS₁.prod hS₂)]
  have h1 : ((μα.prod μβ).prod (μγ.prod μδ))
        (prodProdProdCommEquiv ⁻¹' (S₁ ×ˢ S₂))
      = ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d,
          (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, c), (b, d))
          ∂μδ ∂μγ ∂μβ ∂μα := by
    have hm : Measurable fun p : (α × β) × (γ × δ) =>
        (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) (prodProdProdCommEquiv p) :=
      (measurable_const.indicator (hS₁.prod hS₂)).comp prodProdProdCommEquiv.measurable
    rw [← setLIntegral_one, ← lintegral_indicator (prodProdProdCommEquiv.measurable (hS₁.prod hS₂))]
    have hind : ∀ p : (α × β) × (γ × δ),
        (prodProdProdCommEquiv ⁻¹' (S₁ ×ˢ S₂)).indicator (fun _ => (1 : ℝ≥0∞)) p
          = (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) (prodProdProdCommEquiv p) := fun p => by
      by_cases hp : prodProdProdCommEquiv p ∈ S₁ ×ˢ S₂ <;> simp [hp]
    simp_rw [hind]
    rw [lintegral_prod _ hm.aemeasurable]
    refine (lintegral_prod _ (Measurable.lintegral_prod_right' hm).aemeasurable).trans ?_
    refine lintegral_congr fun a => lintegral_congr fun b => ?_
    exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have h2 : (μα.prod μγ) S₁ * (μβ.prod μδ) S₂
      = ∫⁻ a, ∫⁻ c, ∫⁻ b, ∫⁻ d,
          (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, c), (b, d))
          ∂μδ ∂μβ ∂μγ ∂μα := by
    have hm : Measurable fun q : (α × γ) × (β × δ) =>
        (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) q :=
      measurable_const.indicator (hS₁.prod hS₂)
    rw [← Measure.prod_prod, ← setLIntegral_one, ← lintegral_indicator (hS₁.prod hS₂)]
    rw [lintegral_prod _ hm.aemeasurable]
    refine (lintegral_prod _ (Measurable.lintegral_prod_right' hm).aemeasurable).trans ?_
    refine lintegral_congr fun a => lintegral_congr fun c => ?_
    exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [h1, h2]
  refine lintegral_congr fun a => ?_
  have hinner_m : Measurable fun q : γ × β =>
      ∫⁻ d, (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, q.1), (q.2, d)) ∂μδ := by
    have hm0 : Measurable fun x : (γ × β) × δ =>
        (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, x.1.1), (x.1.2, x.2)) :=
      (measurable_const.indicator (hS₁.prod hS₂)).comp
        ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact Measurable.lintegral_prod_right' hm0
  exact (lintegral_lintegral_swap (f := fun c b =>
    ∫⁻ d, (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, c), (b, d)) ∂μδ)
    hinner_m.aemeasurable).symm

/-- Coordinate-split equivalence of `UnifiedSpace H R` into `(Ph, Pd)`-coordinates and their
complement, measure-preserving for `unifiedMeasure`. -/
def unifiedSplitEquiv (Ph : HyperCoord H R → Prop) (Pd : DynCoord H R → Prop)
    [DecidablePred Ph] [DecidablePred Pd] :
    UnifiedSpace H R ≃ᵐ
      (((c : {c // Ph c}) → c.1.Val) × ((d : {d // Pd d}) → d.1.Val)) ×
      (((c : {c // ¬ Ph c}) → c.1.Val) × ((d : {d // ¬ Pd d}) → d.1.Val)) :=
  ((splitPiEquiv Ph HyperCoord.Val).prodCongr (splitPiEquiv Pd DynCoord.Val)).trans
    prodProdProdCommEquiv

theorem measurePreserving_unifiedSplitEquiv (Ph : HyperCoord H R → Prop) (Pd : DynCoord H R → Prop)
    [DecidablePred Ph] [DecidablePred Pd] :
    MeasurePreserving (unifiedSplitEquiv Ph Pd) unifiedMeasure
      (((Measure.infinitePi (fun c : {c // Ph c} => hyperCoordLaw c.1)).prod
          (Measure.infinitePi (fun d : {d // Pd d} => dynCoordLaw d.1))).prod
       ((Measure.infinitePi (fun c : {c // ¬ Ph c} => hyperCoordLaw c.1)).prod
          (Measure.infinitePi (fun d : {d // ¬ Pd d} => dynCoordLaw d.1)))) := by
  have h1 := measurePreserving_splitPiEquiv Ph (hyperCoordLaw (H := H) (R := R))
  have h2 := measurePreserving_splitPiEquiv Pd (dynCoordLaw (H := H) (R := R))
  exact (measurePreserving_prodProdProdCommEquiv _ _ _ _).comp (h1.prod h2)

/-- **Measurability-free coordinate-split freezing (`lintegral_unified_split_frozen_le`):**
if `τ` depends ONLY on `(Ph, Pd)`-coordinates and `F` depends ONLY on complement coordinates,
and `∀ a, ∫⁻ p, F p a ∂unifiedMeasure ≤ C`, then `∫⁻ p, F p (τ p) ∂unifiedMeasure ≤ C`! -/
theorem lintegral_unified_split_frozen_le {α : Type*}
    (Ph : HyperCoord H R → Prop) (Pd : DynCoord H R → Prop)
    [DecidablePred Ph] [DecidablePred Pd]
    {τ : UnifiedSpace H R → α} {F : UnifiedSpace H R → α → ℝ≥0∞} {C : ℝ≥0∞}
    (hτ_only : ∀ p₁ p₂, (∀ c, Ph c → p₁.1 c = p₂.1 c) → (∀ d, Pd d → p₁.2 d = p₂.2 d) →
      τ p₁ = τ p₂)
    (hF_comp : ∀ p₁ p₂ a, (∀ c, ¬ Ph c → p₁.1 c = p₂.1 c) → (∀ d, ¬ Pd d → p₁.2 d = p₂.2 d) →
      F p₁ a = F p₂ a)
    (hbd : ∀ a, ∫⁻ p : UnifiedSpace H R, F p a ∂unifiedMeasure ≤ C) :
    ∫⁻ p : UnifiedSpace H R, F p (τ p) ∂unifiedMeasure ≤ C := by
  let e := unifiedSplitEquiv Ph Pd
  let μU := (Measure.infinitePi (fun c : {c // Ph c} => hyperCoordLaw c.1)).prod
    (Measure.infinitePi (fun d : {d // Pd d} => dynCoordLaw d.1))
  let μV := (Measure.infinitePi (fun c : {c // ¬ Ph c} => hyperCoordLaw c.1)).prod
    (Measure.infinitePi (fun d : {d // ¬ Pd d} => dynCoordLaw d.1))
  have hmp : MeasurePreserving e unifiedMeasure (μU.prod μV) :=
    measurePreserving_unifiedSplitEquiv Ph Pd
  have hmp_symm : MeasurePreserving e.symm (μU.prod μV) unifiedMeasure :=
    hmp.symm e
  have : IsProbabilityMeasure μU := Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure μV := Measure.prod.instIsProbabilityMeasure _ _
  rw [← hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding]
  rw [lintegral_eq_nnreal]
  refine iSup₂_le fun g hg => ?_
  have hg_le : ∀ u v, (g (u, v) : ℝ≥0∞) ≤ F (e.symm (u, v)) (τ (e.symm (u, v))) := fun u v =>
    hg (u, v)
  have hmeas_g : Measurable fun q => (g q : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp g.measurable
  have hg_int : (g.map ENNReal.ofNNReal).lintegral (μU.prod μV)
      = ∫⁻ q, (g q : ℝ≥0∞) ∂(μU.prod μV) := (SimpleFunc.lintegral_eq_lintegral _ _).symm
  rw [hg_int, lintegral_prod _ hmeas_g.aemeasurable]
  have hinner : ∀ u, ∫⁻ v, (g (u, v) : ℝ≥0∞) ∂μV ≤ C := fun u => by
    have hne_v : Nonempty (((c : {c // ¬ Ph c}) → c.1.Val) × ((d : {d // ¬ Pd d}) → d.1.Val)) := by
      by_contra hempty
      have : IsEmpty (((c : {c // ¬ Ph c}) → c.1.Val) × ((d : {d // ¬ Pd d}) → d.1.Val)) :=
        not_nonempty_iff.mp hempty
      have h0 : μV Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
      exact one_ne_zero (measure_univ (μ := μV) ▸ h0)
    obtain ⟨v₀⟩ := hne_v
    set a := τ (e.symm (u, v₀))
    have hτ_eq : ∀ v, τ (e.symm (u, v)) = a := fun v =>
      hτ_only _ _
        (fun c hc => by
          change (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v.1) c
            = (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v₀.1) c
          simp [splitPiEquiv, hc])
        (fun d hd => by
          change (splitPiEquiv Pd DynCoord.Val).symm (u.2, v.2) d
            = (splitPiEquiv Pd DynCoord.Val).symm (u.2, v₀.2) d
          simp [splitPiEquiv, hd])
    have hF_indep : ∀ u' v, F (e.symm (u, v)) a = F (e.symm (u', v)) a := fun u' v =>
      hF_comp _ _ a
        (fun c hc => by
          change (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v.1) c
            = (splitPiEquiv Ph HyperCoord.Val).symm (u'.1, v.1) c
          simp [splitPiEquiv, hc])
        (fun d hd => by
          change (splitPiEquiv Pd DynCoord.Val).symm (u.2, v.2) d
            = (splitPiEquiv Pd DynCoord.Val).symm (u'.2, v.2) d
          simp [splitPiEquiv, hd])
    have hg_le_a : ∀ u' v, (g (u, v) : ℝ≥0∞) ≤ F (e.symm (u', v)) a := fun u' v => by
      rw [← hF_indep u' v, ← hτ_eq v]; exact hg_le u v
    calc ∫⁻ v, (g (u, v) : ℝ≥0∞) ∂μV
        = ∫⁻ _u', (∫⁻ v, (g (u, v) : ℝ≥0∞) ∂μV) ∂μU := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ q : _ × _, (g (u, q.2) : ℝ≥0∞) ∂(μU.prod μV) :=
          (lintegral_prod (fun q : _ × _ => (g (u, q.2) : ℝ≥0∞))
            (hmeas_g.comp (measurable_const.prodMk measurable_snd)).aemeasurable).symm
      _ ≤ ∫⁻ q, F (e.symm q) a ∂(μU.prod μV) := lintegral_mono fun q => hg_le_a q.1 q.2
      _ = ∫⁻ p, F p a ∂unifiedMeasure :=
          hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding (fun p => F p a)
      _ ≤ C := hbd a
  calc ∫⁻ u, ∫⁻ v, (g (u, v) : ℝ≥0∞) ∂μV ∂μU
      ≤ ∫⁻ _u, C ∂μU := lintegral_mono hinner
    _ = C := by rw [lintegral_const, measure_univ, mul_one]

/-- **Countable-index coordinate-split probability bound (`measure_unified_split_countable_le`):**
if `m : UnifiedSpace H R → ℤ` is measurable and depends ONLY on `(Ph, Pd)`-coordinates, and for
every `k : ℤ`, `Q k` depends ONLY on complement coordinates with `unifiedMeasure (Q k) ≤ C`, then
`unifiedMeasure {p | p ∈ Q (m p)} ≤ C` (ZERO measurability assumption on `Q k`!). -/
theorem measure_unified_split_countable_le
    (Ph : HyperCoord H R → Prop) (Pd : DynCoord H R → Prop)
    [DecidablePred Ph] [DecidablePred Pd]
    {m : UnifiedSpace H R → ℤ} {Q : ℤ → Set (UnifiedSpace H R)} {C : ℝ≥0∞}
    (hm_meas : Measurable m)
    (hm_only : ∀ p₁ p₂, (∀ c, Ph c → p₁.1 c = p₂.1 c) → (∀ d, Pd d → p₁.2 d = p₂.2 d) →
      m p₁ = m p₂)
    (hQ_comp : ∀ k p₁ p₂, (∀ c, ¬ Ph c → p₁.1 c = p₂.1 c) → (∀ d, ¬ Pd d → p₁.2 d = p₂.2 d) →
      (p₁ ∈ Q k ↔ p₂ ∈ Q k))
    (hbd : ∀ k, unifiedMeasure (Q k) ≤ C) :
    unifiedMeasure {p : UnifiedSpace H R | p ∈ Q (m p)} ≤ C := by
  let e := unifiedSplitEquiv Ph Pd
  let μU := (Measure.infinitePi (fun c : {c // Ph c} => hyperCoordLaw c.1)).prod
    (Measure.infinitePi (fun d : {d // Pd d} => dynCoordLaw d.1))
  let μV := (Measure.infinitePi (fun c : {c // ¬ Ph c} => hyperCoordLaw c.1)).prod
    (Measure.infinitePi (fun d : {d // ¬ Pd d} => dynCoordLaw d.1))
  have hmp : MeasurePreserving e unifiedMeasure (μU.prod μV) :=
    measurePreserving_unifiedSplitEquiv Ph Pd
  have : IsProbabilityMeasure μU := Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure μV := Measure.prod.instIsProbabilityMeasure _ _
  have hne_u : Nonempty (((c : {c // Ph c}) → c.1.Val) × ((d : {d // Pd d}) → d.1.Val)) := by
    by_contra hempty
    have : IsEmpty (((c : {c // Ph c}) → c.1.Val) × ((d : {d // Pd d}) → d.1.Val)) :=
      not_nonempty_iff.mp hempty
    have h0 : μU Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
    exact one_ne_zero (measure_univ (μ := μU) ▸ h0)
  have hne_v : Nonempty (((c : {c // ¬ Ph c}) → c.1.Val) × ((d : {d // ¬ Pd d}) → d.1.Val)) := by
    by_contra hempty
    have : IsEmpty (((c : {c // ¬ Ph c}) → c.1.Val) × ((d : {d // ¬ Pd d}) → d.1.Val)) :=
      not_nonempty_iff.mp hempty
    have h0 : μV Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
    exact one_ne_zero (measure_univ (μ := μV) ▸ h0)
  obtain ⟨u₀⟩ := hne_u; obtain ⟨v₀⟩ := hne_v
  let mU : _ → ℤ := fun u => m (e.symm (u, v₀))
  let QV : ℤ → Set _ := fun k => {v | e.symm (u₀, v) ∈ Q k}
  have hmU_eq : ∀ u v, m (e.symm (u, v)) = mU u := fun u v =>
    hm_only _ _
      (fun c hc => by
        change (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v.1) c
          = (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v₀.1) c
        simp [splitPiEquiv, hc])
      (fun d hd => by
        change (splitPiEquiv Pd DynCoord.Val).symm (u.2, v.2) d
          = (splitPiEquiv Pd DynCoord.Val).symm (u.2, v₀.2) d
        simp [splitPiEquiv, hd])
  have hQV_eq : ∀ k u v, e.symm (u, v) ∈ Q k ↔ v ∈ QV k := fun k u v =>
    hQ_comp k _ _
      (fun c hc => by
        change (splitPiEquiv Ph HyperCoord.Val).symm (u.1, v.1) c
          = (splitPiEquiv Ph HyperCoord.Val).symm (u₀.1, v.1) c
        simp [splitPiEquiv, hc])
      (fun d hd => by
        change (splitPiEquiv Pd DynCoord.Val).symm (u.2, v.2) d
          = (splitPiEquiv Pd DynCoord.Val).symm (u₀.2, v.2) d
        simp [splitPiEquiv, hd])
  have hcov : {p : UnifiedSpace H R | p ∈ Q (m p)}
      ⊆ ⋃ k : ℤ, e ⁻¹' ((mU ⁻¹' {k}) ×ˢ QV k) := by
    intro p hp
    rw [Set.mem_iUnion]; refine ⟨m p, ?_⟩
    have hpe : e.symm (e p) = p := e.symm_apply_apply p
    refine ⟨?_, ?_⟩
    · show mU (e p).1 = m p; rw [← hmU_eq (e p).1 (e p).2, Prod.mk.eta, hpe]
    · exact (hQV_eq (m p) (e p).1 (e p).2).mp (by rwa [Prod.mk.eta, hpe])
  have hQk_eq : ∀ k, unifiedMeasure (Q k) = μV (QV k) := fun k => by
    have hpre : Q k = e ⁻¹' (Set.univ ×ˢ QV k) := by
      ext p; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
      have hpe : e.symm (e p) = p := e.symm_apply_apply p
      have hiff := hQV_eq k (e p).1 (e p).2
      rw [Prod.mk.eta, hpe] at hiff; exact hiff
    rw [hpre, hmp.measure_preimage_emb e.measurableEmbedding, Measure.prod_prod, measure_univ,
      one_mul]
  have hmU_m : Measurable mU :=
    hm_meas.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hsum_one : ∑' k : ℤ, μU (mU ⁻¹' {k}) = 1 := by
    have hdisj : Pairwise fun k₁ k₂ : ℤ => Disjoint (mU ⁻¹' {k₁}) (mU ⁻¹' {k₂}) :=
      fun k₁ k₂ hne => Set.disjoint_left.mpr fun u (h1 : mU u = k₁) (h2 : mU u = k₂) =>
        hne (h1.symm.trans h2)
    rw [← measure_iUnion hdisj fun k => hmU_m (measurableSet_singleton k)]
    have huniv : ⋃ k : ℤ, mU ⁻¹' {k} = Set.univ := by ext u; simp
    rw [huniv, measure_univ]
  calc unifiedMeasure {p | p ∈ Q (m p)}
      ≤ ∑' k : ℤ, unifiedMeasure (e ⁻¹' ((mU ⁻¹' {k}) ×ˢ QV k)) :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ = ∑' k : ℤ, μU (mU ⁻¹' {k}) * μV (QV k) := by
        refine tsum_congr fun k => ?_
        rw [hmp.measure_preimage_emb e.measurableEmbedding, Measure.prod_prod]
    _ ≤ ∑' k : ℤ, μU (mU ⁻¹' {k}) * C :=
        tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (hQk_eq k ▸ hbd k) zero_le
    _ = C := by rw [ENNReal.tsum_mul_right, hsum_one, one_mul]

/-- Hyperparameter coordinates used exclusively by clocks and device oscillators. -/
def isClockDevHyperCoord : HyperCoord H R → Prop
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _ | .hostOffsetScaleG _
  | .devHostCouplingG _ | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _ => True
  | _ => False

/-- Dynamic coordinates used exclusively by clocks and device oscillators/startup staggers. -/
def isClockDevDynCoord : DynCoord H R → Prop
  | .devStartG _ | .hostOffsetG _ | .hostLogRateG _ | .hostWanderGP _ _
  | .devLogRateG _ | .devWanderGP _ _ => True
  | _ => False

theorem devTimeOf_clockDev_only (dep : Deployment H R) (x : Option (Fin R))
    {p₁ p₂ : UnifiedSpace H R} {t₀₁ t₀₂ a : Time}
    (hH : ∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c)
    (hD : ∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) (ht₀ : t₀₁ = t₀₂) :
    PathSample.devTimeOf (extractHyper p₁.1) (extractDyn p₁.2) dep x t₀₁ a
      = PathSample.devTimeOf (extractHyper p₂.1) (extractDyn p₂.2) dep x t₀₂ a := by
  subst ht₀
  have hlr : PathSample.devLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dep x
      = PathSample.devLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dep x := by
    funext t
    unfold PathSample.devLogRateAt PathSample.rawHostLogRateAt PathSample.ownDevLogRateAt
      PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.hostWanderTime
      PathSample.devSkewScale PathSample.devWanderAmp PathSample.devWanderTime
      extractHyper extractHyperCoord extractDyn extractDynCoord
    dsimp only
    rw [hH (.devHostCouplingG x) trivial, hH (.hostSkewScaleG _) trivial,
      hD (.hostLogRateG _) trivial, hH (.devSkewScaleG x) trivial, hD (.devLogRateG x) trivial]
    congr 1; congr 1
    · congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hH (.hostWanderAmpG _ k) trivial, hH (.hostWanderTimeG _ k) trivial,
        hD (.hostWanderGP _ k) trivial]
    · congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hH (.devWanderAmpG x k) trivial, hH (.devWanderTimeG x k) trivial,
        hD (.devWanderGP x k) trivial]
  unfold PathSample.devTimeOf; rw [hlr]

theorem captureAt_clockDev_only (dep : Deployment H R) (n : ℕ) {p₁ p₂ : UnifiedSpace H R}
    (hH : ∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c)
    (hD : ∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) :
    PathSample.captureAt (extractHyper p₁.1) (extractDyn p₁.2) dep n
      = PathSample.captureAt (extractHyper p₂.1) (extractDyn p₂.2) dep n :=
  devTimeOf_clockDev_only dep none hH hD rfl

theorem requestAt_clockDev_only (dep : Deployment H R) (r : Fin R) (b : ℕ)
    {p₁ p₂ : UnifiedSpace H R}
    (hH : ∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c)
    (hD : ∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) :
    PathSample.requestAt (extractHyper p₁.1) (extractDyn p₁.2) dep r b
      = PathSample.requestAt (extractHyper p₂.1) (extractDyn p₂.2) dep r b :=
  devTimeOf_clockDev_only dep (some (dep.device r)) hH hD
    (by unfold PathSample.devStartTime extractDyn extractDynCoord; dsimp only
        rw [hD (.devStartG (dep.device r)) trivial])

theorem hostPaused_clockDev_comp (h : H) {p₁ p₂ : UnifiedSpace H R}
    (hH : ∀ c, ¬ isClockDevHyperCoord c → p₁.1 c = p₂.1 c)
    (hD : ∀ d, ¬ isClockDevDynCoord d → p₁.2 d = p₂.2 d) :
    PathSample.hostPaused (extractHyper p₁.1) (extractDyn p₁.2) h
      = PathSample.hostPaused (extractHyper p₂.1) (extractDyn p₂.2) h := by
  have hsw : (extractHyper p₁.1) (.swHostCells h) = (extractHyper p₂.1) (.swHostCells h) := by
    simp [extractHyper, extractHyperCoord, hH (.swHostCells h) (by simp [isClockDevHyperCoord])]
  have hlam : PathSample.hostSwRate (extractHyper p₁.1) h
      = PathSample.hostSwRate (extractHyper p₂.1) h := by
    simp [PathSample.hostSwRate, extractHyper, extractHyperCoord,
      hH (.swHostRateG h) (by simp [isClockDevHyperCoord])]
  have hxiOs : PathSample.xiOs (extractHyper p₁.1) h = PathSample.xiOs (extractHyper p₂.1) h := by
    simp [PathSample.xiOs, extractHyper, extractHyperCoord,
      hH (.xiHostOs h) (by simp [isClockDevHyperCoord])]
  have hxiNet : PathSample.xiNet (extractHyper p₁.1) h
      = PathSample.xiNet (extractHyper p₂.1) h := by
    simp [PathSample.xiNet, extractHyper, extractHyperCoord,
      hH .xiGlobalNet (by simp [isClockDevHyperCoord]),
      hH (.xiHostNet h) (by simp [isClockDevHyperCoord])]
  have hgp : ∀ idx, PathSample.hostGP (extractHyper p₁.1) h idx
      = PathSample.hostGP (extractHyper p₂.1) h idx := fun idx => by
    funext t; unfold PathSample.hostGP extractHyper extractHyperCoord; dsimp only
    rw [hH (.hostModGP h idx) (by simp [isClockDevHyperCoord]),
      hH (.hostModTimeG h idx) (by simp [isClockDevHyperCoord])]
  have hbl : PathSample.hostBlockLoad (extractHyper p₁.1) h
      = PathSample.hostBlockLoad (extractHyper p₂.1) h := by
    funext m t k; unfold PathSample.hostBlockLoad
    rw [hxiOs, hxiNet, hgp 0, hgp 1]
    simp only [extractHyper, extractHyperCoord, id_eq,
      hH (.hostRegimeParam h 0 m) (by simp [isClockDevHyperCoord]),
      hH (.hostRegimeParam h 1 m) (by simp [isClockDevHyperCoord]),
      hH (.hostRegimeParam h 2 m) (by simp [isClockDevHyperCoord]),
      hH (.hostRegimeParam h 3 m) (by simp [isClockDevHyperCoord])]
  have hreg : ∀ idx m, (extractHyper p₁.1) (.hostRegimeParam h idx m)
      = (extractHyper p₂.1) (.hostRegimeParam h idx m) := fun idx m =>
    hH (.hostRegimeParam h idx m) (by simp [isClockDevHyperCoord])
  have hcell : ∀ ph m, (extractDyn p₁.2) (.hostPauseCells h ph m)
      = (extractDyn p₂.2) (.hostPauseCells h ph m) := fun ph m => by
    simp [extractDyn, extractDynCoord, hD (.hostPauseCells h ph m) (by simp [isClockDevDynCoord])]
  unfold PathSample.hostPaused PathSample.hostPauseWeight PathSample.hostPauseMean₁
    PathSample.hostPauseMean₂
  rw [hsw, hlam, hbl, hxiOs]; simp_rw [hreg, hcell]

private theorem hostPaused_mono (p : UnifiedSpace H R) (h : H) :
    Monotone (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) :=
  switchedCox_monotone _ _ _ _ _ _ _ _

private theorem hostPaused_tame (p : UnifiedSpace H R) (h : H) :
    GenerativeWorld.Tame (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) :=
  switchedCox_tame _ _ _ _ _ _ _ _

private theorem dp_measurable_hyperRegimeEval {Z : ℤ → HyperSpace H R → ℝ}
    (hZ : ∀ m, Measurable (Z m)) {M : UnifiedSpace H R → ℤ} (hM : Measurable M) :
    Measurable fun p : UnifiedSpace H R => Z (M p) p.1 := by
  have heq : (fun p : UnifiedSpace H R => Z (M p) p.1)
      = (fun q : ℤ × HyperSpace H R => Z q.1 q.2) ∘ fun p => (M p, p.1) := rfl
  rw [heq]
  exact (measurable_from_prod_countable_right hZ).comp (hM.prodMk measurable_fst)

/-- **Random-time `hostPaused` increment & jump bounds** for ANY clock/device random times
`t₀ ≤ t₁` with `t₁ - t₀ ≤ L` (`L ≥ 0`). -/
theorem unified_hostPaused_clockDev_inc_and_jump_le (h : H)
    {t₀ t₁ : UnifiedSpace H R → Time} {L : ℝ} (hL : 0 ≤ L)
    (_ht_le : ∀ p, t₀ p ≤ t₁ p) (ht_span : ∀ p, t₁ p - t₀ p ≤ L)
    (ht₀_m : Measurable t₀)
    (ht₀_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p)) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpHostPausedLoad * L))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p)
          < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)}
      ≤ ENNReal.ofReal (fpHostPausedRate * L)) := by
  classical
  constructor
  · have hmono : ∀ p, PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)
        - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p)
        ≤ PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p + L)
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p) := fun p => by
      have h1 : PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)
          ≤ PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p + L) :=
        hostPaused_mono p h (by linarith [ht_span p])
      linarith
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hmono p)).trans ?_
    exact lintegral_unified_split_frozen_le isClockDevHyperCoord isClockDevDynCoord
      (τ := t₀)
      (F := fun p s => ENNReal.ofReal
        (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (s + L)
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h s))
      ht₀_cd
      (fun p₁ p₂ s hH hD => by rw [hostPaused_clockDev_comp h hH hD])
      (fun s => by
        have hb := (unified_hostPaused_inc_and_jump_le (R := R) h (by linarith : s ≤ s + L)).1
        rw [add_sub_cancel_left] at hb; exact hb)
  · have heps : ∀ ε : ℝ, 0 < ε →
        unifiedMeasure {p : UnifiedSpace H R |
          PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p)
            < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)}
          ≤ ENNReal.ofReal (fpHostPausedRate * (L + ε)) := fun ε hε => by
      let m : UnifiedSpace H R → ℤ := fun p => Int.floor (t₀ p / ε)
      let Q : ℤ → Set (UnifiedSpace H R) := fun k =>
        {p | PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h ((k : ℝ) * ε)
          < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (((k : ℝ) + 1) * ε + L)}
      have hsub : {p : UnifiedSpace H R |
            PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p)
              < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)}
          ⊆ {p | p ∈ Q (m p)} := by
        intro p hlt
        show PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h ((m p : ℝ) * ε)
          < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (((m p : ℝ) + 1) * ε + L)
        have hfl1 : (m p : ℝ) * ε ≤ t₀ p := (le_div_iff₀ hε).mp (Int.floor_le (t₀ p / ε))
        have hfl2 : t₀ p < ((m p : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _)
        have h1 : PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h ((m p : ℝ) * ε)
            ≤ PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₀ p) :=
          hostPaused_mono p h hfl1
        have h2 : PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (t₁ p)
            ≤ PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (((m p : ℝ) + 1) * ε + L)
            := hostPaused_mono p h (by linarith [ht_span p])
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)
      refine (measure_mono hsub).trans ?_
      exact measure_unified_split_countable_le isClockDevHyperCoord isClockDevDynCoord
        (Int.measurable_floor.comp (ht₀_m.div_const ε))
        (fun p₁ p₂ hH hD => by dsimp only [m]; rw [ht₀_cd p₁ p₂ hH hD])
        (fun k p₁ p₂ hH hD => by
          change (PathSample.hostPaused (extractHyper p₁.1) (extractDyn p₁.2) h ((k : ℝ) * ε)
            < PathSample.hostPaused (extractHyper p₁.1) (extractDyn p₁.2) h
                (((k : ℝ) + 1) * ε + L))
            ↔ (PathSample.hostPaused (extractHyper p₂.1) (extractDyn p₂.2) h ((k : ℝ) * ε)
            < PathSample.hostPaused (extractHyper p₂.1) (extractDyn p₂.2) h
                (((k : ℝ) + 1) * ε + L))
          rw [hostPaused_clockDev_comp h hH hD])
        (fun k => by
          have hle : (k : ℝ) * ε ≤ ((k : ℝ) + 1) * ε + L := by linarith
          have hb := (unified_hostPaused_inc_and_jump_le (R := R) h hle).2
          have hdiff : ((k : ℝ) + 1) * ε + L - (k : ℝ) * ε = L + ε := by ring
          rw [hdiff] at hb; exact hb)
    have hnn : 0 ≤ fpHostPausedRate * L := mul_nonneg fpHostPausedRate_nonneg hL
    by_cases hr0 : fpHostPausedRate = 0
    · have h0 := heps 1 zero_lt_one; rw [hr0, zero_mul] at h0 ⊢; exact h0
    · have hrpos : 0 < fpHostPausedRate := lt_of_le_of_ne fpHostPausedRate_nonneg (Ne.symm hr0)
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      have hδr : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
      have h1 := heps ((δ : ℝ) / fpHostPausedRate) (div_pos hδr hrpos)
      refine h1.trans ?_
      have hmul : fpHostPausedRate * (L + (δ : ℝ) / fpHostPausedRate)
          = fpHostPausedRate * L + (δ : ℝ) := by field_simp [hrpos.ne']
      rw [hmul, ENNReal.ofReal_add hnn hδr.le, ENNReal.ofReal_coe_nnreal]

/-- Exact full-prior 4th-moment cap for `devCbJitter` (`≈ 3.482e-12 s⁴`). -/
def fpDevCbJitterPow4Mean : ℝ :=
  24 * (1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 8 * (1 / 2 : ℝ) ^ 2 + 8 * (2 / 5 : ℝ) ^ 2)

theorem fpDevCbJitterPow4Mean_nonneg : 0 ≤ fpDevCbJitterPow4Mean := by
  unfold fpDevCbJitterPow4Mean; positivity

/-- **Full-prior 4th-moment bound for `devCbJitter`** at any measurable random time `τ`
independent of `devRegimeParam x 0 _` and `devCbExp x b`. -/
theorem unified_devCbJitter_pow4_lintegral_le (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ)
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noExp : ∀ θ ω₁ ω₂, (∀ d ≠ .devCbExp x b, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevCbJitterPow4Mean := by
  let h := PathSample.devHost dep x
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let A : UnifiedSpace H R → ℝ := fun p =>
    (1 / 10000) * Real.exp (1 + (1 / 2) * p.1 (.xiHostOs h)
      + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))
  have hA_nn : ∀ p, 0 ≤ A p := fun p => by dsimp only [A]; positivity
  have hpt : ∀ p, PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4
      ≤ A p ^ 4 * (max 0 (p.2 (.devCbExp x b))) ^ 4 := fun p => by
    have h1 : PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p)
        ≤ A p * max 0 (p.2 (.devCbExp x b)) := by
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
    rw [← mul_pow]
    exact pow_le_pow_left₀ (PathSample.devCbJitter_nonneg ..) h1 4
  have hA4_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (A p ^ 4) := by
    have hos : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
    have hg := dp_measurable_hyperRegimeEval (Z := fun m θ => θ (.devRegimeParam x 0 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)) hM_m
    exact ENNReal.measurable_ofReal.comp
      ((((((hos.const_mul (1 / 2 : ℝ)).const_add (1 : ℝ)).add
        (hg.const_mul (2 / 5 : ℝ))).exp).const_mul (1 / 10000 : ℝ)).pow_const 4)
  have hE4_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4) :=
    (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4)).comp
      ((measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd)
  have hindE : IndepFun (fun p => ENNReal.ofReal (A p ^ 4))
      (fun p : UnifiedSpace H R => ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4))
      unifiedMeasure :=
    (indepFun_unified_dynCoord (.devCbExp x b) ⟨0⟩ hA4_m fun θ ω₁ ω₂ hne' => by
      dsimp only [A, M]; rw [hτ_noExp θ ω₁ ω₂ hne']).comp
      measurable_id (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4))
  calc ∫⁻ p, ENNReal.ofReal
          (PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4)
          ∂unifiedMeasure
      ≤ ∫⁻ p, ENNReal.ofReal (A p ^ 4) * ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4)
          ∂unifiedMeasure := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_mul (pow_nonneg (hA_nn p) 4)]
        exact ENNReal.ofReal_le_ofReal (hpt p)
    _ = (∫⁻ p, ENNReal.ofReal (A p ^ 4) ∂unifiedMeasure) * ENNReal.ofReal 24 := by
        rw [lintegral_mul_of_indepFun hA4_m hE4_m hindE]
        have hlaw := hasLaw_unified_dynCoord (H := H) (R := R) (.devCbExp x b)
        have hmD : Measurable fun p : UnifiedSpace H R => p.2 (.devCbExp x b) :=
          (measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd
        rw [← lintegral_map
          (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4)) hmD, hlaw.map_eq]
        change (∫⁻ p, ENNReal.ofReal (A p ^ 4) ∂unifiedMeasure)
          * (∫⁻ z : ℝ, ENNReal.ofReal ((max 0 z) ^ 4) ∂unitExp) = _
        rw [unitExp_lintegral_pow 4]; norm_num [Nat.factorial]
    _ = ((∫⁻ p, ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * p.1 (.xiHostOs h)))
            ∂unifiedMeasure) * ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) ^ 2 / 2)))
          * ENNReal.ofReal 24 := by
        congr 1
        have hsep : ∀ p, ENNReal.ofReal (A p ^ 4)
            = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * p.1 (.xiHostOs h)))
              * ENNReal.ofReal (Real.exp ((8 / 5) * p.1 (.devRegimeParam x 0 (M p)))) := fun p => by
          dsimp only [A]
          rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← Real.exp_natCast_mul, mul_assoc,
            ← Real.exp_add]
          congr 2; congr 1; push_cast; ring
        simp_rw [hsep]
        exact lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 0 m)
          (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
          (by have : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
                (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
              fun_prop) hM_m
          (fun m θ₁ θ₂ ω hne' => Prod.ext
            (by dsimp only; rw [hne' (.xiHostOs h) (by simp)])
            (by
              dsimp only [M]; unfold PathSample.hostRegime PathSample.hostSwRate extractHyper
                extractHyperCoord
              dsimp only
              rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp),
                hτ_noG m θ₁ θ₂ ω hne'])) (8 / 5)
    _ = ENNReal.ofReal fpDevCbJitterPow4Mean := by
        rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
          ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * θ (.xiHostOs h)))) (by fun_prop)]
        have h0 : ∀ θ : HyperSpace H R,
            ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * θ (.xiHostOs h)))
            = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp 4)
              * ENNReal.ofReal (Real.exp (2 * θ (.xiHostOs h))) := fun θ => by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
        simp_rw [h0]
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) 2,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc (1 / 10000 : ℝ) ^ 4 * Real.exp 4
              * Real.exp (2 ^ 2 / 2) * Real.exp ((8 / 5) ^ 2 / 2) * 24
            = 24 * (1 / 10000 : ℝ) ^ 4
              * (Real.exp 4 * Real.exp (2 ^ 2 / 2) * Real.exp ((8 / 5) ^ 2 / 2)) := by ring
          _ = 24 * (1 / 10000 : ℝ) ^ 4
              * Real.exp (4 + 2 ^ 2 / 2 + (8 / 5) ^ 2 / 2) := by
              rw [← Real.exp_add, ← Real.exp_add]
          _ = fpDevCbJitterPow4Mean := by
              unfold fpDevCbJitterPow4Mean; congr 2; ring

/-- Markov 4th-moment tail for `devCbJitter` at any independent random time `τ`. -/
private theorem unified_devCbJitter_pow4_prob_le (dep : Deployment H R) (x : Option (Fin R))
    (b : ℕ) {τ : UnifiedSpace H R → Time} {thr : ℝ} (hthr : 0 < thr)
    (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noExp : ∀ θ ω₁ ω₂, (∀ d ≠ .devCbExp x b, ω₁ d = ω₂ d) →
      τ (θ, ω₁) = τ (θ, ω₂)) :
    unifiedMeasure {p : UnifiedSpace H R |
        thr ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4}
      ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / thr) := by
  let h := PathSample.devHost dep x
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (τ p)
  have hM_m : Measurable M := fp_measurable_hostRegime h hτ_m
  let A : UnifiedSpace H R → ℝ := fun p =>
    (1 / 10000 : ℝ) * Real.exp (1 + (1 / 2) * p.1 (.xiHostOs h)
      + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))
  have hA_nn : ∀ p, 0 ≤ A p := fun p => by dsimp only [A]; positivity
  let U : UnifiedSpace H R → ℝ := fun p => A p ^ 4 * (max 0 (p.2 (.devCbExp x b))) ^ 4
  have hpt : ∀ p, PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4
      ≤ U p := fun p => by
    have h1 : PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p)
        ≤ A p * max 0 (p.2 (.devCbExp x b)) := by
      have hst := sigmoid_mul_tanh_le_one
        (-1 / 2 + (1 / 2) * (extractHyper p.1) (.devRegimeParam x 1 (M p)))
        (PathSample.devGP (extractHyper p.1) x 0 (τ p))
      refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      change Real.exp (Real.log (1 / 10000) + (1 / 2) * p.1 (.xiHostOs h)
          + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (extractHyper p.1) (.devRegimeParam x 1 (M p)))
          * Real.tanh (PathSample.devGP (extractHyper p.1) x 0 (τ p))) ≤ _
      dsimp only [A]
      rw [← Real.exp_add, show (1 / 10000 : ℝ) * Real.exp (1
            + (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))
          = Real.exp (Real.log (1 / 10000) + (1
            + (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 (M p)))) by
        rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.mpr (by linarith)
    dsimp only [U]; rw [← mul_pow]
    exact pow_le_pow_left₀ (PathSample.devCbJitter_nonneg ..) h1 4
  have hA4_m : Measurable fun p : UnifiedSpace H R => A p ^ 4 := by
    have hos : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
    have hg := dp_measurable_hyperRegimeEval (Z := fun m θ => θ (.devRegimeParam x 0 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)) hM_m
    exact (((((hos.const_mul (1 / 2 : ℝ)).const_add (1 : ℝ)).add
      (hg.const_mul (2 / 5 : ℝ))).exp).const_mul (1 / 10000 : ℝ)).pow_const 4
  have hE4_m : Measurable fun p : UnifiedSpace H R => (max 0 (p.2 (.devCbExp x b))) ^ 4 :=
    (by fun_prop : Measurable fun z : ℝ => (max 0 z) ^ 4).comp
      ((measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd)
  have hUm : Measurable U := hA4_m.mul hE4_m
  have hSm : MeasurableSet {p : UnifiedSpace H R | thr ≤ U p} :=
    measurableSet_le measurable_const hUm
  have hsub : {p : UnifiedSpace H R |
        thr ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (τ p) ^ 4}
      ⊆ {p : UnifiedSpace H R | thr ≤ U p} := fun p hp => hp.trans (hpt p)
  have hU_int : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (U p) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevCbJitterPow4Mean := by
    have hindE : IndepFun (fun p => ENNReal.ofReal (A p ^ 4))
        (fun p : UnifiedSpace H R => ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4))
        unifiedMeasure :=
      (indepFun_unified_dynCoord (.devCbExp x b) ⟨0⟩ hA4_m.ennreal_ofReal fun θ ω₁ ω₂ hne' => by
        dsimp only [A, M]; rw [hτ_noExp θ ω₁ ω₂ hne']).comp
        measurable_id (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4))
    calc ∫⁻ p, ENNReal.ofReal (U p) ∂unifiedMeasure
        = ∫⁻ p, ENNReal.ofReal (A p ^ 4) * ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4)
            ∂unifiedMeasure := by
          refine lintegral_congr fun p => ENNReal.ofReal_mul (pow_nonneg (hA_nn p) 4)
      _ = (∫⁻ p, ENNReal.ofReal (A p ^ 4) ∂unifiedMeasure) * ENNReal.ofReal 24 := by
          rw [lintegral_mul_of_indepFun hA4_m.ennreal_ofReal hE4_m.ennreal_ofReal hindE]
          congr 1
          have hlaw := hasLaw_unified_dynCoord (H := H) (R := R) (.devCbExp x b)
          have hmap : ∫⁻ p : UnifiedSpace H R,
                ENNReal.ofReal ((max 0 (p.2 (.devCbExp x b))) ^ 4) ∂unifiedMeasure
              = ∫⁻ z : ℝ, ENNReal.ofReal ((max 0 z) ^ 4) ∂unitExp := by
            rw [← lintegral_map
              (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal ((max 0 z) ^ 4))
              ((measurable_pi_apply (DynCoord.devCbExp x b : DynCoord H R)).comp measurable_snd),
              hlaw.map_eq]; rfl
          rw [hmap, unitExp_lintegral_pow 4]; norm_num
      _ = (∫⁻ p, ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * p.1 (.xiHostOs h)))
            ∂unifiedMeasure) * ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) ^ 2 / 2))
            * ENNReal.ofReal 24 := by
          congr 1
          have hsep : ∀ p : UnifiedSpace H R, ENNReal.ofReal (A p ^ 4)
              = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * p.1 (.xiHostOs h)))
                * ENNReal.ofReal (Real.exp ((8 / 5 : ℝ) * p.1 (.devRegimeParam x 0 (M p)))) := by
            intro p; dsimp only [A]
            rw [mul_pow, ← Real.exp_natCast_mul, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
              ← Real.exp_add]
            congr 2; congr 1; push_cast; ring
          simp_rw [hsep]
          exact lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 0 m)
            (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
            (by have : Measurable fun p : UnifiedSpace H R => p.1 (.xiHostOs h) :=
                  (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
                fun_prop) hM_m
            (fun m θ₁ θ₂ ω hne' => Prod.ext
              (by dsimp only; rw [hne' (.xiHostOs h) (by simp)])
              (by
                dsimp only [M]; unfold PathSample.hostRegime PathSample.hostSwRate extractHyper
                  extractHyperCoord
                dsimp only
                rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp),
                  hτ_noG m θ₁ θ₂ ω hne'])) (8 / 5)
      _ ≤ ENNReal.ofReal fpDevCbJitterPow4Mean := by
          rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
            ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * θ (.xiHostOs h))))
            (by fun_prop)]
          have h0 : ∀ θ : HyperSpace H R,
              ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp (4 + 2 * θ (.xiHostOs h)))
              = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 4 * Real.exp 4)
                * ENNReal.ofReal (Real.exp (2 * θ (.xiHostOs h))) := fun θ => by
            rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
          simp_rw [h0]
          rw [lintegral_const_mul _ (by fun_prop),
            lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) 2,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine le_of_eq (congrArg ENNReal.ofReal ?_)
          calc (1 / 10000 : ℝ) ^ 4 * Real.exp 4
                * Real.exp (2 ^ 2 / 2) * Real.exp ((8 / 5) ^ 2 / 2) * 24
              = 24 * (1 / 10000 : ℝ) ^ 4
                * (Real.exp 4 * Real.exp (2 ^ 2 / 2) * Real.exp ((8 / 5) ^ 2 / 2)) := by ring
            _ = 24 * (1 / 10000 : ℝ) ^ 4
                * Real.exp (4 + 2 ^ 2 / 2 + (8 / 5) ^ 2 / 2) := by
                rw [← Real.exp_add, ← Real.exp_add]
            _ = fpDevCbJitterPow4Mean := by
                unfold fpDevCbJitterPow4Mean; congr 2; ring
  have hmk : ENNReal.ofReal thr * unifiedMeasure {p : UnifiedSpace H R | thr ≤ U p}
      ≤ ENNReal.ofReal fpDevCbJitterPow4Mean := by
    calc ENNReal.ofReal thr * unifiedMeasure {p | thr ≤ U p}
        = ∫⁻ _p in {p | thr ≤ U p}, ENNReal.ofReal thr ∂unifiedMeasure := by rw [setLIntegral_const]
      _ ≤ ∫⁻ p in {p | thr ≤ U p}, ENNReal.ofReal (U p) ∂unifiedMeasure :=
          setLIntegral_mono' hSm fun p hp => ENNReal.ofReal_le_ofReal hp
      _ ≤ ∫⁻ p, ENNReal.ofReal (U p) ∂unifiedMeasure :=
          (lintegral_mono_set (Set.subset_univ _)).trans_eq (setLIntegral_univ _)
      _ ≤ ENNReal.ofReal fpDevCbJitterPow4Mean := hU_int
  have hne0 : ENNReal.ofReal thr ≠ 0 := (ENNReal.ofReal_pos.mpr hthr).ne'
  calc unifiedMeasure {p | thr ≤ _}
      ≤ unifiedMeasure {p | thr ≤ U p} := measure_mono hsub
    _ ≤ ENNReal.ofReal fpDevCbJitterPow4Mean / ENNReal.ofReal thr :=
        (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
          (by rwa [mul_comm])
    _ = ENNReal.ofReal (fpDevCbJitterPow4Mean / thr) := (ENNReal.ofReal_div_of_pos hthr).symm

/-- Elementary telescoping bound `∑_{d = 1}^{n} 1 / (δ + d * s)^4 ≤ 1 / (3 * s * δ^3)`. -/
private theorem sum_inv_pow4_le {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (n : ℕ) :
    ∑ d ∈ Finset.range n, (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4) ≤ 1 / (3 * s * δ ^ 3) := by
  have hstep : ∀ d : ℕ, 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4
      ≤ (1 / (3 * s)) * (1 / (δ + (d : ℝ) * s) ^ 3 - 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 3) := by
    intro d
    set a := δ + (d : ℝ) * s
    have ha : 0 < a := by dsimp only [a]; positivity
    have has : δ + ((d + 1 : ℕ) : ℝ) * s = a + s := by dsimp only [a]; push_cast; ring
    rw [has]
    have hpos1 : 0 < (a + s) ^ 4 := by positivity
    have hpos2 : 0 < a ^ 3 := by positivity
    have hpos3 : 0 < 3 * s := by positivity
    rw [div_sub_div _ _ hpos2.ne' (by positivity), one_mul, mul_one,
      div_mul_div_comm, one_mul, div_le_div_iff₀ hpos1 (by positivity)]
    have hL : 1 * (3 * s * (a ^ 3 * (a + s) ^ 3)) = (a + s) ^ 3 * (3 * s * a ^ 3) := by ring
    have hR : ((a + s) ^ 3 - a ^ 3) * (a + s) ^ 4
        = (a + s) ^ 3 * (3 * s * a ^ 3 + 6 * a ^ 2 * s ^ 2 + 4 * a * s ^ 3 + s ^ 4) := by ring
    rw [hL, hR]
    have hge : 3 * s * a ^ 3 ≤ 3 * s * a ^ 3 + 6 * a ^ 2 * s ^ 2 + 4 * a * s ^ 3 + s ^ 4 := by
      have : 0 ≤ 6 * a ^ 2 * s ^ 2 + 4 * a * s ^ 3 + s ^ 4 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left hge (by positivity)
  calc ∑ d ∈ Finset.range n, (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)
      ≤ ∑ d ∈ Finset.range n,
          ((1 / (3 * s)) * (1 / (δ + (d : ℝ) * s) ^ 3
            - 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 3)) :=
        Finset.sum_le_sum fun d _ => hstep d
    _ = (1 / (3 * s)) * ∑ d ∈ Finset.range n,
          (1 / (δ + (d : ℝ) * s) ^ 3 - 1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 3) := by
        rw [← Finset.mul_sum]
    _ = (1 / (3 * s)) * (1 / δ ^ 3 - 1 / (δ + (n : ℝ) * s) ^ 3) := by
        congr 1
        have htel := Finset.sum_range_sub' (fun d : ℕ => 1 / (δ + (d : ℝ) * s) ^ 3) n
        simpa using htel
    _ ≤ (1 / (3 * s)) * (1 / δ ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ 1 / (δ + (n : ℝ) * s) ^ 3 := by positivity
        linarith
    _ = 1 / (3 * s * δ ^ 3) := by ring

/-- **Telescoping FIFO spill-in probability bound (`unified_fifoMax_spill_prob_le`).** -/
theorem unified_fifoMax_spill_prob_le (dep : Deployment H R) (x : Option (Fin R))
    {tBase : UnifiedSpace H R → ℕ → Time} {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (htBase_noG : ∀ b m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      tBase (θ₁, ω) b = tBase (θ₂, ω) b)
    (htBase_noExp : ∀ b b' θ ω₁ ω₂, (∀ d ≠ .devCbExp x b', ω₁ d = ω₂ d) →
      tBase (θ, ω₁) b = tBase (θ, ω₂) b)
    (b₀ : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R |
        ∃ b' < b₀, tBase p b₀ + δ
          < tBase p b' + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
              dep x b' (tBase p b')}
      ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / (3 * (D * Real.exp (-maxClockLogRate)) * δ ^ 3))
      := by
  set s := D * Real.exp (-maxClockLogRate)
  have hs : 0 < s := mul_pos hD (Real.exp_pos _)
  have hcov : {p : UnifiedSpace H R | ∃ b' < b₀, tBase p b₀ + δ
        < tBase p b' + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
            dep x b' (tBase p b')}
      ⊆ ⋃ d ∈ Finset.range b₀, {p : UnifiedSpace H R |
          (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4
            ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
                dep x (b₀ - 1 - d) (tBase p (b₀ - 1 - d)) ^ 4} := by
    intro p ⟨b', hb', hgt⟩
    rw [Set.mem_iUnion₂]; refine ⟨b₀ - 1 - b', Finset.mem_range.mpr (by omega), ?_⟩
    have hbe : b₀ - 1 - (b₀ - 1 - b') = b' := by omega
    rw [hbe]
    have hst := htBase_step p (le_of_lt hb')
    have hdiff : ((b₀ : ℝ) - (b' : ℝ)) = ((b₀ - 1 - b' + 1 : ℕ) : ℝ) := by
      have : b' + (b₀ - 1 - b' + 1) = b₀ := by omega
      have hr : (b' : ℝ) + ((b₀ - 1 - b' + 1 : ℕ) : ℝ) = (b₀ : ℝ) := by exact_mod_cast this
      linarith
    have hge : δ + ((b₀ - 1 - b' + 1 : ℕ) : ℝ) * s
        ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b') := by
      rw [hdiff] at hst; dsimp only [s]; nlinarith
    exact pow_le_pow_left₀ (by positivity) hge 4
  have hterm : ∀ d ∈ Finset.range b₀,
      unifiedMeasure {p : UnifiedSpace H R | (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4
          ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
              dep x (b₀ - 1 - d) (tBase p (b₀ - 1 - d)) ^ 4}
        ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean * (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)) := by
    intro d _
    have hthr : 0 < (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4 := by positivity
    rw [mul_one_div]
    exact unified_devCbJitter_pow4_prob_le dep x (b₀ - 1 - d) hthr
      (htBase_m (b₀ - 1 - d)) (htBase_noG (b₀ - 1 - d)) (htBase_noExp (b₀ - 1 - d) (b₀ - 1 - d))
  have h4nn := fpDevCbJitterPow4Mean_nonneg
  calc unifiedMeasure _
      ≤ ∑ d ∈ Finset.range b₀, unifiedMeasure {p | (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4 ≤ _} :=
        (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ d ∈ Finset.range b₀,
          ENNReal.ofReal (fpDevCbJitterPow4Mean * (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (fpDevCbJitterPow4Mean
          * ∑ d ∈ Finset.range b₀, (1 / (δ + ((d + 1 : ℕ) : ℝ) * s) ^ 4)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => mul_nonneg h4nn (by positivity)),
          ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / (3 * s * δ ^ 3)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc fpDevCbJitterPow4Mean * ∑ d ∈ Finset.range b₀, _
            ≤ fpDevCbJitterPow4Mean * (1 / (3 * s * δ ^ 3)) :=
              mul_le_mul_of_nonneg_left (sum_inv_pow4_le hδ hs b₀) h4nn
          _ = fpDevCbJitterPow4Mean / (3 * s * δ ^ 3) := by ring

/-- Single-block FIFO pre-pause tail (`prePause b > tBase b + δ`): `d = 0` + spill-in `b' < b`. -/
theorem unified_fifoMax_gt_prob_le (dep : Deployment H R) (x : Option (Fin R))
    {tBase : UnifiedSpace H R → ℕ → Time} {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i)
    (htBase_noG : ∀ b m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 0 m, θ₁ c = θ₂ c) →
      tBase (θ₁, ω) b = tBase (θ₂, ω) b)
    (htBase_noExp : ∀ b b' θ ω₁ ω₂, (∀ d ≠ .devCbExp x b', ω₁ d = ω₂ d) →
      tBase (θ, ω₁) b = tBase (θ, ω₂) b)
    (b : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R |
        tBase p b + δ < StreamingWorld.fifoMax (fun b' => tBase p b'
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) b}
      ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / δ ^ 4
          + fpDevCbJitterPow4Mean / (3 * (D * Real.exp (-maxClockLogRate)) * δ ^ 3)) := by
  have hcov : {p : UnifiedSpace H R |
        tBase p b + δ < StreamingWorld.fifoMax (fun b' => tBase p b'
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) b}
      ⊆ {p | δ ^ 4 ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b
              (tBase p b) ^ 4}
        ∪ {p | ∃ b' < b, tBase p b + δ < tBase p b'
            + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
                dep x b' (tBase p b')} := by
    intro p hgt
    have hex : ∃ b' ≤ b, tBase p b + δ < tBase p b'
        + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b') := by
      by_contra hall; push Not at hall
      have hle : StreamingWorld.fifoMax (fun b' => tBase p b'
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b' (tBase p b')) b
          ≤ tBase p b + δ :=
        Finset.sup'_le _ _ fun b' hb' => hall b' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'))
      exact not_lt_of_ge hle hgt
    obtain ⟨b', hb', hgt'⟩ := hex
    rcases lt_or_eq_of_le hb' with hlt | rfl
    · exact Or.inr ⟨b', hlt, hgt'⟩
    · left; exact pow_le_pow_left₀ hδ.le (by linarith) 4
  have h0 : unifiedMeasure {p : UnifiedSpace H R |
        δ ^ 4 ≤ PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b
            (tBase p b) ^ 4}
      ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / δ ^ 4) :=
    unified_devCbJitter_pow4_prob_le dep x b (by positivity) (htBase_m b) (htBase_noG b)
      (htBase_noExp b b)
  have hsp := unified_fifoMax_spill_prob_le dep x hD hδ htBase_m htBase_step htBase_noG
    htBase_noExp b
  have h4nn := fpDevCbJitterPow4Mean_nonneg
  calc unifiedMeasure _
      ≤ unifiedMeasure _ + unifiedMeasure _ := (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (fpDevCbJitterPow4Mean / δ ^ 4)
        + ENNReal.ofReal (fpDevCbJitterPow4Mean / (3 * (D * Real.exp (-maxClockLogRate)) * δ ^ 3))
        := add_le_add h0 hsp
    _ = ENNReal.ofReal _ :=
        (ENNReal.ofReal_add (div_nonneg h4nn (by positivity))
          (div_nonneg h4nn (by positivity))).symm

private theorem backlog_nonneg_of_isBacklog {X : Time → ℝ} {t : Time}
    (hbl : IsBacklog X t (backlog X t)) : 0 ≤ backlog X t := by
  have h := hbl.1 ⟨t, le_rfl, rfl⟩; linarith

/-- Triangle bound for `backlog` under monotone `X`. -/
theorem backlog_add_le {X : Time → ℝ} (hXmono : Monotone X)
    (hbl : ∀ t, IsBacklog X t (backlog X t)) {t δ : ℝ} (hδ : 0 ≤ δ) :
    backlog X (t + δ) ≤ backlog X t + (X (t + δ) - X t) := by
  refine (hbl (t + δ)).2 ?_
  rintro y ⟨u, hu, rfl⟩
  by_cases hut : u ≤ t
  · have h1 : X t - X u - (t - u) ≤ backlog X t := (hbl t).1 ⟨u, hut, rfl⟩
    linarith
  · have hgt : t < u := lt_of_not_ge hut
    have hXu : X t ≤ X u := hXmono hgt.le
    have hbl0 : 0 ≤ backlog X t := backlog_nonneg_of_isBacklog (hbl t)
    linarith

/-- Deterministic upper bound `backlog (hostPaused h) t₀ ≤ handledAt (hostPaused h) pre₀ - t₀`
whenever `t₀ ≤ pre₀`. -/
theorem backlog_hostPaused_tBase0_le (h : H) (p : UnifiedSpace H R) {t₀ pre₀ : Time}
    (hle : t₀ ≤ pre₀) :
    backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) t₀
      ≤ handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) pre₀ - t₀ := by
  have hm := handledAt_mono (hostPaused_tame p h) (hostPaused_mono p h) hle
  unfold handledAt at hm ⊢; linarith

/-- **Universal pathwise `hostPaused` busy-block global sum (`hostPaused_busy_blocks_card_le`).** -/
theorem hostPaused_busy_blocks_card_le {X : Time → ℝ} (hXmono : Monotone X)
    (hbl : ∀ t, IsBacklog X t (backlog X t))
    {tBase : ℕ → Time} {D P_tol δ : ℝ} (hD : 0 < D) (hP : 0 < P_tol) (hδ : 0 ≤ δ)
    (htBase_step : ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase k - tBase i)
    (K : ℕ) :
    let s := min P_tol (D * Real.exp (-maxClockLogRate))
    (((Finset.range K).filter fun j => P_tol ≤ backlog X (tBase j + δ)).card : ℝ) * s
      ≤ backlog X (tBase 0) + (X (tBase K + δ + s) - X (tBase 0)) := by
  intro s
  have hs_pos : 0 < s := lt_min hP (mul_pos hD (Real.exp_pos _))
  set S := (Finset.range K).filter fun j => P_tol ≤ backlog X (tBase j + δ)
  let emb := S.orderEmbOfFin rfl
  let a : ℕ → Time := fun k => if hk : k < S.card then tBase (emb ⟨k, hk⟩ : ℕ) + δ else 0
  let c : ℕ → Time := fun k => a k + s
  have ha_mem : ∀ k (hk : k < S.card), (emb ⟨k, hk⟩ : ℕ) ∈ S := fun k hk =>
    Finset.orderEmbOfFin_mem S rfl ⟨k, hk⟩
  have hT : tBase 0 + δ ≤ tBase K + δ + s := by
    have h1 := htBase_step (Nat.zero_le K)
    rw [Nat.cast_zero, sub_zero] at h1
    have h2 : 0 ≤ Real.exp (-maxClockLogRate) * ((K : ℝ) * D) := by positivity
    linarith
  have hsum := pathwise_disjoint_busy_sum_le hXmono hbl hT (K := S.card) (a := a) (b := c)
    (fun k _ => by dsimp only [c]; linarith)
    (fun k hk => by
      dsimp only [a]; rw [dite_eq_left hk]
      have h1 := htBase_step (Nat.zero_le (emb ⟨k, hk⟩ : ℕ))
      rw [Nat.cast_zero, sub_zero] at h1
      have h2 : 0 ≤ Real.exp (-maxClockLogRate) * (((emb ⟨k, hk⟩ : ℕ) : ℝ) * D) := by positivity
      linarith)
    (fun k hk => by
      dsimp only [c, a]; rw [dite_eq_left hk]
      have hlt : (emb ⟨k, hk⟩ : ℕ) < K := Finset.mem_range.mp (Finset.mem_filter.mp (ha_mem k hk)).1
      have h1 := htBase_step (le_of_lt hlt)
      have h2 : 0 ≤ Real.exp (-maxClockLogRate) * (((K : ℝ) - ((emb ⟨k, hk⟩ : ℕ) : ℝ)) * D) := by
        have : ((emb ⟨k, hk⟩ : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlt.le
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) hD.le)
      linarith)
    (fun k hk1 => by
      have hk : k < S.card := by omega
      dsimp only [c, a]; rw [dite_eq_left hk, dite_eq_left hk1]
      have hlt : (emb ⟨k, hk⟩ : ℕ) < (emb ⟨k + 1, hk1⟩ : ℕ) := emb.strictMono (by simp)
      have h1 := htBase_step hlt.le
      have hge1 : (1 : ℝ) ≤ ((emb ⟨k + 1, hk1⟩ : ℕ) : ℝ) - ((emb ⟨k, hk⟩ : ℕ) : ℝ) := by
        have : (emb ⟨k, hk⟩ : ℕ) + 1 ≤ (emb ⟨k + 1, hk1⟩ : ℕ) := hlt
        have hr : ((emb ⟨k, hk⟩ : ℕ) : ℝ) + 1 ≤ ((emb ⟨k + 1, hk1⟩ : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      have h2 : s ≤ D * Real.exp (-maxClockLogRate) := min_le_right _ _
      nlinarith [Real.exp_pos (-maxClockLogRate)])
    (fun k hk => by
      dsimp only [c, a]; rw [dite_eq_left hk, add_sub_cancel_left]
      exact (min_le_left _ _).trans (Finset.mem_filter.mp (ha_mem k hk)).2)
  have hsum_eq : ∑ k ∈ Finset.range S.card, (c k - a k) = (S.card : ℝ) * s := by
    simp only [c, add_sub_cancel_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_eq] at hsum
  linarith [backlog_add_le hXmono hbl (t := tBase 0) hδ]

/-- **Universal pathwise `hostPaused` zero-backlog global sum
(`hostPaused_pos_blocks_card_le`).** -/
theorem hostPaused_pos_blocks_card_le {X : Time → ℝ} (hXmono : Monotone X)
    (hbl : ∀ t, IsBacklog X t (backlog X t))
    {tBase : ℕ → Time} {D δ : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ)
    (htBase_step : ∀ {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase k - tBase i)
    (K : ℕ) :
    let s := D * Real.exp (-maxClockLogRate)
    (((Finset.range K).filter fun j => 0 < backlog X (tBase j + δ)).card : ℝ) * s
      ≤ s
        + s * (((Finset.range K).filter fun j =>
            0 < j ∧ X (tBase (j - 1) + δ) < X (tBase j + δ)).card : ℝ)
        + backlog X (tBase 0) + (X (tBase K + δ) - X (tBase 0)) := by
  intro s
  have hs_pos : 0 < s := mul_pos hD (Real.exp_pos _)
  set S_all := (Finset.range K).filter fun j => 0 < backlog X (tBase j + δ)
  set S_jmp := (Finset.range K).filter fun j => 0 < j ∧ X (tBase (j - 1) + δ) < X (tBase j + δ)
  set S_car := (Finset.range K).filter fun j =>
    0 < j ∧ X (tBase (j - 1) + δ) = X (tBase j + δ) ∧ 0 < backlog X (tBase j + δ)
  have hsub : S_all ⊆ {0} ∪ S_jmp ∪ S_car := by
    intro j hj
    obtain ⟨hjr, hpos⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
    by_cases hj0 : j = 0
    · exact Or.inl (Or.inl hj0)
    · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      have hst := htBase_step (Nat.sub_le j 1)
      have hmono : X (tBase (j - 1) + δ) ≤ X (tBase j + δ) := by
        apply hXmono
        have hge : 0 ≤ Real.exp (-maxClockLogRate) * (((j : ℝ) - ((j - 1 : ℕ) : ℝ)) * D) := by
          have : (j - 1 : ℕ) ≤ j := Nat.sub_le j 1
          have hr : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast this
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) hD.le)
        linarith
      rcases lt_or_eq_of_le hmono with hlt | heq
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hjr, hj_pos, hlt⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨hjr, hj_pos, heq, hpos⟩)
  have hcard : S_all.card ≤ 1 + S_jmp.card + S_car.card := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le ({0} : Finset ℕ) S_jmp
    simp only [Finset.card_singleton] at h2; omega
  have hcar_bl : ∀ j ∈ S_car, s ≤ backlog X (tBase (j - 1) + δ) := by
    intro j hj
    obtain ⟨_, hj_pos, heq, hpos⟩ := Finset.mem_filter.mp hj
    have hst := htBase_step (Nat.sub_le j 1)
    have hdiff : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
      have : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
      have hr : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
      linarith
    rw [hdiff, one_mul] at hst
    have hstep : s ≤ tBase j - tBase (j - 1) := by dsimp only [s]; linarith
    have hbl_j := hbl (tBase j + δ)
    have hbl_prev := hbl (tBase (j - 1) + δ)
    by_contra hlt; push Not at hlt
    have hle0 : backlog X (tBase j + δ) ≤ 0 := by
      refine hbl_j.2 ?_
      rintro y ⟨u, hu, rfl⟩
      by_cases hup : u ≤ tBase (j - 1) + δ
      · have hprev_u : X (tBase (j - 1) + δ) - X u - (tBase (j - 1) + δ - u)
            ≤ backlog X (tBase (j - 1) + δ) := hbl_prev.1 ⟨u, hup, rfl⟩
        linarith
      · have hgt : tBase (j - 1) + δ < u := lt_of_not_ge hup
        have hXu1 : X (tBase (j - 1) + δ) ≤ X u := hXmono hgt.le
        have hXu2 : X u ≤ X (tBase j + δ) := hXmono hu
        linarith
    linarith
  let emb := S_car.orderEmbOfFin rfl
  let a : ℕ → Time := fun k => if hk : k < S_car.card then tBase ((emb ⟨k, hk⟩ : ℕ) - 1) + δ else 0
  let c : ℕ → Time := fun k => a k + s
  have ha_mem : ∀ k (hk : k < S_car.card), (emb ⟨k, hk⟩ : ℕ) ∈ S_car := fun k hk =>
    Finset.orderEmbOfFin_mem S_car rfl ⟨k, hk⟩
  have hT : tBase 0 + δ ≤ tBase K + δ := by
    have h1 := htBase_step (Nat.zero_le K)
    rw [Nat.cast_zero, sub_zero] at h1
    have h2 : 0 ≤ Real.exp (-maxClockLogRate) * ((K : ℝ) * D) := by positivity
    linarith
  have hsum := pathwise_disjoint_busy_sum_le hXmono hbl hT (K := S_car.card) (a := a) (b := c)
    (fun k _ => by dsimp only [c]; linarith)
    (fun k hk => by
      dsimp only [a]; rw [dite_eq_left hk]
      have h1 := htBase_step (Nat.zero_le ((emb ⟨k, hk⟩ : ℕ) - 1))
      rw [Nat.cast_zero, sub_zero] at h1
      have h2 : 0 ≤ Real.exp (-maxClockLogRate) * ((((emb ⟨k, hk⟩ : ℕ) - 1 : ℕ) : ℝ) * D) := by
        positivity
      linarith)
    (fun k hk => by
      dsimp only [c, a]; rw [dite_eq_left hk]
      have hm := Finset.mem_filter.mp (ha_mem k hk)
      have hlt : (emb ⟨k, hk⟩ : ℕ) < K := Finset.mem_range.mp hm.1
      have h1 := htBase_step (show (emb ⟨k, hk⟩ : ℕ) - 1 ≤ K by omega)
      have hge1 : (1 : ℝ) ≤ (K : ℝ) - (((emb ⟨k, hk⟩ : ℕ) - 1 : ℕ) : ℝ) := by
        have : (emb ⟨k, hk⟩ : ℕ) - 1 + 1 ≤ K := by omega
        have hr : (((emb ⟨k, hk⟩ : ℕ) - 1 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
        linarith
      dsimp only [s]; nlinarith [Real.exp_pos (-maxClockLogRate)])
    (fun k hk1 => by
      have hk : k < S_car.card := by omega
      dsimp only [c, a]; rw [dite_eq_left hk, dite_eq_left hk1]
      have hpos1 := (Finset.mem_filter.mp (ha_mem k hk)).2.1
      have hpos2 := (Finset.mem_filter.mp (ha_mem (k + 1) hk1)).2.1
      have hlt : (emb ⟨k, hk⟩ : ℕ) < (emb ⟨k + 1, hk1⟩ : ℕ) := emb.strictMono (by simp)
      have hle : (emb ⟨k, hk⟩ : ℕ) - 1 < (emb ⟨k + 1, hk1⟩ : ℕ) - 1 := by omega
      have h1 := htBase_step hle.le
      have hge1 : (1 : ℝ) ≤ (((emb ⟨k + 1, hk1⟩ : ℕ) - 1 : ℕ) : ℝ)
          - (((emb ⟨k, hk⟩ : ℕ) - 1 : ℕ) : ℝ) := by
        have : (emb ⟨k, hk⟩ : ℕ) - 1 + 1 ≤ (emb ⟨k + 1, hk1⟩ : ℕ) - 1 := hle
        have hr : (((emb ⟨k, hk⟩ : ℕ) - 1 : ℕ) : ℝ) + 1
            ≤ (((emb ⟨k + 1, hk1⟩ : ℕ) - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      dsimp only [s]; nlinarith [Real.exp_pos (-maxClockLogRate)])
    (fun k hk => by
      dsimp only [c, a]; rw [dite_eq_left hk, add_sub_cancel_left]
      exact hcar_bl _ (ha_mem k hk))
  have hsum_eq : ∑ k ∈ Finset.range S_car.card, (c k - a k) = (S_car.card : ℝ) * s := by
    simp only [c, add_sub_cancel_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_eq] at hsum
  have hcard_r : (S_all.card : ℝ) ≤ 1 + (S_jmp.card : ℝ) + (S_car.card : ℝ) := by
    exact_mod_cast hcard
  have hbl_add := backlog_add_le hXmono hbl (t := tBase 0) hδ
  nlinarith

/-- Helper: expectation of `#{j < K | P_tol ≤ backlog (hostPaused h) (tBase j + δ)}` using ANY
measurable upper bound `f₀` on `backlog (hostPaused h) (tBase 0)` (such as `handed 0 - tBase 0`
or `asked r 0 - tBase 0`). -/
theorem unified_hostPaused_busy_blocks_lintegral_le (h : H)
    {tBase : UnifiedSpace H R → ℕ → Time} {f₀ : UnifiedSpace H R → ℝ}
    {D P_tol δ : ℝ} (hD : 0 < D) (hP : 0 < P_tol) (hδ : 0 ≤ δ)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i
      ∧ tBase p k - tBase p i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (hf₀_m : Measurable f₀)
    (hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
      (tBase p 0) ≤ f₀ p)
    (K : ℕ) :
    let s := min P_tol (D * Real.exp (-maxClockLogRate))
    ∫⁻ p : UnifiedSpace H R,
        ((((Finset.range K).filter fun j =>
            P_tol ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
              (tBase p j + δ)).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) ∂unifiedMeasure)
        + ENNReal.ofReal (fpHostPausedLoad * (Real.exp maxClockLogRate * ((K : ℝ) * D) + δ + s)
            / s) := by
  intro s
  have hs : 0 < s := lt_min hP (mul_pos hD (Real.exp_pos _))
  have hpt : ∀ p : UnifiedSpace H R,
      ((((Finset.range K).filter fun j =>
          P_tol ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
            (tBase p j + δ)).card : ℕ) : ℝ≥0∞)
      ≤ ENNReal.ofReal (min (K : ℝ) (f₀ p / s))
        + ENNReal.ofReal ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
              (tBase p K + δ + s)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s) := by
    intro p
    set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
    have hcard_leK : (((Finset.range K).filter fun j => P_tol ≤ backlog X (tBase p j + δ)).card : ℝ)
        ≤ (K : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hbb := hostPaused_busy_blocks_card_le (X := X) (hostPaused_mono p h)
      (fun t => isBacklog_backlog (hostPaused_tame p h) (hostPaused_mono p h) t)
      hD hP hδ (fun hik => (htBase_step p hik).1) K
    have hle_div : (((Finset.range K).filter fun j => P_tol ≤ backlog X (tBase p j + δ)).card : ℝ)
        ≤ f₀ p / s + (X (tBase p K + δ + s) - X (tBase p 0)) / s := by
      have h1 : backlog X (tBase p 0) / s ≤ f₀ p / s := div_le_div_of_nonneg_right (hf₀_ge p) hs.le
      have h2 : (((Finset.range K).filter fun j => P_tol ≤ backlog X (tBase p j + δ)).card : ℝ)
          ≤ backlog X (tBase p 0) / s + (X (tBase p K + δ + s) - X (tBase p 0)) / s := by
        rw [← add_div, le_div_iff₀ hs]; exact hbb
      linarith
    have hinc_nn : 0 ≤ (X (tBase p K + δ + s) - X (tBase p 0)) / s := by
      refine div_nonneg (sub_nonneg.mpr (hostPaused_mono p h ?_)) hs.le
      have h0 := (htBase_step p (Nat.zero_le K)).1
      rw [Nat.cast_zero, sub_zero] at h0
      have : 0 ≤ Real.exp (-maxClockLogRate) * ((K : ℝ) * D) := by positivity
      linarith
    have hbl_nn : 0 ≤ min (K : ℝ) (f₀ p / s) :=
      le_min (Nat.cast_nonneg K) (div_nonneg ((backlog_nonneg_of_isBacklog
        (isBacklog_backlog (hostPaused_tame p h) (hostPaused_mono p h) _)).trans (hf₀_ge p))
        hs.le)
    have hcomb : (((Finset.range K).filter fun j => P_tol ≤ backlog X (tBase p j + δ)).card : ℝ)
        ≤ min (K : ℝ) (f₀ p / s) + (X (tBase p K + δ + s) - X (tBase p 0)) / s := by
      rcases le_total (K : ℝ) (f₀ p / s) with hle | hle
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hle]; exact hle_div
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add hbl_nn hinc_nn]
    exact ENNReal.ofReal_le_ofReal hcomb
  have hinc := (unified_hostPaused_clockDev_inc_and_jump_le h
    (t₀ := fun p => tBase p 0) (t₁ := fun p => tBase p K + δ + s)
    (L := Real.exp maxClockLogRate * ((K : ℝ) * D) + δ + s) (by positivity)
    (fun p => by
      have h0 := (htBase_step p (Nat.zero_le K)).1
      rw [Nat.cast_zero, sub_zero] at h0
      have : 0 ≤ Real.exp (-maxClockLogRate) * ((K : ℝ) * D) := by positivity
      linarith)
    (fun p => by
      have h0 := (htBase_step p (Nat.zero_le K)).2
      simp only [Nat.cast_zero, sub_zero] at h0; linarith)
    (htBase_m 0) (htBase_cd 0)).1
  have hdiv_int : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p K + δ + s)
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpHostPausedLoad * (Real.exp maxClockLogRate * ((K : ℝ) * D) + δ + s)
          / s) := by
    have hrew : ∀ p : UnifiedSpace H R, ENNReal.ofReal
          ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p K + δ + s)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s)
        = ENNReal.ofReal s⁻¹ * ENNReal.ofReal
            (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p K + δ + s)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) :=
      fun p => by
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal s⁻¹ * _
        ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (fpHostPausedLoad
            * (Real.exp maxClockLogRate * ((K : ℝ) * D) + δ + s)) :=
          mul_le_mul_of_nonneg_left hinc zero_le
      _ = ENNReal.ofReal _ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), inv_mul_eq_div]
  have hmf : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.min (hf₀_m.div_const s))
  calc ∫⁻ p, _ ∂unifiedMeasure
      ≤ ∫⁻ p, (ENNReal.ofReal (min (K : ℝ) (f₀ p / s))
          + ENNReal.ofReal ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
                (tBase p K + δ + s)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s))
          ∂unifiedMeasure := lintegral_mono hpt
    _ = (∫⁻ p, ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) ∂unifiedMeasure)
        + ∫⁻ p, ENNReal.ofReal ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
                (tBase p K + δ + s)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s)
            ∂unifiedMeasure := lintegral_add_left hmf _
    _ ≤ _ := add_le_add le_rfl hdiv_int

/-- Helper: expectation of `#{j < K | 0 < backlog (hostPaused h) (tBase j + δ)}` using ANY
measurable upper bound `f₀` on `backlog (hostPaused h) (tBase 0)`. -/
theorem unified_hostPaused_pos_blocks_lintegral_le (h : H)
    {tBase : UnifiedSpace H R → ℕ → Time} {f₀ : UnifiedSpace H R → ℝ}
    {D δ : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D) ≤ tBase p k - tBase p i
      ∧ tBase p k - tBase p i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D))
    (hf₀_m : Measurable f₀)
    (hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
      (tBase p 0) ≤ f₀ p)
    (K : ℕ) :
    let s := D * Real.exp (-maxClockLogRate)
    ∫⁻ p : UnifiedSpace H R,
        ((((Finset.range K).filter fun j =>
            0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
              (tBase p j + δ)).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) ∂unifiedMeasure)
        + ENNReal.ofReal (1 + (K : ℝ) * (fpHostPausedRate * (Real.exp maxClockLogRate * D))
            + fpHostPausedLoad * (Real.exp maxClockLogRate * ((K : ℝ) * D) + δ) / s) := by
  intro s
  have hs : 0 < s := mul_pos hD (Real.exp_pos _)
  let J : ℕ → Set (UnifiedSpace H R) := fun j =>
    {q : UnifiedSpace H R | 0 < j
      ∧ PathSample.hostPaused (extractHyper q.1) (extractDyn q.2) h (tBase q (j - 1) + δ)
        < PathSample.hostPaused (extractHyper q.1) (extractDyn q.2) h (tBase q j + δ)}
  let Jm : ℕ → Set (UnifiedSpace H R) := fun j => toMeasurable unifiedMeasure (J j)
  have hpt : ∀ p : UnifiedSpace H R,
      ((((Finset.range K).filter fun j =>
          0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h)
            (tBase p j + δ)).card : ℕ) : ℝ≥0∞)
      ≤ (ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) + ENNReal.ofReal 1
          + ∑ j ∈ Finset.range K, Set.indicator (Jm j) 1 p)
        + ENNReal.ofReal ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
              (tBase p K + δ)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s) := by
    intro p
    set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
    have hcard_leK : (((Finset.range K).filter fun j => 0 < backlog X (tBase p j + δ)).card : ℝ)
        ≤ (K : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hbb := hostPaused_pos_blocks_card_le (X := X) (hostPaused_mono p h)
      (fun t => isBacklog_backlog (hostPaused_tame p h) (hostPaused_mono p h) t)
      hD hδ (fun hik => (htBase_step p hik).1) K
    have hle_div : (((Finset.range K).filter fun j => 0 < backlog X (tBase p j + δ)).card : ℝ)
        ≤ f₀ p / s + 1
          + (((Finset.range K).filter fun j =>
              0 < j ∧ X (tBase p (j - 1) + δ) < X (tBase p j + δ)).card : ℝ)
          + (X (tBase p K + δ) - X (tBase p 0)) / s := by
      have hmul : (((Finset.range K).filter fun j => 0 < backlog X (tBase p j + δ)).card : ℝ) * s
          ≤ (backlog X (tBase p 0) / s + 1
              + (((Finset.range K).filter fun j =>
                  0 < j ∧ X (tBase p (j - 1) + δ) < X (tBase p j + δ)).card : ℝ)
              + (X (tBase p K + δ) - X (tBase p 0)) / s) * s := by
        have hrew : (backlog X (tBase p 0) / s + 1
              + (((Finset.range K).filter fun j =>
                  0 < j ∧ X (tBase p (j - 1) + δ) < X (tBase p j + δ)).card : ℝ)
              + (X (tBase p K + δ) - X (tBase p 0)) / s) * s
            = s + s * (((Finset.range K).filter fun j =>
                  0 < j ∧ X (tBase p (j - 1) + δ) < X (tBase p j + δ)).card : ℝ)
              + backlog X (tBase p 0) + (X (tBase p K + δ) - X (tBase p 0)) := by
          field_simp [hs.ne']; ring
        rw [hrew]; exact hbb
      have h1 := le_of_mul_le_mul_right hmul hs
      have h2 : backlog X (tBase p 0) / s ≤ f₀ p / s := div_le_div_of_nonneg_right (hf₀_ge p) hs.le
      linarith
    have hinc_nn : 0 ≤ (X (tBase p K + δ) - X (tBase p 0)) / s := by
      refine div_nonneg (sub_nonneg.mpr (hostPaused_mono p h ?_)) hs.le
      have h0 := (htBase_step p (Nat.zero_le K)).1
      rw [Nat.cast_zero, sub_zero] at h0
      have : 0 ≤ Real.exp (-maxClockLogRate) * ((K : ℝ) * D) := by positivity
      linarith
    have hbl_nn : 0 ≤ min (K : ℝ) (f₀ p / s) :=
      le_min (Nat.cast_nonneg K) (div_nonneg ((backlog_nonneg_of_isBacklog
        (isBacklog_backlog (hostPaused_tame p h) (hostPaused_mono p h) _)).trans (hf₀_ge p))
        hs.le)
    have hjmp_le : ((((Finset.range K).filter fun j =>
          0 < j ∧ X (tBase p (j - 1) + δ) < X (tBase p j + δ)).card : ℕ) : ℝ≥0∞)
        ≤ ∑ j ∈ Finset.range K, Set.indicator (Jm j) 1 p := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hcond : 0 < j ∧ X (tBase p (j - 1) + δ) < X (tBase p j + δ)
      · rw [ite_eq_left hcond,
          Set.indicator_of_mem (subset_toMeasurable unifiedMeasure (J j) hcond)]
        simp
      · rw [ite_eq_right hcond]; simp
    have hcomb : (((Finset.range K).filter fun j => 0 < backlog X (tBase p j + δ)).card : ℝ)
        ≤ min (K : ℝ) (f₀ p / s) + 1
          + (((Finset.range K).filter fun j =>
              0 < j ∧ X (tBase p (j - 1) + δ) < X (tBase p j + δ)).card : ℝ)
          + (X (tBase p K + δ) - X (tBase p 0)) / s := by
      rcases le_total (K : ℝ) (f₀ p / s) with hle | hle
      · rw [min_eq_left hle]; linarith [Nat.cast_nonneg (α := ℝ) ((Finset.range K).filter fun j =>
          0 < j ∧ X (tBase p (j - 1) + δ) < X (tBase p j + δ)).card]
      · rw [min_eq_right hle]; exact hle_div
    rw [← ENNReal.ofReal_natCast]
    calc ENNReal.ofReal _
        ≤ ENNReal.ofReal (min (K : ℝ) (f₀ p / s) + 1
            + (((Finset.range K).filter fun j =>
                0 < j ∧ X (tBase p (j - 1) + δ) < X (tBase p j + δ)).card : ℝ)
            + (X (tBase p K + δ) - X (tBase p 0)) / s) := ENNReal.ofReal_le_ofReal hcomb
      _ = (ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) + ENNReal.ofReal 1
            + ((((Finset.range K).filter fun j =>
                0 < j ∧ X (tBase p (j - 1) + δ) < X (tBase p j + δ)).card : ℕ) : ℝ≥0∞))
          + ENNReal.ofReal ((X (tBase p K + δ) - X (tBase p 0)) / s) := by
          rw [ENNReal.ofReal_add (by positivity) hinc_nn,
            ENNReal.ofReal_add (by linarith) (Nat.cast_nonneg _),
            ENNReal.ofReal_add hbl_nn zero_le_one, ENNReal.ofReal_natCast]
      _ ≤ _ := add_le_add (add_le_add le_rfl hjmp_le) le_rfl
  have hjmp_sum : ∫⁻ p : UnifiedSpace H R, (∑ j ∈ Finset.range K, Set.indicator (Jm j) 1 p)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal ((K : ℝ) * (fpHostPausedRate * (Real.exp maxClockLogRate * D))) := by
    rw [lintegral_finsetSum (Finset.range K) (f := fun j => Set.indicator (Jm j) 1) fun j _ =>
      (measurable_const : Measurable (1 : UnifiedSpace H R → ℝ≥0∞)).indicator
        (measurableSet_toMeasurable unifiedMeasure (J j))]
    calc ∑ j ∈ Finset.range K, ∫⁻ p, Set.indicator (Jm j) 1 p ∂unifiedMeasure
        = ∑ j ∈ Finset.range K, unifiedMeasure (J j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_indicator_one (measurableSet_toMeasurable unifiedMeasure (J j)),
            measure_toMeasurable]
      _ ≤ ∑ j ∈ Finset.range K, ENNReal.ofReal (fpHostPausedRate * (Real.exp maxClockLogRate * D))
          := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj0 : j = 0
          · subst hj0
            have hemp : J 0 = ∅ := by ext q; simp [J]
            rw [hemp, measure_empty]; exact zero_le
          · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
            have hsub : J j ⊆ {q : UnifiedSpace H R |
                PathSample.hostPaused (extractHyper q.1) (extractDyn q.2) h (tBase q (j - 1) + δ)
                  < PathSample.hostPaused (extractHyper q.1) (extractDyn q.2) h (tBase q j + δ)} :=
              fun _ h => h.2
            refine (measure_mono hsub).trans ?_
            exact (unified_hostPaused_clockDev_inc_and_jump_le h
              (t₀ := fun q => tBase q (j - 1) + δ) (t₁ := fun q => tBase q j + δ)
              (L := Real.exp maxClockLogRate * D) (by positivity)
              (fun q => by
                have h1 := (htBase_step q (Nat.sub_le j 1)).1
                have hdiff : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
                  have : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
                  have hr : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
                  linarith
                rw [hdiff, one_mul] at h1
                linarith [mul_nonneg (Real.exp_pos (-maxClockLogRate)).le hD.le])
              (fun q => by
                have h2 := (htBase_step q (Nat.sub_le j 1)).2
                have hdiff : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
                  have : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
                  have hr : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
                  linarith
                rw [hdiff, one_mul] at h2; linarith)
              ((htBase_m (j - 1)).add measurable_const)
              (fun p₁ p₂ hH hD' => by rw [htBase_cd (j - 1) p₁ p₂ hH hD'])).2
      _ = ENNReal.ofReal ((K : ℝ) * (fpHostPausedRate * (Real.exp maxClockLogRate * D))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
  have hinc := (unified_hostPaused_clockDev_inc_and_jump_le h
    (t₀ := fun p => tBase p 0) (t₁ := fun p => tBase p K + δ)
    (L := Real.exp maxClockLogRate * ((K : ℝ) * D) + δ) (by positivity)
    (fun p => by
      have h0 := (htBase_step p (Nat.zero_le K)).1
      rw [Nat.cast_zero, sub_zero] at h0
      have : 0 ≤ Real.exp (-maxClockLogRate) * ((K : ℝ) * D) := by positivity
      linarith)
    (fun p => by
      have h0 := (htBase_step p (Nat.zero_le K)).2
      simp only [Nat.cast_zero, sub_zero] at h0; linarith)
    (htBase_m 0) (htBase_cd 0)).1
  have hdiv_int : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p K + δ)
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpHostPausedLoad * (Real.exp maxClockLogRate * ((K : ℝ) * D) + δ) / s) := by
    have hrew : ∀ p : UnifiedSpace H R, ENNReal.ofReal
          ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p K + δ)
            - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s)
        = ENNReal.ofReal s⁻¹ * ENNReal.ofReal
            (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p K + δ)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) :=
      fun p => by
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal s⁻¹ * _
        ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (fpHostPausedLoad
            * (Real.exp maxClockLogRate * ((K : ℝ) * D) + δ)) :=
          mul_le_mul_of_nonneg_left hinc zero_le
      _ = ENNReal.ofReal _ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), inv_mul_eq_div]
  have hmf : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.min (hf₀_m.div_const s))
  have hm_sum : Measurable fun p : UnifiedSpace H R =>
      ∑ j ∈ Finset.range K, Set.indicator (Jm j) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (measurableSet_toMeasurable unifiedMeasure (J j))
  calc ∫⁻ p, _ ∂unifiedMeasure
      ≤ ∫⁻ p, ((ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) + ENNReal.ofReal 1
            + ∑ j ∈ Finset.range K, Set.indicator (Jm j) 1 p)
          + ENNReal.ofReal ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
                (tBase p K + δ)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s))
          ∂unifiedMeasure := lintegral_mono hpt
    _ = ((∫⁻ p, ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) ∂unifiedMeasure) + ENNReal.ofReal 1
          + ∫⁻ p, (∑ j ∈ Finset.range K, Set.indicator (Jm j) 1 p) ∂unifiedMeasure)
        + ∫⁻ p, ENNReal.ofReal ((PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h
                (tBase p K + δ)
              - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h (tBase p 0)) / s)
            ∂unifiedMeasure := by
        rw [lintegral_add_left (f := fun p => ENNReal.ofReal (min (K : ℝ) (f₀ p / s))
            + ENNReal.ofReal 1 + ∑ j ∈ Finset.range K, Set.indicator (Jm j) 1 p)
            ((hmf.add measurable_const).add hm_sum),
          lintegral_add_left (f := fun p => ENNReal.ofReal (min (K : ℝ) (f₀ p / s))
            + ENNReal.ofReal 1) (hmf.add measurable_const),
          lintegral_add_left (f := fun p => ENNReal.ofReal (min (K : ℝ) (f₀ p / s))) hmf,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ((∫⁻ p, ENNReal.ofReal (min (K : ℝ) (f₀ p / s)) ∂unifiedMeasure) + ENNReal.ofReal 1
          + ENNReal.ofReal ((K : ℝ) * (fpHostPausedRate * (Real.exp maxClockLogRate * D))))
        + ENNReal.ofReal (fpHostPausedLoad * (Real.exp maxClockLogRate * ((K : ℝ) * D) + δ) / s) :=
        add_le_add (add_le_add le_rfl hjmp_sum) hdiv_int
    _ = _ := by
        have h1 := fpHostPausedRate_nonneg; have h2 := fpHostPausedLoad_nonneg
        rw [add_assoc, add_assoc,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add zero_le_one (by positivity)]
        congr 2; ring

/-- **Exact full-prior xrun sample-count bound (`unified_xrun_count_lintegral_le`):**
for ANY speaker `r : Fin R` and ANY sample horizon `K`, bounds `E[Nxrun(K)]` with explicit
symbolic dependence on `dep.speakerLead r`, `D_r = B_r / dep.rate`, `fpDevCbJitterPow4Mean`, and
`fpHostPausedLoad` (plus an `o(K)` measurable initial-backlog term). -/
theorem unified_xrun_count_lintegral_le [DecidableEq H] (dep : Deployment H R) (r : Fin R) (K : ℕ) :
    let B_r := dep.devBlockSize (some (dep.device r))
    let D_r := (B_r : ℝ) / dep.rate
    let L_eff := Real.exp (-maxClockLogRate) * dep.speakerLead r
    let P_x := min (D_r * Real.exp maxClockLogRate) (L_eff / 2)
    let δ_x := L_eff - P_x
    let s_x := min P_x (D_r * Real.exp (-maxClockLogRate))
    let N_b := K / B_r + 1
    let f₀ : UnifiedSpace H R → ℝ := fun p =>
      ((unifiedWorld dep p).speaker r).asked 0
        - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r 0
    ∫⁻ p : UnifiedSpace H R,
        ((((Finset.range K).filter fun k =>
            ¬ (((unifiedWorld dep p).speaker r).asked (unifiedSampleBlock dep r k)
              < ((unifiedWorld dep p).speaker r).out k)).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ (B_r : ℝ≥0∞)
          * ((∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_x)) ∂unifiedMeasure)
            + ENNReal.ofReal ((N_b : ℝ) * (fpDevCbJitterPow4Mean / δ_x ^ 4
                + fpDevCbJitterPow4Mean / (3 * (D_r * Real.exp (-maxClockLogRate)) * δ_x ^ 3))
              + fpHostPausedLoad * (Real.exp maxClockLogRate * ((N_b : ℝ) * D_r) + δ_x + s_x)
                / s_x)) := by
  intro B_r D_r L_eff P_x δ_x s_x N_b f₀
  have hBr : 0 < B_r := dep.devBlockSize_pos (some (dep.device r))
  have hDr : 0 < D_r := div_pos (Nat.cast_pos.mpr hBr) dep.rate_pos
  have hLeff : 0 < L_eff := mul_pos (Real.exp_pos _) (dep.speakerLead_pos r)
  have hPx : 0 < P_x := lt_min (mul_pos hDr (Real.exp_pos _)) (half_pos hLeff)
  have hδx : 0 < δ_x := by
    have : P_x ≤ L_eff / 2 := min_le_right _ _
    dsimp only [δ_x]; linarith
  have hsx : 0 < s_x := lt_min hPx (mul_pos hDr (Real.exp_pos _))
  set tBase : UnifiedSpace H R → ℕ → Time :=
    fun p b => PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
  have htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D_r) ≤ tBase p k - tBase p i
      ∧ tBase p k - tBase p i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D_r) := by
    intro p i k hik
    have hle : (((i * B_r : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
        ≤ (((k * B_r : ℕ) : ℝ) / dep.rate - dep.speakerLead r) := by
      have : (i * B_r : ℕ) ≤ k * B_r := Nat.mul_le_mul_right B_r hik
      have hr : ((i * B_r : ℕ) : ℝ) ≤ ((k * B_r : ℕ) : ℝ) := by exact_mod_cast this
      linarith [div_le_div_of_nonneg_right hr dep.rate_pos.le]
    have hdiff : (((k * B_r : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
        - (((i * B_r : ℕ) : ℝ) / dep.rate - dep.speakerLead r) = ((k : ℝ) - (i : ℝ)) * D_r := by
      dsimp only [D_r]; push_cast; ring
    have hsb := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r)) hle
    rwa [hdiff] at hsb
  let Cb : ℕ → Set (UnifiedSpace H R) := fun b =>
    {q : UnifiedSpace H R | tBase q b + δ_x < PathSample.speakerPrePause
      (extractHyper q.1) (extractDyn q.2) dep r b}
  let Cbm : ℕ → Set (UnifiedSpace H R) := fun b => toMeasurable unifiedMeasure (Cb b)
  have hpt_card : ∀ p : UnifiedSpace H R,
      (((Finset.range K).filter fun k =>
          ¬ (((unifiedWorld dep p).speaker r).asked (unifiedSampleBlock dep r k)
            < ((unifiedWorld dep p).speaker r).out k)).card : ℝ≥0∞)
      ≤ (B_r : ℝ≥0∞) * ((∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p)
        + ((((Finset.range N_b).filter fun b =>
            P_x ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r))
              (tBase p b + δ_x)).card : ℕ) : ℝ≥0∞)) := by
    intro p
    set w := unifiedWorld dep p
    set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r)
    set S_cb := (Finset.range N_b).filter fun b => p ∈ Cb b
    set S_hp := (Finset.range N_b).filter fun b => P_x ≤ backlog X (tBase p b + δ_x)
    have hcov : ((Finset.range K).filter fun k =>
          ¬ ((w.speaker r).asked (unifiedSampleBlock dep r k) < (w.speaker r).out k))
        ⊆ (S_cb ∪ S_hp).biUnion fun b => Finset.Ico (b * B_r) ((b + 1) * B_r) := by
      intro k hk
      obtain ⟨hkr, hnx⟩ := Finset.mem_filter.mp hk
      set b := k / B_r
      have hbk : unifiedSampleBlock dep r k = b := rfl
      rw [hbk] at hnx
      have hb_lt : b < N_b := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt
        (Finset.mem_range.mp hkr)))
      have hk_in : k ∈ Finset.Ico (b * B_r) ((b + 1) * B_r) := by
        rw [Finset.mem_Ico]; refine ⟨Nat.div_mul_le_self k B_r, ?_⟩
        rw [Nat.add_mul, one_mul]
        have h1 : B_r * b + k % B_r = k := Nat.div_add_mod k B_r
        have h2 : k % B_r < B_r := Nat.mod_lt k hBr
        rw [Nat.mul_comm] at h1; omega
      rw [Finset.mem_biUnion]; refine ⟨b, ?_, hk_in⟩
      rw [Finset.mem_union]
      by_cases hcb : p ∈ Cb b
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hcb⟩)
      · right; refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, ?_⟩
        have hcb_le : PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b
            ≤ tBase p b + δ_x := not_lt.mp hcb
        have h1 : (w.speaker r).asked b ≤ tBase p b + δ_x + backlog X (tBase p b + δ_x) :=
          handledAt_mono (hostPaused_tame p (dep.host r)) (hostPaused_mono p (dep.host r)) hcb_le
        have h2 : tBase p b + L_eff ≤ (w.speaker r).out (b * B_r) := by
          have hsb := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2)
            (extractRegular p.1 p.2) dep (some (dep.device r))
            (PathSample.devStartTime (extractDyn p.2) (dep.device r))
            (by linarith [dep.speakerLead_pos r] :
              (((b * B_r : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
                ≤ ((b * B_r : ℕ) : ℝ) / dep.rate)).1
          have hsub : ((b * B_r : ℕ) : ℝ) / dep.rate
              - (((b * B_r : ℕ) : ℝ) / dep.rate - dep.speakerLead r) = dep.speakerLead r := by ring
          rw [hsub] at hsb
          change PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b + L_eff
            ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (b * B_r)
          unfold PathSample.requestAt PathSample.outAt; dsimp only [B_r, L_eff] at hsb ⊢; linarith
        have h3 : (w.speaker r).out (b * B_r) ≤ (w.speaker r).out k :=
          (w.speaker r).out_strictMono.monotone (Nat.div_mul_le_self k B_r)
        have h4 : (w.speaker r).out k ≤ (w.speaker r).asked b := not_lt.mp hnx
        dsimp only [δ_x] at h1; linarith
    have hcard : ((Finset.range K).filter fun k =>
          ¬ ((w.speaker r).asked (unifiedSampleBlock dep r k) < (w.speaker r).out k)).card
        ≤ B_r * (S_cb.card + S_hp.card) := by
      calc _ ≤ ((S_cb ∪ S_hp).biUnion fun b => Finset.Ico (b * B_r) ((b + 1) * B_r)).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ b ∈ S_cb ∪ S_hp, (Finset.Ico (b * B_r) ((b + 1) * B_r)).card :=
            Finset.card_biUnion_le
        _ = (S_cb ∪ S_hp).card * B_r := by
            have hico : ∀ b, (Finset.Ico (b * B_r) ((b + 1) * B_r)).card = B_r := fun b => by
              rw [Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
            simp_rw [hico, Finset.sum_const, smul_eq_mul]
        _ ≤ B_r * (S_cb.card + S_hp.card) := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_left B_r (Finset.card_union_le S_cb S_hp)
    have hcb_le : (S_cb.card : ℝ≥0∞) ≤ ∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p := by
      dsimp only [S_cb]; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hcond : p ∈ Cb b
      · rw [ite_eq_left hcond,
          Set.indicator_of_mem (subset_toMeasurable unifiedMeasure (Cb b) hcond)]
        simp
      · rw [ite_eq_right hcond]; simp
    calc (((Finset.range K).filter _).card : ℝ≥0∞)
        ≤ ((B_r * (S_cb.card + S_hp.card) : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard
      _ = (B_r : ℝ≥0∞) * ((S_cb.card : ℝ≥0∞) + (S_hp.card : ℝ≥0∞)) := by push_cast; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hcb_le le_rfl) zero_le
  have hcb_sum : ∫⁻ p : UnifiedSpace H R, (∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal ((N_b : ℝ) * (fpDevCbJitterPow4Mean / δ_x ^ 4
          + fpDevCbJitterPow4Mean / (3 * (D_r * Real.exp (-maxClockLogRate)) * δ_x ^ 3))) := by
    rw [lintegral_finsetSum (Finset.range N_b) (f := fun b => Set.indicator (Cbm b) 1) fun b _ =>
      (measurable_const : Measurable (1 : UnifiedSpace H R → ℝ≥0∞)).indicator
        (measurableSet_toMeasurable unifiedMeasure (Cb b))]
    calc ∑ b ∈ Finset.range N_b, ∫⁻ p, Set.indicator (Cbm b) 1 p ∂unifiedMeasure
        = ∑ b ∈ Finset.range N_b, unifiedMeasure (Cb b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [lintegral_indicator_one (measurableSet_toMeasurable unifiedMeasure (Cb b)),
            measure_toMeasurable]
      _ ≤ ∑ b ∈ Finset.range N_b, ENNReal.ofReal (fpDevCbJitterPow4Mean / δ_x ^ 4
            + fpDevCbJitterPow4Mean / (3 * (D_r * Real.exp (-maxClockLogRate)) * δ_x ^ 3)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact unified_fifoMax_gt_prob_le dep (some (dep.device r)) hDr hδx
            (fun b' => measurable_requestAt dep r b')
            (fun p {_ _} hik => (htBase_step p hik).1)
            (fun b' m θ₁ θ₂ ω hne' => requestAt_clockDev_only dep r b'
              (fun c hc => hne' c (by cases c <;> simp [isClockDevHyperCoord] at hc ⊢))
              (fun _ _ => rfl))
            (fun b' b'' θ ω₁ ω₂ hne' => requestAt_clockDev_only dep r b'
              (fun _ _ => rfl)
              (fun d hd => hne' d (by cases d <;> simp [isClockDevDynCoord] at hd ⊢))) b
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N_b)]
  have hf₀_m : Measurable f₀ :=
    ((unifiedWorld_measurableWorld dep).asked r 0).sub (measurable_requestAt dep r 0)
  have hf₀_ge : ∀ p,
      backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r))
      (tBase p 0) ≤ f₀ p := fun p =>
    backlog_hostPaused_tBase0_le (dep.host r) p (by
      unfold PathSample.speakerPrePause StreamingWorld.fifoMax
      exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..))
  have hhp := unified_hostPaused_busy_blocks_lintegral_le (dep.host r) hDr hPx hδx.le
    (fun b => measurable_requestAt dep r b)
    (fun b _ _ hH hD => requestAt_clockDev_only dep r b hH hD)
    htBase_step hf₀_m hf₀_ge N_b
  have hm_cb : Measurable fun p : UnifiedSpace H R =>
      ∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    Finset.measurable_sum _ fun b _ =>
      measurable_const.indicator (measurableSet_toMeasurable unifiedMeasure (Cb b))
  calc ∫⁻ p, _ ∂unifiedMeasure
      ≤ ∫⁻ p, (B_r : ℝ≥0∞) * ((∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p)
          + ((((Finset.range N_b).filter fun b =>
              P_x ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) (dep.host r))
                (tBase p b + δ_x)).card : ℕ) : ℝ≥0∞)) ∂unifiedMeasure := lintegral_mono hpt_card
    _ = (B_r : ℝ≥0∞) * ((∫⁻ p, (∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p) ∂unifiedMeasure)
          + ∫⁻ p, ((((Finset.range N_b).filter _).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure) := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top B_r), lintegral_add_left hm_cb]
    _ ≤ (B_r : ℝ≥0∞) * (ENNReal.ofReal ((N_b : ℝ) * (fpDevCbJitterPow4Mean / δ_x ^ 4
            + fpDevCbJitterPow4Mean / (3 * (D_r * Real.exp (-maxClockLogRate)) * δ_x ^ 3)))
          + ((∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_x)) ∂unifiedMeasure)
            + ENNReal.ofReal (fpHostPausedLoad
                * (Real.exp maxClockLogRate * ((N_b : ℝ) * D_r) + δ_x + s_x) / s_x))) :=
        mul_le_mul_of_nonneg_left (add_le_add hcb_sum hhp) zero_le
    _ = _ := by
        have h1 := fpDevCbJitterPow4Mean_nonneg; have h2 := fpHostPausedLoad_nonneg
        congr 1; rw [add_left_comm, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Exact full-prior capture-overflow (`kept = false`) block-count bound
(`unified_source_unkept_count_lintegral_le`).** -/
theorem unified_source_unkept_count_lintegral_le [DecidableEq H] (dep : Deployment H R) (N_b : ℕ) :
    let B_c := dep.devBlockSize none
    let D_c := (B_c : ℝ) / dep.rate
    let L_buf := Real.exp (-maxClockLogRate)
      * (((dep.captureBuffer - 1 : ℕ) : ℝ) * D_c + 1 / dep.rate)
    let P_buf := min (D_c * Real.exp maxClockLogRate) (L_buf / 2)
    let δ_buf := L_buf - P_buf
    let s_buf := min P_buf (D_c * Real.exp (-maxClockLogRate))
    let f₀ : UnifiedSpace H R → ℝ := fun p =>
      (unifiedWorld dep p).source.handed 0
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (B_c - 1)
    ∫⁻ p : UnifiedSpace H R,
        ((((Finset.range N_b).filter fun b => (unifiedWorld dep p).source.kept b = false).card : ℕ)
          : ℝ≥0∞) ∂unifiedMeasure
      ≤ (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_buf)) ∂unifiedMeasure)
        + ENNReal.ofReal ((N_b : ℝ) * (fpDevCbJitterPow4Mean / δ_buf ^ 4
            + fpDevCbJitterPow4Mean / (3 * (D_c * Real.exp (-maxClockLogRate)) * δ_buf ^ 3))
          + fpHostPausedLoad * (Real.exp maxClockLogRate * ((N_b : ℝ) * D_c) + δ_buf + s_buf)
            / s_buf) := by
  intro B_c D_c L_buf P_buf δ_buf s_buf f₀
  have hBc : 0 < B_c := dep.devBlockSize_pos none
  have hDc : 0 < D_c := div_pos (Nat.cast_pos.mpr hBc) dep.rate_pos
  have hLbuf : 0 < L_buf :=
    mul_pos (Real.exp_pos _)
      (by have : 0 < 1 / dep.rate := div_pos one_pos dep.rate_pos; positivity)
  have hPbuf : 0 < P_buf := lt_min (mul_pos hDc (Real.exp_pos _)) (half_pos hLbuf)
  have hδbuf : 0 < δ_buf := by
    have : P_buf ≤ L_buf / 2 := min_le_right _ _
    dsimp only [δ_buf]; linarith
  have hsbuf : 0 < s_buf := lt_min hPbuf (mul_pos hDc (Real.exp_pos _))
  set tBase : UnifiedSpace H R → ℕ → Time :=
    fun p b => PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((b + 1) * B_c - 1)
  have htBase_step : ∀ p {i k : ℕ}, i ≤ k →
      Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D_c) ≤ tBase p k - tBase p i
      ∧ tBase p k - tBase p i ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D_c) := by
    intro p i k hik
    have hle_n : (i + 1) * B_c - 1 ≤ (k + 1) * B_c - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right B_c (Nat.add_le_add_right hik 1)) 1
    have hle : (((i + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate
        ≤ (((k + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle_n) dep.rate_pos.le
    have h1i : 1 ≤ (i + 1) * B_c := Nat.mul_pos (Nat.succ_pos i) hBc
    have h1k : 1 ≤ (k + 1) * B_c := Nat.mul_pos (Nat.succ_pos k) hBc
    have hdiff : (((k + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate
        - (((i + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate = ((k : ℝ) - (i : ℝ)) * D_c := by
      rw [Nat.cast_sub h1k, Nat.cast_sub h1i]; dsimp only [D_c]; push_cast; ring
    have hsb := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep none 0 hle
    rwa [hdiff] at hsb
  let Cb : ℕ → Set (UnifiedSpace H R) := fun b =>
    {q : UnifiedSpace H R | tBase q b + δ_buf < PathSample.capturePrePause
      (extractHyper q.1) (extractDyn q.2) dep b}
  let Cbm : ℕ → Set (UnifiedSpace H R) := fun b => toMeasurable unifiedMeasure (Cb b)
  have hpt : ∀ p : UnifiedSpace H R,
      ((((Finset.range N_b).filter fun b => (unifiedWorld dep p).source.kept b = false).card : ℕ)
        : ℝ≥0∞)
      ≤ (∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p)
        + ((((Finset.range N_b).filter fun b =>
            P_buf ≤ backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
              (tBase p b + δ_buf)).card : ℕ) : ℝ≥0∞) := by
    intro p
    set X := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender
    set S_cb := (Finset.range N_b).filter fun b => p ∈ Cb b
    set S_hp := (Finset.range N_b).filter fun b => P_buf ≤ backlog X (tBase p b + δ_buf)
    have hsub : ((Finset.range N_b).filter fun b => (unifiedWorld dep p).source.kept b = false)
        ⊆ S_cb ∪ S_hp := by
      intro b hb
      obtain ⟨hbr, hkf⟩ := Finset.mem_filter.mp hb
      have hge : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
            ((b + dep.captureBuffer) * B_c)
          ≤ handledAt X (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b) := by
        have hnk : ¬ (handledAt X (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2)
            dep b) < PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
              ((b + dep.captureBuffer) * B_c)) := by
          change decide _ = false at hkf
          rw [decide_eq_false_iff_not] at hkf; exact hkf
        exact not_lt.mp hnk
      rw [Finset.mem_union]
      by_cases hcb : p ∈ Cb b
      · exact Or.inl (Finset.mem_filter.mpr ⟨hbr, hcb⟩)
      · right; refine Finset.mem_filter.mpr ⟨hbr, ?_⟩
        have hcb_le : PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b
            ≤ tBase p b + δ_buf := not_lt.mp hcb
        have h1 : handledAt X (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b)
            ≤ tBase p b + δ_buf + backlog X (tBase p b + δ_buf) :=
          handledAt_mono (hostPaused_tame p dep.sender) (hostPaused_mono p dep.sender) hcb_le
        have hcb_pos : 1 ≤ dep.captureBuffer := dep.captureBuffer_pos
        have hle_n : (b + 1) * B_c - 1 ≤ (b + dep.captureBuffer) * B_c := by
          have h1b : (b + 1) * B_c ≤ (b + dep.captureBuffer) * B_c :=
            Nat.mul_le_mul_right B_c (by omega)
          omega
        have hle_r : (((b + 1) * B_c - 1 : ℕ) : ℝ) ≤ (((b + dep.captureBuffer) * B_c : ℕ) : ℝ) := by
          exact_mod_cast hle_n
        have hsb := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2)
          (extractRegular p.1 p.2) dep none 0
          (div_le_div_of_nonneg_right hle_r dep.rate_pos.le)).1
        have h1b : 1 ≤ (b + 1) * B_c := Nat.mul_pos (Nat.succ_pos b) hBc
        have hdiff : (((b + dep.captureBuffer) * B_c : ℕ) : ℝ) / dep.rate
            - (((b + 1) * B_c - 1 : ℕ) : ℝ) / dep.rate
            = ((dep.captureBuffer - 1 : ℕ) : ℝ) * D_c + 1 / dep.rate := by
          rw [Nat.cast_sub h1b, Nat.cast_sub hcb_pos]; dsimp only [D_c]; push_cast; ring
        rw [hdiff] at hsb
        have hcap_le : tBase p b + L_buf
            ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                ((b + dep.captureBuffer) * B_c) := by
          dsimp only [tBase, L_buf, B_c] at hsb ⊢; unfold PathSample.captureAt; linarith
        dsimp only [δ_buf] at h1; linarith
    have hcard : ((Finset.range N_b).filter fun b =>
          (unifiedWorld dep p).source.kept b = false).card
        ≤ S_cb.card + S_hp.card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcb_le : (S_cb.card : ℝ≥0∞) ≤ ∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p := by
      dsimp only [S_cb]; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hcond : p ∈ Cb b
      · rw [ite_eq_left hcond,
          Set.indicator_of_mem (subset_toMeasurable unifiedMeasure (Cb b) hcond)]
        simp
      · rw [ite_eq_right hcond]; simp
    calc (((Finset.range N_b).filter _).card : ℝ≥0∞)
        ≤ ((S_cb.card + S_hp.card : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard
      _ = (S_cb.card : ℝ≥0∞) + (S_hp.card : ℝ≥0∞) := by push_cast; rfl
      _ ≤ _ := add_le_add hcb_le le_rfl
  have hcb_sum : ∫⁻ p : UnifiedSpace H R, (∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal ((N_b : ℝ) * (fpDevCbJitterPow4Mean / δ_buf ^ 4
          + fpDevCbJitterPow4Mean / (3 * (D_c * Real.exp (-maxClockLogRate)) * δ_buf ^ 3))) := by
    rw [lintegral_finsetSum (Finset.range N_b) (f := fun b => Set.indicator (Cbm b) 1) fun b _ =>
      (measurable_const : Measurable (1 : UnifiedSpace H R → ℝ≥0∞)).indicator
        (measurableSet_toMeasurable unifiedMeasure (Cb b))]
    calc ∑ b ∈ Finset.range N_b, ∫⁻ p, Set.indicator (Cbm b) 1 p ∂unifiedMeasure
        = ∑ b ∈ Finset.range N_b, unifiedMeasure (Cb b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [lintegral_indicator_one (measurableSet_toMeasurable unifiedMeasure (Cb b)),
            measure_toMeasurable]
      _ ≤ ∑ b ∈ Finset.range N_b, ENNReal.ofReal (fpDevCbJitterPow4Mean / δ_buf ^ 4
            + fpDevCbJitterPow4Mean / (3 * (D_c * Real.exp (-maxClockLogRate)) * δ_buf ^ 3)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact unified_fifoMax_gt_prob_le dep none hDc hδbuf
            (fun b' => measurable_captureAt dep ((b' + 1) * B_c - 1))
            (fun p {_ _} hik => (htBase_step p hik).1)
            (fun b' m θ₁ θ₂ ω hne' => captureAt_clockDev_only dep ((b' + 1) * B_c - 1)
              (fun c hc => hne' c (by cases c <;> simp [isClockDevHyperCoord] at hc ⊢))
              (fun _ _ => rfl))
            (fun b' b'' θ ω₁ ω₂ hne' => captureAt_clockDev_only dep ((b' + 1) * B_c - 1)
              (fun _ _ => rfl)
              (fun d hd => hne' d (by cases d <;> simp [isClockDevDynCoord] at hd ⊢))) b
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N_b)]
  have hf₀_m : Measurable f₀ :=
    ((unifiedWorld_measurableWorld dep).handed 0).sub (measurable_captureAt dep (B_c - 1))
  have hf₀_ge : ∀ p, backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
      (tBase p 0) ≤ f₀ p := fun p => by
    have h0 : tBase p 0
        = PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (B_c - 1) := by
      simp [tBase]
    rw [h0]
    exact backlog_hostPaused_tBase0_le dep.sender p (by
      change PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (B_c - 1)
        ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((0 + 1) * B_c - 1)
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none 0
              (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((0 + 1) * B_c - 1))
      simp only [zero_add, one_mul]
      exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..))
  have hhp := unified_hostPaused_busy_blocks_lintegral_le dep.sender hDc hPbuf hδbuf.le
    (fun b => measurable_captureAt dep ((b + 1) * B_c - 1))
    (fun b _ _ hH hD => captureAt_clockDev_only dep ((b + 1) * B_c - 1) hH hD)
    htBase_step hf₀_m hf₀_ge N_b
  have hm_cb : Measurable fun p : UnifiedSpace H R =>
      ∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
    Finset.measurable_sum _ fun b _ =>
      measurable_const.indicator (measurableSet_toMeasurable unifiedMeasure (Cb b))
  calc ∫⁻ p, _ ∂unifiedMeasure
      ≤ ∫⁻ p, ((∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p)
          + ((((Finset.range N_b).filter _).card : ℕ) : ℝ≥0∞)) ∂unifiedMeasure :=
        lintegral_mono hpt
    _ = (∫⁻ p, (∑ b ∈ Finset.range N_b, Set.indicator (Cbm b) 1 p) ∂unifiedMeasure)
        + ∫⁻ p, ((((Finset.range N_b).filter _).card : ℕ) : ℝ≥0∞) ∂unifiedMeasure :=
        lintegral_add_left hm_cb _
    _ ≤ ENNReal.ofReal ((N_b : ℝ) * (fpDevCbJitterPow4Mean / δ_buf ^ 4
          + fpDevCbJitterPow4Mean / (3 * (D_c * Real.exp (-maxClockLogRate)) * δ_buf ^ 3)))
        + ((∫⁻ p, ENNReal.ofReal (min (N_b : ℝ) (f₀ p / s_buf)) ∂unifiedMeasure)
          + ENNReal.ofReal (fpHostPausedLoad
              * (Real.exp maxClockLogRate * ((N_b : ℝ) * D_c) + δ_buf + s_buf) / s_buf)) :=
        add_le_add hcb_sum hhp
    _ = _ := by
        have h1 := fpDevCbJitterPow4Mean_nonneg; have h2 := fpHostPausedLoad_nonneg
        rw [add_left_comm, ← ENNReal.ofReal_add (by positivity) (by positivity)]

end CoordSplitAndHostPaused

/-! ## Section 3: Regime-Switch Counts & Filtered Bad-Scale Regime Expectation -/

section RegimeSwitchCounts

/-- Exact full-prior expectation of `hostSwRate` (`≈ 0.00550 / s`). -/
def fpHostSwRateMean : ℝ := (1 / 300) * Real.exp (1 / 2)

theorem fpHostSwRateMean_nonneg : 0 ≤ fpHostSwRateMean := by
  unfold fpHostSwRateMean; positivity

/-- Exact expectation of `hostSwRate h` under `hyperMeasure`. -/
theorem unified_hostSwRate_lintegral_eq (h : H) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.hostSwRate (extractHyper θ) h) ∂hyperMeasure
      = ENNReal.ofReal fpHostSwRateMean := by
  have hrew : ∀ θ : HyperSpace H R, ENNReal.ofReal (PathSample.hostSwRate (extractHyper θ) h)
      = ENNReal.ofReal (1 / 300) * ENNReal.ofReal (Real.exp (1 * θ (.swHostRateG h))) := fun θ => by
    unfold PathSample.hostSwRate PathSample.logNorm
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; change Real.exp (Real.log (1 / 300) + 1 * θ (.swHostRateG h)) = _
    rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
  simp_rw [hrew]
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.swHostRateG h)) 1,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; unfold fpHostSwRateMean; norm_num

private theorem sumLaw_dirac_one (n : ℕ) :
    sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
  induction n with
  | zero => simp [sumLaw]
  | succ n ih =>
      show sumLaw (Measure.dirac (1 : ℝ)) n ∗ Measure.dirac (1 : ℝ) = _
      rw [ih, Measure.dirac_conv_dirac]; push_cast; rfl

/-- `pauseLaw c (Measure.dirac 1)` is a.e. supported on `ℕ` and has exact expectation `c`. -/
theorem pauseLaw_dirac_one_ae_nat (c : ℝ≥0) :
    ∀ᵐ x ∂pauseLaw c (Measure.dirac (1 : ℝ)), ∃ n : ℕ, x = (n : ℝ) := by
  unfold pauseLaw
  have hmeas : MeasurableSet {x : ℝ | ¬ ∃ n : ℕ, x = (n : ℝ)} := by
    have heq : {x : ℝ | ∃ n : ℕ, x = (n : ℝ)} = ⋃ n : ℕ, {(n : ℝ)} := by ext x; simp [eq_comm]
    have h1 : MeasurableSet {x : ℝ | ∃ n : ℕ, x = (n : ℝ)} := by
      rw [heq]; exact MeasurableSet.iUnion fun n => measurableSet_singleton (n : ℝ)
    exact h1.compl
  rw [ae_iff, Measure.sum_apply _ hmeas]
  refine tsum_eq_zero_iff.mpr fun n => ?_
  rw [smul_apply, smul_eq_mul, sumLaw_dirac_one n, Measure.dirac_apply' _ hmeas]
  have hnot : (n : ℝ) ∉ {x : ℝ | ¬ ∃ m : ℕ, x = (m : ℝ)} := fun h => h ⟨n, rfl⟩
  rw [Set.indicator_of_notMem hnot, mul_zero]

theorem pauseLaw_dirac_one_lintegral_id (c : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal x ∂pauseLaw c (Measure.dirac (1 : ℝ)) = ENNReal.ofReal (c : ℝ) := by
  unfold pauseLaw
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal x
        ∂(poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n)
      = (n : ℝ≥0∞) * poissonMeasure c {n} := fun n => by
    rw [lintegral_smul_measure, sumLaw_dirac_one n, lintegral_dirac' _ ENNReal.measurable_ofReal,
      smul_eq_mul, ENNReal.ofReal_natCast, mul_comm]
  simp_rw [hterm]
  rw [← lintegral_countable', lintegral_natCast_poisson c]

/-- Exact expected integer regime-index increment under `cellsLaw 1 (Measure.dirac 1)`. -/
theorem cellsLaw_dirac_one_regimeIdx_sub_lintegral {lam s t : ℝ} (hlam : 0 ≤ lam) (hst : s ≤ t) :
    ∫⁻ c : Cells, (((regimeIdx (pausedPath c) lam t - regimeIdx (pausedPath c) lam s).toNat : ℕ)
        : ℝ≥0∞) ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      = ENNReal.ofReal (lam * (t - s)) := by
  have hle : lam * s ≤ lam * t := mul_le_mul_of_nonneg_left hst hlam
  have hdir0 : Measure.dirac (1 : ℝ) (Set.Iic (0 : ℝ)) = 0 := by simp
  have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) hdir0 hle
  have hm_sub : Measurable fun c : Cells => pausedPath c (lam * t) - pausedPath c (lam * s) :=
    (measurable_pausedPath _).sub (measurable_pausedPath _)
  have hae_nat : ∀ᵐ c ∂cellsLaw 1 (Measure.dirac (1 : ℝ)),
      ∃ n : ℕ, pausedPath c (lam * t) - pausedPath c (lam * s) = (n : ℝ) := by
    have h := pauseLaw_dirac_one_ae_nat (Real.toNNReal (((1 : ℝ≥0) : ℝ) * (lam * t - lam * s)))
    rw [← hlaw.map_eq] at h
    exact ae_of_ae_map hm_sub.aemeasurable h
  have hcongr : (fun c : Cells =>
        (((regimeIdx (pausedPath c) lam t - regimeIdx (pausedPath c) lam s).toNat : ℕ) : ℝ≥0∞))
      =ᵐ[cellsLaw 1 (Measure.dirac (1 : ℝ))]
      fun c => ENNReal.ofReal (pausedPath c (lam * t) - pausedPath c (lam * s)) := by
    filter_upwards [hae_nat] with c ⟨n, hn⟩
    have heq : pausedPath c (lam * t) = pausedPath c (lam * s) + (n : ℤ) := by
      push_cast; linarith
    unfold regimeIdx
    rw [hn, ENNReal.ofReal_natCast, heq, Int.floor_add_intCast, add_sub_cancel_left,
      Int.toNat_natCast]
  rw [lintegral_congr_ae hcongr, ← lintegral_map ENNReal.measurable_ofReal hm_sub, hlaw.map_eq,
    pauseLaw_dirac_one_lintegral_id]
  simp only [NNReal.coe_one, one_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hle)]
  congr 1; ring

/-- **Full-prior target-regime switch count expectation
(`unified_targetSw_count_lintegral_le`).** -/
theorem unified_targetSw_count_lintegral_le {s t : Time} (hst : s ≤ t) :
    ∫⁻ p : UnifiedSpace H R,
        (((PathSample.targetRegime (extractHyper p.1) t
          - PathSample.targetRegime (extractHyper p.1) s).toNat : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      = ENNReal.ofReal (fpTargetSwRateMean * (t - s)) := by
  have hm_f : Measurable fun θ : HyperSpace H R =>
      (((PathSample.targetRegime (extractHyper θ) t
        - PathSample.targetRegime (extractHyper θ) s).toNat : ℕ) : ℝ≥0∞) := by
    have htr : ∀ u, Measurable fun θ : HyperSpace H R => PathSample.targetRegime (extractHyper θ) u
        := fun u => by
      unfold PathSample.targetRegime regimeIdx PathSample.targetSwRate PathSample.logNorm
        extractHyper extractHyperCoord
      dsimp only
      have hc : Measurable fun θ : HyperSpace H R => (θ .swTargetCells : Cells) :=
        measurable_pi_apply (HyperCoord.swTargetCells : HyperCoord H R)
      have hr : Measurable fun θ : HyperSpace H R => (θ .swTargetRateG : ℝ) :=
        measurable_pi_apply (HyperCoord.swTargetRateG : HyperCoord H R)
      exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (hc.prodMk ((Real.continuous_exp.measurable.comp
          (measurable_const.add (measurable_const.mul hr))).mul_const u)))
    exact (measurable_from_top (f := fun z : ℤ => (z.toNat : ℝ≥0∞))).comp ((htr t).sub (htr s))
  rw [lintegral_unified_fst hm_f]
  have hind : IndepFun (fun θ : HyperSpace H R => PathSample.targetSwRate (extractHyper θ))
      (fun θ : HyperSpace H R => θ .swTargetCells) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.swTargetRateG}) (T := {.swTargetCells}) (by simp)
      (f' := fun u => PathSample.logNorm (Real.log (1 / 600)) 1 (u ⟨.swTargetRateG, rfl⟩))
      (g' := fun v => v ⟨.swTargetCells, rfl⟩)
      (fun _ => rfl) (fun _ => rfl) (by unfold PathSample.logNorm; fun_prop) (measurable_pi_apply _)
  have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.targetSwRate (extractHyper θ) := by
    unfold PathSample.targetSwRate PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    fun_prop
  have hsw_m : Measurable fun θ : HyperSpace H R => θ .swTargetCells := measurable_pi_apply _
  have hprod :=
    (indepFun_iff_map_prod_eq_prod_map_map hlam_m.aemeasurable hsw_m.aemeasurable).mp hind
  have hlaw_sw : Measure.map (fun θ : HyperSpace H R => θ .swTargetCells) hyperMeasure
      = cellsLaw 1 (Measure.dirac (1 : ℝ)) := (hasLaw_hyperCoord_fp .swTargetCells).map_eq
  let g : ℝ × Cells → ℝ≥0∞ := fun q =>
    (((regimeIdx (pausedPath q.2) q.1 t - regimeIdx (pausedPath q.2) q.1 s).toNat : ℕ) : ℝ≥0∞)
  have hg_m : Measurable g := by
    have hr : ∀ u, Measurable fun q : ℝ × Cells => regimeIdx (pausedPath q.2) q.1 u := fun u => by
      unfold regimeIdx
      exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (measurable_snd.prodMk (measurable_fst.mul_const u)))
    exact (measurable_from_top (f := fun z : ℤ => (z.toNat : ℝ≥0∞))).comp ((hr t).sub (hr s))
  change ∫⁻ θ : HyperSpace H R, g (PathSample.targetSwRate (extractHyper θ), θ .swTargetCells)
      ∂hyperMeasure = _
  rw [← lintegral_map hg_m (hlam_m.prodMk hsw_m), hprod, hlaw_sw,
    lintegral_prod g hg_m.aemeasurable,
    lintegral_map (Measurable.lintegral_prod_right' hg_m) hlam_m]
  have hinner : ∀ θ : HyperSpace H R,
      ∫⁻ c : Cells, g (PathSample.targetSwRate (extractHyper θ), c)
          ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      = ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ))
        * ENNReal.ofReal (t - s) := fun θ => by
    dsimp only [g]
    have hpos : 0 ≤ PathSample.targetSwRate (extractHyper θ) := PathSample.logNorm_pos _ _ _ |>.le
    rw [cellsLaw_dirac_one_regimeIdx_sub_lintegral hpos hst, ENNReal.ofReal_mul hpos]
  simp_rw [hinner]
  rw [lintegral_mul_const _ hlam_m.ennreal_ofReal,
    unified_targetSwRate_lintegral_eq,
    ← ENNReal.ofReal_mul (by unfold fpTargetSwRateMean; positivity)]

/-- **Random-time `targetRegime` switch-count expectation** for ANY clock/device random times
`t₀ ≤ t₁` with `t₁ - t₀ ≤ L` (`L ≥ 0`). -/
theorem unified_targetSw_clockDev_count_lintegral_le
    {t₀ t₁ : UnifiedSpace H R → Time} {L : ℝ} (hL : 0 ≤ L)
    (_ht_le : ∀ p, t₀ p ≤ t₁ p) (ht_span : ∀ p, t₁ p - t₀ p ≤ L)
    (ht₀_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂) :
    ∫⁻ p : UnifiedSpace H R,
        (((PathSample.targetRegime (extractHyper p.1) (t₁ p)
          - PathSample.targetRegime (extractHyper p.1) (t₀ p)).toNat : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpTargetSwRateMean * L) := by
  classical
  have hmono : ∀ p : UnifiedSpace H R,
      (PathSample.targetRegime (extractHyper p.1) (t₁ p)
        - PathSample.targetRegime (extractHyper p.1) (t₀ p)).toNat
      ≤ (PathSample.targetRegime (extractHyper p.1) (t₀ p + L)
        - PathSample.targetRegime (extractHyper p.1) (t₀ p)).toNat := fun p => by
    have h1 : PathSample.targetRegime (extractHyper p.1) (t₁ p)
        ≤ PathSample.targetRegime (extractHyper p.1) (t₀ p + L) := by
      unfold PathSample.targetRegime regimeIdx
      exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left
        (by linarith [ht_span p]) (PathSample.logNorm_pos _ _ _).le))
    omega
  refine (lintegral_mono fun p => Nat.cast_le.mpr (hmono p)).trans ?_
  exact lintegral_unified_split_frozen_le isClockDevHyperCoord isClockDevDynCoord
    (τ := t₀)
    (F := fun p s => (((PathSample.targetRegime (extractHyper p.1) (s + L)
        - PathSample.targetRegime (extractHyper p.1) s).toNat : ℕ) : ℝ≥0∞))
    ht₀_cd
    (fun p₁ p₂ s hH _ => by
      unfold PathSample.targetRegime PathSample.targetSwRate extractHyper extractHyperCoord
      dsimp only
      rw [hH .swTargetCells (by simp [isClockDevHyperCoord]),
        hH .swTargetRateG (by simp [isClockDevHyperCoord])])
    (fun s => by
      have heq := unified_targetSw_count_lintegral_le (H := H) (R := R) (s := s) (t := s + L)
        (by linarith)
      rw [add_sub_cancel_left] at heq; exact heq.le)

/-- **Full-prior host-regime switch count expectation (`unified_hostSw_count_lintegral_eq`).** -/
theorem unified_hostSw_count_lintegral_eq (h : H) {s t : Time} (hst : s ≤ t) :
    ∫⁻ p : UnifiedSpace H R,
        (((PathSample.hostRegime (extractHyper p.1) h t
          - PathSample.hostRegime (extractHyper p.1) h s).toNat : ℕ) : ℝ≥0∞) ∂unifiedMeasure
      = ENNReal.ofReal (fpHostSwRateMean * (t - s)) := by
  have hm_f : Measurable fun θ : HyperSpace H R =>
      (((PathSample.hostRegime (extractHyper θ) h t
        - PathSample.hostRegime (extractHyper θ) h s).toNat : ℕ) : ℝ≥0∞) := by
    have hhr : ∀ u, Measurable fun θ : HyperSpace H R => PathSample.hostRegime (extractHyper θ) h u
        := fun u => by
      unfold PathSample.hostRegime regimeIdx PathSample.hostSwRate PathSample.logNorm
        extractHyper extractHyperCoord
      dsimp only
      have hc : Measurable fun θ : HyperSpace H R => (θ (.swHostCells h) : Cells) :=
        measurable_pi_apply (HyperCoord.swHostCells h : HyperCoord H R)
      have hr : Measurable fun θ : HyperSpace H R => (θ (.swHostRateG h) : ℝ) :=
        measurable_pi_apply (HyperCoord.swHostRateG h : HyperCoord H R)
      exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (hc.prodMk ((Real.continuous_exp.measurable.comp
          (measurable_const.add (measurable_const.mul hr))).mul_const u)))
    exact (measurable_from_top (f := fun z : ℤ => (z.toNat : ℝ≥0∞))).comp ((hhr t).sub (hhr s))
  rw [lintegral_unified_fst hm_f]
  have hind : IndepFun (fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h)
      (fun θ : HyperSpace H R => θ (.swHostCells h)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.swHostRateG h}) (T := {.swHostCells h}) (by simp)
      (f' := fun u => PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, rfl⟩))
      (g' := fun v => v ⟨.swHostCells h, rfl⟩)
      (fun _ => rfl) (fun _ => rfl) (by unfold PathSample.logNorm; fun_prop) (measurable_pi_apply _)
  have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h := by
    unfold PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    fun_prop
  have hsw_m : Measurable fun θ : HyperSpace H R => θ (.swHostCells h) := measurable_pi_apply _
  have hprod :=
    (indepFun_iff_map_prod_eq_prod_map_map hlam_m.aemeasurable hsw_m.aemeasurable).mp hind
  have hlaw_sw : Measure.map (fun θ : HyperSpace H R => θ (.swHostCells h)) hyperMeasure
      = cellsLaw 1 (Measure.dirac (1 : ℝ)) := (hasLaw_hyperCoord_fp (.swHostCells h)).map_eq
  let g : ℝ × Cells → ℝ≥0∞ := fun q =>
    (((regimeIdx (pausedPath q.2) q.1 t - regimeIdx (pausedPath q.2) q.1 s).toNat : ℕ) : ℝ≥0∞)
  have hg_m : Measurable g := by
    have hr : ∀ u, Measurable fun q : ℝ × Cells => regimeIdx (pausedPath q.2) q.1 u := fun u => by
      unfold regimeIdx
      exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (measurable_snd.prodMk (measurable_fst.mul_const u)))
    exact (measurable_from_top (f := fun z : ℤ => (z.toNat : ℝ≥0∞))).comp ((hr t).sub (hr s))
  change ∫⁻ θ : HyperSpace H R, g (PathSample.hostSwRate (extractHyper θ) h, θ (.swHostCells h))
      ∂hyperMeasure = _
  rw [← lintegral_map hg_m (hlam_m.prodMk hsw_m), hprod, hlaw_sw,
    lintegral_prod g hg_m.aemeasurable,
    lintegral_map (Measurable.lintegral_prod_right' hg_m) hlam_m]
  have hinner : ∀ θ : HyperSpace H R,
      ∫⁻ c : Cells, g (PathSample.hostSwRate (extractHyper θ) h, c)
          ∂cellsLaw 1 (Measure.dirac (1 : ℝ))
      = ENNReal.ofReal (PathSample.hostSwRate (extractHyper θ) h) * ENNReal.ofReal (t - s) :=
    fun θ => by
      dsimp only [g]
      have hpos : 0 ≤ PathSample.hostSwRate (extractHyper θ) h := PathSample.logNorm_pos _ _ _ |>.le
      rw [cellsLaw_dirac_one_regimeIdx_sub_lintegral hpos hst, ENNReal.ofReal_mul hpos]
  simp_rw [hinner]
  rw [lintegral_mul_const _ hlam_m.ennreal_ofReal,
    unified_hostSwRate_lintegral_eq h, ← ENNReal.ofReal_mul fpHostSwRateMean_nonneg]

/-- **Filtered bad-device-scale regime count (`unified_hostRegime_badDevScale_lintegral_le`):**
for ANY device `x` (on host `h = devHost dep x`), ANY Gaussian threshold `z_cb`, and ANY
clock/device random times `t₀ ≤ t₁` with `t₁ - t₀ ≤ L`, the expected number of visited regimes
`m ∈ [hostRegime h t₀, hostRegime h t₁]` with `(1/2) * xiOs h + (2/5) * devRegimeParam x 0 m
> z_cb * √(41/100)` is at most `fpGaussTail z_cb * (1 + fpHostSwRateMean * L)`! -/
theorem unified_hostRegime_badDevScale_lintegral_le (dep : Deployment H R) (x : Option (Fin R))
    (z_cb : ℝ) {t₀ t₁ : UnifiedSpace H R → Time} {L : ℝ} (hL : 0 ≤ L)
    (_ht_le : ∀ p, t₀ p ≤ t₁ p) (ht_span : ∀ p, t₁ p - t₀ p ≤ L)
    (ht₀_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂) :
    let h := PathSample.devHost dep x
    let thr := z_cb * Real.sqrt (41 / 100)
    ∫⁻ p : UnifiedSpace H R,
        (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
            (PathSample.hostRegime (extractHyper p.1) h (t₁ p))).filter fun m =>
          thr < (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)).card : ℝ≥0∞)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpGaussTail z_cb * (1 + fpHostSwRateMean * L)) := by
  classical
  intro h thr
  have hdet : ∀ s : Time,
      ∫⁻ p : UnifiedSpace H R,
          (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h s)
              (PathSample.hostRegime (extractHyper p.1) h (s + L))).filter fun m =>
            thr < (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)).card : ℝ≥0∞)
          ∂unifiedMeasure
        ≤ ENNReal.ofReal (fpGaussTail z_cb * (1 + fpHostSwRateMean * L)) := fun s => by
    let m0 : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h s
    let m1 : UnifiedSpace H R → ℤ := fun p => PathSample.hostRegime (extractHyper p.1) h (s + L)
    have hm0_m : Measurable m0 := fp_measurable_hostRegime h measurable_const
    have hm1_m : Measurable m1 := fp_measurable_hostRegime h measurable_const
    have hcard_tsum : ∀ p : UnifiedSpace H R,
        (((Finset.Icc (m0 p) (m1 p)).filter fun m =>
            thr < (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)).card : ℝ≥0∞)
        = ∑' m : ℤ, Set.indicator {q : UnifiedSpace H R | m0 q ≤ m ∧ m ≤ m1 q
            ∧ thr < (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)} 1 p := by
      intro p
      rw [tsum_eq_sum (s := Finset.Icc (m0 p) (m1 p)) (fun m hm => by
        rw [Set.indicator_of_notMem]; intro hmem; exact hm (Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.1⟩))]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
      by_cases hgt : thr < (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)
      · rw [ite_eq_left hgt]
        rw [Set.indicator_of_mem (show p ∈ {q : UnifiedSpace H R | m0 q ≤ m ∧ m ≤ m1 q
            ∧ thr < (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)}
          from ⟨h1, h2, hgt⟩)]
        simp
      · rw [ite_eq_right hgt]
        rw [Set.indicator_of_notMem (show p ∉ {q : UnifiedSpace H R | m0 q ≤ m ∧ m ≤ m1 q
            ∧ thr < (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)}
          from fun hc => hgt hc.2.2)]
        simp
    change ∫⁻ p : UnifiedSpace H R, (((Finset.Icc (m0 p) (m1 p)).filter fun m =>
        thr < (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)).card : ℝ≥0∞)
      ∂unifiedMeasure ≤ _
    simp_rw [hcard_tsum]
    have hm_ind : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
        Set.indicator {q : UnifiedSpace H R | m0 q ≤ m ∧ m ≤ m1 q
          ∧ thr < (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)}
          (1 : UnifiedSpace H R → ℝ≥0∞) p := by
      intro m
      refine measurable_const.indicator ?_
      have hs1 : MeasurableSet {q : UnifiedSpace H R | m0 q ≤ m} :=
        measurableSet_le hm0_m measurable_const
      have hs2 : MeasurableSet {q : UnifiedSpace H R | m ≤ m1 q} :=
        measurableSet_le measurable_const hm1_m
      have hs3 : MeasurableSet {q : UnifiedSpace H R |
          thr < (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)} :=
        measurableSet_lt measurable_const (((measurable_const.mul
          ((measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst)).add
          (measurable_const.mul
            ((measurable_pi_apply (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)).comp
              measurable_fst))))
      exact hs1.inter (hs2.inter hs3)
    rw [lintegral_tsum fun m => (hm_ind m).aemeasurable]
    have hterm : ∀ m : ℤ, ∫⁻ p, Set.indicator {q : UnifiedSpace H R | m0 q ≤ m ∧ m ≤ m1 q
          ∧ thr < (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)} 1 p
          ∂unifiedMeasure
        ≤ unifiedMeasure {q : UnifiedSpace H R | m0 q ≤ m ∧ m ≤ m1 q}
          * ENNReal.ofReal (fpGaussTail z_cb) := fun m => by
      have hgt_m : Measurable fun q : UnifiedSpace H R =>
          (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m) :=
        (measurable_const.mul
          ((measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst)).add
          (measurable_const.mul
            ((measurable_pi_apply (HyperCoord.devRegimeParam x 0 m : HyperCoord H R)).comp
              measurable_fst))
      have hset : {q : UnifiedSpace H R | m0 q ≤ m ∧ m ≤ m1 q
            ∧ thr < (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)}
          = ((fun q => (m0 q, m1 q)) ⁻¹' {ab : ℤ × ℤ | ab.1 ≤ m ∧ m ≤ ab.2})
            ∩ ((fun q => (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m))
              ⁻¹' Set.Ioi thr) := by ext q; simp [and_assoc]
      rw [lintegral_indicator_one (by
        rw [hset]; exact ((hm0_m.prodMk hm1_m) (by measurability)).inter
          (hgt_m measurableSet_Ioi)), hset]
      have hind_H : IndepFun (fun θ : HyperSpace H R =>
            (PathSample.hostRegime (extractHyper θ) h s,
              PathSample.hostRegime (extractHyper θ) h (s + L)))
          (fun θ : HyperSpace H R =>
            (1 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devRegimeParam x 0 m)) hyperMeasure :=
        indepFun_hyper_of_disjoint
          (S := {.swHostCells h, .swHostRateG h}) (T := {.xiHostOs h, .devRegimeParam x 0 m})
          (by simp)
          (f' := fun u =>
            (regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
              (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) s,
             regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
              (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) (s + L)))
          (g' := fun v => (1 / 2) * v ⟨.xiHostOs h, Or.inl rfl⟩
            + (2 / 5) * v ⟨.devRegimeParam x 0 m, Or.inr rfl⟩)
          (fun _ => rfl) (fun _ => rfl)
          (by
            have hr : ∀ t', Measurable fun u : (c : ({.swHostCells h, .swHostRateG h} :
                Set (HyperCoord H R))) → c.1.Val =>
                regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
                  (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) t'
                := fun t' => by
              unfold regimeIdx PathSample.logNorm
              have hc : Measurable fun u : (c : ({HyperCoord.swHostCells h, .swHostRateG h} :
                  Set (HyperCoord H R))) → c.1.Val => (u ⟨.swHostCells h, Or.inl rfl⟩ : Cells) :=
                measurable_pi_apply _
              have hr' : Measurable fun u : (c : ({HyperCoord.swHostCells h, .swHostRateG h} :
                  Set (HyperCoord H R))) → c.1.Val => (u ⟨.swHostRateG h, Or.inr rfl⟩ : ℝ) :=
                measurable_pi_apply _
              exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
                (hc.prodMk ((Real.continuous_exp.measurable.comp
                  (measurable_const.add (measurable_const.mul hr'))).mul_const t')))
            exact (hr s).prodMk (hr (s + L)))
          (by fun_prop)
      have hind_U : IndepFun (fun q : UnifiedSpace H R => (m0 q, m1 q))
          (fun q : UnifiedSpace H R =>
            (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m))
          unifiedMeasure := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro A B hA hB
        have heq1 : (fun q : UnifiedSpace H R => (m0 q, m1 q)) ⁻¹' A
            = ((fun θ : HyperSpace H R =>
                (PathSample.hostRegime (extractHyper θ) h s,
                  PathSample.hostRegime (extractHyper θ) h (s + L))) ⁻¹' A) ×ˢ Set.univ := by
          ext p; simp [m0, m1]
        have heq2 : (fun q : UnifiedSpace H R =>
              (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)) ⁻¹' B
            = ((fun θ : HyperSpace H R =>
                (1 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devRegimeParam x 0 m)) ⁻¹' B) ×ˢ Set.univ
            := by ext p; simp
        unfold unifiedMeasure
        rw [heq1, heq2, Set.prod_inter_prod, Set.inter_univ, Measure.prod_prod, Measure.prod_prod,
          Measure.prod_prod, measure_univ, mul_one, mul_one, mul_one]
        exact hind_H.measure_inter_preimage_eq_mul _ _ hA hB
      rw [hind_U.measure_inter_preimage_eq_mul _ _ (by measurability) measurableSet_Ioi]
      have hind_g : IndepFun (fun θ : HyperSpace H R => θ (.xiHostOs h))
          (fun θ : HyperSpace H R => θ (.devRegimeParam x 0 m)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiHostOs h}) (T := {.devRegimeParam x 0 m}) (by simp)
          (f' := fun u => u ⟨.xiHostOs h, rfl⟩) (g' := fun v => v ⟨.devRegimeParam x 0 m, rfl⟩)
          (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
      have hl_raw := fp_hasLaw_gaussian_linear (hasLaw_hyperCoord_fp (.xiHostOs h))
        (hasLaw_hyperCoord_fp (.devRegimeParam x 0 m)) hind_g (1 / 2) (2 / 5)
      have hl : HasLaw (fun θ : HyperSpace H R =>
            (1 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devRegimeParam x 0 m))
          (gaussianReal 0 ⟨41 / 100, by norm_num⟩) hyperMeasure := by
        have hv : NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * 1
            + NNReal.mk ((2 / 5 : ℝ) ^ 2) (sq_nonneg _) * 1 = ⟨41 / 100, by norm_num⟩ := by
          apply NNReal.eq; change (1 / 2 : ℝ) ^ 2 * 1 + (2 / 5 : ℝ) ^ 2 * 1 = 41 / 100; norm_num
        rw [hv] at hl_raw; exact hl_raw
      have hgt_tail : unifiedMeasure ((fun q : UnifiedSpace H R =>
            (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)) ⁻¹' Set.Ioi thr)
          ≤ ENNReal.ofReal (fpGaussTail z_cb) := by
        have hlift : unifiedMeasure ((fun q : UnifiedSpace H R =>
              (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)) ⁻¹' Set.Ioi thr)
            = hyperMeasure {θ : HyperSpace H R |
                thr < (1 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devRegimeParam x 0 m)} := by
          have hpre : (fun q : UnifiedSpace H R =>
                (1 / 2) * q.1 (.xiHostOs h) + (2 / 5) * q.1 (.devRegimeParam x 0 m)) ⁻¹' Set.Ioi thr
              = {θ : HyperSpace H R |
                  thr < (1 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devRegimeParam x 0 m)} ×ˢ Set.univ
              := by ext p; simp
          unfold unifiedMeasure; rw [hpre, Measure.prod_prod, measure_univ, mul_one]
        rw [hlift]
        let v41 : ℝ≥0 := ⟨41 / 100, by norm_num⟩
        have hpr := fp_prob_gaussian_gt (v := v41)
          (by change (0 : ℝ) < 41 / 100; norm_num) hl thr
        have hdiv : thr / Real.sqrt (v41 : ℝ) = z_cb := by
          dsimp only [thr, v41]
          exact mul_div_cancel_right₀ z_cb (Real.sqrt_pos.mpr (by norm_num)).ne'
        rw [hdiv] at hpr; exact hpr
      exact mul_le_mul_of_nonneg_left hgt_tail zero_le
    have hsum_Icc : ∑' m : ℤ, unifiedMeasure {q : UnifiedSpace H R | m0 q ≤ m ∧ m ≤ m1 q}
        = ENNReal.ofReal (1 + fpHostSwRateMean * L) := by
      have hcard_eq : ∀ q : UnifiedSpace H R,
          ∑' m : ℤ, Set.indicator {p : UnifiedSpace H R | m0 p ≤ m ∧ m ≤ m1 p} 1 q
          = (((m1 q - m0 q).toNat : ℕ) : ℝ≥0∞) + 1 := fun q => by
        rw [tsum_eq_sum (s := Finset.Icc (m0 q) (m1 q)) (fun m hm => by
          rw [Set.indicator_of_notMem]; intro hc; exact hm (Finset.mem_Icc.mpr hc))]
        have h1 : ∀ m ∈ Finset.Icc (m0 q) (m1 q),
            Set.indicator {p : UnifiedSpace H R | m0 p ≤ m ∧ m ≤ m1 p}
              (1 : UnifiedSpace H R → ℝ≥0∞) q = 1 := fun m hm => by
          rw [Set.indicator_of_mem (Finset.mem_Icc.mp hm)]; rfl
        have hsum1 : ∑ m ∈ Finset.Icc (m0 q) (m1 q),
              Set.indicator {p : UnifiedSpace H R | m0 p ≤ m ∧ m ≤ m1 p}
                (1 : UnifiedSpace H R → ℝ≥0∞) q
            = ∑ _m ∈ Finset.Icc (m0 q) (m1 q), (1 : ℝ≥0∞) := Finset.sum_congr rfl h1
        rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
        have hle : m0 q ≤ m1 q := by
          unfold m0 m1 PathSample.hostRegime regimeIdx
          exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left
            (by linarith) (PathSample.logNorm_pos _ _ _).le))
        have hsub : (m1 q + 1 - m0 q).toNat = (m1 q - m0 q).toNat + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]
      have hm_s : ∀ m : ℤ, MeasurableSet {p : UnifiedSpace H R | m0 p ≤ m ∧ m ≤ m1 p} := fun m =>
        (measurableSet_le hm0_m measurable_const).inter (measurableSet_le measurable_const hm1_m)
      calc ∑' m : ℤ, unifiedMeasure {q | m0 q ≤ m ∧ m ≤ m1 q}
          = ∑' m : ℤ, ∫⁻ q, Set.indicator {p | m0 p ≤ m ∧ m ≤ m1 p} 1 q ∂unifiedMeasure := by
            refine tsum_congr fun m => (lintegral_indicator_one (hm_s m)).symm
        _ = ∫⁻ q, ∑' m : ℤ, Set.indicator {p | m0 p ≤ m ∧ m ≤ m1 p} 1 q ∂unifiedMeasure :=
            (lintegral_tsum fun m => (measurable_const.indicator (hm_s m)).aemeasurable).symm
        _ = ∫⁻ q, ((((m1 q - m0 q).toNat : ℕ) : ℝ≥0∞) + 1) ∂unifiedMeasure := by
            simp_rw [hcard_eq]
        _ = (∫⁻ q, (((m1 q - m0 q).toNat : ℕ) : ℝ≥0∞) ∂unifiedMeasure) + 1 := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ = ENNReal.ofReal (fpHostSwRateMean * L) + ENNReal.ofReal 1 := by
            have heq := unified_hostSw_count_lintegral_eq (R := R) h (s := s) (t := s + L)
              (by linarith)
            rw [add_sub_cancel_left] at heq; rw [heq, ENNReal.ofReal_one]
        _ = ENNReal.ofReal (1 + fpHostSwRateMean * L) := by
            rw [add_comm, ← ENNReal.ofReal_add zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hL)]
    calc ∑' m : ℤ, ∫⁻ p, Set.indicator _ 1 p ∂unifiedMeasure
        ≤ ∑' m : ℤ, unifiedMeasure {q | m0 q ≤ m ∧ m ≤ m1 q}
            * ENNReal.ofReal (fpGaussTail z_cb) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (1 + fpHostSwRateMean * L) * ENNReal.ofReal (fpGaussTail z_cb) := by
          rw [ENNReal.tsum_mul_right, hsum_Icc]
      _ = ENNReal.ofReal (fpGaussTail z_cb * (1 + fpHostSwRateMean * L)) := by
          rw [mul_comm, ← ENNReal.ofReal_mul (fpGaussTail_nonneg z_cb)]
  have hmono : ∀ p : UnifiedSpace H R,
      (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
          (PathSample.hostRegime (extractHyper p.1) h (t₁ p))).filter fun m =>
        thr < (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)).card : ℝ≥0∞)
      ≤ (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h (t₀ p))
          (PathSample.hostRegime (extractHyper p.1) h (t₀ p + L))).filter fun m =>
        thr < (1 / 2) * p.1 (.xiHostOs h)
          + (2 / 5) * p.1 (.devRegimeParam x 0 m)).card : ℝ≥0∞) := by
    intro p
    refine Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ ?_))
    refine Finset.Icc_subset_Icc_right ?_
    unfold PathSample.hostRegime regimeIdx
    exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left
      (by linarith [ht_span p]) (PathSample.logNorm_pos _ _ _).le))
  refine (lintegral_mono hmono).trans ?_
  exact lintegral_unified_split_frozen_le isClockDevHyperCoord isClockDevDynCoord
    (τ := t₀)
    (F := fun p s => (((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h s)
        (PathSample.hostRegime (extractHyper p.1) h (s + L))).filter fun m =>
      thr < (1 / 2) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 0 m)).card : ℝ≥0∞))
    ht₀_cd
    (fun p₁ p₂ s hH _ => by
      have hhr : ∀ u, PathSample.hostRegime (extractHyper p₁.1) h u
          = PathSample.hostRegime (extractHyper p₂.1) h u := fun u => by
        unfold PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
        dsimp only
        rw [hH (.swHostCells h) (by simp [isClockDevHyperCoord]),
          hH (.swHostRateG h) (by simp [isClockDevHyperCoord])]
      have hxi : p₁.1 (.xiHostOs h) = p₂.1 (.xiHostOs h) :=
        hH (.xiHostOs h) (by simp [isClockDevHyperCoord])
      have hrg : ∀ m, p₁.1 (.devRegimeParam x 0 m) = p₂.1 (.devRegimeParam x 0 m) := fun m =>
        hH (.devRegimeParam x 0 m) (by simp [isClockDevHyperCoord])
      simp_rw [hhr, hxi, hrg])
    hdet

end RegimeSwitchCounts

/-! ## Section 4: i.i.d. `unitExp` Cover-Sum Chernoff, Dominated Convergence, & Epoch Count -/

section CoverSumChernoff

/-- **Chernoff tail for the i.i.d. `unitExp` callback-jitter cover sum
(`unified_devCb_cover_sum_prob_le`).** -/
theorem unified_devCb_cover_sum_prob_le (x : Option (Fin R)) (a N : ℕ)
    {c δ D_eff t θ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) (hD : 0 < D_eff) (ht : 0 < t)
    (htc : t * c < D_eff) :
    unifiedMeasure {p : UnifiedSpace H R |
        θ ≤ ∑ j ∈ Finset.Ico a (a + N), devCoverFun c δ D_eff (p.2 (.devCbExp x j))}
      ≤ ENNReal.ofReal (Real.exp ((N : ℝ) * Real.log (devCoverMgf c δ D_eff t) - t * θ)) := by
  let g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (t * devCoverFun c δ D_eff z))
  have hg_m : Measurable g := by
    have hcf : Measurable fun z : ℝ => devCoverFun c δ D_eff z := by
      unfold devCoverFun
      refine Measurable.ite ?_ (by fun_prop) measurable_const
      exact measurableSet_lt measurable_const
        (measurable_const.mul (measurable_const.max measurable_id))
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul hcf))
  have hind_all : iIndepFun (fun (j : ℕ) (ω : DynSpace H R) => g (ω (.devCbExp x j)))
      dynMeasure := by
    have hcoords := iIndepFun_dynCoords_fp (H := H) (R := R)
    have hinj : Function.Injective (fun j : ℕ => (DynCoord.devCbExp x j : DynCoord H R)) :=
      fun _ _ h => by injection h
    exact (hcoords.precomp hinj).comp (fun _ => g) (fun _ => hg_m)
  have hprod_int : ∫⁻ ω : DynSpace H R, (∏ j ∈ Finset.Ico a (a + N), g (ω (.devCbExp x j)))
        ∂dynMeasure
      = (ENNReal.ofReal (devCoverMgf c δ D_eff t)) ^ N := by
    have hprod_eq := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.Ico a (a + N))
      (fun (j : ℕ) (ω : DynSpace H R) => g (ω (.devCbExp x j))) hind_all
      (fun j => hg_m.comp (measurable_pi_apply _))
    rw [hprod_eq]
    have hterm : ∀ j : ℕ, ∫⁻ ω : DynSpace H R, g (ω (.devCbExp x j)) ∂dynMeasure
        = ENNReal.ofReal (devCoverMgf c δ D_eff t) := fun j => by
      have hlaw := hasLaw_dynCoord_fp (H := H) (R := R) (.devCbExp x j)
      rw [← lintegral_map hg_m (measurable_pi_apply _), hlaw.map_eq]
      exact fp_unitExp_exp_cover_lintegral hc hδ hD htc
    simp_rw [hterm, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hlift : unifiedMeasure {p : UnifiedSpace H R |
        θ ≤ ∑ j ∈ Finset.Ico a (a + N), devCoverFun c δ D_eff (p.2 (.devCbExp x j))}
      = dynMeasure {ω : DynSpace H R |
        θ ≤ ∑ j ∈ Finset.Ico a (a + N), devCoverFun c δ D_eff (ω (.devCbExp x j))} := by
    have hset : {p : UnifiedSpace H R |
          θ ≤ ∑ j ∈ Finset.Ico a (a + N), devCoverFun c δ D_eff (p.2 (.devCbExp x j))}
        = Set.univ ×ˢ {ω : DynSpace H R |
          θ ≤ ∑ j ∈ Finset.Ico a (a + N), devCoverFun c δ D_eff (ω (.devCbExp x j))} := by
      ext p; simp
    unfold unifiedMeasure; rw [hset, Measure.prod_prod, measure_univ, one_mul]
  rw [hlift]
  set S := {ω : DynSpace H R |
    θ ≤ ∑ j ∈ Finset.Ico a (a + N), devCoverFun c δ D_eff (ω (.devCbExp x j))}
  have hSm : MeasurableSet S := by
    have hcf : Measurable fun z : ℝ => devCoverFun c δ D_eff z := by
      unfold devCoverFun
      refine Measurable.ite ?_ (by fun_prop) measurable_const
      exact measurableSet_lt measurable_const
        (measurable_const.mul (measurable_const.max measurable_id))
    exact measurableSet_le measurable_const
      (Finset.measurable_sum _ fun j _ => hcf.comp (measurable_pi_apply _))
  have hprod_ge : ∀ ω ∈ S, ENNReal.ofReal (Real.exp (t * θ))
      ≤ ∏ j ∈ Finset.Ico a (a + N), g (ω (.devCbExp x j)) := fun ω hω => by
    have hsum_eq : ∏ j ∈ Finset.Ico a (a + N), g (ω (.devCbExp x j))
        = ENNReal.ofReal (Real.exp (t * ∑ j ∈ Finset.Ico a (a + N),
            devCoverFun c δ D_eff (ω (.devCbExp x j)))) := by
      dsimp only [g]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ← Real.exp_sum, Finset.mul_sum]
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht.le))
  have hmk : ENNReal.ofReal (Real.exp (t * θ)) * dynMeasure S
      ≤ (ENNReal.ofReal (devCoverMgf c δ D_eff t)) ^ N := by
    calc ENNReal.ofReal (Real.exp (t * θ)) * dynMeasure S
        = ∫⁻ _ω in S, ENNReal.ofReal (Real.exp (t * θ)) ∂dynMeasure := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in S, (∏ j ∈ Finset.Ico a (a + N), g (ω (.devCbExp x j))) ∂dynMeasure :=
          setLIntegral_mono' hSm hprod_ge
      _ ≤ ∫⁻ ω, (∏ j ∈ Finset.Ico a (a + N), g (ω (.devCbExp x j))) ∂dynMeasure :=
          (lintegral_mono_set (Set.subset_univ S)).trans_eq (setLIntegral_univ _)
      _ = (ENNReal.ofReal (devCoverMgf c δ D_eff t)) ^ N := hprod_int
  have hpos_e : 0 < Real.exp (t * θ) := Real.exp_pos _
  have hmgf_pos : 0 < devCoverMgf c δ D_eff t := devCoverMgf_pos hc hδ hD htc
  calc dynMeasure S
      ≤ (ENNReal.ofReal (devCoverMgf c δ D_eff t)) ^ N / ENNReal.ofReal (Real.exp (t * θ)) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpos_e).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
    _ = ENNReal.ofReal (Real.exp ((N : ℝ) * Real.log (devCoverMgf c δ D_eff t) - t * θ)) := by
        rw [← ENNReal.ofReal_pow hmgf_pos.le, ← ENNReal.ofReal_div_of_pos hpos_e]
        congr 1
        have hpow : devCoverMgf c δ D_eff t ^ N
            = Real.exp ((N : ℝ) * Real.log (devCoverMgf c δ D_eff t)) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hmgf_pos, Real.rpow_natCast]
        rw [hpow, ← Real.exp_sub]

/-- **Dominated-convergence helper (`tendsto_div_K_lintegral_min_zero`):**
for ANY measurable real-valued `f : UnifiedSpace H R → ℝ`,
`(∫⁻ p, ENNReal.ofReal (min (K : ℝ) (f p)) ∂unifiedMeasure) / K → 0` as `K → ∞`! -/
theorem tendsto_div_K_lintegral_min_zero {f : UnifiedSpace H R → ℝ} (hf_m : Measurable f) :
    Tendsto (fun K : ℕ =>
        (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (K : ℝ) (f p)) ∂unifiedMeasure)
          / (K : ℝ≥0∞)) atTop (nhds 0) := by
  have heq : ∀ᶠ K : ℕ in atTop,
      (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min (K : ℝ) (f p)) ∂unifiedMeasure) / (K : ℝ≥0∞)
        = ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (min 1 (f p / (K : ℝ))) ∂unifiedMeasure := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hKne0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hK)
    rw [div_eq_mul_inv, mul_comm, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hKne0)]
    refine lintegral_congr fun p => ?_
    rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_inv_of_pos hKpos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hKpos.le),
      mul_min_of_nonneg _ _ (inv_nonneg.mpr hKpos.le),
      inv_mul_cancel₀ hKpos.ne', inv_mul_eq_div]
  refine (tendsto_congr' heq).mpr ?_
  have hzero : (0 : ℝ≥0∞) = ∫⁻ _p : UnifiedSpace H R, (0 : ℝ≥0∞) ∂unifiedMeasure := by simp
  rw [hzero]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞))
    (fun K => ENNReal.measurable_ofReal.comp (measurable_const.min (hf_m.div_const (K : ℝ))))
    (fun K => Eventually.of_forall fun p => by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _))
    (by simp)
    (Eventually.of_forall fun p => ?_)
  have hlim_r : Tendsto (fun K : ℕ => min (1 : ℝ) (f p / (K : ℝ))) atTop (nhds (min 1 0)) :=
    tendsto_const_nhds.min (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [min_eq_right zero_le_one] at hlim_r
  have hcont : Continuous ENNReal.ofReal := ENNReal.continuous_ofReal
  have hcomp := (hcont.tendsto 0).comp hlim_r
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp

/-- **Linear deterministic epoch-count bound (`unified_epochId_count_le`):**
direct corollary of `unifiedHostStateAt_epochId_le` (`UnifiedClosedLoopPlayout`). -/
theorem unified_epochId_count_le [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) (h : H) (n : ℕ) :
    let w := unifiedWorld dep p
    let σ := unifiedSolution dep lookahead c u knobs
    let D_c := (dep.devBlockSize none : ℝ) / dep.rate
    ((unifiedHostStateAt dep lookahead c u knobs w la h n).epochId : ℝ)
      ≤ (((σ.states w la n).handedNext : ℝ) * D_c) / knobs.adaptTime := by
  intro w σ D_c
  obtain ⟨h1, h2, h3, h4⟩ := unifiedHostStateAt_epochId_le dep lookahead c u knobs w rfl la n
  have hDc_nn : 0 ≤ D_c := div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  have hle_ep : ((unifiedHostStateAt dep lookahead c u knobs w la h n).epochId : ℝ)
      ≤ ((unifiedHostStateAt dep lookahead c u knobs w la dep.sender n).epochId : ℝ) := by
    exact_mod_cast h4 h
  have hle_cap : ((unifiedHostStateAt dep lookahead c u knobs w la dep.sender n).epochCap : ℝ)
      ≤ ((σ.states w la n).handedNext : ℝ) := by
    rw [← h3]; exact_mod_cast h2
  have hmul : ((unifiedHostStateAt dep lookahead c u knobs w la h n).epochId : ℝ) * knobs.adaptTime
      ≤ ((σ.states w la n).handedNext : ℝ) * D_c := by
    calc ((unifiedHostStateAt dep lookahead c u knobs w la h n).epochId : ℝ) * knobs.adaptTime
        ≤ ((unifiedHostStateAt dep lookahead c u knobs w la dep.sender n).epochId : ℝ)
            * knobs.adaptTime :=
          mul_le_mul_of_nonneg_right hle_ep hk.adaptTime_pos.le
      _ ≤ ((unifiedHostStateAt dep lookahead c u knobs w la dep.sender n).epochCap : ℝ) * D_c := by
          unfold UnifiedConfig.ofDeployment UnifiedConfig.blockDur UnifiedConfig.capBlock at h1
          dsimp only at h1; rw [max_eq_right (dep.devBlockSize_pos none)] at h1; exact h1
      _ ≤ ((σ.states w la n).handedNext : ℝ) * D_c :=
          mul_le_mul_of_nonneg_right hle_cap hDc_nn
  exact (le_div_iff₀ hk.adaptTime_pos).mpr hmul

end CoverSumChernoff

end Unisono.Solutions.Adaptive.Unified
