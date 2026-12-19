/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightMutes
public import Unisono.Solutions.Adaptive.UnifiedTightRttOrder
public import Unisono.Solutions.Adaptive.UnifiedFullPriorDelays

/-!
# Sharpened Komatsu Tails, Full-Prior `L²` Moments & Sample-Path Lindley Busy Fractions (`UnifiedTightMoments`)

Supplies the exact unconditional full-prior probabilistic bounds on `UnifiedWorld` needed to close
the 6-objective optimality certificate in `UnifiedTightSyncL2`, `UnifiedTightLevelProb`, and
`UnifiedTightOptimal` (100% symbolic parametric in `dep`, `lookahead`, all 6 weights `c : Weights`,
and all knobs `knobs : TightKnobs ℝ`; zero hardcoded non-physical magic constants, zero knob tuning):

1. **Section 1 (`KomatsuRttAndTruncAsym`):**
   - `fpBaseRttKomatsu B` & `unified_baseRtt_gt_prob_komatsu_le`: sharp Komatsu Gaussian tail for
     `baseRtt > B` (`2.42%` at `B = 31 ms`).
   - `fpBaseRttTruncSq B` & `unified_baseRtt_sq_trunc_lintegral_le`: truncated `L²` bound
     `E[1_{baseRtt ≤ B} * baseRtt²]`.
   - `fpStaticAsymTruncSq B` & `unified_staticAsym_sq_trunc_lintegral_le`: truncated
     second-moment bound `E[1_{baseRtt ≤ B} * ((baseSplit - 1/2) * baseRtt)²]`.
   - `fpTruncXiNetExp α B` & `unified_baseRtt_trunc_xiNet_exp_le`: exact bivariate Gaussian Esscher
     tilt `E[1_{baseRtt i j ≤ B} * exp(α * xiNet h)] ≤ exp(α²/2) * komatsuCdfHi((log(1000B) - 7α/5)/σ)`.
   - `fpTargetLatSq` & `unified_targetLatencyAt_sq_lintegral_eq`: exact `E[targetLatencyAt²]`.
2. **Section 2 (`ClockDeviceDynMomentsAndTelescoping`):**
   - `lintegral_sq_stationaryPath_eq` (`E[(stationaryPath 1 1 y t)²] = 1`).
   - `fpHostLogRateSq`, `unified_hostClockRateEnv_sq_lintegral_le`,
     `unified_hostLogRateAt_sq_lintegral_le`, and `unified_hostPairClockRate_sq_lintegral_le`
     (`(67.6 ppm)²` RMS pairwise clock-skew envelope — 15× tighter than the `1000 ppm` clamp!).
   - `ownDevClockRateEnv`, `devClockRateEnv`, `fpClockSkewTail u`, and
     `unified_devLogRate_diff_gt_prob_le`: time-uniform full-prior tail for
     `∃ t, u / 2 < |devLogRate_out t - devLogRate_cap t|` (`≈ 0.21%` at `u = 1/1200`).
   - `fpDevReportNonOutSq` & `unified_devReportNonOut_sq_lintegral_le`: exact `L²` bound on
     non-outlier device timestamp error `(|gpErr| + |qErr|)²` (`(0.64 ms)²`).
   - `sum_pos_diff_le_half_add`: exact telescoping bound for upward level jumps.
3. **Section 3 (`SamplePathLindleyBusyFraction`):**
   - `backlog_step_le`: exact deterministic Lindley step inequality.
   - `discrete_backlog_pos_card_le`: zero-measure-theory Finset work-conservation bound.
   - `card_jump_random_times_le_two_mul_grid`: even/odd deterministic grid projection eliminating
     random-time Cox Fubini measurability.
   - `longRun_min_linear_finite_eq_zero`: dominated-convergence vanishing of finite initial
     backlog transients.
   - `longRun_cox_busy_of_inc_jump` & `fpCoxBusyRate blockDur`: unconditional `longRun` busy-count
     bound across random block clocks (`≈ 5.62%` combined across all 7 Cox processes at `5 ms`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pausedPath Tame backlog pairOf)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (hasLaw_hyperCoord_fp hasLaw_dynCoord_fp
  indepFun_hyper_of_disjoint indepFun_dyn_of_disjoint_fp lintegral_mul_of_indepFun
  lintegral_exp_of_hasLaw_gaussian lintegral_unified_fst lintegral_unified_regimeExp_eq
  hasLaw_unified_dynCoord indepFun_unified_dynCoord
  fp_measurable_hostRegime fp_measurable_targetRegime
  komatsuTail komatsuCdfHi
  gaussianReal_Ioi_le_komatsuTail gaussianReal_Iic_le_komatsuCdfHi gaussianReal_Iic_eq_Ioi_neg
  longRun_add_le longRun_const_mul_le
  fpHostPausedLoad fpHostPausedRate fpMediumStormLoad fpMediumStormRate
  fpLinkPausedLoad fpLinkPausedRate fpOutageLoad fpOutageRate
  fpChannelStormLoad fpChannelStormRate fpMacHolLoad fpMacHolRate
  fpDevBiasLoad fpDropProbCap fpMacExhaustCap fpNonCoxDelayMean fpTargetLatMean
  unified_hostPaused_inc_and_jump_le unified_mediumStorm_inc_and_jump_le
  unified_linkPaused_inc_and_jump_le unified_outage_inc_and_jump_le
  unified_channelStorm_inc_and_jump_le unified_macHolPaused_inc_and_jump_le)

variable {H : Type} {R : ℕ}

/-! ## Shared Gaussian & Komatsu Helpers -/

section SharedHelpers

private theorem komatsu_aux4_le_one {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt (2 / Real.pi) * Real.exp (-(y ^ 2 / 2)) / (y + Real.sqrt (y ^ 2 + 4)) ≤ 1 := by
  have hpi : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; exact Real.two_le_pi
  have hsq : Real.sqrt (2 / Real.pi) ≤ 1 :=
    (Real.sqrt_le_sqrt hpi).trans_eq Real.sqrt_one
  have hexp : Real.exp (-(y ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hnum : Real.sqrt (2 / Real.pi) * Real.exp (-(y ^ 2 / 2)) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul hsq hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hden : 1 ≤ y + Real.sqrt (y ^ 2 + 4) := by
    have h4 : (2 : ℝ) ≤ Real.sqrt (y ^ 2 + 4) := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  exact (div_le_one (by linarith)).mpr (hnum.trans hden)

theorem komatsuTail_nonneg (x : ℝ) : 0 ≤ komatsuTail x := by
  unfold komatsuTail
  split_ifs with hx
  · have hden : 0 < x + Real.sqrt (x ^ 2 + 2) := by positivity
    positivity
  · linarith [komatsu_aux4_le_one (by linarith : 0 ≤ -x)]

theorem komatsuCdfHi_nonneg (x : ℝ) : 0 ≤ komatsuCdfHi x := by
  unfold komatsuCdfHi
  split_ifs with hx
  · linarith [komatsu_aux4_le_one hx]
  · exact komatsuTail_nonneg (-x)

private theorem measurable_hyperRegimeEval {Z : ℤ → HyperSpace H R → ℝ}
    (hZ : ∀ m, Measurable (Z m)) {M : UnifiedSpace H R → ℤ} (hM : Measurable M) :
    Measurable fun p : UnifiedSpace H R => Z (M p) p.1 :=
  (measurable_from_prod_countable_right (f := fun q : ℤ × HyperSpace H R => Z q.1 q.2) hZ).comp
    (hM.prodMk measurable_fst)

end SharedHelpers

/-! ## Section 1: Sharpened Komatsu `baseRtt` Tail, Truncated Static Asymmetry & Target `L²` -/

section KomatsuRttAndTruncAsym

/-- Exact variance `σ² = (7/5)² + (49/100)² + (7/20)² = 23226 / 10000` of one-host `log(1000 * baseRtt)`. -/
def baseRttLogVar : ℝ := 23226 / 10000

theorem baseRttLogVar_pos : 0 < baseRttLogVar := by unfold baseRttLogVar; norm_num

/-- Sharpened Komatsu full-prior upper tail bound for `B < baseRtt θ i j` (`2.42%` at `B = 31 ms`). -/
def fpBaseRttKomatsu (B : ℝ) : ℝ :=
  if 1000 * B ≤ 1 then 1
  else min 1 (2 * komatsuTail (Real.log (1000 * B) / Real.sqrt baseRttLogVar))

theorem fpBaseRttKomatsu_nonneg (B : ℝ) : 0 ≤ fpBaseRttKomatsu B := by
  unfold fpBaseRttKomatsu
  split_ifs
  · norm_num
  · exact le_min (by norm_num) (mul_nonneg (by norm_num) (komatsuTail_nonneg _))

/-- Helper: exact standard-normal law for the single-host linear log-`baseRtt` exponent
`σ⁻¹ * ((7/5) * xiNet h + (49/100) * xiPairRoute z + (7/20) * pairBaseRttG z)`. -/
theorem hasLaw_baseRtt_stdNormal [DecidableEq H] {i j : H} (hij : i ≠ j) (h : H) :
    let z := pairOf i j hij
    let σ := Real.sqrt baseRttLogVar
    HasLaw (fun θ : HyperSpace H R =>
        σ⁻¹ * ((28 / 25 : ℝ) * θ .xiGlobalNet + (21 / 25 : ℝ) * θ (.xiHostNet h)
          + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)))
      (gaussianReal 0 1) hyperMeasure := by
  intro z σ
  let c1 : ℝ := 28 / 25
  let c2 : ℝ := 21 / 25
  let c3 : ℝ := 49 / 100
  let c4 : ℝ := 7 / 20
  have hsum_sq : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2 = baseRttLogVar := by
    dsimp only [c1, c2, c3, c4]; unfold baseRttLogVar; norm_num
  have hG1 := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) .xiGlobalNet) c1
  have hG2 := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) (.xiHostNet h)) c2
  have hG3 := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) (.xiPairRoute z)) c3
  have hG4 := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) (.pairBaseRttG z)) c4
  have hind12 : IndepFun (fun θ : HyperSpace H R => c1 * θ .xiGlobalNet)
      (fun θ : HyperSpace H R => c2 * θ (.xiHostNet h)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet}) (T := {.xiHostNet h})
      (by rw [Set.disjoint_iff]; rintro c ⟨rfl, hc2⟩; cases hc2)
      (f' := fun f => c1 * f ⟨.xiGlobalNet, by simp⟩)
      (g' := fun f => c2 * f ⟨.xiHostNet h, by simp⟩)
      (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
  have h12 := hasLaw_gaussian_add_indep hG1 hG2 hind12
  have hind123 : IndepFun (fun θ : HyperSpace H R =>
        c1 * θ .xiGlobalNet + c2 * θ (.xiHostNet h))
      (fun θ : HyperSpace H R => c3 * θ (.xiPairRoute z)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet h}) (T := {.xiPairRoute z})
      (by
        rw [Set.disjoint_iff]; rintro c ⟨hc1, hc2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
        rcases hc1 with rfl | rfl <;> cases hc2)
      (f' := fun f => c1 * f ⟨.xiGlobalNet, by simp⟩ + c2 * f ⟨.xiHostNet h, by simp⟩)
      (g' := fun f => c3 * f ⟨.xiPairRoute z, by simp⟩)
      (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
  have h123 := hasLaw_gaussian_add_indep h12 hG3 hind123
  have hind1234 : IndepFun (fun θ : HyperSpace H R =>
        c1 * θ .xiGlobalNet + c2 * θ (.xiHostNet h) + c3 * θ (.xiPairRoute z))
      (fun θ : HyperSpace H R => c4 * θ (.pairBaseRttG z)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet h, .xiPairRoute z})
      (T := {.pairBaseRttG z})
      (by
        rw [Set.disjoint_iff]; rintro c ⟨hc1, hc2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
        rcases hc1 with rfl | rfl | rfl <;> cases hc2)
      (f' := fun f => c1 * f ⟨.xiGlobalNet, by simp⟩ + c2 * f ⟨.xiHostNet h, by simp⟩
        + c3 * f ⟨.xiPairRoute z, by simp⟩)
      (g' := fun f => c4 * f ⟨.pairBaseRttG z, by simp⟩)
      (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
  have h1234 := hasLaw_gaussian_add_indep h123 hG4 hind1234
  have hdiv := hasLaw_gaussian_const_mul h1234 σ⁻¹
  have hv1 : NNReal.mk (σ⁻¹ ^ 2) (sq_nonneg σ⁻¹) *
      (NNReal.mk (c1 ^ 2) (sq_nonneg c1) * 1 + NNReal.mk (c2 ^ 2) (sq_nonneg c2) * 1
        + NNReal.mk (c3 ^ 2) (sq_nonneg c3) * 1 + NNReal.mk (c4 ^ 2) (sq_nonneg c4) * 1) = 1 := by
    apply NNReal.eq
    change (σ⁻¹) ^ 2 * (c1 ^ 2 * 1 + c2 ^ 2 * 1 + c3 ^ 2 * 1 + c4 ^ 2 * 1) = 1
    simp only [mul_one]
    rw [hsum_sq, inv_pow, Real.sq_sqrt baseRttLogVar_pos.le, inv_mul_cancel₀ baseRttLogVar_pos.ne']
  rw [hv1] at hdiv
  exact hdiv

/-- **Sharpened Komatsu full-prior `baseRtt` tail (`unified_baseRtt_gt_prob_komatsu_le`):**
for any `B > 0`, `hyperMeasure {θ | B < baseRtt θ i j} ≤ ofReal (fpBaseRttKomatsu B)` (`2.42%` at `31 ms`). -/
theorem unified_baseRtt_gt_prob_komatsu_le [DecidableEq H] (i j : H) {B : ℝ} (hB : 0 < B) :
    hyperMeasure {θ : HyperSpace H R | B < PathSample.baseRtt (extractHyper θ) i j}
      ≤ ENNReal.ofReal (fpBaseRttKomatsu B) := by
  unfold fpBaseRttKomatsu
  by_cases hBsmall : 1000 * B ≤ 1
  · rw [ite_eq_left hBsmall]; norm_num; exact prob_le_one
  · rw [ite_eq_right hBsmall]
    push Not at hBsmall
    set a : ℝ := Real.log (1000 * B)
    set σ : ℝ := Real.sqrt baseRttLogVar
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr baseRttLogVar_pos
    by_cases hij : i = j
    · subst hij
      have hemp : {θ : HyperSpace H R | B < PathSample.baseRtt (extractHyper θ) i i} = ∅ := by
        ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        unfold PathSample.baseRtt; rw [dite_eq_left rfl]; linarith
      rw [hemp, measure_empty]; exact zero_le
    · set z := pairOf i j hij
      have hlin_tail : ∀ h : H,
          hyperMeasure {θ : HyperSpace H R |
              a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) h
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)}
            ≤ ENNReal.ofReal (komatsuTail (a / σ)) := fun h => by
        set W : HyperSpace H R → ℝ := fun θ =>
          σ⁻¹ * ((28 / 25 : ℝ) * θ .xiGlobalNet + (21 / 25 : ℝ) * θ (.xiHostNet h)
            + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z))
        have hW_law := hasLaw_baseRtt_stdNormal (H := H) (R := R) hij h
        have hW_eq : ∀ θ : HyperSpace H R,
            (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) h
              + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)
            = σ * W θ := fun θ => by
          dsimp only [W]; unfold PathSample.xiNet
          change (7 / 5 : ℝ) * ((4 / 5 : ℝ) * θ .xiGlobalNet + (3 / 5 : ℝ) * θ (.xiHostNet h))
            + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z) = _
          field_simp [hσ_pos.ne']; ring
        have hset : {θ : HyperSpace H R |
              a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) h
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)}
            = W ⁻¹' Set.Ioi (a / σ) := by
          ext θ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
          rw [hW_eq θ, div_lt_iff₀ hσ_pos, mul_comm]
        have hWm : Measurable W := by dsimp only [W]; fun_prop
        have hpre := Measure.map_apply hWm (measurableSet_Ioi (a := a / σ)) (μ := hyperMeasure)
        rw [hW_law.map_eq] at hpre
        rw [hset, ← hpre]
        exact gaussianReal_Ioi_le_komatsuTail (a / σ)
      have hsub : {θ : HyperSpace H R | B < PathSample.baseRtt (extractHyper θ) i j}
          ⊆ {θ | a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) i
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)}
            ∪ {θ | a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) j
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)} := by
        intro θ hθ
        have hlt : B < PathSample.baseRtt (extractHyper θ) i j := hθ
        unfold PathSample.baseRtt PathSample.logNorm at hlt
        rw [dite_eq_right hij] at hlt; dsimp only [z] at hlt
        have hlog_lt : Real.log B < Real.log (1 / 1000 : ℝ)
            + 7 / 5 * (PathSample.xiPairNet (extractHyper θ) i j + 7 / 20 * θ (.xiPairRoute z))
            + 7 / 20 * θ (.pairBaseRttG z) := by
          have := Real.log_lt_log hB hlt; rwa [Real.log_exp] at this
        have ha_eq : a = Real.log B - Real.log (1 / 1000 : ℝ) := by
          dsimp only [a]
          rw [show (1000 : ℝ) * B = B / (1 / 1000 : ℝ) by ring, Real.log_div hB.ne' (by norm_num)]
        have hmax_lt : a < (7 / 5 : ℝ) * PathSample.xiPairNet (extractHyper θ) i j
            + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z) := by linarith
        unfold PathSample.xiPairNet at hmax_lt
        rcases le_total (PathSample.xiNet (extractHyper θ) i)
            (PathSample.xiNet (extractHyper θ) j) with hle | hle
        · right; rw [max_eq_right hle] at hmax_lt; exact hmax_lt
        · left; rw [max_eq_left hle] at hmax_lt; exact hmax_lt
      rw [ENNReal.ofReal_min]
      refine le_min (by rw [ENNReal.ofReal_one]; exact prob_le_one) ?_
      calc hyperMeasure {θ | B < PathSample.baseRtt (extractHyper θ) i j}
          ≤ hyperMeasure {θ | a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) i
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)}
            + hyperMeasure {θ | a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) j
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)} :=
              (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (komatsuTail (a / σ)) + ENNReal.ofReal (komatsuTail (a / σ)) :=
              add_le_add (hlin_tail i) (hlin_tail j)
        _ = ENNReal.ofReal (2 * komatsuTail (a / σ)) := by
              rw [← ENNReal.ofReal_add (komatsuTail_nonneg _) (komatsuTail_nonneg _), two_mul]

/-- Exact Esscher-tilt identity for `gaussianReal 0 1` on `Set.Iic z`:
`∫⁻ x, 1_{x ≤ z} * exp(α * x) ∂N(0,1) = exp(α² / 2) * N(0,1)(Iic (z - α))`. -/
private theorem lintegral_exp_indicator_Iic_gaussianReal_eq (α z : ℝ) :
    ∫⁻ x : ℝ, (Set.Iic z).indicator (fun y => ENNReal.ofReal (Real.exp (α * y))) x
        ∂(gaussianReal 0 1)
      = ENNReal.ofReal (Real.exp (α ^ 2 / 2)) * gaussianReal 0 1 (Set.Iic (z - α)) := by
  refine Eq.trans ?_ ((lintegral_normal_shift α
    (measurable_one.indicator (measurableSet_Iic (a := z)))).trans ?_)
  · refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Set.Iic z <;> simp [hx]
  · congr 1
    rw [← lintegral_indicator_one measurableSet_Iic]
    refine lintegral_congr fun x => ?_
    have he : x + α ∈ Set.Iic z ↔ x ∈ Set.Iic (z - α) := le_sub_iff_add_le.symm
    simp only [Set.indicator, he, Pi.one_apply]

theorem standardNormalMass_le_komatsu (x : ℝ) : standardNormalMass x ≤ komatsuCdfHi x := by
  rw [← ENNReal.ofReal_le_ofReal_iff (komatsuCdfHi_nonneg x), standardNormalMass,
    ofReal_measureReal]
  exact gaussianReal_Iic_le_komatsuCdfHi x

private theorem normal_cutoff_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hz : HasLaw Z (gaussianReal 0 1) P) (a z : ℝ) :
    ∫⁻ ω, (Set.Iic z).indicator (fun x => ENNReal.ofReal (Real.exp (a*x))) (Z ω) ∂P =
      ENNReal.ofReal (Real.exp (a^2/2) * standardNormalMass (z-a)) := by
  have hm : Measurable ((Set.Iic z).indicator fun x : ℝ => ENNReal.ofReal (Real.exp (a*x))) :=
    (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).indicator measurableSet_Iic
  rw [← lintegral_map' hm.aemeasurable hz.aemeasurable, hz.map_eq,
    lintegral_exp_indicator_Iic_gaussianReal_eq, ENNReal.ofReal_mul (Real.exp_pos _).le,
    standardNormalMass, ofReal_measureReal]

/-- Per-endpoint truncated second moment before testing which endpoint wins. -/
private theorem rttScore_lintegral_le [DecidableEq H] {i j : H} (hij : i ≠ j) (h : H) (b : ℝ) :
    let σ := Real.sqrt baseRttLogVar
    ∫⁻ θ : HyperSpace H R,
        rttScore b (sharedRttLog (pairOf i j hij) θ) (θ (.xiHostNet h)) ∂hyperMeasure ≤
      ENNReal.ofReal (Real.exp (2 * baseRttLogVar) * standardNormalMass (b / σ - 2 * σ)) := by
  intro σ
  let z := pairOf i j hij
  have hσ : 0 < σ := Real.sqrt_pos.mpr baseRttLogVar_pos
  have hb := normal_cutoff_moment
    (hasLaw_baseRtt_stdNormal (H := H) (R := R) hij h) (2 * σ) (b / σ)
  have hsq : (2 * σ) ^ 2 / 2 = 2 * baseRttLogVar := by
    rw [mul_pow, Real.sq_sqrt baseRttLogVar_pos.le]; ring
  rw [hsq] at hb
  refine le_trans (lintegral_mono fun θ => ?_) hb.le
  unfold rttScore
  split_ifs with hx
  · have he : σ⁻¹ * ((28 / 25 : ℝ) * θ .xiGlobalNet + (21 / 25 : ℝ) * θ (.xiHostNet h)
        + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)) =
        (sharedRttLog z θ + 21 / 25 * θ (.xiHostNet h)) / σ := by
      unfold sharedRttLog; ring
    rw [he, Set.indicator_of_mem (Set.mem_Iic.mpr (div_le_div_of_nonneg_right hx hσ.le))]
    rw [show 2 * σ * ((sharedRttLog z θ + 21 / 25 * θ (.xiHostNet h)) / σ) =
      2 * (sharedRttLog z θ + 21 / 25 * θ (.xiHostNet h)) by field_simp]
  · exact zero_le

theorem xiPairNet_max (i j : H) (θ : HyperSpace H R) :
    PathSample.xiPairNet (extractHyper θ) i j =
      4 / 5 * θ .xiGlobalNet + 3 / 5 * max (θ (.xiHostNet i)) (θ (.xiHostNet j)) := by
  have hm : Monotone (fun t : ℝ => 4 / 5 * θ .xiGlobalNet + 3 / 5 * t) :=
    fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num)) _
  exact (hm.map_max (a := θ (.xiHostNet i)) (b := θ (.xiHostNet j))).symm

theorem baseRtt_max_private [DecidableEq H] {i j : H} (hij : i ≠ j) (θ : HyperSpace H R) :
    PathSample.baseRtt (extractHyper θ) i j =
      1 / 1000 * Real.exp (sharedRttLog (pairOf i j hij) θ +
        21 / 25 * max (θ (.xiHostNet i)) (θ (.xiHostNet j))) := by
  let z := pairOf i j hij
  unfold PathSample.baseRtt PathSample.logNorm
  rw [dite_eq_right hij, ← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 1000), ← Real.exp_add,
    Real.log_exp]
  change Real.exp (Real.log (1 / 1000) + 7 / 5 *
    (PathSample.xiPairNet (extractHyper θ) i j + 7 / 20 * θ (.xiPairRoute z)) +
    7 / 20 * θ (.pairBaseRttG z)) = _
  rw [xiPairNet_max]
  unfold sharedRttLog
  dsimp only [z]
  congr 1; ring

private theorem baseRtt_max_charge [DecidableEq H] {i j : H} (hij : i ≠ j) (B : ℝ)
    (θ : HyperSpace H R) :
    let f := rttScore (Real.log (1000 * B)) (sharedRttLog (pairOf i j hij) θ)
    ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ') i j) ^ 2)) θ ≤
      ENNReal.ofReal (1 / 10 ^ 6) * f (max (θ (.xiHostNet i)) (θ (.xiHostNet j))) := by
  intro f
  by_cases h : PathSample.baseRtt (extractHyper θ) i j ≤ B
  · rw [Set.indicator_of_mem h]
    rw [baseRtt_max_private hij] at h ⊢
    let w := sharedRttLog (pairOf i j hij) θ
    let x : ℝ := θ (.xiHostNet i)
    let y : ℝ := θ (.xiHostNet j)
    have he : Real.exp (w + 21 / 25 * max x y) ≤ 1000 * B := by
      change 1 / 1000 * Real.exp (w + 21 / 25 * max x y) ≤ B at h
      linarith only [h]
    have hb := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hb
    rw [mul_pow, show (1 / 1000 : ℝ) ^ 2 = 1 / 10 ^ 6 by norm_num,
      ENNReal.ofReal_mul (by norm_num), ← Real.exp_natCast_mul, Nat.cast_ofNat]
    apply mul_le_mul_right
    have hs : ENNReal.ofReal (Real.exp (2 * (w + 21 / 25 * max x y))) =
        rttScore (Real.log (1000 * B)) w (max x y) := (ite_eq_left hb).symm
    exact hs.le
  · rw [Set.indicator_of_notMem h]; exact zero_le

/-- Probability bound for an endpoint being maximal after weighting by squared RTT. -/
def fpRttOrder : ℝ := standardNormalMass (2 * (21 / 25) / Real.sqrt 2)

theorem fpRttOrder_nonneg : 0 ≤ fpRttOrder := standardNormalMass_nonneg _

theorem fpRttOrder_lt_one : fpRttOrder < 1 := by
  refine lt_of_le_of_lt (standardNormalMass_le_komatsu _) ?_
  unfold komatsuCdfHi
  rw [ite_eq_left (by positivity)]
  exact sub_lt_self _ (by positivity)

/-- Truncated propagation moment. The endpoint comparison reduces the lognormal
term for every cutoff. The deterministic bound remains available for small cutoffs. -/
def fpBaseRttProductSq (B : ℝ) : ℝ :=
  if B ≤ 0 then 0
  else min (B ^ 2)
    ((2 / 10 ^ 6) * fpRttOrder * Real.exp (2 * baseRttLogVar)
      * standardNormalMass (Real.log (1000 * B) / Real.sqrt baseRttLogVar - 2 * Real.sqrt baseRttLogVar))

theorem fpBaseRttProductSq_nonneg (B : ℝ) : 0 ≤ fpBaseRttProductSq B := by
  unfold fpBaseRttProductSq
  split_ifs
  · exact le_rfl
  · have := fpRttOrder_nonneg
    exact le_min (sq_nonneg B) (mul_nonneg (by positivity) (standardNormalMass_nonneg _))

/-- **Truncated full-prior `baseRtt²` `L²` bound (`baseRtt_product_le`):**
for `i ≠ j`, `∫⁻ θ, 1_{baseRtt i j ≤ B} * (baseRtt i j)² ∂hyperMeasure ≤ ofReal (fpBaseRttProductSq B)`. -/
private theorem baseRtt_product_le [DecidableEq H] {i j : H} (hij : i ≠ j) (B : ℝ) :
    ∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ') i j) ^ 2)) θ
        ∂hyperMeasure
      ≤ ENNReal.ofReal (fpBaseRttProductSq B) := by
  by_cases hB : B ≤ 0
  · unfold fpBaseRttProductSq; rw [ite_eq_left hB, ENNReal.ofReal_zero]
    have h0 : ∀ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ') i j) ^ 2)) θ = 0 := fun θ => by
      apply Set.indicator_of_notMem
      change ¬ PathSample.baseRtt (extractHyper θ) i j ≤ B
      have hpos : 0 < PathSample.baseRtt (extractHyper θ) i j := by
        unfold PathSample.baseRtt; rw [dite_eq_right hij]; exact PathSample.logNorm_pos _ _ _
      linarith
    simp_rw [h0]; simp
  · push Not at hB
    unfold fpBaseRttProductSq; rw [ite_eq_right (not_le.mpr hB), ENNReal.ofReal_min]
    refine le_min ?_ ?_
    · calc _ ≤ ∫⁻ _ : HyperSpace H R, ENNReal.ofReal (B ^ 2) ∂hyperMeasure := by
              refine lintegral_mono fun θ => ?_
              by_cases hp : PathSample.baseRtt (extractHyper θ) i j ≤ B
              · rw [Set.indicator_of_mem hp]
                refine ENNReal.ofReal_le_ofReal ?_
                have hnn : 0 ≤ PathSample.baseRtt (extractHyper θ) i j := by
                  unfold PathSample.baseRtt; rw [dite_eq_right hij]
                  exact (PathSample.logNorm_pos _ _ _).le
                exact pow_le_pow_left₀ hnn hp 2
              · rw [Set.indicator_of_notMem hp]; exact zero_le
        _ = ENNReal.ofReal (B ^ 2) := by rw [lintegral_const, measure_univ, mul_one]
    · let b := Real.log (1000 * B)
      let σ := Real.sqrt baseRttLogVar
      let z := pairOf i j hij
      let F := fun (i' j' : H) (θ : HyperSpace H R) =>
        orderedRttScore b (sharedRttLog z θ) (θ (.xiHostNet i')) (θ (.xiHostNet j'))
      let M := Real.exp (2 * baseRttLogVar) * standardNormalMass (b / σ - 2 * σ)
      have hm : Measurable (F i j) := by
        apply measurable_orderedRttScore
        · unfold sharedRttLog; fun_prop
        · fun_prop
        · fun_prop
      have hu (i' j' : H) (hne : i' ≠ j') :
          ∫⁻ θ, F i' j' θ ∂hyperMeasure ≤ ENNReal.ofReal (fpRttOrder * M) := by
        rw [ENNReal.ofReal_mul fpRttOrder_nonneg]
        exact (lintegral_orderedRttScore_le hne z b).trans
          (mul_le_mul_right (rttScore_lintegral_le hij i' b) _)
      refine (lintegral_mono (μ := hyperMeasure) (baseRtt_max_charge hij B)).trans
        (le_trans (b := ∫⁻ θ, ENNReal.ofReal (1 / 10 ^ 6) * (F i j θ + F j i θ) ∂hyperMeasure)
          (lintegral_mono fun θ => mul_le_mul_right ?_ _) ?_)
      · dsimp only [F, orderedRttScore]
        rcases le_total (θ (.xiHostNet j) : ℝ) (θ (.xiHostNet i)) with h | h
        · rw [max_eq_left h, ite_eq_left h]; exact le_add_right le_rfl
        · rw [max_eq_right h, ite_eq_left h]; exact le_add_left le_rfl
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm]
      refine (mul_le_mul_right (add_le_add (hu i j hij) (hu j i hij.symm)) _).trans_eq ?_
      have hn := mul_nonneg fpRttOrder_nonneg
        (mul_nonneg (Real.exp_pos (2 * baseRttLogVar)).le (standardNormalMass_nonneg (b / σ - 2 * σ)))
      rw [← ENNReal.ofReal_add hn hn, ← ENNReal.ofReal_mul (by norm_num)]
      dsimp only [M, b, σ]
      congr 1; ring

/-- The smaller endpoint is always admitted when the geometric mean is.
Use this subset so the two parts of its squared multiplier factor exactly. -/
private def midPay (b m : ℝ) : ℝ≥0∞ :=
  if m ≤ b then ENNReal.ofReal (Real.exp (2*m)) else 0

private def contrastPay (d : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(2 * (21/25) / Real.sqrt 2) * |d|))

private theorem midPay_le (b w x y : ℝ) :
    rttScore b w (max x y) + midPay b (rttMid w x y) * contrastPay (rttContrast x y) ≤
      rttScore b w x + rttScore b w y := by
  have h : midPay b (rttMid w x y) * contrastPay (rttContrast x y) ≤ rttScore b w (min x y) := by
    unfold midPay contrastPay rttContrast rttMid
    split_ifs with hm
    · have hmin : w + 21 / 25 * min x y ≤ b := by
        rcases le_total x y with h | h
        · rw [min_eq_left h]; linarith only [hm, h]
        · rw [min_eq_right h]; linarith only [hm, h]
      rw [rttScore, ite_eq_left hmin, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt 2)⁻¹)]
      apply le_of_eq
      congr 2
      rw [show -(2 * (21 / 25) / Real.sqrt 2) * ((Real.sqrt 2)⁻¹ * |x - y|) =
          -(21/25) * |x-y| by
        rw [← mul_assoc, div_eq_mul_inv, neg_mul_eq_neg_mul, mul_assoc _ (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹, ← pow_two,
          inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        ring]
      rcases le_total x y with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [zero_mul]; exact zero_le
  refine (add_le_add le_rfl h).trans_eq ?_
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

private theorem contrastPay_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → ℝ} (hd : HasLaw D (gaussianReal 0 1) P) :
    ∫⁻ θ, contrastPay (D θ) ∂P =
      ENNReal.ofReal (2 * Real.exp ((21/25)^2) * (1 - fpRttOrder)) := by
  let a := 2 * (21/25) / Real.sqrt 2
  let f := (Set.Iic (0 : ℝ)).indicator fun x => ENNReal.ofReal (Real.exp (a*x))
  have hf : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Iic
  let μ := gaussianReal 0 1
  have hneg : HasLaw (fun x => -x) μ μ := by
    refine ⟨measurable_neg.aemeasurable, ?_⟩
    unfold μ
    rw [gaussianReal_map_neg, neg_zero]
  have hid : HasLaw id μ μ := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hc : Measurable contrastPay := by unfold contrastPay; fun_prop
  rw [← lintegral_map' hc.aemeasurable hd.aemeasurable, hd.map_eq]
  have hs : ∫⁻ x, contrastPay x ∂μ = (∫⁻ x, f (id x) ∂μ) + ∫⁻ x, f (-x) ∂μ := by
    have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    rw [← lintegral_add_left (show Measurable fun x => f (id x) from hf)]
    refine lintegral_congr_ae ?_
    filter_upwards [μ.ae_ne 0] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [contrastPay, f, a, abs_of_neg h, h.le, not_le.mpr h]
    · simp [contrastPay, f, a, abs_of_pos h, h.le, not_le.mpr h]
  have hp : standardNormalMass (0-a) = 1 - fpRttOrder := by
    change _ = 1 - standardNormalMass a
    unfold standardNormalMass
    rw [zero_sub, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
    exact congrArg ENNReal.toReal (by rw [gaussianReal_Iic_eq_Ioi_neg, neg_neg])
  have ha : a^2/2 = (21/25 : ℝ)^2 := by
    unfold a; rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  rw [hs]
  unfold f
  rw [normal_cutoff_moment hid, normal_cutoff_moment hneg, hp, ha, mul_assoc, two_mul,
    ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr fpRttOrder_lt_one.le))
      (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr fpRttOrder_lt_one.le))]

def rttMidMass (b : ℝ) : ℝ :=
  standardNormalMass (b / Real.sqrt rttMidVar - 2 * Real.sqrt rttMidVar)

private theorem midPay_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ}
    (hm : HasLaw (fun θ => (Real.sqrt rttMidVar)⁻¹ * M θ) (gaussianReal 0 1) P) (b : ℝ) :
    ∫⁻ θ, midPay b (M θ) ∂P = ENNReal.ofReal (Real.exp (2*rttMidVar) * rttMidMass b) := by
  let σ := Real.sqrt rttMidVar
  have hs : 0 < σ := Real.sqrt_pos.mpr rttMidVar_pos
  have ht := normal_cutoff_moment hm (2 * σ) (b / σ)
  rw [show (2 * σ)^2/2 = 2*rttMidVar by
    rw [mul_pow, Real.sq_sqrt rttMidVar_pos.le]; ring] at ht
  refine Eq.trans (lintegral_congr fun θ => ?_) ht
  change midPay b (M θ) = (Set.Iic (b / σ)).indicator
    (fun x => ENNReal.ofReal (Real.exp (2 * σ * x))) (σ⁻¹ * M θ)
  rw [← div_eq_inv_mul, Set.indicator, midPay]
  simp only [Set.mem_Iic, div_le_div_iff_of_pos_right hs,
    show 2 * σ * (M θ / σ) = 2 * M θ by field_simp]

private theorem mid_credit_integral {i j : H} (hij : i ≠ j) (z : {p : Sym2 H // ¬ p.IsDiag})
    (b : ℝ) :
    ∫⁻ θ : HyperSpace H R, midPay b (rttMid (sharedRttLog z θ)
        (θ (.xiHostNet i)) (θ (.xiHostNet j))) *
        contrastPay (rttContrast (θ (.xiHostNet i)) (θ (.xiHostNet j))) ∂hyperMeasure =
      ENNReal.ofReal (2 * Real.exp (2*baseRttLogVar) * ((1-fpRttOrder) * rttMidMass b)) := by
  let M := fun θ : HyperSpace H R =>
    rttMid (sharedRttLog z θ) (θ (.xiHostNet i)) (θ (.xiHostNet j))
  let D := fun θ : HyperSpace H R => rttContrast (θ (.xiHostNet i)) (θ (.xiHostNet j))
  obtain ⟨hm,hd,hi⟩ := rtt_mid_contrast_laws (R := R) hij z
  have hf : Measurable (midPay b) :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) measurable_const
  have hg : Measurable contrastPay := by unfold contrastPay; fun_prop
  have mm : Measurable M := by unfold M rttMid sharedRttLog; fun_prop
  have md : Measurable D := by unfold D rttContrast; fun_prop
  refine Eq.trans (lintegral_mul_of_indepFun (hf.comp mm) (hg.comp md) (hi.comp hf hg)) ?_
  rw [midPay_integral hm, contrastPay_integral hd,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
      (show 0 ≤ rttMidMass b from standardNormalMass_nonneg _))]
  congr 1
  rw [show 2 * baseRttLogVar = 2 * rttMidVar + (21/25)^2 by
    norm_num [baseRttLogVar, rttMidVar], Real.exp_add]
  ring

def rttEndpointMass (b : ℝ) : ℝ :=
  standardNormalMass (b / Real.sqrt baseRttLogVar - 2 * Real.sqrt baseRttLogVar)

private theorem max_score_le_midpoint [DecidableEq H] {i j : H} (hij : i ≠ j) (b : ℝ) :
    ∫⁻ θ : HyperSpace H R, rttScore b (sharedRttLog (pairOf i j hij) θ)
        (max (θ (.xiHostNet i)) (θ (.xiHostNet j))) ∂hyperMeasure ≤
      ENNReal.ofReal (2 * Real.exp (2*baseRttLogVar) *
        max 0 (rttEndpointMass b - (1 - fpRttOrder) * rttMidMass b)) := by
  let z := pairOf i j hij
  let X := fun (i : H) (θ : HyperSpace H R) => (θ (.xiHostNet i) : ℝ)
  have mw : Measurable (sharedRttLog (R := R) z) := by unfold sharedRttLog; fun_prop
  have mx (i : H) : Measurable (X i) := by unfold X; fun_prop
  have hn : 0 ≤ (1 - fpRttOrder) * rttMidMass b :=
    mul_nonneg (sub_nonneg.mpr fpRttOrder_lt_one.le) (standardNormalMass_nonneg _)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg (by positivity) hn)]
  apply ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
  rw [← mid_credit_integral (R := R) hij z,
    ← lintegral_add_left (measurable_rttScore b mw ((mx i).max (mx j)))]
  refine (lintegral_mono (μ := hyperMeasure) fun θ =>
    midPay_le b (sharedRttLog z θ) (X i θ) (X j θ)).trans ?_
  rw [lintegral_add_left (measurable_rttScore b mw (mx i))]
  refine (add_le_add (rttScore_lintegral_le hij i b) (rttScore_lintegral_le hij j b)).trans_eq ?_
  have h := mul_nonneg (Real.exp_pos (2*baseRttLogVar)).le
    (show 0 ≤ rttEndpointMass b from standardNormalMass_nonneg _)
  unfold rttEndpointMass at h ⊢
  rw [← ENNReal.ofReal_add h h, ← two_mul, ← mul_assoc]

/-- Subtract the admitted part of the smaller endpoint's second moment.
A nonpositive cutoff admits no positive RTT. -/
def fpBaseRttMidpointSq (B : ℝ) : ℝ :=
  if B ≤ 0 then 0 else
    let b := Real.log (1000 * B)
    2 / 10^6 * Real.exp (2*baseRttLogVar) *
      max 0 (rttEndpointMass b - (1 - fpRttOrder) * rttMidMass b)

/-- Both estimates hold for each cutoff, so the smaller can be chosen
without conditioning on the sampled environment. -/
def fpBaseRttTruncSq (B : ℝ) : ℝ := min (fpBaseRttProductSq B) (fpBaseRttMidpointSq B)

theorem fpBaseRttTruncSq_nonneg (B : ℝ) : 0 ≤ fpBaseRttTruncSq B := by
  refine le_min (fpBaseRttProductSq_nonneg B) ?_
  unfold fpBaseRttMidpointSq
  split
  · exact le_rfl
  · exact mul_nonneg (by positivity) (le_max_left ..)

theorem unified_baseRtt_sq_trunc_lintegral_le [DecidableEq H] {i j : H} (hij : i ≠ j) (B : ℝ) :
    ∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ') i j) ^ 2)) θ
        ∂hyperMeasure ≤ ENNReal.ofReal (fpBaseRttTruncSq B) := by
  rw [fpBaseRttTruncSq, ENNReal.ofReal_min]
  have hp := baseRtt_product_le (R := R) hij B
  refine le_min hp ?_
  by_cases h : B ≤ 0
  · simpa only [fpBaseRttMidpointSq, fpBaseRttProductSq, ite_eq_left h] using hp
  rw [fpBaseRttMidpointSq, ite_eq_right h]
  refine (lintegral_mono (μ := hyperMeasure) (baseRtt_max_charge hij B)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (max_score_le_midpoint hij _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- Truncated full-prior static-asymmetry second-moment bound on `{baseRtt ≤ B}`:
`≤ (81 / 1600) * fpBaseRttTruncSq B`. -/
def fpStaticAsymTruncSq (B : ℝ) : ℝ :=
  min fpStaticAsymSq ((81 / 1600) * fpBaseRttTruncSq B)

theorem fpStaticAsymTruncSq_nonneg (B : ℝ) : 0 ≤ fpStaticAsymTruncSq B :=
  le_min fpStaticAsymSq_nonneg (mul_nonneg (by norm_num) (fpBaseRttTruncSq_nonneg B))

/-- **Truncated full-prior static-asymmetry `L²` bound (`unified_staticAsym_sq_trunc_lintegral_le`):**
`∫⁻ p, 1_{baseRtt i j ≤ B} * ((baseSplit i j - 1/2) * baseRtt i j)² ∂unifiedMeasure ≤ ofReal (fpStaticAsymTruncSq B)`. -/
theorem unified_staticAsym_sq_trunc_lintegral_le [DecidableEq H] (i j : H) (B : ℝ) :
    ∫⁻ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
          (fun p' => ENNReal.ofReal (((PathSample.baseSplit (extractHyper p'.1) (extractDyn p'.2) i j - 1 / 2)
            * PathSample.baseRtt (extractHyper p'.1) i j) ^ 2)) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpStaticAsymTruncSq B) := by
  unfold fpStaticAsymTruncSq; rw [ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · refine (lintegral_mono fun p => Set.indicator_le_self _ _ p).trans ?_
    exact unified_staticAsym_sq_lintegral_le i j
  · by_cases hij : i = j
    · subst hij
      have h0 : ∀ p : UnifiedSpace H R,
          ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i i ≤ B}).indicator
            (fun p' => ENNReal.ofReal (((PathSample.baseSplit (extractHyper p'.1) (extractDyn p'.2) i i - 1 / 2)
              * PathSample.baseRtt (extractHyper p'.1) i i) ^ 2)) p = 0 := fun p => by
        by_cases hp : PathSample.baseRtt (extractHyper p.1) i i ≤ B
        · rw [Set.indicator_of_mem hp]; unfold PathSample.baseSplit; rw [dite_eq_left rfl]; simp
        · exact Set.indicator_of_notMem hp _
      simp_rw [h0]; simp
    · set z := pairOf i j hij
      have hpt : ∀ p : UnifiedSpace H R,
          ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
            (fun p' => ENNReal.ofReal (((PathSample.baseSplit (extractHyper p'.1) (extractDyn p'.2) i j - 1 / 2)
              * PathSample.baseRtt (extractHyper p'.1) i j) ^ 2)) p
          ≤ ENNReal.ofReal (81 / 1600)
              * ({θ : HyperSpace H R | PathSample.baseRtt (extractHyper θ) i j ≤ B}).indicator
                  (fun θ => ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i j) ^ 2)) p.1
              * ENNReal.ofReal ((p.2 (.pairSplitG z)) ^ 2) := fun p => by
        by_cases hp : PathSample.baseRtt (extractHyper p.1) i j ≤ B
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsp : |PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j - 1 / 2|
              ≤ (9 / 40 : ℝ) * |p.2 (.pairSplitG z)| := by
            unfold PathSample.baseSplit; rw [dite_eq_right hij]; dsimp only [z]
            have hlt1 : PathSample.splitSpread (extractHyper p.1) i j < 9 / 10 := by
              unfold PathSample.splitSpread; rw [dite_eq_right hij]; dsimp only
              have hs := sigmoid_lt_one (-6 / 5 + 7 / 5 *
                (PathSample.xiPairNet (extractHyper p.1) i j
                  + 2 / 5 * extractHyper p.1 (.xiPairRoute (pairOf i j hij)))
                + 3 / 10 * extractHyper p.1 (.pairSplitSpreadG (pairOf i j hij)))
              linarith
            have hpos := PathSample.splitSpread_pos (extractHyper p.1) i j
            have hED : (extractDyn p.2) (.pairSplitG (pairOf i j hij)) = p.2 (.pairSplitG (pairOf i j hij)) := rfl
            rw [hED]
            split_ifs
            · exact (abs_sigmoid_sub_half_le _).trans (by
                rw [abs_mul, abs_of_pos hpos]; nlinarith [abs_nonneg (p.2 (.pairSplitG z))])
            · exact (abs_sigmoid_sub_half_le _).trans (by
                rw [abs_neg, abs_mul, abs_of_pos hpos]; nlinarith [abs_nonneg (p.2 (.pairSplitG z))])
          have hsq : (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j - 1 / 2) ^ 2
              ≤ (81 / 1600 : ℝ) * (p.2 (.pairSplitG z)) ^ 2 := by
            calc _ = |PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j - 1 / 2| ^ 2 :=
                    (sq_abs _).symm
              _ ≤ ((9 / 40 : ℝ) * |p.2 (.pairSplitG z)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsp 2
              _ = (81 / 1600 : ℝ) * (p.2 (.pairSplitG z)) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
          rw [mul_pow]
          nlinarith [sq_nonneg (PathSample.baseRtt (extractHyper p.1) i j)]
        · rw [Set.indicator_of_notMem hp]; exact zero_le
      have hdyn1 : ∫⁻ ω : DynSpace H R, ENNReal.ofReal ((ω (.pairSplitG z)) ^ 2) ∂dynMeasure = 1 := by
        have hlaw : Measure.map (fun ω : DynSpace H R => ω (.pairSplitG z)) dynMeasure = gaussianReal 0 1 :=
          (hasLaw_dynCoord_fp (H := H) (R := R) (.pairSplitG z)).map_eq
        have hmap := lintegral_map (μ := dynMeasure) (f := fun x : ℝ => ENNReal.ofReal (x ^ 2))
          (by fun_prop) (measurable_pi_apply (DynCoord.pairSplitG z : DynCoord H R))
        rw [hlaw] at hmap; rw [← hmap]
        have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
          (memLp_id_gaussianReal 2).integrable_sq
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
        have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
          have hv := variance_id_gaussianReal (μ := 0) (v := 1)
          rw [variance_eq_integral aemeasurable_id] at hv
          simpa [integral_id_gaussianReal] using hv
        rw [hvar, ENNReal.ofReal_one]
      have hmRtt : Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
        have hrew : (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j)
            = fun θ => Real.exp (Real.log (1 / 1000)
              + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
                  ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
                + (7 / 20) * θ (.xiPairRoute z))
              + (7 / 20) * θ (.pairBaseRttG z)) := funext fun θ => by
          unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
          rw [dite_eq_right hij]; rfl
        rw [hrew]; fun_prop
      have hmInd : Measurable fun θ' : HyperSpace H R =>
          ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ') i j) ^ 2)) θ' :=
        (ENNReal.measurable_ofReal.comp (hmRtt.pow_const 2)).indicator
          (measurableSet_le hmRtt measurable_const)
      have hmH : Measurable fun θ : HyperSpace H R =>
          ENNReal.ofReal (81 / 1600)
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ') i j) ^ 2)) θ :=
        measurable_const.mul hmInd
      have hmD : Measurable fun ω : DynSpace H R => ENNReal.ofReal ((ω (.pairSplitG z)) ^ 2) := by
        fun_prop
      calc _ ≤ ∫⁻ p : UnifiedSpace H R,
              (ENNReal.ofReal (81 / 1600)
                * ({θ : HyperSpace H R | PathSample.baseRtt (extractHyper θ) i j ≤ B}).indicator
                    (fun θ => ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i j) ^ 2)) p.1)
              * ENNReal.ofReal ((p.2 (.pairSplitG z)) ^ 2) ∂(hyperMeasure.prod dynMeasure) :=
            lintegral_mono hpt
        _ = (∫⁻ θ, ENNReal.ofReal (81 / 1600)
                * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                    (fun θ' => ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ') i j) ^ 2)) θ
                ∂hyperMeasure)
            * (∫⁻ ω, ENNReal.ofReal ((ω (.pairSplitG z)) ^ 2) ∂dynMeasure) :=
              lintegral_prod_mul hmH.aemeasurable hmD.aemeasurable
        _ = ENNReal.ofReal (81 / 1600)
            * (∫⁻ θ, ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ') i j) ^ 2)) θ
                ∂hyperMeasure) := by
              rw [hdyn1, mul_one, lintegral_const_mul _ hmInd]
        _ ≤ ENNReal.ofReal (81 / 1600) * ENNReal.ofReal (fpBaseRttTruncSq B) := by
              gcongr; exact unified_baseRtt_sq_trunc_lintegral_le hij B
        _ = ENNReal.ofReal ((81 / 1600) * fpBaseRttTruncSq B) :=
              (ENNReal.ofReal_mul (by norm_num)).symm

/-- Exact truncated exponential moment of `xiNet` conditioned on `{baseRtt i j ≤ B}` (`i ≠ j`):
`exp(α² / 2) * komatsuCdfHi ((log(1000 * B) - (7 / 5) * α) / √baseRttLogVar)`. -/
def fpTruncXiNetExp (α B : ℝ) : ℝ :=
  if B ≤ 0 then 0
  else Real.exp (α ^ 2 / 2)
    * komatsuCdfHi ((Real.log (1000 * B) - (7 / 5) * α) / Real.sqrt baseRttLogVar)

theorem fpTruncXiNetExp_nonneg (α B : ℝ) : 0 ≤ fpTruncXiNetExp α B := by
  unfold fpTruncXiNetExp
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.exp_pos _).le (komatsuCdfHi_nonneg _)

/-- **Exact bivariate Gaussian Esscher tilt (`unified_baseRtt_trunc_xiNet_exp_le`):**
for `i ≠ j`, `h ∈ {i, j}`, any `α : ℝ` and `B : ℝ`:
`∫⁻ θ, 1_{baseRtt i j ≤ B} * exp(α * xiNet h) ∂hyperMeasure ≤ ofReal (fpTruncXiNetExp α B)`. -/
theorem unified_baseRtt_trunc_xiNet_exp_le [DecidableEq H] {i j h : H} (hij : i ≠ j)
    (hh : h = i ∨ h = j) (α B : ℝ) :
    ∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ') h))) θ
        ∂hyperMeasure
      ≤ ENNReal.ofReal (fpTruncXiNetExp α B) := by
  by_cases hB : B ≤ 0
  · unfold fpTruncXiNetExp; rw [ite_eq_left hB, ENNReal.ofReal_zero]
    have h0 : ∀ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ') h))) θ = 0 := fun θ => by
      apply Set.indicator_of_notMem
      change ¬ PathSample.baseRtt (extractHyper θ) i j ≤ B
      have hpos : 0 < PathSample.baseRtt (extractHyper θ) i j := by
        unfold PathSample.baseRtt; rw [dite_eq_right hij]; exact PathSample.logNorm_pos _ _ _
      linarith
    simp_rw [h0]; simp
  · push Not at hB
    unfold fpTruncXiNetExp; rw [ite_eq_right (not_le.mpr hB)]
    set z := pairOf i j hij
    set a := Real.log (1000 * B)
    set σ := Real.sqrt baseRttLogVar
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr baseRttLogVar_pos
    set X : HyperSpace H R → ℝ := fun θ => PathSample.xiNet (extractHyper θ) h
    set Y : HyperSpace H R → ℝ := fun θ =>
      (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)
    have hX_eq : X = fun θ => (4 / 5 : ℝ) * θ .xiGlobalNet + (3 / 5 : ℝ) * θ (.xiHostNet h) := by
      funext θ; rfl
    have hXm : Measurable X := by rw [hX_eq]; fun_prop
    have hYm : Measurable Y := by dsimp only [Y]; fun_prop
    have hX_law : HasLaw X (gaussianReal 0 1) hyperMeasure := by
      rw [hX_eq]
      have h1 := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) .xiGlobalNet) (4 / 5)
      have h2 := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) (.xiHostNet h)) (3 / 5)
      have hind : IndepFun (fun θ : HyperSpace H R => (4 / 5 : ℝ) * θ .xiGlobalNet)
          (fun θ : HyperSpace H R => (3 / 5 : ℝ) * θ (.xiHostNet h)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiGlobalNet}) (T := {.xiHostNet h})
          (by rw [Set.disjoint_iff]; rintro c ⟨rfl, hc2⟩; cases hc2)
          (f' := fun v => (4 / 5 : ℝ) * v ⟨.xiGlobalNet, by simp⟩)
          (g' := fun v => (3 / 5 : ℝ) * v ⟨.xiHostNet h, by simp⟩)
          (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
      have hsum := hasLaw_gaussian_add_indep h1 h2 hind
      have hv : NNReal.mk ((4 / 5 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0)
          + NNReal.mk ((3 / 5 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = 1 := by
        apply NNReal.eq; norm_num
      rwa [hv] at hsum
    set vR : ℝ≥0 := ⟨1813 / 5000, by norm_num⟩
    have hY_law : HasLaw Y (gaussianReal 0 vR) hyperMeasure := by
      have h1 := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) (.xiPairRoute z)) (49 / 100)
      have h2 := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) (.pairBaseRttG z)) (7 / 20)
      have hind : IndepFun (fun θ : HyperSpace H R => (49 / 100 : ℝ) * θ (.xiPairRoute z))
          (fun θ : HyperSpace H R => (7 / 20 : ℝ) * θ (.pairBaseRttG z)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiPairRoute z}) (T := {.pairBaseRttG z})
          (by rw [Set.disjoint_iff]; rintro c ⟨rfl, hc2⟩; cases hc2)
          (f' := fun v => (49 / 100 : ℝ) * v ⟨.xiPairRoute z, by simp⟩)
          (g' := fun v => (7 / 20 : ℝ) * v ⟨.pairBaseRttG z, by simp⟩)
          (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
      have hsum := hasLaw_gaussian_add_indep h1 h2 hind
      have hv : NNReal.mk ((49 / 100 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0)
          + NNReal.mk ((7 / 20 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = vR := by
        apply NNReal.eq; change ((49 / 100 : ℝ) ^ 2) * 1 + ((7 / 20 : ℝ) ^ 2) * 1 = 1813 / 5000
        norm_num
      rwa [hv] at hsum
    have hXY_ind : IndepFun X Y hyperMeasure := by
      rw [hX_eq]
      exact indepFun_hyper_of_disjoint
        (S := {.xiGlobalNet, .xiHostNet h}) (T := {.xiPairRoute z, .pairBaseRttG z})
        (by
          rw [Set.disjoint_iff]; intro c ⟨hc1, hc2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
          rcases hc1 with rfl | rfl <;> rcases hc2 with h' | h' <;> cases h')
        (f' := fun v => (4 / 5 : ℝ) * v ⟨.xiGlobalNet, by simp⟩
            + (3 / 5 : ℝ) * v ⟨.xiHostNet h, by simp⟩)
        (g' := fun v => (49 / 100 : ℝ) * v ⟨.xiPairRoute z, by simp⟩
            + (7 / 20 : ℝ) * v ⟨.pairBaseRttG z, by simp⟩)
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
    have hmap_prod : hyperMeasure.map (fun θ => (X θ, Y θ))
        = (gaussianReal 0 1).prod (gaussianReal 0 vR) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).mp hXY_ind,
        hX_law.map_eq, hY_law.map_eq]
    have hpt : ∀ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (α * X θ'))) θ
        ≤ ({q : ℝ × ℝ | (7 / 5 : ℝ) * q.1 + q.2 ≤ a}).indicator
            (fun q => ENNReal.ofReal (Real.exp (α * q.1))) (X θ, Y θ) := fun θ => by
      by_cases hp : PathSample.baseRtt (extractHyper θ) i j ≤ B
      · rw [Set.indicator_of_mem hp]
        have hlin : (7 / 5 : ℝ) * X θ + Y θ ≤ a := by
          unfold PathSample.baseRtt PathSample.logNorm at hp
          rw [dite_eq_right hij] at hp
          have h1 := Real.log_le_log (Real.exp_pos _) hp
          rw [Real.log_exp] at h1
          have ha_eq : a = Real.log B - Real.log (1 / 1000 : ℝ) := by
            dsimp only [a]
            rw [show (1000 : ℝ) * B = B / (1 / 1000 : ℝ) by ring, Real.log_div hB.ne' (by norm_num)]
          have hxi : X θ ≤ PathSample.xiPairNet (extractHyper θ) i j := by
            unfold PathSample.xiPairNet
            rcases hh with rfl | rfl
            · exact le_max_left _ _
            · exact le_max_right _ _
          have hEH_r : extractHyper θ (.xiPairRoute (pairOf i j hij)) = θ (.xiPairRoute z) := rfl
          have hEH_b : extractHyper θ (.pairBaseRttG (pairOf i j hij)) = θ (.pairBaseRttG z) := rfl
          rw [hEH_r, hEH_b] at h1
          dsimp only [Y]; linarith
        rw [Set.indicator_of_mem (show (X θ, Y θ) ∈ {q : ℝ × ℝ | (7 / 5 : ℝ) * q.1 + q.2 ≤ a} from hlin)]
      · rw [Set.indicator_of_notMem hp]; exact zero_le
    let f : ℝ × ℝ → ℝ≥0∞ := ({q : ℝ × ℝ | (7 / 5 : ℝ) * q.1 + q.2 ≤ a}).indicator
      fun q => ENNReal.ofReal (Real.exp (α * q.1))
    let S_shift : Set (ℝ × ℝ) := {q : ℝ × ℝ | (7 / 5 : ℝ) * q.1 + q.2 ≤ a - (7 / 5) * α}
    have hf_m : Measurable f :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul measurable_fst))).indicator
        (measurableSet_le ((measurable_const.mul measurable_fst).add measurable_snd) measurable_const)
    have hS_m : MeasurableSet S_shift :=
      measurableSet_le ((measurable_const.mul measurable_fst).add measurable_snd) measurable_const
    have hprod_eq : ∫⁻ q : ℝ × ℝ, f q ∂((gaussianReal 0 1).prod (gaussianReal 0 vR))
        = ENNReal.ofReal (Real.exp (α ^ 2 / 2))
            * ((gaussianReal 0 1).prod (gaussianReal 0 vR)) S_shift := by
      rw [lintegral_prod_symm _ hf_m.aemeasurable]
      have hinner : ∀ r : ℝ,
          ∫⁻ x : ℝ, f (x, r) ∂(gaussianReal 0 1)
            = ENNReal.ofReal (Real.exp (α ^ 2 / 2))
              * ∫⁻ x : ℝ, S_shift.indicator 1 (x, r) ∂(gaussianReal 0 1) := fun r => by
        have hf_eq : ∀ x : ℝ, f (x, r)
            = (Set.Iic ((a - r) / (7 / 5))).indicator (fun y => ENNReal.ofReal (Real.exp (α * y))) x := by
          intro x; dsimp only [f]
          by_cases hx : (7 / 5 : ℝ) * x + r ≤ a
          · have hx' : x ≤ (a - r) / (7 / 5) := by linarith
            rw [Set.indicator_of_mem (show (x, r) ∈ {q : ℝ × ℝ | (7 / 5 : ℝ) * q.1 + q.2 ≤ a} from hx),
              Set.indicator_of_mem (Set.mem_Iic.mpr hx')]
          · have hx' : ¬ (x ≤ (a - r) / (7 / 5)) := by linarith
            rw [Set.indicator_of_notMem (show (x, r) ∉ {q : ℝ × ℝ | (7 / 5 : ℝ) * q.1 + q.2 ≤ a} from hx),
              Set.indicator_of_notMem (show x ∉ Set.Iic ((a - r) / (7 / 5)) from hx')]
        have hS_eq : ∀ x : ℝ, S_shift.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, r)
            = (Set.Iic ((a - r) / (7 / 5) - α)).indicator (1 : ℝ → ℝ≥0∞) x := by
          intro x; dsimp only [S_shift]
          by_cases hx : (7 / 5 : ℝ) * x + r ≤ a - (7 / 5) * α
          · have hx' : x ≤ (a - r) / (7 / 5) - α := by linarith
            rw [Set.indicator_of_mem (show (x, r) ∈ {q : ℝ × ℝ | (7 / 5 : ℝ) * q.1 + q.2 ≤ a - (7 / 5) * α} from hx),
              Set.indicator_of_mem (Set.mem_Iic.mpr hx')]; rfl
          · have hx' : ¬ (x ≤ (a - r) / (7 / 5) - α) := by linarith
            rw [Set.indicator_of_notMem (show (x, r) ∉ {q : ℝ × ℝ | (7 / 5 : ℝ) * q.1 + q.2 ≤ a - (7 / 5) * α} from hx),
              Set.indicator_of_notMem (show x ∉ Set.Iic ((a - r) / (7 / 5) - α) from hx')]
        simp_rw [hf_eq, hS_eq]
        rw [lintegral_exp_indicator_Iic_gaussianReal_eq, lintegral_indicator_one measurableSet_Iic]
      simp_rw [hinner]
      have h1m : Measurable (S_shift.indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
        (measurable_const : Measurable (1 : ℝ × ℝ → ℝ≥0∞)).indicator hS_m
      have hm_inner : Measurable fun r : ℝ =>
          ∫⁻ x : ℝ, S_shift.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, r) ∂(gaussianReal 0 1) :=
        Measurable.lintegral_prod_left h1m
      rw [lintegral_const_mul _ hm_inner,
        ← lintegral_prod_symm _ h1m.aemeasurable,
        lintegral_indicator_one hS_m]
    have hS_prob : ((gaussianReal 0 1).prod (gaussianReal 0 vR)) S_shift
        ≤ ENNReal.ofReal (komatsuCdfHi ((a - (7 / 5) * α) / σ)) := by
      rw [← hmap_prod, Measure.map_apply (hXm.prodMk hYm) hS_m]
      set W : HyperSpace H R → ℝ := fun θ =>
        σ⁻¹ * ((28 / 25 : ℝ) * θ .xiGlobalNet + (21 / 25 : ℝ) * θ (.xiHostNet h)
          + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z))
      have hpre_eq : (fun θ => (X θ, Y θ)) ⁻¹' S_shift = W ⁻¹' Set.Iic ((a - (7 / 5) * α) / σ) := by
        ext θ; simp only [Set.mem_preimage, Set.mem_Iic, S_shift, Set.mem_ofPred_eq]
        rw [le_div_iff₀ hσ_pos]
        have heq : W θ * σ = (7 / 5 : ℝ) * X θ + Y θ := by
          dsimp only [W, X, Y]; unfold PathSample.xiNet
          change σ⁻¹ * ((28 / 25 : ℝ) * θ .xiGlobalNet + (21 / 25 : ℝ) * θ (.xiHostNet h)
              + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)) * σ
            = (7 / 5 : ℝ) * ((4 / 5 : ℝ) * θ .xiGlobalNet + (3 / 5 : ℝ) * θ (.xiHostNet h))
              + ((49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z))
          field_simp [hσ_pos.ne']; ring
        rw [heq]
      rw [hpre_eq]
      have hW_law := hasLaw_baseRtt_stdNormal (H := H) (R := R) hij h
      have hWm : Measurable W := by dsimp only [W]; fun_prop
      have hmap := Measure.map_apply hWm (measurableSet_Iic (a := (a - (7 / 5) * α) / σ))
        (μ := hyperMeasure)
      rw [hW_law.map_eq] at hmap
      rw [← hmap]
      exact gaussianReal_Iic_le_komatsuCdfHi _
    calc _ ≤ ∫⁻ θ : HyperSpace H R, f (X θ, Y θ) ∂hyperMeasure := lintegral_mono hpt
      _ = ∫⁻ q : ℝ × ℝ, f q ∂(hyperMeasure.map fun θ => (X θ, Y θ)) :=
            (lintegral_map hf_m (hXm.prodMk hYm)).symm
      _ = ENNReal.ofReal (Real.exp (α ^ 2 / 2))
            * ((gaussianReal 0 1).prod (gaussianReal 0 vR)) S_shift := by
            rw [hmap_prod, hprod_eq]
      _ ≤ ENNReal.ofReal (Real.exp (α ^ 2 / 2))
            * ENNReal.ofReal (komatsuCdfHi ((a - (7 / 5) * α) / σ)) := by gcongr
      _ = ENNReal.ofReal (Real.exp (α ^ 2 / 2) * komatsuCdfHi ((a - (7 / 5) * α) / σ)) :=
            (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- Exact closed-form full-prior second moment of `targetLatencyAt t` (`≈ 0.00319 s²`). -/
def fpTargetLatSq : ℝ := (1 / 400) * Real.exp (2 * (7 / 20 : ℝ) ^ 2)

theorem fpTargetLatSq_nonneg : 0 ≤ fpTargetLatSq := by unfold fpTargetLatSq; positivity

/-- **Exact full-prior `targetLatencyAt²` expectation (`unified_targetLatencyAt_sq_lintegral_eq`):**
`∫⁻ p, ofReal ((targetLatencyAt (τ p))²) ∂unifiedMeasure = ofReal fpTargetLatSq`. -/
theorem unified_targetLatencyAt_sq_lintegral_eq {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .targetRegimeParam 0 m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω)) :
    ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((PathSample.targetLatencyAt (extractHyper p.1) (τ p)) ^ 2) ∂unifiedMeasure
      = ENNReal.ofReal fpTargetLatSq := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.targetRegime (extractHyper p.1) (τ p)
  have hM_m : Measurable M := fp_measurable_targetRegime hτ_m
  have hrew : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal ((PathSample.targetLatencyAt (extractHyper p.1) (τ p)) ^ 2)
        = ENNReal.ofReal (1 / 400)
          * ENNReal.ofReal (Real.exp ((7 / 10 : ℝ) * p.1 (.targetRegimeParam 0 (M p)))) := fun p => by
    unfold PathSample.targetLatencyAt PathSample.logNorm M
    dsimp only
    have hEH : extractHyper p.1 (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper p.1) (τ p)))
        = p.1 (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper p.1) (τ p))) := rfl
    rw [hEH, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [← Real.exp_natCast_mul]; push_cast
    have h1 : (2 : ℝ) * (Real.log (1 / 20 : ℝ) + (7 / 20 : ℝ) * p.1 (.targetRegimeParam 0
          (PathSample.targetRegime (extractHyper p.1) (τ p))))
        = Real.log (1 / 400 : ℝ) + (7 / 10 : ℝ) * p.1 (.targetRegimeParam 0
          (PathSample.targetRegime (extractHyper p.1) (τ p))) := by
      have hlog : (2 : ℝ) * Real.log (1 / 20 : ℝ) = Real.log (1 / 400 : ℝ) := by
        rw [show (1 / 400 : ℝ) = (1 / 20 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    rw [h1, Real.exp_add, Real.exp_log (by norm_num)]
  simp_rw [hrew]
  rw [lintegral_unified_regimeExp_eq (c := fun m => .targetRegimeParam 0 m)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    measurable_const hM_m
    (fun m θ₁ θ₂ ω hne' => by
      have hM_eq : M (θ₁, ω) = M (θ₂, ω) := by
        unfold M PathSample.targetRegime PathSample.targetSwRate extractHyper extractHyperCoord
        dsimp only
        rw [hne' .swTargetCells (by simp), hne' .swTargetRateG (by simp), hτ_noG m θ₁ θ₂ ω hne']
      exact Prod.ext rfl hM_eq) (7 / 10),
    lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; unfold fpTargetLatSq; congr 2; ring

end KomatsuRttAndTruncAsym

/-! ## Section 2: Full-Prior Clock, Device `L²`/`L⁴` Moments & Telescoping Upward-Jump Identity -/

section ClockDeviceMomentsAndTelescoping

/-- Exact second moment of `stationaryPath σ τ y t` under `stationaryLaw σ τ`. -/
theorem lintegral_sq_stationaryPath_eq {σ τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∫⁻ y, ENNReal.ofReal ((stationaryPath σ τ y t) ^ 2) ∂(stationaryLaw σ τ)
      = ENNReal.ofReal (σ ^ 2) := by
  have hG := (isGaussianProcess_stationaryPath σ hτ).hasGaussianLaw_eval t
  have hL2 : MemLp (fun y => stationaryPath σ τ y t) 2 (stationaryLaw σ τ) := hG.memLp_two
  have hsq : Integrable (fun y => stationaryPath σ τ y t ^ 2) (stationaryLaw σ τ) := hL2.integrable_sq
  have hvar : ∫ y, stationaryPath σ τ y t ^ 2 ∂(stationaryLaw σ τ) = σ ^ 2 := by
    have h1 := variance_of_integral_eq_zero hL2.aemeasurable (integral_stationaryPath σ hτ t)
    have h2 := covariance_stationaryPath σ hτ t t
    rw [covariance_self hL2.aemeasurable] at h2
    rw [← h1, h2]; simp
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _), hvar]

/-- **Two-step Komatsu tail for `a₀ * exp(σ * G) * |Z| > T`** with independent standard normals
`G, Z ~ N(0, 1)` (100% symbolic in `a₀, σ, T > 0`; zero hardcoded constants!).
Partitioning at `z₁ = (2/5) * log(T / a₀) / σ` and `z₂ = (7/10) * log(T / a₀) / σ` gives
`< 0.3%` for clock-skew excursions `> u / 4` at `u = 1 / 1200`! -/
def logNormMulGaussTail (a₀ σ T : ℝ) : ℝ :=
  if T ≤ a₀ then 1
  else
    let L := Real.log (T / a₀) / σ
    let z₁ := (2 / 5) * L
    let z₂ := (7 / 10) * L
    min 1 (2 * komatsuTail (T / (a₀ * Real.exp (σ * z₁)))
      + komatsuTail z₁ * (2 * komatsuTail (T / (a₀ * Real.exp (σ * z₂))))
      + komatsuTail z₂)

theorem logNormMulGaussTail_nonneg (a₀ σ T : ℝ) : 0 ≤ logNormMulGaussTail a₀ σ T := by
  unfold logNormMulGaussTail
  split_ifs
  · norm_num
  · refine le_min (by norm_num) ?_
    have h1 := komatsuTail_nonneg (T / (a₀ * Real.exp (σ * ((2 / 5) * (Real.log (T / a₀) / σ)))))
    have h2 := komatsuTail_nonneg ((2 / 5) * (Real.log (T / a₀) / σ))
    have h3 := komatsuTail_nonneg (T / (a₀ * Real.exp (σ * ((7 / 10) * (Real.log (T / a₀) / σ)))))
    have h4 := komatsuTail_nonneg ((7 / 10) * (Real.log (T / a₀) / σ))
    positivity

theorem indep_logNorm_mul_abs_gaussian_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G Z : Ω → ℝ}
    (hG : HasLaw G (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hind : IndepFun G Z P) {a₀ σ T : ℝ} (ha₀ : 0 < a₀) (hσ : 0 < σ) :
    P {ω | T < a₀ * Real.exp (σ * G ω) * |Z ω|}
      ≤ ENNReal.ofReal (logNormMulGaussTail a₀ σ T) := by
  unfold logNormMulGaussTail
  by_cases hTa : T ≤ a₀
  · rw [ite_eq_left hTa, ENNReal.ofReal_one]; exact prob_le_one
  · rw [ite_eq_right hTa, ENNReal.ofReal_min]
    push Not at hTa
    refine le_min (by rw [ENNReal.ofReal_one]; exact prob_le_one) ?_
    set L := Real.log (T / a₀) / σ
    set z₁ := (2 / 5) * L
    set z₂ := (7 / 10) * L
    set t₁ := T / (a₀ * Real.exp (σ * z₁))
    set t₂ := T / (a₀ * Real.exp (σ * z₂))
    have habs_tail : ∀ t : ℝ, P {ω | t < |Z ω|} ≤ ENNReal.ofReal (2 * komatsuTail t) := fun t => by
      have hsub : {ω | t < |Z ω|} ⊆ (Z ⁻¹' Set.Ioi t) ∪ ((fun ω => -Z ω) ⁻¹' Set.Ioi t) := by
        intro ω hω; simp only [Set.mem_ofPred_eq] at hω
        rcases le_total 0 (Z ω) with h0 | h0
        · left; simp only [Set.mem_preimage, Set.mem_Ioi]; rwa [abs_of_nonneg h0] at hω
        · right; simp only [Set.mem_preimage, Set.mem_Ioi]; rwa [abs_of_nonpos h0] at hω
      have hZneg : HasLaw (fun ω => -Z ω) (gaussianReal 0 1) P := by
        have h := hasLaw_gaussian_const_mul hZ (-1)
        have hrew : (fun ω => (-1 : ℝ) * Z ω) = fun ω => -Z ω := funext fun ω => by ring
        rw [hrew] at h
        have hv : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = 1 := by
          apply NNReal.eq; norm_num
        rwa [hv] at h
      have h1 : P (Z ⁻¹' Set.Ioi t) ≤ ENNReal.ofReal (komatsuTail t) := by
        have hmap := Measure.map_apply_of_aemeasurable hZ.aemeasurable (measurableSet_Ioi (a := t))
        rw [hZ.map_eq] at hmap; rw [← hmap]; exact gaussianReal_Ioi_le_komatsuTail t
      have h2 : P ((fun ω => -Z ω) ⁻¹' Set.Ioi t) ≤ ENNReal.ofReal (komatsuTail t) := by
        have hmap := Measure.map_apply_of_aemeasurable hZneg.aemeasurable (measurableSet_Ioi (a := t))
        rw [hZneg.map_eq] at hmap; rw [← hmap]; exact gaussianReal_Ioi_le_komatsuTail t
      calc P {ω | t < |Z ω|}
          ≤ P (Z ⁻¹' Set.Ioi t) + P ((fun ω => -Z ω) ⁻¹' Set.Ioi t) :=
              (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (komatsuTail t) + ENNReal.ofReal (komatsuTail t) := add_le_add h1 h2
        _ = ENNReal.ofReal (2 * komatsuTail t) := by
              rw [← ENNReal.ofReal_add (komatsuTail_nonneg _) (komatsuTail_nonneg _), two_mul]
    have hG_tail : ∀ z : ℝ, P (G ⁻¹' Set.Ioi z) ≤ ENNReal.ofReal (komatsuTail z) := fun z => by
      have hmap := Measure.map_apply_of_aemeasurable hG.aemeasurable (measurableSet_Ioi (a := z))
      rw [hG.map_eq] at hmap; rw [← hmap]; exact gaussianReal_Ioi_le_komatsuTail z
    have hsub : {ω | T < a₀ * Real.exp (σ * G ω) * |Z ω|}
        ⊆ {ω | t₁ < |Z ω|}
          ∪ ((G ⁻¹' Set.Ioi z₁) ∩ {ω | t₂ < |Z ω|})
          ∪ (G ⁻¹' Set.Ioi z₂) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      by_cases h1 : G ω ≤ z₁
      · left; left; simp only [Set.mem_ofPred_eq]
        have hexp : a₀ * Real.exp (σ * G ω) ≤ a₀ * Real.exp (σ * z₁) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 hσ.le)) ha₀.le
        have hmul : T < a₀ * Real.exp (σ * z₁) * |Z ω| :=
          lt_of_lt_of_le hω (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
        exact (div_lt_iff₀ (mul_pos ha₀ (Real.exp_pos _))).mpr (by linarith)
      · push Not at h1
        by_cases h2 : G ω ≤ z₂
        · left; right; refine ⟨h1, ?_⟩; simp only [Set.mem_ofPred_eq]
          have hexp : a₀ * Real.exp (σ * G ω) ≤ a₀ * Real.exp (σ * z₂) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hσ.le)) ha₀.le
          have hmul : T < a₀ * Real.exp (σ * z₂) * |Z ω| :=
            lt_of_lt_of_le hω (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
          exact (div_lt_iff₀ (mul_pos ha₀ (Real.exp_pos _))).mpr (by linarith)
        · right; push Not at h2; exact h2
    have hmid : P ((G ⁻¹' Set.Ioi z₁) ∩ {ω | t₂ < |Z ω|})
        ≤ ENNReal.ofReal (komatsuTail z₁ * (2 * komatsuTail t₂)) := by
      have hsetZ : {ω | t₂ < |Z ω|} = Z ⁻¹' {x : ℝ | t₂ < |x|} := rfl
      have hmZ : MeasurableSet {x : ℝ | t₂ < |x|} := measurableSet_lt measurable_const measurable_abs
      rw [hsetZ, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi hmZ]
      rw [ENNReal.ofReal_mul (komatsuTail_nonneg _)]
      exact mul_le_mul' (hG_tail z₁) (habs_tail t₂)
    calc P {ω | T < a₀ * Real.exp (σ * G ω) * |Z ω|}
        ≤ P {ω | t₁ < |Z ω|}
            + P ((G ⁻¹' Set.Ioi z₁) ∩ {ω | t₂ < |Z ω|})
            + P (G ⁻¹' Set.Ioi z₂) :=
              (measure_mono hsub).trans ((measure_union_le _ _).trans
                (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ ENNReal.ofReal (2 * komatsuTail t₁)
            + ENNReal.ofReal (komatsuTail z₁ * (2 * komatsuTail t₂))
            + ENNReal.ofReal (komatsuTail z₂) := add_le_add (add_le_add (habs_tail t₁) hmid) (hG_tail z₂)
      _ = ENNReal.ofReal (2 * komatsuTail t₁ + komatsuTail z₁ * (2 * komatsuTail t₂) + komatsuTail z₂) := by
            have h1n : 0 ≤ 2 * komatsuTail t₁ := mul_nonneg (by norm_num) (komatsuTail_nonneg _)
            have h2n : 0 ≤ komatsuTail z₁ * (2 * komatsuTail t₂) :=
              mul_nonneg (komatsuTail_nonneg _) (mul_nonneg (by norm_num) (komatsuTail_nonneg _))
            rw [← ENNReal.ofReal_add h1n h2n,
              ← ENNReal.ofReal_add (add_nonneg h1n h2n) (komatsuTail_nonneg _)]

/-- Exact closed-form full-prior second-moment cap on `rawHostLogRateAt h t` and `hostLogRateAt h t`
(`≈ 1.14 × 10⁻⁹`, i.e., `33.8 ppm` RMS!). -/
def fpHostLogRateSq : ℝ :=
  3 * ((11 / (4 * 10 ^ 10 : ℝ)) * Real.exp (8 / 25))

theorem fpHostLogRateSq_nonneg : 0 ≤ fpHostLogRateSq := by unfold fpHostLogRateSq; positivity

/-- **Full-prior `L²` bound on `hostClockRateEnv p h` (`unified_hostClockRateEnv_sq_lintegral_le`):**
`∫⁻ p, ofReal ((hostClockRateEnv p h)²) ∂unifiedMeasure ≤ ofReal fpHostLogRateSq` (`(33.8 ppm)²`). -/
theorem unified_hostClockRateEnv_sq_lintegral_le (h : H) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((hostClockRateEnv p h) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpHostLogRateSq := by
  have hpt : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal ((hostClockRateEnv p h) ^ 2)
        ≤ ENNReal.ofReal 3
            * (ENNReal.ofReal ((PathSample.hostSkewScale (extractHyper p.1) h) ^ 2
                  * (p.2 (.hostLogRateG h)) ^ 2)
              + ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper p.1) h 0) ^ 2)
              + ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper p.1) h 1) ^ 2)) := fun p => by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold hostClockRateEnv
    have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have hsq0 : |PathSample.hostSkewScale (extractHyper p.1) h * (extractDyn p.2) (.hostLogRateG h)| ^ 2
        = PathSample.hostSkewScale (extractHyper p.1) h ^ 2 * p.2 (.hostLogRateG h) ^ 2 := by
      have hED : (extractDyn p.2) (.hostLogRateG h) = p.2 (.hostLogRateG h) := rfl
      rw [hED, sq_abs, mul_pow]
    have hle := h3
      |PathSample.hostSkewScale (extractHyper p.1) h * (extractDyn p.2) (.hostLogRateG h)|
      (PathSample.hostWanderAmp (extractHyper p.1) h 0)
      (PathSample.hostWanderAmp (extractHyper p.1) h 1)
    linarith
  have hterm0 : ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((PathSample.hostSkewScale (extractHyper p.1) h) ^ 2
          * (p.2 (.hostLogRateG h)) ^ 2) ∂unifiedMeasure
      = ENNReal.ofReal ((3 / 200000 : ℝ) ^ 2 * Real.exp (8 / 25)) := by
    have hsep : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal ((PathSample.hostSkewScale (extractHyper p.1) h) ^ 2 * (p.2 (.hostLogRateG h)) ^ 2)
        = ENNReal.ofReal ((PathSample.hostSkewScale (extractHyper p.1) h) ^ 2)
          * ENNReal.ofReal ((p.2 (.hostLogRateG h)) ^ 2) := fun p => ENNReal.ofReal_mul (sq_nonneg _)
    simp_rw [hsep]
    have hm1 : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal ((PathSample.hostSkewScale (extractHyper θ) h) ^ 2) := by
      unfold PathSample.hostSkewScale PathSample.logNorm extractHyper extractHyperCoord
      dsimp only; fun_prop
    have hm2 : Measurable fun ω : DynSpace H R => ENNReal.ofReal ((ω (.hostLogRateG h)) ^ 2) := by
      fun_prop
    show ∫⁻ p : UnifiedSpace H R, _ ∂(hyperMeasure.prod dynMeasure) = _
    rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
    have hdyn1 : ∫⁻ ω : DynSpace H R, ENNReal.ofReal ((ω (.hostLogRateG h)) ^ 2) ∂dynMeasure = 1 := by
      have hlaw : Measure.map (fun ω : DynSpace H R => ω (.hostLogRateG h)) dynMeasure = gaussianReal 0 1 :=
        (hasLaw_dynCoord_fp (H := H) (R := R) (.hostLogRateG h)).map_eq
      have hmap := lintegral_map (μ := dynMeasure) (f := fun x : ℝ => ENNReal.ofReal (x ^ 2))
        (by fun_prop) (measurable_pi_apply (DynCoord.hostLogRateG h : DynCoord H R))
      rw [hlaw] at hmap; rw [← hmap]
      have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
      have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
        have hv := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral aemeasurable_id] at hv
        simpa [integral_id_gaussianReal] using hv
      rw [hvar, ENNReal.ofReal_one]
    rw [hdyn1, mul_one]
    have hrew : ∀ θ : HyperSpace H R,
        ENNReal.ofReal ((PathSample.hostSkewScale (extractHyper θ) h) ^ 2)
        = ENNReal.ofReal ((3 / 200000 : ℝ) ^ 2)
          * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * θ (.hostSkewScaleG h))) := fun θ => by
      unfold PathSample.hostSkewScale PathSample.logNorm
      have hEH : extractHyper θ (.hostSkewScaleG h) = θ (.hostSkewScaleG h) := rfl
      rw [hEH, ← ENNReal.ofReal_mul (by norm_num)]; congr 1
      rw [← Real.exp_natCast_mul]; push_cast
      rw [show (2 : ℝ) * (Real.log (3 / 200000) + 2 / 5 * θ (.hostSkewScaleG h))
          = Real.log ((3 / 200000 : ℝ) ^ 2) + (4 / 5 : ℝ) * θ (.hostSkewScaleG h) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_add, Real.exp_log (by norm_num)]
    simp_rw [hrew]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.hostSkewScaleG h)) (4 / 5),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 2; norm_num
  have htermW : ∀ k : Fin 2,
      ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper p.1) h k) ^ 2) ∂unifiedMeasure
      = ENNReal.ofReal ((1 / 200000 : ℝ) ^ 2 * Real.exp (8 / 25)) := fun k => by
    have hmH : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper θ) h k) ^ 2) := by
      unfold PathSample.hostWanderAmp PathSample.logNorm extractHyper extractHyperCoord
      dsimp only; fun_prop
    rw [lintegral_unified_fst hmH]
    have hrew : ∀ θ : HyperSpace H R,
        ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper θ) h k) ^ 2)
        = ENNReal.ofReal ((1 / 200000 : ℝ) ^ 2)
          * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * θ (.hostWanderAmpG h k))) := fun θ => by
      unfold PathSample.hostWanderAmp PathSample.logNorm
      have hEH : extractHyper θ (.hostWanderAmpG h k) = θ (.hostWanderAmpG h k) := rfl
      rw [hEH, ← ENNReal.ofReal_mul (by norm_num)]; congr 1
      rw [← Real.exp_natCast_mul]; push_cast
      rw [show (2 : ℝ) * (Real.log (1 / 200000) + 2 / 5 * θ (.hostWanderAmpG h k))
          = Real.log ((1 / 200000 : ℝ) ^ 2) + (4 / 5 : ℝ) * θ (.hostWanderAmpG h k) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_add, Real.exp_log (by norm_num)]
    simp_rw [hrew]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.hostWanderAmpG h k)) (4 / 5),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 2; norm_num
  have hmT0 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((PathSample.hostSkewScale (extractHyper p.1) h) ^ 2
        * (p.2 (.hostLogRateG h)) ^ 2) := by
    unfold PathSample.hostSkewScale PathSample.logNorm extractHyper extractHyperCoord
    dsimp only; fun_prop
  have hmTW : ∀ k : Fin 2, Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper p.1) h k) ^ 2) := fun k => by
    unfold PathSample.hostWanderAmp PathSample.logNorm extractHyper extractHyperCoord
    dsimp only; fun_prop
  have hmSum01 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((PathSample.hostSkewScale (extractHyper p.1) h) ^ 2
        * (p.2 (.hostLogRateG h)) ^ 2)
      + ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper p.1) h 0) ^ 2) := hmT0.add (hmTW 0)
  have hmSum012 : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((PathSample.hostSkewScale (extractHyper p.1) h) ^ 2
        * (p.2 (.hostLogRateG h)) ^ 2)
      + ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper p.1) h 0) ^ 2)
      + ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper p.1) h 1) ^ 2) := hmSum01.add (hmTW 1)
  calc _ ≤ ∫⁻ p, ENNReal.ofReal 3
            * (ENNReal.ofReal ((PathSample.hostSkewScale (extractHyper p.1) h) ^ 2
                * (p.2 (.hostLogRateG h)) ^ 2)
              + ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper p.1) h 0) ^ 2)
              + ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper p.1) h 1) ^ 2))
            ∂unifiedMeasure := lintegral_mono hpt
    _ = ENNReal.ofReal 3
          * ((∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((PathSample.hostSkewScale (extractHyper p.1) h) ^ 2
                * (p.2 (.hostLogRateG h)) ^ 2) ∂unifiedMeasure)
            + (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper p.1) h 0) ^ 2)
                ∂unifiedMeasure)
            + (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((PathSample.hostWanderAmp (extractHyper p.1) h 1) ^ 2)
                ∂unifiedMeasure)) := by
          rw [lintegral_const_mul _ hmSum012, lintegral_add_left hmSum01, lintegral_add_left hmT0]
    _ = ENNReal.ofReal fpHostLogRateSq := by
          rw [hterm0, htermW 0, htermW 1,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; unfold fpHostLogRateSq; ring

/-- **Full-prior `L²` bound on `hostLogRateAt h t` (`unified_hostLogRateAt_sq_lintegral_le`):**
`∫⁻ p, ofReal ((hostLogRateAt h t)²) ∂unifiedMeasure ≤ ofReal fpHostLogRateSq` (`(33.8 ppm)²`). -/
theorem unified_hostLogRateAt_sq_lintegral_le (h : H) (t : Time) :
    ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal ((PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h t) ^ 2)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal fpHostLogRateSq := by
  refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans
    (unified_hostClockRateEnv_sq_lintegral_le h)
  have h1 := (abs_hostLogRateAt_le_env p h t).trans (min_le_right _ _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rwa [sq_abs] at hsq

/-- **Full-prior `L²` bound on `hostPairClockRate dep p h` (`unified_hostPairClockRate_sq_lintegral_le`):**
`∫⁻ p, ofReal ((hostPairClockRate dep p h)²) ∂unifiedMeasure ≤ ofReal (4 * exp(4κ) * fpHostLogRateSq)`
(`(67.6 ppm)²` — 15× tighter than the worst-case `1000 ppm` oscillator clamp!). -/
theorem unified_hostPairClockRate_sq_lintegral_le (dep : Deployment H R) (h : H) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((hostPairClockRate dep p h) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal (4 * Real.exp (4 * maxClockLogRate) * fpHostLogRateSq) := by
  have hmEnv : ∀ h' : H, Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((hostClockRateEnv p h') ^ 2) := fun h' => by
    unfold hostClockRateEnv PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.logNorm
      extractHyper extractHyperCoord extractDyn extractDynCoord
    dsimp only; fun_prop
  have hpt : ∀ p : UnifiedSpace H R,
      ENNReal.ofReal ((hostPairClockRate dep p h) ^ 2)
        ≤ ENNReal.ofReal (2 * Real.exp (4 * maxClockLogRate))
            * (ENNReal.ofReal ((hostClockRateEnv p h) ^ 2)
              + ENNReal.ofReal ((hostClockRateEnv p dep.sender) ^ 2)) := fun p => by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : hostPairClockRate dep p h
        ≤ Real.exp (2 * maxClockLogRate) * (hostClockRateEnv p h + hostClockRateEnv p dep.sender) :=
      min_le_right _ _
    have hsq := pow_le_pow_left₀ (hostPairClockRate_nonneg dep p h) hle 2
    have hexp2 : Real.exp (2 * maxClockLogRate) ^ 2 = Real.exp (4 * maxClockLogRate) := by
      rw [← Real.exp_natCast_mul]; push_cast; congr 1; ring
    have h2 : (hostClockRateEnv p h + hostClockRateEnv p dep.sender) ^ 2
        ≤ 2 * ((hostClockRateEnv p h) ^ 2 + (hostClockRateEnv p dep.sender) ^ 2) := by
      nlinarith [sq_nonneg (hostClockRateEnv p h - hostClockRateEnv p dep.sender)]
    rw [mul_pow, hexp2] at hsq
    nlinarith [Real.exp_pos (4 * maxClockLogRate)]
  have hmSum : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((hostClockRateEnv p h) ^ 2)
        + ENNReal.ofReal ((hostClockRateEnv p dep.sender) ^ 2) := (hmEnv h).add (hmEnv dep.sender)
  calc _ ≤ ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (2 * Real.exp (4 * maxClockLogRate))
              * (ENNReal.ofReal ((hostClockRateEnv p h) ^ 2)
                + ENNReal.ofReal ((hostClockRateEnv p dep.sender) ^ 2)) ∂unifiedMeasure :=
          lintegral_mono hpt
    _ = ENNReal.ofReal (2 * Real.exp (4 * maxClockLogRate))
          * ((∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((hostClockRateEnv p h) ^ 2) ∂unifiedMeasure)
            + (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((hostClockRateEnv p dep.sender) ^ 2)
                ∂unifiedMeasure)) := by
          rw [lintegral_const_mul _ hmSum, lintegral_add_left (hmEnv h)]
    _ ≤ ENNReal.ofReal (2 * Real.exp (4 * maxClockLogRate))
          * (ENNReal.ofReal fpHostLogRateSq + ENNReal.ofReal fpHostLogRateSq) := by
          gcongr
          · exact unified_hostClockRateEnv_sq_lintegral_le h
          · exact unified_hostClockRateEnv_sq_lintegral_le dep.sender
    _ = ENNReal.ofReal (4 * Real.exp (4 * maxClockLogRate) * fpHostLogRateSq) := by
          rw [← ENNReal.ofReal_add fpHostLogRateSq_nonneg fpHostLogRateSq_nonneg,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- Exact Komatsu tail for a pure log-normal `a₀ * exp(σ * G)` (`G ~ N(0, 1)`). -/
def logNormTail (a₀ σ T : ℝ) : ℝ :=
  if T ≤ 0 then 1 else komatsuTail (Real.log (T / a₀) / σ)

theorem logNormTail_nonneg (a₀ σ T : ℝ) : 0 ≤ logNormTail a₀ σ T := by
  unfold logNormTail
  split_ifs
  · norm_num
  · exact komatsuTail_nonneg _

theorem logNorm_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) P) {a₀ σ T : ℝ} (ha₀ : 0 < a₀) (hσ : 0 < σ) :
    P {ω | T < PathSample.logNorm (Real.log a₀) σ (G ω)} ≤ ENNReal.ofReal (logNormTail a₀ σ T) := by
  unfold logNormTail
  by_cases hT : T ≤ 0
  · rw [ite_eq_left hT, ENNReal.ofReal_one]; exact prob_le_one
  · rw [ite_eq_right hT]; push Not at hT
    have hset : {ω | T < PathSample.logNorm (Real.log a₀) σ (G ω)}
        = G ⁻¹' Set.Ioi (Real.log (T / a₀) / σ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, PathSample.logNorm]
      rw [Real.exp_add, Real.exp_log ha₀, div_lt_iff₀ hσ, mul_comm (G ω) σ,
        Real.log_lt_iff_lt_exp (div_pos hT ha₀), div_lt_iff₀ ha₀, mul_comm (Real.exp _) a₀]
    rw [hset]
    have hmap := Measure.map_apply_of_aemeasurable hG.aemeasurable
      (measurableSet_Ioi (a := Real.log (T / a₀) / σ))
    rw [hG.map_eq] at hmap; rw [← hmap]
    exact gaussianReal_Ioi_le_komatsuTail _

/-- Time-independent own-oscillator log-rate envelope for audio device `x`. -/
def ownDevClockRateEnv (p : UnifiedSpace H R) (x : Option (Fin R)) : ℝ :=
  |PathSample.devSkewScale (extractHyper p.1) x * (extractDyn p.2) (.devLogRateG x)|
    + PathSample.devWanderAmp (extractHyper p.1) x 0
    + PathSample.devWanderAmp (extractHyper p.1) x 1

/-- Time-independent device oscillator log-rate envelope (bounds `|devLogRateAt dep x t|` for ALL
`t : Time` simultaneously!). -/
def devClockRateEnv (dep : Deployment H R) (p : UnifiedSpace H R) (x : Option (Fin R)) : ℝ :=
  max (hostClockRateEnv p (PathSample.devHost dep x)) (ownDevClockRateEnv p x)

theorem abs_devLogRateAt_le_env (dep : Deployment H R) (p : UnifiedSpace H R)
    (x : Option (Fin R)) (t : Time) :
    |PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep x t|
      ≤ devClockRateEnv dep p x := by
  unfold PathSample.devLogRateAt devClockRateEnv
  refine (abs_clampLogRate_le_abs _).trans ?_
  set α := sigmoid (extractHyper p.1 (.devHostCouplingG x))
  have hα0 : 0 ≤ α := (sigmoid_pos _).le
  have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr (sigmoid_lt_one _).le
  have hrawH : |PathSample.rawHostLogRateAt (extractHyper p.1) (extractDyn p.2)
      (PathSample.devHost dep x) t| ≤ hostClockRateEnv p (PathSample.devHost dep x) := by
    unfold PathSample.rawHostLogRateAt hostClockRateEnv; rw [Fin.sum_univ_two]
    have hamp0 : 0 < PathSample.hostWanderAmp (extractHyper p.1) (PathSample.devHost dep x) 0 :=
      PathSample.logNorm_pos _ _ _
    have htime0 : 0 < PathSample.hostWanderTime (extractHyper p.1) (PathSample.devHost dep x) 0 :=
      PathSample.logNorm_pos _ _ _
    have hamp1 : 0 < PathSample.hostWanderAmp (extractHyper p.1) (PathSample.devHost dep x) 1 :=
      PathSample.logNorm_pos _ _ _
    have htime1 : 0 < PathSample.hostWanderTime (extractHyper p.1) (PathSample.devHost dep x) 1 :=
      PathSample.logNorm_pos _ _ _
    have hb0 := abs_scaledBand_le hamp0.le htime0 ((extractDyn p.2) (.hostWanderGP (PathSample.devHost dep x) 0)) t
    have hb1 := abs_scaledBand_le hamp1.le htime1 ((extractDyn p.2) (.hostWanderGP (PathSample.devHost dep x) 1)) t
    have h1 := abs_add_le
      (PathSample.hostSkewScale (extractHyper p.1) (PathSample.devHost dep x)
        * (extractDyn p.2) (.hostLogRateG (PathSample.devHost dep x)))
      (scaledBand (PathSample.hostWanderAmp (extractHyper p.1) (PathSample.devHost dep x) 0)
          (PathSample.hostWanderTime (extractHyper p.1) (PathSample.devHost dep x) 0)
          ((extractDyn p.2) (.hostWanderGP (PathSample.devHost dep x) 0)) t
        + scaledBand (PathSample.hostWanderAmp (extractHyper p.1) (PathSample.devHost dep x) 1)
          (PathSample.hostWanderTime (extractHyper p.1) (PathSample.devHost dep x) 1)
          ((extractDyn p.2) (.hostWanderGP (PathSample.devHost dep x) 1)) t)
    have h2 := abs_add_le
      (scaledBand (PathSample.hostWanderAmp (extractHyper p.1) (PathSample.devHost dep x) 0)
          (PathSample.hostWanderTime (extractHyper p.1) (PathSample.devHost dep x) 0)
          ((extractDyn p.2) (.hostWanderGP (PathSample.devHost dep x) 0)) t)
      (scaledBand (PathSample.hostWanderAmp (extractHyper p.1) (PathSample.devHost dep x) 1)
          (PathSample.hostWanderTime (extractHyper p.1) (PathSample.devHost dep x) 1)
          ((extractDyn p.2) (.hostWanderGP (PathSample.devHost dep x) 1)) t)
    linarith
  have hrawD : |PathSample.ownDevLogRateAt (extractHyper p.1) (extractDyn p.2) x t|
      ≤ ownDevClockRateEnv p x := by
    unfold PathSample.ownDevLogRateAt ownDevClockRateEnv; rw [Fin.sum_univ_two]
    have hamp0 : 0 < PathSample.devWanderAmp (extractHyper p.1) x 0 := PathSample.logNorm_pos _ _ _
    have htime0 : 0 < PathSample.devWanderTime (extractHyper p.1) x 0 := PathSample.logNorm_pos _ _ _
    have hamp1 : 0 < PathSample.devWanderAmp (extractHyper p.1) x 1 := PathSample.logNorm_pos _ _ _
    have htime1 : 0 < PathSample.devWanderTime (extractHyper p.1) x 1 := PathSample.logNorm_pos _ _ _
    have hb0 := abs_scaledBand_le hamp0.le htime0 ((extractDyn p.2) (.devWanderGP x 0)) t
    have hb1 := abs_scaledBand_le hamp1.le htime1 ((extractDyn p.2) (.devWanderGP x 1)) t
    have h1 := abs_add_le
      (PathSample.devSkewScale (extractHyper p.1) x * (extractDyn p.2) (.devLogRateG x))
      (scaledBand (PathSample.devWanderAmp (extractHyper p.1) x 0)
          (PathSample.devWanderTime (extractHyper p.1) x 0) ((extractDyn p.2) (.devWanderGP x 0)) t
        + scaledBand (PathSample.devWanderAmp (extractHyper p.1) x 1)
          (PathSample.devWanderTime (extractHyper p.1) x 1) ((extractDyn p.2) (.devWanderGP x 1)) t)
    have h2 := abs_add_le
      (scaledBand (PathSample.devWanderAmp (extractHyper p.1) x 0)
          (PathSample.devWanderTime (extractHyper p.1) x 0) ((extractDyn p.2) (.devWanderGP x 0)) t)
      (scaledBand (PathSample.devWanderAmp (extractHyper p.1) x 1)
          (PathSample.devWanderTime (extractHyper p.1) x 1) ((extractDyn p.2) (.devWanderGP x 1)) t)
    linarith
  have htri := abs_add_le
    (α * PathSample.rawHostLogRateAt (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x) t)
    ((1 - α) * PathSample.ownDevLogRateAt (extractHyper p.1) (extractDyn p.2) x t)
  rw [abs_mul, abs_of_nonneg hα0, abs_mul, abs_of_nonneg hα1] at htri
  have hm1 : hostClockRateEnv p (PathSample.devHost dep x)
      ≤ max (hostClockRateEnv p (PathSample.devHost dep x)) (ownDevClockRateEnv p x) := le_max_left _ _
  have hm2 : ownDevClockRateEnv p x
      ≤ max (hostClockRateEnv p (PathSample.devHost dep x)) (ownDevClockRateEnv p x) := le_max_right _ _
  nlinarith

/-- Symbolic full-prior time-uniform clock-skew excursion bound for
`∃ t, u / 2 < |devLogRate_out t - devLogRate_cap t|`
(100% parametric in `u = knobs.speedBound`; `≈ 0.21%` at `u = 1 / 1200` simultaneously over all `t`!). -/
def fpClockSkewTail (u : ℝ) : ℝ :=
  min 1 (4 * (logNormMulGaussTail (3 / 200000) (2 / 5) ((3 / 16) * u)
    + 2 * logNormTail (1 / 200000) (2 / 5) ((1 / 32) * u)))

theorem fpClockSkewTail_nonneg (u : ℝ) : 0 ≤ fpClockSkewTail u := by
  unfold fpClockSkewTail
  exact le_min (by norm_num) (mul_nonneg (by norm_num)
    (add_nonneg (logNormMulGaussTail_nonneg _ _ _)
      (mul_nonneg (by norm_num) (logNormTail_nonneg _ _ _))))

private theorem unified_env_gt_prob_le_aux {G : HyperSpace H R → ℝ} {Z : DynSpace H R → ℝ}
    {W0 W1 : HyperSpace H R → ℝ}
    (hGm : Measurable G) (hZm : Measurable Z) (hW0m : Measurable W0) (hW1m : Measurable W1)
    (hG : HasLaw G (gaussianReal 0 1) hyperMeasure) (hZ : HasLaw Z (gaussianReal 0 1) dynMeasure)
    (hW0 : HasLaw W0 (gaussianReal 0 1) hyperMeasure) (hW1 : HasLaw W1 (gaussianReal 0 1) hyperMeasure)
    (u : ℝ) :
    unifiedMeasure {p : UnifiedSpace H R | u / 4 <
        |PathSample.logNorm (Real.log (3 / 200000)) (2 / 5) (G p.1) * Z p.2|
          + PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) (W0 p.1)
          + PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) (W1 p.1)}
      ≤ ENNReal.ofReal (logNormMulGaussTail (3 / 200000) (2 / 5) ((3 / 16) * u)
          + 2 * logNormTail (1 / 200000) (2 / 5) ((1 / 32) * u)) := by
  have hsub : {p : UnifiedSpace H R | u / 4 <
        |PathSample.logNorm (Real.log (3 / 200000)) (2 / 5) (G p.1) * Z p.2|
          + PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) (W0 p.1)
          + PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) (W1 p.1)}
      ⊆ {p : UnifiedSpace H R | (3 / 16) * u < (3 / 200000 : ℝ) * Real.exp ((2 / 5 : ℝ) * G p.1) * |Z p.2|}
        ∪ {p : UnifiedSpace H R | (1 / 32) * u < PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) (W0 p.1)}
        ∪ {p : UnifiedSpace H R | (1 / 32) * u < PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) (W1 p.1)} := by
    intro p hp; simp only [Set.mem_ofPred_eq] at hp
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hlog : |PathSample.logNorm (Real.log (3 / 200000)) (2 / 5) (G p.1) * Z p.2|
        = (3 / 200000 : ℝ) * Real.exp ((2 / 5 : ℝ) * G p.1) * |Z p.2| := by
      unfold PathSample.logNorm
      rw [Real.exp_add, Real.exp_log (by norm_num), abs_mul,
        abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))]
    linarith
  have hGu : HasLaw (fun p : UnifiedSpace H R => G p.1) (gaussianReal 0 1) unifiedMeasure :=
    { aemeasurable := (hGm.comp measurable_fst).aemeasurable
      map_eq := by
        show (hyperMeasure.prod dynMeasure).map (G ∘ Prod.fst) = gaussianReal 0 1
        rw [← Measure.map_map hGm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, hG.map_eq] }
  have hZu : HasLaw (fun p : UnifiedSpace H R => Z p.2) (gaussianReal 0 1) unifiedMeasure :=
    { aemeasurable := (hZm.comp measurable_snd).aemeasurable
      map_eq := by
        show (hyperMeasure.prod dynMeasure).map (Z ∘ Prod.snd) = gaussianReal 0 1
        rw [← Measure.map_map hZm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, hZ.map_eq] }
  have hW0u : HasLaw (fun p : UnifiedSpace H R => W0 p.1) (gaussianReal 0 1) unifiedMeasure :=
    { aemeasurable := (hW0m.comp measurable_fst).aemeasurable
      map_eq := by
        show (hyperMeasure.prod dynMeasure).map (W0 ∘ Prod.fst) = gaussianReal 0 1
        rw [← Measure.map_map hW0m measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, hW0.map_eq] }
  have hW1u : HasLaw (fun p : UnifiedSpace H R => W1 p.1) (gaussianReal 0 1) unifiedMeasure :=
    { aemeasurable := (hW1m.comp measurable_fst).aemeasurable
      map_eq := by
        show (hyperMeasure.prod dynMeasure).map (W1 ∘ Prod.fst) = gaussianReal 0 1
        rw [← Measure.map_map hW1m measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, hW1.map_eq] }
  have hind : IndepFun (fun p : UnifiedSpace H R => G p.1) (fun p : UnifiedSpace H R => Z p.2)
      unifiedMeasure := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hGu.aemeasurable hZu.aemeasurable, hGu.map_eq, hZu.map_eq]
    show (hyperMeasure.prod dynMeasure).map (Prod.map G Z) = (gaussianReal 0 1).prod (gaussianReal 0 1)
    rw [← Measure.map_prod_map hyperMeasure dynMeasure hGm hZm, hG.map_eq, hZ.map_eq]
  have h1 := indep_logNorm_mul_abs_gaussian_tail_le hGu hZu hind (a₀ := 3 / 200000) (σ := 2 / 5)
    (T := (3 / 16) * u) (by norm_num) (by norm_num)
  have h2 := logNorm_tail_le hW0u (a₀ := 1 / 200000) (σ := 2 / 5) (T := (1 / 32) * u)
    (by norm_num) (by norm_num)
  have h3 := logNorm_tail_le hW1u (a₀ := 1 / 200000) (σ := 2 / 5) (T := (1 / 32) * u)
    (by norm_num) (by norm_num)
  calc _ ≤ unifiedMeasure {p | (3 / 16) * u < (3 / 200000 : ℝ) * Real.exp ((2 / 5 : ℝ) * G p.1) * |Z p.2|}
            + unifiedMeasure {p | (1 / 32) * u < PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) (W0 p.1)}
            + unifiedMeasure {p | (1 / 32) * u < PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) (W1 p.1)} :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal (logNormMulGaussTail (3 / 200000) (2 / 5) ((3 / 16) * u))
          + ENNReal.ofReal (logNormTail (1 / 200000) (2 / 5) ((1 / 32) * u))
          + ENNReal.ofReal (logNormTail (1 / 200000) (2 / 5) ((1 / 32) * u)) :=
          add_le_add (add_le_add h1 h2) h3
    _ = ENNReal.ofReal (logNormMulGaussTail (3 / 200000) (2 / 5) ((3 / 16) * u)
          + 2 * logNormTail (1 / 200000) (2 / 5) ((1 / 32) * u)) := by
          rw [← ENNReal.ofReal_add (logNormMulGaussTail_nonneg _ _ _) (logNormTail_nonneg _ _ _),
            ← ENNReal.ofReal_add (add_nonneg (logNormMulGaussTail_nonneg _ _ _) (logNormTail_nonneg _ _ _))
              (logNormTail_nonneg _ _ _)]
          congr 1; ring

/-- **Time-uniform full-prior device clock-skew tail (`unified_devLogRate_diff_gt_prob_le`):**
simultaneously over ALL `t : Time`:
`unifiedMeasure {p | ∃ t, u / 2 < |devLogRate_out t - devLogRate_cap t|} ≤ ofReal (fpClockSkewTail u)`! -/
theorem unified_devLogRate_diff_gt_prob_le (dep : Deployment H R) (r : Fin R) (u : ℝ) :
    unifiedMeasure {p : UnifiedSpace H R |
        ∃ t : Time, u / 2 < |PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep (some r) t
          - PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none t|}
      ≤ ENNReal.ofReal (fpClockSkewTail u) := by
  unfold fpClockSkewTail; rw [ENNReal.ofReal_min]
  refine le_min (by rw [ENNReal.ofReal_one]; exact prob_le_one) ?_
  have hsub : {p : UnifiedSpace H R |
        ∃ t : Time, u / 2 < |PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep (some r) t
          - PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none t|}
      ⊆ ({p : UnifiedSpace H R | u / 4 < hostClockRateEnv p (dep.host r)}
          ∪ {p : UnifiedSpace H R | u / 4 < ownDevClockRateEnv p (some r)})
        ∪ ({p : UnifiedSpace H R | u / 4 < hostClockRateEnv p dep.sender}
          ∪ {p : UnifiedSpace H R | u / 4 < ownDevClockRateEnv p none}) := by
    intro p ⟨t, ht⟩
    have h1 := abs_devLogRateAt_le_env dep p (some r) t
    have h2 := abs_devLogRateAt_le_env dep p none t
    have htri := abs_sub
      (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep (some r) t)
      (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none t)
    unfold devClockRateEnv PathSample.devHost at h1 h2
    dsimp only at h1 h2
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hm1 : max (hostClockRateEnv p (dep.host r)) (ownDevClockRateEnv p (some r)) ≤ u / 4 :=
      max_le hnot.1.1 hnot.1.2
    have hm2 : max (hostClockRateEnv p dep.sender) (ownDevClockRateEnv p none) ≤ u / 4 :=
      max_le hnot.2.1 hnot.2.2
    linarith
  have hHost : ∀ h : H, unifiedMeasure {p : UnifiedSpace H R | u / 4 < hostClockRateEnv p h}
      ≤ ENNReal.ofReal (logNormMulGaussTail (3 / 200000) (2 / 5) ((3 / 16) * u)
          + 2 * logNormTail (1 / 200000) (2 / 5) ((1 / 32) * u)) := fun h =>
    unified_env_gt_prob_le_aux (measurable_pi_apply (HyperCoord.hostSkewScaleG h : HyperCoord H R))
      (measurable_pi_apply (DynCoord.hostLogRateG h : DynCoord H R))
      (measurable_pi_apply (HyperCoord.hostWanderAmpG h 0 : HyperCoord H R))
      (measurable_pi_apply (HyperCoord.hostWanderAmpG h 1 : HyperCoord H R))
      (hasLaw_hyperCoord_fp (.hostSkewScaleG h))
      (hasLaw_dynCoord_fp (.hostLogRateG h))
      (hasLaw_hyperCoord_fp (.hostWanderAmpG h 0)) (hasLaw_hyperCoord_fp (.hostWanderAmpG h 1)) u
  have hDev : ∀ x : Option (Fin R), unifiedMeasure {p : UnifiedSpace H R | u / 4 < ownDevClockRateEnv p x}
      ≤ ENNReal.ofReal (logNormMulGaussTail (3 / 200000) (2 / 5) ((3 / 16) * u)
          + 2 * logNormTail (1 / 200000) (2 / 5) ((1 / 32) * u)) := fun x =>
    unified_env_gt_prob_le_aux (measurable_pi_apply (HyperCoord.devSkewScaleG x : HyperCoord H R))
      (measurable_pi_apply (DynCoord.devLogRateG x : DynCoord H R))
      (measurable_pi_apply (HyperCoord.devWanderAmpG x 0 : HyperCoord H R))
      (measurable_pi_apply (HyperCoord.devWanderAmpG x 1 : HyperCoord H R))
      (hasLaw_hyperCoord_fp (.devSkewScaleG x))
      (hasLaw_dynCoord_fp (.devLogRateG x))
      (hasLaw_hyperCoord_fp (.devWanderAmpG x 0)) (hasLaw_hyperCoord_fp (.devWanderAmpG x 1)) u
  set c0 := logNormMulGaussTail (3 / 200000) (2 / 5) ((3 / 16) * u)
    + 2 * logNormTail (1 / 200000) (2 / 5) ((1 / 32) * u)
  have hc0 : 0 ≤ c0 := add_nonneg (logNormMulGaussTail_nonneg _ _ _)
    (mul_nonneg (by norm_num) (logNormTail_nonneg _ _ _))
  calc _ ≤ (unifiedMeasure {p | u / 4 < hostClockRateEnv p (dep.host r)}
              + unifiedMeasure {p | u / 4 < ownDevClockRateEnv p (some r)})
            + (unifiedMeasure {p | u / 4 < hostClockRateEnv p dep.sender}
              + unifiedMeasure {p | u / 4 < ownDevClockRateEnv p none}) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) (measure_union_le _ _)))
    _ ≤ (ENNReal.ofReal c0 + ENNReal.ofReal c0) + (ENNReal.ofReal c0 + ENNReal.ofReal c0) :=
          add_le_add (add_le_add (hHost (dep.host r)) (hDev (some r)))
            (add_le_add (hHost dep.sender) (hDev none))
    _ = ENNReal.ofReal (4 * c0) := by
          rw [← ENNReal.ofReal_add hc0 hc0, ← ENNReal.ofReal_add (add_nonneg hc0 hc0) (add_nonneg hc0 hc0)]
          congr 1; ring

/-- Exact closed-form full-prior `L²` bound on non-outlier device report error
`(|gpErr| + |qErr|)²` (`≈ (0.64 ms)²`). -/
def fpDevReportNonOutSq : ℝ :=
  2 * ((1 / 10000 : ℝ) ^ 2 * Real.exp (2 + 2 * (2 / 5 : ℝ) ^ 2)
    + (1 / 4000 : ℝ) ^ 2 * Real.exp (2 * (1 / 2 : ℝ) ^ 2))

theorem fpDevReportNonOutSq_nonneg : 0 ≤ fpDevReportNonOutSq := by
  unfold fpDevReportNonOutSq; positivity

/-- **Full-prior non-outlier device report error `L²` bound (`unified_devReportNonOut_sq_lintegral_le`):**
`∫⁻ p, ofReal ((|gpErr| + |qErr|)²) ∂unifiedMeasure ≤ ofReal fpDevReportNonOutSq` (`(0.64 ms)²`). -/
theorem unified_devReportNonOut_sq_lintegral_le (dep : Deployment H R) (x : Option (Fin R))
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noGP : ∀ θ ω₁ ω₂, (∀ d ≠ .devReportGP x, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂))
    (hτ_noG2 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 2 m, θ₁ c = θ₂ c) →
      τ (θ₁, ω) = τ (θ₂, ω)) :
    let h := PathSample.devHost dep x
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (
        (let m := PathSample.hostRegime (extractHyper p.1) h (τ p)
        let repStd := PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
          (p.1 (.devRegimeParam x 2 m))
        let repVol := sigmoid (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 m))
        let repTime := PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x))
        let gpErr := repStd
          * Real.exp (repVol * Real.tanh (PathSample.devGP (extractHyper p.1) x 1 (τ p)))
          * (extractDyn p.2) (.devReportGP x) (τ p / repTime)
        let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (p.1 (.devQuantStepG x))
        let qErr := qStep * (Int.fract (τ p / qStep + p.2 (.devQuantU x 0)) - 1 / 2)
        |gpErr| + |qErr|) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevReportNonOutSq := by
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
  let A2 : UnifiedSpace H R → ℝ := fun p =>
    (1 / 10000 : ℝ) ^ 2 * Real.exp (2 + (4 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p)))
  have hA2_m : Measurable A2 := by
    have hg := measurable_hyperRegimeEval
      (Z := fun m θ => θ (.devRegimeParam x 2 m))
      (fun m => measurable_pi_apply (HyperCoord.devRegimeParam x 2 m : HyperCoord H R)) hM_m
    exact (((hg.const_mul (4 / 5 : ℝ)).const_add (2 : ℝ)).exp).const_mul ((1 / 10000 : ℝ) ^ 2)
  let Q2 : UnifiedSpace H R → ℝ := fun p =>
    (1 / 4000 : ℝ) ^ 2 * Real.exp (p.1 (.devQuantStepG x))
  have hGP_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (A2 p * (stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)) ^ 2) := by
    have hs : Measurable fun p : UnifiedSpace H R =>
        stationaryPath 1 1 (p.2 (.devReportGP x)) (U p) :=
      (measurable_stationaryPath_uncurry 1 1).comp
        (((measurable_pi_apply (DynCoord.devReportGP x : DynCoord H R)).comp
          measurable_snd).prodMk hU_m)
    exact ENNReal.measurable_ofReal.comp (hA2_m.mul (hs.pow_const 2))
  have hpt : ∀ p, ENNReal.ofReal (
        (let m := M p
        let repStd := PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (p.1 (.devRegimeParam x 2 m))
        let repVol := sigmoid (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 m))
        let repTime := PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x))
        let gpErr := repStd
          * Real.exp (repVol * Real.tanh (PathSample.devGP (extractHyper p.1) x 1 (τ p)))
          * (extractDyn p.2) (.devReportGP x) (τ p / repTime)
        let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (p.1 (.devQuantStepG x))
        let qErr := qStep * (Int.fract (τ p / qStep + p.2 (.devQuantU x 0)) - 1 / 2)
        |gpErr| + |qErr|) ^ 2)
      ≤ ENNReal.ofReal 2
          * (ENNReal.ofReal (A2 p * (stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)) ^ 2)
            + ENNReal.ofReal (Q2 p)) := fun p => by
    rw [← ENNReal.ofReal_add (by dsimp only [A2]; positivity) (by dsimp only [Q2]; positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    set repStd := PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (p.1 (.devRegimeParam x 2 (M p)))
    set repVol := sigmoid (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 (M p)))
    set repTime := PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x))
    set gpErr := repStd * Real.exp (repVol * Real.tanh (PathSample.devGP (extractHyper p.1) x 1 (τ p)))
      * (extractDyn p.2) (.devReportGP x) (τ p / repTime)
    set qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (p.1 (.devQuantStepG x))
    set qErr := qStep * (Int.fract (τ p / qStep + p.2 (.devQuantU x 0)) - 1 / 2)
    have hsq2 : (|gpErr| + |qErr|) ^ 2 ≤ 2 * (|gpErr| ^ 2 + |qErr| ^ 2) := by
      nlinarith [sq_nonneg (|gpErr| - |qErr|)]
    have hgp_le : |gpErr| ^ 2 ≤ A2 p * (stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)) ^ 2 := by
      rw [sq_abs]; dsimp only [gpErr]; rw [mul_pow, mul_pow]
      have hst := Unisono.Solutions.Adaptive.Unified.sigmoid_mul_tanh_le_one
        (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 (M p)))
        (PathSample.devGP (extractHyper p.1) x 1 (τ p))
      have h1 : repStd ^ 2 * Real.exp (repVol * Real.tanh (PathSample.devGP (extractHyper p.1) x 1 (τ p))) ^ 2
          ≤ A2 p := by
        dsimp only [repStd, repVol, PathSample.logNorm, A2]
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; push_cast
        have hrew : (1 / 10000 : ℝ) ^ 2 * Real.exp (2 + (4 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p)))
            = Real.exp (2 * Real.log (1 / 10000) + 2 + (4 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p))) := by
          rw [show (1 / 10000 : ℝ) ^ 2 = Real.exp (2 * Real.log (1 / 10000)) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.exp_log (by norm_num)],
            ← Real.exp_add]; congr 1; ring
        rw [hrew]; exact Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hq_le : |qErr| ^ 2 ≤ Q2 p := by
      rw [sq_abs]; dsimp only [qErr]; rw [mul_pow]
      have hfr : |Int.fract (τ p / qStep + p.2 (.devQuantU x 0)) - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [Int.fract_nonneg (τ p / qStep + p.2 (.devQuantU x 0)),
          Int.fract_lt_one (τ p / qStep + p.2 (.devQuantU x 0))]
      have hfr2 : (Int.fract (τ p / qStep + p.2 (.devQuantU x 0)) - 1 / 2) ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hfr 2
        rw [sq_abs] at this; norm_num at this; exact this
      have hqs2 : qStep ^ 2 * (1 / 4) = Q2 p := by
        dsimp only [qStep, PathSample.logNorm, Q2]
        rw [← Real.exp_natCast_mul]; push_cast
        rw [show (2 : ℝ) * (Real.log (1 / 2000) + 1 / 2 * p.1 (.devQuantStepG x))
            = Real.log ((1 / 2000 : ℝ) ^ 2) + p.1 (.devQuantStepG x) by
          rw [Real.log_pow]; push_cast; ring, Real.exp_add, Real.exp_log (by norm_num)]
        ring
      exact (mul_le_mul_of_nonneg_left hfr2 (sq_nonneg _)).trans_eq hqs2
    change (|gpErr| + |qErr|) ^ 2 ≤ 2 * (A2 p * stationaryPath 1 1 (p.2 (.devReportGP x)) (U p) ^ 2 + Q2 p)
    linarith
  have hQ2_int : ∫⁻ p, ENNReal.ofReal (Q2 p) ∂unifiedMeasure
      = ENNReal.ofReal ((1 / 4000 : ℝ) ^ 2 * Real.exp (2 * (1 / 2 : ℝ) ^ 2)) := by
    rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ENNReal.ofReal ((1 / 4000 : ℝ) ^ 2 * Real.exp (θ (.devQuantStepG x)))) (by fun_prop)]
    have h0 : ∀ θ : HyperSpace H R,
        ENNReal.ofReal ((1 / 4000 : ℝ) ^ 2 * Real.exp (θ (.devQuantStepG x)))
        = ENNReal.ofReal ((1 / 4000 : ℝ) ^ 2) * ENNReal.ofReal (Real.exp (1 * θ (.devQuantStepG x))) :=
      fun θ => by rw [one_mul, ENNReal.ofReal_mul (by norm_num)]
    simp_rw [h0]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.devQuantStepG x)) 1,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 2; norm_num
  have hGP_int : ∫⁻ p, ENNReal.ofReal (A2 p * (stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)) ^ 2)
        ∂unifiedMeasure
      = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 2 * Real.exp (2 + 2 * (2 / 5 : ℝ) ^ 2)) := by
    have hmGP : Measurable fun p : UnifiedSpace H R => p.2 (.devReportGP x) :=
      (measurable_pi_apply (DynCoord.devReportGP x : DynCoord H R)).comp measurable_snd
    have hindGP : IndepFun (fun p => (A2 p, U p))
        (fun p : UnifiedSpace H R => p.2 (.devReportGP x)) unifiedMeasure :=
      indepFun_unified_dynCoord (.devReportGP x) ⟨fun _ => 0⟩ (hA2_m.prodMk hU_m)
        fun θ ω₁ ω₂ hne' => by
        have hτ_eq := hτ_noGP θ ω₁ ω₂ hne'
        have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hτ_eq]
        exact Prod.ext (by dsimp only [A2]; rw [hM_eq]) (by dsimp only [U]; rw [hτ_eq])
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hA2_m.prodMk hU_m).aemeasurable
      hmGP.aemeasurable).mp hindGP
    rw [(hasLaw_unified_dynCoord (.devReportGP x)).map_eq] at hmap
    change unifiedMeasure.map (fun p => ((A2 p, U p), p.2 (.devReportGP x)))
      = (unifiedMeasure.map fun p => (A2 p, U p)).prod (stationaryLaw 1 1) at hmap
    let F : (ℝ × ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun q =>
      ENNReal.ofReal (q.1.1 * (stationaryPath 1 1 q.2 q.1.2) ^ 2)
    have hF_m : Measurable F :=
      ENNReal.measurable_ofReal.comp ((measurable_fst.comp measurable_fst).mul
        (((measurable_stationaryPath_uncurry 1 1).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).pow_const 2))
    have h1 := lintegral_map (μ := unifiedMeasure) hF_m ((hA2_m.prodMk hU_m).prodMk hmGP)
    rw [hmap, lintegral_prod _ hF_m.aemeasurable] at h1
    change ∫⁻ p, F ((A2 p, U p), p.2 (.devReportGP x)) ∂unifiedMeasure = _
    rw [← h1]
    have hS_m : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1} := measurableSet_le measurable_const measurable_fst
    have hae : ∀ᵐ q ∂(unifiedMeasure.map fun p => (A2 p, U p)), 0 ≤ q.1 := by
      rw [ae_map_iff (hA2_m.prodMk hU_m).aemeasurable hS_m]
      exact Eventually.of_forall fun p => by dsimp only [A2]; positivity
    have h2 : ∫⁻ q : ℝ × ℝ, (∫⁻ y : ℝ≥0 → ℝ, F (q, y) ∂(stationaryLaw 1 1))
          ∂(unifiedMeasure.map fun p => (A2 p, U p))
        = ∫⁻ q : ℝ × ℝ, ENNReal.ofReal q.1 ∂(unifiedMeasure.map fun p => (A2 p, U p)) := by
      refine lintegral_congr_ae (hae.mono fun ⟨a, u⟩ ha => ?_)
      dsimp only [F]
      have hrew : ∀ y, ENNReal.ofReal (a * (stationaryPath 1 1 y u) ^ 2)
          = ENNReal.ofReal a * ENNReal.ofReal ((stationaryPath 1 1 y u) ^ 2) := fun y =>
        ENNReal.ofReal_mul ha
      simp_rw [hrew]
      have hsp_m : Measurable fun y : ℝ≥0 → ℝ => ENNReal.ofReal ((stationaryPath 1 1 y u) ^ 2) :=
        ENNReal.measurable_ofReal.comp
          (((measurable_stationaryPath_uncurry 1 1).comp (measurable_id.prodMk measurable_const)).pow_const 2)
      rw [lintegral_const_mul _ hsp_m, lintegral_sq_stationaryPath_eq zero_lt_one u]
      norm_num
    rw [h2, lintegral_map (f := fun q : ℝ × ℝ => ENNReal.ofReal q.1)
      (ENNReal.measurable_ofReal.comp measurable_fst) (hA2_m.prodMk hU_m)]
    have hsep : ∀ p, ENNReal.ofReal (A2 p)
        = ENNReal.ofReal ((1 / 10000 : ℝ) ^ 2 * Real.exp 2)
          * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p)))) := fun p => by
      dsimp only [A2]; rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    simp_rw [hsep]
    rw [lintegral_unified_regimeExp_eq (c := fun m => .devRegimeParam x 2 m)
      (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
      measurable_const hM_m
      (fun m θ₁ θ₂ ω hne' => by
        have hM_eq : M (θ₁, ω) = M (θ₂, ω) := by
          unfold M PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
          dsimp only
          rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hτ_noG2 m θ₁ θ₂ ω hne']
        exact Prod.ext rfl hM_eq) (4 / 5),
      lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hQ2_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (Q2 p) := by
    dsimp only [Q2]; fun_prop
  have hSum_m : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (A2 p * (stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)) ^ 2)
      + ENNReal.ofReal (Q2 p) := hGP_m.add hQ2_m
  calc _ ≤ ∫⁻ p, ENNReal.ofReal 2
            * (ENNReal.ofReal (A2 p * (stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)) ^ 2)
              + ENNReal.ofReal (Q2 p)) ∂unifiedMeasure := lintegral_mono hpt
    _ = ENNReal.ofReal 2
          * ((∫⁻ p, ENNReal.ofReal (A2 p * (stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)) ^ 2)
                ∂unifiedMeasure)
            + (∫⁻ p, ENNReal.ofReal (Q2 p) ∂unifiedMeasure)) := by
          rw [lintegral_const_mul _ hSum_m, lintegral_add_left hGP_m]
    _ = ENNReal.ofReal fpDevReportNonOutSq := by
          rw [hGP_int, hQ2_int, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
          rfl

/-- **Exact telescoping half-range identity for cumulative upward jumps (`sum_pos_diff_le_half_add`):**
for ANY sequence `L : ℕ → ℝ` bounded in `[0, U]` and any horizon `M : ℕ`:
`2 * ∑ m ∈ Finset.range M, max 0 (L (m + 1) - L m) ≤ U + M * U`
(so the long-run upward-jump rate per epoch is AT MOST `U / 2`, halving the naive `U` bound!). -/
theorem sum_pos_diff_le_half_add {L : ℕ → ℝ} {U : ℝ} (hL : ∀ m, 0 ≤ L m ∧ L m ≤ U) (M : ℕ) :
    2 * ∑ m ∈ Finset.range M, max 0 (L (m + 1) - L m) ≤ U + (M : ℝ) * U := by
  have htele := telescoping_upward_jumps_le hL M
  have hsum_abs : ∑ m ∈ Finset.range M, (max 0 (L (m + 1) - L m) + max 0 (L m - L (m + 1)))
      ≤ (M : ℝ) * U := by
    have hpt : ∀ m ∈ Finset.range M, max 0 (L (m + 1) - L m) + max 0 (L m - L (m + 1)) ≤ U := fun m _ => by
      have hm := hL m; have hm1 := hL (m + 1)
      rcases le_total (L m) (L (m + 1)) with hle | hle
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    exact hs
  rw [Finset.sum_add_distrib] at hsum_abs
  linarith

end ClockDeviceMomentsAndTelescoping

/-! ## Section 3: Sample-Path Discrete Lindley Busy-Fraction Lemma & Cox Busy Rates -/

section SamplePathLindleyBusyFraction

/-- **Deterministic Lindley single-step inequality (`backlog_step_le`):**
for any tame monotone arrival path `X` and `t₁ ≤ t₂`,
`backlog X t₂ ≤ max 0 (backlog X t₁ - (t₂ - t₁)) + (X t₂ - X t₁)`. -/
theorem backlog_step_le {X : Time → ℝ} (hXt : Tame X) (hXm : Monotone X) {t₁ t₂ : Time}
    (_h12 : t₁ ≤ t₂) :
    backlog X t₂ ≤ max 0 (backlog X t₁ - (t₂ - t₁)) + (X t₂ - X t₁) := by
  unfold backlog
  refine csSup_le ⟨0, t₂, le_rfl, by simp⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  rcases le_total s t₁ with hst | hts
  · have hbdd : BddAbove {x : ℝ | ∃ s' ≤ t₁, x = X t₁ - X s' - (t₁ - s')} :=
      hXt.bddAbove hXm t₁
    have hle1 : X t₁ - X s - (t₁ - s) ≤ sSup {x : ℝ | ∃ s' ≤ t₁, x = X t₁ - X s' - (t₁ - s')} :=
      le_csSup hbdd ⟨s, hst, rfl⟩
    have hle2 : sSup {x : ℝ | ∃ s' ≤ t₁, x = X t₁ - X s' - (t₁ - s')} - (t₂ - t₁)
        ≤ max 0 (sSup {x : ℝ | ∃ s' ≤ t₁, x = X t₁ - X s' - (t₁ - s')} - (t₂ - t₁)) :=
      le_max_right _ _
    linarith
  · have hmono : X t₁ ≤ X s := hXm hts
    have h0 : 0 ≤ max 0 (sSup {x : ℝ | ∃ s' ≤ t₁, x = X t₁ - X s' - (t₁ - s')} - (t₂ - t₁)) :=
      le_max_left _ _
    linarith

/-- **Sample-path discrete Lindley busy-fraction lemma (`discrete_backlog_pos_card_le`):**
for ANY tame monotone arrival path `X`, ANY increasing sample times `t : ℕ → Time` with minimum
spacing `t b + δ ≤ t (b + 1)` (`δ > 0`), and ANY horizon `M : ℕ`:
`#{b < M : 0 < backlog X (t b)} ≤ min M (backlog X (t 0) / δ) + (X (t M) - X (t 0)) / δ + 1 + #{b < M : X (t b) < X (t (b + 1))}`!
Zero measure theory, zero stationarity, zero regime-switch penalty, zero Chebyshev loss! -/
theorem discrete_backlog_pos_card_le {X : Time → ℝ} (hXt : Tame X) (hXm : Monotone X)
    {t : ℕ → Time} {δ : ℝ} (hδ : 0 < δ) (hstep : ∀ b, t b + δ ≤ t (b + 1)) (M : ℕ) :
    (((Finset.range M).filter fun b => 0 < backlog X (t b)).card : ℝ)
      ≤ min (M : ℝ) (backlog X (t 0) / δ)
        + (X (t M) - X (t 0)) / δ
        + 1
        + (((Finset.range M).filter fun b => X (t b) < X (t (b + 1))).card : ℝ) := by
  let B : ℕ → ℝ := fun b => backlog X (t b)
  let J : ℕ → ℝ := fun b => X (t (b + 1)) - X (t b)
  have hB_nn : ∀ b, 0 ≤ B b := fun b => backlog_nonneg X (t b)
  have hJ_nn : ∀ b, 0 ≤ J b := fun b => sub_nonneg.mpr (hXm (by linarith [hstep b]))
  have hB_step : ∀ b, B (b + 1) ≤ max 0 (B b - δ) + J b := fun b => by
    have h1 := backlog_step_le hXt hXm (by linarith [hstep b] : t b ≤ t (b + 1))
    have h2 : B b - (t (b + 1) - t b) ≤ B b - δ := by linarith [hstep b]
    exact h1.trans (add_le_add (max_le_max_left 0 h2) le_rfl)
  -- Part A: `δ * #{b < M : δ ≤ B b} ≤ B 0 + (X (t M) - X (t 0))`
  have hge_δ : ((((Finset.range M).filter fun b => δ ≤ B b).card : ℝ))
      ≤ (B 0 + (X (t M) - X (t 0))) / δ := by
    rw [le_div_iff₀ hδ]
    have hper : ∀ b ∈ Finset.range M, (if δ ≤ B b then δ else 0) ≤ B b - B (b + 1) + J b := fun b _ => by
      have hs := hB_step b
      by_cases h : δ ≤ B b
      · rw [ite_eq_left h]
        rw [max_eq_right (by linarith)] at hs; linarith
      · rw [ite_eq_right h]
        have hmax_le : max 0 (B b - δ) ≤ B b := max_le (hB_nn b) (by linarith)
        linarith
    have hsum := Finset.sum_le_sum hper
    have hlhs : ∑ b ∈ Finset.range M, (if δ ≤ B b then δ else 0)
        = (((Finset.range M).filter fun b => δ ≤ B b).card : ℝ) * δ := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hrhs : ∑ b ∈ Finset.range M, (B b - B (b + 1) + J b)
        = (B 0 - B M) + (X (t M) - X (t 0)) := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ b ∈ Finset.range M, (B b - B (b + 1)) = B 0 - B M := by
        have := Finset.sum_range_sub (fun b => -B b) M
        simp only [sub_neg_eq_add] at this
        have hrew : ∀ b, B b - B (b + 1) = -B (b + 1) + B b := fun b => by ring
        simp_rw [hrew]; rw [this]; ring
      have h2 : ∑ b ∈ Finset.range M, J b = X (t M) - X (t 0) :=
        Finset.sum_range_sub (fun b => X (t b)) M
      rw [h1, h2]
    rw [hlhs, hrhs] at hsum
    linarith [hB_nn M]
  -- Part B: `#{b < M : 0 < B b ∧ B b < δ} ≤ 1 + #{b < M : 0 < J b}`
  have hlt_δ : ((Finset.range M).filter fun b => 0 < B b ∧ B b < δ).card
      ≤ 1 + ((Finset.range M).filter fun b => X (t b) < X (t (b + 1))).card := by
    let S1 := (Finset.range M).filter fun b => 0 < B b ∧ B b < δ ∧ 0 < J b
    let S2 := (Finset.range M).filter fun b => 0 < B b ∧ B b < δ ∧ J b = 0
    have hsplit : ((Finset.range M).filter fun b => 0 < B b ∧ B b < δ).card ≤ S1.card + S2.card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le S1 S2)
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_union, S1, S2] at hb ⊢
      rcases eq_or_lt_of_le (hJ_nn b) with h0 | hp
      · exact Or.inr ⟨hb.1, hb.2.1, hb.2.2, h0.symm⟩
      · exact Or.inl ⟨hb.1, hb.2.1, hb.2.2, hp⟩
    -- Define `S0 := {c < M : B c = 0 ∧ 0 < J c}` (strictly disjoint from `S1`!).
    let S0 := (Finset.range M).filter fun c => B c = 0 ∧ 0 < J c
    have hdisj : Disjoint S1 S0 := by
      rw [Finset.disjoint_left]; intro b hb1 hb0
      simp only [Finset.mem_filter, S1, S0] at hb1 hb0
      linarith
    have hsubJ : S1 ∪ S0 ⊆ (Finset.range M).filter fun b => X (t b) < X (t (b + 1)) := by
      intro b hb
      simp only [Finset.mem_union, Finset.mem_filter, S1, S0, J] at hb ⊢
      rcases hb with ⟨hr, _, _, hp⟩ | ⟨hr, _, hp⟩ <;> exact ⟨hr, by linarith⟩
    -- Prove `S2.card ≤ 1 + S0.card` by injecting every non-minimal `b ∈ S2` to the last `c < b` with `B c = 0`!
    have hS2_le : S2.card ≤ 1 + S0.card := by
      by_cases hemp : S2 = ∅
      · rw [hemp, Finset.card_empty]; omega
      · have hne : S2.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
        set bMin := S2.min' hne
        have hbMin_mem : bMin ∈ S2 := Finset.min'_mem S2 hne
        -- Every `b ∈ S2 \ {bMin}` satisfies `bMin < b`, and `B (bMin + 1) = 0`!
        have hB_succ_zero : ∀ a ∈ S2, B (a + 1) = 0 := fun a ha => by
          simp only [Finset.mem_filter, S2] at ha
          have hs := hB_step a
          rw [ha.2.2.2, add_zero, max_eq_left (by linarith)] at hs
          linarith [hB_nn (a + 1)]
        -- Map each `b ∈ S2.erase bMin` to `f b := max {c < b : B c = 0}`!
        have hex_zero : ∀ b ∈ S2.erase bMin, ((Finset.range b).filter fun c => B c = 0).Nonempty := by
          intro b hb
          have hb_mem := Finset.mem_of_mem_erase hb
          have hb_ne := Finset.ne_of_mem_erase hb
          have hlt : bMin < b := lt_of_le_of_ne (Finset.min'_le S2 b hb_mem) (Ne.symm hb_ne)
          have hbMin1_lt : bMin + 1 < b := by
            by_contra hge
            have heq : b = bMin + 1 := by omega
            have h0 := hB_succ_zero bMin hbMin_mem
            rw [← heq] at h0
            simp only [Finset.mem_filter, S2] at hb_mem
            linarith
          exact ⟨bMin + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbMin1_lt, hB_succ_zero bMin hbMin_mem⟩⟩
        -- Prove `f` maps `S2.erase bMin` injectively into `S0`!
        have hinj : (S2.erase bMin).card ≤ S0.card := by
          refine Finset.card_le_card_of_injOn
            (fun b => if h : b ∈ S2.erase bMin then
              ((Finset.range b).filter fun c => B c = 0).max' (hex_zero b h) else 0) ?_ ?_
          · intro b hb
            simp only [Finset.mem_coe] at hb ⊢
            rw [dite_eq_left hb]
            set c := ((Finset.range b).filter fun c => B c = 0).max' (hex_zero b hb)
            have hc_mem := Finset.max'_mem _ (hex_zero b hb)
            simp only [Finset.mem_filter, Finset.mem_range] at hc_mem
            have hb_mem := Finset.mem_of_mem_erase hb
            simp only [Finset.mem_filter, Finset.mem_range, S2] at hb_mem
            have hc1_pos : 0 < B (c + 1) := by
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt hc_mem.1) with heq | hlt
              · have hcb : c + 1 = b := by omega
                rw [hcb]; exact hb_mem.2.1
              · by_contra hnp
                have h0 : B (c + 1) = 0 := le_antisymm (not_lt.mp hnp) (hB_nn (c + 1))
                have hle := Finset.le_max' ((Finset.range b).filter fun c => B c = 0) (c + 1)
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h0⟩)
                omega
            have hJc_pos : 0 < J c := by
              have hs := hB_step c
              rw [hc_mem.2, zero_sub, max_eq_left (by linarith)] at hs
              linarith
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc_mem.2, hJc_pos⟩
          · intro b₁ hb₁ b₂ hb₂ heq
            simp only [Finset.mem_coe] at hb₁ hb₂
            dsimp only at heq
            rw [dite_eq_left hb₁, dite_eq_left hb₂] at heq
            by_contra hne
            wlog hlt : b₁ < b₂ generalizing b₁ b₂
            · exact this hb₂ hb₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
            have hb₁_mem := Finset.mem_of_mem_erase hb₁
            have hb₂_mem := Finset.mem_of_mem_erase hb₂
            have hb₁1_lt : b₁ + 1 < b₂ := by
              by_contra hge
              have heq2 : b₂ = b₁ + 1 := by omega
              have h0 := hB_succ_zero b₁ hb₁_mem
              rw [← heq2] at h0
              simp only [Finset.mem_filter, S2] at hb₂_mem
              linarith
            have h1_lt : ((Finset.range b₁).filter fun c => B c = 0).max' (hex_zero b₁ hb₁) < b₁ :=
              (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ (hex_zero b₁ hb₁))).1)
            have h2_ge : b₁ + 1 ≤ ((Finset.range b₂).filter fun c => B c = 0).max' (hex_zero b₂ hb₂) :=
              Finset.le_max' _ (b₁ + 1)
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb₁1_lt, hB_succ_zero b₁ hb₁_mem⟩)
            omega
        have hcard_er := Finset.card_erase_add_one hbMin_mem
        omega
    have hcard_un : S1.card + S0.card ≤ ((Finset.range M).filter fun b => X (t b) < X (t (b + 1))).card := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsubJ
    omega
  -- Combine Part A and Part B, and apply `min M`!
  have hpart : ((Finset.range M).filter fun b => 0 < B b).card
      ≤ ((Finset.range M).filter fun b => δ ≤ B b).card
        + ((Finset.range M).filter fun b => 0 < B b ∧ B b < δ).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_union] at hb ⊢
    rcases le_or_gt δ (B b) with hge | hlt
    · exact Or.inl ⟨hb.1, hge⟩
    · exact Or.inr ⟨hb.1, hb.2, hlt⟩
  have hle_M : (((Finset.range M).filter fun b => 0 < B b).card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range M)
  have hle_sum : (((Finset.range M).filter fun b => 0 < B b).card : ℝ)
      ≤ B 0 / δ + (X (t M) - X (t 0)) / δ + 1
        + (((Finset.range M).filter fun b => X (t b) < X (t (b + 1))).card : ℝ) := by
    have h1 : (((Finset.range M).filter fun b => 0 < B b).card : ℝ)
        ≤ (((Finset.range M).filter fun b => δ ≤ B b).card : ℝ)
          + (((Finset.range M).filter fun b => 0 < B b ∧ B b < δ).card : ℝ) := by
      exact_mod_cast hpart
    have h2 : (((Finset.range M).filter fun b => 0 < B b ∧ B b < δ).card : ℝ)
        ≤ 1 + (((Finset.range M).filter fun b => X (t b) < X (t (b + 1))).card : ℝ) := by
      exact_mod_cast hlt_δ
    have h3 : (B 0 + (X (t M) - X (t 0))) / δ = B 0 / δ + (X (t M) - X (t 0)) / δ := add_div _ _ _
    linarith
  have hX_nn : 0 ≤ (X (t M) - X (t 0)) / δ := div_nonneg (sub_nonneg.mpr (hXm (by
    have hmono : ∀ n, t 0 ≤ t n := fun n => by
      induction n with
      | zero => exact le_rfl
      | succ k ih => linarith [hstep k]
    exact hmono M))) hδ.le
  rcases le_total (M : ℝ) (B 0 / δ) with hle | hle
  · rw [min_eq_left hle]
    have hc_nn : (0 : ℝ) ≤ (((Finset.range M).filter fun b => X (t b) < X (t (b + 1))).card : ℝ) :=
      Nat.cast_nonneg _
    linarith
  · rw [min_eq_right hle]; exact hle_sum

/-- **Dominated-convergence vanishing of finite initial transients (`longRun_min_linear_finite_eq_zero`):**
for any probability space `(Ω, P)`, any measurable `B : Ω → ℝ≥0∞` that is finite everywhere
(`∀ ω, B ω ≠ ⊤`), and any `c ≥ 0`:
`longRun (fun T => ∫⁻ ω, min (ofReal (c * T)) (B ω) ∂P) = 0`! -/
theorem longRun_min_linear_finite_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → ℝ≥0∞} (hB_m : Measurable B) (hB_fin : ∀ ω, B ω ≠ ⊤)
    {c : ℝ} (hc : 0 ≤ c) :
    longRun (fun T => ∫⁻ ω, min (ENNReal.ofReal (c * T)) (B ω) ∂P) = 0 := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0 : ∀ T : Time, ∫⁻ ω, min (ENNReal.ofReal (0 * T)) (B ω) ∂P = 0 := fun T => by simp
    simp only [h0, longRun, ENNReal.zero_div]
    exact le_antisymm (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl))
      zero_le
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    refine le_antisymm ?_ zero_le
    unfold longRun
    -- Show `Tendsto (fun T => (∫⁻ ω, min (ofReal (c * T)) (B ω) ∂P) / ofReal T) atTop (nhds 0)`!
    have htend : Tendsto (fun T : Time =>
        (∫⁻ ω, min (ENNReal.ofReal (c * T)) (B ω) ∂P) / ENNReal.ofReal T) atTop (nhds 0) := by
      have hev : ∀ᶠ T : Time in atTop,
          (∫⁻ ω, min (ENNReal.ofReal (c * T)) (B ω) ∂P) / ENNReal.ofReal T
            = ∫⁻ ω, min (ENNReal.ofReal c) (B ω / ENNReal.ofReal T) ∂P := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
        have hTne : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT).ne'
        have hTtop : ENNReal.ofReal T ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [ENNReal.div_eq_inv_mul, ← lintegral_const_mul _ (measurable_const.min hB_m)]
        refine lintegral_congr fun ω => ?_
        have hmin_mul : ∀ a b : ℝ≥0∞, (ENNReal.ofReal T)⁻¹ * min a b
            = min ((ENNReal.ofReal T)⁻¹ * a) ((ENNReal.ofReal T)⁻¹ * b) := fun a b => by
          rcases le_total a b with h | h
          · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h zero_le)]
          · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h zero_le)]
        rw [hmin_mul, ← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul,
          ENNReal.ofReal_mul hc, ENNReal.mul_div_cancel_right hTne hTtop]
      rw [Filter.tendsto_congr' hev]
      have hdom : ∫⁻ _ : Ω, ENNReal.ofReal c ∂P ≠ ⊤ := by
        rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top
      have htend_pt : ∀ ω : Ω, Tendsto (fun T : Time =>
          min (ENNReal.ofReal c) (B ω / ENNReal.ofReal T)) atTop (nhds 0) := fun ω => by
        have h1 : Tendsto (fun T : Time => B ω / ENNReal.ofReal T) atTop (nhds 0) := by
          have hinv : Tendsto (fun T : Time => (ENNReal.ofReal T)⁻¹) atTop (nhds 0) := by
            rw [ENNReal.tendsto_atTop_zero]
            intro ε hε
            cases ε with
            | top => exact ⟨1, fun _ _ => le_top⟩
            | coe r =>
                have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hε
                refine ⟨(r : ℝ)⁻¹ + 1, fun T hT => ?_⟩
                have hT_pos : 0 < T := by linarith [inv_pos.mpr hr_pos]
                rw [← ENNReal.ofReal_inv_of_pos hT_pos]
                exact (ENNReal.ofReal_le_ofReal (by
                  rw [inv_le_iff_one_le_mul₀ hT_pos]
                  have : (r : ℝ)⁻¹ ≤ T := by linarith
                  have := mul_le_mul_of_nonneg_left this hr_pos.le
                  rwa [mul_inv_cancel₀ hr_pos.ne'] at this)).trans_eq (ENNReal.ofReal_coe_nnreal)
          have hmul := ENNReal.Tendsto.const_mul hinv (Or.inr (hB_fin ω))
          simpa only [ENNReal.div_eq_inv_mul, mul_comm (B ω), mul_zero, zero_mul] using hmul
        have hmin0 : min (ENNReal.ofReal c) (0 : ℝ≥0∞) = 0 := min_eq_right zero_le
        rw [← hmin0]
        exact tendsto_const_nhds.min h1
      have hlim := tendsto_lintegral_filter_of_dominated_convergence (F := fun T ω =>
          min (ENNReal.ofReal c) (B ω / ENNReal.ofReal T)) (f := fun _ => (0 : ℝ≥0∞))
        (bound := fun _ => ENNReal.ofReal c) (l := atTop)
        (Eventually.of_forall fun _ => measurable_const.min (hB_m.div_const _))
        (Eventually.of_forall fun _ => Eventually.of_forall fun _ => min_le_left _ _)
        hdom (Eventually.of_forall htend_pt)
      simpa using hlim
    exact le_of_eq htend.limsup_eq

/-- **Even/odd deterministic grid projection (`card_jump_random_times_le_two_mul_grid`):**
for ANY monotone `X : Time → ℝ` and ANY sequence `t : ℕ → Time` with `t0 ≤ t 0`,
`∀ b, t b + δ ≤ t (b + 1)` (`δ > 0`), and `t M ≤ t0 + K * δ`:
`#{b < M : X (t b) < X (t (b + 1))} ≤ 2 * #{k < K + 1 : X (t0 + k * δ) < X (t0 + (k + 1) * δ)}`. -/
theorem card_jump_random_times_le_two_mul_grid {X : Time → ℝ} (hXm : Monotone X)
    {t : ℕ → Time} {t0 δ : ℝ} (hδ : 0 < δ) (ht0 : t0 ≤ t 0)
    (hstep : ∀ b, t b + δ ≤ t (b + 1)) {M K : ℕ} (hK : t M ≤ t0 + (K : ℝ) * δ) :
    ((Finset.range M).filter fun b => X (t b) < X (t (b + 1))).card
      ≤ 2 * ((Finset.range (K + 1)).filter fun k : ℕ =>
          X (t0 + (k : ℝ) * δ) < X (t0 + ((k + 1 : ℕ) : ℝ) * δ)).card := by
  classical
  have ht_mono : Monotone t := monotone_nat_of_le_succ fun b => by linarith [hstep b]
  have ht_ge : ∀ b, t0 ≤ t b := fun b => ht0.trans (ht_mono (Nat.zero_le b))
  let S := (Finset.range M).filter fun b => X (t b) < X (t (b + 1))
  let G := (Finset.range (K + 1)).filter fun k : ℕ =>
    X (t0 + (k : ℝ) * δ) < X (t0 + ((k + 1 : ℕ) : ℝ) * δ)
  let kb : ℕ → ℕ := fun b => Nat.floor ((t b - t0) / δ)
  have hex : ∀ b ∈ S, ∃ k : ℕ, kb b ≤ k ∧ k ≤ kb (b + 1) ∧ k ∈ G := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_range, S] at hb
    have hnn1 : 0 ≤ (t b - t0) / δ := div_nonneg (sub_nonneg.mpr (ht_ge b)) hδ.le
    have hlo : t0 + (kb b : ℝ) * δ ≤ t b := by
      have h1 := Nat.floor_le hnn1
      have h2 := (le_div_iff₀ hδ).mp h1
      linarith
    have hhi : t (b + 1) < t0 + ((kb (b + 1) + 1 : ℕ) : ℝ) * δ := by
      have h1 := Nat.lt_floor_add_one ((t (b + 1) - t0) / δ)
      have h2 := (div_lt_iff₀ hδ).mp h1
      push_cast; linarith
    have hlt_grid : X (t0 + (kb b : ℝ) * δ) < X (t0 + ((kb (b + 1) + 1 : ℕ) : ℝ) * δ) :=
      lt_of_le_of_lt (hXm hlo) (lt_of_lt_of_le hb.2 (hXm hhi.le))
    have hle_K : kb (b + 1) ≤ K := by
      have h1 : t (b + 1) ≤ t0 + (K : ℝ) * δ := (ht_mono (by omega : b + 1 ≤ M)).trans hK
      have h2 : (t (b + 1) - t0) / δ ≤ (K : ℝ) := (div_le_iff₀ hδ).mpr (by linarith)
      exact Nat.floor_le_of_le h2
    have hkb_le : kb b ≤ kb (b + 1) := Nat.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (ht_mono (Nat.le_succ b)) t0) hδ.le)
    by_contra hnone
    push Not at hnone
    have hall : ∀ n : ℕ, n ≤ kb (b + 1) + 1 - kb b →
        X (t0 + ((kb b + n : ℕ) : ℝ) * δ) ≤ X (t0 + (kb b : ℝ) * δ) := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ih =>
          have hm : m ≤ kb (b + 1) + 1 - kb b := by omega
          have hk_le : kb b + m ≤ kb (b + 1) := by omega
          have hnotG : kb b + m ∉ G := hnone (kb b + m) (Nat.le_add_right _ _) hk_le
          have hle_step : X (t0 + ((kb b + m + 1 : ℕ) : ℝ) * δ)
              ≤ X (t0 + ((kb b + m : ℕ) : ℝ) * δ) := by
            by_contra hgt; push Not at hgt
            exact hnotG (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩)
          exact hle_step.trans (ih hm)
    have hfin := hall (kb (b + 1) + 1 - kb b) le_rfl
    have heq : kb b + (kb (b + 1) + 1 - kb b) = kb (b + 1) + 1 := by omega
    rw [heq] at hfin
    linarith
  have hparity : ∀ r : ℕ, (S.filter fun b => b % 2 = r).card ≤ G.card := fun r => by
    refine Finset.card_le_card_of_injOn
      (fun b => if h : b ∈ S then Classical.choose (hex b h) else 0) ?_ ?_
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter] at hb ⊢
      rw [dite_eq_left hb.1]
      exact (Classical.choose_spec (hex b hb.1)).2.2
    · intro b₁ hb₁ b₂ hb₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
      dsimp only at heq
      rw [dite_eq_left hb₁.1, dite_eq_left hb₂.1] at heq
      by_contra hne
      wlog hlt : b₁ < b₂ generalizing b₁ b₂
      · exact this hb₂ hb₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have hgap : b₁ + 2 ≤ b₂ := by omega
      have htgap : t (b₁ + 1) + δ ≤ t b₂ := (hstep (b₁ + 1)).trans (ht_mono hgap)
      have hdiv_gap : (t (b₁ + 1) - t0) / δ + 1 ≤ (t b₂ - t0) / δ := by
        rw [add_comm, ← div_self hδ.ne', ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hδ.le
      have hk_gap : kb (b₁ + 1) + 1 ≤ kb b₂ := by
        have h1 : ((kb (b₁ + 1) + 1 : ℕ) : ℝ) ≤ (t b₂ - t0) / δ := by
          have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr (ht_ge (b₁ + 1))) hδ.le)
          push_cast; linarith
        exact Nat.le_floor h1
      have h1 := (Classical.choose_spec (hex b₁ hb₁.1)).2.1
      have h2 := (Classical.choose_spec (hex b₂ hb₂.1)).1
      omega
  have hsplit : S.card ≤ (S.filter fun b => b % 2 = 0).card + (S.filter fun b => b % 2 = 1).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro b hb
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · exact Or.inl ⟨hb, h0⟩
    · exact Or.inr ⟨hb, h1⟩
  have he := hparity 0
  have ho := hparity 1
  change S.card ≤ 2 * G.card
  omega

private theorem longRun_mono_eventually {f g : Time → ℝ≥0∞} (h : ∀ᶠ T in atTop, f T ≤ g T) :
    longRun f ≤ longRun g :=
  limsup_le_limsup (h.mono fun T hT => ENNReal.div_le_div_right hT _)
    (by isBoundedDefault) (by isBoundedDefault)

private theorem longRun_ofReal_linear_add_const_le (a b : ℝ) :
    longRun (fun T => ENNReal.ofReal (a * T + b)) ≤ ENNReal.ofReal a := by
  unfold longRun
  have htend : Tendsto (fun T : Time => ENNReal.ofReal (a * T + b) / ENNReal.ofReal T)
      atTop (nhds (ENNReal.ofReal a)) := by
    have hev : ∀ᶠ T : Time in atTop,
        ENNReal.ofReal (a * T + b) / ENNReal.ofReal T = ENNReal.ofReal (a + b / T) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      rw [← ENNReal.ofReal_div_of_pos hT, add_div, mul_div_cancel_right₀ a hT.ne']
    rw [Filter.tendsto_congr' hev]
    have hreal : Tendsto (fun T : Time => a + b / T) atTop (nhds (a + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hreal
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact le_of_eq htend.limsup_eq

private theorem lintegral_finset_sum_meas {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left hfa, ih hft]

/-- **Generic random-clock `longRun` Cox busy-count bound (`longRun_cox_busy_of_inc_jump`):**
zero Fubini / zero random-time measurability! Converts `unified_*_inc_and_jump_le` (at deterministic
times) directly into a `longRun` count bound for ANY random block clock `t ω b`. -/
theorem longRun_cox_busy_of_inc_jump {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : Ω → Time → ℝ} (hXt : ∀ ω, Tame (X ω)) (hXm : ∀ ω, Monotone (X ω))
    (hX_m : ∀ s : Time, Measurable fun ω => X ω s)
    {t : Ω → ℕ → Time} {t0 C_init δ : ℝ} (hC_init : 0 ≤ C_init) (hδ : 0 < δ)
    (hbl_m : Measurable fun ω => backlog (X ω) t0)
    (ht0_lo : ∀ ω, t0 ≤ t ω 0) (ht0_hi : ∀ ω, t ω 0 ≤ t0 + C_init)
    (hstep : ∀ ω b, t ω b + δ ≤ t ω (b + 1))
    {M : Time → ℕ} {c_M C_M α_hi C_hi : ℝ}
    (hc_M : 0 ≤ c_M) (hC_M : 0 ≤ C_M) (hα_hi : 0 ≤ α_hi) (hC_hi : 0 ≤ C_hi)
    (hM_le : ∀ T : Time, 0 ≤ T → (M T : ℝ) ≤ c_M * T + C_M)
    (htM_le : ∀ T : Time, 0 ≤ T → ∀ ω, t ω (M T) ≤ t0 + α_hi * T + C_hi)
    {E_load E_rate : ℝ} (hEl : 0 ≤ E_load) (hEr : 0 ≤ E_rate)
    (hinc : ∀ s u : Time, s ≤ u →
      (∫⁻ ω, ENNReal.ofReal (X ω u - X ω s) ∂P ≤ ENNReal.ofReal (E_load * (u - s)))
      ∧ (P {ω | X ω s < X ω u} ≤ ENNReal.ofReal (E_rate * (u - s)))) :
    longRun (fun T => ∫⁻ ω,
        (((Finset.range (M T)).filter fun b => 0 < backlog (X ω) (t ω b)).card : ℝ≥0∞) ∂P)
      ≤ ENNReal.ofReal (α_hi * (E_load / δ + 2 * E_rate)) := by
  classical
  let B₀ : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal ((backlog (X ω) t0 + (X ω (t0 + C_init) - X ω t0)) / δ)
  have hB₀_m : Measurable B₀ := ENNReal.measurable_ofReal.comp
    ((hbl_m.add ((hX_m (t0 + C_init)).sub (hX_m t0))).div_const δ)
  have hB₀_fin : ∀ ω, B₀ ω ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hEv : ∀ᶠ T : Time in atTop,
      (∫⁻ ω, (((Finset.range (M T)).filter fun b => 0 < backlog (X ω) (t ω b)).card : ℝ≥0∞) ∂P)
        ≤ (∫⁻ ω, min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω) ∂P)
          + ENNReal.ofReal (E_load * (α_hi * T + C_hi) / δ + 1
              + 2 * E_rate * (α_hi * T + C_hi + 2 * δ)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT1
    have hT0 : 0 ≤ T := by linarith
    set K : ℕ := Nat.ceil ((α_hi * T + C_hi) / δ)
    have hK_ge : (α_hi * T + C_hi) / δ ≤ (K : ℝ) := Nat.le_ceil _
    have hK_lt : (K : ℝ) < (α_hi * T + C_hi) / δ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by nlinarith) hδ.le)
    have hK_t : ∀ ω, t ω (M T) ≤ t0 + (K : ℝ) * δ := fun ω =>
      (htM_le T hT0 ω).trans (by have := (div_le_iff₀ hδ).mp hK_ge; linarith)
    have hK1_mul : ((K + 1 : ℕ) : ℝ) * δ ≤ α_hi * T + C_hi + 2 * δ := by
      have h1 : (K : ℝ) * δ < α_hi * T + C_hi + δ := by
        have := (mul_lt_mul_of_pos_right hK_lt hδ)
        rw [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne'] at this; exact this
      push_cast; linarith
    have hpt : ∀ ω : Ω,
        (((Finset.range (M T)).filter fun b => 0 < backlog (X ω) (t ω b)).card : ℝ≥0∞)
          ≤ min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω)
            + ENNReal.ofReal ((X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ)
            + 1
            + 2 * ∑ k ∈ Finset.range (K + 1),
                ({ω' : Ω | X ω' (t0 + (k : ℝ) * δ) < X ω' (t0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                  (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
      have hcard := discrete_backlog_pos_card_le (hXt ω) (hXm ω) hδ (hstep ω) (M T)
      have hjmp : (((Finset.range (M T)).filter fun b => X ω (t ω b) < X ω (t ω (b + 1))).card : ℝ)
          ≤ 2 * (((Finset.range (K + 1)).filter fun k : ℕ =>
              X ω (t0 + (k : ℝ) * δ) < X ω (t0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ) := by
        exact_mod_cast card_jump_random_times_le_two_mul_grid (hXm ω) hδ (ht0_lo ω) (hstep ω) (hK_t ω)
      have hbl0 : backlog (X ω) (t ω 0) ≤ backlog (X ω) t0 + (X ω (t0 + C_init) - X ω t0) := by
        have hs := backlog_step_le (hXt ω) (hXm ω) (ht0_lo ω)
        have hm1 : max 0 (backlog (X ω) t0 - (t ω 0 - t0)) ≤ backlog (X ω) t0 :=
          max_le (backlog_nonneg _ _) (by linarith [ht0_lo ω])
        have hm2 : X ω (t ω 0) ≤ X ω (t0 + C_init) := hXm ω (ht0_hi ω)
        linarith
      have hmin_le : min (M T : ℝ) (backlog (X ω) (t ω 0) / δ)
          ≤ min ((c_M + C_M) * T) ((backlog (X ω) t0 + (X ω (t0 + C_init) - X ω t0)) / δ) :=
        min_le_min ((hM_le T hT0).trans (by nlinarith))
          (div_le_div_of_nonneg_right hbl0 hδ.le)
      have hinc_le : (X ω (t ω (M T)) - X ω (t ω 0)) / δ
          ≤ (X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ :=
        div_le_div_of_nonneg_right
          (sub_le_sub (hXm ω (htM_le T hT0 ω)) (hXm ω (ht0_lo ω))) hδ.le
      have hreal : (((Finset.range (M T)).filter fun b => 0 < backlog (X ω) (t ω b)).card : ℝ)
          ≤ min ((c_M + C_M) * T) ((backlog (X ω) t0 + (X ω (t0 + C_init) - X ω t0)) / δ)
            + (X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ
            + 1
            + 2 * (((Finset.range (K + 1)).filter fun k : ℕ =>
                X ω (t0 + (k : ℝ) * δ) < X ω (t0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ) := by linarith
      have hmin_nn : 0 ≤ min ((c_M + C_M) * T)
          ((backlog (X ω) t0 + (X ω (t0 + C_init) - X ω t0)) / δ) :=
        le_min (by nlinarith) (div_nonneg
          (add_nonneg (backlog_nonneg _ _) (sub_nonneg.mpr (hXm ω (by linarith)))) hδ.le)
      have hinc_nn : 0 ≤ (X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ :=
        div_nonneg (sub_nonneg.mpr (hXm ω (by nlinarith))) hδ.le
      have hsum_eq : (((Finset.range (K + 1)).filter fun k : ℕ =>
            X ω (t0 + (k : ℝ) * δ) < X ω (t0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ≥0∞)
          = ∑ k ∈ Finset.range (K + 1),
              ({ω' : Ω | X ω' (t0 + (k : ℝ) * δ) < X ω' (t0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                (fun _ => (1 : ℝ≥0∞)) ω := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : X ω (t0 + (k : ℝ) * δ) < X ω (t0 + ((k + 1 : ℕ) : ℝ) * δ)
        · rw [ite_eq_left hk, Set.indicator_of_mem hk]; simp
        · rw [ite_eq_right hk, Set.indicator_of_notMem hk]; simp
      have h2c : ENNReal.ofReal (2 * (((Finset.range (K + 1)).filter fun k : ℕ =>
            X ω (t0 + (k : ℝ) * δ) < X ω (t0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ))
          = 2 * ∑ k ∈ Finset.range (K + 1),
              ({ω' : Ω | X ω' (t0 + (k : ℝ) * δ) < X ω' (t0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                (fun _ => (1 : ℝ≥0∞)) ω := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, hsum_eq]
      calc (((Finset.range (M T)).filter fun b => 0 < backlog (X ω) (t ω b)).card : ℝ≥0∞)
          = ENNReal.ofReal ((((Finset.range (M T)).filter fun b => 0 < backlog (X ω) (t ω b)).card : ℝ)) := by
              rw [ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (min ((c_M + C_M) * T) ((backlog (X ω) t0 + (X ω (t0 + C_init) - X ω t0)) / δ)
              + (X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ + 1
              + 2 * (((Finset.range (K + 1)).filter fun k : ℕ =>
                  X ω (t0 + (k : ℝ) * δ) < X ω (t0 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ)) :=
              ENNReal.ofReal_le_ofReal hreal
        _ = min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω)
              + ENNReal.ofReal ((X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ) + 1
              + 2 * ∑ k ∈ Finset.range (K + 1),
                  ({ω' : Ω | X ω' (t0 + (k : ℝ) * δ) < X ω' (t0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                    (fun _ => (1 : ℝ≥0∞)) ω := by
              have h1nn : 0 ≤ min ((c_M + C_M) * T)
                    ((backlog (X ω) t0 + (X ω (t0 + C_init) - X ω t0)) / δ)
                  + (X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ := add_nonneg hmin_nn hinc_nn
              rw [ENNReal.ofReal_add (add_nonneg h1nn (by norm_num)) (by positivity),
                ENNReal.ofReal_add h1nn (by norm_num),
                ENNReal.ofReal_add hmin_nn hinc_nn,
                ENNReal.ofReal_min, ENNReal.ofReal_one, h2c]
    have hm1 : Measurable fun ω => min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω) :=
      measurable_const.min hB₀_m
    have hm2 : Measurable fun ω => ENNReal.ofReal ((X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ) :=
      ENNReal.measurable_ofReal.comp (((hX_m (t0 + α_hi * T + C_hi)).sub (hX_m t0)).div_const δ)
    have hm12 : Measurable fun ω => min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω)
        + ENNReal.ofReal ((X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ) := hm1.add hm2
    have hm123 : Measurable fun ω => min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω)
        + ENNReal.ofReal ((X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ) + 1 := hm12.add measurable_const
    have hm_ind : ∀ k : ℕ, Measurable fun ω =>
        ({ω' : Ω | X ω' (t0 + (k : ℝ) * δ) < X ω' (t0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
          (fun _ => (1 : ℝ≥0∞)) ω := fun k =>
      measurable_const.indicator
        (measurableSet_lt (hX_m (t0 + (k : ℝ) * δ)) (hX_m (t0 + ((k + 1 : ℕ) : ℝ) * δ)))
    have hmSum : Measurable fun ω => ∑ k ∈ Finset.range (K + 1),
        ({ω' : Ω | X ω' (t0 + (k : ℝ) * δ) < X ω' (t0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
          (fun _ => (1 : ℝ≥0∞)) ω :=
      Finset.measurable_sum _ fun k _ => hm_ind k
    have hint_inc : ∫⁻ ω, ENNReal.ofReal ((X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ) ∂P
        ≤ ENNReal.ofReal (E_load * (α_hi * T + C_hi) / δ) := by
      have hdiv : ∀ ω, ENNReal.ofReal ((X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ)
          = ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (X ω (t0 + α_hi * T + C_hi) - X ω t0) := fun ω => by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
      simp_rw [hdiv]
      have hmInc : Measurable fun ω => ENNReal.ofReal (X ω (t0 + α_hi * T + C_hi) - X ω t0) :=
        ENNReal.measurable_ofReal.comp ((hX_m _).sub (hX_m _))
      rw [lintegral_const_mul _ hmInc]
      have hbd := (hinc t0 (t0 + α_hi * T + C_hi) (by nlinarith)).1
      calc _ ≤ ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (E_load * (t0 + α_hi * T + C_hi - t0)) := by gcongr
        _ = ENNReal.ofReal (E_load * (α_hi * T + C_hi) / δ) := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]; congr 1; ring
    have hint_sum : 2 * ∫⁻ ω, ∑ k ∈ Finset.range (K + 1),
          ({ω' : Ω | X ω' (t0 + (k : ℝ) * δ) < X ω' (t0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
            (fun _ => (1 : ℝ≥0∞)) ω ∂P
        ≤ ENNReal.ofReal (2 * E_rate * (α_hi * T + C_hi + 2 * δ)) := by
      rw [lintegral_finset_sum_meas P _ _ fun k _ => hm_ind k]
      have hterm : ∀ k ∈ Finset.range (K + 1),
          ∫⁻ ω, ({ω' : Ω | X ω' (t0 + (k : ℝ) * δ) < X ω' (t0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
              (fun _ => (1 : ℝ≥0∞)) ω ∂P
            ≤ ENNReal.ofReal (E_rate * δ) := fun k _ => by
        rw [lintegral_indicator_const (measurableSet_lt (hX_m _) (hX_m _)), one_mul]
        have hstep_k : t0 + (k : ℝ) * δ ≤ t0 + ((k + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
        have hbd := (hinc _ _ hstep_k).2
        refine hbd.trans_eq (congrArg ENNReal.ofReal ?_); push_cast; ring
      calc _ ≤ 2 * ∑ _k ∈ Finset.range (K + 1), ENNReal.ofReal (E_rate * δ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le
        _ = ENNReal.ofReal (2 * (E_rate * (((K + 1 : ℕ) : ℝ) * δ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_ofNat,
                ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
        _ ≤ ENNReal.ofReal (2 * E_rate * (α_hi * T + C_hi + 2 * δ)) :=
              ENNReal.ofReal_le_ofReal (by nlinarith)
    calc _ ≤ ∫⁻ ω, (min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω)
              + ENNReal.ofReal ((X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ) + 1
              + 2 * ∑ k ∈ Finset.range (K + 1),
                  ({ω' : Ω | X ω' (t0 + (k : ℝ) * δ) < X ω' (t0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                    (fun _ => (1 : ℝ≥0∞)) ω) ∂P := lintegral_mono hpt
      _ = (∫⁻ ω, min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω) ∂P)
            + (∫⁻ ω, ENNReal.ofReal ((X ω (t0 + α_hi * T + C_hi) - X ω t0) / δ) ∂P)
            + 1
            + 2 * ∫⁻ ω, ∑ k ∈ Finset.range (K + 1),
                ({ω' : Ω | X ω' (t0 + (k : ℝ) * δ) < X ω' (t0 + ((k + 1 : ℕ) : ℝ) * δ)}).indicator
                  (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
            rw [lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left hm1,
              lintegral_const, measure_univ, one_mul, lintegral_const_mul _ hmSum]
      _ ≤ (∫⁻ ω, min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω) ∂P)
            + ENNReal.ofReal (E_load * (α_hi * T + C_hi) / δ) + 1
            + ENNReal.ofReal (2 * E_rate * (α_hi * T + C_hi + 2 * δ)) := by gcongr
      _ = (∫⁻ ω, min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω) ∂P)
            + ENNReal.ofReal (E_load * (α_hi * T + C_hi) / δ + 1
                + 2 * E_rate * (α_hi * T + C_hi + 2 * δ)) := by
            have hnn1 : 0 ≤ E_load * (α_hi * T + C_hi) / δ := div_nonneg (mul_nonneg hEl (by nlinarith)) hδ.le
            have hnn2 : 0 ≤ 2 * E_rate * (α_hi * T + C_hi + 2 * δ) := mul_nonneg (by linarith) (by nlinarith)
            rw [add_assoc, add_assoc, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add (by norm_num) hnn2,
              ← ENNReal.ofReal_add hnn1 (by linarith)]
            congr 2; ring
  have h1 := longRun_min_linear_finite_eq_zero (P := P) hB₀_m hB₀_fin (add_nonneg hc_M hC_M)
  have h2 : longRun (fun T => ENNReal.ofReal (E_load * (α_hi * T + C_hi) / δ + 1
        + 2 * E_rate * (α_hi * T + C_hi + 2 * δ)))
      ≤ ENNReal.ofReal (α_hi * (E_load / δ + 2 * E_rate)) := by
    have hrew : (fun T : Time => ENNReal.ofReal (E_load * (α_hi * T + C_hi) / δ + 1
          + 2 * E_rate * (α_hi * T + C_hi + 2 * δ)))
        = fun T => ENNReal.ofReal ((α_hi * (E_load / δ + 2 * E_rate)) * T
            + (E_load * C_hi / δ + 1 + 2 * E_rate * (C_hi + 2 * δ))) := by
      funext T; congr 1; ring
    rw [hrew]
    exact longRun_ofReal_linear_add_const_le _ _
  calc _ ≤ longRun (fun T => (∫⁻ ω, min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω) ∂P)
              + ENNReal.ofReal (E_load * (α_hi * T + C_hi) / δ + 1
                  + 2 * E_rate * (α_hi * T + C_hi + 2 * δ))) := longRun_mono_eventually hEv
    _ ≤ longRun (fun T => ∫⁻ ω, min (ENNReal.ofReal ((c_M + C_M) * T)) (B₀ ω) ∂P)
          + longRun (fun T => ENNReal.ofReal (E_load * (α_hi * T + C_hi) / δ + 1
              + 2 * E_rate * (α_hi * T + C_hi + 2 * δ))) := longRun_add_le _ _
    _ ≤ 0 + ENNReal.ofReal (α_hi * (E_load / δ + 2 * E_rate)) := add_le_add (le_of_eq h1) h2
    _ = ENNReal.ofReal (α_hi * (E_load / δ + 2 * E_rate)) := zero_add _

/-- Exact combined full-prior busy-fraction rate across all 7 Cox processes (`hostPaused(S)`,
`hostPaused(R)`, `mediumStorm(S)`, `linkPaused`, `outage`, `channelStorm`, `macHolPaused`) at
discrete block spacing `blockDur` (`≈ 5.62%` at `blockDur = 5 ms` — zero Chebyshev loss,
zero regime-switch penalty, zero random-time Fubini, 100% symbolic in `blockDur`!). -/
def fpCoxBusyRate (blockDur : ℝ) : ℝ :=
  Real.exp (2 * maxClockLogRate)
    * ((2 * fpHostPausedLoad + fpMediumStormLoad + fpLinkPausedLoad
          + fpOutageLoad + fpChannelStormLoad + fpMacHolLoad)
      + 2 * blockDur * (2 * fpHostPausedRate + fpMediumStormRate + fpLinkPausedRate
          + fpOutageRate + fpChannelStormRate + fpMacHolRate))

theorem fpCoxBusyRate_nonneg {blockDur : ℝ} (hb : 0 ≤ blockDur) : 0 ≤ fpCoxBusyRate blockDur := by
  unfold fpCoxBusyRate
  have h1 := Unisono.Solutions.Adaptive.Unified.fpHostPausedLoad_nonneg
  have h2 := Unisono.Solutions.Adaptive.Unified.fpMediumStormLoad_nonneg
  have h3 := Unisono.Solutions.Adaptive.Unified.fpLinkPausedLoad_nonneg
  have h4 := Unisono.Solutions.Adaptive.Unified.fpOutageLoad_nonneg
  have h5 := Unisono.Solutions.Adaptive.Unified.fpChannelStormLoad_nonneg
  have h6 := Unisono.Solutions.Adaptive.Unified.fpMacHolLoad_nonneg
  have r1 := Unisono.Solutions.Adaptive.Unified.fpHostPausedRate_nonneg
  have r2 := Unisono.Solutions.Adaptive.Unified.fpMediumStormRate_nonneg
  have r3 := Unisono.Solutions.Adaptive.Unified.fpLinkPausedRate_nonneg
  have r4 := Unisono.Solutions.Adaptive.Unified.fpOutageRate_nonneg
  have r5 := Unisono.Solutions.Adaptive.Unified.fpChannelStormRate_nonneg
  have r6 := Unisono.Solutions.Adaptive.Unified.fpMacHolRate_nonneg
  positivity

end SamplePathLindleyBusyFraction

end Unisono.Solutions.Tight
