-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightDevMoments
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

/-!
# Sharpened Full-Prior Device-Timestamp `L²` Moments (`UnifiedTightDevSharp`)

The device timestamp moment estimates specialize the Gaussian process and outlier
parameters to `ProofPrior.law`.

1. **Section 1 (`GaussianTanhCoshAndGpSharp`):**
   - `lintegral_exp_mul_tanh_gaussian_le`: exact negation-symmetry bound
     `∫⁻ exp (a * tanh z) dN(0,1) ≤ cosh a`,
   - `fpDevGpVolPow6` (`≈ 9.89`, `40.8×` smaller than `exp 6`) and `fpTanhSqBound` (`≈ 0.540`)
     via `komatsuTail`,
   - `fpDevGpErrPow6Sharp` and `unified_devGpErr_pow6_sharp_le` (cuts `gpWinMax` RMS nearly in half).
2. **Section 2 (`WeightedSwitchedCoxRandomTime`):**
   - Weighted random-time dyadic backlog tail, increment expectation (with `u`-pointwise `hostGP`
     averaging), and jump-probability bounds for `switchedCox`,
   - Layer-cake `min B Z ^ 2` integration lemma `lintegral_min_sq_of_tail_le`.
3. **Section 3 (`SharpPBiasBacklogWindowL2`):**
   - `devPBiasBlWinSq`, `fpPBiasBacklogSq`, and `unified_devPBiasBlWinSq_le`: bounds
     `(pBias(m) * backlog (hostPaused h) q)^2` over any window `[τ_lo, τ_hi]` using
     `backlog_step_le` (`min B (bl τ_lo)^2 + 2 * B * ΔX`) instead of deterministic `B^2`.
4. **Section 4 (`SharpDevBiasStepWindowL2`):**
   - `devBiasStepWinSq`, `fpDevBiasWinProb`, and `unified_devBiasStepWinSq_le`: bounds
     `devBiasStep^2` directly inside the clean envelope via `W_0`-lookback (`≈ 0.81 ms` capture,
     `≈ 0.69 ms` playback instead of jumping to `2 * capBufDur = 1.0 s` / `outBadCap = 0.89 s`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Streaming
open Unisono.Spec.Processes
open Unisono.Solutions.Adaptive.Unified (hasLaw_hyperCoord_fp lintegral_unified_fst lintegral_unified_regimeExp_eq hasLaw_unified_hyperCoord hasLaw_unified_dynCoord indepFun_unified_hyperCoord indepFun_unified_dynCoord fp_measurable_hostRegime switchedCox_backlog_gt_geometric_le tsum_geometric_chebyshev_le switchedCoxRaw_sub_eq_sum_tail gaussianReal_Ioi_le_komatsuTail komatsuTail)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Negation-Symmetry `cosh`/`tanh` Moments & Sharpened `devGpErr` 6th Moment -/

section GaussianTanhCoshAndGpSharp

theorem sigmoid_mono_sharp : Monotone sigmoid := fun a b hab => by
  unfold sigmoid
  exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (neg_le_neg hab)])

theorem cosh_le_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h2 : Real.exp (-(a + b)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hprod : 0 ≤ (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) :=
    mul_nonneg (by linarith) (by linarith)
  have hba : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have hab' : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

/-- Negation-symmetry bound on `gaussianReal 0 1`: for every `a ≥ 0`,
`∫⁻ z, ofReal (exp (a * tanh z)) ≤ ofReal (cosh a)`. -/
theorem lintegral_exp_mul_tanh_gaussian_le {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (a * Real.tanh z)) ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal (Real.cosh a) := by
  have htanh_m : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hm_pos : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (a * Real.tanh z)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul htanh_m))
  have hneg_map : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1 : ℝ)
    have hfn : (fun x : ℝ => (-1 : ℝ) * x) = Neg.neg := funext fun x => by ring
    rw [hfn] at h
    simpa using h
  have hneg_eq : ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (a * Real.tanh z)) ∂(gaussianReal 0 1)
      = ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(a * Real.tanh z))) ∂(gaussianReal 0 1) := by
    conv_lhs => rw [← hneg_map]
    rw [lintegral_map hm_pos measurable_neg]
    refine lintegral_congr fun z => ?_
    rw [Real.tanh_neg]; congr 2; ring
  have htwo : ENNReal.ofReal (2 : ℝ)
        * ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (a * Real.tanh z)) ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal (2 * Real.cosh a) := by
    have h2eq : ENNReal.ofReal (2 : ℝ)
          * ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (a * Real.tanh z)) ∂(gaussianReal 0 1)
        = (∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (a * Real.tanh z)) ∂(gaussianReal 0 1))
          + ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(a * Real.tanh z))) ∂(gaussianReal 0 1) := by
      rw [← hneg_eq, ← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    rw [h2eq, ← lintegral_add_left hm_pos]
    have hpt : ∀ z : ℝ, ENNReal.ofReal (Real.exp (a * Real.tanh z))
          + ENNReal.ofReal (Real.exp (-(a * Real.tanh z)))
        ≤ ENNReal.ofReal (2 * Real.cosh a) := fun z => by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : Real.exp (a * Real.tanh z) + Real.exp (-(a * Real.tanh z))
          = 2 * Real.cosh (a * Real.tanh z) := by rw [Real.cosh_eq]; ring
      rw [h1]
      have habs : |a * Real.tanh z| ≤ a := by
        rw [abs_mul, abs_of_nonneg ha]
        exact mul_le_of_le_one_right ha (Real.abs_tanh_lt_one z).le
      have hcosh : Real.cosh (a * Real.tanh z) ≤ Real.cosh a := by
        rw [← Real.cosh_abs (a * Real.tanh z)]
        exact cosh_le_cosh_of_nonneg (abs_nonneg _) habs
      linarith
    exact (lintegral_mono hpt).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  calc ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (a * Real.tanh z)) ∂(gaussianReal 0 1)
      = ENNReal.ofReal (1 / 2)
          * (ENNReal.ofReal 2 * ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (a * Real.tanh z))
              ∂(gaussianReal 0 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * Real.cosh a) :=
        mul_le_mul_of_nonneg_left htwo zero_le
    _ = ENNReal.ofReal (Real.cosh a) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-- Exact symmetry bound `gaussianReal 0 1 (Set.Ioi 0) ≤ ENNReal.ofReal (1 / 2)`. -/
theorem gaussianReal_Ioi_zero_le_half :
    gaussianReal 0 1 (Set.Ioi (0 : ℝ)) ≤ ENNReal.ofReal (1 / 2) := by
  have hneg_map : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1 : ℝ)
    have hfn : (fun x : ℝ => (-1 : ℝ) * x) = Neg.neg := funext fun x => by ring
    rw [hfn] at h; simpa using h
  have hioi_eq : gaussianReal 0 1 (Set.Iio (0 : ℝ)) = gaussianReal 0 1 (Set.Ioi (0 : ℝ)) := by
    conv_lhs => rw [← hneg_map]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1; ext z; simp
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2
  have hun : gaussianReal 0 1 (Set.Iio 0) + gaussianReal 0 1 (Set.Ioi 0) ≤ 1 := by
    rw [← measure_union hdisj measurableSet_Ioi]
    exact prob_le_one
  rw [hioi_eq, ← two_mul] at hun
  calc gaussianReal 0 1 (Set.Ioi 0)
      = ENNReal.ofReal (1 / 2) * (2 * gaussianReal 0 1 (Set.Ioi 0)) := by
        rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (1 / 2) * 1 := mul_le_mul_of_nonneg_left hun zero_le
    _ = ENNReal.ofReal (1 / 2) := mul_one _

/-- 5-piece `komatsuTail` bound on `E[cosh (6 * sigmoid (-1/2 + (1/2) * Z))]` (`≈ 9.89`,
`40.8×` smaller than `exp 6 = 403.4`). -/
def fpDevGpVolPow6 : ℝ :=
  let c0 := Real.cosh (6 * sigmoid (-1 / 2))
  let c1 := Real.cosh (6 * sigmoid 0)
  let c2 := Real.cosh (6 * sigmoid (1 / 2))
  let c3 := Real.cosh (6 * sigmoid 1)
  let c4 := Real.cosh 6
  c0 + (c1 - c0) * (1 / 2) + (c2 - c1) * komatsuTail 1
    + (c3 - c2) * komatsuTail 2 + (c4 - c3) * komatsuTail 3

theorem fpDevGpVolPow6_pos : 0 < fpDevGpVolPow6 := by
  unfold fpDevGpVolPow6
  have h01 : Real.cosh (6 * sigmoid (-1 / 2)) ≤ Real.cosh (6 * sigmoid 0) :=
    cosh_le_cosh_of_nonneg (by have := sigmoid_pos (-1 / 2); positivity)
      (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp (by norm_num)) (by norm_num))
  have h12 : Real.cosh (6 * sigmoid 0) ≤ Real.cosh (6 * sigmoid (1 / 2)) :=
    cosh_le_cosh_of_nonneg (by have := sigmoid_pos 0; positivity)
      (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp (by norm_num)) (by norm_num))
  have h23 : Real.cosh (6 * sigmoid (1 / 2)) ≤ Real.cosh (6 * sigmoid 1) :=
    cosh_le_cosh_of_nonneg (by have := sigmoid_pos (1 / 2); positivity)
      (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp (by norm_num)) (by norm_num))
  have h34 : Real.cosh (6 * sigmoid 1) ≤ Real.cosh 6 :=
    cosh_le_cosh_of_nonneg (by have := sigmoid_pos 1; positivity)
      (by linarith [sigmoid_lt_one 1])
  have hc0 : 0 < Real.cosh (6 * sigmoid (-1 / 2)) := Real.cosh_pos _
  have hk1 := komatsuTail_nonneg 1
  have hk2 := komatsuTail_nonneg 2
  have hk3 := komatsuTail_nonneg 3
  nlinarith

theorem lintegral_cosh_six_sigmoid_le :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.cosh (6 * sigmoid (-1 / 2 + (1 / 2) * z))) ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal fpDevGpVolPow6 := by
  set c0 := Real.cosh (6 * sigmoid (-1 / 2))
  set c1 := Real.cosh (6 * sigmoid 0)
  set c2 := Real.cosh (6 * sigmoid (1 / 2))
  set c3 := Real.cosh (6 * sigmoid 1)
  set c4 := Real.cosh 6
  have h01 : c0 ≤ c1 := cosh_le_cosh_of_nonneg (by have := sigmoid_pos (-1 / 2); positivity)
    (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp (by norm_num)) (by norm_num))
  have h12 : c1 ≤ c2 := cosh_le_cosh_of_nonneg (by have := sigmoid_pos 0; positivity)
    (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp (by norm_num)) (by norm_num))
  have h23 : c2 ≤ c3 := cosh_le_cosh_of_nonneg (by have := sigmoid_pos (1 / 2); positivity)
    (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp (by norm_num)) (by norm_num))
  have h34 : c3 ≤ c4 := cosh_le_cosh_of_nonneg (by have := sigmoid_pos 1; positivity)
    (by linarith [sigmoid_lt_one 1])
  have hc0_nn : 0 ≤ c0 := (Real.cosh_pos _).le
  have hpt : ∀ z : ℝ, ENNReal.ofReal (Real.cosh (6 * sigmoid (-1 / 2 + (1 / 2) * z)))
      ≤ ENNReal.ofReal c0
        + (Set.Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (c1 - c0)) z
        + (Set.Ioi (1 : ℝ)).indicator (fun _ => ENNReal.ofReal (c2 - c1)) z
        + (Set.Ioi (2 : ℝ)).indicator (fun _ => ENNReal.ofReal (c3 - c2)) z
        + (Set.Ioi (3 : ℝ)).indicator (fun _ => ENNReal.ofReal (c4 - c3)) z := fun z => by
    have hstep : Real.cosh (6 * sigmoid (-1 / 2 + (1 / 2) * z))
        ≤ c0 + (if 0 < z then c1 - c0 else 0) + (if 1 < z then c2 - c1 else 0)
          + (if 2 < z then c3 - c2 else 0) + (if 3 < z then c4 - c3 else 0) := by
      have hpos : 0 ≤ 6 * sigmoid (-1 / 2 + (1 / 2) * z) := by
        have := sigmoid_pos (-1 / 2 + (1 / 2) * z); positivity
      by_cases h0 : 0 < z
      · by_cases h1 : 1 < z
        · by_cases h2 : 2 < z
          · by_cases h3 : 3 < z
            · rw [ite_eq_left h0, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
              have hle : Real.cosh (6 * sigmoid (-1 / 2 + (1 / 2) * z)) ≤ c4 :=
                cosh_le_cosh_of_nonneg hpos (by linarith [sigmoid_lt_one (-1 / 2 + (1 / 2) * z)])
              linarith
            · rw [ite_eq_left h0, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
              have hle : Real.cosh (6 * sigmoid (-1 / 2 + (1 / 2) * z)) ≤ c3 :=
                cosh_le_cosh_of_nonneg hpos
                  (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp (by linarith)) (by norm_num))
              linarith
          · have h3 : ¬ 3 < z := by linarith
            rw [ite_eq_left h0, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
            have hle : Real.cosh (6 * sigmoid (-1 / 2 + (1 / 2) * z)) ≤ c2 :=
              cosh_le_cosh_of_nonneg hpos
                (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp (by linarith)) (by norm_num))
            linarith
        · have h2 : ¬ 2 < z := by linarith
          have h3 : ¬ 3 < z := by linarith
          rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          have hle : Real.cosh (6 * sigmoid (-1 / 2 + (1 / 2) * z)) ≤ c1 :=
            cosh_le_cosh_of_nonneg hpos
              (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp (by linarith)) (by norm_num))
          linarith
      · have h1 : ¬ 1 < z := by linarith
        have h2 : ¬ 2 < z := by linarith
        have h3 : ¬ 3 < z := by linarith
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        have hle : Real.cosh (6 * sigmoid (-1 / 2 + (1 / 2) * z)) ≤ c0 :=
          cosh_le_cosh_of_nonneg hpos
            (mul_le_mul_of_nonneg_left (sigmoid_mono_sharp (by linarith)) (by norm_num))
        linarith
    refine (ENNReal.ofReal_le_ofReal hstep).trans_eq ?_
    have hi : ∀ (a d : ℝ), 0 ≤ d → ENNReal.ofReal (if a < z then d else 0)
        = (Set.Ioi a).indicator (fun _ => ENNReal.ofReal d) z := fun a d _ => by
      by_cases h : a < z
      · rw [ite_eq_left h, Set.indicator_of_mem h]
      · rw [ite_eq_right h, ENNReal.ofReal_zero, Set.indicator_of_notMem h]
    have hnn0 : 0 ≤ (if 0 < z then c1 - c0 else 0) := by split_ifs <;> linarith
    have hnn1 : 0 ≤ (if 1 < z then c2 - c1 else 0) := by split_ifs <;> linarith
    have hnn2 : 0 ≤ (if 2 < z then c3 - c2 else 0) := by split_ifs <;> linarith
    have hnn3 : 0 ≤ (if 3 < z then c4 - c3 else 0) := by split_ifs <;> linarith
    rw [ENNReal.ofReal_add (by linarith) hnn3, ENNReal.ofReal_add (by linarith) hnn2,
      ENNReal.ofReal_add (by linarith) hnn1, ENNReal.ofReal_add hc0_nn hnn0,
      hi 0 _ (by linarith), hi 1 _ (by linarith), hi 2 _ (by linarith), hi 3 _ (by linarith)]
  have hm0 : Measurable fun z : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (c1 - c0)) z :=
    measurable_const.indicator measurableSet_Ioi
  have hm1 : Measurable fun z : ℝ => (Set.Ioi (1 : ℝ)).indicator (fun _ => ENNReal.ofReal (c2 - c1)) z :=
    measurable_const.indicator measurableSet_Ioi
  have hm2 : Measurable fun z : ℝ => (Set.Ioi (2 : ℝ)).indicator (fun _ => ENNReal.ofReal (c3 - c2)) z :=
    measurable_const.indicator measurableSet_Ioi
  have hma0 : Measurable fun z : ℝ => ENNReal.ofReal c0
      + (Set.Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (c1 - c0)) z :=
    measurable_const.add hm0
  have hma1 : Measurable fun z : ℝ => ENNReal.ofReal c0
      + (Set.Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (c1 - c0)) z
      + (Set.Ioi (1 : ℝ)).indicator (fun _ => ENNReal.ofReal (c2 - c1)) z :=
    hma0.add hm1
  have hma2 : Measurable fun z : ℝ => ENNReal.ofReal c0
      + (Set.Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (c1 - c0)) z
      + (Set.Ioi (1 : ℝ)).indicator (fun _ => ENNReal.ofReal (c2 - c1)) z
      + (Set.Ioi (2 : ℝ)).indicator (fun _ => ENNReal.ofReal (c3 - c2)) z :=
    hma1.add hm2
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hma2, lintegral_add_left hma1, lintegral_add_left hma0,
    lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const measurableSet_Ioi, lintegral_indicator_const measurableSet_Ioi,
    lintegral_indicator_const measurableSet_Ioi, lintegral_indicator_const measurableSet_Ioi]
  have h1 := mul_le_mul_of_nonneg_left gaussianReal_Ioi_zero_le_half zero_le
    (a := ENNReal.ofReal (c1 - c0))
  have h2 := mul_le_mul_of_nonneg_left (gaussianReal_Ioi_le_komatsuTail 1) zero_le
    (a := ENNReal.ofReal (c2 - c1))
  have h3 := mul_le_mul_of_nonneg_left (gaussianReal_Ioi_le_komatsuTail 2) zero_le
    (a := ENNReal.ofReal (c3 - c2))
  have h4 := mul_le_mul_of_nonneg_left (gaussianReal_Ioi_le_komatsuTail 3) zero_le
    (a := ENNReal.ofReal (c4 - c3))
  refine (add_le_add (add_le_add (add_le_add (add_le_add le_rfl h1) h2) h3) h4).trans_eq ?_
  have hk1 := komatsuTail_nonneg 1
  have hk2 := komatsuTail_nonneg 2
  have hk3 := komatsuTail_nonneg 3
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add hc0_nn (by nlinarith), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  rfl

/-- 4-piece `komatsuTail` bound on `E[tanh(Z)^2]` (`≈ 0.5401`, nearly `2×` smaller than `1`). -/
def fpTanhSqBound : ℝ :=
  let t1 := Real.tanh (1 / 2) ^ 2
  let t2 := Real.tanh 1 ^ 2
  let t3 := Real.tanh (3 / 2) ^ 2
  t1 + (t2 - t1) * (2 * komatsuTail (1 / 2))
    + (t3 - t2) * (2 * komatsuTail 1)
    + (1 - t3) * (2 * komatsuTail (3 / 2))

private theorem tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]) (Real.cosh_pos x).le

private theorem tanh_mono_sharp : Monotone Real.tanh := fun a b hab => by
  have hrew : ∀ x : ℝ, Real.tanh x = 1 - 2 * (1 + Real.exp (2 * x))⁻¹ := fun x => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp : Real.exp (2 * x) = Real.exp x * Real.exp x := by
      rw [← Real.exp_add, two_mul]
    have hinv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    rw [hexp, hinv]
    have hne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hne1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
    have hne2 : 1 + Real.exp x * Real.exp x ≠ 0 := by positivity
    field_simp [hne, hne1, hne2]
    ring
  rw [hrew a, hrew b]
  have h1 : 1 + Real.exp (2 * a) ≤ 1 + Real.exp (2 * b) := by
    linarith [Real.exp_le_exp.mpr (by linarith : 2 * a ≤ 2 * b)]
  have h2 := inv_anti₀ (by positivity : (0 : ℝ) < 1 + Real.exp (2 * a)) h1
  linarith

private theorem tanh_sq_le_of_abs_le {z a : ℝ} (h : |z| ≤ a) :
    Real.tanh z ^ 2 ≤ Real.tanh a ^ 2 := by
  have habs : |Real.tanh z| ≤ Real.tanh a := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg (tanh_nonneg_of_nonneg hz)]
      exact tanh_mono_sharp (by rwa [abs_of_nonneg hz] at h)
    · have htn : Real.tanh z ≤ 0 := by
        have := tanh_nonneg_of_nonneg (neg_nonneg.mpr hz)
        rw [Real.tanh_neg] at this; linarith
      rw [abs_of_nonpos htn, ← Real.tanh_neg]
      exact tanh_mono_sharp (by rwa [abs_of_nonpos hz] at h)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [sq_abs] at hsq

theorem fpTanhSqBound_pos : 0 < fpTanhSqBound := by
  unfold fpTanhSqBound
  have h01 : 0 ≤ Real.tanh (1 / 2) := tanh_nonneg_of_nonneg (by norm_num)
  have h12 : Real.tanh (1 / 2) ^ 2 ≤ Real.tanh 1 ^ 2 :=
    pow_le_pow_left₀ h01 (tanh_mono_sharp (by norm_num)) 2
  have h23 : Real.tanh 1 ^ 2 ≤ Real.tanh (3 / 2) ^ 2 :=
    pow_le_pow_left₀ (tanh_nonneg_of_nonneg zero_le_one) (tanh_mono_sharp (by norm_num)) 2
  have h34 : Real.tanh (3 / 2) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_tanh_lt_one (3 / 2)).le 2
    rwa [sq_abs, one_pow] at this
  have hpos : 0 < Real.tanh (1 / 2) ^ 2 := by
    refine sq_pos_of_pos ?_
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_pos (by linarith [Real.exp_lt_exp.mpr (by norm_num : -(1 / 2 : ℝ) < 1 / 2)])
      (Real.cosh_pos _)
  have hk1 := komatsuTail_nonneg (1 / 2)
  have hk2 := komatsuTail_nonneg 1
  have hk3 := komatsuTail_nonneg (3 / 2)
  nlinarith

private theorem gaussianReal_abs_gt_le_two_komatsuTail (a : ℝ) :
    gaussianReal 0 1 {z : ℝ | a < |z|} ≤ ENNReal.ofReal (2 * komatsuTail a) := by
  have hsub : {z : ℝ | a < |z|} ⊆ Set.Ioi a ∪ Neg.neg ⁻¹' Set.Ioi a := fun z hz => by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_preimage] at hz ⊢
    rcases lt_abs.mp hz with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hneg_map : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1 : ℝ)
    have hfn : (fun x : ℝ => (-1 : ℝ) * x) = Neg.neg := funext fun x => by ring
    rw [hfn] at h; simpa using h
  have hpre : gaussianReal 0 1 (Neg.neg ⁻¹' Set.Ioi a) = gaussianReal 0 1 (Set.Ioi a) := by
    rw [← Measure.map_apply measurable_neg measurableSet_Ioi, hneg_map]
  calc gaussianReal 0 1 {z : ℝ | a < |z|}
      ≤ gaussianReal 0 1 (Set.Ioi a ∪ Neg.neg ⁻¹' Set.Ioi a) := measure_mono hsub
    _ ≤ gaussianReal 0 1 (Set.Ioi a) + gaussianReal 0 1 (Neg.neg ⁻¹' Set.Ioi a) :=
        measure_union_le _ _
    _ = gaussianReal 0 1 (Set.Ioi a) + gaussianReal 0 1 (Set.Ioi a) := by rw [hpre]
    _ ≤ ENNReal.ofReal (komatsuTail a) + ENNReal.ofReal (komatsuTail a) :=
        add_le_add (gaussianReal_Ioi_le_komatsuTail a) (gaussianReal_Ioi_le_komatsuTail a)
    _ = ENNReal.ofReal (2 * komatsuTail a) := by
        rw [← ENNReal.ofReal_add (komatsuTail_nonneg a) (komatsuTail_nonneg a)]; congr 1; ring

theorem lintegral_tanh_sq_gaussian_le :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.tanh z ^ 2) ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal fpTanhSqBound := by
  set t1 := Real.tanh (1 / 2) ^ 2
  set t2 := Real.tanh 1 ^ 2
  set t3 := Real.tanh (3 / 2) ^ 2
  have h12 : t1 ≤ t2 := pow_le_pow_left₀ (tanh_nonneg_of_nonneg (by norm_num))
    (tanh_mono_sharp (by norm_num)) 2
  have h23 : t2 ≤ t3 := pow_le_pow_left₀ (tanh_nonneg_of_nonneg zero_le_one)
    (tanh_mono_sharp (by norm_num)) 2
  have h34 : t3 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_tanh_lt_one (3 / 2)).le 2
    rwa [sq_abs, one_pow] at this
  have hms : ∀ a : ℝ, MeasurableSet {z : ℝ | a < |z|} := fun a =>
    measurableSet_lt measurable_const continuous_abs.measurable
  have hpt : ∀ z : ℝ, ENNReal.ofReal (Real.tanh z ^ 2)
      ≤ ENNReal.ofReal t1
        + ({z : ℝ | (1 / 2 : ℝ) < |z|}).indicator (fun _ => ENNReal.ofReal (t2 - t1)) z
        + ({z : ℝ | (1 : ℝ) < |z|}).indicator (fun _ => ENNReal.ofReal (t3 - t2)) z
        + ({z : ℝ | (3 / 2 : ℝ) < |z|}).indicator (fun _ => ENNReal.ofReal (1 - t3)) z := fun z => by
    have hstep : Real.tanh z ^ 2
        ≤ t1 + (if (1 / 2 : ℝ) < |z| then t2 - t1 else 0)
          + (if (1 : ℝ) < |z| then t3 - t2 else 0)
          + (if (3 / 2 : ℝ) < |z| then 1 - t3 else 0) := by
      by_cases h1 : (1 / 2 : ℝ) < |z|
      · by_cases h2 : (1 : ℝ) < |z|
        · by_cases h3 : (3 / 2 : ℝ) < |z|
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
            have hle : Real.tanh z ^ 2 ≤ 1 := by
              have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_tanh_lt_one z).le 2
              rwa [sq_abs, one_pow] at this
            linarith
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
            linarith [tanh_sq_le_of_abs_le (not_lt.mp h3)]
        · have h3 : ¬ (3 / 2 : ℝ) < |z| := by linarith
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
          linarith [tanh_sq_le_of_abs_le (not_lt.mp h2)]
      · have h2 : ¬ (1 : ℝ) < |z| := by linarith
        have h3 : ¬ (3 / 2 : ℝ) < |z| := by linarith
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        linarith [tanh_sq_le_of_abs_le (not_lt.mp h1)]
    refine (ENNReal.ofReal_le_ofReal hstep).trans_eq ?_
    have hi : ∀ (a d : ℝ), 0 ≤ d → ENNReal.ofReal (if a < |z| then d else 0)
        = ({z' : ℝ | a < |z'|}).indicator (fun _ => ENNReal.ofReal d) z := fun a d _ => by
      by_cases h : a < |z|
      · rw [ite_eq_left h, Set.indicator_of_mem h]
      · rw [ite_eq_right h, ENNReal.ofReal_zero, Set.indicator_of_notMem h]
    have hnn1 : 0 ≤ (if (1 / 2 : ℝ) < |z| then t2 - t1 else 0) := by split_ifs <;> linarith
    have hnn2 : 0 ≤ (if (1 : ℝ) < |z| then t3 - t2 else 0) := by split_ifs <;> linarith
    have hnn3 : 0 ≤ (if (3 / 2 : ℝ) < |z| then 1 - t3 else 0) := by split_ifs <;> linarith
    rw [ENNReal.ofReal_add (by positivity) hnn3, ENNReal.ofReal_add (by positivity) hnn2,
      ENNReal.ofReal_add (sq_nonneg _) hnn1, hi (1 / 2) _ (by linarith),
      hi 1 _ (by linarith), hi (3 / 2) _ (by linarith)]
  have hm1 : Measurable fun z : ℝ =>
      ({z' : ℝ | (1 / 2 : ℝ) < |z'|}).indicator (fun _ => ENNReal.ofReal (t2 - t1)) z :=
    measurable_const.indicator (hms _)
  have hm2 : Measurable fun z : ℝ =>
      ({z' : ℝ | (1 : ℝ) < |z'|}).indicator (fun _ => ENNReal.ofReal (t3 - t2)) z :=
    measurable_const.indicator (hms _)
  have hma1 : Measurable fun z : ℝ => ENNReal.ofReal t1
      + ({z' : ℝ | (1 / 2 : ℝ) < |z'|}).indicator (fun _ => ENNReal.ofReal (t2 - t1)) z :=
    measurable_const.add hm1
  have hma2 : Measurable fun z : ℝ => ENNReal.ofReal t1
      + ({z' : ℝ | (1 / 2 : ℝ) < |z'|}).indicator (fun _ => ENNReal.ofReal (t2 - t1)) z
      + ({z' : ℝ | (1 : ℝ) < |z'|}).indicator (fun _ => ENNReal.ofReal (t3 - t2)) z :=
    hma1.add hm2
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hma2, lintegral_add_left hma1, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const (hms _), lintegral_indicator_const (hms _),
    lintegral_indicator_const (hms _)]
  have h1 := mul_le_mul_of_nonneg_left (gaussianReal_abs_gt_le_two_komatsuTail (1 / 2)) zero_le
    (a := ENNReal.ofReal (t2 - t1))
  have h2 := mul_le_mul_of_nonneg_left (gaussianReal_abs_gt_le_two_komatsuTail 1) zero_le
    (a := ENNReal.ofReal (t3 - t2))
  have h3 := mul_le_mul_of_nonneg_left (gaussianReal_abs_gt_le_two_komatsuTail (3 / 2)) zero_le
    (a := ENNReal.ofReal (1 - t3))
  refine (add_le_add (add_le_add (add_le_add le_rfl h1) h2) h3).trans_eq ?_
  have hk1 := komatsuTail_nonneg (1 / 2)
  have hk2 := komatsuTail_nonneg 1
  have hk3 := komatsuTail_nonneg (3 / 2)
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (sq_nonneg _) (by nlinarith),
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  rfl

/-- Generic regime-indexed Gaussian expectation bound: if `f : ℝ → ℝ≥0∞` is measurable and
`∫⁻ z, f z ∂(gaussianReal 0 1) ≤ C`, then for any measurable `W : UnifiedSpace H R → ℝ≥0∞` and
`M : UnifiedSpace H R → ℤ` independent of `c m`,
`∫⁻ p, W p * f (eval (M p) (p.1 (c (M p)))) ≤ C * ∫⁻ p, W p`. -/
theorem lintegral_unified_regime_apply_le {c : ℤ → HyperCoord H R}
    (eval : ∀ m, (c m).Val → ℝ) (hval_m : ∀ m, Measurable (eval m))
    (hv : ∀ m, Nonempty (c m).Val)
    (hLaw : ∀ m, (hyperCoordLaw (c m)).map (eval m) = gaussianReal 0 1)
    {W : UnifiedSpace H R → ℝ≥0∞} {M : UnifiedSpace H R → ℤ}
    (hW_m : Measurable W) (hM_m : Measurable M)
    (hWM_ind : ∀ m : ℤ, ∀ θ₁ θ₂ ω, (∀ k ≠ c m, θ₁ k = θ₂ k) →
      (W (θ₁, ω), M (θ₁, ω)) = (W (θ₂, ω), M (θ₂, ω)))
    {f : ℝ → ℝ≥0∞} (hf_m : Measurable f) {C : ℝ≥0∞}
    (hC : ∫⁻ z : ℝ, f z ∂(gaussianReal 0 1) ≤ C) :
    ∫⁻ p : UnifiedSpace H R, W p * f (eval (M p) (p.1 (c (M p)))) ∂unifiedMeasure
      ≤ C * ∫⁻ p : UnifiedSpace H R, W p ∂unifiedMeasure := by
  have htsum : ∀ p : UnifiedSpace H R,
      W p * f (eval (M p) (p.1 (c (M p))))
        = ∑' m : ℤ, ({p' : UnifiedSpace H R | M p' = m}).indicator W p * f (eval m (p.1 (c m))) :=
    fun p => by
      rw [tsum_eq_single (M p)]
      · rw [Set.indicator_of_mem rfl]
      · intro m hm
        rw [Set.indicator_of_notMem (show M p ≠ m from Ne.symm hm), zero_mul]
  simp_rw [htsum]
  have hm_term : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
      ({p' : UnifiedSpace H R | M p' = m}).indicator W p * f (eval m (p.1 (c m))) := fun m =>
    (hW_m.indicator (measurableSet_eq_fun hM_m measurable_const)).mul
      (hf_m.comp ((hval_m m).comp ((measurable_pi_apply (c m)).comp measurable_fst)))
  rw [lintegral_tsum fun m => (hm_term m).aemeasurable]
  have hper : ∀ m : ℤ, ∫⁻ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | M p' = m}).indicator W p * f (eval m (p.1 (c m))) ∂unifiedMeasure
      ≤ C * ∫⁻ p : UnifiedSpace H R,
          ({p' : UnifiedSpace H R | M p' = m}).indicator W p ∂unifiedMeasure := fun m => by
    have hind : IndepFun
        (fun p : UnifiedSpace H R => ({p' : UnifiedSpace H R | M p' = m}).indicator W p)
        (fun p : UnifiedSpace H R => p.1 (c m)) unifiedMeasure := by
      refine indepFun_unified_hyperCoord (c m) (hv m)
        (hW_m.indicator (measurableSet_eq_fun hM_m measurable_const)) ?_
      intro θ₁ θ₂ ω hne
      have hpair := hWM_ind m θ₁ θ₂ ω hne
      have hWeq : W (θ₁, ω) = W (θ₂, ω) := congrArg Prod.fst hpair
      have hMeq : M (θ₁, ω) = M (θ₂, ω) := congrArg Prod.snd hpair
      by_cases hm : M (θ₁, ω) = m
      · have hm1 : (θ₁, ω) ∈ {p' : UnifiedSpace H R | M p' = m} := hm
        have hm2 : (θ₂, ω) ∈ {p' : UnifiedSpace H R | M p' = m} := hMeq.symm.trans hm
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, hWeq]
      · have hm1 : (θ₁, ω) ∉ {p' : UnifiedSpace H R | M p' = m} := hm
        have hm2 : (θ₂, ω) ∉ {p' : UnifiedSpace H R | M p' = m} := fun h => hm (hMeq.trans h)
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    have hwm : Measurable fun p : UnifiedSpace H R =>
        ({p' : UnifiedSpace H R | M p' = m}).indicator W p :=
      hW_m.indicator (measurableSet_eq_fun hM_m measurable_const)
    have hfm : Measurable fun p : UnifiedSpace H R => f (eval m (p.1 (c m))) :=
      hf_m.comp ((hval_m m).comp ((measurable_pi_apply (c m)).comp measurable_fst))
    have hindf : IndepFun
        (fun p : UnifiedSpace H R => ({p' : UnifiedSpace H R | M p' = m}).indicator W p)
        (fun p : UnifiedSpace H R => f (eval m (p.1 (c m)))) unifiedMeasure :=
      hind.comp measurable_id (hf_m.comp (hval_m m))
    have hprod_eq : ∫⁻ p : UnifiedSpace H R,
          ({p' : UnifiedSpace H R | M p' = m}).indicator W p * f (eval m (p.1 (c m))) ∂unifiedMeasure
        = (∫⁻ p : UnifiedSpace H R, ({p' : UnifiedSpace H R | M p' = m}).indicator W p ∂unifiedMeasure)
          * (∫⁻ p : UnifiedSpace H R, f (eval m (p.1 (c m))) ∂unifiedMeasure) := by
      have hmap := (indepFun_iff_map_prod_eq_prod_map_map hwm.aemeasurable hfm.aemeasurable).mp hindf
      have h1 := lintegral_map (μ := unifiedMeasure) (measurable_fst.mul measurable_snd) (hwm.prodMk hfm)
      rw [hmap, lintegral_prod _ (measurable_fst.mul measurable_snd).aemeasurable] at h1
      dsimp only [Pi.mul_apply] at h1
      rw [← h1]
      have hpull : ∀ x : ℝ≥0∞,
          ∫⁻ y : ℝ≥0∞, (x, y).1 * (x, y).2
            ∂(unifiedMeasure.map fun p => f (eval m (p.1 (c m))))
          = x * ∫⁻ y : ℝ≥0∞, y ∂(unifiedMeasure.map fun p => f (eval m (p.1 (c m)))) := fun x =>
        lintegral_const_mul x measurable_id
      simp_rw [hpull]
      rw [lintegral_mul_const _ (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id),
        lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hwm,
        lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hfm]
    rw [hprod_eq, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [lintegral_unified_fst (f := fun θ : HyperSpace H R => f (eval m (θ (c m))))
        (hf_m.comp ((hval_m m).comp (measurable_pi_apply (c m))))]
    change ∫⁻ θ : HyperSpace H R, (f ∘ eval m) (θ (c m)) ∂hyperMeasure ≤ C
    rw [← lintegral_map (hf_m.comp (hval_m m)) (measurable_pi_apply (c m)),
      (hasLaw_hyperCoord_fp (c m)).map_eq]
    dsimp only [Function.comp_apply]
    rw [← lintegral_map hf_m (hval_m m), hLaw m]
    exact hC
  calc ∑' m : ℤ, ∫⁻ p, ({p' | M p' = m}).indicator W p * f (eval m (p.1 (c m))) ∂unifiedMeasure
      ≤ ∑' m : ℤ, C * ∫⁻ p, ({p' | M p' = m}).indicator W p ∂unifiedMeasure := tsum_le_tsum hper
    _ = C * ∑' m : ℤ, ∫⁻ p, ({p' | M p' = m}).indicator W p ∂unifiedMeasure := ENNReal.tsum_mul_left
    _ = C * ∫⁻ p, ∑' m : ℤ, ({p' | M p' = m}).indicator W p ∂unifiedMeasure := by
        rw [lintegral_tsum fun m =>
          (hW_m.indicator (measurableSet_eq_fun hM_m measurable_const)).aemeasurable]
    _ = C * ∫⁻ p, W p ∂unifiedMeasure := by
        congr 1; refine lintegral_congr fun p => ?_
        rw [tsum_eq_single (M p)]
        · exact Set.indicator_of_mem (show p ∈ {p' : UnifiedSpace H R | M p' = M p} from rfl) W
        · intro m hm
          exact Set.indicator_of_notMem (show p ∉ {p' : UnifiedSpace H R | M p' = m} from Ne.symm hm) W

/-- Sharpened full-prior 6th moment bound on `devGpErrAt` (`40.8×` smaller than `fpDevGpErrPow6`,
nearly `2×` smaller in RMS). -/
def fpDevGpErrPow6Sharp : ℝ :=
  15 * (1 / 10000 : ℝ) ^ 6 * Real.exp (72 / 25) * fpDevGpVolPow6

theorem fpDevGpErrPow6Sharp_pos : 0 < fpDevGpErrPow6Sharp := by
  unfold fpDevGpErrPow6Sharp; have := fpDevGpVolPow6_pos; positivity

/-- **Sharpened full-prior 6th moment bound on `devGpErrAt dep x (τ p) p`** for ANY random time `τ`
independent of `devReportGP x`, `devModGP x 1`, `devRegimeParam x 2 _`, and `devRegimeParam x 3 _`. -/
theorem unified_devGpErr_pow6_sharp_le (dep : Deployment H R) (x : Option (Fin R))
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_noGP : ∀ θ ω₁ ω₂, (∀ d ≠ .devReportGP x, ω₁ d = ω₂ d) → τ (θ, ω₁) = τ (θ, ω₂))
    (hτ_noMod : ∀ θ₁ θ₂ ω, (∀ c ≠ .devModGP x 1, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noG2 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 2 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω))
    (hτ_noG3 : ∀ m θ₁ θ₂ ω, (∀ c ≠ .devRegimeParam x 3 m, θ₁ c = θ₂ c) → τ (θ₁, ω) = τ (θ₂, ω)) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((devGpErrAt dep x (τ p) p) ^ 6) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpDevGpErrPow6Sharp := by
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
  let V : UnifiedSpace H R → ℝ := fun p =>
    τ p / PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.devModTimeG x 1))
  have hV_m : Measurable V := by
    unfold V PathSample.logNorm
    have : Measurable fun p : UnifiedSpace H R => p.1 (.devModTimeG x 1) :=
      (measurable_pi_apply (HyperCoord.devModTimeG x 1 : HyperCoord H R)).comp measurable_fst
    fun_prop
  let vol : UnifiedSpace H R → ℝ := fun p =>
    sigmoid (-1 / 2 + (1 / 2) * p.1 (.devRegimeParam x 3 (M p)))
  have hm_g3 : Measurable fun p : UnifiedSpace H R => p.1 (.devRegimeParam x 3 (M p)) := by
    have hcur : Measurable fun q : ℤ × HyperSpace H R => q.2 (.devRegimeParam x 3 q.1) :=
      measurable_from_prod_countable_right fun m =>
        measurable_pi_apply (HyperCoord.devRegimeParam x 3 m : HyperCoord H R)
    exact hcur.comp (hM_m.prodMk measurable_fst)
  have hm_g2 : Measurable fun p : UnifiedSpace H R => p.1 (.devRegimeParam x 2 (M p)) := by
    have hcur : Measurable fun q : ℤ × HyperSpace H R => q.2 (.devRegimeParam x 2 q.1) :=
      measurable_from_prod_countable_right fun m =>
        measurable_pi_apply (HyperCoord.devRegimeParam x 2 m : HyperCoord H R)
    exact hcur.comp (hM_m.prodMk measurable_fst)
  have hsig_m : Measurable sigmoid := by
    unfold sigmoid; exact (measurable_const.add (Real.measurable_exp.comp measurable_neg)).inv
  have hvol_m : Measurable vol := hsig_m.comp (measurable_const.add (measurable_const.mul hm_g3))
  have htanh_m : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  let A6 : UnifiedSpace H R → ℝ := fun p =>
    (1 / 10000 : ℝ) ^ 6 * Real.exp ((12 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p)))
      * Real.exp (6 * vol p * Real.tanh (stationaryPath 1 1 (p.1 (.devModGP x 1)) (V p)))
  have hA6_m : Measurable A6 :=
    ((Real.measurable_exp.comp (measurable_const.mul hm_g2)).const_mul _).mul
      (Real.measurable_exp.comp ((measurable_const.mul hvol_m).mul
        (htanh_m.comp ((measurable_stationaryPath_uncurry 1 1).comp
          (((measurable_pi_apply (HyperCoord.devModGP x 1 : HyperCoord H R)).comp
            measurable_fst).prodMk hV_m)))))
  have hpt : ∀ p, ENNReal.ofReal ((devGpErrAt dep x (τ p) p) ^ 6)
      = ENNReal.ofReal (A6 p * (stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)) ^ 6) := fun p => by
    congr 1; unfold devGpErrAt A6 PathSample.devGP
    dsimp only [vol, V, U, M, extractHyper, extractHyperCoord, extractDyn, extractDynCoord, id]
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]
    push_cast
    have h1 : (PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (p.1 (.devRegimeParam x 2 (M p)))) ^ 6
        = (1 / 10000 : ℝ) ^ 6 * Real.exp ((12 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p))) := by
      unfold PathSample.logNorm
      rw [← Real.exp_natCast_mul]
      push_cast
      rw [mul_add, Real.exp_add, show (6 : ℝ) * Real.log (1 / 10000) = Real.log ((1 / 10000 : ℝ) ^ 6) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by norm_num)]
      congr 2; ring
    have h2 : (6 : ℝ) * (sigmoid (-1 / 2 + 1 / 2 * p.1 (.devRegimeParam x 3 (M p)))
          * Real.tanh (stationaryPath 1 1 (p.1 (.devModGP x 1)) (V p)))
        = 6 * sigmoid (-1 / 2 + 1 / 2 * p.1 (.devRegimeParam x 3 (M p)))
          * Real.tanh (stationaryPath 1 1 (p.1 (.devModGP x 1)) (V p)) := by ring
    dsimp only [M, V] at h1 h2; prior_values; rw [h1, h2]
  simp_rw [hpt]
  -- Step 1: integrate `devReportGP x` (`15`)
  have hmGP : Measurable fun p : UnifiedSpace H R => p.2 (.devReportGP x) :=
    (measurable_pi_apply (DynCoord.devReportGP x : DynCoord H R)).comp measurable_snd
  have hindGP : IndepFun (fun p => (A6 p, U p))
      (fun p : UnifiedSpace H R => p.2 (.devReportGP x)) unifiedMeasure :=
    indepFun_unified_dynCoord (.devReportGP x) ⟨fun _ => 0⟩ (hA6_m.prodMk hU_m)
      fun θ ω₁ ω₂ hne' => by
      have hτ_eq := hτ_noGP θ ω₁ ω₂ hne'
      have hM_eq : M (θ, ω₁) = M (θ, ω₂) := by unfold M; rw [hτ_eq]
      have hV_eq : V (θ, ω₁) = V (θ, ω₂) := by unfold V; rw [hτ_eq]
      exact Prod.ext (by dsimp only [A6, vol]; rw [hM_eq, hV_eq]) (by dsimp only [U]; rw [hτ_eq])
  have hmap1 := (indepFun_iff_map_prod_eq_prod_map_map (hA6_m.prodMk hU_m).aemeasurable
    hmGP.aemeasurable).mp hindGP
  rw [(hasLaw_unified_dynCoord (.devReportGP x)).map_eq] at hmap1
  change unifiedMeasure.map (fun p => ((A6 p, U p), p.2 (.devReportGP x)))
    = (unifiedMeasure.map fun p => (A6 p, U p)).prod (stationaryLaw 1 1) at hmap1
  let F1 : (ℝ × ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (q.1.1 * (stationaryPath 1 1 q.2 q.1.2) ^ 6)
  have hF1_m : Measurable F1 :=
    ENNReal.measurable_ofReal.comp ((measurable_fst.comp measurable_fst).mul
      (((measurable_stationaryPath_uncurry 1 1).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).pow_const 6))
  have hstep1 : ∫⁻ p, ENNReal.ofReal (A6 p * (stationaryPath 1 1 (p.2 (.devReportGP x)) (U p)) ^ 6)
        ∂unifiedMeasure
      = ∫⁻ p, ENNReal.ofReal (15 * A6 p) ∂unifiedMeasure := by
    have h1 := lintegral_map (μ := unifiedMeasure) hF1_m ((hA6_m.prodMk hU_m).prodMk hmGP)
    rw [hmap1, lintegral_prod _ hF1_m.aemeasurable] at h1
    change ∫⁻ p, F1 ((A6 p, U p), p.2 (.devReportGP x)) ∂unifiedMeasure = _
    rw [← h1]
    have hae : ∀ᵐ q ∂(unifiedMeasure.map fun p => (A6 p, U p)), 0 ≤ q.1 := by
      rw [ae_map_iff (hA6_m.prodMk hU_m).aemeasurable (measurableSet_le measurable_const measurable_fst)]
      exact Eventually.of_forall fun p => by dsimp only [A6]; positivity
    have h2 : ∫⁻ q : ℝ × ℝ, (∫⁻ y : ℝ≥0 → ℝ, F1 (q, y) ∂(stationaryLaw 1 1))
          ∂(unifiedMeasure.map fun p => (A6 p, U p))
        = ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (15 * q.1) ∂(unifiedMeasure.map fun p => (A6 p, U p)) := by
      refine lintegral_congr_ae (hae.mono fun ⟨a, u⟩ ha => ?_)
      dsimp only [F1]
      have hrew : ∀ y, ENNReal.ofReal (a * (stationaryPath 1 1 y u) ^ 6)
          = ENNReal.ofReal a * ENNReal.ofReal ((stationaryPath 1 1 y u) ^ 6) := fun y =>
        ENNReal.ofReal_mul ha
      simp_rw [hrew]
      rw [lintegral_const_mul' (ENNReal.ofReal a) _ ENNReal.ofReal_ne_top,
        lintegral_pow6_stationaryPath_eq zero_lt_one u, ← ENNReal.ofReal_mul ha]
      congr 1; ring
    rw [h2, lintegral_map (f := fun q : ℝ × ℝ => ENNReal.ofReal (15 * q.1))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst)) (hA6_m.prodMk hU_m)]
  rw [hstep1]
  -- Step 2: integrate `devModGP x 1` (`≤ cosh (6 * vol p)`)
  let B6 : UnifiedSpace H R → ℝ := fun p =>
    15 * (1 / 10000 : ℝ) ^ 6 * Real.exp ((12 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p)))
  have hB6_m : Measurable B6 := (Real.measurable_exp.comp (measurable_const.mul hm_g2)).const_mul _
  have hmMod : Measurable fun p : UnifiedSpace H R => p.1 (.devModGP x 1) :=
    (measurable_pi_apply (HyperCoord.devModGP x 1 : HyperCoord H R)).comp measurable_fst
  have hindMod : IndepFun (fun p => ((B6 p, vol p), V p))
      (fun p : UnifiedSpace H R => p.1 (.devModGP x 1)) unifiedMeasure :=
    indepFun_unified_hyperCoord (.devModGP x 1) ⟨fun _ => 0⟩
      ((hB6_m.prodMk hvol_m).prodMk hV_m) fun θ₁ θ₂ ω hne' => by
      have hτ_eq := hτ_noMod θ₁ θ₂ ω hne'
      have hM_eq : M (θ₁, ω) = M (θ₂, ω) := by
        unfold M PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
        dsimp only
        rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hτ_eq]
      have hV_eq : V (θ₁, ω) = V (θ₂, ω) := by
        unfold V; dsimp only; rw [hτ_eq, hne' (.devModTimeG x 1) (by simp)]
      have hB_eq : B6 (θ₁, ω) = B6 (θ₂, ω) := by
        dsimp only [B6]; rw [hM_eq, hne' (.devRegimeParam x 2 _) (by simp)]
      have hvol_eq : vol (θ₁, ω) = vol (θ₂, ω) := by
        dsimp only [vol]; rw [hM_eq, hne' (.devRegimeParam x 3 _) (by simp)]
      exact Prod.ext (Prod.ext hB_eq hvol_eq) hV_eq
  have hmap2 := (indepFun_iff_map_prod_eq_prod_map_map
    ((hB6_m.prodMk hvol_m).prodMk hV_m).aemeasurable hmMod.aemeasurable).mp hindMod
  rw [(hasLaw_unified_hyperCoord (.devModGP x 1)).map_eq] at hmap2
  change unifiedMeasure.map (fun p => (((B6 p, vol p), V p), p.1 (.devModGP x 1)))
    = (unifiedMeasure.map fun p => ((B6 p, vol p), V p)).prod (stationaryLaw 1 1) at hmap2
  let F2 : ((ℝ × ℝ) × ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (q.1.1.1 * Real.exp (6 * q.1.1.2 * Real.tanh (stationaryPath 1 1 q.2 q.1.2)))
  have hF2_m : Measurable F2 :=
    ENNReal.measurable_ofReal.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).mul
      (Real.measurable_exp.comp ((measurable_const.mul
        (measurable_snd.comp (measurable_fst.comp measurable_fst))).mul
        (htanh_m.comp ((measurable_stationaryPath_uncurry 1 1).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))))
  have hstep2 : ∫⁻ p, ENNReal.ofReal (15 * A6 p) ∂unifiedMeasure
      ≤ ∫⁻ p, ENNReal.ofReal (B6 p) * ENNReal.ofReal (Real.cosh (6 * vol p)) ∂unifiedMeasure := by
    have heq_f2 : ∀ p, ENNReal.ofReal (15 * A6 p) = F2 (((B6 p, vol p), V p), p.1 (.devModGP x 1)) :=
      fun p => by dsimp only [F2, A6, B6]; congr 1; ring
    simp_rw [heq_f2]
    have h1 := lintegral_map (μ := unifiedMeasure) hF2_m (((hB6_m.prodMk hvol_m).prodMk hV_m).prodMk hmMod)
    rw [hmap2, lintegral_prod _ hF2_m.aemeasurable] at h1
    rw [← h1]
    have hS_m : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 ≤ q.1.1 ∧ 0 ≤ q.1.2} :=
      (measurableSet_le measurable_const (measurable_fst.comp measurable_fst)).inter
        (measurableSet_le measurable_const (measurable_snd.comp measurable_fst))
    have hae : ∀ᵐ q ∂(unifiedMeasure.map fun p => ((B6 p, vol p), V p)), 0 ≤ q.1.1 ∧ 0 ≤ q.1.2 := by
      rw [ae_map_iff ((hB6_m.prodMk hvol_m).prodMk hV_m).aemeasurable hS_m]
      exact Eventually.of_forall fun p => ⟨by dsimp only [B6]; positivity, (sigmoid_pos _).le⟩
    have h2 : ∫⁻ q : (ℝ × ℝ) × ℝ, (∫⁻ y : ℝ≥0 → ℝ, F2 (q, y) ∂(stationaryLaw 1 1))
          ∂(unifiedMeasure.map fun p => ((B6 p, vol p), V p))
        ≤ ∫⁻ q : (ℝ × ℝ) × ℝ, ENNReal.ofReal q.1.1 * ENNReal.ofReal (Real.cosh (6 * q.1.2))
          ∂(unifiedMeasure.map fun p => ((B6 p, vol p), V p)) := by
      refine lintegral_mono_ae (hae.mono fun ⟨⟨b, v⟩, t⟩ ⟨hb, hv⟩ => ?_)
      dsimp only [F2]
      have hrew : ∀ y, ENNReal.ofReal (b * Real.exp (6 * v * Real.tanh (stationaryPath 1 1 y t)))
          = ENNReal.ofReal b
            * ENNReal.ofReal (Real.exp (6 * v * Real.tanh (stationaryPath 1 1 y t))) := fun y =>
        ENNReal.ofReal_mul hb
      simp_rw [hrew]
      have hm_sp : Measurable fun y : ℝ≥0 → ℝ => stationaryPath 1 1 y t :=
        (measurable_stationaryPath_uncurry 1 1).comp (measurable_id.prodMk measurable_const)
      have hm_exp : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (6 * v * Real.tanh z)) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul htanh_m))
      have hG := (isGaussianProcess_stationaryPath (1 : ℝ) zero_lt_one).hasGaussianLaw_eval t
      have hL2 := hG.memLp_two
      have hmean := integral_stationaryPath (1 : ℝ) zero_lt_one t
      have hvar : variance (fun y => stationaryPath 1 1 y t) (stationaryLaw 1 1) = 1 := by
        have h2 := covariance_stationaryPath (1 : ℝ) zero_lt_one t t
        rw [covariance_self hL2.aemeasurable] at h2; simpa using h2
      have hlaw : (stationaryLaw 1 1).map (fun y => stationaryPath 1 1 y t) = gaussianReal 0 1 := by
        rw [hG.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_one]
      rw [lintegral_const_mul' (ENNReal.ofReal b) _ ENNReal.ofReal_ne_top,
        ← lintegral_map hm_exp hm_sp, hlaw]
      exact mul_le_mul_of_nonneg_left (lintegral_exp_mul_tanh_gaussian_le (by positivity)) zero_le
    refine h2.trans_eq ?_
    rw [lintegral_map (f := fun q : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal q.1.1 * ENNReal.ofReal (Real.cosh (6 * q.1.2)))
        ((ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp (Real.continuous_cosh.measurable.comp
            (measurable_const.mul (measurable_snd.comp measurable_fst)))))
        ((hB6_m.prodMk hvol_m).prodMk hV_m)]
  refine hstep2.trans ?_
  -- Step 3: integrate `devRegimeParam x 3 (M p)` (`≤ fpDevGpVolPow6`)
  have hstep3 := lintegral_unified_regime_apply_le (c := fun m => .devRegimeParam x 3 m)
    (fun _ y => y) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    (W := fun p => ENNReal.ofReal (B6 p)) (M := M)
    (ENNReal.measurable_ofReal.comp hB6_m) hM_m
    (fun m θ₁ θ₂ ω hne' => by
      have hτ_eq := hτ_noG3 m θ₁ θ₂ ω hne'
      have hM_eq : M (θ₁, ω) = M (θ₂, ω) := by
        unfold M PathSample.hostRegime PathSample.hostSwRate extractHyper extractHyperCoord
        dsimp only
        rw [hne' (.swHostCells h) (by simp), hne' (.swHostRateG h) (by simp), hτ_eq]
      have hB_eq : B6 (θ₁, ω) = B6 (θ₂, ω) := by
        dsimp only [B6]; rw [hM_eq, hne' (.devRegimeParam x 2 _) (by simp)]
      exact Prod.ext (by rw [hB_eq]) hM_eq)
    (f := fun z : ℝ => ENNReal.ofReal (Real.cosh (6 * sigmoid (-1 / 2 + (1 / 2) * z))))
    (ENNReal.measurable_ofReal.comp (Real.continuous_cosh.measurable.comp
      (measurable_const.mul (hsig_m.comp (measurable_const.add (measurable_const.mul measurable_id))))))
    lintegral_cosh_six_sigmoid_le
  refine hstep3.trans ?_
  -- Step 4: integrate `devRegimeParam x 2 (M p)` (`exp (72/25)`)
  have hstep4 : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (B6 p) ∂unifiedMeasure
      = ENNReal.ofReal (15 * (1 / 10000 : ℝ) ^ 6 * Real.exp (72 / 25)) := by
    have hsep : ∀ p, ENNReal.ofReal (B6 p)
        = ENNReal.ofReal (15 * (1 / 10000 : ℝ) ^ 6)
          * ENNReal.ofReal (Real.exp ((12 / 5 : ℝ) * p.1 (.devRegimeParam x 2 (M p)))) := fun p => by
      dsimp only [B6]; rw [← ENNReal.ofReal_mul (by positivity)]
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
    congr 2; norm_num
  rw [hstep4, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  rfl

end GaussianTanhCoshAndGpSharp

/-! ## Section 2: Weighted Random-Time `switchedCox` Bounds & Layer-Cake `min B Z ^ 2` -/

section WeightedSwitchedCoxRandomTime

private theorem regime_len_nonneg_sh {sw : Time → ℝ} {lamSw : ℝ} {a b : Time} (hab : a ≤ b) (m : ℤ) :
    0 ≤ ∫ u in a..b, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0 :=
  intervalIntegral.integral_nonneg hab fun _ _ => by split_ifs <;> norm_num

private theorem regime_len_sum_eq_sh {sw : Time → ℝ} (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {a b : Time} (hab : a ≤ b) :
    (∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
      ∫ u in a..b, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) = b - a := by
  set S := Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b)
  have hint : ∀ m ∈ S, IntervalIntegrable
      (fun u => if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) volume a b := fun m _ =>
    intervalIntegrable_regimeRate hswm hlam (phaseRate := fun _ _ => (1 : ℝ)) m
      continuous_const (fun _ => zero_le_one) (M := 1) (fun _ => le_rfl) a b
  rw [← intervalIntegral.integral_finsetSum hint]
  have hcongr : ∀ u ∈ Set.uIcc a b,
      (∑ m ∈ S, if regimeIdx sw lamSw u = m then (1 : ℝ) else 0) = 1 := fun u hu => by
    rw [Set.uIcc_of_le hab] at hu
    have hmem : regimeIdx sw lamSw u ∈ S :=
      Finset.mem_Icc.mpr ⟨regimeIdx_mono hswm hlam hu.1, regimeIdx_mono hswm hlam hu.2⟩
    rw [Finset.sum_ite_eq S (regimeIdx sw lamSw u), ite_eq_left hmem]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Integrate a tail of the form L + C / x against 2x up to the clipping level. -/
theorem lintegral_min_sq_of_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {Wp : Ω → ℝ≥0∞} {Z : Ω → ℝ} (hWp_m : Measurable Wp) (hZ_m : Measurable Z)
    (hZ_nn : ∀ ω, 0 ≤ Z ω) {B L C : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hC : 0 ≤ C)
    {M_out : ℝ≥0∞}
    (htail : ∀ x : ℝ, 0 < x → x ≤ B →
      ∫⁻ ω, Wp ω * ({ω' : Ω | x < Z ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
        ≤ ENNReal.ofReal (L + C / x) * M_out) :
    ∫⁻ ω, Wp ω * ENNReal.ofReal (min B (Z ω) ^ 2) ∂μ
      ≤ ENNReal.ofReal (B ^ 2 * L + 2 * B * C) * M_out := by
  have hlayer : ∀ ω : Ω, ENNReal.ofReal (min B (Z ω) ^ 2)
      = ∫⁻ x in Set.Ioc (0 : ℝ) B,
          ENNReal.ofReal (2 * x) * ({ω' : Ω | x < Z ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂volume := by
    intro ω
    set m := min B (Z ω)
    have hm_nn : 0 ≤ m := le_min hB (hZ_nn ω)
    have hm_le : m ≤ B := min_le_left _ _
    have hae : (fun x : ℝ => ENNReal.ofReal (2 * x)
          * ({ω' : Ω | x < Z ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω)
        =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) B)]
          (Set.Ioo (0 : ℝ) m).indicator (fun y => ENNReal.ofReal (2 * y)) := by
      have hnull : volume.restrict (Set.Ioc (0 : ℝ) B) {m} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton m)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      have hne_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) B)), x ≠ m := by
        rw [ae_iff]
        have hseq : {x : ℝ | ¬ x ≠ m} = {m} := by ext x; simp
        rw [hseq]; exact hnull
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_ae] with x hx hne
      by_cases hlt : x < Z ω
      · have hxm : x < m := lt_of_le_of_ne (le_min hx.2 hlt.le) hne
        rw [Set.indicator_of_mem hlt, mul_one, Set.indicator_of_mem (show x ∈ Set.Ioo 0 m from ⟨hx.1, hxm⟩)]
      · rw [Set.indicator_of_notMem hlt, mul_zero,
          Set.indicator_of_notMem fun h : x ∈ Set.Ioo 0 m => hlt (lt_of_lt_of_le h.2 (min_le_right _ _))]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (fun x (hx : x ∈ Set.Ioo 0 m) =>
        show x ∈ Set.Ioc 0 B from ⟨hx.1, hx.2.le.trans hm_le⟩),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint : IntegrableOn (fun y : ℝ => 2 * y) (Set.Ioc 0 m) volume :=
      (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => by
          have : 0 < y := hy.1; dsimp only [Pi.zero_apply]; linarith)),
      ← intervalIntegral.integral_of_le hm_nn]
    congr 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => y ^ 2)
      (f' := fun y : ℝ => 2 * y) (a := 0) (b := m)
      (fun y _ => by simpa using hasDerivAt_pow 2 y)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 m)
    linarith [hftc]
  have hprod_m : Measurable fun q : Ω × ℝ =>
      Wp q.1 * (ENNReal.ofReal (2 * q.2)
        * ({ω' : Ω | q.2 < Z ω'}).indicator (fun _ => (1 : ℝ≥0∞)) q.1) := by
    have hset : MeasurableSet {q : Ω × ℝ | q.2 < Z q.1} :=
      measurableSet_lt measurable_snd (hZ_m.comp measurable_fst)
    have hrew : ∀ q : Ω × ℝ,
        ({ω' : Ω | q.2 < Z ω'}).indicator (fun _ => (1 : ℝ≥0∞)) q.1
          = ({q' : Ω × ℝ | q'.2 < Z q'.1}).indicator (fun _ => (1 : ℝ≥0∞)) q := fun ⟨ω, x⟩ => by
      by_cases h : x < Z ω
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp_rw [hrew]
    exact (hWp_m.comp measurable_fst).mul
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)).mul
        (measurable_const.indicator hset))
  have hrew_l' : ∀ ω, Wp ω * ENNReal.ofReal (min B (Z ω) ^ 2)
      = ∫⁻ x in Set.Ioc (0 : ℝ) B,
          Wp ω * (ENNReal.ofReal (2 * x)
            * ({ω' : Ω | x < Z ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂volume := fun ω => by
    rw [hlayer ω]
    have hmx : Measurable fun x : ℝ =>
        ENNReal.ofReal (2 * x) * ({ω' : Ω | x < Z ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      have hset : MeasurableSet {x : ℝ | x < Z ω} := measurableSet_lt measurable_id measurable_const
      have heq : ∀ x : ℝ,
          ({ω' : Ω | x < Z ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω
            = ({x' : ℝ | x' < Z ω}).indicator (fun _ => (1 : ℝ≥0∞)) x := fun x => by
        by_cases h : x < Z ω
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      simp_rw [heq]
      exact (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)).mul
        (measurable_const.indicator hset)
    exact (lintegral_const_mul (Wp ω) hmx).symm
  simp_rw [hrew_l']
  rw [lintegral_lintegral_swap hprod_m.aemeasurable]
  have hinner : ∀ x ∈ Set.Ioc (0 : ℝ) B,
      (∫⁻ ω, Wp ω * (ENNReal.ofReal (2 * x)
          * ({ω' : Ω | x < Z ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂μ)
        ≤ ENNReal.ofReal (2 * x * L + 2 * C) * M_out := fun x hx => by
    have hpull : ∀ ω, Wp ω * (ENNReal.ofReal (2 * x)
          * ({ω' : Ω | x < Z ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω)
        = ENNReal.ofReal (2 * x)
          * (Wp ω * ({ω' : Ω | x < Z ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω) := fun ω => by ring
    simp_rw [hpull]
    rw [lintegral_const_mul' (ENNReal.ofReal (2 * x)) _ ENNReal.ofReal_ne_top]
    have ht := htail x hx.1 hx.2
    refine (mul_le_mul_of_nonneg_left ht zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith [hx.1])]
    congr 2; field_simp [hx.1.ne']
  refine (setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hinner)).trans ?_
  have hm_lin : Measurable fun x : ℝ => ENNReal.ofReal (2 * x * L + 2 * C) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.mul measurable_id).mul measurable_const).add measurable_const)
  rw [lintegral_mul_const M_out hm_lin]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have hint : IntegrableOn (fun x : ℝ => 2 * x * L + 2 * C) (Set.Ioc 0 B) volume :=
    ((continuous_const.mul continuous_id).mul continuous_const |>.add continuous_const
      ).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => by
        have := hx.1; positivity)),
    ← intervalIntegral.integral_of_le hB]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x ^ 2 * L + 2 * C * x)
    (f' := fun x : ℝ => 2 * x * L + 2 * C) (a := 0) (b := B)
    (fun x _ => by
      have h1 := ((hasDerivAt_pow 2 x).mul_const L).add ((hasDerivAt_id x).const_mul (2 * C))
      convert h1 using 1
      · ext y; simp
      · simp)
    (((continuous_const.mul continuous_id).mul continuous_const |>.add continuous_const).intervalIntegrable 0 B)
  linarith [hftc]

open Unisono.Solutions.Adaptive.UnifiedBoundKernel (backlogFactor)
open Unisono.Solutions.Adaptive.Unified (shellSlack shellSlack_pos)

theorem backlogFactor_real (ρ : ℝ) : backlogFactor ρ = 4 * (1 + ρ) / (1 - ρ)^2 := by
  have four : (sQ 4 1 : ℝ) = 4 := by change ((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 4; norm_num
  unfold backlogFactor
  rw [four, sq]
  rfl

theorem backlogFactor_pos {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) : 0 < backlogFactor ρ := by
  rw [backlogFactor_real]
  exact div_pos (mul_pos (by norm_num) (add_pos zero_lt_one hρ.1)) (pow_pos (sub_pos.mpr hρ.2) 2)

private theorem backlogFactor_eq {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    backlogFactor ρ = 2 * ((1 + shellSlack ρ) / (shellSlack ρ)^2) := by
  rw [backlogFactor_real]
  unfold shellSlack
  field_simp [(sub_pos.mpr hρ.2).ne', (add_pos zero_lt_one hρ.1).ne']
  ring

/-- Backlog at a random time. The outer weight and evaluation time are
independent of the episode marks. The inner weight may depend on those marks. -/
theorem switchedCox_unified_weighted_backlog_gt_le
    (P_h : HyperCoord H R → Prop) [DecidablePred P_h]
    (P_d : DynCoord H R → Prop) [DecidablePred P_d]
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    (hsw_0 : ∀ θ, sw θ 0 = 0) (hsw_mono : ∀ θ, Monotone (sw θ))
    (hlam_nn : ∀ θ, 0 ≤ lamSw θ)
    (hsw_indep : ∀ u₁ u₂ v,
      sw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₁, v))
        = sw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₂, v)))
    (hlam_indep : ∀ u₁ u₂ v,
      lamSw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₁, v))
        = lamSw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₂, v)))
    {rate₁ rate₂ : HyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : HyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ m, Continuous (rate₁ θ m)) (hcont₂ : ∀ θ m, Continuous (rate₂ θ m))
    (hnn₁ : ∀ θ m u, 0 ≤ rate₁ θ m u) (hnn₂ : ∀ θ m u, 0 ≤ rate₂ θ m u)
    (hbdd₁ : ∀ θ m u, rate₁ θ m u ≤ M₁ θ m) (hbdd₂ : ∀ θ m u, rate₂ θ m u ≤ M₂ θ m)
    (hm₁ : ∀ θ m, 0 ≤ mean₁ θ m) (hm₂ : ∀ θ m, 0 ≤ mean₂ θ m)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hload : ∀ θ m u, mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u ≤ ρ)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell_ind : ∀ v_d,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
      iIndepFun (fun (k : Fin 2 × ℤ) u_d =>
        let ω := (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d, v_d)
        if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μ_d)
    (hcell_law₁ : ∀ v_d m,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
      HasLaw (fun u_d => cell₁ ((splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm
        (u_d, v_d)) m) (cellsLaw 1 unitExp) μ_d)
    (hcell_law₂ : ∀ v_d m,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
      HasLaw (fun u_d => cell₂ ((splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm
        (u_d, v_d)) m) (cellsLaw 1 unitExp) μ_d)
    {W_out : UnifiedSpace H R → ℝ≥0∞} (hWo_m : Measurable W_out)
    (hWo_indep : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
             (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = W_out ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
                 (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    {W_in : HyperSpace H R → ℝ} (hWi_nn : ∀ θ, 0 ≤ W_in θ) (hWi_m : Measurable W_in)
    {L_cap V_cap : HyperSpace H R → ℤ → ℝ} {E_load C_var : ℝ}
    (hL_nn : ∀ θ m, 0 ≤ L_cap θ m) (hV_nn : ∀ θ m, 0 ≤ V_cap θ m)
    (hEl : 0 ≤ E_load) (hCv : 0 ≤ C_var)
    (hL_le : ∀ θ m u, W_in θ * (mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u) ≤ L_cap θ m)
    (hV_le : ∀ θ m u,
      W_in θ * (2 * (mean₁ θ m ^ 2 * rate₁ θ m u + mean₂ θ m ^ 2 * rate₂ θ m u)) ≤ V_cap θ m)
    (hL_only : ∀ m u v₁ v₂,
      L_cap ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₁)) m
        = L_cap ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₂)) m)
    (hV_only : ∀ m u v₁ v₂,
      V_cap ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₁)) m
        = V_cap ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₂)) m)
    (hL_m : ∀ m, Measurable fun θ => L_cap θ m) (hV_m : ∀ m, Measurable fun θ => V_cap θ m)
    (hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal E_load)
    (hV_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (V_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal (2 * C_var))
    {τ : UnifiedSpace H R → Time}
    (hτ_indep : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
         (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
             (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    {x : ℝ} (hx : 0 < x)
    (hmeas_ev : MeasurableSet {p : UnifiedSpace H R |
      x < backlog (switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1)
        (mean₂ p.1) (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)))
        (τ p)}) :
    let X : UnifiedSpace H R → Time → ℝ := fun p =>
      switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
    ∫⁻ p : UnifiedSpace H R,
        W_out p * ENNReal.ofReal (W_in p.1)
          * ({p' : UnifiedSpace H R | x < backlog (X p') (τ p')}).indicator (fun _ => 1) p
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (E_load + backlogFactor ρ * C_var / x)
        * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
  intro X
  let d := shellSlack ρ
  let r := 1 + d
  have hd : 0 < d := shellSlack_pos hρ
  have hr : 0 < r := add_pos zero_lt_one hd
  let eh := splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)
  let ed := splitPiEquiv P_d (fun c : DynCoord H R => c.Val)
  let μh₁ := Measure.infinitePi fun c : {c : HyperCoord H R // P_h c} => hyperCoordLaw c.1
  let μh₂ := Measure.infinitePi fun c : {c : HyperCoord H R // ¬ P_h c} => hyperCoordLaw c.1
  let μd₁ := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
  let μd₂ := Measure.infinitePi fun c : {c : DynCoord H R // ¬ P_d c} => dynCoordLaw c.1
  have : IsProbabilityMeasure μh₁ := inferInstance
  have : IsProbabilityMeasure μh₂ := inferInstance
  have : IsProbabilityMeasure μd₁ := inferInstance
  have : IsProbabilityMeasure μd₂ := inferInstance
  have hmph : MeasurePreserving eh.symm (μh₁.prod μh₂) hyperMeasure :=
    (measurePreserving_splitPiEquiv P_h (hyperCoordLaw (H := H) (R := R))).symm
  have hmpd : MeasurePreserving ed.symm (μd₁.prod μd₂) dynMeasure :=
    (measurePreserving_splitPiEquiv P_d (dynCoordLaw (H := H) (R := R))).symm
  have hmp_prod : MeasurePreserving (Prod.map eh.symm ed.symm)
      ((μh₁.prod μh₂).prod (μd₁.prod μd₂)) unifiedMeasure := hmph.prod hmpd
  have hne_h₁ : Nonempty ((c : {c : HyperCoord H R // P_h c}) → c.1.Val) :=
    ⟨fun c => (eh (fun k => Classical.choice (by
      have : IsProbabilityMeasure (hyperCoordLaw k) := inferInstance
      exact Measure.nonempty_of_neZero (hyperCoordLaw k)))).1 c⟩
  have hne_d₁ : Nonempty ((c : {c : DynCoord H R // P_d c}) → c.1.Val) :=
    ⟨fun c => (ed (fun k => Classical.choice (by
      have : IsProbabilityMeasure (dynCoordLaw k) := inferInstance
      exact Measure.nonempty_of_neZero (dynCoordLaw k)))).1 c⟩
  obtain ⟨u0_h⟩ := hne_h₁
  obtain ⟨u0_d⟩ := hne_d₁
  have hL_slice : ∀ v_h m,
      ∫⁻ u_h, ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) ∂μh₁ ≤ ENNReal.ofReal E_load := fun v_h m => by
    have hm_comp : Measurable fun q => ENNReal.ofReal (L_cap (eh.symm q) m) :=
      (ENNReal.measurable_ofReal.comp (hL_m m)).comp hmph.measurable
    have hprod := hmph.lintegral_comp_emb eh.symm.measurableEmbedding (fun θ => ENNReal.ofReal (L_cap θ m))
    have hconst : ∀ v_h', (∫⁻ u_h, ENNReal.ofReal (L_cap (eh.symm (u_h, v_h')) m) ∂μh₁)
        = ∫⁻ u_h, ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) ∂μh₁ := fun v_h' =>
      lintegral_congr fun u_h => by rw [hL_only m u_h v_h' v_h]
    have hswap : ∫⁻ u_h, ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) ∂μh₁
        = ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure := by
      rw [← hprod, lintegral_prod_symm _ hm_comp.aemeasurable]
      simp_rw [hconst]; rw [lintegral_const, measure_univ, mul_one]
    rw [hswap]; exact hL_int m
  have hV_slice : ∀ v_h m,
      ∫⁻ u_h, ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) ∂μh₁ ≤ ENNReal.ofReal (2 * C_var) := fun v_h m => by
    have hm_comp : Measurable fun q => ENNReal.ofReal (V_cap (eh.symm q) m) :=
      (ENNReal.measurable_ofReal.comp (hV_m m)).comp hmph.measurable
    have hprod := hmph.lintegral_comp_emb eh.symm.measurableEmbedding (fun θ => ENNReal.ofReal (V_cap θ m))
    have hconst : ∀ v_h', (∫⁻ u_h, ENNReal.ofReal (V_cap (eh.symm (u_h, v_h')) m) ∂μh₁)
        = ∫⁻ u_h, ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) ∂μh₁ := fun v_h' =>
      lintegral_congr fun u_h => by rw [hV_only m u_h v_h' v_h]
    have hswap : ∫⁻ u_h, ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) ∂μh₁
        = ∫⁻ θ, ENNReal.ofReal (V_cap θ m) ∂hyperMeasure := by
      rw [← hprod, lintegral_prod_symm _ hm_comp.aemeasurable]
      simp_rw [hconst]; rw [lintegral_const, measure_univ, mul_one]
    rw [hswap]; exact hV_int m
  set E := {p : UnifiedSpace H R | x < backlog (X p) (τ p)}
  let g : UnifiedSpace H R → ℝ≥0∞ := fun p =>
    W_out p * ENNReal.ofReal (W_in p.1) * E.indicator (fun _ => 1) p
  have hg_m : Measurable g :=
    (hWo_m.mul (ENNReal.measurable_ofReal.comp (hWi_m.comp measurable_fst))).mul
      (measurable_const.indicator hmeas_ev)
  have hcomp_g := hmp_prod.lintegral_comp_emb
    (eh.symm.measurableEmbedding.prodMap ed.symm.measurableEmbedding) g
  have hcomp_wo := hmp_prod.lintegral_comp_emb
    (eh.symm.measurableEmbedding.prodMap ed.symm.measurableEmbedding) W_out
  rw [← hcomp_g, ← hcomp_wo]
  dsimp only [Prod.map]
  have hgm_p : AEMeasurable (fun q => g (eh.symm q.1, ed.symm q.2)) ((μh₁.prod μh₂).prod (μd₁.prod μd₂)) :=
    (hg_m.comp hmp_prod.measurable).aemeasurable
  have hwom_p : AEMeasurable (fun q => W_out (eh.symm q.1, ed.symm q.2))
      ((μh₁.prod μh₂).prod (μd₁.prod μd₂)) :=
    (hWo_m.comp hmp_prod.measurable).aemeasurable
  rw [lintegral_prod _ hgm_p]
  -- Disintegrate both LHS and RHS over `(v_h, v_d)`
  have hm_outer : Measurable fun qh => ∫⁻ qd, g (eh.symm qh, ed.symm qd) ∂(μd₁.prod μd₂) :=
    (hg_m.comp hmp_prod.measurable).lintegral_prod_right'
  rw [lintegral_prod_symm _ hm_outer.aemeasurable]
  have hwo_outer : Measurable fun qh => ∫⁻ qd, W_out (eh.symm qh, ed.symm qd) ∂(μd₁.prod μd₂) :=
    (hWo_m.comp hmp_prod.measurable).lintegral_prod_right'
  rw [lintegral_prod _ hwom_p, lintegral_prod_symm _ hwo_outer.aemeasurable]
  have hrhs_eq : ∫⁻ v_h, ∫⁻ u_h, ∫⁻ qd, W_out (eh.symm (u_h, v_h), ed.symm qd) ∂(μd₁.prod μd₂) ∂μh₁ ∂μh₂
      = ∫⁻ v_h, ∫⁻ v_d, W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d)) ∂μd₂ ∂μh₂ := by
    refine lintegral_congr fun v_h => ?_
    have hinner : ∀ u_h, ∫⁻ qd, W_out (eh.symm (u_h, v_h), ed.symm qd) ∂(μd₁.prod μd₂)
        = ∫⁻ v_d, W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d)) ∂μd₂ := fun u_h => by
      have hm_qd : Measurable fun qd => W_out (eh.symm (u_h, v_h), ed.symm qd) :=
        hWo_m.comp (measurable_const.prodMk hmpd.measurable)
      rw [lintegral_prod_symm _ hm_qd.aemeasurable]
      refine lintegral_congr fun v_d => ?_
      have hc : ∀ u_d, W_out (eh.symm (u_h, v_h), ed.symm (u_d, v_d))
          = W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d)) := fun u_d => hWo_indep u_h u0_h v_h u_d u0_d v_d
      simp_rw [hc]; rw [lintegral_const, measure_univ, mul_one]
    simp_rw [hinner]; rw [lintegral_const, measure_univ, mul_one]
  rw [hrhs_eq]
  have hm_wo_vv : Measurable fun v_h => ∫⁻ v_d, W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d)) ∂μd₂ :=
    (hWo_m.comp ((hmph.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      (hmpd.measurable.comp (measurable_const.prodMk measurable_snd)))).lintegral_prod_right'
  rw [← lintegral_const_mul' (ENNReal.ofReal (E_load + backlogFactor ρ * C_var / x)) _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v_h => ?_
  -- Swap `∫⁻ qd` to `∫⁻ v_d, ∫⁻ u_d` and then swap `u_h` with `v_d`
  have hqd_eq : ∀ u_h, ∫⁻ qd, g (eh.symm (u_h, v_h), ed.symm qd) ∂(μd₁.prod μd₂)
      = ∫⁻ v_d, W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d))
          * (ENNReal.ofReal (W_in (eh.symm (u_h, v_h)))
            * μd₁ {u_d | (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∈ E}) ∂μd₂ := fun u_h => by
    have hm_qd : Measurable fun qd => g (eh.symm (u_h, v_h), ed.symm qd) :=
      hg_m.comp (measurable_const.prodMk hmpd.measurable)
    rw [lintegral_prod_symm _ hm_qd.aemeasurable]
    refine lintegral_congr fun v_d => ?_
    have hms_u : MeasurableSet {u_d | (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∈ E} :=
      (measurable_const.prodMk (hmpd.measurable.comp (measurable_id.prodMk measurable_const))) hmeas_ev
    have hrew_u : ∀ u_d, g (eh.symm (u_h, v_h), ed.symm (u_d, v_d))
        = (W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d)) * ENNReal.ofReal (W_in (eh.symm (u_h, v_h))))
          * ({u_d' | (eh.symm (u_h, v_h), ed.symm (u_d', v_d)) ∈ E}).indicator (fun _ => 1) u_d := fun u_d => by
      dsimp only [g]; rw [hWo_indep u_h u0_h v_h u_d u0_d v_d]
      by_cases hmem : (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∈ E
      · have hmem' : u_d ∈ {u_d' | (eh.symm (u_h, v_h), ed.symm (u_d', v_d)) ∈ E} := hmem
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      · have hmem' : u_d ∉ {u_d' | (eh.symm (u_h, v_h), ed.symm (u_d', v_d)) ∈ E} := hmem
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    simp_rw [hrew_u]
    rw [lintegral_const_mul _ (measurable_const.indicator hms_u),
      lintegral_indicator_const hms_u, one_mul, mul_assoc]
  simp_rw [hqd_eq]
  have hm_uv : Measurable fun q : ((c : {c : HyperCoord H R // P_h c}) → c.1.Val) ×
        ((c : {c : DynCoord H R // ¬ P_d c}) → c.1.Val) =>
      W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, q.2))
        * (ENNReal.ofReal (W_in (eh.symm (q.1, v_h)))
          * μd₁ {u_d | (eh.symm (q.1, v_h), ed.symm (u_d, q.2)) ∈ E}) := by
    let f : (((c : {c : HyperCoord H R // P_h c}) → c.1.Val) ×
        ((c : {c : DynCoord H R // ¬ P_d c}) → c.1.Val)) ×
        ((c : {c : DynCoord H R // P_d c}) → c.1.Val) → UnifiedSpace H R :=
      fun r => (eh.symm (r.1.1, v_h), ed.symm (r.2, r.1.2))
    have hf : Measurable f :=
      (hmph.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)).prodMk
        (hmpd.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (hWo_m.comp (measurable_const.prodMk
        (hmpd.measurable.comp (measurable_const.prodMk measurable_snd)))).mul
      ((ENNReal.measurable_ofReal.comp
        (hWi_m.comp (hmph.measurable.comp (measurable_fst.prodMk measurable_const)))).mul
        (measurable_measure_prodMk_left (hf hmeas_ev)))
  rw [lintegral_lintegral_swap hm_uv.aemeasurable,
    ← lintegral_const_mul' (ENNReal.ofReal (E_load + backlogFactor ρ * C_var / x)) _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v_d => ?_
  -- Pull constant `W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d))` outside `∫⁻ u_h`!
  have hm_in : Measurable fun u_h => ENNReal.ofReal (W_in (eh.symm (u_h, v_h)))
      * μd₁ {u_d | (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∈ E} := by
    let f : ((c : {c : HyperCoord H R // P_h c}) → c.1.Val) ×
        ((c : {c : DynCoord H R // P_d c}) → c.1.Val) → UnifiedSpace H R :=
      fun r => (eh.symm (r.1, v_h), ed.symm (r.2, v_d))
    have hf : Measurable f :=
      (hmph.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk
        (hmpd.measurable.comp (measurable_snd.prodMk measurable_const))
    exact (ENNReal.measurable_ofReal.comp
        (hWi_m.comp (hmph.measurable.comp (measurable_id.prodMk measurable_const)))).mul
      (measurable_measure_prodMk_left (hf hmeas_ev))
  rw [lintegral_const_mul _ hm_in, mul_comm (ENNReal.ofReal (E_load + backlogFactor ρ * C_var / x))]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  -- Now `(v_h, v_d)` are FIXED! Apply `switchedCox_backlog_gt_geometric_le` multiplied by `W_in`!
  set θ₀ := eh.symm (u0_h, v_h)
  set sw₀ := sw θ₀
  set lam₀ := lamSw θ₀
  set t₀ := τ (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d))
  have hsw_eq : ∀ u_h, sw (eh.symm (u_h, v_h)) = sw₀ := fun u_h => hsw_indep u_h u0_h v_h
  have hlam_eq : ∀ u_h, lamSw (eh.symm (u_h, v_h)) = lam₀ := fun u_h => hlam_indep u_h u0_h v_h
  have ht_eq : ∀ u_h u_d, τ (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) = t₀ := fun u_h u_d =>
    hτ_indep u_h u0_h v_h u_d u0_d v_d
  have hshell_u : ∀ u_h,
      ENNReal.ofReal (W_in (eh.symm (u_h, v_h)))
          * μd₁ {u_d | (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∈ E}
        ≤ ENNReal.ofReal ((∑ m ∈ Finset.Icc (regimeIdx sw₀ lam₀ (t₀ - x))
              (regimeIdx sw₀ lam₀ t₀),
            L_cap (eh.symm (u_h, v_h)) m *
              (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / x)
          + ∑' k : ℕ, ENNReal.ofReal ((∑ m ∈ Finset.Icc
                (regimeIdx sw₀ lam₀ (t₀ - r ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
              V_cap (eh.symm (u_h, v_h)) m *
                (∫ u in (t₀ - r ^ (k + 1) * x)..t₀,
                  if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0))
            / ((d * r^k + 1) * x) ^ 2) := fun u_h => by
    set θ := eh.symm (u_h, v_h)
    have hset : {u_d | (θ, ed.symm (u_d, v_d)) ∈ E}
        = {u_d | x < backlog (switchedCox sw₀ lam₀ (rate₁ θ) (rate₂ θ) (mean₁ θ) (mean₂ θ)
            (fun m => pausedPath (cell₁ (ed.symm (u_d, v_d)) m))
            (fun m => pausedPath (cell₂ (ed.symm (u_d, v_d)) m))) t₀} := by
      ext u_d; simp only [E, Set.mem_ofPred_eq, X]
      dsimp only [θ]; rw [hsw_eq u_h, hlam_eq u_h, ht_eq u_h u_d]
    rw [hset]
    have hdb := switchedCox_backlog_gt_geometric_le (hsw_0 θ₀) (hsw_mono θ₀) (hlam_nn θ₀)
      (hcont₁ θ) (hcont₂ θ) (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ) (hm₁ θ) (hm₂ θ)
      (hcell_ind v_d) (hcell_law₁ v_d) (hcell_law₂ v_d) hρ (hload θ) (t := t₀) hx
    have hmul := mul_le_mul_of_nonneg_left hdb zero_le (a := ENNReal.ofReal (W_in θ))
    rw [mul_add, ENNReal.tsum_mul_left.symm] at hmul
    refine hmul.trans (add_le_add ?_ (tsum_le_tsum fun k => ?_))
    · rw [← ENNReal.ofReal_mul (hWi_nn θ)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc', Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ?_) hx.le
      have hlen_i := intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀)
        (phaseRate := fun _ _ => (1 : ℝ)) m continuous_const (fun _ => zero_le_one)
        (M := 1) (fun _ => le_rfl) (t₀ - x) t₀
      rw [regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
          (hbdd₁ θ m) (t₀ - x) t₀,
        regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
          (hbdd₂ θ m) (t₀ - x) t₀,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
            (hbdd₁ θ m) (t₀ - x) t₀).const_mul _)
          ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
            (hbdd₂ θ m) (t₀ - x) t₀).const_mul _),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
            (hbdd₁ θ m) (t₀ - x) t₀).const_mul _).add
         ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
            (hbdd₂ θ m) (t₀ - x) t₀).const_mul _)).const_mul _)
        (hlen_i.const_mul _) fun u _ => ?_
      split_ifs
      · linarith [hL_le θ m u]
      · simp
    · rw [← ENNReal.ofReal_mul (hWi_nn θ)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc', Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ?_) (sq_nonneg _)
      set s_k := t₀ - r ^ (k + 1) * x
      have hsk_le : s_k ≤ t₀ := by
        have : (0 : ℝ) < r ^ (k + 1) * x := by positivity
        linarith
      have hlen_i := intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀)
        (phaseRate := fun _ _ => (1 : ℝ)) m continuous_const (fun _ => zero_le_one)
        (M := 1) (fun _ => le_rfl) s_k t₀
      rw [regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
          (hbdd₁ θ m) s_k t₀,
        regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
          (hbdd₂ θ m) s_k t₀,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
            (hbdd₁ θ m) s_k t₀).const_mul _)
          ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
            (hbdd₂ θ m) s_k t₀).const_mul _),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hsk_le
        ((((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
            (hbdd₁ θ m) s_k t₀).const_mul _).add
         ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
            (hbdd₂ θ m) s_k t₀).const_mul _)).const_mul _)
        (hlen_i.const_mul _) fun u _ => ?_
      split_ifs
      · linarith [hV_le θ m u]
      · simp
  have hL_sum_int : ∀ a b : Time, a ≤ b →
      ∫⁻ u_h, ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx sw₀ lam₀ a) (regimeIdx sw₀ lam₀ b),
          L_cap (eh.symm (u_h, v_h)) m *
            (∫ u in a..b, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) ∂μh₁
        ≤ ENNReal.ofReal (E_load * (b - a)) := fun a b hab => by
    let S := Finset.Icc (regimeIdx sw₀ lam₀ a) (regimeIdx sw₀ lam₀ b)
    let c_len : ℤ → ℝ := fun m => ∫ u in a..b, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0
    have hof : ∀ u_h, ENNReal.ofReal (∑ m ∈ S, L_cap (eh.symm (u_h, v_h)) m * c_len m)
        = ∑ m ∈ S, ENNReal.ofReal (c_len m) * ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) := fun u_h => by
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ => mul_nonneg (hL_nn _ m) (regime_len_nonneg_sh hab m)]
      exact Finset.sum_congr rfl fun m _ => by rw [mul_comm, ENNReal.ofReal_mul (regime_len_nonneg_sh hab m)]
    change ∫⁻ u_h, ENNReal.ofReal (∑ m ∈ S, L_cap (eh.symm (u_h, v_h)) m * c_len m) ∂μh₁ ≤ _
    simp_rw [hof]
    rw [lintegral_finsetSum' S (f := fun m u_h =>
      ENNReal.ofReal (c_len m) * ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m))
      fun m _ => (measurable_const.mul ((ENNReal.measurable_ofReal.comp (hL_m m)).comp
        (hmph.measurable.comp (measurable_id.prodMk measurable_const)))).aemeasurable]
    calc ∑ m ∈ S, ∫⁻ u_h, ENNReal.ofReal (c_len m) * ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) ∂μh₁
        = ∑ m ∈ S, ENNReal.ofReal (c_len m) * ∫⁻ u_h, ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) ∂μh₁ :=
          Finset.sum_congr rfl fun m _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∑ m ∈ S, ENNReal.ofReal (c_len m) * ENNReal.ofReal E_load :=
          Finset.sum_le_sum fun m _ => by gcongr; exact hL_slice v_h m
      _ = (∑ m ∈ S, ENNReal.ofReal (c_len m)) * ENNReal.ofReal E_load := (Finset.sum_mul ..).symm
      _ = ENNReal.ofReal (b - a) * ENNReal.ofReal E_load := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => regime_len_nonneg_sh hab m,
            regime_len_sum_eq_sh (hsw_mono θ₀) (hlam_nn θ₀) hab]
      _ = ENNReal.ofReal (E_load * (b - a)) := by rw [mul_comm, ← ENNReal.ofReal_mul hEl]
  have hV_sum_int : ∀ a b : Time, a ≤ b →
      ∫⁻ u_h, ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx sw₀ lam₀ a) (regimeIdx sw₀ lam₀ b),
          V_cap (eh.symm (u_h, v_h)) m *
            (∫ u in a..b, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) ∂μh₁
        ≤ ENNReal.ofReal (2 * C_var * (b - a)) := fun a b hab => by
    let S := Finset.Icc (regimeIdx sw₀ lam₀ a) (regimeIdx sw₀ lam₀ b)
    let c_len : ℤ → ℝ := fun m => ∫ u in a..b, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0
    have hof : ∀ u_h, ENNReal.ofReal (∑ m ∈ S, V_cap (eh.symm (u_h, v_h)) m * c_len m)
        = ∑ m ∈ S, ENNReal.ofReal (c_len m) * ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) := fun u_h => by
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ => mul_nonneg (hV_nn _ m) (regime_len_nonneg_sh hab m)]
      exact Finset.sum_congr rfl fun m _ => by rw [mul_comm, ENNReal.ofReal_mul (regime_len_nonneg_sh hab m)]
    change ∫⁻ u_h, ENNReal.ofReal (∑ m ∈ S, V_cap (eh.symm (u_h, v_h)) m * c_len m) ∂μh₁ ≤ _
    simp_rw [hof]
    rw [lintegral_finsetSum' S (f := fun m u_h =>
      ENNReal.ofReal (c_len m) * ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m))
      fun m _ => (measurable_const.mul ((ENNReal.measurable_ofReal.comp (hV_m m)).comp
        (hmph.measurable.comp (measurable_id.prodMk measurable_const)))).aemeasurable]
    calc ∑ m ∈ S, ∫⁻ u_h, ENNReal.ofReal (c_len m) * ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) ∂μh₁
        = ∑ m ∈ S, ENNReal.ofReal (c_len m) * ∫⁻ u_h, ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) ∂μh₁ :=
          Finset.sum_congr rfl fun m _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∑ m ∈ S, ENNReal.ofReal (c_len m) * ENNReal.ofReal (2 * C_var) :=
          Finset.sum_le_sum fun m _ => by gcongr; exact hV_slice v_h m
      _ = (∑ m ∈ S, ENNReal.ofReal (c_len m)) * ENNReal.ofReal (2 * C_var) := (Finset.sum_mul ..).symm
      _ = ENNReal.ofReal (b - a) * ENNReal.ofReal (2 * C_var) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => regime_len_nonneg_sh hab m,
            regime_len_sum_eq_sh (hsw_mono θ₀) (hlam_nn θ₀) hab]
      _ = ENNReal.ofReal (2 * C_var * (b - a)) := by rw [mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  have hrec_m : Measurable fun u_h => ENNReal.ofReal ((∑ m ∈ Finset.Icc
        (regimeIdx sw₀ lam₀ (t₀ - x)) (regimeIdx sw₀ lam₀ t₀),
      L_cap (eh.symm (u_h, v_h)) m *
        (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / x) :=
    ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun m _ =>
      ((hL_m m).comp (hmph.measurable.comp (measurable_id.prodMk measurable_const))).mul_const _) |>.div_const _)
  have hsh_m : ∀ k : ℕ, Measurable fun u_h => ENNReal.ofReal ((∑ m ∈ Finset.Icc
        (regimeIdx sw₀ lam₀ (t₀ - r ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
      V_cap (eh.symm (u_h, v_h)) m *
        (∫ u in (t₀ - r ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0))
      / ((d * r^k + 1) * x) ^ 2) := fun k =>
    ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun m _ =>
      ((hV_m m).comp (hmph.measurable.comp (measurable_id.prodMk measurable_const))).mul_const _) |>.div_const _)
  have hrec_int : ∫⁻ u_h, ENNReal.ofReal ((∑ m ∈ Finset.Icc
        (regimeIdx sw₀ lam₀ (t₀ - x)) (regimeIdx sw₀ lam₀ t₀),
      L_cap (eh.symm (u_h, v_h)) m *
        (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / x) ∂μh₁
      ≤ ENNReal.ofReal E_load := by
    simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hx.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal x⁻¹ * ENNReal.ofReal (E_load * (t₀ - (t₀ - x))) := by
            gcongr; exact hL_sum_int (t₀ - x) t₀ (by linarith)
      _ = ENNReal.ofReal E_load := by
            rw [show t₀ - (t₀ - x) = x by ring, ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le)]
            congr 1; field_simp [hx.ne']
  have hsh_int : ∀ k : ℕ,
      ∫⁻ u_h, ENNReal.ofReal ((∑ m ∈ Finset.Icc
          (regimeIdx sw₀ lam₀ (t₀ - r ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
        V_cap (eh.symm (u_h, v_h)) m *
          (∫ u in (t₀ - r ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0))
        / ((d * r^k + 1) * x) ^ 2) ∂μh₁
      ≤ ENNReal.ofReal (2 * C_var / x)
        * ENNReal.ofReal (r ^ (k + 1) / (d * r^k + 1) ^ 2) := fun k => by
    set d_k := ((d * r^k + 1) * x) ^ 2
    have hdk_pos : 0 < d_k := by dsimp only [d_k]; positivity
    have hpull_k : ∀ u_h, ENNReal.ofReal ((∑ m ∈ Finset.Icc
          (regimeIdx sw₀ lam₀ (t₀ - r ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
        V_cap (eh.symm (u_h, v_h)) m *
          (∫ u in (t₀ - r ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / d_k)
        = ENNReal.ofReal d_k⁻¹ * ENNReal.ofReal (∑ m ∈ Finset.Icc
          (regimeIdx sw₀ lam₀ (t₀ - r ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
        V_cap (eh.symm (u_h, v_h)) m *
          (∫ u in (t₀ - r ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) :=
      fun u_h => by rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hdk_pos.le)]
    simp_rw [hpull_k]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsk_le : t₀ - r ^ (k + 1) * x ≤ t₀ := by
      have : (0 : ℝ) < r ^ (k + 1) * x := by positivity
      linarith
    calc _ ≤ ENNReal.ofReal d_k⁻¹ * ENNReal.ofReal (2 * C_var * (t₀ - (t₀ - r ^ (k + 1) * x))) := by
            gcongr; exact hV_sum_int (t₀ - r ^ (k + 1) * x) t₀ hsk_le
      _ = ENNReal.ofReal (2 * C_var / x)
            * ENNReal.ofReal (r ^ (k + 1) / (d * r^k + 1) ^ 2) := by
            rw [show t₀ - (t₀ - r ^ (k + 1) * x) = r ^ (k + 1) * x by ring,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hdk_pos.le), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [d_k]
            have hden0 : (d * r^k + 1) ≠ 0 := by positivity
            field_simp [hx.ne', hden0]
  calc ∫⁻ u_h, ENNReal.ofReal (W_in (eh.symm (u_h, v_h)))
          * μd₁ {u_d | (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∈ E} ∂μh₁
      ≤ ∫⁻ u_h, (ENNReal.ofReal ((∑ m ∈ Finset.Icc
            (regimeIdx sw₀ lam₀ (t₀ - x)) (regimeIdx sw₀ lam₀ t₀),
          L_cap (eh.symm (u_h, v_h)) m *
            (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / x)
        + ∑' k : ℕ, ENNReal.ofReal ((∑ m ∈ Finset.Icc
            (regimeIdx sw₀ lam₀ (t₀ - r ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
          V_cap (eh.symm (u_h, v_h)) m *
            (∫ u in (t₀ - r ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0))
          / ((d * r^k + 1) * x) ^ 2)) ∂μh₁ := lintegral_mono hshell_u
    _ = (∫⁻ u_h, ENNReal.ofReal ((∑ m ∈ Finset.Icc
            (regimeIdx sw₀ lam₀ (t₀ - x)) (regimeIdx sw₀ lam₀ t₀),
          L_cap (eh.symm (u_h, v_h)) m *
            (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / x) ∂μh₁)
        + ∑' k : ℕ, ∫⁻ u_h, ENNReal.ofReal ((∑ m ∈ Finset.Icc
            (regimeIdx sw₀ lam₀ (t₀ - r ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
          V_cap (eh.symm (u_h, v_h)) m *
            (∫ u in (t₀ - r ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0))
          / ((d * r^k + 1) * x) ^ 2) ∂μh₁ := by
        rw [lintegral_add_left hrec_m, lintegral_tsum fun k => (hsh_m k).aemeasurable]
    _ ≤ ENNReal.ofReal E_load
        + ENNReal.ofReal (2 * C_var / x)
          * ∑' k : ℕ, ENNReal.ofReal (r ^ (k + 1) / (d * r^k + 1) ^ 2) := by
        rw [← ENNReal.tsum_mul_left]
        exact add_le_add hrec_int (tsum_le_tsum hsh_int)
    _ ≤ ENNReal.ofReal E_load + ENNReal.ofReal (2 * C_var / x) * ENNReal.ofReal (r / d^2) := by
        gcongr; exact tsum_geometric_chebyshev_le hd
    _ = ENNReal.ofReal (E_load + backlogFactor ρ * C_var / x) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hEl (by positivity)]
        rw [backlogFactor_eq hρ]
        change ENNReal.ofReal (E_load + 2 * C_var / x * (r / d^2)) =
          ENNReal.ofReal (E_load + 2 * (r / d^2) * C_var / x)
        congr 1
        ring

/-- Shared outer-weight disintegration helper over `(P_h, P_d)`. -/
private theorem weighted_outer_disintegrate_le
    (P_h : HyperCoord H R → Prop) [DecidablePred P_h]
    (P_d : DynCoord H R → Prop) [DecidablePred P_d]
    {W_out : UnifiedSpace H R → ℝ≥0∞} (hWo_m : Measurable W_out)
    (hWo_indep : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
             (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = W_out ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
                 (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    {F_in : UnifiedSpace H R → ℝ≥0∞} (hFm : Measurable F_in)
    {C : ℝ} (hbd : ∀ v_h v_d,
      let eh := splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)
      let ed := splitPiEquiv P_d (fun c : DynCoord H R => c.Val)
      let μh₁ := Measure.infinitePi fun c : {c : HyperCoord H R // P_h c} => hyperCoordLaw c.1
      let μd₁ := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
      ∫⁻ u_h, ∫⁻ u_d, F_in (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∂μd₁ ∂μh₁
        ≤ ENNReal.ofReal C) :
    ∫⁻ p : UnifiedSpace H R, W_out p * F_in p ∂unifiedMeasure
      ≤ ENNReal.ofReal C * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
  let eh := splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)
  let ed := splitPiEquiv P_d (fun c : DynCoord H R => c.Val)
  let μh₁ := Measure.infinitePi fun c : {c : HyperCoord H R // P_h c} => hyperCoordLaw c.1
  let μh₂ := Measure.infinitePi fun c : {c : HyperCoord H R // ¬ P_h c} => hyperCoordLaw c.1
  let μd₁ := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
  let μd₂ := Measure.infinitePi fun c : {c : DynCoord H R // ¬ P_d c} => dynCoordLaw c.1
  have : IsProbabilityMeasure μh₁ := inferInstance
  have : IsProbabilityMeasure μh₂ := inferInstance
  have : IsProbabilityMeasure μd₁ := inferInstance
  have : IsProbabilityMeasure μd₂ := inferInstance
  have hmph : MeasurePreserving eh.symm (μh₁.prod μh₂) hyperMeasure :=
    (measurePreserving_splitPiEquiv P_h (hyperCoordLaw (H := H) (R := R))).symm
  have hmpd : MeasurePreserving ed.symm (μd₁.prod μd₂) dynMeasure :=
    (measurePreserving_splitPiEquiv P_d (dynCoordLaw (H := H) (R := R))).symm
  have hmp_prod : MeasurePreserving (Prod.map eh.symm ed.symm)
      ((μh₁.prod μh₂).prod (μd₁.prod μd₂)) unifiedMeasure := hmph.prod hmpd
  have hne_h₁ : Nonempty ((c : {c : HyperCoord H R // P_h c}) → c.1.Val) :=
    ⟨fun c => (eh (fun k => Classical.choice (by
      have : IsProbabilityMeasure (hyperCoordLaw k) := inferInstance
      exact Measure.nonempty_of_neZero (hyperCoordLaw k)))).1 c⟩
  have hne_d₁ : Nonempty ((c : {c : DynCoord H R // P_d c}) → c.1.Val) :=
    ⟨fun c => (ed (fun k => Classical.choice (by
      have : IsProbabilityMeasure (dynCoordLaw k) := inferInstance
      exact Measure.nonempty_of_neZero (dynCoordLaw k)))).1 c⟩
  obtain ⟨u0_h⟩ := hne_h₁
  obtain ⟨u0_d⟩ := hne_d₁
  have hcomp1 := hmp_prod.lintegral_comp_emb
    (eh.symm.measurableEmbedding.prodMap ed.symm.measurableEmbedding) (fun p => W_out p * F_in p)
  have hcomp2 := hmp_prod.lintegral_comp_emb
    (eh.symm.measurableEmbedding.prodMap ed.symm.measurableEmbedding) W_out
  rw [← hcomp1, ← hcomp2]
  dsimp only [Prod.map]
  have hm1_p : AEMeasurable (fun q => W_out (eh.symm q.1, ed.symm q.2) * F_in (eh.symm q.1, ed.symm q.2))
      ((μh₁.prod μh₂).prod (μd₁.prod μd₂)) := ((hWo_m.mul hFm).comp hmp_prod.measurable).aemeasurable
  have hm2_p : AEMeasurable (fun q => W_out (eh.symm q.1, ed.symm q.2))
      ((μh₁.prod μh₂).prod (μd₁.prod μd₂)) := (hWo_m.comp hmp_prod.measurable).aemeasurable
  rw [lintegral_prod _ hm1_p, lintegral_prod _ hm2_p]
  have hm1 : Measurable fun qh => ∫⁻ qd, W_out (eh.symm qh, ed.symm qd) * F_in (eh.symm qh, ed.symm qd)
      ∂(μd₁.prod μd₂) := ((hWo_m.mul hFm).comp hmp_prod.measurable).lintegral_prod_right'
  have hm2 : Measurable fun qh => ∫⁻ qd, W_out (eh.symm qh, ed.symm qd) ∂(μd₁.prod μd₂) :=
    (hWo_m.comp hmp_prod.measurable).lintegral_prod_right'
  rw [lintegral_prod_symm _ hm1.aemeasurable, lintegral_prod_symm _ hm2.aemeasurable]
  have hrhs_eq : ∫⁻ v_h, ∫⁻ u_h, ∫⁻ qd, W_out (eh.symm (u_h, v_h), ed.symm qd) ∂(μd₁.prod μd₂) ∂μh₁ ∂μh₂
      = ∫⁻ v_h, ∫⁻ v_d, W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d)) ∂μd₂ ∂μh₂ := by
    refine lintegral_congr fun v_h => ?_
    have hinner : ∀ u_h, ∫⁻ qd, W_out (eh.symm (u_h, v_h), ed.symm qd) ∂(μd₁.prod μd₂)
        = ∫⁻ v_d, W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d)) ∂μd₂ := fun u_h => by
      have hmw : AEMeasurable (fun qd => W_out (eh.symm (u_h, v_h), ed.symm qd)) (μd₁.prod μd₂) :=
        (hWo_m.comp (measurable_const.prodMk hmpd.measurable)).aemeasurable
      rw [lintegral_prod_symm _ hmw]
      refine lintegral_congr fun v_d => ?_
      have hc : ∀ u_d, W_out (eh.symm (u_h, v_h), ed.symm (u_d, v_d))
          = W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d)) :=
        fun u_d => hWo_indep u_h u0_h v_h u_d u0_d v_d
      simp_rw [hc]
      rw [lintegral_const, measure_univ, mul_one]
    simp_rw [hinner]; rw [lintegral_const, measure_univ, mul_one]
  rw [hrhs_eq, ← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v_h => ?_
  have hqd_eq : ∀ u_h, ∫⁻ qd, W_out (eh.symm (u_h, v_h), ed.symm qd) * F_in (eh.symm (u_h, v_h), ed.symm qd)
        ∂(μd₁.prod μd₂)
      = ∫⁻ v_d, W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d))
          * ∫⁻ u_d, F_in (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∂μd₁ ∂μd₂ := fun u_h => by
    have hmwf : AEMeasurable (fun qd => W_out (eh.symm (u_h, v_h), ed.symm qd)
        * F_in (eh.symm (u_h, v_h), ed.symm qd)) (μd₁.prod μd₂) :=
      ((hWo_m.mul hFm).comp (measurable_const.prodMk hmpd.measurable)).aemeasurable
    rw [lintegral_prod_symm _ hmwf]
    refine lintegral_congr fun v_d => ?_
    have hc : ∀ u_d, W_out (eh.symm (u_h, v_h), ed.symm (u_d, v_d))
        = W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d)) :=
      fun u_d => hWo_indep u_h u0_h v_h u_d u0_d v_d
    simp_rw [hc]
    exact lintegral_const_mul _ (hFm.comp (measurable_const.prodMk
      (hmpd.measurable.comp (measurable_id.prodMk measurable_const))))
  simp_rw [hqd_eq]
  have hm_uv : Measurable fun q : ((c : {c : HyperCoord H R // P_h c}) → c.1.Val) ×
        ((c : {c : DynCoord H R // ¬ P_d c}) → c.1.Val) =>
      W_out (eh.symm (u0_h, v_h), ed.symm (u0_d, q.2))
        * ∫⁻ u_d, F_in (eh.symm (q.1, v_h), ed.symm (u_d, q.2)) ∂μd₁ := by
    have hm_f : Measurable fun r : (((c : {c : HyperCoord H R // P_h c}) → c.1.Val) ×
          ((c : {c : DynCoord H R // ¬ P_d c}) → c.1.Val)) ×
          ((c : {c : DynCoord H R // P_d c}) → c.1.Val) =>
        F_in (eh.symm (r.1.1, v_h), ed.symm (r.2, r.1.2)) :=
      hFm.comp ((hmph.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)).prodMk
        (hmpd.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    exact (hWo_m.comp (measurable_const.prodMk
      (hmpd.measurable.comp (measurable_const.prodMk measurable_snd)))).mul hm_f.lintegral_prod_right'
  rw [lintegral_lintegral_swap hm_uv.aemeasurable,
    ← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v_d => ?_
  have hm_uh : Measurable fun u_h => ∫⁻ u_d, F_in (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∂μd₁ :=
    (hFm.comp ((hmph.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk
      (hmpd.measurable.comp (measurable_snd.prodMk measurable_const)))).lintegral_prod_right'
  rw [lintegral_const_mul _ hm_uh, mul_comm (ENNReal.ofReal C)]
  exact mul_le_mul_of_nonneg_left (hbd v_h v_d) zero_le

/-- Shared Tonelli regime-integral helper over `μh₁`. -/
private theorem weighted_tonelli_regime_le
    (P_h : HyperCoord H R → Prop) [DecidablePred P_h]
    {sw₀ : Time → ℝ} (hswm : Monotone sw₀) {lam₀ : ℝ} (hlam : 0 ≤ lam₀)
    {a b W C_F : ℝ} (hbW : b - a ≤ W) (hCF : 0 ≤ C_F)
    {F : HyperSpace H R → ℤ → Time → ℝ}
    (hF_only : ∀ m u_t u v₁ v₂,
      F ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₁)) m u_t
        = F ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₂)) m u_t)
    (hF_m : ∀ m, Measurable fun q : HyperSpace H R × Time => F q.1 m q.2)
    (hF_int : ∀ m u_t, ∫⁻ θ, ENNReal.ofReal (F θ m u_t) ∂hyperMeasure ≤ ENNReal.ofReal C_F)
    (v_h : (c : {c : HyperCoord H R // ¬ P_h c}) → c.1.Val) :
    let eh := splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)
    let μh₁ := Measure.infinitePi fun c : {c : HyperCoord H R // P_h c} => hyperCoordLaw c.1
    ∫⁻ u_h, ∫⁻ u in Set.Ioc a b,
        ENNReal.ofReal (F (eh.symm (u_h, v_h)) (regimeIdx sw₀ lam₀ u) u) ∂volume ∂μh₁
      ≤ ENNReal.ofReal (C_F * W) := by
  let eh := splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)
  let μh₁ := Measure.infinitePi fun c : {c : HyperCoord H R // P_h c} => hyperCoordLaw c.1
  let μh₂ := Measure.infinitePi fun c : {c : HyperCoord H R // ¬ P_h c} => hyperCoordLaw c.1
  have : IsProbabilityMeasure μh₁ := inferInstance
  have : IsProbabilityMeasure μh₂ := inferInstance
  have hmph : MeasurePreserving eh.symm (μh₁.prod μh₂) hyperMeasure :=
    (measurePreserving_splitPiEquiv P_h (hyperCoordLaw (H := H) (R := R))).symm
  have hF_sl : ∀ m u_t,
      ∫⁻ u_h, ENNReal.ofReal (F (eh.symm (u_h, v_h)) m u_t) ∂μh₁ ≤ ENNReal.ofReal C_F := fun m u_t => by
    have hm_c : Measurable fun q => ENNReal.ofReal (F (eh.symm q) m u_t) :=
      (ENNReal.measurable_ofReal.comp ((hF_m m).comp (measurable_id.prodMk measurable_const))).comp hmph.measurable
    have hprod := hmph.lintegral_comp_emb eh.symm.measurableEmbedding (fun θ => ENNReal.ofReal (F θ m u_t))
    have hconst : ∀ v_h', (∫⁻ u_h, ENNReal.ofReal (F (eh.symm (u_h, v_h')) m u_t) ∂μh₁)
        = ∫⁻ u_h, ENNReal.ofReal (F (eh.symm (u_h, v_h)) m u_t) ∂μh₁ := fun v_h' =>
      lintegral_congr fun u_h => by rw [hF_only m u_t u_h v_h' v_h]
    have hswap : ∫⁻ u_h, ENNReal.ofReal (F (eh.symm (u_h, v_h)) m u_t) ∂μh₁
        = ∫⁻ θ, ENNReal.ofReal (F θ m u_t) ∂hyperMeasure := by
      rw [← hprod, lintegral_prod_symm _ hm_c.aemeasurable]
      simp_rw [hconst]; rw [lintegral_const, measure_univ, mul_one]
    rw [hswap]; exact hF_int m u_t
  have hreg_m : Measurable (regimeIdx sw₀ lam₀) := Monotone.measurable (regimeIdx_mono hswm hlam)
  have hjoint_m : Measurable fun q : ((c : {c : HyperCoord H R // P_h c}) → c.1.Val) × Time =>
      ENNReal.ofReal (F (eh.symm (q.1, v_h)) (regimeIdx sw₀ lam₀ q.2) q.2) := by
    have hcur : Measurable fun r : ℤ × (((c : {c : HyperCoord H R // P_h c}) → c.1.Val) × Time) =>
        ENNReal.ofReal (F (eh.symm (r.2.1, v_h)) r.1 r.2.2) :=
      measurable_from_prod_countable_right fun m =>
        ENNReal.measurable_ofReal.comp ((hF_m m).comp
          ((hmph.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd))
    exact hcur.comp ((hreg_m.comp measurable_snd).prodMk measurable_id)
  dsimp only
  rw [lintegral_lintegral_swap hjoint_m.aemeasurable]
  calc ∫⁻ u in Set.Ioc a b,
          ∫⁻ u_h, ENNReal.ofReal (F (eh.symm (u_h, v_h)) (regimeIdx sw₀ lam₀ u) u) ∂μh₁ ∂volume
      ≤ ∫⁻ _u in Set.Ioc a b, ENNReal.ofReal C_F ∂volume :=
        setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun u _ => hF_sl _ u)
    _ = ENNReal.ofReal C_F * volume (Set.Ioc a b) := by rw [setLIntegral_const]
    _ = ENNReal.ofReal C_F * ENNReal.ofReal (b - a) := by rw [Real.volume_Ioc]
    _ ≤ ENNReal.ofReal C_F * ENNReal.ofReal W := by gcongr
    _ = ENNReal.ofReal (C_F * W) := (ENNReal.ofReal_mul hCF).symm

/-- **Generic weighted random-time `switchedCox` increment bound** (with `u`-pointwise integrable
load bound `L_u θ m u`, enabling exact `hostGP` averaging on `hostPaused`!). -/
theorem switchedCox_unified_weighted_inc_le
    (P_h : HyperCoord H R → Prop) [DecidablePred P_h]
    (P_d : DynCoord H R → Prop) [DecidablePred P_d]
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    (hsw_0 : ∀ θ, sw θ 0 = 0) (hsw_mono : ∀ θ, Monotone (sw θ))
    (hlam_nn : ∀ θ, 0 ≤ lamSw θ)
    (hsw_indep : ∀ u₁ u₂ v,
      sw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₁, v))
        = sw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₂, v)))
    (hlam_indep : ∀ u₁ u₂ v,
      lamSw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₁, v))
        = lamSw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₂, v)))
    {rate₁ rate₂ : HyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : HyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ m, Continuous (rate₁ θ m)) (hcont₂ : ∀ θ m, Continuous (rate₂ θ m))
    (hnn₁ : ∀ θ m u, 0 ≤ rate₁ θ m u) (hnn₂ : ∀ θ m u, 0 ≤ rate₂ θ m u)
    (hbdd₁ : ∀ θ m u, rate₁ θ m u ≤ M₁ θ m) (hbdd₂ : ∀ θ m u, rate₂ θ m u ≤ M₂ θ m)
    (hm₁ : ∀ θ m, 0 ≤ mean₁ θ m) (hm₂ : ∀ θ m, 0 ≤ mean₂ θ m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell_law₁ : ∀ v_d m,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
      HasLaw (fun u_d => cell₁ ((splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm
        (u_d, v_d)) m) (cellsLaw 1 unitExp) μ_d)
    (hcell_law₂ : ∀ v_d m,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
      HasLaw (fun u_d => cell₂ ((splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm
        (u_d, v_d)) m) (cellsLaw 1 unitExp) μ_d)
    {W_out : UnifiedSpace H R → ℝ≥0∞} (hWo_m : Measurable W_out)
    (hWo_indep : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
             (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = W_out ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
                 (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    {W_in : HyperSpace H R → ℝ} (hWi_nn : ∀ θ, 0 ≤ W_in θ) (hWi_m : Measurable W_in)
    {L_u : HyperSpace H R → ℤ → Time → ℝ} {E_load W : ℝ}
    (hEl : 0 ≤ E_load)
    (hLu_le : ∀ θ m u, W_in θ * (mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u) ≤ L_u θ m u)
    (hLu_only : ∀ m u_t u v₁ v₂,
      L_u ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₁)) m u_t
        = L_u ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₂)) m u_t)
    (hLu_m : ∀ m, Measurable fun q : HyperSpace H R × Time => L_u q.1 m q.2)
    (hLu_int : ∀ m u_t, ∫⁻ θ, ENNReal.ofReal (L_u θ m u_t) ∂hyperMeasure ≤ ENNReal.ofReal E_load)
    {τ_lo τ_hi : UnifiedSpace H R → Time}
    (hle : ∀ p, τ_lo p ≤ τ_hi p) (hwid : ∀ p, τ_hi p - τ_lo p ≤ W)
    (hlo_indep : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_lo ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
            (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_lo ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
                (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hhi_indep : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_hi ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
            (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_hi ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
                (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hX_m_lo : Measurable fun p : UnifiedSpace H R =>
      switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)) (τ_lo p))
    (hX_m_hi : Measurable fun p : UnifiedSpace H R =>
      switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)) (τ_hi p)) :
    let X : UnifiedSpace H R → Time → ℝ := fun p =>
      switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
    ∫⁻ p : UnifiedSpace H R, W_out p * ENNReal.ofReal (W_in p.1 * (X p (τ_hi p) - X p (τ_lo p)))
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (E_load * W) * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
  intro X
  let eh := splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)
  let ed := splitPiEquiv P_d (fun c : DynCoord H R => c.Val)
  let μd₁ := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
  have : IsProbabilityMeasure μd₁ := inferInstance
  have hne_h₁ : Nonempty ((c : {c : HyperCoord H R // P_h c}) → c.1.Val) :=
    ⟨fun c => (eh (fun k => Classical.choice (by
      have : IsProbabilityMeasure (hyperCoordLaw k) := inferInstance
      exact Measure.nonempty_of_neZero (hyperCoordLaw k)))).1 c⟩
  have hne_d₁ : Nonempty ((c : {c : DynCoord H R // P_d c}) → c.1.Val) :=
    ⟨fun c => (ed (fun k => Classical.choice (by
      have : IsProbabilityMeasure (dynCoordLaw k) := inferInstance
      exact Measure.nonempty_of_neZero (dynCoordLaw k)))).1 c⟩
  obtain ⟨u0_h⟩ := hne_h₁
  obtain ⟨u0_d⟩ := hne_d₁
  have hcell_inc : ∀ v_d (cell : DynSpace H R → Cells)
      (hl : HasLaw (fun u_d => cell (ed.symm (u_d, v_d))) (cellsLaw 1 unitExp) μd₁)
      {a b μ : ℝ}, a ≤ b → 0 ≤ μ →
      ∫⁻ u_d, ENNReal.ofReal (μ * (pausedPath (cell (ed.symm (u_d, v_d))) b
        - pausedPath (cell (ed.symm (u_d, v_d))) a)) ∂μd₁ = ENNReal.ofReal (μ * (b - a)) := by
    intro v_d cell hl a b μ hab hμ
    have hlaw_sub : HasLaw (fun u_d => pausedPath (cell (ed.symm (u_d, v_d))) b
          - pausedPath (cell (ed.symm (u_d, v_d))) a)
        (pauseLaw (Real.toNNReal (b - a)) unitExp) μd₁ := by
      have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
      rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
    have hmem0 : MemLp (fun u_d => pausedPath (cell (ed.symm (u_d, v_d))) b
        - pausedPath (cell (ed.symm (u_d, v_d))) a) 2 μd₁ := by
      have h := memLp_two_id_pauseLaw_unitExp (Real.toNNReal (b - a))
      rw [← hlaw_sub.map_eq] at h
      exact (memLp_map_measure_iff h.aestronglyMeasurable hlaw_sub.aemeasurable).mp h
    have hint0 : ∫ u_d, (pausedPath (cell (ed.symm (u_d, v_d))) b
        - pausedPath (cell (ed.symm (u_d, v_d))) a) ∂μd₁ = b - a := by
      have h := hlaw_sub.integral_comp (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
      dsimp only [Function.comp_apply] at h
      rw [h, integral_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hmem0.integrable one_le_two).const_mul μ)
        (Eventually.of_forall fun u_d => mul_nonneg hμ (sub_nonneg.mpr (pausedPath_monotone _ hab))),
      integral_const_mul, hint0]
  refine weighted_outer_disintegrate_le P_h P_d hWo_m hWo_indep
    (ENNReal.measurable_ofReal.comp ((hWi_m.comp measurable_fst).mul (hX_m_hi.sub hX_m_lo)))
    fun v_h v_d => ?_
  set θ₀ := eh.symm (u0_h, v_h)
  set sw₀ := sw θ₀
  set lam₀ := lamSw θ₀
  set a := τ_lo (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d))
  set b := τ_hi (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d))
  have hab : a ≤ b := hle _
  have hbW : b - a ≤ W := hwid _
  have hper_uh : ∀ u_h,
      ∫⁻ u_d, ENNReal.ofReal (W_in (eh.symm (u_h, v_h))
          * (X (eh.symm (u_h, v_h), ed.symm (u_d, v_d))
              (τ_hi (eh.symm (u_h, v_h), ed.symm (u_d, v_d)))
            - X (eh.symm (u_h, v_h), ed.symm (u_d, v_d))
              (τ_lo (eh.symm (u_h, v_h), ed.symm (u_d, v_d))))) ∂μd₁
        ≤ ∫⁻ u in Set.Ioc a b,
            ENNReal.ofReal (L_u (eh.symm (u_h, v_h)) (regimeIdx sw₀ lam₀ u) u) ∂volume := fun u_h => by
    set θ := eh.symm (u_h, v_h)
    have hsw_eq : sw θ = sw₀ := hsw_indep u_h u0_h v_h
    have hlam_eq : lamSw θ = lam₀ := hlam_indep u_h u0_h v_h
    let raw : _ → Time → ℝ := fun u_d =>
      switchedCoxRaw sw₀ lam₀ (rate₁ θ) (rate₂ θ) (mean₁ θ) (mean₂ θ)
        (fun m => pausedPath (cell₁ (ed.symm (u_d, v_d)) m))
        (fun m => pausedPath (cell₂ (ed.symm (u_d, v_d)) m))
    have hraw_mono : ∀ u_d, Monotone (raw u_d) := fun u_d =>
      switchedCoxRaw_monotone (hsw_0 θ₀) (hsw_mono θ₀) (hlam_nn θ₀) (hcont₁ θ) (hcont₂ θ)
        (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ) (hm₁ θ) (hm₂ θ)
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
        (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
    have hX_le : ∀ u_d, ENNReal.ofReal (W_in θ * (X (θ, ed.symm (u_d, v_d))
            (τ_hi (θ, ed.symm (u_d, v_d)))
          - X (θ, ed.symm (u_d, v_d)) (τ_lo (θ, ed.symm (u_d, v_d)))))
        ≤ ENNReal.ofReal (W_in θ) * ENNReal.ofReal (raw u_d b - raw u_d a) := fun u_d => by
      rw [← ENNReal.ofReal_mul (hWi_nn θ), hlo_indep u_h u0_h v_h u_d u0_d v_d,
        hhi_indep u_h u0_h v_h u_d u0_d v_d]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hWi_nn θ))
      change switchedCox (sw θ) (lamSw θ) (rate₁ θ) (rate₂ θ) (mean₁ θ) (mean₂ θ)
          (fun m => pausedPath (cell₁ (ed.symm (u_d, v_d)) m))
          (fun m => pausedPath (cell₂ (ed.symm (u_d, v_d)) m)) b
        - switchedCox (sw θ) (lamSw θ) (rate₁ θ) (rate₂ θ) (mean₁ θ) (mean₂ θ)
          (fun m => pausedPath (cell₁ (ed.symm (u_d, v_d)) m))
          (fun m => pausedPath (cell₂ (ed.symm (u_d, v_d)) m)) a ≤ raw u_d b - raw u_d a
      rw [hsw_eq, hlam_eq]
      by_cases ht : Tame (raw u_d)
      · rw [switchedCox_eq_raw ht (hraw_mono u_d)]
      · have h0 : switchedCox sw₀ lam₀ (rate₁ θ) (rate₂ θ) (mean₁ θ) (mean₂ θ)
            (fun m => pausedPath (cell₁ (ed.symm (u_d, v_d)) m))
            (fun m => pausedPath (cell₂ (ed.symm (u_d, v_d)) m)) = fun _ => 0 := by
          unfold switchedCox; exact ite_eq_right fun h => ht h.1
        rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono u_d hab)
    refine (lintegral_mono hX_le).trans ?_
    rw [lintegral_const_mul' (ENNReal.ofReal (W_in θ)) _ ENNReal.ofReal_ne_top]
    set S := Finset.Icc (regimeIdx sw₀ lam₀ a) (regimeIdx sw₀ lam₀ b)
    have hI1 : ∀ m, regimeCumIntensity sw₀ lam₀ (rate₁ θ) m a
        ≤ regimeCumIntensity sw₀ lam₀ (rate₁ θ) m b := fun m =>
      regimeCumIntensity_mono (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m) (hbdd₁ θ m) hab
    have hI2 : ∀ m, regimeCumIntensity sw₀ lam₀ (rate₂ θ) m a
        ≤ regimeCumIntensity sw₀ lam₀ (rate₂ θ) m b := fun m =>
      regimeCumIntensity_mono (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m) (hbdd₂ θ m) hab
    have hsum_ud : ∫⁻ u_d, ENNReal.ofReal (raw u_d b - raw u_d a) ∂μd₁
        = ENNReal.ofReal (∑ m ∈ S,
            (mean₁ θ m * (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m b
                - regimeCumIntensity sw₀ lam₀ (rate₁ θ) m a)
              + mean₂ θ m * (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m b
                - regimeCumIntensity sw₀ lam₀ (rate₂ θ) m a))) := by
      have hraw_eq : ∀ u_d, ENNReal.ofReal (raw u_d b - raw u_d a)
          = ∑ m ∈ S, (ENNReal.ofReal (mean₁ θ m * (pausedPath (cell₁ (ed.symm (u_d, v_d)) m)
                (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m b)
              - pausedPath (cell₁ (ed.symm (u_d, v_d)) m)
                (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m a)))
            + ENNReal.ofReal (mean₂ θ m * (pausedPath (cell₂ (ed.symm (u_d, v_d)) m)
                (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m b)
              - pausedPath (cell₂ (ed.symm (u_d, v_d)) m)
                (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m a)))) := fun u_d => by
        rw [switchedCoxRaw_sub_eq_sum_tail (hsw_0 θ₀) (hsw_mono θ₀) (hlam_nn θ₀) (hcont₁ θ) (hcont₂ θ)
            (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ)
            (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hab Finset.Subset.rfl,
          ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
            (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI1 m))))
            (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI2 m))))]
        exact Finset.sum_congr rfl fun m _ => ENNReal.ofReal_add
          (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI1 m))))
          (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI2 m))))
      simp_rw [hraw_eq]
      have ha1 : ∀ m, AEMeasurable (fun u_d => ENNReal.ofReal (mean₁ θ m *
          (pausedPath (cell₁ (ed.symm (u_d, v_d)) m) (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m b)
            - pausedPath (cell₁ (ed.symm (u_d, v_d)) m) (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m a))))
          μd₁ := fun m =>
        (ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((measurable_pausedPath _).sub (measurable_pausedPath _)))
          ).comp_aemeasurable (hcell_law₁ v_d m).aemeasurable
      have ha2 : ∀ m, AEMeasurable (fun u_d => ENNReal.ofReal (mean₂ θ m *
          (pausedPath (cell₂ (ed.symm (u_d, v_d)) m) (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m b)
            - pausedPath (cell₂ (ed.symm (u_d, v_d)) m) (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m a))))
          μd₁ := fun m =>
        (ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((measurable_pausedPath _).sub (measurable_pausedPath _)))
          ).comp_aemeasurable (hcell_law₂ v_d m).aemeasurable
      have ha12 : ∀ m, AEMeasurable (fun u_d => ENNReal.ofReal (mean₁ θ m *
          (pausedPath (cell₁ (ed.symm (u_d, v_d)) m) (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m b)
            - pausedPath (cell₁ (ed.symm (u_d, v_d)) m) (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m a)))
          + ENNReal.ofReal (mean₂ θ m *
          (pausedPath (cell₂ (ed.symm (u_d, v_d)) m) (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m b)
            - pausedPath (cell₂ (ed.symm (u_d, v_d)) m) (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m a))))
          μd₁ := fun m => (ha1 m).add (ha2 m)
      rw [lintegral_finsetSum' S fun m _ => ha12 m,
        ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
          (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (hI1 m)))
          (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (hI2 m)))]
      refine Finset.sum_congr rfl fun m _ => by
        rw [lintegral_add_left' (ha1 m),
          hcell_inc v_d (fun ω => cell₁ ω m) (hcell_law₁ v_d m) (hI1 m) (hm₁ θ m),
          hcell_inc v_d (fun ω => cell₂ ω m) (hcell_law₂ v_d m) (hI2 m) (hm₂ θ m),
          ENNReal.ofReal_add (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (hI1 m)))
            (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (hI2 m)))]
    rw [hsum_ud, ← ENNReal.ofReal_mul (hWi_nn θ)]
    have hterm : ∀ m ∈ S,
        W_in θ * (mean₁ θ m * (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m b
              - regimeCumIntensity sw₀ lam₀ (rate₁ θ) m a)
            + mean₂ θ m * (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m b
              - regimeCumIntensity sw₀ lam₀ (rate₂ θ) m a))
          = ∫ u in a..b, if regimeIdx sw₀ lam₀ u = m
              then W_in θ * (mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u) else 0 := fun m _ => by
      have hi1 := (intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m)
        (hnn₁ θ m) (hbdd₁ θ m) a b).const_mul (mean₁ θ m)
      have hi2 := (intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m)
        (hnn₂ θ m) (hbdd₂ θ m) a b).const_mul (mean₂ θ m)
      rw [regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m) (hbdd₁ θ m) a b,
        regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m) (hbdd₂ θ m) a b,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by split_ifs <;> ring
    have hint_m : ∀ m ∈ S, IntervalIntegrable (fun u => if regimeIdx sw₀ lam₀ u = m
        then W_in θ * (mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u) else 0) volume a b := fun m _ =>
      ((((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m)
        (hnn₁ θ m) (hbdd₁ θ m) a b).const_mul (mean₁ θ m)).add
       ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m)
        (hnn₂ θ m) (hbdd₂ θ m) a b).const_mul (mean₂ θ m))).const_mul (W_in θ)).congr
        fun _ _ => by split_ifs <;> ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_m]
    have hsum_int : IntegrableOn (fun u => ∑ m ∈ S, if regimeIdx sw₀ lam₀ u = m
        then W_in θ * (mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u) else 0)
        (Set.Ioc a b) volume := by
      have h1 : IntervalIntegrable (fun u => ∑ m ∈ S, if regimeIdx sw₀ lam₀ u = m
          then W_in θ * (mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u) else 0) volume a b := by
        convert IntervalIntegrable.sum S hint_m using 1; funext u; rw [Finset.sum_apply]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h1
    rw [intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hsum_int (Eventually.of_forall fun u =>
        Finset.sum_nonneg fun m _ => by
          split_ifs
          · exact mul_nonneg (hWi_nn θ) (add_nonneg (mul_nonneg (hm₁ θ m) (hnn₁ θ m u))
              (mul_nonneg (hm₂ θ m) (hnn₂ θ m u)))
          · exact le_rfl)]
    refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun u hu => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have hmem : regimeIdx sw₀ lam₀ u ∈ S :=
      Finset.mem_Icc.mpr ⟨regimeIdx_mono (hsw_mono θ₀) (hlam_nn θ₀) hu.1.le,
        regimeIdx_mono (hsw_mono θ₀) (hlam_nn θ₀) hu.2⟩
    rw [Finset.sum_ite_eq S (regimeIdx sw₀ lam₀ u), ite_eq_left hmem]
    exact hLu_le θ _ u
  exact (lintegral_mono hper_uh).trans
    (weighted_tonelli_regime_le P_h (hsw_mono θ₀) (hlam_nn θ₀) hbW hEl hLu_only hLu_m hLu_int v_h)

/-- **Generic weighted random-time `switchedCox` jump-probability bound.** -/
theorem switchedCox_unified_weighted_jump_le
    (P_h : HyperCoord H R → Prop) [DecidablePred P_h]
    (P_d : DynCoord H R → Prop) [DecidablePred P_d]
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    (hsw_0 : ∀ θ, sw θ 0 = 0) (hsw_mono : ∀ θ, Monotone (sw θ))
    (hlam_nn : ∀ θ, 0 ≤ lamSw θ)
    (hsw_indep : ∀ u₁ u₂ v,
      sw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₁, v))
        = sw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₂, v)))
    (hlam_indep : ∀ u₁ u₂ v,
      lamSw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₁, v))
        = lamSw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₂, v)))
    {rate₁ rate₂ : HyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : HyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ m, Continuous (rate₁ θ m)) (hcont₂ : ∀ θ m, Continuous (rate₂ θ m))
    (hnn₁ : ∀ θ m u, 0 ≤ rate₁ θ m u) (hnn₂ : ∀ θ m u, 0 ≤ rate₂ θ m u)
    (hbdd₁ : ∀ θ m u, rate₁ θ m u ≤ M₁ θ m) (hbdd₂ : ∀ θ m u, rate₂ θ m u ≤ M₂ θ m)
    (hm₁ : ∀ θ m, 0 ≤ mean₁ θ m) (hm₂ : ∀ θ m, 0 ≤ mean₂ θ m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell_law₁ : ∀ v_d m,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
      HasLaw (fun u_d => cell₁ ((splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm
        (u_d, v_d)) m) (cellsLaw 1 unitExp) μ_d)
    (hcell_law₂ : ∀ v_d m,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
      HasLaw (fun u_d => cell₂ ((splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm
        (u_d, v_d)) m) (cellsLaw 1 unitExp) μ_d)
    {W_out : UnifiedSpace H R → ℝ≥0∞} (hWo_m : Measurable W_out)
    (hWo_indep : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      W_out ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
             (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = W_out ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
                 (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    {W_in : HyperSpace H R → ℝ} (hWi_nn : ∀ θ, 0 ≤ W_in θ) (hWi_m : Measurable W_in)
    {R_u : HyperSpace H R → ℤ → Time → ℝ} {E_rate W : ℝ}
    (hEr : 0 ≤ E_rate)
    (hRu_le : ∀ θ m u, W_in θ * (rate₁ θ m u + rate₂ θ m u) ≤ R_u θ m u)
    (hRu_only : ∀ m u_t u v₁ v₂,
      R_u ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₁)) m u_t
        = R_u ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₂)) m u_t)
    (hRu_m : ∀ m, Measurable fun q : HyperSpace H R × Time => R_u q.1 m q.2)
    (hRu_int : ∀ m u_t, ∫⁻ θ, ENNReal.ofReal (R_u θ m u_t) ∂hyperMeasure ≤ ENNReal.ofReal E_rate)
    {τ_lo τ_hi : UnifiedSpace H R → Time}
    (hle : ∀ p, τ_lo p ≤ τ_hi p) (hwid : ∀ p, τ_hi p - τ_lo p ≤ W)
    (hlo_indep : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_lo ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
            (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_lo ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
                (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hhi_indep : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ_hi ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
            (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ_hi ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
                (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    (hX_m_lo : Measurable fun p : UnifiedSpace H R =>
      switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)) (τ_lo p))
    (hX_m_hi : Measurable fun p : UnifiedSpace H R =>
      switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)) (τ_hi p)) :
    let X : UnifiedSpace H R → Time → ℝ := fun p =>
      switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
    ∫⁻ p : UnifiedSpace H R,
        W_out p * ENNReal.ofReal (W_in p.1)
          * ({p' : UnifiedSpace H R | X p' (τ_lo p') < X p' (τ_hi p')}).indicator (fun _ => 1) p
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (E_rate * W) * ∫⁻ p : UnifiedSpace H R, W_out p ∂unifiedMeasure := by
  intro X
  let eh := splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)
  let ed := splitPiEquiv P_d (fun c : DynCoord H R => c.Val)
  let μd₁ := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
  have : IsProbabilityMeasure μd₁ := inferInstance
  have hmpd : MeasurePreserving ed.symm
      (μd₁.prod (Measure.infinitePi fun c : {c : DynCoord H R // ¬ P_d c} => dynCoordLaw c.1)) dynMeasure :=
    (measurePreserving_splitPiEquiv P_d (dynCoordLaw (H := H) (R := R))).symm
  have hne_h₁ : Nonempty ((c : {c : HyperCoord H R // P_h c}) → c.1.Val) :=
    ⟨fun c => (eh (fun k => Classical.choice (by
      have : IsProbabilityMeasure (hyperCoordLaw k) := inferInstance
      exact Measure.nonempty_of_neZero (hyperCoordLaw k)))).1 c⟩
  have hne_d₁ : Nonempty ((c : {c : DynCoord H R // P_d c}) → c.1.Val) :=
    ⟨fun c => (ed (fun k => Classical.choice (by
      have : IsProbabilityMeasure (dynCoordLaw k) := inferInstance
      exact Measure.nonempty_of_neZero (dynCoordLaw k)))).1 c⟩
  obtain ⟨u0_h⟩ := hne_h₁
  obtain ⟨u0_d⟩ := hne_d₁
  have hcell_jmp : ∀ v_d (cell : DynSpace H R → Cells)
      (hl : HasLaw (fun u_d => cell (ed.symm (u_d, v_d))) (cellsLaw 1 unitExp) μd₁)
      {a b : ℝ}, a ≤ b →
      μd₁ {u_d | pausedPath (cell (ed.symm (u_d, v_d))) a
        < pausedPath (cell (ed.symm (u_d, v_d))) b} ≤ ENNReal.ofReal (b - a) := by
    intro v_d cell hl a b hab
    have hlaw_sub : HasLaw (fun u_d => pausedPath (cell (ed.symm (u_d, v_d))) b
          - pausedPath (cell (ed.symm (u_d, v_d))) a)
        (pauseLaw (Real.toNNReal (b - a)) unitExp) μd₁ := by
      have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
      rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
    have hset : {u_d | pausedPath (cell (ed.symm (u_d, v_d))) a
          < pausedPath (cell (ed.symm (u_d, v_d))) b}
        = (fun u_d => pausedPath (cell (ed.symm (u_d, v_d))) b
          - pausedPath (cell (ed.symm (u_d, v_d))) a) ⁻¹' Set.Ioi 0 := by
      ext u_d; simp [sub_pos]
    rw [hset, ← Measure.map_apply_of_aemeasurable hlaw_sub.aemeasurable measurableSet_Ioi,
      hlaw_sub.map_eq]
    have hprob0 : pauseLaw (Real.toNNReal (b - a)) unitExp {0}
        ≥ ENNReal.ofReal (Real.exp (-(b - a))) := by
      unfold pauseLaw
      have hle_s : poissonMeasure (Real.toNNReal (b - a)) {0} • sumLaw unitExp 0 {0}
          ≤ (Measure.sum fun n : ℕ => poissonMeasure (Real.toNNReal (b - a)) {n} • sumLaw unitExp n) {0} := by
        rw [Measure.sum_apply _ (measurableSet_singleton 0)]
        exact le_tsum (f := fun n : ℕ =>
          (poissonMeasure (Real.toNNReal (b - a)) {n} • sumLaw unitExp n) {0}) (0 : ℕ)
      refine le_trans ?_ hle_s
      rw [smul_eq_mul, sumLaw, Measure.dirac_apply' _ (measurableSet_singleton 0),
        Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, mul_one,
        poissonMeasure_singleton, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
        Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioi 0) :=
      Set.disjoint_singleton_left.mpr (lt_irrefl 0)
    have hun : pauseLaw (Real.toNNReal (b - a)) unitExp {0}
        + pauseLaw (Real.toNNReal (b - a)) unitExp (Set.Ioi 0) ≤ 1 := by
      rw [← measure_union hdisj measurableSet_Ioi]; exact prob_le_one
    have hexp_le : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
      linarith [Real.add_one_le_exp (-(b - a))]
    have h1 : ENNReal.ofReal (1 - (b - a))
        + pauseLaw (Real.toNNReal (b - a)) unitExp (Set.Ioi 0) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      exact (add_le_add (ENNReal.ofReal_le_ofReal hexp_le |>.trans hprob0) le_rfl).trans hun
    by_cases h1b : 1 ≤ b - a
    · exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1b)
    · have hsub_nn : 0 ≤ 1 - (b - a) := by linarith
      have heq1 : ENNReal.ofReal 1 = ENNReal.ofReal (1 - (b - a)) + ENNReal.ofReal (b - a) := by
        rw [← ENNReal.ofReal_add hsub_nn (sub_nonneg.mpr hab)]; congr 1; ring
      rw [heq1] at h1
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h1
  have hm_jmp : MeasurableSet {p : UnifiedSpace H R | X p (τ_lo p) < X p (τ_hi p)} :=
    measurableSet_lt hX_m_lo hX_m_hi
  have hrew_j : ∀ p : UnifiedSpace H R,
      W_out p * ENNReal.ofReal (W_in p.1)
          * ({p' : UnifiedSpace H R | X p' (τ_lo p') < X p' (τ_hi p')}).indicator (fun _ => 1) p
        = W_out p * (ENNReal.ofReal (W_in p.1)
          * ({p' : UnifiedSpace H R | X p' (τ_lo p') < X p' (τ_hi p')}).indicator (fun _ => 1) p) :=
    fun p => by ring
  simp_rw [hrew_j]
  refine weighted_outer_disintegrate_le P_h P_d hWo_m hWo_indep
    ((ENNReal.measurable_ofReal.comp (hWi_m.comp measurable_fst)).mul
      (measurable_const.indicator hm_jmp)) fun v_h v_d => ?_
  set θ₀ := eh.symm (u0_h, v_h)
  set sw₀ := sw θ₀
  set lam₀ := lamSw θ₀
  set a := τ_lo (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d))
  set b := τ_hi (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d))
  have hab : a ≤ b := hle _
  have hbW : b - a ≤ W := hwid _
  have hper_uh : ∀ u_h,
      ∫⁻ u_d, ENNReal.ofReal (W_in (eh.symm (u_h, v_h)))
          * ({p' : UnifiedSpace H R | X p' (τ_lo p') < X p' (τ_hi p')}).indicator (fun _ => 1)
              (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∂μd₁
        ≤ ∫⁻ u in Set.Ioc a b,
            ENNReal.ofReal (R_u (eh.symm (u_h, v_h)) (regimeIdx sw₀ lam₀ u) u) ∂volume := fun u_h => by
    set θ := eh.symm (u_h, v_h)
    have hsw_eq : sw θ = sw₀ := hsw_indep u_h u0_h v_h
    have hlam_eq : lamSw θ = lam₀ := hlam_indep u_h u0_h v_h
    let raw : _ → Time → ℝ := fun u_d =>
      switchedCoxRaw sw₀ lam₀ (rate₁ θ) (rate₂ θ) (mean₁ θ) (mean₂ θ)
        (fun m => pausedPath (cell₁ (ed.symm (u_d, v_d)) m))
        (fun m => pausedPath (cell₂ (ed.symm (u_d, v_d)) m))
    have hraw_mono : ∀ u_d, Monotone (raw u_d) := fun u_d =>
      switchedCoxRaw_monotone (hsw_0 θ₀) (hsw_mono θ₀) (hlam_nn θ₀) (hcont₁ θ) (hcont₂ θ)
        (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ) (hm₁ θ) (hm₂ θ)
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
        (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
    set S := Finset.Icc (regimeIdx sw₀ lam₀ a) (regimeIdx sw₀ lam₀ b)
    have hI1 : ∀ m, regimeCumIntensity sw₀ lam₀ (rate₁ θ) m a
        ≤ regimeCumIntensity sw₀ lam₀ (rate₁ θ) m b := fun m =>
      regimeCumIntensity_mono (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m) (hbdd₁ θ m) hab
    have hI2 : ∀ m, regimeCumIntensity sw₀ lam₀ (rate₂ θ) m a
        ≤ regimeCumIntensity sw₀ lam₀ (rate₂ θ) m b := fun m =>
      regimeCumIntensity_mono (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m) (hbdd₂ θ m) hab
    have hms_u : MeasurableSet {u_d | X (θ, ed.symm (u_d, v_d))
        (τ_lo (θ, ed.symm (u_d, v_d))) < X (θ, ed.symm (u_d, v_d)) (τ_hi (θ, ed.symm (u_d, v_d)))} :=
      (measurable_const.prodMk (hmpd.measurable.comp (measurable_id.prodMk measurable_const))) hm_jmp
    rw [lintegral_const_mul' (ENNReal.ofReal (W_in θ)) _ ENNReal.ofReal_ne_top]
    have hind_eq : ∫⁻ u_d, ({p' : UnifiedSpace H R | X p' (τ_lo p') < X p' (τ_hi p')}).indicator
          (fun _ => (1 : ℝ≥0∞)) (θ, ed.symm (u_d, v_d)) ∂μd₁
        = μd₁ {u_d | X (θ, ed.symm (u_d, v_d)) (τ_lo (θ, ed.symm (u_d, v_d)))
            < X (θ, ed.symm (u_d, v_d)) (τ_hi (θ, ed.symm (u_d, v_d)))} := by
      rw [← one_mul (μd₁ _), ← lintegral_indicator_const hms_u]
      refine lintegral_congr fun u_d => ?_
      by_cases h : X (θ, ed.symm (u_d, v_d)) (τ_lo (θ, ed.symm (u_d, v_d)))
          < X (θ, ed.symm (u_d, v_d)) (τ_hi (θ, ed.symm (u_d, v_d)))
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    rw [hind_eq]
    have hsub_u : {u_d | X (θ, ed.symm (u_d, v_d)) (τ_lo (θ, ed.symm (u_d, v_d)))
            < X (θ, ed.symm (u_d, v_d)) (τ_hi (θ, ed.symm (u_d, v_d)))}
        ⊆ ⋃ m ∈ S, ({u_d | pausedPath (cell₁ (ed.symm (u_d, v_d)) m)
              (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m a)
            < pausedPath (cell₁ (ed.symm (u_d, v_d)) m)
              (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m b)}
          ∪ {u_d | pausedPath (cell₂ (ed.symm (u_d, v_d)) m)
              (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m a)
            < pausedPath (cell₂ (ed.symm (u_d, v_d)) m)
              (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m b)}) := fun u_d hlt => by
      rw [Set.mem_ofPred_eq, hlo_indep u_h u0_h v_h u_d u0_d v_d,
        hhi_indep u_h u0_h v_h u_d u0_d v_d] at hlt
      have hraw_lt : raw u_d a < raw u_d b := by
        change switchedCox (sw θ) (lamSw θ) (rate₁ θ) (rate₂ θ) (mean₁ θ) (mean₂ θ)
            (fun m => pausedPath (cell₁ (ed.symm (u_d, v_d)) m))
            (fun m => pausedPath (cell₂ (ed.symm (u_d, v_d)) m)) a
          < switchedCox (sw θ) (lamSw θ) (rate₁ θ) (rate₂ θ) (mean₁ θ) (mean₂ θ)
            (fun m => pausedPath (cell₁ (ed.symm (u_d, v_d)) m))
            (fun m => pausedPath (cell₂ (ed.symm (u_d, v_d)) m)) b at hlt
        rw [hsw_eq, hlam_eq] at hlt
        by_cases ht : Tame (raw u_d)
        · rwa [switchedCox_eq_raw ht (hraw_mono u_d)] at hlt
        · have h0 : switchedCox sw₀ lam₀ (rate₁ θ) (rate₂ θ) (mean₁ θ) (mean₂ θ)
              (fun m => pausedPath (cell₁ (ed.symm (u_d, v_d)) m))
              (fun m => pausedPath (cell₂ (ed.symm (u_d, v_d)) m)) = fun _ => 0 := by
            unfold switchedCox; exact ite_eq_right fun h => ht h.1
          rw [h0] at hlt; exact absurd hlt (lt_irrefl _)
      have hpos : 0 < raw u_d b - raw u_d a := sub_pos.mpr hraw_lt
      rw [switchedCoxRaw_sub_eq_sum_tail (hsw_0 θ₀) (hsw_mono θ₀) (hlam_nn θ₀) (hcont₁ θ) (hcont₂ θ)
        (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ)
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hab Finset.Subset.rfl] at hpos
      by_contra hno
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_lt] at hno
      have hle0 : (∑ m ∈ S, (mean₁ θ m * (pausedPath (cell₁ (ed.symm (u_d, v_d)) m)
              (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m b)
            - pausedPath (cell₁ (ed.symm (u_d, v_d)) m)
              (regimeCumIntensity sw₀ lam₀ (rate₁ θ) m a))
          + mean₂ θ m * (pausedPath (cell₂ (ed.symm (u_d, v_d)) m)
              (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m b)
            - pausedPath (cell₂ (ed.symm (u_d, v_d)) m)
              (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m a)))) ≤ 0 := by
        refine Finset.sum_nonpos fun m hm => ?_
        obtain ⟨h1, h2⟩ := hno m hm
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hm₁ θ m) (sub_nonpos.mpr h1))
          (mul_nonpos_of_nonneg_of_nonpos (hm₂ θ m) (sub_nonpos.mpr h2))
      linarith
    have hmeas_bd : μd₁ {u_d | X (θ, ed.symm (u_d, v_d)) (τ_lo (θ, ed.symm (u_d, v_d)))
          < X (θ, ed.symm (u_d, v_d)) (τ_hi (θ, ed.symm (u_d, v_d)))}
        ≤ ENNReal.ofReal (∑ m ∈ S,
            ((regimeCumIntensity sw₀ lam₀ (rate₁ θ) m b - regimeCumIntensity sw₀ lam₀ (rate₁ θ) m a)
              + (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m b - regimeCumIntensity sw₀ lam₀ (rate₂ θ) m a))) := by
      refine (measure_mono hsub_u).trans ((measure_biUnion_finset_le _ _).trans ?_)
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ =>
        add_nonneg (sub_nonneg.mpr (hI1 m)) (sub_nonneg.mpr (hI2 m))]
      refine Finset.sum_le_sum fun m _ => (measure_union_le _ _).trans ?_
      rw [ENNReal.ofReal_add (sub_nonneg.mpr (hI1 m)) (sub_nonneg.mpr (hI2 m))]
      exact add_le_add (hcell_jmp v_d (fun ω => cell₁ ω m) (hcell_law₁ v_d m) (hI1 m))
        (hcell_jmp v_d (fun ω => cell₂ ω m) (hcell_law₂ v_d m) (hI2 m))
    refine (mul_le_mul_of_nonneg_left hmeas_bd zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (hWi_nn θ)]
    have hterm : ∀ m ∈ S,
        W_in θ * ((regimeCumIntensity sw₀ lam₀ (rate₁ θ) m b - regimeCumIntensity sw₀ lam₀ (rate₁ θ) m a)
            + (regimeCumIntensity sw₀ lam₀ (rate₂ θ) m b - regimeCumIntensity sw₀ lam₀ (rate₂ θ) m a))
          = ∫ u in a..b, if regimeIdx sw₀ lam₀ u = m
              then W_in θ * (rate₁ θ m u + rate₂ θ m u) else 0 := fun m _ => by
      have hi1 := intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m)
        (hnn₁ θ m) (hbdd₁ θ m) a b
      have hi2 := intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m)
        (hnn₂ θ m) (hbdd₂ θ m) a b
      rw [regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m) (hbdd₁ θ m) a b,
        regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m) (hbdd₂ θ m) a b,
        ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by split_ifs <;> ring
    have hint_m : ∀ m ∈ S, IntervalIntegrable (fun u => if regimeIdx sw₀ lam₀ u = m
        then W_in θ * (rate₁ θ m u + rate₂ θ m u) else 0) volume a b := fun m _ =>
      (((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m)
        (hnn₁ θ m) (hbdd₁ θ m) a b).add
       (intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m)
        (hnn₂ θ m) (hbdd₂ θ m) a b)).const_mul (W_in θ)).congr
        fun _ _ => by split_ifs <;> ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_m]
    have hsum_int : IntegrableOn (fun u => ∑ m ∈ S, if regimeIdx sw₀ lam₀ u = m
        then W_in θ * (rate₁ θ m u + rate₂ θ m u) else 0) (Set.Ioc a b) volume := by
      have h1 : IntervalIntegrable (fun u => ∑ m ∈ S, if regimeIdx sw₀ lam₀ u = m
          then W_in θ * (rate₁ θ m u + rate₂ θ m u) else 0) volume a b := by
        convert IntervalIntegrable.sum S hint_m using 1; funext u; rw [Finset.sum_apply]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h1
    rw [intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hsum_int (Eventually.of_forall fun u =>
        Finset.sum_nonneg fun m _ => by
          split_ifs
          · exact mul_nonneg (hWi_nn θ) (add_nonneg (hnn₁ θ m u) (hnn₂ θ m u))
          · exact le_rfl)]
    refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun u hu => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have hmem : regimeIdx sw₀ lam₀ u ∈ S :=
      Finset.mem_Icc.mpr ⟨regimeIdx_mono (hsw_mono θ₀) (hlam_nn θ₀) hu.1.le,
        regimeIdx_mono (hsw_mono θ₀) (hlam_nn θ₀) hu.2⟩
    rw [Finset.sum_ite_eq S (regimeIdx sw₀ lam₀ u), ite_eq_left hmem]
    exact hRu_le θ _ u
  exact (lintegral_mono hper_uh).trans
    (weighted_tonelli_regime_le P_h (hsw_mono θ₀) (hlam_nn θ₀) hbW hEr hRu_only hRu_m hRu_int v_h)

end WeightedSwitchedCoxRandomTime

end Unisono.Solutions.Tight
