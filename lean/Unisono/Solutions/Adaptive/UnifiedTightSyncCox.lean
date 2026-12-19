/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightDevSharp

/-!
# Truncated Full-Prior Network Sync Disturbance Moments & `beaconWait` Suprema (`UnifiedTightSyncCox`)

Pure `UnifiedWorld` probability and moment bounds for quiet-probe network sync excess RTT
truncated on the algorithm's RTT gate `{baseRtt i j ≤ B}` (100% parametric in `B` and cell width
`W` — zero hardcoded algorithm constants):

1. **Section 1 (`TruncatedMacroAndVolHelpers`):**
   - `sigmoid_le_exp_pow` (`sigmoid x ≤ exp (α * x)` for `α ∈ [0, 1]`),
   - Taylor bounds `exp_neg_le_six_div_cube` and `exp_neg_le_24_div_pow4`,
   - Sharp `exp(vol)` & `exp(2 * vol)` Gaussian bounds (`fpVolExpPow`),
   - `unified_baseRtt_trunc_xiPairNet_exp_le` (`≤ 2 * fpTruncXiNetExp α B`) and
     `lintegral_hyper_trunc_xiPairNet_mul_indep`,
   - Exact `txNicBase + rxNicBase = (1/2) * hostNicScale` identity & truncated `L¹`/`L²` bounds,
   - Zero-threshold global clock-drift vs `baseRtt` (`hrtt0`) failure probability
     `unified_clockDrift_gt_baseRtt_prob_le` (`≤ fpClockDriftBaseRttBadProb Δ`).
2. **Section 2 (`SlowNetworkDelayWindowBounds`):**
   - Exact first and second moment of `(1 + (regimeIdx b - regimeIdx a))` under `cellsLaw 1 (dirac 1)`
     (`lintegral_one_add_regimeSub_sq_eq`) and `unified_linkRegime_count_moments_eq`,
   - Generic regime-sum integral lemma `lintegral_unified_regime_sum_apply_le`,
   - Truncated `L¹` and `L²` bounds on `{baseRtt ≤ B}` for the `beaconWait` window supremum over any
     deterministic interval `[a, b]` of width `W` (`unified_beaconWaitWinSup_trunc_moments_le`).

(`dynBaseDelay` and jitter scale suprema live in `UnifiedTightSyncDelay.lean`; Cox disjoint-block
carryover and redrawn-jitter / packet-pass bounds live in `UnifiedTightSyncCoxTail.lean`.)
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog
  hasLaw_pausedPath_sub pairOf)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one continuous_tanh)
open Unisono.Solutions.Adaptive.Unified (
  lintegral_exp_of_hasLaw_gaussian hasLaw_hyperCoord_fp hasLaw_dynCoord_fp
  indepFun_hyper_of_disjoint lintegral_unified_fst lintegral_unified_regimeExp_eq
  hasLaw_unified_hyperCoord hasLaw_unified_dynCoord
  indepFun_unified_hyperCoord indepFun_unified_dynCoord
  sigmoid_le_exp gaussianReal_Ioi_le_komatsuTail komatsuTail
  fpHostPausedLoad fpHostPausedRate fpHostPausedCvar
  fpMediumStormLoad fpMediumStormRate fpLinkPausedLoad fpLinkPausedRate
  fpOutageLoad fpOutageRate fpChannelStormLoad fpChannelStormRate
  fpMacHolLoad fpMacHolRate
  backlog_pos_imp_past_or_inc_or_window measure_iInter_inc_or_windowBacklog_eq_prod
  switchedCoxRaw_singleRegime_windowBacklog_pos_le switchedCox_backlog_gt_hybrid_le
  tsum_dyadic_chebyshev_tail_le switchedCoxRaw_sub_chernoff_le)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Truncated Macro Bounds, Volatility `exp(vol)` Integrals & `hrtt0` Bound -/

section TruncatedMacroAndVolHelpers

/-- Elementary fractional-power sigmoid bound: for any `α ∈ [0, 1]` and `x : ℝ`,
`sigmoid x ≤ exp (α * x)`. -/
theorem sigmoid_le_exp_pow {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (x : ℝ) :
    sigmoid x ≤ Real.exp (α * x) := by
  by_cases hx : 0 ≤ x
  · have hle1 : sigmoid x ≤ 1 := (sigmoid_lt_one x).le
    have hge1 : 1 ≤ Real.exp (α * x) := Real.one_le_exp (mul_nonneg h0 hx)
    exact hle1.trans hge1
  · push Not at hx
    have hle_exp : sigmoid x ≤ Real.exp x := sigmoid_le_exp x
    have hmul : x ≤ α * x := by nlinarith
    exact hle_exp.trans (Real.exp_le_exp.mpr hmul)

/-- Elementary Taylor bound `exp (-u) ≤ 6 / u^3` for all `u > 0`. -/
theorem exp_neg_le_six_div_cube {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 6 / u ^ 3 := by
  have h1 : u ^ 3 / 6 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.mul_one] at h
    have h1' : (0 : ℝ) ≤ 1 + u + u ^ 2 / 2 := by positivity
    have hfact : ((1 * 1 * 2 * 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfact] at h
    linarith
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu 3)]
  linarith

/-- Elementary Taylor bound `exp (-u) ≤ 24 / u^4` for all `u > 0`. -/
theorem exp_neg_le_24_div_pow4 {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 24 / u ^ 4 := by
  have h1 : u ^ 4 / 24 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu.le 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.mul_one] at h
    have h1' : (0 : ℝ) ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by positivity
    have hfact3 : ((1 * 1 * 2 * 3 : ℕ) : ℝ) = 6 := by norm_num
    have hfact4 : ((1 * 1 * 2 * 3 * 4 : ℕ) : ℝ) = 24 := by norm_num
    rw [hfact3, hfact4] at h
    linarith
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu 4)]
  linarith

/-- Closed-form sharp upper bound on `E[exp (k * sigmoid (-1/2 + (1/2) * Z))]` for `Z ~ N(0, 1)`
and `k ≥ 0` via 4-interval step domination at `{0, 1, 2}` (`fpVolExpPow 2 ≈ 2.66`, `√ ≈ 1.63`;
`fpVolExpPow 1 ≈ 1.59`). -/
def fpVolExpPow (k : ℝ) : ℝ :=
  Real.exp (k * sigmoid (-1 / 2))
    + (Real.exp (k * sigmoid 0) - Real.exp (k * sigmoid (-1 / 2))) * (1 / 2)
    + (Real.exp (k * sigmoid (1 / 2)) - Real.exp (k * sigmoid 0)) * komatsuTail 1
    + (Real.exp k - Real.exp (k * sigmoid (1 / 2))) * komatsuTail 2

theorem fpVolExpPow_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ fpVolExpPow k := by
  unfold fpVolExpPow
  have hs0 : sigmoid (-1 / 2 : ℝ) ≤ sigmoid 0 := sigmoid_mono_sharp (by norm_num)
  have hs1 : sigmoid (0 : ℝ) ≤ sigmoid (1 / 2) := sigmoid_mono_sharp (by norm_num)
  have hs2 : sigmoid (1 / 2 : ℝ) ≤ 1 := (sigmoid_lt_one _).le
  have h1 : Real.exp (k * sigmoid (-1 / 2)) ≤ Real.exp (k * sigmoid 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs0 hk)
  have h2 : Real.exp (k * sigmoid 0) ≤ Real.exp (k * sigmoid (1 / 2)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs1 hk)
  have h3 : Real.exp (k * sigmoid (1 / 2)) ≤ Real.exp k :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hk1 := komatsuTail_nonneg 1
  have hk2 := komatsuTail_nonneg 2
  have he0 := (Real.exp_pos (k * sigmoid (-1 / 2))).le
  nlinarith

/-- Sharp Gaussian expectation bound for bounded-volatility factor `exp (k * sigmoid (-1/2 + z/2))`. -/
theorem lintegral_exp_mul_vol_gaussian_le {k : ℝ} (hk : 0 ≤ k) :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (k * sigmoid (-1 / 2 + (1 / 2) * z))) ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal (fpVolExpPow k) := by
  have hs0 : sigmoid (-1 / 2 : ℝ) ≤ sigmoid 0 := sigmoid_mono_sharp (by norm_num)
  have hs1 : sigmoid (0 : ℝ) ≤ sigmoid (1 / 2) := sigmoid_mono_sharp (by norm_num)
  have hs2 : sigmoid (1 / 2 : ℝ) ≤ 1 := (sigmoid_lt_one _).le
  set a0 := Real.exp (k * sigmoid (-1 / 2))
  set a1 := Real.exp (k * sigmoid 0)
  set a2 := Real.exp (k * sigmoid (1 / 2))
  set a3 := Real.exp k
  have ha01 : a0 ≤ a1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs0 hk)
  have ha12 : a1 ≤ a2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs1 hk)
  have ha23 : a2 ≤ a3 := Real.exp_le_exp.mpr (by nlinarith)
  have hpt : ∀ z : ℝ,
      ENNReal.ofReal (Real.exp (k * sigmoid (-1 / 2 + (1 / 2) * z)))
        ≤ ENNReal.ofReal a0
          + (Set.Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (a1 - a0)) z
          + (Set.Ioi (1 : ℝ)).indicator (fun _ => ENNReal.ofReal (a2 - a1)) z
          + (Set.Ioi (2 : ℝ)).indicator (fun _ => ENNReal.ofReal (a3 - a2)) z := fun z => by
    by_cases hz2 : 2 < z
    · have hz1 : 1 < z := by linarith
      have hz0 : 0 < z := by linarith
      rw [Set.indicator_of_mem hz0, Set.indicator_of_mem hz1, Set.indicator_of_mem hz2,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr ha01),
        ← ENNReal.ofReal_add (by linarith [Real.exp_pos (k * sigmoid (-1 / 2))]) (sub_nonneg.mpr ha12),
        ← ENNReal.ofReal_add (by linarith [Real.exp_pos (k * sigmoid (-1 / 2))]) (sub_nonneg.mpr ha23)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : Real.exp (k * sigmoid (-1 / 2 + (1 / 2) * z)) ≤ a3 :=
        Real.exp_le_exp.mpr (by nlinarith [(sigmoid_lt_one (-1 / 2 + (1 / 2) * z)).le])
      dsimp only [a0, a1, a2, a3] at hle ⊢; linarith
    · by_cases hz1 : 1 < z
      · have hz0 : 0 < z := by linarith
        rw [Set.indicator_of_mem hz0, Set.indicator_of_mem hz1, Set.indicator_of_notMem hz2, add_zero,
          ← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr ha01),
          ← ENNReal.ofReal_add (by linarith [Real.exp_pos (k * sigmoid (-1 / 2))]) (sub_nonneg.mpr ha12)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : Real.exp (k * sigmoid (-1 / 2 + (1 / 2) * z)) ≤ a2 :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (sigmoid_mono_sharp (by linarith)) hk)
        dsimp only [a0, a1, a2] at hle ⊢; linarith
      · by_cases hz0 : 0 < z
        · rw [Set.indicator_of_mem hz0, Set.indicator_of_notMem hz1, Set.indicator_of_notMem hz2,
            add_zero, add_zero, ← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr ha01)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle : Real.exp (k * sigmoid (-1 / 2 + (1 / 2) * z)) ≤ a1 :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (sigmoid_mono_sharp (by linarith)) hk)
          dsimp only [a0, a1] at hle ⊢; linarith
        · rw [Set.indicator_of_notMem hz0, Set.indicator_of_notMem hz1, Set.indicator_of_notMem hz2,
            add_zero, add_zero, add_zero]
          refine ENNReal.ofReal_le_ofReal ?_
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (sigmoid_mono_sharp (by linarith)) hk)
  refine (lintegral_mono hpt).trans ?_
  have hm0 : Measurable fun z : ℝ =>
      ENNReal.ofReal a0 + (Set.Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (a1 - a0)) z :=
    Measurable.add (f := fun _ : ℝ => ENNReal.ofReal a0)
      (g := (Set.Ioi (0 : ℝ)).indicator fun _ => ENNReal.ofReal (a1 - a0))
      measurable_const (measurable_const.indicator measurableSet_Ioi)
  have hm1 : Measurable fun z : ℝ =>
      (ENNReal.ofReal a0 + (Set.Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal (a1 - a0)) z)
        + (Set.Ioi (1 : ℝ)).indicator (fun _ => ENNReal.ofReal (a2 - a1)) z :=
    Measurable.add hm0 (measurable_const.indicator measurableSet_Ioi)
  rw [lintegral_add_left hm1, lintegral_add_left hm0, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const measurableSet_Ioi,
    lintegral_indicator_const measurableSet_Ioi,
    lintegral_indicator_const measurableSet_Ioi]
  have ht0 := gaussianReal_Ioi_zero_le_half
  have ht1 := gaussianReal_Ioi_le_komatsuTail 1
  have ht2 := gaussianReal_Ioi_le_komatsuTail 2
  refine (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht0 zero_le))
    (mul_le_mul_of_nonneg_left ht1 zero_le)) (mul_le_mul_of_nonneg_left ht2 zero_le)).trans_eq ?_
  have hk1 := komatsuTail_nonneg 1
  have hk2 := komatsuTail_nonneg 2
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr ha01),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr ha12),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr ha23),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rfl

/-- Exact truncated exponential moment of `xiPairNet i j = max (xiNet i) (xiNet j)` on
`{baseRtt i j ≤ B}` (`i ≠ j`, `0 ≤ α`): `≤ 2 * fpTruncXiNetExp α B`. -/
theorem unified_baseRtt_trunc_xiPairNet_exp_le [DecidableEq H] {i j : H} (hij : i ≠ j)
    (α B : ℝ) :
    ∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiPairNet (extractHyper θ') i j))) θ
        ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * fpTruncXiNetExp α B) := by
  have hpt : ∀ θ : HyperSpace H R,
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiPairNet (extractHyper θ') i j))) θ
      ≤ ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ') i))) θ
        + ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ') j))) θ :=
    fun θ => by
      by_cases hB : PathSample.baseRtt (extractHyper θ) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB, Set.indicator_of_mem hB]
        unfold PathSample.xiPairNet
        rcases le_total (PathSample.xiNet (extractHyper θ) i) (PathSample.xiNet (extractHyper θ) j)
            with hle | hle
        · rw [max_eq_right hle]; exact le_add_self
        · rw [max_eq_left hle]; exact le_self_add
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB, Set.indicator_of_notMem hB,
          add_zero]
  have hmRtt : Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
    have hrew : (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j)
        = fun θ => Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
              ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (7 / 20) * θ (.xiPairRoute (pairOf i j hij)))
          + (7 / 20) * θ (.pairBaseRttG (pairOf i j hij))) := funext fun θ => by
      unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
      rw [dite_eq_right hij]; rfl
    rw [hrew]; fun_prop
  have hmXi : ∀ h : H, Measurable fun θ : HyperSpace H R =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ') h))) θ :=
    fun h => by
      refine (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ?_))).indicator (measurableSet_le hmRtt measurable_const)
      unfold PathSample.xiNet extractHyper extractHyperCoord; fun_prop
  calc _ ≤ ∫⁻ θ : HyperSpace H R,
          (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ') i))) θ
            + ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ') j))) θ)
          ∂hyperMeasure := lintegral_mono hpt
    _ = (∫⁻ θ, ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ') i))) θ
            ∂hyperMeasure)
          + (∫⁻ θ, ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ') j))) θ
            ∂hyperMeasure) := lintegral_add_left (hmXi i) _
    _ ≤ ENNReal.ofReal (fpTruncXiNetExp α B) + ENNReal.ofReal (fpTruncXiNetExp α B) :=
          add_le_add (unified_baseRtt_trunc_xiNet_exp_le hij (Or.inl rfl) α B)
            (unified_baseRtt_trunc_xiNet_exp_le hij (Or.inr rfl) α B)
    _ = ENNReal.ofReal (2 * fpTruncXiNetExp α B) := by
          rw [← ENNReal.ofReal_add (fpTruncXiNetExp_nonneg α B) (fpTruncXiNetExp_nonneg α B),
            two_mul]

/-- Helper: product of `1_{baseRtt i j ≤ B} * exp (α * xiPairNet i j)` with an independent
hyperprior nonnegative function `f` depending on a set `T` disjoint from `baseRtt`'s coordinates. -/
theorem lintegral_hyper_trunc_xiPairNet_mul_indep [DecidableEq H] {i j : H} (hij : i ≠ j)
    (α B : ℝ)
    {T : Set (HyperCoord H R)}
    (hdisj : Disjoint ({.xiGlobalNet, .xiHostNet i, .xiHostNet j,
      .xiPairRoute (pairOf i j hij), .pairBaseRttG (pairOf i j hij)} : Set (HyperCoord H R)) T)
    {f : HyperSpace H R → ℝ≥0∞}
    (hf_only : ∃ f' : ((c : {c : HyperCoord H R // c ∈ T}) → c.1.Val) → ℝ≥0∞,
      Measurable f' ∧ ∀ θ, f θ = f' fun c => θ c.1)
    {C : ℝ≥0∞} (hf_int : ∫⁻ θ, f θ ∂hyperMeasure ≤ C) :
    ∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiPairNet (extractHyper θ') i j))) θ
          * f θ ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * fpTruncXiNetExp α B) * C := by
  obtain ⟨f', hf'_m, hf'_eq⟩ := hf_only
  set z := pairOf i j hij
  let S : Set (HyperCoord H R) :=
    {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .xiPairRoute z, .pairBaseRttG z}
  let g : HyperSpace H R → ℝ≥0∞ := fun θ =>
    ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
      (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiPairNet (extractHyper θ') i j))) θ
  let g' : ((c : {c : HyperCoord H R // c ∈ S}) → c.1.Val) → ℝ≥0∞ := fun u =>
    let xiI : ℝ := (4 / 5) * u ⟨.xiGlobalNet, by simp [S]⟩
      + (3 / 5) * u ⟨.xiHostNet i, by simp [S]⟩
    let xiJ : ℝ := (4 / 5) * u ⟨.xiGlobalNet, by simp [S]⟩
      + (3 / 5) * u ⟨.xiHostNet j, by simp [S]⟩
    let wn : ℝ := max xiI xiJ
    let bRtt : ℝ := Real.exp (Real.log (1 / 1000)
      + (7 / 5) * (wn + (7 / 20) * u ⟨.xiPairRoute z, by simp [S]⟩)
      + (7 / 20) * u ⟨.pairBaseRttG z, by simp [S]⟩)
    if bRtt ≤ B then ENNReal.ofReal (Real.exp (α * wn)) else 0
  have hg'_m : Measurable g' := by
    have hm_xiI : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S}) → c.1.Val) =>
        (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩ + (3 / 5) * u ⟨.xiHostNet i, by simp [S]⟩ := by
      fun_prop
    have hm_xiJ : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S}) → c.1.Val) =>
        (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩ + (3 / 5) * u ⟨.xiHostNet j, by simp [S]⟩ := by
      fun_prop
    have hm_wn : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S}) → c.1.Val) =>
        max ((4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩ + (3 / 5) * u ⟨.xiHostNet i, by simp [S]⟩)
            ((4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩ + (3 / 5) * u ⟨.xiHostNet j, by simp [S]⟩) :=
      hm_xiI.max hm_xiJ
    have hm_rtt : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S}) → c.1.Val) =>
        Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩
              + (3 / 5) * u ⟨.xiHostNet i, by simp [S]⟩)
              ((4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩
              + (3 / 5) * u ⟨.xiHostNet j, by simp [S]⟩)
            + (7 / 20) * u ⟨.xiPairRoute z, by simp [S]⟩)
          + (7 / 20) * u ⟨.pairBaseRttG z, by simp [S]⟩) :=
      Real.measurable_exp.comp (((measurable_const.add (measurable_const.mul
        (hm_wn.add (measurable_const.mul (measurable_pi_apply _))))).add
        (measurable_const.mul (measurable_pi_apply _))))
    exact Measurable.ite (measurableSet_le hm_rtt measurable_const)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hm_wn)))
      measurable_const
  have hg'_eq : ∀ θ : HyperSpace H R, g θ = g' fun c => θ c.1 := fun θ => by
    dsimp only [g, g']
    have hbr : PathSample.baseRtt (extractHyper θ) i j
        = Real.exp (Real.log (1 / 1000)
            + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
                ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
              + (7 / 20) * θ (.xiPairRoute z))
            + (7 / 20) * θ (.pairBaseRttG z)) := by
      unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
      rw [dite_eq_right hij]; rfl
    have hwn : PathSample.xiPairNet (extractHyper θ) i j
        = max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
            ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j)) := rfl
    by_cases hle : PathSample.baseRtt (extractHyper θ) i j ≤ B
    · have hle' : Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
              ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (7 / 20) * θ (.xiPairRoute z))
          + (7 / 20) * θ (.pairBaseRttG z)) ≤ B := hbr ▸ hle
      rw [Set.indicator_of_mem hle, hwn]
      simp only [hle', ↓reduceIte]
    · have hle' : ¬ Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
              ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (7 / 20) * θ (.xiPairRoute z))
          + (7 / 20) * θ (.pairBaseRttG z)) ≤ B := hbr ▸ hle
      rw [Set.indicator_of_notMem hle]
      simp only [hle', ↓reduceIte]
  have hind : IndepFun g f hyperMeasure :=
    indepFun_hyper_of_disjoint hdisj hg'_eq hf'_eq hg'_m hf'_m
  have hgm : Measurable g := by
    rw [show g = fun θ => g' fun c => θ c.1 from funext hg'_eq]
    exact hg'_m.comp (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)
  have hfm : Measurable f := by
    rw [show f = fun θ => f' fun c => θ c.1 from funext hf'_eq]
    exact hf'_m.comp (measurable_pi_iff.mpr fun c => measurable_pi_apply c.1)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hgm.aemeasurable hfm.aemeasurable).mp hind
  have h1 := lintegral_map' (μ := hyperMeasure) (measurable_fst.mul measurable_snd).aemeasurable
    (hgm.prodMk hfm).aemeasurable
  rw [hmap, lintegral_prod _ (measurable_fst.mul measurable_snd).aemeasurable] at h1
  dsimp only [Pi.mul_apply] at h1
  change ∫⁻ θ, g θ * f θ ∂hyperMeasure ≤ _
  rw [← h1]
  have hpull : ∀ x : ℝ≥0∞, ∫⁻ y : ℝ≥0∞, (x, y).1 * (x, y).2 ∂(hyperMeasure.map f)
      = x * ∫⁻ y : ℝ≥0∞, y ∂(hyperMeasure.map f) := fun x => lintegral_const_mul x measurable_id
  simp_rw [hpull]
  rw [lintegral_mul_const _ (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id),
    lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hgm.aemeasurable,
    lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hfm.aemeasurable]
  exact mul_le_mul' (unified_baseRtt_trunc_xiPairNet_exp_le hij α B) hf_int

/-- Exact NIC base-delay sum identity: `txNicBase h + rxNicBase h = (1 / 2) * hostNicScale h`. -/
theorem txNicBase_add_rxNicBase_eq (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) :
    PathSample.txNicBase θ ω h + PathSample.rxNicBase θ ω h
      = (1 / 2) * PathSample.hostNicScale θ h := by
  unfold PathSample.txNicBase PathSample.rxNicBase
  have hsig : sigmoid ((1 / 2) * ω (.hostNicSplitG h)) + sigmoid (-(1 / 2) * ω (.hostNicSplitG h))
      = 1 := by
    rw [show -(1 / 2 : ℝ) * ω (.hostNicSplitG h) = -((1 / 2) * ω (.hostNicSplitG h)) by ring]
    exact sigmoid_add_neg _
  calc (1 / 2) * PathSample.hostNicScale θ h * sigmoid ((1 / 2) * ω (.hostNicSplitG h))
        + (1 / 2) * PathSample.hostNicScale θ h * sigmoid (-(1 / 2) * ω (.hostNicSplitG h))
      = (1 / 2) * PathSample.hostNicScale θ h
          * (sigmoid ((1 / 2) * ω (.hostNicSplitG h))
            + sigmoid (-(1 / 2) * ω (.hostNicSplitG h))) := by ring
    _ = (1 / 2) * PathSample.hostNicScale θ h := by rw [hsig, mul_one]

/-- Closed-form truncated NIC base-delay `L¹` and `L²` bounds on `{baseRtt i j ≤ B}` for
`(txNicBase i + rxNicBase j + txNicBase j + rxNicBase i) / 2 = (hostNicScale i + hostNicScale j) / 4`. -/
def fpNicBasePairTruncL1 (B : ℝ) : ℝ :=
  (1 / 40000 : ℝ) * Real.exp (2 / 25) * fpTruncXiNetExp (1 / 2) B

def fpNicBasePairTruncSq (B : ℝ) : ℝ :=
  (1 / 40000 : ℝ) ^ 2 * Real.exp (8 / 25) * fpTruncXiNetExp 1 B

theorem fpNicBasePairTruncL1_nonneg (B : ℝ) : 0 ≤ fpNicBasePairTruncL1 B := by
  unfold fpNicBasePairTruncL1; have := fpTruncXiNetExp_nonneg (1 / 2) B; positivity

theorem fpNicBasePairTruncSq_nonneg (B : ℝ) : 0 ≤ fpNicBasePairTruncSq B := by
  unfold fpNicBasePairTruncSq; have := fpTruncXiNetExp_nonneg 1 B; positivity

private theorem unified_hostNicScale_pow_trunc_le [DecidableEq H] {i j h : H} (hij : i ≠ j)
    (hh : h = i ∨ h = j) (B : ℝ) (k : ℕ) :
    ∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((PathSample.hostNicScale (extractHyper θ') h) ^ k)) θ
        ∂hyperMeasure
      ≤ ENNReal.ofReal ((1 / 20000 : ℝ) ^ k
          * Real.exp (((k : ℝ) * (2 / 5)) ^ 2 / 2) * fpTruncXiNetExp ((k : ℝ) / 2) B) := by
  set z := pairOf i j hij
  have hpt : ∀ θ : HyperSpace H R,
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((PathSample.hostNicScale (extractHyper θ') h) ^ k)) θ
      = ENNReal.ofReal ((1 / 20000 : ℝ) ^ k)
        * (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal (Real.exp (((k : ℝ) / 2)
              * PathSample.xiNet (extractHyper θ') h))) θ
          * ENNReal.ofReal (Real.exp (((k : ℝ) * (2 / 5)) * θ (.hostNicScaleG h)))) := fun θ => by
    by_cases hB : PathSample.baseRtt (extractHyper θ) i j ≤ B
    · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold PathSample.hostNicScale PathSample.logNorm
      have hcoord : extractHyper θ (.hostNicScaleG h) = θ (.hostNicScaleG h) := rfl
      rw [hcoord, ← Real.exp_natCast_mul, ← Real.exp_add]
      have hlog : ((k : ℝ) * Real.log (1 / 20000 : ℝ)) = Real.log ((1 / 20000 : ℝ) ^ k) := by
        rw [Real.log_pow]
      have harg : (k : ℝ) * (Real.log (1 / 20000) + 1 / 2 * PathSample.xiNet (extractHyper θ) h
            + 2 / 5 * θ (.hostNicScaleG h))
          = Real.log ((1 / 20000 : ℝ) ^ k)
            + ((k : ℝ) / 2 * PathSample.xiNet (extractHyper θ) h
              + (k : ℝ) * (2 / 5) * θ (.hostNicScaleG h)) := by
        rw [← hlog]; ring
      rw [harg, Real.exp_add, Real.exp_log (by positivity)]
    · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB, zero_mul, mul_zero]
  simp_rw [hpt]
  let S : Set (HyperCoord H R) :=
    {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .xiPairRoute z, .pairBaseRttG z}
  let g : HyperSpace H R → ℝ≥0∞ := fun θ =>
    ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
      (fun θ' => ENNReal.ofReal (Real.exp (((k : ℝ) / 2) * PathSample.xiNet (extractHyper θ') h))) θ
  let f : HyperSpace H R → ℝ≥0∞ := fun θ =>
    ENNReal.ofReal (Real.exp (((k : ℝ) * (2 / 5)) * θ (.hostNicScaleG h)))
  have hdisj : Disjoint S ({.hostNicScaleG h} : Set (HyperCoord H R)) := by
    rw [Set.disjoint_singleton_right]; simp [S]
  have hfg : IndepFun g f hyperMeasure := by
    refine indepFun_hyper_of_disjoint hdisj
      (f' := fun u =>
        let xiI : ℝ := (4 / 5) * u ⟨.xiGlobalNet, by simp [S]⟩
          + (3 / 5) * u ⟨.xiHostNet i, by simp [S]⟩
        let xiJ : ℝ := (4 / 5) * u ⟨.xiGlobalNet, by simp [S]⟩
          + (3 / 5) * u ⟨.xiHostNet j, by simp [S]⟩
        let wn : ℝ := max xiI xiJ
        let xiH : ℝ := if h = i then xiI else xiJ
        let bRtt : ℝ := Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (wn + (7 / 20) * u ⟨.xiPairRoute z, by simp [S]⟩)
          + (7 / 20) * u ⟨.pairBaseRttG z, by simp [S]⟩)
        if bRtt ≤ B then ENNReal.ofReal (Real.exp (((k : ℝ) / 2) * xiH)) else 0)
      (g' := fun v => ENNReal.ofReal (Real.exp (((k : ℝ) * (2 / 5))
        * v ⟨.hostNicScaleG h, rfl⟩))) ?_ (fun _ => rfl) ?_ (by fun_prop)
    · intro θ; dsimp only [g]
      have hxiH : PathSample.xiNet (extractHyper θ) h
          = if h = i then (4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i)
            else (4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j) := by
        rcases hh with hhi | hhj
        · rw [hhi]; simp only [↓reduceIte]; rfl
        · rw [hhj]; simp only [Ne.symm hij, ↓reduceIte]; rfl
      have hbr : PathSample.baseRtt (extractHyper θ) i j
          = Real.exp (Real.log (1 / 1000)
              + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
                  ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
                + (7 / 20) * θ (.xiPairRoute z))
              + (7 / 20) * θ (.pairBaseRttG z)) := by
        unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
        rw [dite_eq_right hij]; rfl
      by_cases hle : PathSample.baseRtt (extractHyper θ) i j ≤ B
      · have hle' : Real.exp (Real.log (1 / 1000)
            + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
                ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
              + (7 / 20) * θ (.xiPairRoute z))
            + (7 / 20) * θ (.pairBaseRttG z)) ≤ B := hbr ▸ hle
        rw [Set.indicator_of_mem hle, hxiH]
        simp only [hle', ↓reduceIte]
      · have hle' : ¬ Real.exp (Real.log (1 / 1000)
            + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
                ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
              + (7 / 20) * θ (.xiPairRoute z))
            + (7 / 20) * θ (.pairBaseRttG z)) ≤ B := hbr ▸ hle
        rw [Set.indicator_of_notMem hle]
        simp only [hle', ↓reduceIte]
    · have hm_xiI : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S}) → c.1.Val) =>
          (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩ + (3 / 5) * u ⟨.xiHostNet i, by simp [S]⟩ := by
        fun_prop
      have hm_xiJ : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S}) → c.1.Val) =>
          (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩ + (3 / 5) * u ⟨.xiHostNet j, by simp [S]⟩ := by
        fun_prop
      have hm_wn := hm_xiI.max hm_xiJ
      have hm_xiH : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S}) → c.1.Val) =>
          if h = i then (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩ + (3 / 5) * u ⟨.xiHostNet i, by simp [S]⟩
          else (4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩ + (3 / 5) * u ⟨.xiHostNet j, by simp [S]⟩ := by
        by_cases hhi : h = i
        · simp only [hhi, ↓reduceIte]; exact hm_xiI
        · simp only [hhi, ↓reduceIte]; exact hm_xiJ
      have hm_rtt : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ S}) → c.1.Val) =>
          Real.exp (Real.log (1 / 1000)
            + (7 / 5) * (max ((4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩
                + (3 / 5) * u ⟨.xiHostNet i, by simp [S]⟩)
                ((4 / 5 : ℝ) * u ⟨.xiGlobalNet, by simp [S]⟩
                + (3 / 5) * u ⟨.xiHostNet j, by simp [S]⟩)
              + (7 / 20) * u ⟨.xiPairRoute z, by simp [S]⟩)
            + (7 / 20) * u ⟨.pairBaseRttG z, by simp [S]⟩) :=
        Real.measurable_exp.comp (((measurable_const.add (measurable_const.mul
          (hm_wn.add (measurable_const.mul (measurable_pi_apply _))))).add
          (measurable_const.mul (measurable_pi_apply _))))
      exact Measurable.ite (measurableSet_le hm_rtt measurable_const)
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hm_xiH)))
        measurable_const
  have hgm : Measurable g := by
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
    refine (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ?_))).indicator (measurableSet_le hmRtt measurable_const)
    unfold PathSample.xiNet extractHyper extractHyperCoord; fun_prop
  have hfm : Measurable f := by dsimp only [f]; fun_prop
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hgm.aemeasurable hfm.aemeasurable).mp hfg
  have h1 := lintegral_map' (μ := hyperMeasure) (measurable_fst.mul measurable_snd).aemeasurable
    (hgm.prodMk hfm).aemeasurable
  rw [hmap, lintegral_prod _ (measurable_fst.mul measurable_snd).aemeasurable] at h1
  dsimp only [Pi.mul_apply] at h1
  have hprod : ∫⁻ θ, g θ * f θ ∂hyperMeasure = (∫⁻ θ, g θ ∂hyperMeasure) * (∫⁻ θ, f θ ∂hyperMeasure) := by
    rw [← h1]
    have hpull : ∀ x : ℝ≥0∞, ∫⁻ y : ℝ≥0∞, (x, y).1 * (x, y).2 ∂(hyperMeasure.map f)
        = x * ∫⁻ y : ℝ≥0∞, y ∂(hyperMeasure.map f) := fun x => lintegral_const_mul x measurable_id
    simp_rw [hpull]
    rw [lintegral_mul_const _ (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id),
      lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hgm.aemeasurable,
      lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hfm.aemeasurable]
  rw [hprod, lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.hostNicScaleG h))
    ((k : ℝ) * (2 / 5))]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (unified_baseRtt_trunc_xiNet_exp_le hij hh ((k : ℝ) / 2) B) zero_le)
    zero_le).trans_eq ?_
  have hnn := fpTruncXiNetExp_nonneg ((k : ℝ) / 2) B
  rw [← ENNReal.ofReal_mul hnn, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Truncated `L¹` bound on `((txNicBase i + rxNicBase j) + (txNicBase j + rxNicBase i)) / 2`
over `{baseRtt i j ≤ B}`. -/
theorem unified_nicBasePair_trunc_L1_le [DecidableEq H] {i j : H} (hij : i ≠ j) (B : ℝ) :
    ∫⁻ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
          (fun p' => ENNReal.ofReal
            (((PathSample.txNicBase (extractHyper p'.1) (extractDyn p'.2) i
                + PathSample.rxNicBase (extractHyper p'.1) (extractDyn p'.2) j)
              + (PathSample.txNicBase (extractHyper p'.1) (extractDyn p'.2) j
                + PathSample.rxNicBase (extractHyper p'.1) (extractDyn p'.2) i)) / 2)) p
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpNicBasePairTruncL1 B) := by
  have hrew : ∀ p : UnifiedSpace H R,
      ((PathSample.txNicBase (extractHyper p.1) (extractDyn p.2) i
          + PathSample.rxNicBase (extractHyper p.1) (extractDyn p.2) j)
        + (PathSample.txNicBase (extractHyper p.1) (extractDyn p.2) j
          + PathSample.rxNicBase (extractHyper p.1) (extractDyn p.2) i)) / 2
      = (1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper p.1) i
        + (1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper p.1) j := fun p => by
    have hi := txNicBase_add_rxNicBase_eq (extractHyper p.1) (extractDyn p.2) i
    have hj := txNicBase_add_rxNicBase_eq (extractHyper p.1) (extractDyn p.2) j
    linarith
  simp_rw [hrew]
  have hmRtt : Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j)
        = fun θ => Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
              ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (7 / 20) * θ (.xiPairRoute (pairOf i j hij)))
          + (7 / 20) * θ (.pairBaseRttG (pairOf i j hij))) := funext fun θ => by
      unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
      rw [dite_eq_right hij]; rfl
    rw [h1]; fun_prop
  have hmNic : ∀ h : H, Measurable fun θ : HyperSpace H R =>
      PathSample.hostNicScale (extractHyper θ) h := fun h => by
    unfold PathSample.hostNicScale PathSample.logNorm PathSample.xiNet
      extractHyper extractHyperCoord
    fun_prop
  have hfst := lintegral_unified_fst (H := H) (R := R)
    (f := fun θ : HyperSpace H R =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper θ') i
          + (1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper θ') j)) θ)
    ((ENNReal.measurable_ofReal.comp ((measurable_const.mul (hmNic i)).add
      (measurable_const.mul (hmNic j)))).indicator (measurableSet_le hmRtt measurable_const))
  change ∫⁻ p : UnifiedSpace H R,
      (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper θ') i
          + (1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper θ') j)) p.1) ∂unifiedMeasure ≤ _
  rw [hfst]
  have hsplit : ∀ θ : HyperSpace H R,
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper θ') i
          + (1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper θ') j)) θ
      = ENNReal.ofReal (1 / 4)
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal ((PathSample.hostNicScale (extractHyper θ') i) ^ 1)) θ
        + ENNReal.ofReal (1 / 4)
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal ((PathSample.hostNicScale (extractHyper θ') j) ^ 1)) θ :=
    fun θ => by
      by_cases hB : PathSample.baseRtt (extractHyper θ) i j ≤ B
      · have hni : 0 ≤ PathSample.hostNicScale (extractHyper θ) i :=
          (PathSample.logNorm_pos _ _ _).le
        have hnj : 0 ≤ PathSample.hostNicScale (extractHyper θ) j :=
          (PathSample.logNorm_pos _ _ _).le
        rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB, Set.indicator_of_mem hB,
          pow_one, pow_one,
          ENNReal.ofReal_add (mul_nonneg (by norm_num) hni) (mul_nonneg (by norm_num) hnj),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB, Set.indicator_of_notMem hB,
          mul_zero, add_zero]
  simp_rw [hsplit]
  have hmI : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (1 / 4)
        * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal ((PathSample.hostNicScale (extractHyper θ') i) ^ 1)) θ :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp ((hmNic i).pow_const 1)).indicator
      (measurableSet_le hmRtt measurable_const))
  rw [lintegral_add_left hmI, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hi := unified_hostNicScale_pow_trunc_le (R := R) hij (Or.inl rfl) B 1
  have hj := unified_hostNicScale_pow_trunc_le (R := R) hij (Or.inr rfl) B 1
  refine (add_le_add (mul_le_mul_of_nonneg_left hi zero_le)
    (mul_le_mul_of_nonneg_left hj zero_le)).trans_eq ?_
  have hnn := fpTruncXiNetExp_nonneg (1 / 2) B
  rw [← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by simp only [Nat.cast_one, pow_one]; positivity)
      (by simp only [Nat.cast_one, pow_one]; positivity)]
  congr 1; unfold fpNicBasePairTruncL1; norm_num; ring

/-- Truncated `L²` bound on `(((txNicBase i + rxNicBase j) + (txNicBase j + rxNicBase i)) / 2)^2`
over `{baseRtt i j ≤ B}` (by `(a + b)^2 ≤ 2 a^2 + 2 b^2`). -/
theorem unified_nicBasePair_trunc_sq_le [DecidableEq H] {i j : H} (hij : i ≠ j) (B : ℝ) :
    ∫⁻ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
          (fun p' => ENNReal.ofReal
            ((((PathSample.txNicBase (extractHyper p'.1) (extractDyn p'.2) i
                  + PathSample.rxNicBase (extractHyper p'.1) (extractDyn p'.2) j)
                + (PathSample.txNicBase (extractHyper p'.1) (extractDyn p'.2) j
                  + PathSample.rxNicBase (extractHyper p'.1) (extractDyn p'.2) i)) / 2) ^ 2)) p
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpNicBasePairTruncSq B) := by
  have hpt : ∀ p : UnifiedSpace H R,
      ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
        (fun p' => ENNReal.ofReal
          ((((PathSample.txNicBase (extractHyper p'.1) (extractDyn p'.2) i
                + PathSample.rxNicBase (extractHyper p'.1) (extractDyn p'.2) j)
              + (PathSample.txNicBase (extractHyper p'.1) (extractDyn p'.2) j
                + PathSample.rxNicBase (extractHyper p'.1) (extractDyn p'.2) i)) / 2) ^ 2)) p
      ≤ ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal ((1 / 8 : ℝ)
            * (PathSample.hostNicScale (extractHyper θ') i) ^ 2
            + (1 / 8 : ℝ) * (PathSample.hostNicScale (extractHyper θ') j) ^ 2)) p.1 := fun p => by
    by_cases hB : PathSample.baseRtt (extractHyper p.1) i j ≤ B
    · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
      refine ENNReal.ofReal_le_ofReal ?_
      have hi := txNicBase_add_rxNicBase_eq (extractHyper p.1) (extractDyn p.2) i
      have hj := txNicBase_add_rxNicBase_eq (extractHyper p.1) (extractDyn p.2) j
      have hsq : ((1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper p.1) i
            + (1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper p.1) j) ^ 2
          ≤ (1 / 8 : ℝ) * (PathSample.hostNicScale (extractHyper p.1) i) ^ 2
            + (1 / 8 : ℝ) * (PathSample.hostNicScale (extractHyper p.1) j) ^ 2 := by
        nlinarith [sq_nonneg (PathSample.hostNicScale (extractHyper p.1) i
          - PathSample.hostNicScale (extractHyper p.1) j)]
      have heq : ((PathSample.txNicBase (extractHyper p.1) (extractDyn p.2) i
            + PathSample.rxNicBase (extractHyper p.1) (extractDyn p.2) j)
          + (PathSample.txNicBase (extractHyper p.1) (extractDyn p.2) j
            + PathSample.rxNicBase (extractHyper p.1) (extractDyn p.2) i)) / 2
          = (1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper p.1) i
            + (1 / 4 : ℝ) * PathSample.hostNicScale (extractHyper p.1) j := by linarith
      rw [heq]; exact hsq
    · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]
  have hmRtt : Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j)
        = fun θ => Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
              ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (7 / 20) * θ (.xiPairRoute (pairOf i j hij)))
          + (7 / 20) * θ (.pairBaseRttG (pairOf i j hij))) := funext fun θ => by
      unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
      rw [dite_eq_right hij]; rfl
    rw [h1]; fun_prop
  have hmNic : ∀ h : H, Measurable fun θ : HyperSpace H R =>
      PathSample.hostNicScale (extractHyper θ) h := fun h => by
    unfold PathSample.hostNicScale PathSample.logNorm PathSample.xiNet
      extractHyper extractHyperCoord
    fun_prop
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((1 / 8 : ℝ) * (PathSample.hostNicScale (extractHyper θ') i) ^ 2
          + (1 / 8 : ℝ) * (PathSample.hostNicScale (extractHyper θ') j) ^ 2)) θ)
      ((ENNReal.measurable_ofReal.comp ((measurable_const.mul ((hmNic i).pow_const 2)).add
        (measurable_const.mul ((hmNic j).pow_const 2)))).indicator
        (measurableSet_le hmRtt measurable_const))]
  have hsplit : ∀ θ : HyperSpace H R,
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal ((1 / 8 : ℝ) * (PathSample.hostNicScale (extractHyper θ') i) ^ 2
          + (1 / 8 : ℝ) * (PathSample.hostNicScale (extractHyper θ') j) ^ 2)) θ
      = ENNReal.ofReal (1 / 8)
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal ((PathSample.hostNicScale (extractHyper θ') i) ^ 2)) θ
        + ENNReal.ofReal (1 / 8)
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal ((PathSample.hostNicScale (extractHyper θ') j) ^ 2)) θ :=
    fun θ => by
      by_cases hB : PathSample.baseRtt (extractHyper θ) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB, Set.indicator_of_mem hB,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB, Set.indicator_of_notMem hB,
          mul_zero, add_zero]
  simp_rw [hsplit]
  have hmI : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (1 / 8)
        * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal ((PathSample.hostNicScale (extractHyper θ') i) ^ 2)) θ :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp ((hmNic i).pow_const 2)).indicator
      (measurableSet_le hmRtt measurable_const))
  rw [lintegral_add_left hmI, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hi := unified_hostNicScale_pow_trunc_le (R := R) hij (Or.inl rfl) B 2
  have hj := unified_hostNicScale_pow_trunc_le (R := R) hij (Or.inr rfl) B 2
  refine (add_le_add (mul_le_mul_of_nonneg_left hi zero_le)
    (mul_le_mul_of_nonneg_left hj zero_le)).trans_eq ?_
  have hnn := fpTruncXiNetExp_nonneg 1 B
  rw [← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num; positivity) (by norm_num; positivity)]
  congr 1; unfold fpNicBasePairTruncSq; norm_num; ring

/-- Zero-threshold closed-form global probability bound on the `hrtt0` clock-drift violation event
`hostPairClockRate dep p peer * exp (2 * maxClockLogRate) * Δ > baseRtt dep.sender peer`
(`≈ 0.0044` at `Δ = 0.11 s` — GLOBAL, NOT multiplied by `N_win`!). -/
def fpClockDriftBaseRttBadProb (Δ : ℝ) : ℝ :=
  4 * (1000 : ℝ) ^ 2 * Real.exp (8 * maxClockLogRate + 2 * baseRttLogVar)
    * fpHostLogRateSqSharp * Δ ^ 2

theorem fpClockDriftBaseRttBadProb_nonneg (Δ : ℝ) : 0 ≤ fpClockDriftBaseRttBadProb Δ := by
  unfold fpClockDriftBaseRttBadProb
  have := fpHostLogRateSqSharp_nonneg; positivity

/-- **Global `hrtt0` failure probability bound (`unified_clockDrift_gt_baseRtt_prob_le`):**
for `peer ≠ dep.sender` and any `Δ ≥ 0`,
`P(baseRtt dep.sender peer < hostPairClockRate dep p peer * exp (2 * κ) * Δ) ≤ fpClockDriftBaseRttBadProb Δ`. -/
theorem unified_clockDrift_gt_baseRtt_prob_le [DecidableEq H] (dep : Deployment H R)
    {peer : H} (hpeer : peer ≠ dep.sender) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    unifiedMeasure {p : UnifiedSpace H R |
        PathSample.baseRtt (extractHyper p.1) dep.sender peer
          < hostPairClockRate dep p peer * Real.exp (2 * maxClockLogRate) * Δ}
      ≤ ENNReal.ofReal (fpClockDriftBaseRttBadProb Δ) := by
  have hij : dep.sender ≠ peer := Ne.symm hpeer
  set z := pairOf dep.sender peer hij
  -- Pointwise Markov bound `1_{bRtt < rate * e2k * Δ} ≤ (rate * e2k * Δ)^2 * (1 / bRtt)^2`
  have hinv_bRtt : ∀ θ : HyperSpace H R,
      (PathSample.baseRtt (extractHyper θ) dep.sender peer)⁻¹ ^ 2
        ≤ (1000 : ℝ) ^ 2 * Real.exp (-2 * ((7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) dep.sender
            + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z))) := fun θ => by
    unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet
    rw [dite_eq_right hij]; dsimp only [z]
    rw [← Real.exp_neg, ← Real.exp_natCast_mul]; push_cast
    have hlog : Real.log ((1000 : ℝ) ^ 2) = -(2 : ℝ) * Real.log (1 / 1000 : ℝ) := by
      rw [Real.log_pow, show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.log_inv]; push_cast; ring
    have hmax : PathSample.xiNet (extractHyper θ) dep.sender
        ≤ max (PathSample.xiNet (extractHyper θ) dep.sender)
            (PathSample.xiNet (extractHyper θ) peer) := le_max_left _ _
    have hexp_le : (2 : ℝ) * -(Real.log (1 / 1000)
          + 7 / 5 * (max (PathSample.xiNet (extractHyper θ) dep.sender)
              (PathSample.xiNet (extractHyper θ) peer)
            + 7 / 20 * θ (.xiPairRoute z)) + 7 / 20 * θ (.pairBaseRttG z))
        ≤ Real.log ((1000 : ℝ) ^ 2)
          + -2 * ((7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) dep.sender
            + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)) := by
      rw [hlog]; linarith
    exact (Real.exp_le_exp.mpr hexp_le).trans_eq (by rw [Real.exp_add, Real.exp_log (by norm_num)])
  -- Notice `hostPairClockRate` uses ONLY clock coordinates (hyper + dyn), disjoint from `baseRtt`'s!
  let S_clk : Set (HyperCoord H R) :=
    {.hostSkewScaleG dep.sender, .hostSkewScaleG peer,
     .hostWanderAmpG dep.sender 0, .hostWanderAmpG dep.sender 1,
     .hostWanderAmpG peer 0, .hostWanderAmpG peer 1}
  let T_rtt : Set (HyperCoord H R) :=
    {.xiGlobalNet, .xiHostNet dep.sender, .xiPairRoute z, .pairBaseRttG z}
  have hdisj : Disjoint S_clk T_rtt := by
    rw [Set.disjoint_left]; intro c hc
    simp only [S_clk, T_rtt, Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  let fClk : UnifiedSpace H R → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((hostPairClockRate dep p peer) ^ 2)
  let fRtt : HyperSpace H R → ℝ≥0∞ := fun θ =>
    ENNReal.ofReal (Real.exp (-2 * ((7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) dep.sender
      + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z))))
  have hpt : ∀ p : UnifiedSpace H R,
      ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) dep.sender peer
          < hostPairClockRate dep p' peer * Real.exp (2 * maxClockLogRate) * Δ}).indicator
        (fun _ => (1 : ℝ≥0∞)) p
      ≤ ENNReal.ofReal ((1000 : ℝ) ^ 2 * Real.exp (4 * maxClockLogRate) * Δ ^ 2)
          * (fClk p * fRtt p.1) := fun p => by
    by_cases hlt : PathSample.baseRtt (extractHyper p.1) dep.sender peer
        < hostPairClockRate dep p peer * Real.exp (2 * maxClockLogRate) * Δ
    · rw [Set.indicator_of_mem hlt]
      dsimp only [fClk, fRtt]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbr_pos : 0 < PathSample.baseRtt (extractHyper p.1) dep.sender peer := by
        unfold PathSample.baseRtt; rw [dite_eq_right hij]; exact PathSample.logNorm_pos _ _ _
      have h1 : (1 : ℝ) ≤ (hostPairClockRate dep p peer * Real.exp (2 * maxClockLogRate) * Δ) ^ 2
          * (PathSample.baseRtt (extractHyper p.1) dep.sender peer)⁻¹ ^ 2 := by
        rw [← mul_pow, ← div_eq_mul_inv, one_le_sq_iff_one_le_abs,
          abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hostPairClockRate_nonneg dep p peer)
            (Real.exp_pos _).le) hΔ) hbr_pos.le)]
        exact (one_le_div hbr_pos).mpr hlt.le
      have h2 := hinv_bRtt p.1
      have h3 := mul_le_mul_of_nonneg_left h2
        (sq_nonneg (hostPairClockRate dep p peer * Real.exp (2 * maxClockLogRate) * Δ))
      have he4 : Real.exp (2 * maxClockLogRate) ^ 2 = Real.exp (4 * maxClockLogRate) := by
        rw [← Real.exp_natCast_mul]; push_cast; congr 1; ring
      have heq : (hostPairClockRate dep p peer * Real.exp (2 * maxClockLogRate) * Δ) ^ 2
            * ((1000 : ℝ) ^ 2 * Real.exp (-2 * ((7 / 5 : ℝ) * PathSample.xiNet (extractHyper p.1) dep.sender
              + (49 / 100 : ℝ) * p.1 (.xiPairRoute z) + (7 / 20 : ℝ) * p.1 (.pairBaseRttG z))))
          = ((1000 : ℝ) ^ 2 * Real.exp (4 * maxClockLogRate) * Δ ^ 2)
            * ((hostPairClockRate dep p peer) ^ 2
              * Real.exp (-2 * ((7 / 5 : ℝ) * PathSample.xiNet (extractHyper p.1) dep.sender
                + (49 / 100 : ℝ) * p.1 (.xiPairRoute z) + (7 / 20 : ℝ) * p.1 (.pairBaseRttG z)))) := by
        rw [mul_pow, mul_pow, he4]; ring
      linarith
    · rw [Set.indicator_of_notMem hlt]; exact zero_le
  have hmeas_set : MeasurableSet {p : UnifiedSpace H R |
      PathSample.baseRtt (extractHyper p.1) dep.sender peer
        < hostPairClockRate dep p peer * Real.exp (2 * maxClockLogRate) * Δ} := by
    have hm1 : Measurable fun p : UnifiedSpace H R =>
        PathSample.baseRtt (extractHyper p.1) dep.sender peer := by
      have hrew : (fun p : UnifiedSpace H R => PathSample.baseRtt (extractHyper p.1) dep.sender peer)
          = fun p => Real.exp (Real.log (1 / 1000)
            + (7 / 5) * (max ((4 / 5) * p.1 .xiGlobalNet + (3 / 5) * p.1 (.xiHostNet dep.sender))
                ((4 / 5) * p.1 .xiGlobalNet + (3 / 5) * p.1 (.xiHostNet peer))
              + (7 / 20) * p.1 (.xiPairRoute z))
            + (7 / 20) * p.1 (.pairBaseRttG z)) := funext fun p => by
        unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
        rw [dite_eq_right hij]; rfl
      rw [hrew]; fun_prop
    have hm2 : Measurable fun p : UnifiedSpace H R => hostPairClockRate dep p peer := by
      unfold hostPairClockRate hostClockRateEnv PathSample.hostSkewScale PathSample.hostWanderAmp
        PathSample.logNorm extractHyper extractHyperCoord extractDyn extractDynCoord
      dsimp only; fun_prop
    exact measurableSet_lt hm1 ((hm2.mul measurable_const).mul measurable_const)
  have hfClk_m : Measurable fClk := by
    unfold fClk hostPairClockRate hostClockRateEnv PathSample.hostSkewScale PathSample.hostWanderAmp
      PathSample.logNorm extractHyper extractHyperCoord extractDyn extractDynCoord
    dsimp only; fun_prop
  have hfRtt_m : Measurable fRtt := by
    unfold fRtt PathSample.xiNet extractHyper extractHyperCoord
    fun_prop
  have hprod_sec : ∀ ω : DynSpace H R,
      ∫⁻ θ : HyperSpace H R, fClk (θ, ω) * fRtt θ ∂hyperMeasure
        = (∫⁻ θ : HyperSpace H R, fClk (θ, ω) ∂hyperMeasure)
          * (∫⁻ θ : HyperSpace H R, fRtt θ ∂hyperMeasure) := fun ω => by
    have hfClk_ω_m : Measurable fun θ : HyperSpace H R => fClk (θ, ω) :=
      hfClk_m.comp (measurable_id.prodMk measurable_const)
    have hind : IndepFun (fun θ : HyperSpace H R => fClk (θ, ω)) fRtt hyperMeasure := by
      refine indepFun_hyper_of_disjoint hdisj
        (f' := fun u => ENNReal.ofReal ((min tightSkewSlope
          (Real.exp (2 * maxClockLogRate)
            * ((|Real.exp (Real.log (3 / 200000) + (2 / 5) * u ⟨.hostSkewScaleG peer, by simp [S_clk]⟩)
                  * ω (.hostLogRateG peer)|
                + Real.exp (Real.log (1 / 200000) + (2 / 5) * u ⟨.hostWanderAmpG peer 0, by simp [S_clk]⟩)
                + Real.exp (Real.log (1 / 200000) + (2 / 5) * u ⟨.hostWanderAmpG peer 1, by simp [S_clk]⟩))
              + (|Real.exp (Real.log (3 / 200000) + (2 / 5) * u ⟨.hostSkewScaleG dep.sender, by simp [S_clk]⟩)
                  * ω (.hostLogRateG dep.sender)|
                + Real.exp (Real.log (1 / 200000) + (2 / 5) * u ⟨.hostWanderAmpG dep.sender 0, by simp [S_clk]⟩)
                + Real.exp (Real.log (1 / 200000) + (2 / 5) * u ⟨.hostWanderAmpG dep.sender 1, by simp [S_clk]⟩))))) ^ 2))
        (g' := fun v => ENNReal.ofReal (Real.exp (-2 * ((7 / 5 : ℝ)
          * ((4 / 5) * v ⟨.xiGlobalNet, by simp [T_rtt]⟩ + (3 / 5) * v ⟨.xiHostNet dep.sender, by simp [T_rtt]⟩)
          + (49 / 100 : ℝ) * v ⟨.xiPairRoute z, by simp [T_rtt]⟩
          + (7 / 20 : ℝ) * v ⟨.pairBaseRttG z, by simp [T_rtt]⟩))))
        (fun _ => rfl)
        (fun _ => rfl)
        (by fun_prop) (by fun_prop)
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hfClk_ω_m.aemeasurable hfRtt_m.aemeasurable).mp hind
    have h1 := lintegral_map' (μ := hyperMeasure) (measurable_fst.mul measurable_snd).aemeasurable
      (hfClk_ω_m.prodMk hfRtt_m).aemeasurable
    rw [hmap, lintegral_prod _ (measurable_fst.mul measurable_snd).aemeasurable] at h1
    dsimp only [Pi.mul_apply] at h1
    rw [← h1]
    have hpull : ∀ x : ℝ≥0∞, ∫⁻ y : ℝ≥0∞, (x, y).1 * (x, y).2 ∂(hyperMeasure.map fRtt)
        = x * ∫⁻ y : ℝ≥0∞, y ∂(hyperMeasure.map fRtt) := fun x => lintegral_const_mul x measurable_id
    simp_rw [hpull]
    rw [lintegral_mul_const _ (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id),
      lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hfClk_ω_m.aemeasurable,
      lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hfRtt_m.aemeasurable]
  have hprod : ∫⁻ p : UnifiedSpace H R, fClk p * fRtt p.1 ∂unifiedMeasure
      = (∫⁻ p : UnifiedSpace H R, fClk p ∂unifiedMeasure)
        * (∫⁻ θ : HyperSpace H R, fRtt θ ∂hyperMeasure) := by
    unfold unifiedMeasure
    rw [lintegral_prod_symm (fun p : UnifiedSpace H R => fClk p * fRtt p.1)
      (hfClk_m.mul (hfRtt_m.comp measurable_fst)).aemeasurable]
    simp_rw [hprod_sec]
    rw [lintegral_mul_const _ (Measurable.lintegral_prod_left hfClk_m),
      ← lintegral_prod_symm fClk hfClk_m.aemeasurable]
  have hClk_int : ∫⁻ p : UnifiedSpace H R, fClk p ∂unifiedMeasure
      ≤ ENNReal.ofReal (4 * Real.exp (4 * maxClockLogRate) * fpHostLogRateSqSharp) :=
    unified_hostPairClockRate_sq_sharp_le dep peer
  have hRtt_int : ∫⁻ θ, fRtt θ ∂hyperMeasure = ENNReal.ofReal (Real.exp (2 * baseRttLogVar)) := by
    -- Factor `fRtt` into 4 mutually independent standard-normal exponential factors
    let e1 : HyperSpace H R → ℝ≥0∞ := fun θ => ENNReal.ofReal (Real.exp ((-56 / 25 : ℝ) * θ .xiGlobalNet))
    let e2 : HyperSpace H R → ℝ≥0∞ := fun θ => ENNReal.ofReal (Real.exp ((-42 / 25 : ℝ) * θ (.xiHostNet dep.sender)))
    let e3 : HyperSpace H R → ℝ≥0∞ := fun θ => ENNReal.ofReal (Real.exp ((-49 / 50 : ℝ) * θ (.xiPairRoute z)))
    let e4 : HyperSpace H R → ℝ≥0∞ := fun θ => ENNReal.ofReal (Real.exp ((-7 / 10 : ℝ) * θ (.pairBaseRttG z)))
    have hfac : ∀ θ : HyperSpace H R, fRtt θ = e1 θ * (e2 θ * (e3 θ * e4 θ)) := fun θ => by
      dsimp only [fRtt, e1, e2, e3, e4]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2
      change -2 * (7 / 5 * ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet dep.sender))
          + 49 / 100 * θ (.xiPairRoute z) + 7 / 20 * θ (.pairBaseRttG z)) = _
      ring
    have hind_mul : ∀ {f1 f2 : HyperSpace H R → ℝ≥0∞}, Measurable f1 → Measurable f2 →
        IndepFun f1 f2 hyperMeasure →
        ∫⁻ θ, f1 θ * f2 θ ∂hyperMeasure = (∫⁻ θ, f1 θ ∂hyperMeasure) * (∫⁻ θ, f2 θ ∂hyperMeasure) := by
      intro f1 f2 hm1 hm2 hind
      have hmap := (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mp hind
      have h1 := lintegral_map' (μ := hyperMeasure) (measurable_fst.mul measurable_snd).aemeasurable
        (hm1.prodMk hm2).aemeasurable
      rw [hmap, lintegral_prod _ (measurable_fst.mul measurable_snd).aemeasurable] at h1
      dsimp only [Pi.mul_apply] at h1
      rw [← h1]
      have hpull : ∀ x : ℝ≥0∞, ∫⁻ y : ℝ≥0∞, (x, y).1 * (x, y).2 ∂(hyperMeasure.map f2)
          = x * ∫⁻ y : ℝ≥0∞, y ∂(hyperMeasure.map f2) := fun x => lintegral_const_mul x measurable_id
      simp_rw [hpull]
      rw [lintegral_mul_const _ (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id),
        lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hm1.aemeasurable,
        lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hm2.aemeasurable]
    have hm1 : Measurable e1 := by dsimp only [e1]; fun_prop
    have hm2 : Measurable e2 := by dsimp only [e2]; fun_prop
    have hm3 : Measurable e3 := by dsimp only [e3]; fun_prop
    have hm4 : Measurable e4 := by dsimp only [e4]; fun_prop
    have hI34 : IndepFun e3 e4 hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiPairRoute z}) (T := {.pairBaseRttG z})
        (by rw [Set.disjoint_singleton]; simp)
        (f' := fun u => ENNReal.ofReal (Real.exp ((-49 / 50 : ℝ) * u ⟨.xiPairRoute z, rfl⟩)))
        (g' := fun v => ENNReal.ofReal (Real.exp ((-7 / 10 : ℝ) * v ⟨.pairBaseRttG z, rfl⟩)))
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
    have hI2 : IndepFun e2 (fun θ => e3 θ * e4 θ) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiHostNet dep.sender})
        (T := {.xiPairRoute z, .pairBaseRttG z})
        (by rw [Set.disjoint_singleton_left]; simp)
        (f' := fun u => ENNReal.ofReal (Real.exp ((-42 / 25 : ℝ) * u ⟨.xiHostNet dep.sender, rfl⟩)))
        (g' := fun v => ENNReal.ofReal (Real.exp ((-49 / 50 : ℝ) * v ⟨.xiPairRoute z, by simp⟩))
          * ENNReal.ofReal (Real.exp ((-7 / 10 : ℝ) * v ⟨.pairBaseRttG z, by simp⟩)))
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
    have hI1 : IndepFun e1 (fun θ => e2 θ * (e3 θ * e4 θ)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiGlobalNet})
        (T := {.xiHostNet dep.sender, .xiPairRoute z, .pairBaseRttG z})
        (by rw [Set.disjoint_singleton_left]; simp)
        (f' := fun u => ENNReal.ofReal (Real.exp ((-56 / 25 : ℝ) * u ⟨.xiGlobalNet, rfl⟩)))
        (g' := fun v => ENNReal.ofReal (Real.exp ((-42 / 25 : ℝ) * v ⟨.xiHostNet dep.sender, by simp⟩))
          * (ENNReal.ofReal (Real.exp ((-49 / 50 : ℝ) * v ⟨.xiPairRoute z, by simp⟩))
            * ENNReal.ofReal (Real.exp ((-7 / 10 : ℝ) * v ⟨.pairBaseRttG z, by simp⟩))))
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
    have hm34 : Measurable fun θ : HyperSpace H R => e3 θ * e4 θ := hm3.mul hm4
    have hm234 : Measurable fun θ : HyperSpace H R => e2 θ * (e3 θ * e4 θ) := hm2.mul hm34
    simp_rw [hfac]
    rw [hind_mul hm1 hm234 hI1, hind_mul hm2 hm34 hI2, hind_mul hm3 hm4 hI34]
    rw [lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp .xiGlobalNet) (-56 / 25),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostNet dep.sender)) (-42 / 25),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiPairRoute z)) (-49 / 50),
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.pairBaseRttG z)) (-7 / 10),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2; unfold baseRttLogVar; norm_num
  calc unifiedMeasure {p : UnifiedSpace H R |
          PathSample.baseRtt (extractHyper p.1) dep.sender peer
            < hostPairClockRate dep p peer * Real.exp (2 * maxClockLogRate) * Δ}
      = ∫⁻ p : UnifiedSpace H R,
          ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) dep.sender peer
              < hostPairClockRate dep p' peer * Real.exp (2 * maxClockLogRate) * Δ}).indicator
            (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure := by
          rw [lintegral_indicator_const hmeas_set, one_mul]
    _ ≤ ∫⁻ p : UnifiedSpace H R,
          ENNReal.ofReal ((1000 : ℝ) ^ 2 * Real.exp (4 * maxClockLogRate) * Δ ^ 2)
            * (fClk p * fRtt p.1) ∂unifiedMeasure := lintegral_mono hpt
    _ = ENNReal.ofReal ((1000 : ℝ) ^ 2 * Real.exp (4 * maxClockLogRate) * Δ ^ 2)
          * ∫⁻ p : UnifiedSpace H R, fClk p * fRtt p.1 ∂unifiedMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((1000 : ℝ) ^ 2 * Real.exp (4 * maxClockLogRate) * Δ ^ 2)
          * (ENNReal.ofReal (4 * Real.exp (4 * maxClockLogRate) * fpHostLogRateSqSharp)
            * ENNReal.ofReal (Real.exp (2 * baseRttLogVar))) := by
          rw [hprod, hRtt_int]; gcongr
    _ = ENNReal.ofReal (fpClockDriftBaseRttBadProb Δ) := by
          have := fpHostLogRateSqSharp_nonneg
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; unfold fpClockDriftBaseRttBadProb
          have he8 : Real.exp (4 * maxClockLogRate) * Real.exp (4 * maxClockLogRate)
              * Real.exp (2 * baseRttLogVar)
              = Real.exp (8 * maxClockLogRate + 2 * baseRttLogVar) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc ((1000 : ℝ) ^ 2 * Real.exp (4 * maxClockLogRate) * Δ ^ 2)
                * ((4 * Real.exp (4 * maxClockLogRate) * fpHostLogRateSqSharp)
                  * Real.exp (2 * baseRttLogVar))
              = 4 * (1000 : ℝ) ^ 2 * (Real.exp (4 * maxClockLogRate) * Real.exp (4 * maxClockLogRate)
                  * Real.exp (2 * baseRttLogVar)) * fpHostLogRateSqSharp * Δ ^ 2 := by ring
            _ = _ := by rw [he8]

end TruncatedMacroAndVolHelpers

/-! ## Section 2: Truncated Slow-Delay Window Suprema (`beaconWait`, `dynBaseDelay`) & Jitter Scales -/

section SlowNetworkDelayWindowBounds

/-- Deterministic regime-sum upper bound on `beaconWait i j t` over `t ∈ [a, b]` (`a ≤ b`). -/
def beaconWaitWinSup (i j : H) (a b : Time) (p : UnifiedSpace H R) : ℝ :=
  let mLo := PathSample.linkRegime (extractHyper p.1) i j a
  let mHi := PathSample.linkRegime (extractHyper p.1) i j b
  PathSample.beaconPeriod (extractHyper p.1) i j
    * ∑ k ∈ Finset.range ((mHi - mLo).toNat + 1),
        PathSample.beaconAmp (extractHyper p.1) i j (mLo + (k : ℤ))

theorem beaconWaitWinSup_nonneg (i j : H) (a b : Time) (p : UnifiedSpace H R) :
    0 ≤ beaconWaitWinSup i j a b p := by
  unfold beaconWaitWinSup PathSample.beaconPeriod PathSample.beaconAmp
  exact mul_nonneg (PathSample.logNorm_pos _ _ _).le
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sigmoid_pos _).le)

/-- Pointwise domination: for every `t ∈ [a, b]`, `beaconWait i j t ≤ beaconWaitWinSup i j a b p`. -/
theorem beaconWait_le_winSup (i j : H) {a b t : Time} (hat : a ≤ t) (htb : t ≤ b)
    (p : UnifiedSpace H R) :
    PathSample.beaconWait (extractHyper p.1) (extractDyn p.2) i j t
      ≤ beaconWaitWinSup i j a b p := by
  unfold PathSample.beaconWait beaconWaitWinSup
  set mLo := PathSample.linkRegime (extractHyper p.1) i j a
  set m := PathSample.linkRegime (extractHyper p.1) i j t
  set mHi := PathSample.linkRegime (extractHyper p.1) i j b
  have hmLo : mLo ≤ m := by
    unfold mLo m PathSample.linkRegime regimeIdx
    exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left hat
      (PathSample.logNorm_pos _ _ _).le))
  have hmHi : m ≤ mHi := by
    unfold m mHi PathSample.linkRegime regimeIdx
    exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left htb
      (PathSample.logNorm_pos _ _ _).le))
  have hfr : 1 - Int.fract (t / PathSample.beaconPeriod (extractHyper p.1) i j
      + extractDyn p.2 (.linkBeaconPhaseU i j)) ≤ 1 := by
    linarith [Int.fract_nonneg (t / PathSample.beaconPeriod (extractHyper p.1) i j
      + extractDyn p.2 (.linkBeaconPhaseU i j))]
  have hamp_nn : 0 ≤ PathSample.beaconAmp (extractHyper p.1) i j m := by
    unfold PathSample.beaconAmp; exact mul_nonneg (by norm_num) (sigmoid_pos _).le
  have hper_nn : 0 ≤ PathSample.beaconPeriod (extractHyper p.1) i j :=
    (PathSample.logNorm_pos _ _ _).le
  have h1 : PathSample.beaconAmp (extractHyper p.1) i j m
        * PathSample.beaconPeriod (extractHyper p.1) i j
        * (1 - Int.fract (t / PathSample.beaconPeriod (extractHyper p.1) i j
            + extractDyn p.2 (.linkBeaconPhaseU i j)))
      ≤ PathSample.beaconPeriod (extractHyper p.1) i j
        * PathSample.beaconAmp (extractHyper p.1) i j m := by
    nlinarith [mul_nonneg hamp_nn hper_nn]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hper_nn)
  have hmem : (m - mLo).toNat ∈ Finset.range ((mHi - mLo).toNat + 1) := by
    rw [Finset.mem_range]; omega
  have hle := Finset.single_le_sum
    (f := fun k : ℕ => PathSample.beaconAmp (extractHyper p.1) i j (mLo + (k : ℤ)))
    (fun _ _ => by unfold PathSample.beaconAmp; exact mul_nonneg (by norm_num) (sigmoid_pos _).le)
    hmem
  have hidx : mLo + ((m - mLo).toNat : ℤ) = m := by omega
  rwa [hidx] at hle

/-- Closed-form expected link regime-switch factor `1 + E[linkSwRate] * W` and second-moment factor
`1 + 3 * E[linkSwRate] * W + E[linkSwRate^2] * W^2` on `[a, b]` of width `W = b - a ≥ 0`. -/
def fpLinkSwFactor1 (W : ℝ) : ℝ := 1 + fpHostSwRateMean * W

def fpLinkSwFactor2 (W : ℝ) : ℝ :=
  1 + 3 * fpHostSwRateMean * W + (1 / 300 : ℝ) ^ 2 * Real.exp 2 * W ^ 2

theorem fpLinkSwFactor1_nonneg {W : ℝ} (hW : 0 ≤ W) : 0 ≤ fpLinkSwFactor1 W := by
  unfold fpLinkSwFactor1; have := fpHostSwRateMean_nonneg; positivity

theorem fpLinkSwFactor2_nonneg {W : ℝ} (hW : 0 ≤ W) : 0 ≤ fpLinkSwFactor2 W := by
  unfold fpLinkSwFactor2; have := fpHostSwRateMean_nonneg; positivity

/-- Exact first and second moment of `1 + (regimeIdx (pausedPath c) lam b - regimeIdx (pausedPath c) lam a)`
under `cellsLaw 1 (Measure.dirac 1)`: equals `1 + lam * (b - a)` and
`1 + 3 * lam * (b - a) + (lam * (b - a))^2`. -/
theorem lintegral_one_add_regimeSub_sq_eq {lam a b : ℝ} (hlam : 0 ≤ lam) (hab : a ≤ b) :
    ∫⁻ c : Cells, ENNReal.ofReal
        ((1 + ((regimeIdx (pausedPath c) lam b - regimeIdx (pausedPath c) lam a : ℤ) : ℝ)) ^ 2)
        ∂cellsLaw 1 (Measure.dirac 1)
      = ENNReal.ofReal (1 + 3 * lam * (b - a) + (lam * (b - a)) ^ 2) := by
  have hl := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp)
    (mul_le_mul_of_nonneg_left hab hlam)
  rw [NNReal.coe_one, one_mul] at hl
  set μ0 := cellsLaw 1 (Measure.dirac (1 : ℝ))
  have hae_int : ∀ u : ℝ, ∀ᵐ c ∂μ0, ∃ k : ℤ, pausedPath c u = (k : ℝ) := fun u => by
    rcases le_total 0 u with hu | hu
    · have hl' := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp) hu
      rw [NNReal.coe_one, one_mul] at hl'
      have hcomp := Unisono.Spec.StreamingWorld.pauseLaw_dirac_one_compl_intRange
        (Real.toNNReal (u - 0))
      have hmeas : MeasurableSet (Set.range (Int.cast : ℤ → ℝ))ᶜ :=
        (Set.countable_range _).measurableSet.compl
      have hm : Measurable fun c : Cells => pausedPath c u - pausedPath c 0 :=
        (measurable_pausedPath u).sub (measurable_pausedPath 0)
      have h0 : μ0 {c | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)} = 0 := by
        have hset : {c : Cells | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)}
            = (fun c => pausedPath c u - pausedPath c 0) ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
          ext c; simp [pausedPath_zero, eq_comm]
        rw [hset, ← Measure.map_apply hm hmeas, hl'.map_eq]; exact hcomp
      exact ae_iff.mpr h0
    · have hl' := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) (by simp) hu
      rw [NNReal.coe_one, one_mul] at hl'
      have hcomp := Unisono.Spec.StreamingWorld.pauseLaw_dirac_one_compl_intRange
        (Real.toNNReal (0 - u))
      have hmeas : MeasurableSet (Set.range (Int.cast : ℤ → ℝ))ᶜ :=
        (Set.countable_range _).measurableSet.compl
      have hm : Measurable fun c : Cells => pausedPath c 0 - pausedPath c u :=
        (measurable_pausedPath 0).sub (measurable_pausedPath u)
      have h0 : μ0 {c | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)} = 0 := by
        have hset : {c : Cells | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)}
            = (fun c => pausedPath c 0 - pausedPath c u) ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
          ext c; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_range,
            pausedPath_zero, zero_sub]
          exact not_congr ⟨fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩,
            fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩⟩
        rw [hset, ← Measure.map_apply hm hmeas, hl'.map_eq]; exact hcomp
      exact ae_iff.mpr h0
  have hae : ∀ᵐ c ∂μ0,
      ((1 + ((regimeIdx (pausedPath c) lam b - regimeIdx (pausedPath c) lam a : ℤ) : ℝ)) ^ 2)
        = (1 + (pausedPath c (lam * b) - pausedPath c (lam * a))) ^ 2 := by
    filter_upwards [hae_int (lam * a), hae_int (lam * b)] with c ⟨ka, hka⟩ ⟨kb, hkb⟩
    unfold regimeIdx; rw [hka, hkb, Int.floor_intCast, Int.floor_intCast]; push_cast; rfl
  rw [lintegral_congr_ae (hae.mono fun c hc => by rw [hc])]
  have hm : Measurable fun c : Cells => pausedPath c (lam * b) - pausedPath c (lam * a) :=
    (measurable_pausedPath _).sub (measurable_pausedPath _)
  have hmap := lintegral_map (μ := μ0)
    (f := fun x : ℝ => ENNReal.ofReal ((1 + x) ^ 2)) (by fun_prop) hm
  rw [hl.map_eq] at hmap; rw [← hmap]
  set r : ℝ≥0 := Real.toNNReal (lam * b - lam * a)
  have hr_coe : (r : ℝ) = lam * (b - a) := by
    rw [Real.coe_toNNReal _ (by nlinarith)]; ring
  -- Evaluate `∫⁻ x, ofReal ((1 + x)^2) ∂pauseLaw r (Measure.dirac 1)`
  have hsum_dir : ∀ n : ℕ, Unisono.Spec.GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n
      = Measure.dirac (n : ℝ) := fun n => by
    induction n with
    | zero => simp [Unisono.Spec.GenerativeWorld.sumLaw]
    | succ n ih => simp only [Unisono.Spec.GenerativeWorld.sumLaw, ih, Measure.dirac_conv_dirac,
        Nat.cast_succ]
  unfold pauseLaw
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal ((1 + x) ^ 2)
        ∂(poissonMeasure r {n} • Unisono.Spec.GenerativeWorld.sumLaw (Measure.dirac 1) n)
      = ENNReal.ofReal ((1 + (n : ℝ)) ^ 2) * poissonMeasure r {n} := fun n => by
    rw [lintegral_smul_measure, hsum_dir n, lintegral_dirac' _ (by fun_prop), smul_eq_mul, mul_comm]
  simp_rw [hterm]
  have hsplit : ∀ n : ℕ,
      ENNReal.ofReal ((1 + (n : ℝ)) ^ 2) * poissonMeasure r {n}
        = poissonMeasure r {n}
          + ENNReal.ofReal 2 * ((n : ℝ≥0∞) * poissonMeasure r {n})
          + ((n : ℝ≥0∞) ^ 2 * poissonMeasure r {n}) := fun n => by
    have hsq : (1 + (n : ℝ)) ^ 2 = 1 + 2 * (n : ℝ) + (n : ℝ) ^ 2 := by ring
    rw [hsq, ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      add_mul, add_mul, one_mul, mul_assoc]
  simp_rw [hsplit, tsum_add, ENNReal.tsum_mul_left]
  have h0 : ∑' n : ℕ, poissonMeasure r {n} = 1 := by
    have h1' := lintegral_countable' (μ := poissonMeasure r) (f := fun _ : ℕ => (1 : ℝ≥0∞))
    simp only [one_mul, lintegral_const, measure_univ] at h1'
    exact h1'.symm
  have h1 : ∑' n : ℕ, (n : ℝ≥0∞) * poissonMeasure r {n} = ENNReal.ofReal (r : ℝ) := by
    rw [← lintegral_countable', Unisono.Spec.GenerativeWorld.lintegral_natCast_poisson r]
  have h2 : ∑' n : ℕ, (n : ℝ≥0∞) ^ 2 * poissonMeasure r {n}
      = ENNReal.ofReal ((r : ℝ) + (r : ℝ) ^ 2) := by
    -- `n^2 = n * (n - 1) + n` gives `E[N^2] = r + r^2`
    have hfac : ∑' n : ℕ, ((n * (n - 1) : ℕ) : ℝ≥0∞) * poissonMeasure r {n}
        = ENNReal.ofReal ((r : ℝ) ^ 2) := by
      have hshift : ∀ k : ℕ,
          (((k + 2) * (k + 2 - 1) : ℕ) : ℝ≥0∞) * poissonMeasure r {k + 2}
            = ENNReal.ofReal ((r : ℝ) ^ 2) * poissonMeasure r {k} := fun k => by
        rw [poissonMeasure_singleton, poissonMeasure_singleton,
          ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        rw [show k + 2 - 1 = k + 1 by omega, Nat.cast_mul, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
        have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hk2, hkf]
        ring
      rw [tsum_eq_zero_add' CompleteLattice.summable, tsum_eq_zero_add' CompleteLattice.summable]
      simp only [Nat.sub_self, Nat.mul_zero, Nat.cast_zero, zero_mul, zero_add]
      have hshift' : ∀ k : ℕ,
          (((k + 1 + 1) * (k + 1 + 1 - 1) : ℕ) : ℝ≥0∞) * poissonMeasure r {k + 1 + 1}
            = ENNReal.ofReal ((r : ℝ) ^ 2) * poissonMeasure r {k} := fun k => hshift k
      simp_rw [hshift', ENNReal.tsum_mul_left]
      rw [h0, mul_one]
    have hsq_eq : ∀ n : ℕ, (n : ℝ≥0∞) ^ 2 * poissonMeasure r {n}
        = ((n * (n - 1) : ℕ) : ℝ≥0∞) * poissonMeasure r {n} + (n : ℝ≥0∞) * poissonMeasure r {n} :=
      fun n => by
        rw [← add_mul]; congr 1
        have hnat : n ^ 2 = n * (n - 1) + n := by
          cases n with
          | zero => simp
          | succ k => simp; ring
        exact_mod_cast hnat
    simp_rw [hsq_eq, tsum_add]
    rw [hfac, h1, add_comm, ← ENNReal.ofReal_add (NNReal.coe_nonneg r) (sq_nonneg (r : ℝ))]
  rw [h0, h1, h2, hr_coe, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Exact first and second moment of `(1 + (linkRegime i j b - linkRegime i j a))` over `hyperMeasure`
(independent of all non-`swLink*` coordinates!). -/
theorem unified_linkRegime_count_moments_eq (i j : H) {a b : Time} (hab : a ≤ b) :
    (∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal ((1 + ((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ))) ∂hyperMeasure
      = ENNReal.ofReal (fpLinkSwFactor1 (b - a)))
    ∧ (∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal ((1 + ((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ)) ^ 2) ∂hyperMeasure
      = ENNReal.ofReal (fpLinkSwFactor2 (b - a))) := by
  have hind : IndepFun (fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j)
      (fun θ : HyperSpace H R => θ (.swLinkCells i j)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.swLinkRateG i j}) (T := {.swLinkCells i j})
      (by rw [Set.disjoint_singleton]; simp)
      (f' := fun u => Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, rfl⟩))
      (g' := fun v => v ⟨.swLinkCells i j, rfl⟩)
      (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
  have hlam_m : Measurable fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j := by
    unfold PathSample.linkSwRate PathSample.logNorm extractHyper extractHyperCoord; fun_prop
  have hsw_m : Measurable fun θ : HyperSpace H R => θ (.swLinkCells i j) :=
    measurable_pi_apply _
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hlam_m.aemeasurable hsw_m.aemeasurable).mp hind
  have hcl : hyperCoordLaw (H := H) (R := R) (.swLinkCells i j) = cellsLaw 1 (Measure.dirac 1) := rfl
  rw [(hasLaw_hyperCoord_fp (.swLinkCells i j)).map_eq, hcl] at hmap
  have hae : ∀ᵐ lam ∂(hyperMeasure.map fun θ : HyperSpace H R =>
      PathSample.linkSwRate (extractHyper θ) i j), 0 ≤ lam := by
    rw [ae_map_iff hlam_m.aemeasurable measurableSet_Ici]
    exact Eventually.of_forall fun θ => (PathSample.logNorm_pos _ _ _).le
  have hlam1 : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.linkSwRate (extractHyper θ) i j)
      ∂hyperMeasure = ENNReal.ofReal fpHostSwRateMean := by
    have hrew : (fun θ : HyperSpace H R => ENNReal.ofReal (PathSample.linkSwRate (extractHyper θ) i j))
        = fun θ => ENNReal.ofReal (1 / 300) * ENNReal.ofReal (Real.exp (1 * θ (.swLinkRateG i j))) :=
      funext fun θ => by
        unfold PathSample.linkSwRate PathSample.logNorm extractHyper extractHyperCoord
        dsimp only [id]; rw [Real.exp_add, Real.exp_log (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.swLinkRateG i j)) 1,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; unfold fpHostSwRateMean; ring
  have hlam2 : ∫⁻ θ : HyperSpace H R,
      ENNReal.ofReal ((PathSample.linkSwRate (extractHyper θ) i j) ^ 2) ∂hyperMeasure
      = ENNReal.ofReal ((1 / 300 : ℝ) ^ 2 * Real.exp 2) := by
    have hrew : (fun θ : HyperSpace H R =>
          ENNReal.ofReal ((PathSample.linkSwRate (extractHyper θ) i j) ^ 2))
        = fun θ => ENNReal.ofReal ((1 / 300 : ℝ) ^ 2)
            * ENNReal.ofReal (Real.exp (2 * θ (.swLinkRateG i j))) := funext fun θ => by
      unfold PathSample.linkSwRate PathSample.logNorm extractHyper extractHyperCoord
      dsimp only [id]; rw [Real.exp_add, Real.exp_log (by norm_num), mul_pow,
        ← Real.exp_natCast_mul, ENNReal.ofReal_mul (by positivity)]
      congr 2; push_cast; ring
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.swLinkRateG i j)) 2,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; norm_num
  have hF_m : ∀ k : ℕ, Measurable fun q : ℝ × Cells =>
      ENNReal.ofReal ((1 + ((regimeIdx (pausedPath q.2) q.1 b
        - regimeIdx (pausedPath q.2) q.1 a : ℤ) : ℝ)) ^ k) := fun k => by
    have hm1 : Measurable fun q : ℝ × Cells => regimeIdx (pausedPath q.2) q.1 b :=
      Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (measurable_snd.prodMk (measurable_fst.mul_const b)))
    have hm2 : Measurable fun q : ℝ × Cells => regimeIdx (pausedPath q.2) q.1 a :=
      Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
        (measurable_snd.prodMk (measurable_fst.mul_const a)))
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.add ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
        (hm1.sub hm2)))).pow_const k)
  constructor
  · have h1 := lintegral_map (μ := hyperMeasure) (hF_m 1) (hlam_m.prodMk hsw_m)
    rw [hmap, lintegral_prod _ (hF_m 1).aemeasurable] at h1
    simp_rw [pow_one] at h1
    change ∫⁻ θ, ENNReal.ofReal (1 + ((regimeIdx (pausedPath (θ (.swLinkCells i j)))
        (PathSample.linkSwRate (extractHyper θ) i j) b
        - regimeIdx (pausedPath (θ (.swLinkCells i j)))
        (PathSample.linkSwRate (extractHyper θ) i j) a : ℤ) : ℝ)) ∂hyperMeasure = _
    rw [← h1]
    have hinner : ∀ᵐ lam ∂(hyperMeasure.map fun θ : HyperSpace H R =>
        PathSample.linkSwRate (extractHyper θ) i j),
        (∫⁻ c : Cells, ENNReal.ofReal (1 + ((regimeIdx (pausedPath c) lam b
          - regimeIdx (pausedPath c) lam a : ℤ) : ℝ)) ∂cellsLaw 1 (Measure.dirac 1))
        = ENNReal.ofReal (1 + lam * (b - a)) := hae.mono fun lam hlam => by
      have hsub_nn : ∀ c : Cells, 0 ≤ ((regimeIdx (pausedPath c) lam b
          - regimeIdx (pausedPath c) lam a : ℤ) : ℝ) := fun c => by
        have hle : regimeIdx (pausedPath c) lam a ≤ regimeIdx (pausedPath c) lam b :=
          Int.floor_mono (pausedPath_monotone c (mul_le_mul_of_nonneg_left hab hlam))
        have : (0 : ℤ) ≤ regimeIdx (pausedPath c) lam b - regimeIdx (pausedPath c) lam a := by omega
        exact_mod_cast this
      have hadd : ∀ c : Cells, ENNReal.ofReal (1 + ((regimeIdx (pausedPath c) lam b
            - regimeIdx (pausedPath c) lam a : ℤ) : ℝ))
          = 1 + ENNReal.ofReal ((regimeIdx (pausedPath c) lam b
              - regimeIdx (pausedPath c) lam a : ℤ) : ℝ) := fun c => by
        rw [ENNReal.ofReal_add (by norm_num) (hsub_nn c), ENNReal.ofReal_one]
      simp_rw [hadd]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_regimeIdx_sub_eq' hlam hab, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by norm_num) (mul_nonneg hlam (sub_nonneg.mpr hab))]
    rw [lintegral_congr_ae hinner, lintegral_map (f := fun lam : ℝ => ENNReal.ofReal (1 + lam * (b - a)))
        (by fun_prop) hlam_m]
    have hadd2 : ∀ θ : HyperSpace H R,
        ENNReal.ofReal (1 + PathSample.linkSwRate (extractHyper θ) i j * (b - a))
        = 1 + ENNReal.ofReal (b - a)
            * ENNReal.ofReal (PathSample.linkSwRate (extractHyper θ) i j) := fun θ => by
      have hl0 : 0 ≤ PathSample.linkSwRate (extractHyper θ) i j := (PathSample.logNorm_pos _ _ _).le
      rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg hl0 (sub_nonneg.mpr hab)),
        ENNReal.ofReal_one, mul_comm, ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
    simp_rw [hadd2]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlam1, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab),
      ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (sub_nonneg.mpr hab) fpHostSwRateMean_nonneg)]
    congr 1; unfold fpLinkSwFactor1; ring
  · have h1 := lintegral_map (μ := hyperMeasure) (hF_m 2) (hlam_m.prodMk hsw_m)
    rw [hmap, lintegral_prod _ (hF_m 2).aemeasurable] at h1
    change ∫⁻ θ, (fun q : ℝ × Cells => ENNReal.ofReal ((1 + ((regimeIdx (pausedPath q.2) q.1 b
        - regimeIdx (pausedPath q.2) q.1 a : ℤ) : ℝ)) ^ 2))
        (PathSample.linkSwRate (extractHyper θ) i j, θ (.swLinkCells i j)) ∂hyperMeasure = _
    rw [← h1]
    have hinner : ∀ᵐ lam ∂(hyperMeasure.map fun θ : HyperSpace H R =>
        PathSample.linkSwRate (extractHyper θ) i j),
        (∫⁻ c : Cells, ENNReal.ofReal ((1 + ((regimeIdx (pausedPath c) lam b
          - regimeIdx (pausedPath c) lam a : ℤ) : ℝ)) ^ 2) ∂cellsLaw 1 (Measure.dirac 1))
        = ENNReal.ofReal (1 + 3 * lam * (b - a) + (lam * (b - a)) ^ 2) :=
      hae.mono fun lam hlam => lintegral_one_add_regimeSub_sq_eq hlam hab
    rw [lintegral_congr_ae hinner, lintegral_map (by fun_prop) hlam_m]
    have hadd3 : ∀ θ : HyperSpace H R,
        ENNReal.ofReal (1 + 3 * PathSample.linkSwRate (extractHyper θ) i j * (b - a)
          + (PathSample.linkSwRate (extractHyper θ) i j * (b - a)) ^ 2)
        = 1 + ENNReal.ofReal (3 * (b - a))
            * ENNReal.ofReal (PathSample.linkSwRate (extractHyper θ) i j)
          + ENNReal.ofReal ((b - a) ^ 2)
            * ENNReal.ofReal ((PathSample.linkSwRate (extractHyper θ) i j) ^ 2) := fun θ => by
      have hW0 : 0 ≤ b - a := sub_nonneg.mpr hab
      have hl0 : 0 ≤ PathSample.linkSwRate (extractHyper θ) i j := (PathSample.logNorm_pos _ _ _).le
      rw [mul_pow, mul_comm (PathSample.linkSwRate (extractHyper θ) i j ^ 2) _,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
        show 3 * PathSample.linkSwRate (extractHyper θ) i j * (b - a)
          = (3 * (b - a)) * PathSample.linkSwRate (extractHyper θ) i j by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hadd3]
    have hm_lhs : Measurable fun θ : HyperSpace H R =>
        (1 : ℝ≥0∞) + ENNReal.ofReal (3 * (b - a))
          * ENNReal.ofReal (PathSample.linkSwRate (extractHyper θ) i j) :=
      measurable_const.add (measurable_const.mul (ENNReal.measurable_ofReal.comp hlam_m))
    rw [lintegral_add_left hm_lhs, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlam1, hlam2,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 3 * (b - a)),
      ← ENNReal.ofReal_mul (sq_nonneg (b - a)),
      ← ENNReal.ofReal_add (by norm_num) (by have := fpHostSwRateMean_nonneg; positivity),
      ← ENNReal.ofReal_add (by have := fpHostSwRateMean_nonneg; positivity) (by positivity)]
    congr 1; unfold fpLinkSwFactor2; ring

/-- Closed-form truncated `L¹` and `L²` bounds on `beaconWaitWinSup i j a b` over `{baseRtt i j ≤ B}`
using `sigmoid x ≤ exp ((1 / 2) * x)` (zero magic thresholds, `~1.3 ms` RMS at `B = 31 ms`). -/
def fpBeaconWinTruncL1 (B W : ℝ) : ℝ :=
  (9 / 100 : ℝ) * Real.exp (-6 + 2 / 100 + 2 / 100)
    * fpLinkSwFactor1 W * (2 * fpTruncXiNetExp 2 B)

def fpBeaconWinTruncSq (B W : ℝ) : ℝ :=
  (9 / 100 : ℝ) ^ 2 * Real.exp (-12 + 8 / 100 + 8 / 100)
    * fpLinkSwFactor2 W * (2 * fpTruncXiNetExp 4 B)

theorem fpBeaconWinTruncL1_nonneg (B : ℝ) {W : ℝ} (hW : 0 ≤ W) : 0 ≤ fpBeaconWinTruncL1 B W := by
  unfold fpBeaconWinTruncL1
  have := fpLinkSwFactor1_nonneg hW; have := fpTruncXiNetExp_nonneg 2 B; positivity

theorem fpBeaconWinTruncSq_nonneg (B : ℝ) {W : ℝ} (hW : 0 ≤ W) : 0 ≤ fpBeaconWinTruncSq B W := by
  unfold fpBeaconWinTruncSq
  have := fpLinkSwFactor2_nonneg hW; have := fpTruncXiNetExp_nonneg 4 B; positivity

/-- Generic regime-sum Gaussian exponential integral bound: for ANY measurable `W : UnifiedSpace H R → ℝ≥0∞`,
`mLo : UnifiedSpace H R → ℤ`, `N : UnifiedSpace H R → ℕ` independent of the regime parameter family
`c : ℤ → HyperCoord H R` (`c m ~ N(0, 1)`), and any `f : ℝ → ℝ≥0∞` with `∫⁻ z, f z ∂N(0,1) ≤ C`:
`∫⁻ p, W p * ∑ k ∈ Finset.range (N p), f (eval (mLo p + k) (p.1 (c (mLo p + k)))) ≤ C * ∫⁻ p, W p * N p`. -/
theorem lintegral_unified_regime_sum_apply_le {c : ℤ → HyperCoord H R}
    (eval : ∀ m, (c m).Val → ℝ) (hval_m : ∀ m, Measurable (eval m))
    (hv : ∀ m, Nonempty (c m).Val)
    (hLaw : ∀ m, (hyperCoordLaw (c m)).map (eval m) = gaussianReal 0 1)
    {W : UnifiedSpace H R → ℝ≥0∞} {mLo : UnifiedSpace H R → ℤ} {N : UnifiedSpace H R → ℕ}
    (hW_m : Measurable W) (hmLo_m : Measurable mLo) (hN_m : Measurable N)
    (hInd : ∀ m : ℤ, ∀ θ₁ θ₂ ω, (∀ k ≠ c m, θ₁ k = θ₂ k) →
      W (θ₁, ω) = W (θ₂, ω) ∧ mLo (θ₁, ω) = mLo (θ₂, ω) ∧ N (θ₁, ω) = N (θ₂, ω))
    {f : ℝ → ℝ≥0∞} (hf_m : Measurable f) {C : ℝ≥0∞}
    (hC : ∫⁻ z : ℝ, f z ∂(gaussianReal 0 1) ≤ C) :
    ∫⁻ p : UnifiedSpace H R,
        W p * ∑ k ∈ Finset.range (N p), f (eval (mLo p + (k : ℤ)) (p.1 (c (mLo p + (k : ℤ)))))
        ∂unifiedMeasure
      ≤ C * ∫⁻ p : UnifiedSpace H R, W p * (N p : ℝ≥0∞) ∂unifiedMeasure := by
  have htsum : ∀ p : UnifiedSpace H R,
      W p * ∑ k ∈ Finset.range (N p), f (eval (mLo p + (k : ℤ)) (p.1 (c (mLo p + (k : ℤ)))))
        = ∑' k : ℕ, ({p' : UnifiedSpace H R | k < N p'}).indicator W p
            * f (eval (mLo p + (k : ℤ)) (p.1 (c (mLo p + (k : ℤ))))) := fun p => by
    rw [tsum_eq_sum (s := Finset.range (N p)) (fun k hk => by
      have hnot : ¬ k < N p := fun h => hk (Finset.mem_range.mpr h)
      rw [Set.indicator_of_notMem hnot, zero_mul])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Set.indicator_of_mem (Finset.mem_range.mp hk)]
  simp_rw [htsum]
  have hm_term : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      ({p' : UnifiedSpace H R | k < N p'}).indicator W p
        * f (eval (mLo p + (k : ℤ)) (p.1 (c (mLo p + (k : ℤ))))) := fun k => by
    refine (hW_m.indicator (measurableSet_lt measurable_const hN_m)).mul ?_
    have hM_m : Measurable fun p : UnifiedSpace H R => mLo p + (k : ℤ) := hmLo_m.add measurable_const
    have hrew : (fun p : UnifiedSpace H R => f (eval (mLo p + (k : ℤ)) (p.1 (c (mLo p + (k : ℤ))))))
        = fun p => ∑' m : ℤ, ({p' : UnifiedSpace H R | mLo p' + (k : ℤ) = m}).indicator
            (fun p' => f (eval m (p'.1 (c m)))) p := funext fun p => by
      rw [tsum_eq_single (mLo p + (k : ℤ))]
      · rw [Set.indicator_of_mem rfl]
      · intro m hm; exact Set.indicator_of_notMem (Ne.symm hm) _
    rw [hrew]
    exact Measurable.tsum fun m =>
      (hf_m.comp ((hval_m m).comp ((measurable_pi_apply (c m)).comp measurable_fst))).indicator
        (measurableSet_eq_fun hM_m measurable_const)
  rw [lintegral_tsum fun k => (hm_term k).aemeasurable]
  have hper : ∀ k : ℕ,
      ∫⁻ p : UnifiedSpace H R,
          ({p' : UnifiedSpace H R | k < N p'}).indicator W p
            * f (eval (mLo p + (k : ℤ)) (p.1 (c (mLo p + (k : ℤ))))) ∂unifiedMeasure
        ≤ C * ∫⁻ p : UnifiedSpace H R,
            ({p' : UnifiedSpace H R | k < N p'}).indicator W p ∂unifiedMeasure := fun k => by
    refine lintegral_unified_regime_apply_le eval hval_m hv hLaw
      (hW_m.indicator (measurableSet_lt measurable_const hN_m))
      (hmLo_m.add measurable_const) ?_ hf_m hC
    intro m θ₁ θ₂ ω hne
    obtain ⟨hW, hmLo, hN⟩ := hInd m θ₁ θ₂ ω hne
    refine Prod.ext ?_ (by dsimp only [Pi.add_apply]; rw [hmLo])
    by_cases hk : k < N (θ₁, ω)
    · have hk2 : k < N (θ₂, ω) := hN ▸ hk
      rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk2, hW]
    · have hk2 : ¬ k < N (θ₂, ω) := hN ▸ hk
      rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk2]
  refine (tsum_le_tsum hper).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun k =>
    (hW_m.indicator (measurableSet_lt measurable_const hN_m)).aemeasurable]
  refine le_of_eq (congrArg (C * ·) (lintegral_congr fun p => ?_))
  rw [tsum_eq_sum (s := Finset.range (N p)) (fun k hk =>
    Set.indicator_of_notMem (fun h => hk (Finset.mem_range.mpr h)) _)]
  rw [Finset.sum_congr rfl fun k hk => Set.indicator_of_mem (Finset.mem_range.mp hk) W]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Truncated `L¹` and `L²` bounds on `beaconWaitWinSup i j a b` over `{baseRtt i j ≤ B}` for
`i ≠ j` and any deterministic interval `[a, b]` (`a ≤ b`, `W = b - a`). -/
theorem unified_beaconWaitWinSup_trunc_moments_le [DecidableEq H] {i j : H} (hij : i ≠ j)
    {a b : Time} (hab : a ≤ b) (B : ℝ) :
    (∫⁻ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
          (fun p' => ENNReal.ofReal (beaconWaitWinSup i j a b p')) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpBeaconWinTruncL1 B (b - a)))
    ∧ (∫⁻ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
          (fun p' => ENNReal.ofReal ((beaconWaitWinSup i j a b p') ^ 2)) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpBeaconWinTruncSq B (b - a))) := by
  set z := pairOf i j hij
  have hW : 0 ≤ b - a := sub_nonneg.mpr hab
  have hamp_le : ∀ (θ : HyperSpace H R) (m : ℤ),
      PathSample.beaconAmp (extractHyper θ) i j m
        ≤ (9 / 10 : ℝ) * Real.exp (-6)
          * Real.exp (2 * PathSample.xiPairNet (extractHyper θ) i j)
          * Real.exp ((1 / 5 : ℝ) * θ (.linkBeaconAmpParam i j m)) := fun θ m => by
    unfold PathSample.beaconAmp
    have h1 := sigmoid_le_exp_pow (α := 1 / 2) (by norm_num) (by norm_num)
      (-12 + 4 * PathSample.xiPairNet (extractHyper θ) i j + (2 / 5) * θ (.linkBeaconAmpParam i j m))
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hreg_m : ∀ t : Time, Measurable fun θ : HyperSpace H R =>
      PathSample.linkRegime (extractHyper θ) i j t := fun t => by
    have hrew : (fun θ : HyperSpace H R => PathSample.linkRegime (extractHyper θ) i j t)
        = fun θ => ⌊pausedPath (θ (.swLinkCells i j))
            (Real.exp (Real.log (1 / 300) + 1 * θ (.swLinkRateG i j)) * t)⌋ := funext fun _ => rfl
    rw [hrew]
    have hm_sw : Measurable fun θ : HyperSpace H R => (θ (.swLinkCells i j) : Cells) :=
      measurable_pi_apply (HyperCoord.swLinkCells i j : HyperCoord H R)
    refine Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp (hm_sw.prodMk ?_))
    fun_prop
  have hmRtt : Measurable fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j := by
    have h1 : (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j)
        = fun θ => Real.exp (Real.log (1 / 1000)
          + (7 / 5) * (max ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet i))
              ((4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet j))
            + (7 / 20) * θ (.xiPairRoute z))
          + (7 / 20) * θ (.pairBaseRttG z)) := funext fun θ => by
      unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
      rw [dite_eq_right hij]; rfl
    rw [h1]; fun_prop
  have hN_eq : ∀ θ : HyperSpace H R,
      (((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ)
        = 1 + ((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ) := fun θ => by
    have hle : PathSample.linkRegime (extractHyper θ) i j a
        ≤ PathSample.linkRegime (extractHyper θ) i j b := by
      unfold PathSample.linkRegime regimeIdx
      exact Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left hab
        (PathSample.logNorm_pos _ _ _).le))
    have h0 : 0 ≤ PathSample.linkRegime (extractHyper θ) i j b
        - PathSample.linkRegime (extractHyper θ) i j a := sub_nonneg.mpr hle
    push_cast
    have hto : ((PathSample.linkRegime (extractHyper θ) i j b
        - PathSample.linkRegime (extractHyper θ) i j a).toNat : ℤ)
        = PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a := Int.toNat_of_nonneg h0
    have htoR : (((PathSample.linkRegime (extractHyper θ) i j b
        - PathSample.linkRegime (extractHyper θ) i j a).toNat : ℕ) : ℝ)
        = ((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ) := by exact_mod_cast hto
    rw [Int.cast_sub] at htoR; linarith
  -- Reusable factorized integral over `baseRtt ≤ B`, `linkBeaconPerG`, and `swLink*`
  have hprod_core : ∀ (k : ℕ) (hk : k = 1 ∨ k = 2),
      ∫⁻ θ : HyperSpace H R,
          ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal (Real.exp ((2 * (k : ℝ))
              * PathSample.xiPairNet (extractHyper θ') i j))) θ
          * ENNReal.ofReal (Real.exp (((k : ℝ) / 5) * θ (.linkBeaconPerG i j)))
          * ((((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)
        ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * fpTruncXiNetExp (2 * (k : ℝ)) B)
        * (ENNReal.ofReal (Real.exp (((k : ℝ) / 5) ^ 2 / 2))
          * ENNReal.ofReal (if k = 1 then fpLinkSwFactor1 (b - a) else fpLinkSwFactor2 (b - a))) := by
    intro k hk
    let T1 : Set (HyperCoord H R) := {.linkBeaconPerG i j, .swLinkRateG i j, .swLinkCells i j}
    have hdisj1 : Disjoint ({.xiGlobalNet, .xiHostNet i, .xiHostNet j,
        .xiPairRoute z, .pairBaseRttG z} : Set (HyperCoord H R)) T1 := by
      rw [Set.disjoint_left]; intro c hc
      simp only [T1, Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
    have hrew : ∀ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal (Real.exp ((2 * (k : ℝ))
              * PathSample.xiPairNet (extractHyper θ') i j))) θ
          * ENNReal.ofReal (Real.exp (((k : ℝ) / 5) * θ (.linkBeaconPerG i j)))
          * ((((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)
        = ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
            (fun θ' => ENNReal.ofReal (Real.exp ((2 * (k : ℝ))
              * PathSample.xiPairNet (extractHyper θ') i j))) θ
          * (ENNReal.ofReal (Real.exp (((k : ℝ) / 5) * θ (.linkBeaconPerG i j)))
            * ((((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)) :=
      fun _ => mul_assoc _ _ _
    simp_rw [hrew]
    refine lintegral_hyper_trunc_xiPairNet_mul_indep hij (2 * (k : ℝ)) B hdisj1 ?_ ?_
    · refine ⟨fun u => ENNReal.ofReal (Real.exp (((k : ℝ) / 5) * u ⟨.linkBeaconPerG i j, by simp [T1]⟩))
          * ((((regimeIdx (pausedPath (u ⟨.swLinkCells i j, by simp [T1]⟩))
                (Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩)) b
              - regimeIdx (pausedPath (u ⟨.swLinkCells i j, by simp [T1]⟩))
                (Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩)) a).toNat
              + 1 : ℕ) : ℝ≥0∞) ^ k), ?_, fun _ => rfl⟩
      have hm_lam : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩) := by fun_prop
      let cSw : {c : HyperCoord H R // c ∈ T1} := ⟨.swLinkCells i j, by simp [T1]⟩
      have hm_cells : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          (u cSw : Cells) := measurable_pi_apply cSw
      have hm_rb : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          regimeIdx (pausedPath (u cSw))
            (Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩)) b :=
        Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
          (hm_cells.prodMk (hm_lam.mul_const b)))
      have hm_ra : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          regimeIdx (pausedPath (u cSw))
            (Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩)) a :=
        Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
          (hm_cells.prodMk (hm_lam.mul_const a)))
      have hm_n : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          ((((regimeIdx (pausedPath (u ⟨.swLinkCells i j, by simp [T1]⟩))
                (Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩)) b
              - regimeIdx (pausedPath (u ⟨.swLinkCells i j, by simp [T1]⟩))
                (Real.exp (Real.log (1 / 300) + 1 * u ⟨.swLinkRateG i j, by simp [T1]⟩)) a).toNat
              + 1 : ℕ) : ℝ≥0∞) ^ k) :=
        ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ k)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp (hm_rb.sub hm_ra)))
      exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_pi_apply _)))).mul hm_n
    · -- Split `linkBeaconPerG` vs `swLink*` by independence
      let fP : HyperSpace H R → ℝ≥0∞ := fun θ =>
        ENNReal.ofReal (Real.exp (((k : ℝ) / 5) * θ (.linkBeaconPerG i j)))
      let fS : HyperSpace H R → ℝ≥0∞ := fun θ =>
        ((((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ k)
      have hfP_m : Measurable fP := by dsimp only [fP]; fun_prop
      have hfS_m : Measurable fS :=
        (Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ k)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a)))
      have hindPS : IndepFun fP fS hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.linkBeaconPerG i j})
          (T := {.swLinkRateG i j, .swLinkCells i j})
          (by rw [Set.disjoint_singleton_left]; simp)
          (f' := fun u => ENNReal.ofReal (Real.exp (((k : ℝ) / 5) * u ⟨.linkBeaconPerG i j, rfl⟩)))
          (g' := fun v => ((((regimeIdx (pausedPath (v ⟨.swLinkCells i j, by simp⟩))
              (Real.exp (Real.log (1 / 300) + 1 * v ⟨.swLinkRateG i j, by simp⟩)) b
            - regimeIdx (pausedPath (v ⟨.swLinkCells i j, by simp⟩))
              (Real.exp (Real.log (1 / 300) + 1 * v ⟨.swLinkRateG i j, by simp⟩)) a).toNat
            + 1 : ℕ) : ℝ≥0∞) ^ k))
          (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by
            have hm_lam : Measurable fun v : ((c : {c : HyperCoord H R //
                c ∈ ({.swLinkRateG i j, .swLinkCells i j} : Set (HyperCoord H R))}) → c.1.Val) =>
                Real.exp (Real.log (1 / 300) + 1 * v ⟨.swLinkRateG i j, by simp⟩) := by fun_prop
            let cSw' : {c : HyperCoord H R //
                c ∈ ({.swLinkRateG i j, .swLinkCells i j} : Set (HyperCoord H R))} :=
              ⟨.swLinkCells i j, by simp⟩
            have hm_cells : Measurable fun v : ((c : {c : HyperCoord H R //
                c ∈ ({.swLinkRateG i j, .swLinkCells i j} : Set (HyperCoord H R))}) → c.1.Val) =>
                (v cSw' : Cells) := measurable_pi_apply cSw'
            have hm_rb := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
              (hm_cells.prodMk (hm_lam.mul_const b)))
            have hm_ra := Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
              (hm_cells.prodMk (hm_lam.mul_const a)))
            exact (Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ k)).comp
              ((Measurable.of_discrete (f := Int.toNat)).comp (hm_rb.sub hm_ra)))
      have hmap := (indepFun_iff_map_prod_eq_prod_map_map hfP_m.aemeasurable hfS_m.aemeasurable).mp hindPS
      have h1 := lintegral_map' (μ := hyperMeasure) (measurable_fst.mul measurable_snd).aemeasurable
        (hfP_m.prodMk hfS_m).aemeasurable
      rw [hmap, lintegral_prod _ (measurable_fst.mul measurable_snd).aemeasurable] at h1
      dsimp only [Pi.mul_apply] at h1
      change ∫⁻ θ, fP θ * fS θ ∂hyperMeasure ≤ _
      rw [← h1]
      have hpull : ∀ x : ℝ≥0∞, ∫⁻ y : ℝ≥0∞, (x, y).1 * (x, y).2 ∂(hyperMeasure.map fS)
          = x * ∫⁻ y : ℝ≥0∞, y ∂(hyperMeasure.map fS) := fun x => lintegral_const_mul x measurable_id
      simp_rw [hpull]
      rw [lintegral_mul_const _ (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id),
        lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hfP_m.aemeasurable,
        lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id hfS_m.aemeasurable,
        lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.linkBeaconPerG i j)) ((k : ℝ) / 5)]
      have hfS_eq : ∫⁻ θ, fS θ ∂hyperMeasure
          = ENNReal.ofReal (if k = 1 then fpLinkSwFactor1 (b - a) else fpLinkSwFactor2 (b - a)) := by
        have hptS : ∀ θ : HyperSpace H R,
            fS θ = ENNReal.ofReal ((1 + ((PathSample.linkRegime (extractHyper θ) i j b
              - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ)) ^ k) := fun θ => by
          dsimp only [fS]
          rw [← hN_eq θ, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        simp_rw [hptS]
        rcases hk with rfl | rfl
        · simp only [pow_one, ↓reduceIte]; exact (unified_linkRegime_count_moments_eq i j hab).1
        · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          exact (unified_linkRegime_count_moments_eq i j hab).2
      rw [hfS_eq]
  -- Now prove `L¹` and `L²` cleanly via `lintegral_unified_regime_sum_apply_le` + `hprod_core`!
  have hper_eq : ∀ θ : HyperSpace H R, PathSample.beaconPeriod (extractHyper θ) i j
      = (1 / 10 : ℝ) * Real.exp ((1 / 5 : ℝ) * θ (.linkBeaconPerG i j)) := fun θ => by
    unfold PathSample.beaconPeriod PathSample.logNorm extractHyper extractHyperCoord
    dsimp only [id]; rw [Real.exp_add, Real.exp_log (by norm_num)]
  constructor
  · -- `L¹` bound
    have hpt1 : ∀ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
          (fun p' => ENNReal.ofReal (beaconWaitWinSup i j a b p')) p
        ≤ (ENNReal.ofReal ((9 / 100 : ℝ) * Real.exp (-6))
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (2 * PathSample.xiPairNet (extractHyper θ') i j))) p.1
            * ENNReal.ofReal (Real.exp ((1 / 5 : ℝ) * p.1 (.linkBeaconPerG i j))))
          * ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1),
              ENNReal.ofReal (Real.exp ((1 / 5 : ℝ) * p.1 (.linkBeaconAmpParam i j
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))) := fun p => by
      by_cases hB : PathSample.baseRtt (extractHyper p.1) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold beaconWaitWinSup; rw [hper_eq p.1]
        have hsum_le : ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper p.1) i j b
              - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1),
              PathSample.beaconAmp (extractHyper p.1) i j
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))
            ≤ (9 / 10 : ℝ) * Real.exp (-6) * Real.exp (2 * PathSample.xiPairNet (extractHyper p.1) i j)
              * ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper p.1) i j b
                  - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1),
                Real.exp ((1 / 5 : ℝ) * p.1 (.linkBeaconAmpParam i j
                  (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hamp_le p.1 _
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity :
          0 ≤ (1 / 10 : ℝ) * Real.exp ((1 / 5 : ℝ) * p.1 (.linkBeaconPerG i j)))
        refine hmul.trans_eq ?_; ring
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]; simp
    refine (lintegral_mono hpt1).trans ?_
    have hW1_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal ((9 / 100 : ℝ) * Real.exp (-6))
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal (Real.exp (2 * PathSample.xiPairNet (extractHyper θ') i j))) p.1
          * ENNReal.ofReal (Real.exp ((1 / 5 : ℝ) * p.1 (.linkBeaconPerG i j))) := by
      have hm_wn : Measurable fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j := by
        unfold PathSample.xiPairNet PathSample.xiNet extractHyper extractHyperCoord; fun_prop
      exact ((measurable_const.mul (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).comp
        measurable_fst)).mul (by fun_prop))
    have hreg_p : ∀ t : Time, Measurable fun p : UnifiedSpace H R =>
        PathSample.linkRegime (extractHyper p.1) i j t := fun t => (hreg_m t).comp measurable_fst
    have hN_m : Measurable fun p : UnifiedSpace H R =>
        (PathSample.linkRegime (extractHyper p.1) i j b
          - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 :=
      (Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp
        ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_p b).sub (hreg_p a)))
    have hstep := lintegral_unified_regime_sum_apply_le
      (c := fun m => HyperCoord.linkBeaconAmpParam i j m)
      (eval := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
      (fun _ => by simp [hyperCoordLaw])
      hW1_m (hreg_p a) hN_m
      (fun m θ₁ θ₂ ω hne => by
        have hbr : PathSample.baseRtt (extractHyper θ₁) i j = PathSample.baseRtt (extractHyper θ₂) i j := by
          unfold PathSample.baseRtt; rw [dite_eq_right hij, dite_eq_right hij]
          change Real.exp (Real.log (1 / 1000)
              + (7 / 5) * (max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
                  ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
                + (7 / 20) * θ₁ (.xiPairRoute z))
              + (7 / 20) * θ₁ (.pairBaseRttG z))
            = Real.exp (Real.log (1 / 1000)
              + (7 / 5) * (max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
                  ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
                + (7 / 20) * θ₂ (.xiPairRoute z))
              + (7 / 20) * θ₂ (.pairBaseRttG z))
          rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp),
            hne (.xiPairRoute z) (by simp), hne (.pairBaseRttG z) (by simp)]
        have hwn : PathSample.xiPairNet (extractHyper θ₁) i j = PathSample.xiPairNet (extractHyper θ₂) i j := by
          change max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
              ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
            = max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
              ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
          rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp)]
        have hreg_eq : ∀ t, PathSample.linkRegime (extractHyper θ₁) i j t
            = PathSample.linkRegime (extractHyper θ₂) i j t := fun t => by
          change regimeIdx (pausedPath (θ₁ (.swLinkCells i j)))
              (Real.exp (Real.log (1 / 300) + 1 * θ₁ (.swLinkRateG i j))) t
            = regimeIdx (pausedPath (θ₂ (.swLinkCells i j)))
              (Real.exp (Real.log (1 / 300) + 1 * θ₂ (.swLinkRateG i j))) t
          rw [hne (.swLinkCells i j) (by simp), hne (.swLinkRateG i j) (by simp)]
        refine ⟨?_, hreg_eq a, by dsimp only; rw [hreg_eq a, hreg_eq b]⟩
        dsimp only
        have hper := hne (.linkBeaconPerG i j) (by simp)
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hwn, hper]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2, hper])
      (f := fun x => ENNReal.ofReal (Real.exp ((1 / 5 : ℝ) * x))) (by fun_prop)
      (C := ENNReal.ofReal (Real.exp ((1 / 5 : ℝ) ^ 2 / 2)))
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian ⟨measurable_id.aemeasurable, by simp⟩ (1 / 5)))
    refine hstep.trans ?_
    have hm_inner : Measurable fun θ : HyperSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp ((2 * (1 : ℝ)) * PathSample.xiPairNet (extractHyper θ') i j))) θ
        * ENNReal.ofReal (Real.exp (((1 : ℝ) / 5) * θ (.linkBeaconPerG i j)))
        * ((((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 1) := by
      have hm_wn : Measurable fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j := by
        unfold PathSample.xiPairNet PathSample.xiNet extractHyper extractHyperCoord; fun_prop
      exact (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).mul
        (by fun_prop)).mul
        ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ 1)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a))))
    have hrew1 : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal ((9 / 100 : ℝ) * Real.exp (-6))
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (2 * PathSample.xiPairNet (extractHyper θ') i j))) p.1
            * ENNReal.ofReal (Real.exp ((1 / 5 : ℝ) * p.1 (.linkBeaconPerG i j)))
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal ((9 / 100 : ℝ) * Real.exp (-6))
          * (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((2 * (1 : ℝ)) * PathSample.xiPairNet (extractHyper θ') i j))) p.1
              * ENNReal.ofReal (Real.exp (((1 : ℝ) / 5) * p.1 (.linkBeaconPerG i j)))
              * ((((PathSample.linkRegime (extractHyper p.1) i j b
                  - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 1)) :=
      fun p => by simp only [mul_one, pow_one, mul_assoc]
    simp_rw [hrew1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_unified_fst hm_inner]
    have hc1 := hprod_core 1 (Or.inl rfl)
    simp only [Nat.cast_one, ↓reduceIte] at hc1
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 zero_le) zero_le).trans_eq ?_
    have h1 := fpTruncXiNetExp_nonneg 2 B
    have h2 := fpLinkSwFactor1_nonneg hW
    simp only [mul_one]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; unfold fpBeaconWinTruncL1
    have hex : Real.exp ((1 / 5 : ℝ) ^ 2 / 2) * Real.exp (-6) * Real.exp ((1 / 5 : ℝ) ^ 2 / 2)
        = Real.exp (-6 + 2 / 100 + 2 / 100) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    calc Real.exp ((1 / 5 : ℝ) ^ 2 / 2) * ((9 / 100 : ℝ) * Real.exp (-6)
            * (2 * fpTruncXiNetExp 2 B * (Real.exp ((1 / 5 : ℝ) ^ 2 / 2) * fpLinkSwFactor1 (b - a))))
        = (9 / 100 : ℝ) * (Real.exp ((1 / 5 : ℝ) ^ 2 / 2) * Real.exp (-6) * Real.exp ((1 / 5 : ℝ) ^ 2 / 2))
            * fpLinkSwFactor1 (b - a) * (2 * fpTruncXiNetExp 2 B) := by ring
      _ = _ := by rw [hex]
  · -- `L²` bound via Cauchy-Schwarz `(∑_{k < N} a_k)^2 ≤ N * ∑_{k < N} a_k^2`
    have hpt2 : ∀ p : UnifiedSpace H R,
        ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
          (fun p' => ENNReal.ofReal ((beaconWaitWinSup i j a b p') ^ 2)) p
        ≤ (ENNReal.ofReal ((9 / 100 : ℝ) ^ 2 * Real.exp (-12))
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (4 * PathSample.xiPairNet (extractHyper θ') i j))) p.1
            * ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) * p.1 (.linkBeaconPerG i j)))
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞))
          * ∑ k ∈ Finset.range ((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1),
              ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) * p.1 (.linkBeaconAmpParam i j
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))) := fun p => by
      by_cases hB : PathSample.baseRtt (extractHyper p.1) i j ≤ B
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
        rw [← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold beaconWaitWinSup; rw [hper_eq p.1, mul_pow, mul_pow, ← Real.exp_natCast_mul]
        set N := (PathSample.linkRegime (extractHyper p.1) i j b
          - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1
        have hcs : (∑ k ∈ Finset.range N, PathSample.beaconAmp (extractHyper p.1) i j
              (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))) ^ 2
            ≤ (N : ℝ) * ∑ k ∈ Finset.range N,
                (PathSample.beaconAmp (extractHyper p.1) i j
                  (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))) ^ 2 := by
          have h := sq_sum_le_card_mul_sum_sq (s := Finset.range N)
            (f := fun k => PathSample.beaconAmp (extractHyper p.1) i j
              (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))
          simpa [Finset.card_range] using h
        have hsum_le : ∑ k ∈ Finset.range N,
              (PathSample.beaconAmp (extractHyper p.1) i j
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))) ^ 2
            ≤ (9 / 10 : ℝ) ^ 2 * Real.exp (-12)
              * Real.exp (4 * PathSample.xiPairNet (extractHyper p.1) i j)
              * ∑ k ∈ Finset.range N,
                Real.exp ((2 / 5 : ℝ) * p.1 (.linkBeaconAmpParam i j
                  (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := pow_le_pow_left₀
            (by unfold PathSample.beaconAmp; exact mul_nonneg (by norm_num) (sigmoid_pos _).le)
            (hamp_le p.1 (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))) 2
          refine h1.trans_eq ?_
          rw [mul_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
            ← Real.exp_natCast_mul]
          push_cast
          have he1 : (2 : ℝ) * (-6 : ℝ) = -12 := by ring
          have he2 : (2 : ℝ) * (2 * PathSample.xiPairNet (extractHyper p.1) i j)
              = 4 * PathSample.xiPairNet (extractHyper p.1) i j := by ring
          have he3 : (2 : ℝ) * ((1 / 5 : ℝ) * p.1 (.linkBeaconAmpParam i j
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))
              = (2 / 5 : ℝ) * p.1 (.linkBeaconAmpParam i j
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))) := by ring
          rw [he1, he2, he3]
        have hcomb : (∑ k ∈ Finset.range N, PathSample.beaconAmp (extractHyper p.1) i j
              (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))) ^ 2
            ≤ (N : ℝ) * ((9 / 10 : ℝ) ^ 2 * Real.exp (-12)
              * Real.exp (4 * PathSample.xiPairNet (extractHyper p.1) i j)
              * ∑ k ∈ Finset.range N, Real.exp ((2 / 5 : ℝ) * p.1 (.linkBeaconAmpParam i j
                (PathSample.linkRegime (extractHyper p.1) i j a + (k : ℤ))))) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg N))
        have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity :
          0 ≤ (1 / 10 : ℝ) ^ 2 * Real.exp (((2 : ℕ) : ℝ) * ((1 / 5 : ℝ) * p.1 (.linkBeaconPerG i j))))
        refine hmul.trans_eq ?_; push_cast
        have he2 : (2 : ℝ) * ((1 / 5 : ℝ) * p.1 (.linkBeaconPerG i j))
            = (2 / 5 : ℝ) * p.1 (.linkBeaconPerG i j) := by ring
        rw [he2]; ring
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]; simp
    refine (lintegral_mono hpt2).trans ?_
    have hreg_p : ∀ t : Time, Measurable fun p : UnifiedSpace H R =>
        PathSample.linkRegime (extractHyper p.1) i j t := fun t => (hreg_m t).comp measurable_fst
    have hN_m : Measurable fun p : UnifiedSpace H R =>
        (PathSample.linkRegime (extractHyper p.1) i j b
          - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 :=
      (Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp
        ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_p b).sub (hreg_p a)))
    have hW2_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal ((9 / 100 : ℝ) ^ 2 * Real.exp (-12))
          * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
              (fun θ' => ENNReal.ofReal (Real.exp (4 * PathSample.xiPairNet (extractHyper θ') i j))) p.1
          * ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) * p.1 (.linkBeaconPerG i j)))
          * (((PathSample.linkRegime (extractHyper p.1) i j b
              - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) := by
      have hm_wn : Measurable fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j := by
        unfold PathSample.xiPairNet PathSample.xiNet extractHyper extractHyperCoord; fun_prop
      exact (((measurable_const.mul (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).comp
        measurable_fst)).mul (by fun_prop)).mul
        ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp hN_m))
    have hstep := lintegral_unified_regime_sum_apply_le
      (c := fun m => HyperCoord.linkBeaconAmpParam i j m)
      (eval := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
      (fun _ => by simp [hyperCoordLaw])
      hW2_m (hreg_p a) hN_m
      (fun m θ₁ θ₂ ω hne => by
        have hbr : PathSample.baseRtt (extractHyper θ₁) i j = PathSample.baseRtt (extractHyper θ₂) i j := by
          unfold PathSample.baseRtt; rw [dite_eq_right hij, dite_eq_right hij]
          change Real.exp (Real.log (1 / 1000)
              + (7 / 5) * (max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
                  ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
                + (7 / 20) * θ₁ (.xiPairRoute z))
              + (7 / 20) * θ₁ (.pairBaseRttG z))
            = Real.exp (Real.log (1 / 1000)
              + (7 / 5) * (max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
                  ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
                + (7 / 20) * θ₂ (.xiPairRoute z))
              + (7 / 20) * θ₂ (.pairBaseRttG z))
          rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp),
            hne (.xiPairRoute z) (by simp), hne (.pairBaseRttG z) (by simp)]
        have hwn : PathSample.xiPairNet (extractHyper θ₁) i j = PathSample.xiPairNet (extractHyper θ₂) i j := by
          change max ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet i))
              ((4 / 5) * θ₁ .xiGlobalNet + (3 / 5) * θ₁ (.xiHostNet j))
            = max ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet i))
              ((4 / 5) * θ₂ .xiGlobalNet + (3 / 5) * θ₂ (.xiHostNet j))
          rw [hne .xiGlobalNet (by simp), hne (.xiHostNet i) (by simp), hne (.xiHostNet j) (by simp)]
        have hreg_eq : ∀ t, PathSample.linkRegime (extractHyper θ₁) i j t
            = PathSample.linkRegime (extractHyper θ₂) i j t := fun t => by
          change regimeIdx (pausedPath (θ₁ (.swLinkCells i j)))
              (Real.exp (Real.log (1 / 300) + 1 * θ₁ (.swLinkRateG i j))) t
            = regimeIdx (pausedPath (θ₂ (.swLinkCells i j)))
              (Real.exp (Real.log (1 / 300) + 1 * θ₂ (.swLinkRateG i j))) t
          rw [hne (.swLinkCells i j) (by simp), hne (.swLinkRateG i j) (by simp)]
        refine ⟨?_, hreg_eq a, by dsimp only; rw [hreg_eq a, hreg_eq b]⟩
        dsimp only
        have hper := hne (.linkBeaconPerG i j) (by simp)
        by_cases hB : PathSample.baseRtt (extractHyper θ₁) i j ≤ B
        · have hB2 : PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB2, hwn, hper, hreg_eq a, hreg_eq b]
        · have hB2 : ¬ PathSample.baseRtt (extractHyper θ₂) i j ≤ B := hbr ▸ hB
          rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB2, hper, hreg_eq a, hreg_eq b])
      (f := fun x => ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) * x))) (by fun_prop)
      (C := ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) ^ 2 / 2)))
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian ⟨measurable_id.aemeasurable, by simp⟩ (2 / 5)))
    refine hstep.trans ?_
    have hm_inner : Measurable fun θ : HyperSpace H R =>
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp ((2 * (2 : ℝ)) * PathSample.xiPairNet (extractHyper θ') i j))) θ
        * ENNReal.ofReal (Real.exp (((2 : ℝ) / 5) * θ (.linkBeaconPerG i j)))
        * ((((PathSample.linkRegime (extractHyper θ) i j b
            - PathSample.linkRegime (extractHyper θ) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 2) := by
      have hm_wn : Measurable fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j := by
        unfold PathSample.xiPairNet PathSample.xiNet extractHyper extractHyperCoord; fun_prop
      exact (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul hm_wn))).indicator (measurableSet_le hmRtt measurable_const)).mul
        (by fun_prop)).mul
        ((Measurable.of_discrete (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) ^ 2)).comp
          ((Measurable.of_discrete (f := Int.toNat)).comp ((hreg_m b).sub (hreg_m a))))
    have hrew2 : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal ((9 / 100 : ℝ) ^ 2 * Real.exp (-12))
            * ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp (4 * PathSample.xiPairNet (extractHyper θ') i j))) p.1
            * ENNReal.ofReal (Real.exp ((2 / 5 : ℝ) * p.1 (.linkBeaconPerG i j)))
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
            * (((PathSample.linkRegime (extractHyper p.1) i j b
                - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal ((9 / 100 : ℝ) ^ 2 * Real.exp (-12))
          * (({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
                (fun θ' => ENNReal.ofReal (Real.exp ((2 * (2 : ℝ)) * PathSample.xiPairNet (extractHyper θ') i j))) p.1
              * ENNReal.ofReal (Real.exp (((2 : ℝ) / 5) * p.1 (.linkBeaconPerG i j)))
              * ((((PathSample.linkRegime (extractHyper p.1) i j b
                  - PathSample.linkRegime (extractHyper p.1) i j a).toNat + 1 : ℕ) : ℝ≥0∞) ^ 2)) :=
      fun p => by
        rw [show (2 * (2 : ℝ)) = 4 by norm_num]
        simp only [sq, mul_assoc]
    simp_rw [hrew2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_unified_fst hm_inner]
    have hc2 := hprod_core 2 (Or.inr rfl)
    simp only [Nat.cast_ofNat, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hc2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc2 zero_le) zero_le).trans_eq ?_
    have h1 := fpTruncXiNetExp_nonneg 4 B
    have h2 := fpLinkSwFactor2_nonneg hW
    rw [show (2 * (2 : ℝ)) = 4 by norm_num]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; unfold fpBeaconWinTruncSq
    have hex : Real.exp ((2 / 5 : ℝ) ^ 2 / 2) * Real.exp (-12) * Real.exp ((2 / 5 : ℝ) ^ 2 / 2)
        = Real.exp (-12 + 8 / 100 + 8 / 100) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    calc Real.exp ((2 / 5 : ℝ) ^ 2 / 2) * ((9 / 100 : ℝ) ^ 2 * Real.exp (-12)
            * (2 * fpTruncXiNetExp 4 B * (Real.exp ((2 / 5 : ℝ) ^ 2 / 2) * fpLinkSwFactor2 (b - a))))
        = (9 / 100 : ℝ) ^ 2 * (Real.exp ((2 / 5 : ℝ) ^ 2 / 2) * Real.exp (-12)
            * Real.exp ((2 / 5 : ℝ) ^ 2 / 2))
            * fpLinkSwFactor2 (b - a) * (2 * fpTruncXiNetExp 4 B) := by ring
      _ = _ := by rw [hex]

end SlowNetworkDelayWindowBounds

end Unisono.Solutions.Tight
