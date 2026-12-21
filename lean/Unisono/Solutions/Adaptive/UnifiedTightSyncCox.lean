-- SPDX-License-Identifier: AGPL-3.0-only
module
import Mathlib.Algebra.Order.Chebyshev
public import Unisono.Solutions.Adaptive.UnifiedTightDevSharp
public import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
public import Unisono.Solutions.Adaptive.UnifiedTightSyncLive
public import Unisono.Solutions.Adaptive.UnifiedTightClockRead
public import Unisono.Spec.Models.ProofPriorReal
import Unisono.Solutions.Adaptive.UnifiedQueueModulation

/-!
# Truncated Full-Prior Network Sync Disturbance Moments & `beaconWait` Suprema (`UnifiedTightSyncCox`)

The network, interface and clock-drift moments use the supplied
population. The volatility and beacon estimates below still use the
historical law. The gate threshold `B` and cell width `W` are symbolic.

1. **Section 1 (`TruncatedMacroAndVolHelpers`):**
   - `sigmoid_le_exp_pow` (`sigmoid x ≤ exp (α * x)` for `α ∈ [0, 1]`),
   - Taylor bounds `exp_neg_le_six_div_cube` and `exp_neg_le_24_div_pow4`,
   - Sharp `exp(vol)` & `exp(2 * vol)` Gaussian bounds (`fpVolExpPow`),
   - `unified_baseRtt_trunc_xiPairNet_exp_le` (`≤ 2 * fpTruncXiNetExp α B`) and
     `lintegral_hyper_trunc_xiPairNet_mul_indep`,
   - Exact `txNicBase + rxNicBase = nicShare * hostNicScale` identity & truncated `L¹`/`L²` bounds,
   - Clock guard failure over all intervals passing the peer reply-lag check.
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
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (rttLogVariance)
open Unisono.Spec.Processes (Cells cellsLaw pauseLaw pausedPath pausedPath_zero pausedPath_monotone measurable_pausedPath hasLaw_pausedPath_sub pairOf)
open Unisono.Solutions.Adaptive.Unified (lintegral_exp_of_hasLaw_gaussian hasLaw_hyperCoord_fp indepFun_hyper_of_disjoint lintegral_unified_fst sigmoid_le_exp_pow gaussianReal_Ioi_le_komatsuTail komatsuTail)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Truncated Macro Bounds, Volatility `exp(vol)` Integrals & `hrtt0` Bound -/

section TruncatedMacroAndVolHelpers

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

section AdmittedNetwork
set_option linter.concreteInstances false

open Unisono.Solutions.Adaptive.Unified.QueueModulation (Reads)
open Unisono.Solutions.Adaptive.Unified (lintegral_mul_of_indepFun)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (admittedNicMoments)
variable [pop : WorldPrior ℝ]

private def routeCoords {i j : H} (hij : i ≠ j) : Set (HyperCoord H R) :=
  {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .xiPairRoute (pairOf i j hij),
    .pairBaseRttG (pairOf i j hij)}

private theorem base_reads [DecidableEq H] {i j : H} (hij : i ≠ j) :
    Reads (routeCoords hij) (fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) i j) := by
  refine ⟨measurable_baseRtt_hyper _ _, ?_⟩
  intro θ θ' he
  unfold PathSample.baseRtt PathSample.xiPairNet PathSample.xiNet extractHyper extractHyperCoord
  rw [dite_eq_right hij, dite_eq_right hij]
  dsimp only
  rw [he .xiGlobalNet (by simp [routeCoords]), he (.xiHostNet i) (by simp [routeCoords]),
    he (.xiHostNet j) (by simp [routeCoords]), he (.xiPairRoute (pairOf i j hij)) (by simp [routeCoords]),
    he (.pairBaseRttG (pairOf i j hij)) (by simp [routeCoords])]

private theorem gated_score_reads [DecidableEq H] {i j : H} (hij : i ≠ j)
    {X : HyperSpace H R → ℝ} (hx : Reads (routeCoords hij) X) (α B : ℝ) :
    Reads (routeCoords hij) (fun θ =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => ENNReal.ofReal (Real.exp (α * X θ'))) θ) := by
  refine ⟨Measurable.indicator (hx.meas.const_mul α).exp.ennreal_ofReal
    (measurableSet_le (measurable_baseRtt_hyper _ _) measurable_const), ?_⟩
  intro θ θ' he
  have h := (base_reads hij).agree θ θ' he
  simp only [Set.indicator, Set.mem_ofPred_eq, h, hx.agree θ θ' he]

private theorem host_reads {i j h : H} (hij : i ≠ j) (hh : h = i ∨ h = j) :
    Reads (routeCoords hij) (fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h) := by
  refine ⟨by unfold PathSample.xiNet extractHyper extractHyperCoord; fun_prop, ?_⟩
  intro θ θ' he
  unfold PathSample.xiNet extractHyper extractHyperCoord
  dsimp only
  rw [he .xiGlobalNet (by simp [routeCoords]), he (.xiHostNet h)
    (by rcases hh with rfl | rfl <;> simp [routeCoords])]

variable [support : TimingSupport pop]

/-- The maximum equals one of the two scores for every draw. This
comparison works even when α is negative. -/
theorem unified_baseRtt_trunc_xiPairNet_exp_le [DecidableEq H] {i j : H} (hij : i ≠ j)
    (α B : ℝ) :
    ∫⁻ θ : HyperSpace H R,
        ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
          (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiPairNet (extractHyper θ') i j))) θ
        ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * fpTruncXiNetExp α B) := by
  let f := fun h (θ : HyperSpace H R) =>
    ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
      (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ') h))) θ
  have hm : Measurable (f i) :=
    (gated_score_reads hij (host_reads hij (Or.inl rfl)) α B).meas
  refine le_trans (b := ∫⁻ θ, f i θ + f j θ ∂hyperMeasure) (lintegral_mono fun θ => ?_) ?_
  · unfold f
    simp only [Set.indicator, Set.mem_ofPred_eq, PathSample.xiPairNet]
    split
    · rcases le_total (PathSample.xiNet (extractHyper θ) i)
          (PathSample.xiNet (extractHyper θ) j) with h | h
      · rw [max_eq_right h]; exact le_add_left le_rfl
      · rw [max_eq_left h]; exact le_add_right le_rfl
    · exact zero_le
  rw [lintegral_add_left hm, two_mul, ENNReal.ofReal_add (fpTruncXiNetExp_nonneg ..)
    (fpTruncXiNetExp_nonneg ..)]
  exact add_le_add (unified_baseRtt_trunc_xiNet_exp_le hij (Or.inl rfl) α B)
    (unified_baseRtt_trunc_xiNet_exp_le hij (Or.inr rfl) α B)

/-- Other independent marks can be integrated separately from
the joint admission and endpoint score charge. -/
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
  obtain ⟨f', hm, he⟩ := hf_only
  have hf : Reads T f := by
    refine ⟨?_,fun θ θ' eq => ?_⟩
    · rw [show f = fun θ => f' (fun c => θ c.1) from funext he]
      exact hm.comp (show Measurable (fun θ : HyperSpace H R =>
        fun c : {c : HyperCoord H R // c ∈ T} => θ c.1) by fun_prop)
    · rw [he,he]
      exact congrArg f' (funext fun c => eq _ c.2)
  have h : Reads (routeCoords hij) (fun θ : HyperSpace H R =>
      PathSample.xiPairNet (extractHyper θ) i j) := by
    have hi := host_reads (R := R) hij (Or.inl rfl)
    have hj := host_reads (R := R) hij (Or.inr rfl)
    exact ⟨hi.meas.max hj.meas,fun θ θ' eq => congrArg₂ max (hi.agree θ θ' eq) (hj.agree θ θ' eq)⟩
  have hg := gated_score_reads hij h α B
  rw [lintegral_mul_of_indepFun hg.meas hf.meas (hg.indep hf hdisj)]
  exact mul_le_mul' (unified_baseRtt_trunc_xiPairNet_exp_le hij α B) hf_int

omit support in
/-- The same split innovation enters with opposite signs. The two
directions sum to the host's share of its interface scale. -/
theorem txNicBase_add_rxNicBase_eq (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) :
    PathSample.txNicBase θ ω h + PathSample.rxNicBase θ ω h =
      pop.nicShare * PathSample.hostNicScale θ h := by
  unfold PathSample.txNicBase PathSample.rxNicBase
  rw [← mul_add, neg_mul, sigmoid_add_neg, mul_one]

def fpNicBasePairTruncMoment (B : ℝ) (k : ℕ) : ℝ :=
  (pop.nicShare * pop.nic.median)^k *
    (Real.exp (((k : ℝ) * pop.nic.logSd)^2 / 2) * fpTruncXiNetExp (k * pop.nic.slope) B)

def fpNicBasePairTruncL1 (B : ℝ) : ℝ := fpNicBasePairTruncMoment B 1
def fpNicBasePairTruncSq (B : ℝ) : ℝ := fpNicBasePairTruncMoment B 2

omit support in
theorem admittedNicMoments_real (B : ℝ) :
    admittedNicMoments Real.pi B = (fpNicBasePairTruncL1 B, fpNicBasePairTruncSq B) := by
  unfold admittedNicMoments fpNicBasePairTruncL1 fpNicBasePairTruncSq fpNicBasePairTruncMoment
  simp only [admittedNetExpUpper_real, Nat.cast_one, Nat.cast_ofNat, pow_one, pow_two,
    show (sQ 2 1 : ℝ) = 2 by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num]
  rfl

private def gatedNic [DecidableEq H] (i j h : H) (B : ℝ) (k : ℕ)
    (θ : HyperSpace H R) : ℝ≥0∞ :=
  ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
    (fun θ' => ENNReal.ofReal ((pop.nicShare * PathSample.hostNicScale (extractHyper θ') h)^k)) θ

omit support in
private theorem gatedNic_measurable [DecidableEq H] (i j h : H) (B : ℝ) (k : ℕ) :
    Measurable (gatedNic (R := R) i j h B k) := by
  refine Measurable.indicator ?_ (measurableSet_le (measurable_baseRtt_hyper i j) measurable_const)
  unfold PathSample.hostNicScale PathSample.logNorm PathSample.xiNet extractHyper extractHyperCoord
  fun_prop

private theorem hostNic_trunc_le [DecidableEq H] {i j h : H} (hij : i ≠ j)
    (hh : h = i ∨ h = j) (B : ℝ) (k : ℕ) :
    ∫⁻ θ : HyperSpace H R, gatedNic i j h B k θ ∂hyperMeasure ≤
      ENNReal.ofReal (fpNicBasePairTruncMoment B k) := by
  let scale := pop.nicShare * pop.nic.median
  let α := (k : ℝ) * pop.nic.slope
  let sd := (k : ℝ) * pop.nic.logSd
  let g := fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp (sd * θ (.hostNicScaleG h)))
  let f := fun θ : HyperSpace H R =>
    ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
      (fun θ' => ENNReal.ofReal (Real.exp (α * PathSample.xiNet (extractHyper θ') h))) θ
  have hf : Reads (routeCoords hij) f := gated_score_reads hij (host_reads hij hh) α B
  have hg : Reads {.hostNicScaleG h} g :=
    ⟨by unfold g; fun_prop, fun θ θ' eq => by unfold g; rw [eq (.hostNicScaleG h) rfl]⟩
  have hm := support.positive pop.nic.median (by simp [WorldPrior.positiveInputs])
  have hs := pow_nonneg (mul_pos support.nic hm).le k
  have he (θ : HyperSpace H R) :
      gatedNic i j h B k θ = ENNReal.ofReal (scale^k) * (g θ * f θ) := by
    unfold gatedNic f
    by_cases hb : PathSample.baseRtt (extractHyper θ) i j ≤ B
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
      unfold g PathSample.hostNicScale PathSample.logNorm
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hs, ← Real.exp_add,
        add_assoc, Real.exp_add, Real.exp_log hm, ← mul_assoc, mul_pow, ← Real.exp_natCast_mul]
      dsimp only [scale, sd, α, extractHyper, extractHyperCoord, id_eq]
      congr 3
      ring
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, mul_zero, mul_zero]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_of_indepFun hg.meas hf.meas (hg.indep hf (by simp [routeCoords])),
    fpNicBasePairTruncMoment, ENNReal.ofReal_mul hs, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hint : ∫⁻ θ, g θ ∂hyperMeasure = ENNReal.ofReal (Real.exp (sd^2 / 2)) :=
    lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp _) sd
  rw [hint]
  exact mul_le_mul_right (mul_le_mul_right (unified_baseRtt_trunc_xiNet_exp_le hij hh α B) _) _

/-- Integrate the two host margins after applying the convexity bound
pointwise. The hosts need not be independent. -/
private theorem nicPair_moment [DecidableEq H] {i j : H} (hij : i ≠ j)
    (B : ℝ) (k : ℕ) (avg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ((x+y)/2)^k ≤ (1/2) * (x^k + y^k)) :
    ∫⁻ p : UnifiedSpace H R,
      ({p' : UnifiedSpace H R | PathSample.baseRtt (extractHyper p'.1) i j ≤ B}).indicator
        (fun p' => ENNReal.ofReal
          ((((PathSample.txNicBase (extractHyper p'.1) (extractDyn p'.2) i +
            PathSample.rxNicBase (extractHyper p'.1) (extractDyn p'.2) j) +
            (PathSample.txNicBase (extractHyper p'.1) (extractDyn p'.2) j +
            PathSample.rxNicBase (extractHyper p'.1) (extractDyn p'.2) i)) / 2)^k)) p
      ∂unifiedMeasure ≤ ENNReal.ofReal (fpNicBasePairTruncMoment B k) := by
  let f (h : H) := gatedNic (R := R) i j h B k
  have hm (h) : Measurable (f h) := gatedNic_measurable i j h B k
  let half := ENNReal.ofReal (1 / 2)
  refine le_trans (b := ∫⁻ p : UnifiedSpace H R, half * (f i p.1 + f j p.1) ∂unifiedMeasure)
    (lintegral_mono fun p => ?_) ?_
  · unfold f gatedNic
    by_cases h : PathSample.baseRtt (extractHyper p.1) i j ≤ B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h,
        add_comm (PathSample.txNicBase _ _ j), add_add_add_comm, add_comm (PathSample.rxNicBase _ _ j),
        txNicBase_add_rxNicBase_eq, txNicBase_add_rxNicBase_eq]
      have hp (h : H) : 0 ≤ pop.nicShare * PathSample.hostNicScale (extractHyper p.1) h :=
        (mul_pos support.nic (PathSample.logNorm_pos _ _ _)).le
      unfold half
      rw [← ENNReal.ofReal_add (pow_nonneg (hp i) k) (pow_nonneg (hp j) k),
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (avg _ _ (hp i) (hp j))
    · rw [Set.indicator_of_notMem h]; exact zero_le
  unfold half
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_unified_fst (f := fun θ => f i θ + f j θ) ((hm i).add (hm j)),
    lintegral_add_left (hm i)]
  refine (mul_le_mul_right (add_le_add (hostNic_trunc_le hij (Or.inl rfl) B k)
    (hostNic_trunc_le hij (Or.inr rfl) B k)) _).trans_eq ?_
  rw [← two_mul, ← mul_assoc, show ENNReal.ofReal (1/2) * 2 = 1 by
    have he : ENNReal.ofReal 2 = 2 := by norm_num
    rw [← he, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num, one_mul]

/-- Mean half round-trip interface charge after the propagation gate. -/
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
  simpa only [pow_one, fpNicBasePairTruncL1] using nicPair_moment (R := R) hij B 1 (by
    intro x y _ _
    exact le_of_eq (by ring))

/-- Its second moment on the same event. -/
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
  exact nicPair_moment hij B 2 (by
    intro x y _ _
    nlinarith only [sq_nonneg (x-y)])

end AdmittedNetwork

section ProbeDrift
set_option linter.concreteInstances false

open Unisono.Solutions.Adaptive.Unified.QueueModulation (Reads)
open Unisono.Solutions.Adaptive.Unified (lintegral_mul_of_indepFun)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel (pairRateRms)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (inverseRttSqUpper driftRttRisk
  pairRateEnvelope rttPrivateLoad centralCdfUpper)

private theorem drift_two : (sQ 2 1 : ℝ) = 2 := by
  change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
  norm_num

variable [pop : WorldPrior ℝ]

theorem pairRateEnvelope_real (dep : Deployment H R) (p : UnifiedSpace H R) (h : H) :
    pairRateEnvelope (hostClockRateEnv p dep.sender) (hostClockRateEnv p h)
      = hostPairClockRate dep p h := by
  unfold pairRateEnvelope
  rw [drift_two, maxClockLogRateK_eq]
  rfl

private theorem inverseRttSqUpper_real (pairs : ℕ) :
    inverseRttSqUpper Real.pi pairs =
      (pop.rtt.median⁻¹)^2 * (2 * Real.exp (2 * rttLogVariance) *
        centralCdfUpper Real.pi (-2 * rttPrivateLoad / Real.sqrt 2) pairs) := by
  unfold inverseRttSqUpper
  rw [drift_two, pow_two, ← one_div pop.rtt.median]
  rfl

private theorem driftRttRisk_real (rate Δ : ℝ) (pairs : ℕ) :
    driftRttRisk Real.pi rate Δ pairs =
      min 1 ((rate * Real.exp (2 * maxClockLogRate) * Δ)^2 * inverseRttSqUpper Real.pi pairs) := by
  unfold driftRttRisk
  rw [drift_two, maxClockLogRateK_eq, pow_two]
  rfl

variable [DecidableEq H] [TimingSupport pop]

/-- Exponential tilting by the inverse square shifts the *selected*
host by the negative of the shift used for the second moment. -/
theorem inverseRttSq_lintegral_le {i j : H} (hij : i ≠ j) (pairs : ℕ) :
    (∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i j)⁻¹ ^ 2)
        ∂hyperMeasure) ≤ ENNReal.ofReal (inverseRttSqUpper Real.pi pairs) := by
  let z := pairOf i j hij
  have he (θ : HyperSpace H R) :
      ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i j)⁻¹ ^ 2) =
        ENNReal.ofReal (pop.rtt.median⁻¹ ^ 2) * ENNReal.ofReal (Real.exp
          (-2 * (sharedRttLog z θ + rttPrivateLoad * max (θ (.xiHostNet i)) (θ (.xiHostNet j))))) := by
    rw [baseRtt_private hij, ← rttPrivateLoad_eq, mul_inv, mul_pow,
      ← Real.exp_neg, ← Real.exp_natCast_mul, ENNReal.ofReal_mul (sq_nonneg _)]
    push_cast
    rw [mul_neg, neg_mul]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, rtt_exp_moment (R := R) hij z (-2),
    ← ENNReal.ofReal_mul (sq_nonneg _), inverseRttSqUpper_real,
    show (-2 : ℝ)^2 * rttLogVariance / 2 = 2 * rttLogVariance by ring]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (centralCdfUpper_bounds _ _).1 (by positivity)) (sq_nonneg _))

omit [TimingSupport pop] in
/-- The two oscillators share no hyperparameters with the propagation path.
Conditioning here is just product integration over the dynamic coordinates. -/
private theorem rate_inverse_product (dep : Deployment H R) {peer : H} (hij : dep.sender ≠ peer) :
    let f := fun p : UnifiedSpace H R => ENNReal.ofReal ((hostPairClockRate dep p peer)^2)
    let g := fun θ : HyperSpace H R =>
      ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) dep.sender peer)⁻¹ ^ 2)
    (∫⁻ p, f p * g p.1 ∂unifiedMeasure) =
      (∫⁻ p, f p ∂unifiedMeasure) * (∫⁻ θ, g θ ∂hyperMeasure) := by
  intro f g
  let S : Set (HyperCoord H R) :=
    {.hostSkewScaleG dep.sender, .hostSkewScaleG peer,
     .hostWanderAmpG dep.sender 0, .hostWanderAmpG dep.sender 1,
     .hostWanderAmpG peer 0, .hostWanderAmpG peer 1}
  have hd : Disjoint S (routeCoords hij) := by
    rw [Set.disjoint_left]
    intro c hc
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [routeCoords]
  have hg : Reads (routeCoords hij) g :=
    (base_reads hij).comp (v := fun x : ℝ => ENNReal.ofReal (x⁻¹ ^ 2)) (by fun_prop)
  have hm : Measurable f := ((measurable_pairRate (dep := dep) peer).pow_const 2).ennreal_ofReal
  have hsec (ω : DynSpace H R) :
      (∫⁻ θ, f (θ, ω) * g θ ∂hyperMeasure) =
        (∫⁻ θ, f (θ, ω) ∂hyperMeasure) * (∫⁻ θ, g θ ∂hyperMeasure) := by
    have hf : Reads S (fun θ => f (θ, ω)) := by
      refine ⟨hm.comp (measurable_id.prodMk measurable_const), ?_⟩
      intro θ θ' he
      unfold f hostPairClockRate hostClockRateEnv PathSample.hostSkewScale
        PathSample.hostWanderAmp extractHyper extractHyperCoord
      dsimp only
      rw [he (.hostSkewScaleG peer) (by simp [S]), he (.hostSkewScaleG dep.sender) (by simp [S]),
        he (.hostWanderAmpG peer 0) (by simp [S]), he (.hostWanderAmpG peer 1) (by simp [S]),
        he (.hostWanderAmpG dep.sender 0) (by simp [S]), he (.hostWanderAmpG dep.sender 1) (by simp [S])]
    exact lintegral_mul_of_indepFun hf.meas hg.meas (hf.indep hg hd)
  unfold unifiedMeasure
  rw [lintegral_prod_symm (fun p : UnifiedSpace H R => f p * g p.1)
    (hm.mul (hg.meas.comp measurable_fst)).aemeasurable]
  simp_rw [hsec]
  rw [lintegral_mul_const _ (Measurable.lintegral_prod_left hm),
    ← lintegral_prod_symm f hm.aemeasurable]

/-- One charge for the entire pair of clocks. A large ratio makes a
violation possible, regardless of how the probe intervals are chosen. -/
theorem unified_clockDrift_gt_baseRtt_prob_le (dep : Deployment H R)
    {peer : H} (hpeer : peer ≠ dep.sender) {Δ : ℝ} (_hΔ : 0 ≤ Δ) (pairs : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R |
        PathSample.baseRtt (extractHyper p.1) dep.sender peer
          < hostPairClockRate dep p peer * Real.exp (2 * maxClockLogRate) * Δ}
      ≤ ENNReal.ofReal (driftRttRisk Real.pi pairRateRms Δ pairs) := by
  rw [driftRttRisk_real, ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  let f := fun p : UnifiedSpace H R => ENNReal.ofReal ((hostPairClockRate dep p peer)^2)
  let g := fun θ : HyperSpace H R =>
    ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) dep.sender peer)⁻¹ ^ 2)
  let D := (Real.exp (2 * maxClockLogRate) * Δ)^2
  have hf : Measurable f := ((measurable_pairRate (dep := dep) peer).pow_const 2).ennreal_ofReal
  have hg : Measurable g :=
    (((base_reads hpeer.symm).meas.inv).pow_const 2).ennreal_ofReal
  have hd : 0 ≤ D := sq_nonneg _
  refine (meas_le_lintegral₀ (f := fun p => ENNReal.ofReal D * (f p * g p.1))
    (measurable_const.mul (hf.mul (hg.comp measurable_fst))).aemeasurable ?_).trans ?_
  · intro p h
    have hp := PathSample.baseRtt_pos (extractHyper p.1) dep.sender peer
    have hr : 1 ≤ (hostPairClockRate dep p peer * Real.exp (2 * maxClockLogRate) * Δ) /
        PathSample.baseRtt (extractHyper p.1) dep.sender peer := (one_le_div hp).mpr (le_of_lt h)
    have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hr 2
    rw [one_pow, div_eq_mul_inv, mul_pow] at hq
    dsimp only [f,g]
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hq.trans_eq (by unfold D; ring))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, rate_inverse_product dep hpeer.symm]
  refine (mul_le_mul' le_rfl (mul_le_mul' (pairRate_sq_lintegral_le (dep := dep) peer)
    (inverseRttSq_lintegral_le (R := R) hpeer.symm pairs))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hd]
  congr 1
  unfold D
  ring

/-- All intervals satisfying the peer-clock reply-lag check, including
those selected after overwrites, satisfy the clock guard except on this
one event. No union bound over timestamps or probes is needed. -/
theorem unified_probeClock_failure_le (dep : Deployment H R)
    {peer : H} (hpeer : peer ≠ dep.sender) {lag : ℝ} (hlag : 0 ≤ lag) (pairs : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R | ¬ ProbeClockSafe dep p peer lag}
      ≤ ENNReal.ofReal (driftRttRisk Real.pi pairRateRms
        (Real.exp maxClockLogRate * lag) pairs) := by
  refine (measure_mono ?_).trans (unified_clockDrift_gt_baseRtt_prob_le dep hpeer
    (mul_nonneg (Real.exp_pos _).le hlag) pairs)
  intro p hp
  by_contra hn
  apply hp
  intro t₁ t₂ ht hwin
  let rs := ((unifiedWorld dep p).clock dep.sender).read
  let rh := ((unifiedWorld dep p).clock peer).read
  have hdt : t₂ - t₁ ≤ Real.exp maxClockLogRate * lag := by
    have h := mul_le_mul_of_nonneg_left
      ((unifiedWorld_clock_sub_bounds dep p peer ht).1.trans hwin) (Real.exp_pos maxClockLogRate).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  have hd := (unifiedWorld_clock_sub_bounds dep p dep.sender ht).2.trans
    (mul_le_mul_of_nonneg_left hdt (Real.exp_pos _).le)
  have hs : 0 ≤ rs t₂ - rs t₁ :=
    sub_nonneg.mpr (((unifiedWorld dep p).clock dep.sender).strictMono.monotone ht)
  have h := unifiedWorld_clockOffset_sub_abs_le_pair dep p peer t₁ t₂
  change |(rh t₂ - rs t₂) - (rh t₁ - rs t₁)| ≤ hostPairClockRate dep p peer * |rs t₂ - rs t₁| at h
  rw [abs_of_nonneg hs] at h
  have hb := (le_abs_self _).trans (h.trans
    (mul_le_mul_of_nonneg_left hd (hostPairClockRate_nonneg dep p peer)))
  have hdiff : (rh t₂ - rh t₁) - (rs t₂ - rs t₁) = (rh t₂ - rs t₂) - (rh t₁ - rs t₁) := by ring
  change (rh t₂ - rh t₁) - (rs t₂ - rs t₁) ≤ _
  rw [hdiff]
  refine hb.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_of_not_gt hn)
    (Real.exp_pos (-maxClockLogRate)).le))
  have hx : Real.exp (-maxClockLogRate) * Real.exp (2 * maxClockLogRate) = Real.exp maxClockLogRate := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination -(hostPairClockRate dep p peer * (Real.exp maxClockLogRate * lag)) * hx

end ProbeDrift

end TruncatedMacroAndVolHelpers

/-! ## Section 2: Truncated Slow-Delay Window Suprema (`beaconWait`, `dynBaseDelay`) & Jitter Scales -/

section SlowNetworkDelayWindowBounds
open scoped Unisono.Spec.ProofPrior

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
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by prior_values; norm_num) (sigmoid_pos _).le)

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
    unfold PathSample.beaconAmp; exact mul_nonneg (by prior_values; norm_num) (sigmoid_pos _).le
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
    (fun _ _ => by unfold PathSample.beaconAmp; exact mul_nonneg (by prior_values; norm_num) (sigmoid_pos _).le)
    hmem
  have hidx : mLo + ((m - mLo).toNat : ℤ) = m := by omega
  rwa [hidx] at hle

section LinkSwitch
set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ]

def fpLinkSwFactor1 := regimeCountMean pop.linkSwitchRate
def fpLinkSwFactor2 := regimeCountSecond pop.linkSwitchRate

theorem fpLinkSwFactor1_nonneg {W : ℝ} (hW : 0 ≤ W) : 0 ≤ fpLinkSwFactor1 W := by
  unfold fpLinkSwFactor1 regimeCountMean
  have := scaleMoment_pos pop.linkSwitchRate 1
  positivity

theorem fpLinkSwFactor2_nonneg {W : ℝ} (hW : 0 ≤ W) : 0 ≤ fpLinkSwFactor2 W := by
  unfold fpLinkSwFactor2 regimeCountSecond
  have := scaleMoment_pos pop.linkSwitchRate 1
  have := scaleMoment_pos pop.linkSwitchRate 2
  positivity

end LinkSwitch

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
      have hcomp := Unisono.Spec.Streaming.pauseLaw_dirac_one_compl_intRange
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
      have hcomp := Unisono.Spec.Streaming.pauseLaw_dirac_one_compl_intRange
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
  have hsum_dir : ∀ n : ℕ, Unisono.Spec.Processes.sumLaw (Measure.dirac (1 : ℝ)) n
      = Measure.dirac (n : ℝ) := fun n => by
    induction n with
    | zero => simp [Unisono.Spec.Processes.sumLaw]
    | succ n ih => simp only [Unisono.Spec.Processes.sumLaw, ih, Measure.dirac_conv_dirac,
        Nat.cast_succ]
  unfold pauseLaw
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal ((1 + x) ^ 2)
        ∂(poissonMeasure r {n} • Unisono.Spec.Processes.sumLaw (Measure.dirac 1) n)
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
    rw [← lintegral_countable', Unisono.Spec.Processes.lintegral_natCast_poisson r]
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

/-- The two marks of the product law are independent. The intensity is random
even when the integration interval has fixed endpoints. -/
theorem regimeCount_moments_eq (law : Unisono.Spec.Scale ℝ)
    {z : HyperSpace H R → ℝ} {cells : HyperSpace H R → Cells}
    (hz : HasLaw z (gaussianReal 0 1) hyperMeasure)
    (hc : HasLaw cells (cellsLaw 1 (Measure.dirac 1)) hyperMeasure)
    (hzm : Measurable z) (hsw_m : Measurable cells) (hi : IndepFun z cells hyperMeasure)
    {a b : Time} (hab : a ≤ b) :
    let rate := fun θ => PathSample.logNorm (Real.log law.median) law.logSd (z θ)
    let count := fun θ => (1 : ℝ) + ((regimeIdx (pausedPath (cells θ)) (rate θ) b -
      regimeIdx (pausedPath (cells θ)) (rate θ) a : ℤ) : ℝ)
    (∫⁻ θ, ENNReal.ofReal (count θ) ∂hyperMeasure = ENNReal.ofReal (regimeCountMean law (b - a))) ∧
    (∫⁻ θ, ENNReal.ofReal (count θ ^ 2) ∂hyperMeasure = ENNReal.ofReal (regimeCountSecond law (b - a))) := by
  intro rate count
  have hm : Measurable (PathSample.logNorm (Real.log law.median) law.logSd) := by
    unfold PathSample.logNorm; fun_prop
  have hlam_m : Measurable rate := hm.comp hzm
  have hind : IndepFun rate cells hyperMeasure := hi.comp hm measurable_id
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hlam_m.aemeasurable hsw_m.aemeasurable).mp hind
  rw [hc.map_eq] at hmap
  have hae : ∀ᵐ lam ∂(hyperMeasure.map rate), 0 ≤ lam := by
    rw [ae_map_iff hlam_m.aemeasurable measurableSet_Ici]
    exact Eventually.of_forall fun θ => (PathSample.logNorm_pos _ _ _).le
  have hlam1 : ∫⁻ θ, ENNReal.ofReal (rate θ) ∂hyperMeasure =
      ENNReal.ofReal (scaleMoment law 1) := by
    have hh := scaleMoment_eq law hz 1
    simp only [pow_one] at hh
    exact hh
  have hlam2 : ∫⁻ θ, ENNReal.ofReal ((rate θ)^2) ∂hyperMeasure =
      ENNReal.ofReal (scaleMoment law 2) := scaleMoment_eq law hz 2
  have hfirst := scaleMoment_pos law 1
  have hsecond := scaleMoment_pos law 2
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
    change ∫⁻ θ, ENNReal.ofReal (1 + ((regimeIdx (pausedPath (cells θ))
        (rate θ) b
        - regimeIdx (pausedPath (cells θ))
        (rate θ) a : ℤ) : ℝ)) ∂hyperMeasure = _
    rw [← h1]
    have hinner : ∀ᵐ lam ∂(hyperMeasure.map rate),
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
        ENNReal.ofReal (1 + rate θ * (b - a))
        = 1 + ENNReal.ofReal (b - a)
            * ENNReal.ofReal (rate θ) := fun θ => by
      have hl0 : 0 ≤ rate θ := (PathSample.logNorm_pos _ _ _).le
      rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg hl0 (sub_nonneg.mpr hab)),
        ENNReal.ofReal_one, mul_comm, ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
    simp_rw [hadd2]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlam1, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab),
      ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (sub_nonneg.mpr hab) hfirst.le)]
    congr 1; unfold regimeCountMean; ring
  · have h1 := lintegral_map (μ := hyperMeasure) (hF_m 2) (hlam_m.prodMk hsw_m)
    rw [hmap, lintegral_prod _ (hF_m 2).aemeasurable] at h1
    change ∫⁻ θ, (fun q : ℝ × Cells => ENNReal.ofReal ((1 + ((regimeIdx (pausedPath q.2) q.1 b
        - regimeIdx (pausedPath q.2) q.1 a : ℤ) : ℝ)) ^ 2))
        (rate θ, cells θ) ∂hyperMeasure = _
    rw [← h1]
    have hinner : ∀ᵐ lam ∂(hyperMeasure.map rate),
        (∫⁻ c : Cells, ENNReal.ofReal ((1 + ((regimeIdx (pausedPath c) lam b
          - regimeIdx (pausedPath c) lam a : ℤ) : ℝ)) ^ 2) ∂cellsLaw 1 (Measure.dirac 1))
        = ENNReal.ofReal (1 + 3 * lam * (b - a) + (lam * (b - a)) ^ 2) :=
      hae.mono fun lam hlam => lintegral_one_add_regimeSub_sq_eq hlam hab
    rw [lintegral_congr_ae hinner, lintegral_map (by fun_prop) hlam_m]
    have hadd3 : ∀ θ : HyperSpace H R,
        ENNReal.ofReal (1 + 3 * rate θ * (b - a)
          + (rate θ * (b - a)) ^ 2)
        = 1 + ENNReal.ofReal (3 * (b - a))
            * ENNReal.ofReal (rate θ)
          + ENNReal.ofReal ((b - a) ^ 2)
            * ENNReal.ofReal ((rate θ) ^ 2) := fun θ => by
      have hW0 : 0 ≤ b - a := sub_nonneg.mpr hab
      have hl0 : 0 ≤ rate θ := (PathSample.logNorm_pos _ _ _).le
      rw [mul_pow, mul_comm (rate θ ^ 2) _,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
        show 3 * rate θ * (b - a)
          = (3 * (b - a)) * rate θ by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hadd3]
    have hm_lhs : Measurable fun θ : HyperSpace H R =>
        (1 : ℝ≥0∞) + ENNReal.ofReal (3 * (b - a))
          * ENNReal.ofReal (rate θ) :=
      measurable_const.add (measurable_const.mul (ENNReal.measurable_ofReal.comp hlam_m))
    rw [lintegral_add_left hm_lhs, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlam1, hlam2,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 3 * (b - a)),
      ← ENNReal.ofReal_mul (sq_nonneg (b - a)),
      ← ENNReal.ofReal_add (by norm_num) (by have := hfirst.le; positivity),
      ← ENNReal.ofReal_add (by have := hfirst.le; positivity) (by positivity)]
    congr 1; unfold regimeCountSecond; ring

set_option linter.concreteInstances false in
theorem unified_linkRegime_count_moments_eq [pop : WorldPrior ℝ] (i j : H) {a b : Time} (hab : a ≤ b) :
    (∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal ((1 + ((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ))) ∂hyperMeasure
      = ENNReal.ofReal (fpLinkSwFactor1 (b - a)))
    ∧ (∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal ((1 + ((PathSample.linkRegime (extractHyper θ) i j b
          - PathSample.linkRegime (extractHyper θ) i j a : ℤ) : ℝ)) ^ 2) ∂hyperMeasure
      = ENNReal.ofReal (fpLinkSwFactor2 (b - a))) := by
  have hz := Unisono.Solutions.Adaptive.Unified.QueueModulation.Reads.coord
    (HyperCoord.swLinkRateG i j : HyperCoord H R)
  have hc := Unisono.Solutions.Adaptive.Unified.QueueModulation.Reads.coord
    (HyperCoord.swLinkCells i j : HyperCoord H R)
  exact regimeCount_moments_eq pop.linkSwitchRate (hasLaw_hyperCoord_fp _) (hasLaw_hyperCoord_fp _)
    hz.meas hc.meas (hz.indep hc (by simp)) hab

/-- Closed-form truncated `L¹` and `L²` bounds on `beaconWaitWinSup i j a b` over `{baseRtt i j ≤ B}`
using `sigmoid x ≤ exp ((1 / 2) * x)` and the beacon parameters of `ProofPrior.law`. -/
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
    refine (mul_le_mul_of_nonneg_left h1 (by prior_values; norm_num)).trans_eq ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hreg_m : ∀ t : Time, Measurable fun θ : HyperSpace H R =>
      PathSample.linkRegime (extractHyper θ) i j t := fun t => by
    have hrew : (fun θ : HyperSpace H R => PathSample.linkRegime (extractHyper θ) i j t)
        = fun θ => ⌊pausedPath (θ (.swLinkCells i j))
            (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * θ (.swLinkRateG i j)) * t)⌋ := funext fun _ => rfl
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
                (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * u ⟨.swLinkRateG i j, by simp [T1]⟩)) b
              - regimeIdx (pausedPath (u ⟨.swLinkCells i j, by simp [T1]⟩))
                (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * u ⟨.swLinkRateG i j, by simp [T1]⟩)) a).toNat
              + 1 : ℕ) : ℝ≥0∞) ^ k), ?_, fun _ => rfl⟩
      have hm_lam : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * u ⟨.swLinkRateG i j, by simp [T1]⟩) := by fun_prop
      let cSw : {c : HyperCoord H R // c ∈ T1} := ⟨.swLinkCells i j, by simp [T1]⟩
      have hm_cells : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          (u cSw : Cells) := measurable_pi_apply cSw
      have hm_rb : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          regimeIdx (pausedPath (u cSw))
            (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * u ⟨.swLinkRateG i j, by simp [T1]⟩)) b :=
        Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
          (hm_cells.prodMk (hm_lam.mul_const b)))
      have hm_ra : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          regimeIdx (pausedPath (u cSw))
            (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * u ⟨.swLinkRateG i j, by simp [T1]⟩)) a :=
        Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
          (hm_cells.prodMk (hm_lam.mul_const a)))
      have hm_n : Measurable fun u : ((c : {c : HyperCoord H R // c ∈ T1}) → c.1.Val) =>
          ((((regimeIdx (pausedPath (u ⟨.swLinkCells i j, by simp [T1]⟩))
                (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * u ⟨.swLinkRateG i j, by simp [T1]⟩)) b
              - regimeIdx (pausedPath (u ⟨.swLinkCells i j, by simp [T1]⟩))
                (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * u ⟨.swLinkRateG i j, by simp [T1]⟩)) a).toNat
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
              (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * v ⟨.swLinkRateG i j, by simp⟩)) b
            - regimeIdx (pausedPath (v ⟨.swLinkCells i j, by simp⟩))
              (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * v ⟨.swLinkRateG i j, by simp⟩)) a).toNat
            + 1 : ℕ) : ℝ≥0∞) ^ k))
          (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by
            have hm_lam : Measurable fun v : ((c : {c : HyperCoord H R //
                c ∈ ({.swLinkRateG i j, .swLinkCells i j} : Set (HyperCoord H R))}) → c.1.Val) =>
                Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * v ⟨.swLinkRateG i j, by simp⟩) := by fun_prop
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
    dsimp only [id]; prior_values; rw [Real.exp_add, Real.exp_log (by norm_num)]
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
              (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * θ₁ (.swLinkRateG i j))) t
            = regimeIdx (pausedPath (θ₂ (.swLinkCells i j)))
              (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * θ₂ (.swLinkRateG i j))) t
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
            (by unfold PathSample.beaconAmp; exact mul_nonneg (by prior_values; norm_num) (sigmoid_pos _).le)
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
              (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * θ₁ (.swLinkRateG i j))) t
            = regimeIdx (pausedPath (θ₂ (.swLinkCells i j)))
              (Real.exp (Real.log WorldPrior.linkSwitchRate.median + WorldPrior.linkSwitchRate.logSd * θ₂ (.swLinkRateG i j))) t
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
