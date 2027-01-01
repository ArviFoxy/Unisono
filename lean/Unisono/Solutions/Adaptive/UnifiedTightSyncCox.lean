-- SPDX-License-Identifier: AGPL-3.0-only
module
import Mathlib.Algebra.Order.Chebyshev
public import Unisono.Solutions.Adaptive.UnifiedTightDevSharp
public import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
public import Unisono.Solutions.Adaptive.UnifiedTightSyncLive
public import Unisono.Solutions.Adaptive.UnifiedTightClockRead
import Unisono.Solutions.Adaptive.UnifiedQueueModulation

/-!
# Network moments for synchronization probes

Admission selects on both endpoints and their shared route. The interface
and beacon terms keep this selection when averaging the other marks.
The beacon allowance uses the largest amplitude across link redraws.
Jitter volatility and clock drift use the supplied oscillator and noise
laws. All times and admission thresholds are symbolic.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (rttLogVariance)
open Unisono.Spec.Processes (Cells cellsLaw pauseLaw pausedPath pausedPath_zero pausedPath_monotone measurable_pausedPath hasLaw_pausedPath_sub pairOf)
open Unisono.Solutions.Adaptive.Unified (lintegral_exp_of_hasLaw_gaussian hasLaw_hyperCoord_fp
  lintegral_unified_fst sigmoid_le_exp_pow)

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

section Volatility
set_option linter.concreteInstances false
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (jitterVolatility volatilityUpper)

variable [pop : WorldPrior ℝ]

/-- Use the range of the sigmoid or its slope and the positive part
of the Gaussian mark. This requires no partition of the Gaussian. -/
def fpVolExpPow (k : ℝ) : ℝ :=
  let a := k * pop.volatilityWidth / 4
  min (Real.exp k) (Real.exp (k * sigmoid pop.volatilityCenter) * (Real.exp (a^2/2) + a/2))

theorem jitterVolatility_real (k : ℝ) : jitterVolatility k = fpVolExpPow k := by
  have two : (sQ 2 1 : ℝ) = 2 := by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num
  have four : (sQ 4 1 : ℝ) = 4 := by change ((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 4; norm_num
  unfold jitterVolatility volatilityUpper fpVolExpPow
  simp only [two, four, sigmoidK_eq, sq]
  rfl

variable [support : TimingSupport pop]

theorem fpVolExpPow_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ fpVolExpPow k := by
  have hw : 0 < pop.volatilityWidth := support.positive _ (by simp [WorldPrior.positiveInputs])
  unfold fpVolExpPow
  dsimp only
  exact le_min (Real.exp_pos _).le (by positivity)

/-- A single redraw's exponential multiplier with the most adverse
continuous modulation in its regime. -/
theorem lintegral_exp_mul_vol_gaussian_le {k : ℝ} (hk : 0 ≤ k) :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (k * sigmoid
      (pop.volatilityCenter + pop.volatilityWidth * z))) ∂gaussianReal 0 1
      ≤ ENNReal.ofReal (fpVolExpPow k) := by
  have hw : 0 < pop.volatilityWidth := support.positive _ (by simp [WorldPrior.positiveInputs])
  let a := k * pop.volatilityWidth / 4
  let C := Real.exp (k * sigmoid pop.volatilityCenter)
  unfold fpVolExpPow
  dsimp only
  rw [ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp k)) fun z =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_of_le_one_right hk (sigmoid_lt_one _).le))).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  · refine (lintegral_mono (g := fun z => ENNReal.ofReal C *
        ENNReal.ofReal (Real.exp (max 0 (a*z)))) ?_).trans ?_
    · intro z
      dsimp only [C]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sigmoid_modulation_le _ _ z k hw.le hk))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' le_rfl (gaussian_exp_positive_le (a := a) (by unfold a; positivity))

end Volatility

section AdmittedNetwork
set_option linter.concreteInstances false

open Unisono.Solutions.Adaptive.Unified.QueueModulation (Reads)
open Unisono.Solutions.Adaptive.Unified (lintegral_mul_of_indepFun)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (admittedNicMoments)
variable [pop : WorldPrior ℝ]

/-- The two endpoint scores and the route share these static coordinates. -/
def routeCoords {i j : H} (hij : i ≠ j) : Set (HyperCoord H R) :=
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
    {X : HyperSpace H R → ℝ} (hx : Reads (routeCoords hij) X) (α B : ℝ)
    {β : Type} [Zero β] [MeasurableSpace β] {f : ℝ → β} (hf : Measurable f) :
    Reads (routeCoords hij) (fun θ =>
      ({θ' : HyperSpace H R | PathSample.baseRtt (extractHyper θ') i j ≤ B}).indicator
        (fun θ' => f (Real.exp (α * X θ'))) θ) := by
  refine ⟨Measurable.indicator (hf.comp (hx.meas.const_mul α).exp)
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

/-- The departure host and the eligibility event can use common scores. -/
theorem gated_host_reads [DecidableEq H] {i j : H} (hij : i ≠ j) (α B : ℝ) :
    Reads (routeCoords hij) (fun θ : HyperSpace H R =>
      ({x : HyperSpace H R | PathSample.baseRtt (extractHyper x) i j ≤ B}).indicator
        (fun x => Real.exp (α * PathSample.xiNet (extractHyper x) i)) θ) :=
  gated_score_reads hij (host_reads hij (Or.inl rfl)) α B measurable_id

/-- Keep the route cutoff and the maximum of the endpoint scores together
when integrating a disturbance driven by an independent innovation. -/
theorem gated_pair_reads [DecidableEq H] {i j : H} (hij : i ≠ j) (α B : ℝ)
    {β : Type} [Zero β] [MeasurableSpace β] {f : ℝ → β} (hf : Measurable f) :
    Reads (routeCoords hij) (fun θ : HyperSpace H R =>
      ({x : HyperSpace H R | PathSample.baseRtt (extractHyper x) i j ≤ B}).indicator
        (fun x => f (Real.exp (α * PathSample.xiPairNet (extractHyper x) i j))) θ) := by
  have hi := host_reads (R := R) hij (Or.inl rfl)
  have hj := host_reads (R := R) hij (Or.inr rfl)
  exact gated_score_reads hij (X := fun θ => PathSample.xiPairNet (extractHyper θ) i j)
    ⟨hi.meas.max hj.meas,fun θ θ' eq => congrArg₂ max (hi.agree θ θ' eq) (hj.agree θ θ' eq)⟩ α B hf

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
    (gated_score_reads hij (host_reads hij (Or.inl rfl)) α B ENNReal.measurable_ofReal).meas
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

/-- An unnormalized exponential moment of an endpoint score or their
maximum on the *same* base-RTT event as the probe. Independent counts
and marks can use either the marginal or the joint Gaussian estimate. -/
structure TruncatedScore [DecidableEq H] (i j : H) (B : ℝ) (X : HyperSpace H R → ℝ) where
  value : ℝ → ℝ
  nonneg : ∀ α, 0 ≤ value α
  mean : ∀ α, (∫⁻ θ : HyperSpace H R,
    ({q : HyperSpace H R | PathSample.baseRtt (extractHyper q) i j ≤ B}).indicator
      (fun q => ENNReal.ofReal (Real.exp (α * X q))) θ ∂hyperMeasure) ≤ ENNReal.ofReal (value α)

def TruncatedScore.host [DecidableEq H] {i j h : H} (hij : i ≠ j) (hh : h = i ∨ h = j) (B : ℝ) :
    TruncatedScore i j B (fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h) :=
  ⟨fun α => fpTruncXiNetExp α B, fun α => fpTruncXiNetExp_nonneg α B,
    fun α => unified_baseRtt_trunc_xiNet_exp_le hij hh α B⟩

def TruncatedScore.pair [DecidableEq H] {i j : H} (hij : i ≠ j) (B : ℝ) :
    TruncatedScore i j B (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j) :=
  ⟨fun α => 2 * fpTruncXiNetExp α B, fun α => mul_nonneg zero_le_two (fpTruncXiNetExp_nonneg α B),
    fun α => unified_baseRtt_trunc_xiPairNet_exp_le hij α B⟩

omit support in
/-- Other independent marks can be integrated separately from
the joint admission and endpoint score charge. -/
theorem lintegral_hyper_trunc_xiPairNet_mul_indep [DecidableEq H] {i j : H} (hij : i ≠ j)
    (α B : ℝ)
    (g : TruncatedScore i j B (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j))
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
      ≤ ENNReal.ofReal (g.value α) * C := by
  obtain ⟨f', hm, he⟩ := hf_only
  have hf : Reads T f := by
    refine ⟨?_,fun θ θ' eq => ?_⟩
    · rw [show f = fun θ => f' (fun c => θ c.1) from funext he]
      exact hm.comp (show Measurable (fun θ : HyperSpace H R =>
        fun c : {c : HyperCoord H R // c ∈ T} => θ c.1) by fun_prop)
    · rw [he,he]
      exact congrArg f' (funext fun c => eq _ c.2)
  have hg := gated_pair_reads (R := R) hij α B ENNReal.measurable_ofReal
  rw [lintegral_mul_of_indepFun hg.meas hf.meas (hg.indep hf hdisj)]
  exact mul_le_mul' (g.mean α) hf_int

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
  have hf : Reads (routeCoords hij) f :=
    gated_score_reads hij (host_reads hij hh) α B ENNReal.measurable_ofReal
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
theorem nicPair_moment [DecidableEq H] {i j : H} (hij : i ≠ j)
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
  rttPrivateLoad centralCdfUpper)

private theorem drift_two : (sQ 2 1 : ℝ) = 2 := by
  change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
  norm_num

variable [pop : WorldPrior ℝ]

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
      unfold f hostPairClockRate hostLogRateGap hostOscillator PathSample.hostSkewScale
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
    have hp := PathSample.baseRtt_pos (extractHyper p.1) hpeer.symm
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

end ProbeDrift

end TruncatedMacroAndVolHelpers

/-! ## Section 2: Truncated Slow-Delay Window Suprema (`beaconWait`, `dynBaseDelay`) & Jitter Scales -/

section SlowNetworkDelayWindowBounds

set_option linter.concreteInstances false

section BeaconPath
variable [pop : WorldPrior ℝ]

def linkWindowRegime (i j : H) (t : Time) (θ : HyperSpace H R) : ℤ :=
  PathSample.linkRegime (extractHyper θ) i j t

def linkWindowCount (i j : H) (a b : Time) (θ : HyperSpace H R) : ℕ :=
  (linkWindowRegime i j b θ - linkWindowRegime i j a θ).toNat + 1

private theorem linkAt_mono (i j : H) {a b : Time} (hab : a ≤ b) (θ : HyperSpace H R) :
    linkWindowRegime i j a θ ≤ linkWindowRegime i j b θ :=
  Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left hab
    (PathSample.logNorm_pos _ _ _).le))

def peakBeaconAmplitude (i j : H) (a b : Time) (θ : HyperSpace H R) : ℝ :=
  (Finset.range (linkWindowCount i j a b θ)).sup' (by simp [linkWindowCount])
    (fun n => PathSample.beaconAmp (extractHyper θ) i j (linkWindowRegime i j a θ + n))

/-- A link keeps its period across switches. Every wait in the interval
is bounded by the largest amplitude times that single period. -/
def beaconWaitWinSup (i j : H) (a b : Time) (p : UnifiedSpace H R) : ℝ :=
  PathSample.beaconPeriod (extractHyper p.1) i j * peakBeaconAmplitude i j a b p.1

private theorem peak_attained (i j : H) (a b : Time) (θ : HyperSpace H R) :
    ∃ n ∈ Finset.range (linkWindowCount i j a b θ),
      peakBeaconAmplitude i j a b θ =
        PathSample.beaconAmp (extractHyper θ) i j (linkWindowRegime i j a θ + (n : ℤ)) :=
  Finset.exists_mem_eq_sup' (by simp [linkWindowCount]) _

variable [support : TimingSupport pop]

private theorem amp_nonneg (i j : H) (θ : HyperSpace H R) (n : ℤ) :
    0 ≤ PathSample.beaconAmp (extractHyper θ) i j n :=
  mul_nonneg support.beacon.le (sigmoid_pos _).le

theorem beaconWaitWinSup_nonneg (i j : H) (a b : Time) (p : UnifiedSpace H R) :
    0 ≤ beaconWaitWinSup i j a b p := by
  obtain ⟨n,_,he⟩ := peak_attained i j a b p.1
  unfold beaconWaitWinSup
  rw [he]
  exact mul_nonneg (PathSample.logNorm_pos _ _ _).le (amp_nonneg ..)

theorem beaconWait_le_winSup (i j : H) {a b t : Time} (hat : a ≤ t) (htb : t ≤ b)
    (p : UnifiedSpace H R) :
    PathSample.beaconWait (extractHyper p.1) (extractDyn p.2) i j t
      ≤ beaconWaitWinSup i j a b p := by
  let θ := p.1
  have hlo := linkAt_mono i j hat θ
  have hhi := linkAt_mono i j htb θ
  let n := (linkWindowRegime i j t θ - linkWindowRegime i j a θ).toNat
  have hmem : n ∈ Finset.range (linkWindowCount i j a b θ) := by
    rw [Finset.mem_range]
    unfold linkWindowCount n
    omega
  have hs := Finset.le_sup' (fun k : ℕ => PathSample.beaconAmp (extractHyper θ) i j
      (linkWindowRegime i j a θ + (k : ℤ))) hmem
  rw [show linkWindowRegime i j a θ + (n : ℤ) = linkWindowRegime i j t θ by unfold n; omega] at hs
  have hP : 0 ≤ PathSample.beaconPeriod (extractHyper θ) i j := (PathSample.logNorm_pos _ _ _).le
  unfold PathSample.beaconWait
  dsimp only
  refine (mul_le_of_le_one_right (mul_nonneg (amp_nonneg ..) hP)
    (sub_le_self _ (Int.fract_nonneg _))).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hs hP

end BeaconPath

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

section BeaconMoments
open Unisono.Solutions.Adaptive.Unified.QueueModulation (Reads)
open Unisono.Solutions.Adaptive.Unified (lintegral_mul_of_indepFun)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (beaconWindowMoment beaconTilt
  admittedNetExpUpper regimeCountMoments)

variable [pop : WorldPrior ℝ]

private def switchCoords (i j : H) : Set (HyperCoord H R) :=
  {.swLinkCells i j, .swLinkRateG i j}

private theorem link_reads (i j : H) (t : Time) :
    Reads (R := R) (switchCoords i j) (linkWindowRegime i j t) := by
  constructor
  · have hm : Measurable fun θ : HyperSpace H R => PathSample.linkSwRate (extractHyper θ) i j := by
      unfold PathSample.linkSwRate PathSample.logNorm extractHyper extractHyperCoord
      dsimp only
      fun_prop
    exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
      ((measurable_pi_apply (.swLinkCells i j : HyperCoord H R)).prodMk (hm.mul measurable_const)))
  · intro θ θ' he
    unfold linkWindowRegime PathSample.linkRegime PathSample.linkSwRate extractHyper extractHyperCoord
    dsimp only
    rw [he (.swLinkCells i j) (by simp [switchCoords]), he (.swLinkRateG i j) (by simp [switchCoords])]

private theorem linkCount_reads (i j : H) (a b : Time) :
    Reads (R := R) (switchCoords i j) (linkWindowCount i j a b) :=
  by
    have h := (link_reads (R := R) i j b).pair (link_reads i j a)
    rw [Set.union_self] at h
    exact h.comp (v := fun q : ℤ × ℤ => (q.1 - q.2).toNat + 1) (by fun_prop)

private theorem count_mean (i j : H) {a b : Time} (hab : a ≤ b) :
    ∫⁻ θ : HyperSpace H R, (linkWindowCount i j a b θ : ℝ≥0∞) ∂hyperMeasure =
      ENNReal.ofReal (fpLinkSwFactor1 (b - a)) := by
  refine Eq.trans (lintegral_congr fun θ => ?_) (unified_linkRegime_count_moments_eq i j hab).1
  have he : ((linkWindowRegime i j b θ - linkWindowRegime i j a θ).toNat : ℤ) = linkWindowRegime i j b θ - linkWindowRegime i j a θ :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (linkAt_mono i j hab θ))
  change _ = ENNReal.ofReal (1 + ((linkWindowRegime i j b θ - linkWindowRegime i j a θ : ℤ) : ℝ))
  unfold linkWindowCount
  conv => rhs; rw [← he]
  push_cast
  simp [add_comm, ENNReal.ofReal_add]

/-- A link visits a contiguous integer interval, starting with the
regime already active at the left endpoint. The sum of the visit
probabilities is the expected number of regimes in this interval. -/
private theorem sum_visit (i j : H) {a b : Time} (hab : a ≤ b) :
    (∑' m : ℤ, hyperMeasure {θ : HyperSpace H R |
      linkWindowRegime i j a θ ≤ m ∧ m ≤ linkWindowRegime i j b θ}) =
      ENNReal.ofReal (fpLinkSwFactor1 (b-a)) := by
  let A (m : ℤ) := {θ : HyperSpace H R | linkWindowRegime i j a θ ≤ m ∧
    m ≤ linkWindowRegime i j b θ}
  have hm (m) : MeasurableSet (A m) :=
    (measurableSet_le (link_reads i j a).meas measurable_const).inter
      (measurableSet_le measurable_const (link_reads i j b).meas)
  let g (m : ℤ) := (A m).indicator (fun _ => (1 : ℝ≥0∞))
  have hi (m) : hyperMeasure (A m) = ∫⁻ θ, g m θ ∂hyperMeasure := by
    unfold g
    rw [lintegral_indicator (hm m),setLIntegral_one]
  change (∑' m, hyperMeasure (A m)) = _
  simp_rw [hi]
  rw [← lintegral_tsum fun m => (measurable_const.indicator (hm m)).aemeasurable,
    ← count_mean (R := R) i j hab]
  refine lintegral_congr fun θ => ?_
  let I := Finset.Icc (linkWindowRegime i j a θ) (linkWindowRegime i j b θ)
  have hmem (m) : θ ∈ A m ↔ m ∈ I := Finset.mem_Icc.symm
  rw [tsum_eq_sum (s := I) (fun m h => Set.indicator_of_notMem (mt (hmem m).mp h) _)]
  rw [Finset.sum_congr rfl fun m h => Set.indicator_of_mem ((hmem m).mpr h) _,
    Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 1
  unfold I linkWindowCount
  rw [Int.card_Icc]
  have h := linkAt_mono i j hab θ
  omega

/-- Bound a tail over all visited regimes. An individual mark can
use the same static variables as all the others. Independence is only
required from the two coordinates that choose the switching times. -/
theorem linkWindow_hit_le (i j : H) {a b : Time} (hab : a ≤ b)
    (f : ℤ → HyperSpace H R → ℝ) (hm : ∀ m, Measurable (f m))
    (hind : ∀ m (θ θ' : HyperSpace H R), (∀ c : HyperCoord H R, c ≠ .swLinkCells i j →
      c ≠ .swLinkRateG i j → θ c = θ' c) → f m θ = f m θ')
    (t : ℝ) {ε : ℝ≥0∞} (ht : ∀ m, hyperMeasure {θ | f m θ ≤ t} ≤ ε) :
    hyperMeasure {θ | ∃ m, linkWindowRegime i j a θ ≤ m ∧
      m ≤ linkWindowRegime i j b θ ∧ f m θ ≤ t} ≤
      ENNReal.ofReal (fpLinkSwFactor1 (b-a)) * ε := by
  let A (m : ℤ) := {θ : HyperSpace H R | linkWindowRegime i j a θ ≤ m ∧
    m ≤ linkWindowRegime i j b θ}
  let B (m : ℤ) := {θ | f m θ ≤ t}
  have h (m : ℤ) : hyperMeasure (A m ∩ B m) ≤ hyperMeasure (A m) * ε := by
    have hf : Reads (switchCoords i j)ᶜ (f m) :=
      ⟨hm m,fun θ θ' he => hind m θ θ' fun c h₁ h₂ => he c (by simp [switchCoords,h₁,h₂])⟩
    have hp := (link_reads (R := R) i j a).pair (link_reads i j b)
    rw [Set.union_self] at hp
    have hi := (hp.indep hf disjoint_compl_right).measure_inter_preimage_eq_mul
      (Set.Iic m ×ˢ Set.Ici m) (Set.Iic t) (measurableSet_Iic.prod measurableSet_Ici) measurableSet_Iic
    exact hi.le.trans (mul_le_mul_right (ht m) _)
  rw [← sum_visit (R := R) i j hab,← ENNReal.tsum_mul_right]
  refine le_trans (measure_mono ?_)
    ((measure_iUnion_le (fun m => A m ∩ B m)).trans (tsum_le_tsum h))
  rintro θ ⟨m,hl,hu,hf⟩
  exact Set.mem_iUnion.mpr ⟨m,⟨hl,hu⟩,hf⟩

private def beaconCoords {i j : H} (hij : i ≠ j) : Set (HyperCoord H R) :=
  routeCoords hij ∪ {.linkBeaconPerG i j}

variable [DecidableEq H]

private def gatedExp (i j : H) (α B : ℝ) (θ : HyperSpace H R) : ℝ≥0∞ :=
  ({x : HyperSpace H R | PathSample.baseRtt (extractHyper x) i j ≤ B}).indicator
    (fun x => ENNReal.ofReal (Real.exp (α * PathSample.xiPairNet (extractHyper x) i j))) θ

private def beaconWeight (i j : H) (α B : ℝ) (k : ℕ) (θ : HyperSpace H R) : ℝ≥0∞ :=
  gatedExp i j α B θ * ENNReal.ofReal ((PathSample.beaconPeriod (extractHyper θ) i j)^k)

private theorem beacon_weight {i j : H} (hij : i ≠ j) (α B : ℝ) (k : ℕ) :
    Reads (R := R) (beaconCoords hij) (beaconWeight i j α B k) ∧
    (∫⁻ θ : HyperSpace H R, beaconWeight i j α B k θ ∂hyperMeasure) =
      (∫⁻ θ : HyperSpace H R, gatedExp i j α B θ ∂hyperMeasure) *
        ENNReal.ofReal (scaleMoment pop.beaconPeriod k) := by
  have hg : Reads (R := R) (routeCoords hij) (gatedExp i j α B) :=
    gated_pair_reads hij α B ENNReal.measurable_ofReal
  let v := fun z : ℝ => ENNReal.ofReal ((PathSample.logNorm (Real.log pop.beaconPeriod.median)
    pop.beaconPeriod.logSd z)^k)
  have hv : Measurable v := by unfold v PathSample.logNorm; fun_prop
  have hp := (Reads.coord (R := R) (.linkBeaconPerG i j)).comp hv
  refine ⟨(hg.pair hp).comp (v := fun q : ℝ≥0∞ × ℝ≥0∞ => q.1 * q.2) (by fun_prop), ?_⟩
  have hd : Disjoint (routeCoords hij : Set (HyperCoord H R)) {.linkBeaconPerG i j} := by
    simp [routeCoords]
  exact (lintegral_mul_of_indepFun hg.meas hp.meas (hg.indep hp hd)).trans
    (congrArg (_ * ·) (scaleMoment_eq pop.beaconPeriod
      (hasLaw_hyperCoord_fp (.linkBeaconPerG i j)) k))

private def beaconMarks (i j : H) (a b : Time) (s : ℝ) (θ : HyperSpace H R) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (linkWindowCount i j a b θ),
    ENNReal.ofReal (Real.exp (s * θ (.linkBeaconAmpParam i j (linkWindowRegime i j a θ + (n : ℤ)))))

omit [DecidableEq H] in
private theorem integrate_beacon_marks {i j : H} (hij : i ≠ j) {a b : Time} (hab : a ≤ b)
    (s : ℝ) {w : HyperSpace H R → ℝ≥0∞} (hw : Reads (beaconCoords hij) w) :
    (∫⁻ p : UnifiedSpace H R, w p.1 * beaconMarks i j a b s p.1 ∂unifiedMeasure)
      ≤ ENNReal.ofReal (Real.exp (s^2/2)) *
        ((∫⁻ θ, w θ ∂hyperMeasure) * ENNReal.ofReal (fpLinkSwFactor1 (b-a))) := by
  let c := fun n => (HyperCoord.linkBeaconAmpParam i j n : HyperCoord H R)
  have hm := link_reads (R := R) i j a
  have hn := linkCount_reads (R := R) i j a b
  have hd : Disjoint (beaconCoords hij : Set (HyperCoord H R)) (switchCoords i j) := by
    simp [beaconCoords, routeCoords, switchCoords, Set.disjoint_left]
  have hc := hn.comp (v := fun n : ℕ => (n : ℝ≥0∞)) (by fun_prop)
  have he : (∫⁻ p : UnifiedSpace H R, w p.1 * (linkWindowCount i j a b p.1 : ℝ≥0∞) ∂unifiedMeasure)
      = (∫⁻ θ, w θ ∂hyperMeasure) * ENNReal.ofReal (fpLinkSwFactor1 (b-a)) := by
    rw [lintegral_unified_fst (f := fun θ => w θ * (linkWindowCount i j a b θ : ℝ≥0∞)) (hw.meas.mul hc.meas),
      lintegral_mul_of_indepFun hw.meas hc.meas (hw.indep hc hd), count_mean i j hab]
  rw [← he]
  apply lintegral_unified_regime_sum_apply_le (c := c)
    (eval := fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (fun _ => by simp [c, hyperCoordLaw])
    (W := fun p => w p.1) (mLo := fun p => linkWindowRegime i j a p.1) (N := fun p => linkWindowCount i j a b p.1)
    (hw.meas.comp measurable_fst) (hm.meas.comp measurable_fst) (hn.meas.comp measurable_fst) ?_
    (f := fun x => ENNReal.ofReal (Real.exp (s*x))) (by fun_prop)
    (lintegral_exp_of_hasLaw_gaussian ⟨measurable_id.aemeasurable, Measure.map_id⟩ s).le
  intro n θ θ' ω hne
  have hs : ∀ x ∈ switchCoords i j, θ x = θ' x := by
    intro x hx
    apply hne
    rintro rfl
    simp [switchCoords,c] at hx
  exact ⟨hw.agree θ θ' (fun x hx => hne x (by
    rintro rfl
    simp [beaconCoords, routeCoords, c] at hx)), hm.agree θ θ' hs, hn.agree θ θ' hs⟩

omit [DecidableEq H] in
private theorem beacon_tilt_bounds (k : ℕ) : (beaconTilt k : ℝ) ∈ Set.Icc 0 (k : ℝ) := by
  unfold beaconTilt
  exact ⟨le_min (Nat.cast_nonneg _) (le_max_left _ _), min_le_left _ _⟩

omit [DecidableEq H] in
private theorem beacon_sigmoid_le (x : ℝ) (k : ℕ) :
    sigmoid x ^ k ≤ Real.exp (beaconTilt k * x) := by
  obtain ⟨h₁,h₂⟩ := beacon_tilt_bounds k
  rcases le_total 0 x with h | h
  · exact (pow_le_one₀ (sigmoid_pos _).le (sigmoid_lt_one _).le).trans
      (Real.one_le_exp (mul_nonneg h₁ h))
  · have hs : sigmoid x ≤ Real.exp x := by
      simpa using sigmoid_le_exp_pow (α := 1) (by norm_num) le_rfl x
    refine (pow_le_pow_left₀ (sigmoid_pos _).le hs k).trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h₂ h)

def gatedBeaconPeakPower (i j : H) (a b : Time) (B : ℝ) (k : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ({q : UnifiedSpace H R | PathSample.baseRtt (extractHyper q.1) i j ≤ B}).indicator
    (fun q => ENNReal.ofReal ((beaconWaitWinSup i j a b q)^k)) p

variable [support : TimingSupport pop]

private theorem peak_cap (i j : H) (a b : Time) (B : ℝ) (k : ℕ) (p : UnifiedSpace H R) :
    gatedBeaconPeakPower i j a b B k p ≤ ENNReal.ofReal (pop.beaconCap^k) * beaconWeight i j 0 B k p.1 := by
  unfold gatedBeaconPeakPower beaconWeight gatedExp
  by_cases h : PathSample.baseRtt (extractHyper p.1) i j ≤ B
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, zero_mul, Real.exp_zero,
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (pow_nonneg support.beacon.le _)]
    obtain ⟨n,_,he⟩ := peak_attained i j a b p.1
    have hP : 0 ≤ PathSample.beaconPeriod (extractHyper p.1) i j := (PathSample.logNorm_pos _ _ _).le
    apply ENNReal.ofReal_le_ofReal
    unfold beaconWaitWinSup
    rw [he, mul_comm, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (amp_nonneg ..)
      (mul_le_of_le_one_right support.beacon.le (sigmoid_lt_one _).le) k) (pow_nonneg hP _)
  · rw [Set.indicator_of_notMem h]
    exact zero_le

omit [DecidableEq H] support pop in
private theorem beacon_factor (P C β a s x d z : ℝ) :
    P * (C * Real.exp (β * (a + s * x + d * z))) =
      C * Real.exp (β * a) * (Real.exp (β * s * x) * P * Real.exp (β * d * z)) := by
  rw [mul_add, mul_add, Real.exp_add, Real.exp_add, ← mul_assoc β, ← mul_assoc β]
  ac_rfl

private theorem peak_tilt (i j : H) (a b : Time) (B : ℝ) (k : ℕ) (p : UnifiedSpace H R) :
    let β : ℝ := beaconTilt k
    gatedBeaconPeakPower i j a b B k p ≤ ENNReal.ofReal (pop.beaconCap^k * Real.exp (β * pop.beaconLoad.intercept)) *
      (beaconWeight i j (β * pop.beaconLoad.slope) B k p.1 *
        beaconMarks i j a b (β * pop.beaconLoad.sd) p.1) := by
  intro β
  unfold gatedBeaconPeakPower beaconMarks
  by_cases h : PathSample.baseRtt (extractHyper p.1) i j ≤ B
  · obtain ⟨n,hn,he⟩ := peak_attained i j a b p.1
    refine le_trans ?_ (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (Finset.single_le_sum (f := fun r : ℕ => ENNReal.ofReal (Real.exp (β * pop.beaconLoad.sd *
        p.1 (.linkBeaconAmpParam i j (linkWindowRegime i j a p.1 + (r : ℤ)))))) (fun _ _ => zero_le) hn)))
    have hP : 0 ≤ PathSample.beaconPeriod (extractHyper p.1) i j := (PathSample.logNorm_pos _ _ _).le
    have hc := support.beacon
    unfold beaconWeight gatedExp
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold beaconWaitWinSup
    rw [he, mul_pow, PathSample.beaconAmp, mul_pow]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (beacon_sigmoid_le _ k) (pow_nonneg hc.le _))
      (pow_nonneg hP _)).trans_eq ?_
    exact beacon_factor _ _ β _ _ _ _ _
  · rw [Set.indicator_of_notMem h]
    exact zero_le

omit [DecidableEq H] in
theorem beaconWindowMoment_real (B W : ℝ) (k : ℕ) :
    let β : ℝ := beaconTilt k
    beaconWindowMoment Real.pi B W k =
      scaleMoment pop.beaconPeriod k * pop.beaconCap^k * min (fpTruncXiNetExp 0 B)
        (Real.exp (β * pop.beaconLoad.intercept) * Real.exp ((β * pop.beaconLoad.sd)^2 / 2) *
          (fpLinkSwFactor1 W * (2 * fpTruncXiNetExp (β * pop.beaconLoad.slope) B))) := by
  intro β
  unfold beaconWindowMoment scaleMoment fpLinkSwFactor1
  simp only [regimeCountMoments_real, admittedNetExpUpper_real, drift_two, pow_two]
  have he : sExp (sMul (AlgScalar.ofNat k) (sLog pop.beaconCap)) = pop.beaconCap^k := by
    change Real.exp ((k : ℝ) * Real.log pop.beaconCap) = _
    rw [Real.exp_natCast_mul, Real.exp_log support.beacon]
  rw [he]
  rfl

/-- Bound any power of the largest beacon wait envelope under admission.
The maximum of the powers is bounded by their sum. For every order the
charge scales with the expected number of regimes. -/
theorem beaconWindow_moment_le {i j : H} (hij : i ≠ j) {a b : Time} (hab : a ≤ b) (B : ℝ) (k : ℕ) :
    (∫⁻ p : UnifiedSpace H R, gatedBeaconPeakPower i j a b B k p ∂unifiedMeasure)
      ≤ ENNReal.ofReal (beaconWindowMoment Real.pi B (b-a) k) := by
  let β : ℝ := beaconTilt k
  have hc := pow_nonneg support.beacon.le k
  have hp := (scaleMoment_pos pop.beaconPeriod k).le
  rw [beaconWindowMoment_real, ENNReal.ofReal_mul (mul_nonneg hp hc), ENNReal.ofReal_min,
    ENNReal.ofReal_mul hp, mul_min]
  refine le_min ?_ ?_
  · obtain ⟨hw,hi⟩ := beacon_weight (R := R) hij 0 B k
    have hmass : (∫⁻ θ : HyperSpace H R, gatedExp i j 0 B θ ∂hyperMeasure)
        ≤ ENNReal.ofReal (fpTruncXiNetExp 0 B) := by
      simpa only [gatedExp, zero_mul] using
        (unified_baseRtt_trunc_xiNet_exp_le (R := R) hij (Or.inl rfl) 0 B)
    refine (lintegral_mono (peak_cap i j a b B k)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_unified_fst hw.meas, hi]
    exact (mul_le_mul' le_rfl (mul_le_mul' hmass le_rfl)).trans_eq (by ac_rfl)
  · obtain ⟨hw,hi⟩ := beacon_weight (R := R) hij (β * pop.beaconLoad.slope) B k
    have hsum := integrate_beacon_marks hij hab (β * pop.beaconLoad.sd) hw
    rw [hi] at hsum
    have hmass : (∫⁻ θ : HyperSpace H R, gatedExp i j (β * pop.beaconLoad.slope) B θ ∂hyperMeasure)
        ≤ ENNReal.ofReal (2 * fpTruncXiNetExp (β * pop.beaconLoad.slope) B) :=
      unified_baseRtt_trunc_xiPairNet_exp_le hij _ _
    refine (lintegral_mono (peak_tilt i j a b B k)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (hsum.trans
      (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hmass le_rfl) le_rfl)))).trans_eq ?_
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (fpLinkSwFactor1_nonneg (sub_nonneg.mpr hab))]
    unfold β
    ac_rfl

/-- First and second moments for a remote directed link, with zero
charge for paths outside the propagation gate. -/
theorem unified_beaconWaitWinSup_trunc_moments_le {i j : H} (hij : i ≠ j)
    {a b : Time} (hab : a ≤ b) (B : ℝ) :
    (∫⁻ p : UnifiedSpace H R,
        ({q : UnifiedSpace H R | PathSample.baseRtt (extractHyper q.1) i j ≤ B}).indicator
          (fun q => ENNReal.ofReal (beaconWaitWinSup i j a b q)) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (beaconWindowMoment Real.pi B (b-a) 1))
    ∧ (∫⁻ p : UnifiedSpace H R,
        ({q : UnifiedSpace H R | PathSample.baseRtt (extractHyper q.1) i j ≤ B}).indicator
          (fun q => ENNReal.ofReal ((beaconWaitWinSup i j a b q)^2)) p ∂unifiedMeasure
      ≤ ENNReal.ofReal (beaconWindowMoment Real.pi B (b-a) 2)) := by
  refine ⟨?_,beaconWindow_moment_le hij hab B 2⟩
  simpa only [gatedBeaconPeakPower, pow_one] using (beaconWindow_moment_le (R := R) hij hab B 1)

end BeaconMoments

end SlowNetworkDelayWindowBounds

end Unisono.Solutions.Tight
