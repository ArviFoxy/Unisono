-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.MeasurableOutputCost
public import Unisono.Solutions.Adaptive.UnifiedTightDevClosedLoop
public import Unisono.Solutions.Adaptive.UnifiedTightSyncWin
public import Unisono.Solutions.Adaptive.UnifiedTightStatic
public import Unisono.Solutions.Adaptive.UnifiedTightResume

/-!
# Propagation delay and the synchronization decision

Both bounds use the supplied propagation and split laws. Paths above
the propagation ceiling contribute to missed output. Below the ceiling,
the truncated second moment bounds the static offset even when playback
depends on the split. Neither result assumes that packets arrive or that
an eligible receiver plays.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (komatsuTail komatsuCdfHi lintegral_unified_fst
  gaussPolyInt gaussTailPoly gaussTailTight_nonneg gaussianReal_Iic_eq_Ioi_neg
  gaussianReal_Ioi_le_gaussTailPoly
  longRun_add_le longRun_const_mul_le unifiedWorld_measurableWorld)

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ}

private theorem fraction_real (n : ℤ) (d : ℕ) :
    (sQ n d : ℝ) = (n : ℝ) / (d : ℝ) := rfl

private theorem le_real (x y : ℝ) : (AlgScalar.le x y = true) ↔ x ≤ y :=
  ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

private theorem two_real : (sQ 2 1 : ℝ) = 2 := by norm_num [fraction_real]

variable [pop : WorldPrior ℝ]

private theorem endpointRttSq_real :
    (endpointRttSqScale : ℝ) = 2 * pop.rtt.median ^ 2 := by
  unfold endpointRttSqScale
  rw [two_real, pow_two]
  rfl

private theorem endpointRttMean_real : (endpointRttMeanScale : ℝ) = 2 * pop.rtt.median := by
  unfold endpointRttMeanScale
  rw [two_real]
  rfl

private theorem inverseRttMedian_real (b : ℝ) :
    sMul inverseRttMedian b = b / pop.rtt.median := by
  change 1 / pop.rtt.median * b = _
  rw [one_div, ← div_eq_inv_mul]

private theorem rttZ_real (b : ℝ) :
    rttZ b = Real.log (b / pop.rtt.median) / Real.sqrt rttLogVariance := by
  unfold rttZ
  rw [inverseRttMedian_real]
  rfl

section NormalCdf
omit pop

/-- The recurrence integrates exactly the polynomial used by the
alternating Taylor bounds. Its second component is the next numerator. -/
theorem normalIntegralStep_real (x : ℝ) (n : ℕ) :
    (normalIntegralStep x n).1 = gaussPolyInt n x ∧
    (normalIntegralStep x n).2 =
      (-1 : ℝ)^n * x^(2*n+1) / (2^n * (n.factorial : ℝ)) := by
  induction n with
  | zero =>
    change (0 : ℝ) = gaussPolyInt 0 x ∧ x = _
    simp [gaussPolyInt]
  | succ n ih =>
    rw [normalIntegralStep]
    change (normalIntegralStep x n).1 + (normalIntegralStep x n).2 / ((2*n+1 : ℕ) : ℝ) = _ ∧
      (normalIntegralStep x n).2 * -(x*x) / ((2*(n+1) : ℕ) : ℝ) = _
    rw [ih.1, ih.2]
    constructor
    · rw [gaussPolyInt, gaussPolyInt, Finset.sum_range_succ, div_div]
      push_cast
      rfl
    · rw [Nat.factorial_succ, show 2*(n+1)+1 = 2*n+1+2 by omega,
        pow_add x, pow_succ (-1 : ℝ), pow_succ (2 : ℝ)]
      push_cast
      field_simp
      ring

private theorem standardNormalMass_le_poly (x : ℝ) (pairs : ℕ) :
    standardNormalMass x ≤ gaussTailPoly pairs (-x) := by
  have hn : 0 ≤ gaussTailPoly pairs (-x) :=
    (gaussTailTight_nonneg pairs (-x)).trans (min_le_right ..)
  rw [← ENNReal.ofReal_le_ofReal_iff hn, standardNormalMass, ofReal_measureReal,
    gaussianReal_Iic_eq_Ioi_neg]
  exact gaussianReal_Ioi_le_gaussTailPoly pairs (-x)

/-- The numerical bound holds at every precision and never exceeds
the original Gaussian ratio, including outside the central region. -/
theorem centralCdfUpper_bounds (x : ℝ) (pairs : ℕ) :
    standardNormalMass x ≤ centralCdfUpper Real.pi x pairs ∧
      centralCdfUpper Real.pi x pairs ≤ normalCdfUpper Real.pi x := by
  have h : standardNormalMass x ≤ normalCdfUpper Real.pi x := by
    rw [normalCdfUpper_real]
    exact standardNormalMass_le_komatsu x
  unfold centralCdfUpper
  dsimp only
  split
  · refine ⟨le_min h ?_, min_le_left ..⟩
    have ht := standardNormalMass_le_poly x pairs
    simp only [gaussTailPoly, neg_nonneg, neg_neg] at ht
    simp only [le_real, normalIntegralStep_real, fraction_real, Int.cast_one, Int.cast_ofNat,
      Nat.cast_one, Nat.cast_ofNat, div_one]
    exact ht
  · exact ⟨h, le_rfl⟩

end NormalCdf

theorem rttOrderCap_real (pairs : ℕ) : fpRttOrder ≤ rttOrderCap Real.pi pairs := by
  unfold rttOrderCap fpRttOrder
  rw [two_real]
  exact (centralCdfUpper_bounds _ _).1

theorem productRttSqUpper_real (b : ℝ) (hb : 0 < b) (pairs : ℕ) :
    fpBaseRttProductSq b ≤ productRttSqUpper Real.pi b pairs := by
  unfold productRttSqUpper fpBaseRttProductSq
  simp only [not_le.mpr hb, ↓reduceIte, rttZ_real, endpointRttSq_real,
    pow_two b, le_real, show (s0 : ℝ) = 0 from rfl, two_real]
  refine min_le_min le_rfl ?_
  have h₁ : fpCutOrder ≤ (if 0 ≤ (rttPrivateLoad : ℝ) then rttOrderCap Real.pi pairs else 1) := by
    unfold fpCutOrder
    split
    · exact rttOrderCap_real pairs
    · exact le_rfl
  have h₂ := fpCutOrder_nonneg.trans h₁
  refine mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (by positivity)) (Real.exp_pos _).le)
      (centralCdfUpper_bounds _ pairs).1 (standardNormalMass_nonneg _) ?_
  exact mul_nonneg (mul_nonneg (by positivity) h₂) (Real.exp_pos _).le

private theorem firstOrderZ_real :
    (firstOrderZ : ℝ) = rttPrivateLoad / Real.sqrt 2 := by
  unfold firstOrderZ
  rw [two_real]
  rfl

omit pop in
private theorem cdf_lower (x : ℝ) (pairs : ℕ) :
    1 - centralCdfUpper Real.pi (-x) pairs ≤ standardNormalMass x := by
  refine (sub_le_sub_left (centralCdfUpper_bounds _ pairs).1 _).trans_eq ?_
  unfold standardNormalMass
  rw [← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  exact congrArg ENNReal.toReal (gaussianReal_Iic_eq_Ioi_neg x).symm

theorem midpointRttLogVariance_real : (midpointRttLogVariance : ℝ) = rttMidVar := by
  unfold midpointRttLogVariance
  rw [rttLogVariance_eq, two_real, rttPrivateLoad_eq]
  change _ - (pop.rtt.slope * pop.privateNetwork) * (pop.rtt.slope * pop.privateNetwork) / 2 = _
  unfold rttMidVar rttSharedVar
  rw [rttPrivateLoad_eq]
  ring

private theorem midpointMassLower_real (b : ℝ) (hb : 0 < b) (pairs : ℕ) :
    midpointMassLower Real.pi b pairs ∈ Set.Icc (0:ℝ) (rttMidMass (Real.log (b / pop.rtt.median))) := by
  have h : AlgScalar.le b s0 = false := decide_eq_false (not_le.mpr hb)
  unfold midpointMassLower rttMidMass
  rw [inverseRttMedian_real]
  simp only [h, Bool.false_eq_true, ↓reduceIte, midpointRttLogVariance_real, fraction_real,
    Int.cast_ofNat, Nat.cast_one, div_one]
  exact ⟨le_max_left .., max_le (standardNormalMass_nonneg _) (cdf_lower _ _)⟩

theorem midpointRttSqUpper_real (b : ℝ) (hb : 0 < b) (pairs : ℕ) :
    fpBaseRttMidpointSq b ≤ midpointRttSqUpper Real.pi b pairs := by
  have hm := midpointMassLower_real b hb pairs
  have ho : max 0 (1 - rttOrderCap Real.pi pairs) ≤ 1 - fpRttOrder :=
    max_le (sub_nonneg.mpr fpRttOrder_le_one) (sub_le_sub_left (rttOrderCap_real _) _)
  unfold fpBaseRttMidpointSq midpointRttSqUpper rttEndpointMass
  simp only [not_le.mpr hb, ↓reduceIte, rttZ_real, endpointRttSq_real,
    le_real, show (s0 : ℝ) = 0 from rfl, two_real]
  change _ ≤ (if 0 ≤ (rttPrivateLoad : ℝ) then _ else _)
  split
  · exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (sub_le_sub (centralCdfUpper_bounds _ pairs).1
        (mul_le_mul ho hm.2 hm.1 (sub_nonneg.mpr fpRttOrder_le_one)))) (by positivity)
  · exact mul_le_mul_of_nonneg_left (rttOrderCap_real pairs) (by positivity)

theorem truncatedRttSqUpper_real (b : ℝ) (hb : 0 < b) (pairs : ℕ) :
    fpBaseRttTruncSq b ≤ truncatedRttSqUpper Real.pi b pairs :=
  min_le_min (productRttSqUpper_real b hb pairs) (midpointRttSqUpper_real b hb pairs)

private theorem admittedRttMeanLower_eq {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    let σ := Real.sqrt rttLogVariance
    admittedRttMeanLower Real.pi b pairs = 2 * pop.rtt.median * Real.exp (rttLogVariance / 2) *
      max 0 (1 - centralCdfUpper Real.pi (-(rttPrivateLoad / Real.sqrt 2)) pairs -
        centralCdfUpper Real.pi (σ - Real.log (b / pop.rtt.median) / σ) pairs) := by
  have h : AlgScalar.le b s0 = false := decide_eq_false (not_le.mpr hb)
  unfold admittedRttMeanLower
  simp only [h, Bool.false_eq_true, ↓reduceIte, rttZ_real, firstOrderZ_real]
  rw [endpointRttMean_real]
  simp only [fraction_real, Int.cast_ofNat, Nat.cast_one, div_one]
  rfl

theorem admittedRttMeanLower_real [support : TimingSupport pop] [DecidableEq H] {i j : H} (hij : i ≠ j)
    {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    ENNReal.ofReal (admittedRttMeanLower Real.pi b pairs) ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (admittedRtt i j b θ) ∂hyperMeasure := by
  have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  rw [admittedRttMeanLower_eq hb]
  rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero]
  refine max_le zero_le (le_trans ?_ (admittedRtt_mean_lower hij hb))
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (sub_le_sub (cdf_lower _ _) (centralCdfUpper_bounds _ _).1) (by positivity))

private theorem splitOddsBudget_eq (pairs : ℕ) :
    splitOddsBudget Real.pi pairs = 1 + Real.exp splitOddsExponent *
      centralCdfUpper Real.pi splitOrderZ pairs := rfl

theorem splitOddsBudget_pos (pairs : ℕ) : 0 < splitOddsBudget Real.pi pairs := by
  rw [splitOddsBudget_eq]
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.exp_pos _).le
    ((standardNormalMass_nonneg _).trans (centralCdfUpper_bounds _ _).1))

theorem splitOddsBudget_real [TimingSupport pop] {i j : H} (hij : i ≠ j) (pairs : ℕ) :
    (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (1 + Real.exp (splitLogOdds hij θ) / 2) ∂hyperMeasure) ≤
      ENNReal.ofReal (splitOddsBudget Real.pi pairs) := by
  rw [splitOdds_first_moment, splitOddsBudget_eq]
  exact ENNReal.ofReal_le_ofReal (add_le_add_right
    (mul_le_mul_of_nonneg_left (centralCdfUpper_bounds _ _).1 (Real.exp_pos _).le) _)

section Gate

private def endpointLower (x : ℝ) (pairs : ℕ) : ℝ :=
  max 0 (1 - centralCdfUpper Real.pi (-(rttZ x)) pairs)

private theorem endpointLower_bounds (x : ℝ) (pairs : ℕ) :
    endpointLower x pairs ∈ Set.Icc (0 : ℝ) (standardNormalMass (rttZ x)) :=
  ⟨le_max_left .., max_le (standardNormalMass_nonneg _) (cdf_lower _ _)⟩

private theorem endpointLower_eq (x : ℝ) (pairs : ℕ) : endpointLower x pairs = 1 - endpointRttTail Real.pi x pairs := by
  change max 0 (1 - centralCdfUpper Real.pi (-(rttZ x)) pairs) =
    1 - min 1 (centralCdfUpper Real.pi (-(rttZ x)) pairs)
  rcases le_total 1 (centralCdfUpper Real.pi (-(rttZ x)) pairs) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

private def shortEndpoint (x w u : ℝ) : ℝ≥0∞ :=
  if w + pop.rtt.slope * pop.privateNetwork * u ≤ Real.log (inverseRttMedian * x) then 1 else 0

variable [support : TimingSupport pop]

open ProbabilityTheory (gaussianReal gaussianReal_map_const_mul gaussianReal_map_neg)
local notation "γ" => (gaussianReal 0 1)

omit support in
/-- The kernel computes this sum of squares directly, avoiding cancellation
between total log variance and private variance. -/
private theorem sharedSd_eq : (sharedRttSd : ℝ) = Real.sqrt rttSharedVar := by
  unfold rttSharedVar
  rw [sq, sq, sq]
  rfl

private theorem sharedSd_pos : 0 < (sharedRttSd : ℝ) := by
  have hs := support.positive pop.rtt.logSd (by simp [WorldPrior.positiveInputs])
  rw [sharedSd_eq]
  unfold rttSharedVar
  positivity

omit pop support in
private theorem normal_mono : Monotone standardNormalMass :=
  fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)

omit pop support in
private theorem normal_neg (x : ℝ) : standardNormalMass (-x) = 1 - standardNormalMass x := by
  unfold standardNormalMass
  rw [← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  exact congrArg ENNReal.toReal (by rw [gaussianReal_Iic_eq_Ioi_neg, neg_neg])

omit pop support in
private theorem layer_step {b x : ℝ} (hx : 0 ≤ x)
    (prev : ℝ) (hp : 0 ≤ prev) (h : b ≤ x) :
    ENNReal.ofReal (min prev x) + ENNReal.ofReal (max prev b - prev) ≤
      ENNReal.ofReal (min (max prev b) x) := by
  rw [← ENNReal.ofReal_add (le_min hp hx) (sub_nonneg.mpr (le_max_left ..))]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total b prev with hl | hl
  · rw [max_eq_left hl, sub_self, add_zero]
  rw [max_eq_right hl, min_eq_left h, min_eq_left (hl.trans h)]
  linarith only

private def departure (t a w : ℝ) :=
  max 0 (a - standardNormalMass ((t - sharedRttSd * w) / rttPrivateLoad)) ^ 2

omit support in
private theorem departure_meas (t a : ℝ) : Measurable fun w => ENNReal.ofReal (departure t a w) :=
  ((measurable_const.max (measurable_const.sub
    (normal_mono.measurable.comp (show Measurable fun w : ℝ =>
      (t - sharedRttSd * w) / rttPrivateLoad by fun_prop)))).pow_const (2:ℕ)).ennreal_ofReal

private theorem departure_bound (t a : ℝ) (hk : 0 < (rttPrivateLoad : ℝ)) (pairs n : ℕ) :
    let r := rttDeviationSum Real.pi t a pairs n
    0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ENNReal.ofReal r.2 ≤
      ∫⁻ w, ENNReal.ofReal (min r.1 (departure t a w)) ∂γ := by
  induction n with
  | zero =>
    refine ⟨le_rfl, le_rfl, ?_⟩
    exact ENNReal.ofReal_zero.le.trans zero_le
  | succ n ih =>
    let r := rttDeviationSum Real.pi t a pairs n
    let v : ℝ := rttNode pairs n
    let y := (t - rttPrivateLoad * v) / sharedRttSd
    let m := max 0 (1 - centralCdfUpper Real.pi y pairs)
    let e := max 0 (a - centralCdfUpper Real.pi v pairs)
    let d := e * e
    let inc := max r.1 d - r.1
    have hinc : 0 ≤ inc := sub_nonneg.mpr (le_max_left ..)
    have hm : 0 ≤ m := le_max_left ..
    refine ⟨ih.1.trans (le_max_left r.1 d), add_nonneg ih.2.1 (mul_nonneg hinc hm), ?_⟩
    have hm' : ENNReal.ofReal m ≤ ∫⁻ w, (if y < w then (1 : ℝ≥0∞) else 0) ∂γ := by
      have hl : m ≤ standardNormalMass (-y) := by
        rw [normal_neg]
        exact max_le (sub_nonneg.mpr measureReal_le_one) (sub_le_sub_left (centralCdfUpper_bounds _ _).1 _)
      refine (ENNReal.ofReal_le_ofReal hl).trans_eq ?_
      rw [standardNormalMass, ofReal_measureReal, gaussianReal_Iic_eq_Ioi_neg, neg_neg,
        ← lintegral_indicator_one measurableSet_Ioi]
      rfl
    change ENNReal.ofReal (r.2 + inc * m) ≤
      ∫⁻ w, ENNReal.ofReal (min (max r.1 d) (departure t a w)) ∂γ
    rw [ENNReal.ofReal_add ih.2.1 (mul_nonneg hinc hm), ENNReal.ofReal_mul hinc]
    refine (add_le_add ih.2.2 (mul_le_mul_right hm' _)).trans ?_
    have hi : Measurable fun w => if y < w then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_right _ (hi.const_mul (ENNReal.ofReal inc))]
    refine lintegral_mono fun w => ?_
    by_cases hw : y < w
    · rw [ite_eq_left hw, mul_one]
      refine layer_step (sq_nonneg _) r.1 ih.1 ?_
      have h : (t - sharedRttSd*w) / rttPrivateLoad ≤ v := by
        rw [div_le_iff₀ hk]
        linarith only [(div_lt_iff₀ sharedSd_pos).mp hw]
      rw [show d = e^2 from (sq e).symm]
      exact pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl
        (sub_le_sub_left ((normal_mono h).trans (centralCdfUpper_bounds _ _).1) _)) 2
    rw [ite_eq_right hw, mul_zero, add_zero]
    exact ENNReal.ofReal_le_ofReal (min_le_min (le_max_left ..) le_rfl)

omit support in
private theorem deviationSum_nonneg (t a : ℝ) (pairs n : ℕ) :
    0 ≤ (rttDeviationSum Real.pi t a pairs n).2 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg ih (mul_nonneg (sub_nonneg.mpr (le_max_left ..)) (le_max_left ..))

omit support in
private theorem deviation_nonneg (b a : ℝ) (pairs : ℕ) : 0 ≤ rttDeviation Real.pi b a pairs := by
  unfold rttDeviation
  split
  · exact le_rfl
  exact add_nonneg (deviationSum_nonneg ..) (deviationSum_nonneg ..)

private theorem two_sides (t a : ℝ) (hk : 0 < (rttPrivateLoad : ℝ)) (pairs n : ℕ) :
    ENNReal.ofReal ((rttDeviationSum Real.pi t a pairs n).2 +
      (rttDeviationSum Real.pi (-t) (1-a) pairs n).2) ≤
        ∫⁻ w, ENNReal.ofReal ((a -
          standardNormalMass ((t - sharedRttSd * w) / rttPrivateLoad))^2) ∂γ := by
  have side (l p : ℝ) : ENNReal.ofReal (rttDeviationSum Real.pi l p pairs n).2 ≤
      ∫⁻ w, ENNReal.ofReal (departure l p w) ∂γ :=
    (departure_bound l p hk pairs n).2.2.trans
      (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (min_le_right ..))
  refine (ENNReal.ofReal_add_le ..).trans ((add_le_add (side t a) (side (-t) (1-a))).trans ?_)
  have he := lintegral_map (μ := γ) (departure_meas (-t) (1-a)) measurable_neg
  rw [gaussianReal_map_neg, neg_zero] at he
  rw [he, ← lintegral_add_left (departure_meas t a)]
  refine lintegral_mono fun w => ?_
  unfold departure
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_neg, neg_sub_neg, ← neg_sub t (sharedRttSd * w), neg_div, normal_neg, sub_sub_sub_cancel_left]
  generalize standardNormalMass ((t - sharedRttSd*w)/rttPrivateLoad) = u
  rcases le_total a u with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h), sub_sq_comm u a]
    simp
  rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
  simp

omit support in
private theorem shared_map (z : {p : Sym2 H // ¬ p.IsDiag}) :
    (hyperMeasure (H := H) (R := R)).map (sharedRttLog z) =
      (γ).map (fun w : ℝ => sharedRttSd * w) := by
  rw [(sharedRttLog_law z).map_eq, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  change rttSharedVar = (sharedRttSd : ℝ)^2
  rw [sharedSd_eq, Real.sq_sqrt (by unfold rttSharedVar; positivity)]

omit support in
private theorem shortEndpoint_cdf (x w : ℝ) (hk : 0 < (rttPrivateLoad : ℝ)) :
    (∫⁻ u, shortEndpoint x w u ∂γ).toReal =
      standardNormalMass ((Real.log (inverseRttMedian * x) - w) / rttPrivateLoad) := by
  unfold standardNormalMass
  rw [measureReal_def, ← lintegral_indicator_one measurableSet_Iic]
  refine congrArg ENNReal.toReal (lintegral_congr fun u => ?_)
  simp only [Set.indicator, Set.mem_Iic, Pi.one_apply, le_div_iff₀ hk, shortEndpoint,
    le_sub_iff_add_le']
  rw [mul_comm u, rttPrivateLoad_eq]

private theorem deviation_lower (z : {p : Sym2 H // ¬ p.IsDiag}) (x a : ℝ) (pairs : ℕ) :
    ENNReal.ofReal (rttDeviation Real.pi x a pairs) ≤
      ∫⁻ w, ENNReal.ofReal ((a - (∫⁻ u, shortEndpoint x w u ∂γ).toReal)^2)
        ∂(hyperMeasure (H := H) (R := R)).map (sharedRttLog z) := by
  unfold rttDeviation
  split
  · exact ENNReal.ofReal_zero.le.trans zero_le
  next h =>
    have hk : 0 < (rttPrivateLoad : ℝ) := lt_of_not_ge (fun hh => h ((le_real ..).mpr hh))
    let t := Real.log (inverseRttMedian * x)
    have hm : Measurable fun w : ℝ =>
        ENNReal.ofReal ((a - standardNormalMass ((t - w) / rttPrivateLoad))^2) :=
      ((measurable_const.sub (normal_mono.measurable.comp
        (show Measurable fun w : ℝ => (t - w) / rttPrivateLoad by fun_prop))).pow_const (2:ℕ)).ennreal_ofReal
    simp_rw [fun w => shortEndpoint_cdf x w hk]
    rw [shared_map, lintegral_map hm (measurable_const_mul _)]
    exact two_sides t a hk pairs (2 * pairs + 1)

omit support in
private theorem bothRttLower_eq (x : ℝ) (pairs : ℕ) :
    bothRttLower Real.pi x pairs =
      if x ≤ 0 then 0 else min 1 (endpointLower x pairs * endpointLower x pairs +
        rttDeviation Real.pi x (endpointLower x pairs) pairs) := by
  rw [endpointLower_eq]
  unfold bothRttLower
  simp only [le_real]
  rfl

omit support in
private theorem bothRttLower_bounds (x : ℝ) (pairs : ℕ) :
    bothRttLower Real.pi x pairs ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bothRttLower_eq]
  split
  · exact ⟨le_rfl, zero_le_one⟩
  have h := (endpointLower_bounds x pairs).1
  exact ⟨le_min zero_le_one (add_nonneg (mul_nonneg h h) (deviation_nonneg ..)), min_le_left ..⟩

private theorem shortEndpoint_mass [DecidableEq H] {i j : H} (hij : i ≠ j)
    (x : ℝ) (pairs : ℕ) :
    let z := Unisono.Spec.Processes.pairOf i j hij
    ENNReal.ofReal (endpointLower x pairs) ≤ ∫⁻ θ : HyperSpace H R,
      shortEndpoint x (sharedRttLog z θ) (θ (.xiHostNet i)) ∂hyperMeasure := by
  intro z
  refine (ENNReal.ofReal_le_ofReal (endpointLower_bounds x pairs).2).trans_eq ?_
  have hs : 0 < Real.sqrt (rttLogVariance : ℝ) := Real.sqrt_pos.mpr rttLogVariance_pos
  have hz := hasLaw_rttEndpoint (R := R) (z := z) i
  have hm : Measurable ((Set.Iic (rttZ x)).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Iic
  rw [standardNormalMass, ofReal_measureReal, ← lintegral_indicator_one measurableSet_Iic,
    ← hz.map_eq, lintegral_map' hm.aemeasurable hz.aemeasurable]
  refine lintegral_congr fun θ => ?_
  rw [show rttZ x = Real.log (inverseRttMedian * x) / Real.sqrt rttLogVariance from rfl]
  simp only [Set.indicator, Set.mem_Iic, Pi.one_apply, div_le_div_iff_of_pos_right hs,
    shortEndpoint]

private theorem shortRoute [DecidableEq H] {i j : H} (hij : i ≠ j) {x : ℝ} (hx : 0 < x)
    (θ : HyperSpace H R) :
    let z := Unisono.Spec.Processes.pairOf i j hij
    sharedRttLog z θ + pop.rtt.slope * pop.privateNetwork *
        max (θ (.xiHostNet i)) (θ (.xiHostNet j)) ≤ Real.log (inverseRttMedian * x) →
      PathSample.baseRtt (extractHyper θ) i j ≤ x := by
  intro z h
  have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  rw [baseRtt_private hij, mul_comm, ← le_div_iff₀ hp]
  rw [show inverseRttMedian * x = x / pop.rtt.median from
    show 1 / pop.rtt.median * x = x / pop.rtt.median by ring] at h
  exact (Real.le_log_iff_exp_le (div_pos hx hp)).mp h

/-- Given the shared innovations, the two hosts use independent private
scores. Integrate the conditional square with both deviation terms.
A nonpositive private loading falls back to the marginal square. -/
theorem bothRttLower_real [DecidableEq H] {i j : H} (hij : i ≠ j)
    (x : ℝ) (pairs : ℕ) :
    ENNReal.ofReal (bothRttLower Real.pi x pairs) ≤
      ∫⁻ θ : HyperSpace H R, (if PathSample.baseRtt (extractHyper θ) i j ≤ x
        then (1 : ℝ≥0∞) else 0) ∂hyperMeasure := by
  rw [bothRttLower_eq]
  split
  · rw [ENNReal.ofReal_zero]; exact zero_le
  next hx =>
    let z := Unisono.Spec.Processes.pairOf i j hij
    have hf : Measurable fun p : ℝ × ℝ => shortEndpoint x p.1 p.2 := by
      unfold shortEndpoint
      exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
        measurable_const measurable_const
    refine (ENNReal.ofReal_le_ofReal (min_le_right ..)).trans ?_
    refine (rtt_both_lower hij z (shortEndpoint x) hf (fun w u => by
      unfold shortEndpoint; split <;> simp) (endpointLower_bounds x pairs).1
      (shortEndpoint_mass (R := R) hij x pairs)
      (deviation_lower z x (endpointLower x pairs) pairs)).trans ?_
    refine lintegral_mono fun θ => ?_
    unfold shortEndpoint
    split
    · split
      · rename_i h₁ h₂
        have hb := shortRoute hij (lt_of_not_ge hx) θ
        dsimp only at hb
        rw [ite_eq_left (hb ?_), one_mul]
        rcases le_total (θ (.xiHostNet i)) (θ (.xiHostNet j)) with h | h
        · rw [max_eq_right h]; exact h₂
        · rw [max_eq_left h]; exact h₁
      · rw [mul_zero]; exact zero_le
    · rw [zero_mul]; exact zero_le

/-- A nonpositive loading makes the largest score produce the shortest
delay. It is then enough for just one endpoint to fall below the ceiling. -/
private theorem singleRttLower_real [DecidableEq H] {i j : H} (hij : i ≠ j)
    (hs : pop.rtt.slope ≤ 0) {x : ℝ} (hx : 0 < x) (pairs : ℕ) :
    ENNReal.ofReal (endpointLower x pairs) ≤
      ∫⁻ θ : HyperSpace H R, (if PathSample.baseRtt (extractHyper θ) i j ≤ x
        then (1 : ℝ≥0∞) else 0) ∂hyperMeasure := by
  refine (shortEndpoint_mass hij x pairs).trans (lintegral_mono fun θ => ?_)
  unfold shortEndpoint
  split
  · rename_i h
    have hp := support.positive pop.privateNetwork (by simp [WorldPrior.positiveInputs])
    have hle := mul_le_mul_of_nonpos_left
      (le_max_left (θ (.xiHostNet i)) (θ (.xiHostNet j))) (mul_nonpos_of_nonpos_of_nonneg hs hp.le)
    rw [ite_eq_left (shortRoute hij hx θ ((add_le_add_right hle _).trans h))]
  · exact zero_le

omit support in
private theorem forcedMuteProbUpper_eq {x : ℝ} (hx : 0 < x) (pairs : ℕ) :
    1 - forcedMuteProbUpper Real.pi x pairs =
      if pop.rtt.slope ≤ 0 then endpointLower x pairs else bothRttLower Real.pi x pairs := by
  rw [bothRttLower_eq, endpointLower_eq, ite_eq_right (not_le.mpr hx)]
  unfold forcedMuteProbUpper
  simp only [le_real, show (s0 : ℝ) = 0 from rfl, ite_eq_right (not_le.mpr hx),
    show (sQ 2 1 : ℝ) = 2 by norm_num [fraction_real]]
  split
  · rfl
  · let q := endpointRttTail Real.pi x pairs
    let d := rttDeviation Real.pi x (1-q) pairs
    change 1 - max 0 (q * (2 - q) - d) = min 1 ((1-q) * (1-q) + d)
    have he : (1-q) * (1-q) + d = 1 - (q*(2-q)-d) := by ring
    rw [he]
    rcases le_total 0 (q*(2-q)-d) with h | h
    · rw [max_eq_right h, min_eq_right (sub_le_self _ h)]
    rw [max_eq_left h, sub_zero, min_eq_left (show 1 ≤ 1 - (q*(2-q)-d) by linarith only [h])]

/-- Unconditional mass of remote links whose propagation alone
precludes synchronization. No assumption about the self RTT is needed. -/
theorem baseRtt_gt_prob_le [DecidableEq H] {i j : H} (hij : i ≠ j)
    {x : ℝ} (hx : 0 < x) (pairs : ℕ) :
    hyperMeasure {θ : HyperSpace H R | x < PathSample.baseRtt (extractHyper θ) i j}
      ≤ ENNReal.ofReal (forcedMuteProbUpper Real.pi x pairs) := by
  let s := {θ : HyperSpace H R | PathSample.baseRtt (extractHyper θ) i j ≤ x}
  have hm : MeasurableSet s := measurableSet_le (measurable_baseRtt_hyper i j) measurable_const
  let q := forcedMuteProbUpper Real.pi x pairs
  have pass : ENNReal.ofReal (1 - q) ≤ hyperMeasure s := by
    unfold q
    rw [forcedMuteProbUpper_eq hx, ← lintegral_indicator_one hm]
    simp only [Set.indicator, s, Set.mem_ofPred_eq, Pi.one_apply]
    split
    · exact singleRttLower_real hij ‹_› hx pairs
    · exact bothRttLower_real hij x pairs
  rw [show {θ : HyperSpace H R | x < PathSample.baseRtt (extractHyper θ) i j} = sᶜ by
    ext; simp [s], measure_compl hm (measure_ne_top _ _), measure_univ]
  refine tsub_le_iff_right.mpr ?_
  calc
    1 = ENNReal.ofReal (q + (1 - q)) := by rw [add_comm, sub_add_cancel, ENNReal.ofReal_one]
    _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add le_rfl pass)

end Gate

private def frac (pairs n : ℕ) : ℝ := (n : ℝ) / ((pairs+1 : ℕ) : ℝ)

omit pop in
private theorem frac_step (pairs n : ℕ) :
    0 ≤ frac pairs n ∧ frac pairs n ≤ frac pairs (n+1) := by
  unfold frac
  exact ⟨by positivity, div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _))
    (Nat.cast_nonneg _)⟩

omit pop in
private theorem frac_lt_one {pairs n : ℕ} (hn : n ≤ pairs) : frac pairs n < 1 :=
  (div_lt_one (by positivity : 0 < ((pairs+1 : ℕ) : ℝ))).mpr
    (Nat.cast_lt.mpr (Nat.lt_succ_of_le hn))

private theorem shortRttSum_succ (k : ℝ) (pairs n : ℕ) :
    shortRttSum Real.pi k pairs (n+1) =
      shortRttSum Real.pi k pairs n +
        (frac pairs (n+1)^2 - frac pairs n^2) *
          bothRttLower Real.pi (k * (1 - frac pairs (n+1))) pairs := by
  rw [shortRttSum, pow_two, pow_two]
  rfl

private theorem shortRttSum_bounds (k : ℝ) (pairs n : ℕ) :
    shortRttSum Real.pi k pairs n ∈ Set.Icc (0 : ℝ) (frac pairs n ^ 2) := by
  induction n with
  | zero => exact ⟨le_rfl, sq_nonneg _⟩
  | succ n ih =>
    rw [shortRttSum_succ]
    have hs := frac_step pairs n
    have hd := sub_nonneg.mpr (pow_le_pow_left₀ hs.1 hs.2 2)
    have h := bothRttLower_bounds (k * (1 - frac pairs (n+1))) pairs
    refine ⟨add_nonneg ih.1 (mul_nonneg hd h.1), ?_⟩
    exact (add_le_add ih.2 (mul_le_of_le_one_right hd h.2)).trans_eq
      (by ring)

theorem shortRttRefund_bounds (b : ℝ) (pairs : ℕ) :
    shortRttRefund Real.pi b pairs ∈ Set.Ico (0 : ℝ) 1 := by
  have h := shortRttSum_bounds (admittedRttMeanLower Real.pi b pairs / splitOddsBudget Real.pi pairs)
    pairs pairs
  have hf := frac_lt_one (le_refl pairs)
  exact ⟨h.1, h.2.trans_lt (by
    rw [pow_two]
    exact (mul_le_of_le_one_right (frac_step pairs pairs).1 hf.le).trans_lt hf)⟩

private def cappedRefund (k u t : ℝ) : ℝ :=
  min (k^2 * u^2) ((max 0 (k-t))^2)

omit pop in
private theorem refund_step {k₀ k u v t w : ℝ} (hk₀ : 0 ≤ k₀) (hk : k₀ ≤ k)
    (hu : 0 ≤ u) (hv : u ≤ v) (hv1 : v ≤ 1) (ht : t ≤ w) :
    ENNReal.ofReal (cappedRefund k u t) +
        ENNReal.ofReal (k^2 * (v^2 - u^2)) * (if w ≤ k₀ * (1 - v) then 1 else 0) ≤
      ENNReal.ofReal (cappedRefund k v t) := by
  have hd := pow_le_pow_left₀ hu hv 2
  unfold cappedRefund
  split
  next hw =>
    have hs : k*v ≤ max 0 (k-t) := by
      refine le_max_of_le_right ?_
      have h := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hv1)
      linarith only [ht,hw,h]
    have hl := pow_le_pow_left₀ (mul_nonneg (hk₀.trans hk) (hu.trans hv)) hs 2
    rw [mul_pow] at hl
    rw [mul_one, min_eq_left hl,
      min_eq_left ((mul_le_mul_of_nonneg_left hd (sq_nonneg k)).trans hl),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hd)),
      ← mul_add, add_comm (u^2), sub_add_cancel]
  next =>
    rw [mul_zero, add_zero]
    exact ENNReal.ofReal_le_ofReal (min_le_min
      (mul_le_mul_of_nonneg_left hd (sq_nonneg k)) le_rfl)

variable [support : TimingSupport pop]

private theorem shortRttSum_integral [DecidableEq H] {s i : H} (hi : s ≠ i) (b : ℝ)
    {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : k₀ ≤ k) (pairs n : ℕ) (hn : n ≤ pairs) :
    ENNReal.ofReal (k^2 * shortRttSum Real.pi k₀ pairs n) ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        (cappedRefund k (frac pairs n) (admittedRtt s i b θ)) ∂hyperMeasure := by
  induction n with
  | zero =>
    change ENNReal.ofReal (k^2 * 0) ≤ _
    rw [mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  | succ n ih =>
    let u := frac pairs n
    let v := frac pairs (n+1)
    let x := k₀ * (1-v)
    obtain ⟨hu, hv⟩ := frac_step pairs n
    have hD : 0 ≤ v^2-u^2 := sub_nonneg.mpr (pow_le_pow_left₀ hu hv 2)
    have ha := (shortRttSum_bounds k₀ pairs n).1
    have hp := (bothRttLower_bounds x pairs).1
    have hd := mul_nonneg (sq_nonneg k) hD
    rw [shortRttSum_succ, mul_add, ← mul_assoc (k^2) (v^2-u^2),
      ENNReal.ofReal_add (mul_nonneg (sq_nonneg k) ha) (mul_nonneg hd hp),
      ENNReal.ofReal_mul hd]
    refine (add_le_add (ih (by omega))
      (mul_le_mul_right (bothRttLower_real (R := R) hi x pairs) _)).trans ?_
    have hm : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (cappedRefund k u (admittedRtt s i b θ)) := by
      have ht := measurable_admittedRtt (R := R) s i b
      unfold cappedRefund
      fun_prop
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hm]
    refine lintegral_mono fun θ => refund_step hk₀ hk hu hv (frac_lt_one hn).le ?_
    unfold admittedRtt
    dsimp only
    split
    · exact le_rfl
    · exact PathSample.baseRtt_nonneg _ _ _

omit support in
private theorem adjustedSplitBudget_eq (b : ℝ) (pairs : ℕ) :
    adjustedSplitBudget Real.pi b pairs =
      splitOddsBudget Real.pi pairs - shortRttRefund Real.pi b pairs := rfl

omit support in
theorem adjustedSplitBudget_pos (b : ℝ) (pairs : ℕ) :
    0 < adjustedSplitBudget Real.pi b pairs := by
  rw [adjustedSplitBudget_eq, sub_pos]
  refine (shortRttRefund_bounds b pairs).2.trans_le ?_
  rw [splitOddsBudget_eq]
  exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le
    ((standardNormalMass_nonneg _).trans (centralCdfUpper_bounds _ _).1))

private theorem admittedRttMeanLower_nonneg {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    0 ≤ admittedRttMeanLower Real.pi b pairs := by
  have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  rw [admittedRttMeanLower_eq hb]
  exact mul_nonneg (by positivity) (le_max_left _ _)

/-- Each mesh cell contributes only where the full route is short enough.
The admitted RTT can be smaller, including zero on a rejected route. -/
theorem shortRttRefund_real [DecidableEq H] {s i : H} (hi : s ≠ i)
    {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    let k := admittedRttMeanLower Real.pi b pairs / adjustedSplitBudget Real.pi b pairs
    ENNReal.ofReal (k^2 * shortRttRefund Real.pi b pairs) ≤
      ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal ((max 0 (k - admittedRtt s i b θ))^2) ∂hyperMeasure := by
  intro k
  have hm := admittedRttMeanLower_nonneg hb pairs
  have hk₀ := div_nonneg hm (splitOddsBudget_pos pairs).le
  have hk := div_le_div_of_nonneg_left hm (adjustedSplitBudget_pos b pairs)
    (show adjustedSplitBudget Real.pi b pairs ≤ splitOddsBudget Real.pi pairs by
      rw [adjustedSplitBudget_eq]
      exact sub_le_self _ (shortRttRefund_bounds b pairs).1)
  refine (shortRttSum_integral (R := R) hi b hk₀ hk pairs pairs le_rfl).trans ?_
  exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _)

omit support in
private theorem staticOffsetSqUpper_eq (b : ℝ) (pairs : ℕ) :
    let m := admittedRttMeanLower Real.pi b pairs
    staticOffsetSqUpper Real.pi b pairs = max 0
      (splitMomentCap pop.splitCap * truncatedRttSqUpper Real.pi b pairs -
        splitCreditSlope pop.splitCap * (m * m / adjustedSplitBudget Real.pi b pairs)) := by
  unfold staticOffsetSqUpper splitCredit
  rfl

omit support in
private theorem splitCredit_eq (b : ℝ) (pairs : ℕ) :
    let m := admittedRttMeanLower Real.pi b pairs
    splitCredit Real.pi b pairs =
      splitCreditSlope pop.splitCap * (m * m / adjustedSplitBudget Real.pi b pairs) := by
  unfold splitCredit
  rfl

/-- The computable test for a positive reduction compares a lower bound
on the probability of winning with an upper bound on the discarded tail. -/
theorem splitCredit_pos_iff {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    0 < splitCredit Real.pi b pairs ↔
      centralCdfUpper Real.pi (Real.sqrt rttLogVariance - rttZ b) pairs <
        1 - centralCdfUpper Real.pi (-(rttPrivateLoad / Real.sqrt 2)) pairs := by
  rw [splitCredit_eq, admittedRttMeanLower_eq hb, rttZ_real]
  have hm := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  have hp := splitCreditSlope_pos support.split_pos
  have hd := adjustedSplitBudget_pos b pairs
  by_cases h : centralCdfUpper Real.pi
      (Real.sqrt rttLogVariance - Real.log (b / pop.rtt.median) / Real.sqrt rttLogVariance) pairs <
      1 - centralCdfUpper Real.pi (-(rttPrivateLoad / Real.sqrt 2)) pairs
  · rw [max_eq_right (sub_nonneg.mpr h.le)]
    have ht := sub_pos.mpr h
    exact iff_of_true (by positivity) h
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
    simp [h]

private theorem remoteOffset_bounds [DecidableEq H] {s i : H} (hi : s ≠ i)
    {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    splitCredit Real.pi b pairs ≤ splitMomentCap pop.splitCap * truncatedRttSqUpper Real.pi b pairs ∧
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s i b p ^ 2) ∂unifiedMeasure) ≤
      ENNReal.ofReal (staticOffsetSqUpper Real.pi b pairs) := by
  rw [splitCredit_eq, staticOffsetSqUpper_eq]
  refine staticOffset_sq_integral_le_refund hi b (admittedRttMeanLower_nonneg hb pairs)
    (adjustedSplitBudget_pos b pairs) (shortRttRefund_bounds b pairs).1
    (shortRttRefund_real hi hb pairs) (admittedRttMeanLower_real hi hb pairs) ?_
    (truncatedRttSqUpper_real b hb pairs)
  rw [adjustedSplitBudget_eq, sub_add_cancel]
  exact splitOddsBudget_real hi pairs

/-- The reduction is exact on every networked deployment. In particular
the clamp to zero never masks a negative charge over the reals. -/
theorem staticOffsetSqUpper_add_credit [DecidableEq H] (dep : Deployment H R)
    (hnet : ∃ r, dep.host r ≠ dep.sender) {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    staticOffsetSqUpper Real.pi b pairs + splitCredit Real.pi b pairs =
      splitMomentCap pop.splitCap * truncatedRttSqUpper Real.pi b pairs := by
  obtain ⟨r, hr⟩ := hnet
  have hu := (remoteOffset_bounds (R := R) (Ne.symm hr) hb pairs).1
  rw [splitCredit_eq] at hu
  rw [staticOffsetSqUpper_eq, splitCredit_eq, max_eq_right (sub_nonneg.mpr hu), sub_add_cancel]

omit support in
/-- Extra seconds squared recovered per remote host, relative to using
the first moment alone with the same RTT second-moment bound. -/
theorem splitCredit_gain_nonneg (b : ℝ) (pairs : ℕ) :
    0 ≤ splitCredit Real.pi b pairs - meanSplitCredit Real.pi b pairs := by
  rw [sub_nonneg, splitCredit_eq]
  unfold meanSplitCredit
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (mul_self_nonneg _) (adjustedSplitBudget_pos b pairs)
      (sub_le_self _ (shortRttRefund_bounds b pairs).1)) (splitCreditSlope_nonneg _)

theorem staticOffsetSqUpper_mean_saving [DecidableEq H] (dep : Deployment H R)
    (hnet : ∃ r, dep.host r ≠ dep.sender) {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    staticOffsetSqUpper Real.pi b pairs +
        (splitCredit Real.pi b pairs - meanSplitCredit Real.pi b pairs) =
      splitMomentCap pop.splitCap * truncatedRttSqUpper Real.pi b pairs -
        meanSplitCredit Real.pi b pairs := by
  rw [← staticOffsetSqUpper_add_credit dep hnet hb pairs, add_sub_assoc]

omit support in
theorem staticOffsetSqUpper_nonneg (b : ℝ) (pairs : ℕ) :
    0 ≤ staticOffsetSqUpper Real.pi b pairs := by
  rw [staticOffsetSqUpper_eq]
  exact le_max_left ..

/-- Exact reduction at the same precision and cutoff, retaining the same
split credit. If the new comparison loses, the reduction is zero. -/
theorem staticOffsetSqUpper_saving [DecidableEq H] (dep : Deployment H R)
    (hnet : ∃ r, dep.host r ≠ dep.sender) {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    staticOffsetSqUpper Real.pi b pairs +
        splitMomentCap pop.splitCap * max 0
          (productRttSqUpper Real.pi b pairs - midpointRttSqUpper Real.pi b pairs) =
      splitMomentCap pop.splitCap * productRttSqUpper Real.pi b pairs - splitCredit Real.pi b pairs := by
  have ht := staticOffsetSqUpper_add_credit dep hnet hb pairs
  change _ = splitMomentCap pop.splitCap *
    min (productRttSqUpper Real.pi b pairs) (midpointRttSqUpper Real.pi b pairs) at ht
  apply eq_sub_iff_add_eq.mpr
  rw [add_right_comm, ht, ← mul_add]
  rcases le_total (productRttSqUpper Real.pi b pairs) (midpointRttSqUpper Real.pi b pairs) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h), add_sub_cancel]

/-- The computable per-link cap includes the dependence between propagation
and spread. No assumptions on controller performance enter this estimate. -/
theorem staticOffsetSqUpper_real [DecidableEq H] (s i : H) (b : ℝ) (hb : 0 < b) (pairs : ℕ) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s i b p ^ 2) ∂unifiedMeasure) ≤
      ENNReal.ofReal (staticOffsetSqUpper Real.pi b pairs) := by
  by_cases hi : s = i
  · subst i
    simp [staticOffset_self]
  exact (remoteOffset_bounds hi hb pairs).2

omit support in
/-- Comparison to the previous bound at the same ceiling and precision. -/
theorem staticOffsetSqUpper_le_moment (b : ℝ) (hb : 0 < b) (pairs : ℕ) :
    staticOffsetSqUpper Real.pi b pairs ≤
      splitMomentCap pop.splitCap * truncatedRttSqUpper Real.pi b pairs := by
  rw [staticOffsetSqUpper_eq]
  have hu := (fpBaseRttTruncSq_nonneg b).trans (truncatedRttSqUpper_real b hb pairs)
  exact max_le (mul_nonneg (splitMomentCap_nonneg _) hu)
    (sub_le_self _ (mul_nonneg (splitCreditSlope_nonneg _)
      (div_nonneg (mul_self_nonneg _) (adjustedSplitBudget_pos _ _).le)))

omit support in
/-- At every positive propagation ceiling and CDF resolution the
charge is bounded by the previous single Gaussian moment. -/
theorem staticOffsetSqUpper_le_variance (b : ℝ) (hb : 0 < b) (pairs : ℕ) :
    staticOffsetSqUpper Real.pi b pairs ≤
      splitVarianceCap pop.splitCap * truncatedRttSqUpper Real.pi b pairs := by
  refine (staticOffsetSqUpper_le_moment b hb pairs).trans ?_
  exact mul_le_mul_of_nonneg_right (splitMomentCap_le _)
    ((fpBaseRttTruncSq_nonneg b).trans (truncatedRttSqUpper_real b hb pairs))

omit pop support in
/-- The native evaluator uses the same budget, clock correction and reply lag
as the closed-window invariant. -/
theorem baseRttCeiling_real (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) :
    baseRttCeiling (tightParamsOfDeployment dep la c kn).syncBudget kn.maxReplyLag =
      syncBaseRttGate dep la c kn := by
  unfold baseRttCeiling syncBaseRttGate
  rw [maxClockLogRateK_eq]
  norm_num [fraction_real]
  rfl

variable [DecidableEq H]

section Forced

omit support in
theorem tightInGate_iff_rtt (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (r : Fin R) (θ : HyperSpace H R) :
    tightInGate dep la c kn r θ ↔ dep.host r = dep.sender ∨
      PathSample.baseRtt (extractHyper θ) dep.sender (dep.host r) ≤ syncBaseRttGate dep la c kn := by
  unfold tightInGate tightRttFloorH syncBaseRttGate
  rw [Real.exp_neg, sub_le_iff_le_add, inv_mul_le_iff₀ (Real.exp_pos _)]

/-- Paths above the propagation ceiling contribute their actual missedAt
charge at every output. The indicator is zero on all other paths. -/
def forcedMiss (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℝ≥0∞ :=
  if tightInGate dep la c kn r p.1 then 0 else
    (missedAt ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la r) k : ℝ≥0∞)

private theorem forcedMiss_eq (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (r : Fin R) (k : ℕ) :
    (fun p => forcedMiss dep la c kn p r k) =
      fun p : UnifiedSpace H R => {θ | ¬ tightInGate dep la c kn r θ}.indicator
        (fun _ => (1 : ℝ≥0∞)) p.1 := by
  funext p
  unfold forcedMiss
  by_cases hg : tightInGate dep la c kn r p.1
  · rw [ite_eq_left hg, Set.indicator_of_notMem (not_not.mpr hg)]
  · rw [ite_eq_right hg, unifiedTightSolution_missedAt_eq_one_of_not_inGate dep la c kn p r hg,
      Set.indicator_of_mem hg]
    simp

/-- Full-prior long-run contribution to the missed-sample objective. This
excludes transient loss of sync on paths inside the physical ceiling. -/
theorem longRun_forcedMiss_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (pairs : ℕ) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs (forcedMiss dep la c kn p) T ∂unifiedMeasure) ≤
      ENNReal.ofReal (forcedMuteProbUpper Real.pi (syncBaseRttGate dep la c kn) pairs) *
        ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) := by
  have hm (r : Fin R) : Measurable ({θ | ¬ tightInGate dep la c kn r θ}.indicator
      (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_tightInGate dep la c kn r).compl
  refine longRun_accruedOutputs_le_of_tail_uniform dep ?_ ENNReal.one_ne_top ?_ 0 ?_
  · intro r k
    rw [forcedMiss_eq]
    exact (hm r).comp measurable_fst
  · intro p r k
    rw [congrFun (forcedMiss_eq dep la c kn r k) p]
    exact Set.indicator_le_self _ _ _
  · intro r k _
    rw [forcedMiss_eq, lintegral_unified_fst (hm r)]
    refine le_trans (lintegral_indicator_one (μ := hyperMeasure)
      (measurableSet_tightInGate dep la c kn r).compl).le ?_
    by_cases he : dep.sender = dep.host r
    · rw [show {θ : HyperSpace H R | tightInGate dep la c kn r θ}ᶜ = ∅ from
        Set.eq_empty_of_forall_notMem fun _ h => h (.inl he.symm), measure_empty]
      exact zero_le
    refine (measure_mono ?_).trans (baseRtt_gt_prob_le he (syncBaseRttGate_pos dep la c hk) pairs)
    intro θ h
    exact lt_of_not_ge fun hle => h ((tightInGate_iff_rtt dep la c kn r θ).mpr (.inr hle))

end Forced

/-- Static propagation asymmetry charged only to frames that actually have
a play time. This component excludes NIC and queue delays and clock drift. -/
def playedStaticSq (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (r : Fin R) (p : UnifiedSpace H R) (n : ℕ) : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  if w.playTime ((unifiedTightSolution dep la c kn).plays w la) r n = none then 0
  else ENNReal.ofReal (((PathSample.baseSplit (extractHyper p.1) (extractDyn p.2)
    dep.sender (dep.host r) - 1 / 2) *
      PathSample.baseRtt (extractHyper p.1) dep.sender (dep.host r)) ^ 2)

/-- The propagation ceiling is independent of the directional innovation.
Use it as an envelope before integrating. Conditioning on successful plays
instead would introduce selection bias. -/
theorem longRun_playedStaticSq_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (r : Fin R) (pairs : ℕ) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames (playedStaticSq dep la c kn r p) T ∂unifiedMeasure) ≤
      ENNReal.ofReal (staticOffsetSqUpper Real.pi (syncBaseRttGate dep la c kn) pairs) := by
  let B := syncBaseRttGate dep la c kn
  let Z := fun p : UnifiedSpace H R => ENNReal.ofReal
    (staticOffset dep.sender (dep.host r) B p ^ 2)
  have hZ : ∫⁻ p, Z p ∂unifiedMeasure ≤ ENNReal.ofReal (staticOffsetSqUpper Real.pi B pairs) := by
    exact staticOffsetSqUpper_real _ _ B (syncBaseRttGate_pos dep la c hk) pairs
  have hpt (p : UnifiedSpace H R) (n : ℕ) : playedStaticSq dep la c kn r p n ≤ Z p := by
    by_cases h : dep.host r = dep.sender
    · simp [playedStaticSq, h, PathSample.baseSplit]
    by_cases hg : tightInGate dep la c kn r p.1
    · have hle := ((tightInGate_iff_rtt dep la c kn r p.1).mp hg).resolve_left h
      dsimp only [Z, playedStaticSq, staticOffset]
      rw [ite_eq_left hle]
      split
      · exact zero_le
      · exact le_rfl
    · dsimp only [playedStaticSq]
      rw [ite_eq_left (unifiedTightSolution_playTime_none_of_not_inGate dep la c kn p r hg n)]
      exact zero_le
  refine le_trans ?_ ((longRun_accruedFrames_const_le dep
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ)).trans hZ)
  refine Filter.limsup_le_limsup (Eventually.of_forall fun T =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  unfold World.accruedFrames
  refine tsum_le_tsum fun n => ?_
  split
  · exact mul_le_mul_of_nonneg_right (hpt p n) zero_le
  · exact le_rfl

/-- Evaluate a component of sync on precisely the pairs playing this frame. -/
def playedPairSum (times : Fin R → Option Time) (f : Fin R → Time → ℝ) : ℝ≥0∞ :=
  ((R : ℝ≥0∞)^2)⁻¹ * ∑ q ∈ speakerPairs R,
    match times q.1, times q.2 with
    | some t, some u => ENNReal.ofReal ((f q.1 t - f q.2 u)^2)
    | _, _ => 0

section FrameSums
omit pop support

private theorem forIn_sum_projection {α : Type} (n : ℕ) (init : α)
    (step : ℕ → α → Id (ForInStep α)) (proj : α → ℝ) (cost : ℕ → ℝ)
    (h : ∀ i a, ∃ b, step i a = ForInStep.yield b ∧ proj b = proj a + cost i) :
    proj (forIn [:n] init step) = proj init + ∑ i ∈ Finset.range n, cost i := by
  have aux (l : List ℕ) (x : α) : proj (forIn l x step) = proj x + (l.map cost).sum := by
    induction l generalizing x with
    | nil =>
      simp only [List.forIn_nil, List.map_nil, List.sum_nil, add_zero]
      rfl
    | cons i l ih =>
      obtain ⟨y, he, hp⟩ := h i x
      rw [List.forIn_cons, he, List.map_cons, List.sum_cons]
      change proj (forIn l y step) = _
      rw [ih, hp, add_assoc]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    ← List.range_eq_range', ← List.sum_toFinset cost List.nodup_range, List.toFinset_range]
    using aux (List.range n) init

private def playDiff (x y : Option ℝ) : ℝ :=
  match x, y with
  | some a, some b => (a - b) ^ 2
  | _, _ => 0

private theorem frameCosts_sync_sum (times : Array (Option ℝ)) (cap target dt : ℝ) :
    (TraceObjectives.frameCosts times cap target dt).1 =
      dt * ((∑ i ∈ Finset.range times.size, ∑ j ∈ Finset.range i,
        playDiff times[i]?.join times[j]?.join) / (↑(max 1 times.size) : ℝ)^2) := by
  simp only [TraceObjectives.frameCosts, Id.run, Bind.bind, Pure.pure]
  rw [pow_two (↑(max 1 times.size) : ℝ)]
  refine congrArg (fun s : ℝ => dt * (s / (↑(max 1 times.size) * ↑(max 1 times.size)))) ?_
  let cost (i : ℕ) := ∑ j ∈ Finset.range i, playDiff times[i]?.join times[j]?.join
  refine (forIn_sum_projection times.size ((0, 0, 0) : ℝ × ℝ × ℝ) _
    Prod.fst cost ?_).trans (zero_add _)
  intro i a
  unfold cost
  cases times[i]?.join with
  | none => exact ⟨a, rfl, by simp [playDiff]⟩
  | some t =>
    refine ⟨_, rfl, ?_⟩
    refine forIn_sum_projection i a.1 _ id (fun j => playDiff (some t) times[j]?.join) ?_
    intro j b
    cases times[j]?.join with
    | none => exact ⟨b, rfl, (add_zero _).symm⟩
    | some u => exact ⟨_, rfl, congrArg (b + ·) (pow_two (t - u)).symm⟩

private theorem frameCosts_sync_pairs (times : Fin R → Option ℝ) :
    let v := Array.ofFn times
    (∑ i ∈ Finset.range v.size, ∑ j ∈ Finset.range i, playDiff v[i]?.join v[j]?.join) =
      ∑ q ∈ speakerPairs R, playDiff (times q.1) (times q.2) := by
  intro v
  have hv (i : Fin R) : v[i.val]?.join = times i := by
    simp only [v, Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.join_some]
  have hs : v.size = R := Array.size_ofFn
  rw [hs, Finset.sum_range, speakerPairs, Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : Finset.range i.val = (Finset.range R).filter (fun j => j < i.val) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    exact ⟨fun h => ⟨h.trans i.isLt, h⟩, And.right⟩
  rw [hr, Finset.sum_filter, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hv i, hv j]
  by_cases hj : j < i
  · rw [ite_eq_left hj, ite_eq_left (show j.val < i.val from hj)]
    cases times i <;> cases times j <;> simp only [playDiff]
    ring
  · rw [ite_eq_right hj, ite_eq_right (show ¬j.val < i.val from hj)]

private theorem playDiff_nonneg (x y : Option ℝ) : 0 ≤ playDiff x y := by
  cases x <;> cases y <;> simp [playDiff, sq_nonneg]

/-- The synchronization component of the executable frame scorer,
including unplayed speakers and either an empty or a nonempty topology. -/
theorem frameCosts_sync (times : Fin R → Option ℝ) (cap target dt : ℝ)
    (hd : 0 ≤ dt) :
    ENNReal.ofReal (TraceObjectives.frameCosts (Array.ofFn times) cap target dt).1 =
      ENNReal.ofReal dt * playedPairSum times (fun _ t => t) := by
  rw [frameCosts_sync_sum, frameCosts_sync_pairs times, Array.size_ofFn, ENNReal.ofReal_mul hd,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ => playDiff_nonneg _ _)]
  by_cases h : R = 0
  · subst R
    simp [playedPairSum, speakerPairs]
  rw [max_eq_right (Nat.pos_of_ne_zero h), div_eq_mul_inv, mul_comm _ ((_ ^ 2)⁻¹)]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun q _ => ?_))
  cases times q.1 <;> cases times q.2 <;> simp [playDiff]

omit [DecidableEq H] in
theorem frameCosts_syncCost (w : World H R)
    (plays : Fin R → ℕ → Option ℝ) (n : ℕ) (cap target dt : ℝ) (hd : 0 ≤ dt) :
    ENNReal.ofReal (TraceObjectives.frameCosts
      (Array.ofFn fun r => w.playTime plays r n) cap target dt).1 =
        ENNReal.ofReal dt * w.syncCost plays n := by
  rw [frameCosts_sync _ _ _ _ hd]
  rfl

end FrameSums

/-- The evaluator sees the two directed propagation floors. Their
sum recovers the round trip, independently of the orientation. -/
def traceOffset (s i : H) (B : ℝ) (p : UnifiedSpace H R) : ℝ :=
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let base (j k : H) := PathSample.baseRtt θ j k * PathSample.baseSplit θ ω j k
  (gatedOffset B (base s i) (base i s)).getD 0

omit support in
theorem traceOffset_eq (s i : H) (B : ℝ) (p : UnifiedSpace H R) :
    traceOffset s i B p = staticOffset s i B p := by
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let t := PathSample.baseRtt θ s i
  let x := PathSample.baseSplit θ ω s i
  have hy : PathSample.baseSplit θ ω i s = 1 - x :=
    eq_sub_of_add_eq' (PathSample.baseSplit_symm_add θ ω s i)
  change (gatedOffset B (t * x)
    (PathSample.baseRtt θ i s * PathSample.baseSplit θ ω i s)).getD 0 = _
  rw [hy, baseRtt_symm_sc θ i s]
  unfold gatedOffset
  rw [show (sQ 2 1 : ℝ) = 2 by norm_num [fraction_real]]
  have ht : sAdd (t * x) (t * (1 - x)) = t := by
    change t * x + t * (1 - x) = t
    ring
  rw [ht]
  unfold staticOffset
  by_cases h : t ≤ B
  · rw [ite_eq_left h, ite_eq_right (Bool.eq_false_iff.mp
      (show AlgScalar.lt B t = false from decide_eq_false (not_lt.mpr h)))]
    change (t * x - t * (1 - x)) / 2 = (x - 1 / 2) * t
    ring
  · rw [ite_eq_right h, ite_eq_left (show AlgScalar.lt B t = true from decide_eq_true (lt_of_not_ge h))]
    rfl

omit support in
/-- The evaluator passes all offsets as present, including zero
offsets. This is the term removed from each trial before weighting. -/
theorem frameCosts_staticSyncEnvelope (dep : Deployment H R) (B : ℝ) (p : UnifiedSpace H R) :
    ENNReal.ofReal (TraceObjectives.frameCosts (Array.ofFn fun r =>
      some (traceOffset dep.sender (dep.host r) B p)) 0 0 1).1 =
        staticSyncEnvelope dep B p := by
  simp_rw [traceOffset_eq]
  rw [frameCosts_sync _ _ _ _ zero_le_one, ENNReal.ofReal_one, one_mul]
  rfl

def playedStaticSync (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (p : UnifiedSpace H R) (n : ℕ) : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  let plays := (unifiedTightSolution dep la c kn).plays w la
  playedPairSum (fun r => w.playTime plays r n)
    (fun r _ => staticOffset dep.sender (dep.host r) (syncBaseRttGate dep la c kn) p)

/-- The remainder after removing each host's signed static delay.
It includes any error from estimating clocks, queues, device timing and control. -/
def playedResidualSync (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (p : UnifiedSpace H R) (n : ℕ) : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  let plays := (unifiedTightSolution dep la c kn).plays w la
  playedPairSum (fun r => w.playTime plays r n)
    (fun r t => t - staticOffset dep.sender (dep.host r) (syncBaseRttGate dep la c kn) p)

private theorem playedStaticSync_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (n : ℕ) :
    playedStaticSync dep la c kn p n ≤ staticSyncEnvelope dep (syncBaseRttGate dep la c kn) p := by
  unfold playedStaticSync playedPairSum staticSyncEnvelope
  refine mul_le_mul_right (Finset.sum_le_sum fun q _ => ?_) _
  split
  · exact le_rfl
  · exact zero_le

theorem staticSyncEnvelope_le_kernel (dep : Deployment H R) {B : ℝ} (hB : 0 < B) (pairs : ℕ) :
    (∫⁻ p, staticSyncEnvelope dep B p ∂unifiedMeasure) ≤
      ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
        ENNReal.ofReal (staticOffsetSqUpper Real.pi B pairs) :=
  staticSyncEnvelope_integral_le dep B (fun h => staticOffsetSqUpper_real _ h B hB pairs)

private theorem longRun_staticSyncEnvelope_le (dep : Deployment H R) {B : ℝ} (hB : 0 < B) (pairs : ℕ) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames (fun _ => staticSyncEnvelope dep B p) T ∂unifiedMeasure) ≤
      ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
        ENNReal.ofReal (staticOffsetSqUpper Real.pi B pairs) := by
  have h := staticSyncEnvelope_le_kernel dep hB pairs
  exact (longRun_accruedFrames_const_le dep (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h)).trans h

/-- Full-prior static contribution with the actual pair mask and objective
normalization. The same host contributes no static mismatch to a pair. -/
theorem longRun_playedStaticSync_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (pairs : ℕ) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames (playedStaticSync dep la c kn p) T ∂unifiedMeasure) ≤
      ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
        ENNReal.ofReal (staticOffsetSqUpper Real.pi (syncBaseRttGate dep la c kn) pairs) := by
  refine le_trans ?_ (longRun_staticSyncEnvelope_le dep (syncBaseRttGate_pos dep la c hk) pairs)
  refine limsup_le_limsup (Eventually.of_forall fun T =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  unfold World.accruedFrames
  refine tsum_le_tsum fun n => ?_
  split
  · exact mul_le_mul_of_nonneg_right (playedStaticSync_le dep la c kn p n) zero_le
  · exact le_rfl

omit pop support in
private theorem split_sync_sq (t u x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ((t - u)^2) ≤
      ENNReal.ofReal (1 + ε) * ENNReal.ofReal ((x - y)^2) +
      ENNReal.ofReal (1 + ε⁻¹) * ENNReal.ofReal ((t - x - (u - y))^2) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_iff_right₀ hε).mp
  field_simp
  nlinarith only [sq_nonneg (ε * (x - y) - (t - x - (u - y)))]

private theorem syncCost_le_split (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let w := unifiedWorld dep p
    w.syncCost ((unifiedTightSolution dep la c kn).plays w la) n ≤
      ENNReal.ofReal (1 + ε) * staticSyncEnvelope dep (syncBaseRttGate dep la c kn) p +
      ENNReal.ofReal (1 + ε⁻¹) * playedResidualSync dep la c kn p n := by
  refine le_trans ?_ (add_le_add (mul_le_mul_right (playedStaticSync_le dep la c kn p n) _) le_rfl)
  dsimp only [World.syncCost, playedStaticSync, playedResidualSync, playedPairSum, speakerPairs]
  rw [mul_left_comm (ENNReal.ofReal (1 + ε)), mul_left_comm (ENNReal.ofReal (1 + ε⁻¹)),
    ← mul_add]
  apply mul_le_mul_right
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  unfold World.pairCost
  split
  · rename_i t u ht hu
    rw [ht, hu]
    exact split_sync_sq _ _ _ _ hε
  · exact zero_le

private theorem static_accrual_measurable (dep : Deployment H R) (B T : ℝ) :
    Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedFrames (fun _ => staticSyncEnvelope dep B p) T := by
  unfold World.accruedFrames
  simp_rw [tsum_eq_iSup_sum]
  refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
  have hc := (unifiedWorld_measurableWorld dep).capture
  exact Measurable.ite (measurableSet_lt (hc n) measurable_const)
    ((measurable_staticSyncEnvelope dep B).mul ((hc (n+1)).sub (hc n)).ennreal_ofReal) measurable_const

/-- Split the controller's actual sync objective for any positive Young
parameter. The dynamic remainder is still a full-prior long-run expectation,
not a parameter-only estimate. No independence of playback is used. -/
theorem unifiedTightSolution_longRun_sync_le_static_add (dep : Deployment H R) (la : ℕ+)
    (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) {ε : ℝ} (hε : 0 < ε) (pairs : ℕ) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedFrames
      ((unifiedWorld dep p).syncCost ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la))
      T ∂unifiedMeasure) ≤
    ENNReal.ofReal (1 + ε) * (ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
      ENNReal.ofReal (staticOffsetSqUpper Real.pi (syncBaseRttGate dep la c kn) pairs)) +
    ENNReal.ofReal (1 + ε⁻¹) * longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames (playedResidualSync dep la c kn p) T ∂unifiedMeasure) := by
  have ha : ENNReal.ofReal (1 + ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb : ENNReal.ofReal (1 + ε⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := longRun_staticSyncEnvelope_le dep (syncBaseRttGate_pos dep la c hk) pairs
  refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add
    ((longRun_const_mul_le ha _).trans (mul_le_mul_right h _)) (longRun_const_mul_le hb _)))
  unfold longRun
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  dsimp only
  have hm := static_accrual_measurable dep (syncBaseRttGate dep la c kn) T
  rw [← lintegral_const_mul _ hm, ← lintegral_const_mul' _ _ hb,
    ← lintegral_add_left (hm.const_mul _)]
  refine lintegral_mono fun p => ?_
  unfold World.accruedFrames
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun n => ?_
  split
  · rw [← mul_assoc, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (syncCost_le_split dep la c kn p n hε) zero_le
  · exact zero_le

/-- Missed-sample cap remaining after charging the propagation tail.
The indicator only partitions the integrand. The law stays unchanged. -/
def inGateMissCap (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℝ≥0∞ :=
  if tightInGate dep la c kn r p.1 then
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la r
    (if f k = none then (1 : ℝ≥0∞) else 0) + extraCapAt dep w r f k
  else 0

private theorem forcedMiss_measurable (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (T : Time) :
    Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs (forcedMiss dep la c kn p) T := by
  let P := fun (p : UnifiedSpace H R) (r : Fin R) (_ : ℕ) =>
    ¬ tightInGate dep la c kn r p.1
  have he : forcedMiss dep la c kn = fun p r k => if P p r k then 1 else 0 := by
    funext p r k
    rw [congrFun (forcedMiss_eq dep la c kn r k) p]
    by_cases hg : tightInGate dep la c kn r p.1 <;> simp [P, hg]
  rw [he]
  exact Unisono.Solutions.Adaptive.Unified.measurable_accruedOutputs_indicator dep P
    (fun r _ => measurable_fst (measurableSet_tightInGate dep la c kn r).compl) T

private theorem accrued_missed_le_forced_add (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (T : Time) :
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la
    w.accruedOutputs (fun r k => missedAt (f r) k) T ≤
      w.accruedOutputs (forcedMiss dep la c kn p) T +
      w.accruedOutputs (inGateMissCap dep la c kn p) T := by
  intro w f
  unfold World.accruedOutputs
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
  rw [← tsum_add]
  refine tsum_le_tsum fun k => ?_
  by_cases ht : (w.speaker r).out k < T
  · simp only [ht, ↓reduceIte, forcedMiss, inGateMissCap]
    by_cases hg : tightInGate dep la c kn r p.1
    · simp only [hg, ↓reduceIte, zero_add]
      have h := unifiedTightSolution_missedAt_le_resume dep la c hk p r k
      dsimp only at h
      exact_mod_cast h
    · simp only [hg, ↓reduceIte, add_zero]
      exact le_rfl
  · simp [ht]

/-- The forced-mute term is a parameter-only charge. All remaining silence
and whole-frame resume losses are integrated over the original full prior.
No drift or resume cost is charged to a permanently silent speaker. -/
theorem unifiedTightSolution_longRun_missed_le_forced_add (dep : Deployment H R)
    (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (pairs : ℕ) :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤
      ENNReal.ofReal (forcedMuteProbUpper Real.pi (syncBaseRttGate dep la c kn) pairs) *
        ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) +
      longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs (inGateMissCap dep la c kn p) T ∂unifiedMeasure) := by
  refine le_trans ?_ ((Unisono.Solutions.Adaptive.Unified.longRun_add_le _ _).trans
    (add_le_add (longRun_forcedMiss_le dep la c hk pairs) le_rfl))
  unfold tightOutputRate longRun
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_left (forcedMiss_measurable dep la c kn T)]
  exact lintegral_mono fun p => accrued_missed_le_forced_add dep la c hk p T

end Unisono.Solutions.Tight
