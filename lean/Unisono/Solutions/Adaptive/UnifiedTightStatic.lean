/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightMoments
public import Unisono.Solutions.Adaptive.UnifiedTightDecomp
import Unisono.Solutions.Adaptive.UnifiedTightRisk
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Static contribution to synchronization

A link's static directional split is logistic-normal. Integrate a bounded
envelope for its squared displacement. For two distinct links reflect one
split innovation to cancel the mixed moment. Both steps precede selection
by playback, which may itself be correlated with either innovation.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.GenerativeWorld (pairOf)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified (hasLaw_dynCoord_fp measurable_baseSplit)

variable {H : Type} {R : ℕ}

private def splitEnvelope (a x : ℝ) : ℝ := (1 - Real.exp (-((a * x / 2) ^ 2))) / 4

private theorem splitEnvelope_nonneg (a x : ℝ) : 0 ≤ splitEnvelope a x :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))) (by norm_num)

private theorem sigmoid_sq_eq (x : ℝ) :
    (sigmoid x - 1 / 2) ^ 2 = (1 - (Real.cosh (x / 2) ^ 2)⁻¹) / 4 := by
  have h := Real.cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, Real.cosh_eq] at h
  have hcosh : Real.cosh (x / 2) ^ 2 = (Real.exp x + Real.exp (-x) + 2) / 4 := by
    linarith only [h, Real.cosh_sq (x / 2)]
  rw [hcosh, sigmoid, Real.exp_neg]
  have he := Real.exp_pos x
  field_simp
  ring

private theorem sigmoid_sq_le (x : ℝ) :
    (sigmoid x - 1 / 2) ^ 2 ≤ (1 - Real.exp (-((x / 2) ^ 2))) / 4 := by
  have h := pow_le_pow_left₀ (Real.cosh_pos (x / 2)).le (Real.cosh_le_exp_half_sq _) 2
  rw [pow_two (Real.exp _), ← Real.exp_add, add_halves] at h
  rw [sigmoid_sq_eq, Real.exp_neg]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (inv_anti₀ (pow_pos (Real.cosh_pos _) _) h) _) (by norm_num)

private theorem gaussian_kernel (a : ℝ) :
    ∫ x : ℝ, Real.exp (-((a * x / 2) ^ 2)) ∂gaussianReal 0 1 =
      1 / Real.sqrt (1 + a * a / 2) := by
  let b := 1 + a * a / 2
  have hb : 0 < b := by unfold b; nlinarith [sq_nonneg a]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (-((a * x / 2) ^ 2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b / 2) * x ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    unfold b
    ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian,
    show Real.pi / (b / 2) = 2 * Real.pi / b by field_simp,
    Real.sqrt_div (by positivity)]
  change _ = 1 / Real.sqrt b
  field_simp

private theorem lintegral_splitEnvelope (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (splitEnvelope a x) ∂gaussianReal 0 1 =
      ENNReal.ofReal (splitVarianceCap a) := by
  have hi : Integrable (fun x : ℝ => Real.exp (-((a * x / 2) ^ 2))) (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hm : Integrable (splitEnvelope a) (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).sub hi).div_const 4
  rw [← ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ (splitEnvelope_nonneg a))]
  unfold splitEnvelope
  rw [integral_div, integral_sub (integrable_const _) hi, gaussian_kernel, integral_const,
    probReal_univ, one_smul, splitVarianceCap_real]

theorem splitVarianceCap_nonneg (a : ℝ) : 0 ≤ splitVarianceCap a := by
  rw [splitVarianceCap_real]
  have h : 1 ≤ Real.sqrt (1 + a * a / 2) :=
    (Real.le_sqrt zero_le_one (by nlinarith [sq_nonneg a])).mpr (by nlinarith [sq_nonneg a])
  exact div_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h (by linarith only [h]))) (by norm_num)


variable [DecidableEq H]

/-- Signed propagation error. Truncation depends only on the hyperparameters,
so it commutes with reflection of a split innovation. -/
def staticOffset (s i : H) (B : ℝ) (p : UnifiedSpace H R) : ℝ :=
  if PathSample.baseRtt (extractHyper p.1) s i ≤ B then
    (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) s i - 1 / 2) *
      PathSample.baseRtt (extractHyper p.1) s i
  else 0

theorem staticOffset_self (s : H) (B : ℝ) (p : UnifiedSpace H R) :
    staticOffset s s B p = 0 := by
  simp [staticOffset, PathSample.baseSplit]

theorem measurable_staticOffset (s i : H) (B : ℝ) :
    Measurable (staticOffset (R := R) s i B) := by
  have h : Measurable fun p : UnifiedSpace H R => PathSample.baseRtt (extractHyper p.1) s i :=
    (measurable_baseRtt_hyper s i).comp measurable_fst
  exact Measurable.ite (measurableSet_le h measurable_const)
    (((measurable_baseSplit s i).sub measurable_const).mul h) measurable_const

private theorem baseSplit_sq_le {s i : H} (hi : s ≠ i) (p : UnifiedSpace H R) :
    (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) s i - 1 / 2) ^ 2 ≤
      splitEnvelope (9 / 10) (p.2 (.pairSplitG (pairOf s i hi))) := by
  let a := PathSample.splitSpread (extractHyper p.1) s i
  let x : ℝ := p.2 (.pairSplitG (pairOf s i hi))
  have ha : a ≤ 9 / 10 := by
    unfold a PathSample.splitSpread
    rw [dite_eq_right hi]
    exact mul_le_of_le_one_right (by norm_num) (sigmoid_lt_one _).le
  have hsq : (a * x / 2) ^ 2 ≤ (9 / 10 * x / 2) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, mul_pow (9 / 10 : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (PathSample.splitSpread_pos _ _ _).le ha _) (sq_nonneg _)) (by norm_num)
  refine le_trans (b := (1 - Real.exp (-((a * x / 2) ^ 2))) / 4) ?_
    (div_le_div_of_nonneg_right (sub_le_sub_left
      (Real.exp_le_exp.mpr (neg_le_neg hsq)) _) (by norm_num))
  unfold PathSample.baseSplit
  rw [dite_eq_right hi]
  dsimp only
  split
  · exact sigmoid_sq_le (a * x)
  · have h := sigmoid_sq_le (-(a * x))
    rw [neg_div, neg_sq] at h
    exact h

omit [DecidableEq H] in
private theorem dyn_split_integral {s i : H} (hi : s ≠ i) (a : ℝ) :
    ∫⁻ ω : DynSpace H R, ENNReal.ofReal (splitEnvelope a (ω (.pairSplitG (pairOf s i hi))))
        ∂dynMeasure = ENNReal.ofReal (splitVarianceCap a) := by
  let z := pairOf s i hi
  have hlaw : Measure.map (fun ω : DynSpace H R => ω (.pairSplitG z)) dynMeasure = gaussianReal 0 1 :=
    (hasLaw_dynCoord_fp (H := H) (R := R) (.pairSplitG z)).map_eq
  rw [← lintegral_splitEnvelope, ← hlaw]
  exact (lintegral_map (f := fun x : ℝ => ENNReal.ofReal (splitEnvelope a x))
    (by unfold splitEnvelope; fun_prop)
    (measurable_pi_apply (DynCoord.pairSplitG z : DynCoord H R))).symm

/-- Full-prior truncated second moment. The bound also covers the zero
offset at the sender, independently of the RTT ceiling. -/
theorem staticOffset_sq_integral_le (s i : H) (B : ℝ) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s i B p ^ 2) ∂unifiedMeasure ≤
      ENNReal.ofReal (splitVarianceCap (9 / 10) * fpBaseRttTruncSq B) := by
  by_cases hi : s = i
  · subst i
    simp [staticOffset_self]
  let t := fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) s i
  let f := {θ | t θ ≤ B}.indicator (fun θ => ENNReal.ofReal (t θ ^ 2))
  let g := fun ω : DynSpace H R =>
    ENNReal.ofReal (splitEnvelope (9/10) (ω (.pairSplitG (pairOf s i hi))))
  have ht : Measurable t := measurable_baseRtt_hyper _ _
  have hf : Measurable f := (ht.pow_const 2).ennreal_ofReal.indicator
    (measurableSet_le ht measurable_const)
  have hg : Measurable g := by
    unfold g splitEnvelope
    fun_prop
  have hpt (p : UnifiedSpace H R) : ENNReal.ofReal (staticOffset s i B p ^ 2) ≤ f p.1 * g p.2 := by
    by_cases h : t p.1 ≤ B
    · unfold f g staticOffset
      rw [ite_eq_left h, Set.indicator_of_mem h, mul_pow, mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (baseSplit_sq_le hi p)) _
    · simp [staticOffset, show ¬ PathSample.baseRtt (extractHyper p.1) s i ≤ B from h]
  refine (lintegral_mono hpt (μ := unifiedMeasure)).trans ?_
  rw [unifiedMeasure, lintegral_prod_mul hf.aemeasurable hg.aemeasurable,
    show ∫⁻ ω, g ω ∂dynMeasure = _ from dyn_split_integral hi _, mul_comm,
    ENNReal.ofReal_mul (splitVarianceCap_nonneg _)]
  exact mul_le_mul_right (unified_baseRtt_sq_trunc_lintegral_le hi B) _


private theorem offset_redraw_neg {s i : H} (hi : s ≠ i) (B : ℝ)
    (p : UnifiedSpace H R) (x : ℝ) :
    staticOffset s i B (redrawCoordinate (.pairSplitG (pairOf s i hi)) p (-x)) =
      -staticOffset s i B (redrawCoordinate (.pairSplitG (pairOf s i hi)) p x) := by
  by_cases hb : PathSample.baseRtt (extractHyper p.1) s i ≤ B
  · simp only [staticOffset, redrawCoordinate, hb, ↓reduceIte, PathSample.baseSplit]
    simp only [hi, ↓reduceDIte, extractDyn, Function.update_self, extractDynCoord,
      id_eq, mul_neg, neg_neg]
    have h (z : ℝ) : sigmoid (-z) = 1 - sigmoid z := by linarith only [sigmoid_add_neg z]
    simp only [h]
    split <;> ring
  · simp [staticOffset, redrawCoordinate, hb]

private theorem offset_redraw_other {s i j : H} (hi : s ≠ i) (hj : s ≠ j) (hij : i ≠ j)
    (B : ℝ) (p : UnifiedSpace H R) (x : ℝ) :
    staticOffset s j B (redrawCoordinate (.pairSplitG (pairOf s i hi)) p x) =
      staticOffset s j B p := by
  have hne : (DynCoord.pairSplitG (pairOf s j hj) : DynCoord H R) ≠ .pairSplitG (pairOf s i hi) := by
    intro he
    have he' := congrArg Subtype.val (DynCoord.pairSplitG.inj he)
    rcases Sym2.eq_iff.mp he' with h | h
    · exact hij h.2.symm
    · exact hi h.1
  simp only [staticOffset, redrawCoordinate, PathSample.baseSplit, hj, ↓reduceDIte,
    extractDyn, Function.update_of_ne hne]

/-- Distinct remote links can have correlated RTTs. Flipping just one split
preserves their joint law, including both RTT truncations. -/
private theorem staticOffset_reflect {s i j : H} (hi : s ≠ i) (hj : s ≠ j) (hij : i ≠ j)
    (B : ℝ) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((staticOffset s i B p - staticOffset s j B p)^2)
        ∂unifiedMeasure) =
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((staticOffset s i B p + staticOffset s j B p)^2)
        ∂unifiedMeasure := by
  let c : DynCoord H R := .pairSplitG (pairOf s i hi)
  have h₁ := measurable_staticOffset (R := R) s i B
  have h₂ := measurable_staticOffset (R := R) s j B
  let f := fun q : UnifiedSpace H R => ENNReal.ofReal ((staticOffset s i B q - staticOffset s j B q)^2)
  let g := fun q : UnifiedSpace H R => ENNReal.ofReal ((staticOffset s i B q + staticOffset s j B q)^2)
  have hd : Measurable f := ((h₁.sub h₂).pow_const 2).ennreal_ofReal
  have ha : Measurable g := ((h₁.add h₂).pow_const 2).ennreal_ofReal
  change (∫⁻ p, f p ∂unifiedMeasure) = ∫⁻ p, g p ∂unifiedMeasure
  rw [← lintegral_avg c hd, ← lintegral_avg c ha]
  refine lintegral_congr fun p => ?_
  change (∫⁻ x : ℝ, f (redrawCoordinate c p x) ∂gaussianReal 0 1) =
    ∫⁻ x : ℝ, g (redrawCoordinate c p x) ∂gaussianReal 0 1
  have hm : Measurable (fun x : ℝ => f (redrawCoordinate c p x)) := by
    have hu : Measurable (fun x : c.Val => Function.update p.2 c x) := by
      refine measurable_pi_iff.mpr fun k => ?_
      by_cases h : k = c
      · subst k
        simp only [Function.update_self]
        exact measurable_id
      · simp only [Function.update_of_ne h]
        exact measurable_const
    exact hd.comp (measurable_const.prodMk hu)
  have hmap := lintegral_map (μ := gaussianReal 0 1) hm measurable_neg
  rw [gaussianReal_map_neg, neg_zero] at hmap
  rw [hmap]
  refine lintegral_congr fun x => ?_
  unfold f g c
  rw [offset_redraw_neg, offset_redraw_other hi hj hij, offset_redraw_other hi hj hij]
  congr 1
  ring

theorem staticOffset_pair_integral_eq {s i j : H} (hi : s ≠ i) (hj : s ≠ j) (hij : i ≠ j)
    (B : ℝ) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((staticOffset s i B p - staticOffset s j B p)^2)
      ∂unifiedMeasure) =
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s i B p ^ 2) ∂unifiedMeasure) +
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (staticOffset s j B p ^ 2) ∂unifiedMeasure := by
  have h₁ := measurable_staticOffset (R := R) s i B
  have h₂ := measurable_staticOffset (R := R) s j B
  apply (ENNReal.mul_right_inj two_ne_zero (by simp)).mp
  rw [two_mul]
  conv_lhs => rhs; rw [staticOffset_reflect hi hj hij B]
  have h₁' := (h₁.pow_const 2).ennreal_ofReal
  have h₂' := (h₂.pow_const 2).ennreal_ofReal
  have hd : Measurable (fun p : UnifiedSpace H R =>
      ENNReal.ofReal ((staticOffset s i B p - staticOffset s j B p)^2)) :=
    ((h₁.sub h₂).pow_const 2).ennreal_ofReal
  have hm : Measurable (fun p : UnifiedSpace H R =>
      ENNReal.ofReal (staticOffset s i B p ^ 2) + ENNReal.ofReal (staticOffset s j B p ^ 2)) :=
    h₁'.add h₂'
  rw [← lintegral_add_left hd, ← lintegral_add_left h₁', ← lintegral_const_mul _ hm]
  refine lintegral_congr fun p => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring


theorem staticOffset_pair_integral_le (s i j : H) (B : ℝ) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((staticOffset s i B p - staticOffset s j B p)^2)
      ∂unifiedMeasure) ≤
    (staticPairUnits s i j : ℝ≥0∞) * ENNReal.ofReal (splitVarianceCap (9/10) * fpBaseRttTruncSq B) := by
  by_cases hij : i = j
  · subst j
    simp
  by_cases hi : s = i
  · subst i
    simpa [staticPairUnits, hij, Ne.symm hij, staticOffset_self] using
      (staticOffset_sq_integral_le (R := R) s j B)
  by_cases hj : s = j
  · subst j
    simpa [staticPairUnits, hij, staticOffset_self] using (staticOffset_sq_integral_le (R := R) s i B)
  rw [staticOffset_pair_integral_eq hi hj hij]
  simpa [staticPairUnits, hij, Ne.symm hi, Ne.symm hj, two_mul] using
    add_le_add (staticOffset_sq_integral_le (R := R) s i B) (staticOffset_sq_integral_le s j B)

def speakerPairs (R : ℕ) := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)

private theorem staticSyncFactor_as_sum (s : H) (h : Fin R → H) :
    ENNReal.ofReal (staticSyncFactor s h) =
      ((R : ℝ≥0∞)^2)⁻¹ * ∑ q ∈ speakerPairs R, (staticPairUnits s (h q.1) (h q.2) : ℝ≥0∞) := by
  let f := fun q : Fin R × Fin R => staticPairUnits s (h q.1) (h q.2)
  have he : (staticSyncFactor s h : ℝ) =
      ((∑ q ∈ speakerPairs R, f q : ℕ) : ℝ) / (↑(max 1 (R * R)) : ℝ) := by
    unfold staticSyncFactor speakerPairs
    simp only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange,
      Finset.sum_filter, Fintype.sum_prod_type, f]
    rfl
  rw [he, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, Nat.cast_sum]
  by_cases hR : R = 0
  · subst R
    simp [speakerPairs]
  · have hpos : 1 ≤ R * R := Nat.mul_pos (Nat.pos_of_ne_zero hR) (Nat.pos_of_ne_zero hR)
    rw [max_eq_right hpos, Nat.cast_mul, ← pow_two, div_eq_mul_inv, mul_comm]

/-- Remove the playback indicators before taking expectations. -/
def staticSyncEnvelope (dep : Deployment H R) (B : ℝ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ((R : ℝ≥0∞)^2)⁻¹ * ∑ q ∈ speakerPairs R, ENNReal.ofReal
    ((staticOffset dep.sender (dep.host q.1) B p - staticOffset dep.sender (dep.host q.2) B p)^2)

theorem measurable_staticSyncEnvelope (dep : Deployment H R) (B : ℝ) :
    Measurable (staticSyncEnvelope dep B) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun q _ => ?_)
  exact (((measurable_staticOffset _ _ _).sub
    (measurable_staticOffset _ _ _)).pow_const 2).ennreal_ofReal

theorem staticSyncEnvelope_integral_le (dep : Deployment H R) (B : ℝ) :
    ∫⁻ p, staticSyncEnvelope dep B p ∂unifiedMeasure ≤
      ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
        ENNReal.ofReal (splitVarianceCap (9/10) * fpBaseRttTruncSq B) := by
  let d := fun i => staticOffset (R := R) dep.sender (dep.host i) B
  let f := fun (q : Fin R × Fin R) (p : UnifiedSpace H R) =>
    ENNReal.ofReal ((d q.1 p - d q.2 p)^2)
  have hm (q) (_ : q ∈ speakerPairs R) : Measurable (f q) :=
    (((measurable_staticOffset _ _ _).sub (measurable_staticOffset _ _ _)).pow_const 2).ennreal_ofReal
  unfold staticSyncEnvelope
  rw [lintegral_const_mul _ (Finset.measurable_sum _ hm), lintegral_finsetSum _ hm,
    staticSyncFactor_as_sum, mul_assoc, Finset.sum_mul]
  exact mul_le_mul_right (Finset.sum_le_sum fun q _ =>
    staticOffset_pair_integral_le _ _ _ _) _

end Unisono.Solutions.Tight
