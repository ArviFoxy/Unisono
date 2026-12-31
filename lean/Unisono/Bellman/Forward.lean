-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
import Unisono.Solutions.Adaptive.UnifiedTightRisk
import Unisono.Solutions.Adaptive.UnifiedDeviceLaws
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Forward propagation in the arrival floor and receipt deadline

Reflect the split innovation at fixed RTT. The sum of the two clipped
forward delays dominates the clipped RTT. At least one reflected path
has a forward delay above d whenever the RTT exceeds 2d. These are
statements about the whole law before a policy selects its crossings.
For an upper bound on late audio, integrate the Gaussian split to
limit how often a long round trip also means a long forward delay.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Processes (pairOf)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ}

/-- The two numerical branches use the same outer tail inequality.
Only the inner branch may use the polynomial improvement. -/
theorem endpointTailLower_bounds (x : ℝ) (pairs : ℕ) :
    endpointTailLower Real.pi x pairs ∈
      Set.Icc 0 ((gaussianReal 0 1).real (Set.Ioi x)) := by
  have ht : 1 - centralCdfUpper Real.pi x pairs ≤ (gaussianReal 0 1).real (Set.Ioi x) := by
    refine (sub_le_sub_left (centralCdfUpper_bounds x pairs).1 _).trans_eq ?_
    rw [standardNormalMass, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  unfold endpointTailLower
  dsimp only
  split
  next h =>
    have hx : AlgScalar.le (s0 : ℝ) x = true := (Bool.and_eq_true _ _ |>.mp h).1
    have hq := (sub_le_sub_left (centralCdfUpper_bounds x pairs).2 1).trans ht
    rw [normalCdfUpper, ite_eq_left hx] at hq
    change 1 - (1 - gaussianRatio Real.pi (sQ 4 1) x) ≤ _ at hq
    rw [sub_sub_cancel, show (sQ 4 1 : ℝ) = TraceObjectives.square (sAdd s1 s1) by
      change ((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = (1 + 1) * (1 + 1)
      norm_num] at hq
    refine ⟨?_, hq⟩
    have hx' : 0 ≤ x := of_decide_eq_true hx
    change 0 ≤ Real.sqrt _ * Real.exp _ / (x + Real.sqrt _)
    positivity
  exact ⟨le_max_left .., max_le measureReal_nonneg ht⟩

section Folded

local notation "γ" => gaussianReal 0 1

private def decay (a x : ℝ) : ℝ := Real.exp (-a * |x|)

private theorem decay_integrable {a : ℝ} (ha : 0 ≤ a) : Integrable (decay a) γ := by
  refine (integrable_const (1 : ℝ)).mono' (by unfold decay; fun_prop) (ae_of_all _ fun x => ?_)
  rw [decay, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (abs_nonneg _)

/-- Fold the two halves by reflection and tilt the positive half. -/
private theorem decay_mean {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, decay a x ∂γ) = 2 * Real.exp (a^2 / 2) * standardNormalMass (-a) := by
  let f := fun x : ℝ => ENNReal.ofReal (Real.exp (-a*x)) * (Set.Ioi (0:ℝ)).indicator 1 x
  have hf : Measurable f :=
    Measurable.mul (by fun_prop) (measurable_one.indicator measurableSet_Ioi)
  have ht := normal_tail_moment (HasLaw.id (μ := γ)) (-a) 0
  rw [neg_sq, sub_zero] at ht
  have he : (∫⁻ x, f x ∂γ) = ENNReal.ofReal (Real.exp (a^2 / 2) * standardNormalMass (-a)) := ht
  have hr := lintegral_map (μ := γ) hf measurable_neg
  rw [gaussianReal_map_neg, neg_zero] at hr
  have hi : (∫⁻ x, ENNReal.ofReal (decay a x) ∂γ) = ∫⁻ x, f x + f (-x) ∂γ := by
    have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
    have hz : ∀ᵐ x ∂γ, x ≠ 0 := by rw [ae_iff]; simp
    refine lintegral_congr_ae ?_
    filter_upwards [hz] with x hx
    rcases hx.lt_or_gt with h|h
    · simp [f, decay, abs_of_neg h, h.not_gt, h]
    · simp [f, decay, abs_of_pos h, h.not_gt, h]
  have hp := mul_nonneg (Real.exp_pos (a^2 / 2)).le (standardNormalMass_nonneg (-a))
  rw [lintegral_add_left hf, ← hr, he, ← ENNReal.ofReal_add hp hp,
    ← ofReal_integral_eq_lintegral_ofReal (decay_integrable ha)
      (ae_of_all _ fun x => (Real.exp_pos _).le)] at hi
  rw [mul_assoc, two_mul]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)
    (add_nonneg hp hp)).mp hi

private theorem cancel_tilt (x c : ℝ) :
    2 * Real.exp (x^2 / 2) * (Real.sqrt (2 / Real.pi) * Real.exp (-(x^2 / 2)) /
      (x + Real.sqrt (x^2 + c))) = 2 * Real.sqrt (2 / Real.pi) / (x + Real.sqrt (x^2 + c)) := by
  rw [Real.exp_neg, ← mul_div_assoc, mul_mul_mul_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

/-- Both sides of the folded transform, for any CDF precision. -/
theorem foldedLaplace_bounds {x : ℝ} (hx : 0 ≤ x) (pairs : ℕ) :
    let b := foldedLaplace Real.pi x pairs
    0 ≤ b.1 ∧ (∫ t, Real.exp (-x * |t|) ∂γ) ∈ Set.Icc b.1 b.2 := by
  change 0 ≤ _ ∧ (∫ t, decay x t ∂γ) ∈ _
  rw [decay_mean hx]
  have hneg : standardNormalMass (-x) = 1 - standardNormalMass x := by
    unfold standardNormalMass
    rw [← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
    exact congrArg ENNReal.toReal (by rw [gaussianReal_Iic_eq_Ioi_neg, neg_neg])
  have hp : 0 ≤ 2 * Real.exp (x^2 / 2) := by positivity
  unfold foldedLaplace
  dsimp only
  split
  · change 0 ≤ (1+1) * Real.exp (x*x / (1+1)) * max 0 (1 - centralCdfUpper Real.pi x pairs) ∧
      _ ∈ Set.Icc ((1+1) * Real.exp (x*x / (1+1)) * max 0 (1 - centralCdfUpper Real.pi x pairs))
        ((1+1) * Real.exp (x*x / (1+1)) * centralCdfUpper Real.pi (-x) pairs)
    rw [one_add_one_eq_two, ← pow_two]
    refine ⟨mul_nonneg hp (le_max_left ..), mul_le_mul_of_nonneg_left (max_le
      (standardNormalMass_nonneg _) ?_) hp, mul_le_mul_of_nonneg_left
      (centralCdfUpper_bounds (-x) pairs).1 hp⟩
    rw [hneg]
    exact sub_le_sub_left (centralCdfUpper_bounds x pairs).1 _
  next h =>
    have hpos : 0 < x := hx.lt_of_ne (by
      rintro rfl
      exact h (decide_eq_true (show (0:ℝ)*0 ≤ 1+1 by norm_num)))
    have hl := sub_le_sub_left (standardNormalMass_le_komatsu x) 1
    rw [← hneg, komatsuCdfHi, ite_eq_left hx, sub_sub_cancel] at hl
    have hu := standardNormalMass_le_komatsu (-x)
    rw [komatsuCdfHi, ite_eq_right (not_le.mpr (neg_neg_of_pos hpos)), neg_neg, komatsuTail,
      ite_eq_left hx] at hu
    have h₁ := mul_le_mul_of_nonneg_left hl hp
    have h₂ := mul_le_mul_of_nonneg_left hu hp
    rw [cancel_tilt] at h₁ h₂
    change 0 ≤ (1+1)*Real.sqrt ((1+1)/Real.pi) / (x + Real.sqrt (x*x+(1+1)*(1+1))) ∧
      _ ∈ Set.Icc ((1+1)*Real.sqrt ((1+1)/Real.pi) / (x + Real.sqrt (x*x+(1+1)*(1+1))))
        ((1+1)*Real.sqrt ((1+1)/Real.pi) / (x + Real.sqrt (x*x+(1+1))))
    norm_num only [one_add_one_eq_two, ← pow_two, show (2:ℝ)^2 = 4 by norm_num]
    exact ⟨by positivity, h₁, h₂⟩

private theorem share_square {a : ℝ} (ha : 0 ≤ a) (k x : ℝ) :
    2*k * decay (a/2) x ≤ smallerShare a x + k^2 * (1 + decay a x) := by
  have hs : (1 + decay a x) * smallerShare a x = decay a x := by
    rw [smallerShare, sigmoid, neg_neg, abs_mul, abs_of_nonneg ha,
      decay, neg_mul, Real.exp_neg]
    have he := Real.exp_pos (a * |x|)
    field_simp
    exact add_comm _ _
  have hq : decay (a/2) x ^ 2 = decay a x := by
    rw [decay, pow_two, ← Real.exp_add, decay]
    congr 1
    ring
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 + decay a x from add_pos zero_lt_one (Real.exp_pos _))
  rw [mul_add, hs]
  linarith only [sq_nonneg (decay (a/2) x - k * (1 + decay a x)), hq]

/-- Complete a square with a constant chosen from the two moment bounds.
No independence between the RTT and the directional spread is required. -/
private theorem share_mean_lower {a : ℝ} (ha : 0 ≤ a) (pairs : ℕ) :
    let l := (foldedLaplace Real.pi (a/2) pairs).1
    let u := (foldedLaplace Real.pi a pairs).2
    l*l / (1+u) ≤ ∫ x, smallerShare a x ∂γ := by
  intro l u
  have ha' : 0 ≤ a / 2 := div_nonneg ha zero_le_two
  have hb := foldedLaplace_bounds ha' pairs
  have hu : (∫ x, decay a x ∂γ) ≤ u := (foldedLaplace_bounds ha pairs).2.2
  have hp : 0 < 1 + u := add_pos_of_pos_of_nonneg zero_lt_one
    (le_trans (integral_nonneg fun _ => (Real.exp_pos _).le) hu)
  let k := l / (1+u)
  have hk : 0 ≤ k := div_nonneg hb.1 hp.le
  have hi := decay_integrable ha
  have hj := integrable_smallerShare a
  have hc : Integrable (fun x => 1 + decay a x) γ := (integrable_const _).add hi
  have h := integral_mono ((decay_integrable ha').const_mul (2*k))
    (hj.add (hc.const_mul (k^2))) (share_square ha k)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hj (hc.const_mul _), integral_const_mul,
    integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul] at h
  have ht := ((mul_le_mul_of_nonneg_left hb.2.1 (mul_nonneg zero_le_two hk)).trans h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (sq_nonneg k)))
  have he : l*l / (1+u) = 2*k*l - k^2*(1+u) := by
    dsimp only [k]
    field_simp
    ring
  rw [he]
  exact sub_le_iff_le_add.mpr ht

theorem splitShareLower_le {a : ℝ} (ha : 0 ≤ a) (pairs : ℕ) :
    ENNReal.ofReal (splitShareLower Real.pi a pairs) ≤
      ∫⁻ x, ENNReal.ofReal (smallerShare a x) ∂γ := by
  let l := (foldedLaplace Real.pi (a / (1+1)) pairs).1
  let u := (foldedLaplace Real.pi a pairs).2
  change ENNReal.ofReal (max (max 0 (1/(1+1) - Real.sqrt (splitMomentCap a)))
    (l*l / (1+u))) ≤ _
  dsimp only [l]
  rw [one_add_one_eq_two, ENNReal.ofReal_max]
  refine max_le (smallerShare_mean a) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_smallerShare a)
    (ae_of_all _ fun x => (sigmoid_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (share_mean_lower ha pairs)

end Folded

section Order

local notation "γ" => gaussianReal 0 1

private def win (z a x y : ℝ) : ℝ≥0∞ := if z < x ∧ y < a * x then 1 else 0

/-- Every new strip purchases probability only above its own endpoint
threshold. The remaining coordinate is independent of that endpoint. -/
private theorem strips_lower (z : ℝ) {a : ℝ} (ha : 0 < a) (pairs n : ℕ) :
    let q := orderStrips Real.pi z a pairs n
    ENNReal.ofReal q.2 ≤
      ∫⁻ x, min (ENNReal.ofReal q.1) (∫⁻ y, win z a x y ∂γ) ∂γ := by
  induction n with
  | zero =>
    change ENNReal.ofReal 0 ≤ _
    rw [ENNReal.ofReal_zero]
    exact zero_le
  | succ n ih =>
    let t := z + (n : ℝ) / Real.sqrt (pairs+1 : ℕ)
    let u := endpointTailLower Real.pi (-(a*t)) pairs
    let v := (orderStrips Real.pi z a pairs n).1
    let s := (orderStrips Real.pi z a pairs n).2
    let d := max v u - v
    have hd : 0 ≤ d := sub_nonneg.mpr (le_max_left ..)
    have ht : z ≤ t := le_add_of_nonneg_right (by positivity)
    change ENNReal.ofReal (s + d * endpointTailLower Real.pi t pairs) ≤
      ∫⁻ x, min (ENNReal.ofReal (max v u)) (∫⁻ y, win z a x y ∂γ) ∂γ
    have hmass : ENNReal.ofReal (endpointTailLower Real.pi t pairs) ≤ γ (Set.Ioi t) :=
      (ENNReal.ofReal_le_ofReal (endpointTailLower_bounds t pairs).2).trans_eq ofReal_measureReal
    refine ENNReal.ofReal_add_le.trans ?_
    rw [ENNReal.ofReal_mul hd]
    refine (add_le_add ih (mul_le_mul_right hmass _)).trans ?_
    have hm : Measurable ((Set.Ioi t).indicator (fun _ => ENNReal.ofReal d)) :=
      measurable_const.indicator measurableSet_Ioi
    rw [← setLIntegral_const,← lintegral_indicator measurableSet_Ioi,← lintegral_add_right _ hm]
    refine lintegral_mono fun x => ?_
    have h := min_le_min (ENNReal.ofReal_le_ofReal (le_max_left v u))
      (le_refl (∫⁻ y, win z a x y ∂γ))
    by_cases hx : x ∈ Set.Ioi t
    · rw [Set.indicator_of_mem hx]
      by_cases hu : u ≤ v
      · rw [show d = 0 by simp [d,hu],ENNReal.ofReal_zero,add_zero]
        exact h
      have hi : ENNReal.ofReal u ≤ γ (Set.Iic (a*t)) := by
        rw [gaussianReal_Iic_eq_Ioi_neg]
        exact (ENNReal.ofReal_le_ofReal (endpointTailLower_bounds _ pairs).2).trans_eq
          ofReal_measureReal
      have hv : 0 ≤ v := by
        unfold v
        cases n with
        | zero => exact le_rfl
        | succ n =>
          rw [orderStrips]
          exact (endpointTailLower_bounds _ _).1.trans (le_max_right ..)
      have he : ENNReal.ofReal v + ENNReal.ofReal d = ENNReal.ofReal (max v u) := by
        rw [← ENNReal.ofReal_add hv hd,show v + d = max v u from add_sub_cancel ..]
      refine (add_le_add (min_le_left ..) le_rfl).trans (he.le.trans (le_min le_rfl ?_))
      rw [max_eq_right (le_of_not_ge hu)]
      refine hi.trans ?_
      rw [← lintegral_indicator_one measurableSet_Iic]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Set.Iic (a*t)
      · rw [Set.indicator_of_mem hy,win,ite_eq_left ⟨ht.trans_lt hx,
          lt_of_le_of_lt hy (mul_lt_mul_of_pos_left hx ha)⟩]
        exact le_rfl
      rw [Set.indicator_of_notMem hy]
      exact zero_le
    rw [Set.indicator_of_notMem hx,add_zero]
    exact h

private theorem win_measurable (z a : ℝ) : Measurable (fun p : ℝ × ℝ => win z a p.1 p.2) :=
  Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst)))
    measurable_const measurable_const

private theorem strips_ordered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hx : HasLaw X γ P) (hy : HasLaw Y γ P)
    (hxy : IndepFun X Y P) {a : ℝ} (ha : 0 < a) (z : ℝ) (pairs : ℕ) :
    ENNReal.ofReal (orderStrips Real.pi z a pairs (pairs+1)).2 ≤
      ∫⁻ ω, win z a (X ω) (Y ω) ∂P := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mp hxy
  rw [hx.map_eq,hy.map_eq] at h
  have hm := win_measurable z a
  rw [← lintegral_map' hm.aemeasurable (hx.aemeasurable.prodMk hy.aemeasurable),h,
    lintegral_prod _ hm.aemeasurable]
  exact (strips_lower z ha pairs (pairs+1)).trans (lintegral_mono fun _ => min_le_right ..)

private theorem rotate_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hx : HasLaw X γ P) (hy : HasLaw Y γ P)
    (hxy : IndepFun X Y P) {a b : ℝ} (hab : a^2 + b^2 = 1) :
    HasLaw (fun ω => a * X ω + b * Y ω) γ P := by
  have h := hasLaw_gaussian_add_indep (hasLaw_gaussian_const_mul hx a)
    (hasLaw_gaussian_const_mul hy b)
    (hxy.comp (measurable_const_mul _) (measurable_const_mul _))
  convert h using 2
  ext
  simp only [NNReal.coe_one,NNReal.coe_add,NNReal.coe_mk,mul_one]
  exact hab.symm

/-- Resolve the standardized log RTT of one endpoint along the
midpoint and contrast axes, retaining an independent unit normal. -/
private theorem rotate_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hx : HasLaw X γ P) (hy : HasLaw Y γ P)
    (hxy : IndepFun X Y P) (a b : ℝ) :
    IndepFun (fun ω => a * X ω + b * Y ω) (fun ω => b * X ω + -a * Y ω) P := by
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h := hxy.hasGaussianLaw hx.hasGaussianLaw hy.hasGaussianLaw
  have hj : HasGaussianLaw (fun ω =>
      ((a • X + b • Y) ω, (b • X + (-a) • Y) ω)) P :=
    h.map ((a • x + b • y).prod (b • x + (-a) • y))
  have mx := hx.hasGaussianLaw.memLp_two
  have my := hy.hasGaussianLaw.memLp_two
  apply hj.indepFun_of_covariance_eq_zero
  rw [covariance_add_left (mx.const_smul _) (my.const_smul _)
    ((mx.const_smul _).add (my.const_smul _)),covariance_smul_left,covariance_smul_left,
    covariance_add_right mx (mx.const_smul _) (my.const_smul _),
    covariance_add_right my (mx.const_smul _) (my.const_smul _),
    covariance_smul_right,covariance_smul_right,covariance_smul_right,covariance_smul_right,
    covariance_self hx.aemeasurable,covariance_self hy.aemeasurable,
    hxy.covariance_eq_zero mx my,hxy.symm.covariance_eq_zero my mx,
    ← variance_id_map hx.aemeasurable,← variance_id_map hy.aemeasurable,hx.map_eq,hy.map_eq]
  ring

private theorem win_order {a b x y : ℝ} (ha : 0 < a) (hab : a^2+b^2 = 1)
    (hy : b * x + -a * y < b/a * (a*x + b*y)) : 0 < y := by
  rw [div_mul_eq_mul_div,lt_div_iff₀ ha] at hy
  linarith only [hy,congrArg (· * y) hab]

end Order

variable [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]

private def longEndpoint (b w x : ℝ) : ℝ≥0∞ :=
  if Real.log (inverseRttMedian * b) < w + pop.rtt.slope * pop.privateNetwork * x then 1 else 0

private def winner (b : ℝ) (z : {q : Sym2 H // ¬ q.IsDiag}) (i j : H) (θ : HyperSpace H R) :=
  if θ (.xiHostNet j) < θ (.xiHostNet i) then
    longEndpoint b (sharedRttLog z θ) (θ (.xiHostNet i)) else 0

omit [DecidableEq H] support in
private theorem winner_measurable (b : ℝ) (z : {q : Sym2 H // ¬ q.IsDiag}) (i j : H) :
    Measurable (winner (R := R) b z i j) := by
  have hw : Measurable (sharedRttLog (R := R) z) := by unfold sharedRttLog; fun_prop
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))
    (Measurable.ite (measurableSet_lt measurable_const
      (hw.add (measurable_const.mul (measurable_pi_apply _)))) measurable_const measurable_const)
    measurable_const

omit [DecidableEq H] in
private theorem winner_lower {i j : H} (hi : i ≠ j) (z : {q : Sym2 H // ¬ q.IsDiag})
    (ha : 0 < (rttPrivateLoad : ℝ)) (b : ℝ) (pairs : ℕ) :
    ENNReal.ofReal (orderStrips Real.pi (rttZ b) orderSlope pairs (pairs+1)).2 ≤
      ∫⁻ θ : HyperSpace H R, winner b z i j θ ∂hyperMeasure := by
  let σ := Real.sqrt (rttLogVariance : ℝ)
  let m := Real.sqrt (rttMidVar : ℝ)
  let d := (rttPrivateLoad : ℝ) / Real.sqrt 2
  let a := m / σ
  let e := d / σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr rttLogVariance_pos
  have hm : 0 < m := Real.sqrt_pos.mpr rttMidVar_pos
  have h2 : 0 < Real.sqrt 2 := by positivity
  have he : 0 < e := div_pos (div_pos ha h2) hσ
  have hp : 0 < a := div_pos hm hσ
  have hu : a^2 + e^2 = 1 := by
    dsimp only [a,e,m,σ,d]
    rw [div_pow,div_pow,div_pow,← add_div,Real.sq_sqrt rttMidVar_pos.le,
      Real.sq_sqrt rttLogVariance_pos.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      div_eq_iff rttLogVariance_pos.ne',one_mul]
    rw [← midpointRttLogVariance_real]
    change (rttLogVariance : ℝ) - rttPrivateLoad * rttPrivateLoad / ((2:ℤ) / ((1:ℕ) : ℝ)) +
        rttPrivateLoad ^ 2 / 2 = _
    norm_num
    ring
  have hs : (orderSlope : ℝ) = e / a := by
    change (rttPrivateLoad : ℝ) / Real.sqrt ((1+1) * midpointRttLogVariance) = _
    rw [midpointRttLogVariance_real,one_add_one_eq_two,Real.sqrt_mul (by norm_num)]
    change (rttPrivateLoad : ℝ) / (Real.sqrt 2 * m) = (rttPrivateLoad / Real.sqrt 2 / σ) / (m / σ)
    field_simp
  let M := fun θ : HyperSpace H R =>
    rttMid (sharedRttLog z θ) (θ (.xiHostNet i)) (θ (.xiHostNet j))
  let D := fun θ : HyperSpace H R => rttContrast (θ (.xiHostNet i)) (θ (.xiHostNet j))
  let X := fun θ => m⁻¹ * M θ
  obtain ⟨hx,hy,hxy⟩ := rtt_mid_contrast_laws (R := R) hi z
  have hi' : IndepFun X D hyperMeasure := hxy.comp (measurable_const_mul _) measurable_id
  have hu' : e^2 + (-a)^2 = 1 := by rw [neg_sq,add_comm,hu]
  rw [hs]
  refine (strips_ordered (rotate_law hx hy hi' hu) (rotate_law hx hy hi' hu')
    (rotate_indep hx hy hi' a e) (div_pos he hp) (rttZ b) pairs).trans ?_
  refine lintegral_mono fun θ => ?_
  change win (rttZ b) (e / a) (a * X θ + e * D θ) (e * X θ + -a * D θ) ≤ _
  unfold win
  split
  · next h =>
    have hd := win_order hp hu h.2
    have hgt : θ (.xiHostNet j) < θ (.xiHostNet i) :=
      sub_pos.mp (pos_of_mul_pos_right hd (inv_pos.mpr h2).le)
    rw [winner,ite_eq_left hgt,longEndpoint]
    refine le_of_eq (ite_eq_left ?_).symm
    have heq : a * X θ + e * D θ =
        (sharedRttLog z θ + pop.rtt.slope * pop.privateNetwork * θ (.xiHostNet i)) / σ := by
      dsimp only [a,X,e,M,D,d,rttMid,rttContrast]
      rw [rttPrivateLoad_eq]
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring
    exact (div_lt_div_iff_of_pos_right hσ).mp (h.1.trans_eq heq)
  exact zero_le

omit [DecidableEq H] in
private theorem endpoint_mass {i j : H} (hi : i ≠ j) (b : ℝ) (pairs : ℕ) :
    ENNReal.ofReal (endpointTailLower Real.pi (rttZ b) pairs) ≤
      ∫⁻ θ : HyperSpace H R, longEndpoint b (sharedRttLog (pairOf i j hi) θ)
        (θ (.xiHostNet i)) ∂hyperMeasure := by
  refine (ENNReal.ofReal_le_ofReal (endpointTailLower_bounds _ _).2).trans_eq ?_
  have hs := Real.sqrt_pos.mpr (rttLogVariance_pos (pop := pop))
  have hz := hasLaw_rttEndpoint (R := R) (z := pairOf i j hi) i
  have hm : Measurable ((Set.Ioi (rttZ b)).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Ioi
  rw [ofReal_measureReal, ← lintegral_indicator_one measurableSet_Ioi,
    ← hz.map_eq, lintegral_map' hm.aemeasurable hz.aemeasurable]
  refine lintegral_congr fun θ => ?_
  rw [show rttZ b = Real.log (inverseRttMedian * b) / Real.sqrt rttLogVariance from rfl]
  simp only [Set.indicator, Set.mem_Ioi, Pi.one_apply, div_lt_div_iff_of_pos_right hs, longEndpoint]

/-- Both signs of the private loading allow a lower tail probability
estimate. For a negative loading both endpoints must clear the cutoff. -/
theorem longRttMass_le {i j : H} (hi : i ≠ j) {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    ENNReal.ofReal (longRttMass Real.pi b pairs) ≤
      ∫⁻ θ : HyperSpace H R, (if b < PathSample.baseRtt (extractHyper θ) i j
        then (1 : ℝ≥0∞) else 0) ∂hyperMeasure := by
  let z := pairOf i j hi
  let a := pop.rtt.slope * pop.privateNetwork
  have gt (θ : HyperSpace H R) (h : Real.log (inverseRttMedian * b) <
      sharedRttLog z θ + a * max (θ (.xiHostNet i)) (θ (.xiHostNet j))) :
      b < PathSample.baseRtt (extractHyper θ) i j := by
    have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
    rw [show inverseRttMedian * b = b / pop.rtt.median from
      show 1 / pop.rtt.median * b = _ by ring] at h
    rw [baseRtt_private hi, mul_comm, ← div_lt_iff₀ hp]
    exact (Real.log_lt_iff_lt_exp (div_pos hb hp)).mp h
  have hm := endpoint_mass (R := R) hi b pairs
  have one (ha : 0 ≤ a) :
      ENNReal.ofReal (endpointTailLower Real.pi (rttZ b) pairs) ≤
      ∫⁻ θ : HyperSpace H R, (if b < PathSample.baseRtt (extractHyper θ) i j
        then (1 : ℝ≥0∞) else 0) ∂hyperMeasure := by
    refine hm.trans (lintegral_mono fun θ => ?_)
    unfold longEndpoint
    split
    next h =>
      rw [ite_eq_left (gt θ (h.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_max_left ..) ha))))]
    exact zero_le
  unfold longRttMass
  dsimp only
  split
  · next ha =>
    have ha' : 0 < a := of_decide_eq_true ha
    change ENNReal.ofReal (max _ (_ + _ : ℝ)) ≤ _
    rw [ENNReal.ofReal_max]
    refine max_le (one ha'.le) (ENNReal.ofReal_add_le.trans ?_)
    refine (add_le_add (winner_lower (R := R) hi z ha' b pairs)
      (winner_lower (R := R) hi.symm z ha' b pairs)).trans ?_
    rw [← lintegral_add_left (winner_measurable (R := R) b z i j)]
    refine lintegral_mono fun θ => ?_
    rcases lt_trichotomy (θ (.xiHostNet i)) (θ (.xiHostNet j)) with h|h|h
    · rw [winner,winner,ite_eq_right h.not_gt,ite_eq_left h,zero_add,longEndpoint]
      split
      · next hl => rw [ite_eq_left (gt θ (by rw [max_eq_right h.le]; exact hl))]
      exact zero_le
    · simp [winner,h]
    rw [winner,winner,ite_eq_left h,ite_eq_right h.not_gt,add_zero,longEndpoint]
    split
    · next hl => rw [ite_eq_left (gt θ (by rw [max_eq_left h.le]; exact hl))]
    exact zero_le
  split
  · next ha => exact one (of_decide_eq_true ha)
  have hf : Measurable fun p : ℝ × ℝ => longEndpoint b p.1 p.2 :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_fst.add
      (measurable_const.mul measurable_snd))) measurable_const measurable_const
  have h1 (w x) : longEndpoint b w x ≤ 1 := by unfold longEndpoint; split <;> simp
  have hboth := rtt_both_lower hi z (longEndpoint b) hf h1 (endpointTailLower_bounds _ _).1 hm
    (d := 0) (by rw [ENNReal.ofReal_zero]; exact zero_le)
  rw [add_zero] at hboth
  refine hboth.trans (lintegral_mono fun θ => ?_)
  unfold longEndpoint
  split
  next h =>
    split
    next h' =>
      have hmax : Real.log (inverseRttMedian * b) < sharedRttLog z θ +
          a * max (θ (.xiHostNet i)) (θ (.xiHostNet j)) := by
        rcases le_total (θ (.xiHostNet i)) (θ (.xiHostNet j)) with k|k
        · rw [max_eq_right k]; exact h'
        rw [max_eq_left k]; exact h
      rw [ite_eq_left (gt θ hmax), one_mul]
    rw [mul_zero]; exact zero_le
  rw [zero_mul]; exact zero_le

private theorem clippedRtt_lower {i j : H} (hi : i ≠ j) {b : ℝ} (hb : 0 < b) (pairs : ℕ) :
    ENNReal.ofReal (clippedRttMeanLower Real.pi b pairs) ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (min b (PathSample.baseRtt (extractHyper θ) i j))
        ∂hyperMeasure := by
  unfold clippedRttMeanLower
  rw [ite_eq_right (show ¬ AlgScalar.le b s0 = true from fun h => hb.not_ge (of_decide_eq_true h))]
  change ENNReal.ofReal (admittedRttMeanLower Real.pi b pairs + b * longRttMass Real.pi b pairs) ≤ _
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul hb.le]
  refine (add_le_add (admittedRttMeanLower_real (R := R) hi hb pairs)
    (mul_le_mul_right (longRttMass_le (R := R) hi hb pairs) _)).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left
    (measurable_admittedRtt _ _ _).ennreal_ofReal]
  refine le_of_eq (lintegral_congr fun θ => ?_)
  unfold admittedRtt
  dsimp only
  rcases le_or_gt (PathSample.baseRtt (extractHyper θ) i j) b with h|h
  · simp only [h, not_lt.mpr h, ite_true, ite_false, mul_zero, add_zero, min_eq_right h]
  simp only [not_le.mpr h, h, ite_false, ite_true, ENNReal.ofReal_zero, zero_add, mul_one,
    min_eq_left h.le]

variable (dep : Deployment H R) (p : UnifiedSpace H R)

/-- Static forward delay in physical seconds, including the zero local case. -/
def forwardDelay (i : H) : ℝ :=
  PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender i *
    PathSample.baseRtt (extractHyper p.1) dep.sender i

omit support in
theorem forwardDelay_nonneg (i : H) : 0 ≤ forwardDelay dep p i :=
  mul_nonneg (PathSample.baseSplit_pos ..).le (PathSample.baseRtt_nonneg ..)

omit support in
theorem forwardDelay_measurable (i : H) : Measurable (fun ω => forwardDelay dep ω i) :=
  (measurable_baseSplit dep.sender i).mul
    ((measurable_baseRtt_hyper dep.sender i).comp measurable_fst)

omit pop [DecidableEq H] support in
theorem Transit.wireFraction_mem (cut τ rtt f y : ℝ) :
    wireFraction cut τ rtt f y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold wireFraction
  split
  · exact ⟨zero_le_one,le_rfl⟩
  split
  · exact ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  exact ⟨zero_le_one,le_rfl⟩

omit pop [DecidableEq H] support in
theorem Transit.wireFraction_meas {Ω : Type} [MeasurableSpace Ω]
    (cut τ : ℝ) {a f y : Ω → ℝ} (ha : Measurable a) (hf : Measurable f) (hy : Measurable y) :
    Measurable fun p => wireFraction cut τ (a p) (f p) (y p) := by
  have he (x z : ℝ) : AlgScalar.lt x z = true ↔ x < z := decide_eq_true_iff
  simp only [wireFraction,he]
  exact Measurable.ite (measurableSet_lt measurable_const ha) measurable_const
    (Measurable.ite (measurableSet_lt hf measurable_const)
      (measurable_const.max (measurable_const.min (hy.div (measurable_const.sub hf))))
      measurable_const)

private def complementDelay (i : H) : ℝ :=
  PathSample.baseRtt (extractHyper p.1) dep.sender i - forwardDelay dep p i

omit support in
private theorem reflect_delay {i : H} (hi : dep.sender ≠ i) (x : ℝ) :
    let c : DynCoord H R := .pairSplitG (pairOf dep.sender i hi)
    forwardDelay dep (redrawCoordinate c p (-x)) i =
      complementDelay dep (redrawCoordinate c p x) i := by
  simp only [complementDelay, forwardDelay, redrawCoordinate, PathSample.baseSplit, hi,
    ↓reduceDIte, extractDyn, Function.update_self, extractDynCoord, id_eq, mul_neg, neg_neg]
  have h (z : ℝ) : sigmoid (-z) = 1 - sigmoid z := by linarith only [sigmoid_add_neg z]
  simp only [h]
  split <;> ring

omit support in
private theorem delay_pair {i : H} (hi : dep.sender ≠ i) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (g : HyperSpace H R → ℝ≥0∞) (hg : Measurable g)
    (hle : ∀ ω, g ω.1 ≤ f (forwardDelay dep ω i) + f (complementDelay dep ω i)) :
    (∫⁻ θ, g θ ∂hyperMeasure) ≤
      (∫⁻ ω, f (forwardDelay dep ω i) ∂unifiedMeasure) * 2 := by
  let c : DynCoord H R := .pairSplitG (pairOf dep.sender i hi)
  have h₁ : Measurable fun ω => f (forwardDelay dep ω i) := hf.comp (forwardDelay_measurable dep i)
  have h₂ : Measurable fun ω => f (complementDelay dep ω i) :=
    hf.comp (((measurable_baseRtt_hyper dep.sender i).comp measurable_fst).sub
      (forwardDelay_measurable dep i))
  have he : (∫⁻ ω, f (forwardDelay dep ω i) ∂unifiedMeasure) =
      ∫⁻ ω, f (complementDelay dep ω i) ∂unifiedMeasure := by
    rw [← lintegral_avg c h₁, ← lintegral_avg c h₂]
    refine lintegral_congr fun ω => ?_
    let v (x : ℝ) := f (forwardDelay dep (redrawCoordinate c ω x) i)
    have hu : Measurable (fun x : c.Val => Function.update ω.2 c x) := by
      refine measurable_pi_iff.mpr fun j => ?_
      by_cases hj : j = c
      · subst j; simp only [Function.update_self]; exact measurable_id
      simp only [Function.update_of_ne hj]; exact measurable_const
    have hm : Measurable v := h₁.comp (measurable_const.prodMk hu)
    change (∫⁻ x, v x ∂gaussianReal 0 1) =
      ∫⁻ x : ℝ, f (complementDelay dep (redrawCoordinate c ω x) i) ∂gaussianReal 0 1
    have hmap := lintegral_map (μ := gaussianReal 0 1) hm measurable_neg
    rw [gaussianReal_map_neg, neg_zero] at hmap
    rw [hmap]
    exact lintegral_congr fun x => congrArg f (reflect_delay dep ω hi x)
  rw [← lintegral_unified_fst hg, mul_two]
  conv_rhs => rhs; rw [he]
  rw [← lintegral_add_left h₁]
  exact lintegral_mono hle

/-- Long forward paths include at least half the mass with RTT above twice d.
The result concerns all paths, including links rejected by the sender. -/
theorem forwardMass_le {i : H} (hi : dep.sender ≠ i) {d : ℝ} (hd : 0 < d) (pairs : ℕ) :
    longRttMass Real.pi (d+d) pairs / 2 ≤
      (unifiedMeasure (H := H) (R := R)).real {ω | d ≤ forwardDelay dep ω i} := by
  let f := (Set.Ici d).indicator (1 : ℝ → ℝ≥0∞)
  let g (θ : HyperSpace H R) :=
    if d+d < PathSample.baseRtt (extractHyper θ) dep.sender i then (1 : ℝ≥0∞) else 0
  have hf : Measurable f := measurable_one.indicator measurableSet_Ici
  have hg : Measurable g := Measurable.ite
    (measurableSet_lt measurable_const (measurable_baseRtt_hyper dep.sender i))
    measurable_const measurable_const
  have hs : MeasurableSet {ω | d ≤ forwardDelay dep ω i} :=
    measurableSet_le measurable_const (forwardDelay_measurable dep i)
  rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, ofReal_measureReal,
    ← lintegral_indicator_one hs, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
    ENNReal.ofReal_ofNat, ENNReal.div_le_iff (by norm_num) (by norm_num)]
  refine (longRttMass_le (R := R) hi (add_pos hd hd) pairs).trans
    (delay_pair dep hi hf g hg ?_)
  intro ω
  simp only [g, f, Set.indicator, Set.mem_Ici, Pi.one_apply, complementDelay]
  split
  next h =>
    rcases le_total d (forwardDelay dep ω i) with k|k
    · rw [ite_eq_left k]; exact le_add_right le_rfl
    rw [ite_eq_left (show d ≤ PathSample.baseRtt (extractHyper ω.1) dep.sender i -
      forwardDelay dep ω i by linarith only [h,k])]
    exact le_add_left le_rfl
  exact zero_le

private theorem half_clipped_le {i : H} (hi : dep.sender ≠ i) {b : ℝ} (hb : 0 < b)
    (pairs : ℕ) :
    ENNReal.ofReal (clippedRttMeanLower Real.pi b pairs / 2)
      ≤ ∫⁻ ω, ENNReal.ofReal (min b (forwardDelay dep ω i)) ∂unifiedMeasure := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat,
    ENNReal.div_le_iff (by norm_num) (by norm_num)]
  let f (x : ℝ) := ENNReal.ofReal (min b x)
  have hf : Measurable f := (measurable_const.min measurable_id).ennreal_ofReal
  refine (clippedRtt_lower (R := R) hi hb pairs).trans (delay_pair dep hi hf _
    (measurable_const.min (measurable_baseRtt_hyper _ _)).ennreal_ofReal ?_)
  intro ω
  let t := PathSample.baseRtt (extractHyper ω.1) dep.sender i
  have h : min b t ≤ min b (forwardDelay dep ω i) + min b (t - forwardDelay dep ω i) := by
    have hle : forwardDelay dep ω i ≤ t :=
      mul_le_of_le_one_left (PathSample.baseRtt_nonneg ..) (PathSample.baseSplit_lt_one ..).le
    have hfwd := forwardDelay_nonneg dep ω i
    rcases le_total b (forwardDelay dep ω i) with k|k
    · rw [min_eq_left k]
      exact (min_le_left ..).trans (le_add_of_nonneg_right (le_min hb.le (sub_nonneg.mpr hle)))
    rw [min_eq_right k]
    rcases le_total b (t - forwardDelay dep ω i) with h'|h'
    · rw [min_eq_left h']
      exact (min_le_left ..).trans (le_add_of_nonneg_left hfwd)
    rw [min_eq_right h', add_comm, sub_add_cancel]
    exact min_le_right ..
  exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le

open Unisono.Solutions.Adaptive.Unified (measurable_baseSplit)

omit support in
theorem propagation_measurable (i : H) :
    Measurable fun ω : UnifiedSpace H R => propagationCredit dep ω i := by
  have h : Measurable fun ω : UnifiedSpace H R =>
      PathSample.baseRtt (extractHyper ω.1) dep.sender i :=
    (measurable_baseRtt_hyper dep.sender i).comp measurable_fst
  have hs := measurable_baseSplit (R := R) dep.sender i
  exact measurable_const.mul ((h.div_const _).sub ((hs.sub measurable_const).mul h).abs)

/-- Room is zero for local playback and whenever the entire fixed
allowance is needed for skips. The CDF resolution is arbitrary. -/
theorem propagationMeanLower_le (i : H) {room : ℝ} (hr : 0 ≤ room)
    (hi : 0 < room → dep.sender ≠ i) (pairs : ℕ) :
    ENNReal.ofReal (propagationMeanLower Real.pi room pairs) ≤
      ∫⁻ ω : UnifiedSpace H R, ENNReal.ofReal (min room (propagationCredit dep ω i))
        ∂unifiedMeasure := by
  change ENNReal.ofReal (Real.exp (0 - maxClockLogRateK) *
    (clippedRttMeanLower Real.pi (room + room) pairs *
      splitShareLower Real.pi pop.splitCap pairs)) ≤ _
  rw [zero_sub, maxClockLogRateK_eq]
  rcases hr.eq_or_lt with h|h
  · subst room
    have hz : clippedRttMeanLower Real.pi (0 : ℝ) pairs = 0 := by
      unfold clippedRttMeanLower
      exact ite_eq_left (decide_eq_true (le_refl _))
    rw [zero_add, hz, zero_mul, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hs : 0 ≤ splitShareLower Real.pi pop.splitCap pairs :=
    (le_max_left (0:ℝ) _).trans (le_max_left ..)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul' hs]
  exact (mul_le_mul_right (mul_le_mul'
    (clippedRtt_lower (R := R) (hi h) (add_pos h h) pairs)
    (splitShareLower_le support.split_pos.le pairs)) _).trans
    (clippedPropagation_lower dep (hi h) hr)

open PathSample

omit support in
private theorem credit_le (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) :
    Real.exp (-maxClockLogRate) * (baseRtt θ i j / 2 -
      |(baseSplit θ ω i j - 1/2) * baseRtt θ i j|) ≤ baseSplit θ ω i j * baseRtt θ i j := by
  have h := mul_nonneg (baseSplit_pos θ ω i j).le (baseRtt_nonneg θ i j)
  refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left h (Real.exp_le_one_iff.mpr (neg_nonpos.mpr maxClockLogRate_pos.le)))
  linarith only [neg_le_abs ((baseSplit θ ω i j - 1/2) * baseRtt θ i j)]

/-- Keep the symmetric credit when it gives a better bound at small caps.
The clock proof still needs that credit in both directions. -/
theorem forwardMeanLower_le (i : H) {room : ℝ} (hr : 0 ≤ room)
    (hi : 0 < room → dep.sender ≠ i) (pairs : ℕ) :
    ENNReal.ofReal (forwardMeanLower Real.pi room pairs) ≤
      ∫⁻ ω, ENNReal.ofReal (min room (forwardDelay dep ω i)) ∂unifiedMeasure := by
  have he : forwardMeanLower Real.pi room pairs =
      if room ≤ 0 then 0 else max (propagationMeanLower Real.pi room pairs)
        (clippedRttMeanLower Real.pi room pairs / 2) := by
    unfold forwardMeanLower
    simp only [show (AlgScalar.le room s0 = true) ↔ room ≤ 0 from
      ⟨of_decide_eq_true, decide_eq_true⟩]
    rw [← one_add_one_eq_two]
    rfl
  rw [he]
  split
  · rw [ENNReal.ofReal_zero]; exact zero_le
  next h =>
    have hpos := lt_of_not_ge h
    rw [ENNReal.ofReal_max]
    refine max_le ((propagationMeanLower_le dep i hr hi pairs).trans ?_)
      (half_clipped_le dep (hi hpos) hpos pairs)
    exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
      (min_le_min le_rfl (credit_le (extractHyper ω.1) (extractDyn ω.2) dep.sender i))

/-! ## Squared clock allowance recovered from propagation -/

omit pop support in
private theorem clockArea_succ (h : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    clockArea h f (n+1) = clockArea h f n + h * (f (n*h) + f (n*h+h)) := by
  rw [clockArea]
  rfl

omit pop support in
/-- For exact clipped delays, only the interval containing the delay
can lose anything. Its interpolation error is at most h²/4. This does
not bound the separate error in the lower estimates of the means. -/
theorem clockArea_bounds {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) (n : ℕ) :
    let a := (n : ℝ)*h
    let d := min a t
    let v := clockArea h (fun x => min x t) n
    0 ≤ v ∧ v ≤ (a+a-d)*d ∧ (a+a-d)*d ≤ v + h^2/4 ∧ (a ≤ t → v = a^2) := by
  dsimp only
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, min_eq_left ht, show clockArea h (fun x => min x t) 0 = 0 by rfl]
    simpa only [zero_add, sub_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), le_refl,
      implies_true, and_true, true_and] using div_nonneg (sq_nonneg h) (by norm_num : (0:ℝ) ≤ 4)
  | succ n ih =>
    let a := (n : ℝ)*h
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh
    rw [Nat.cast_succ, add_mul, one_mul, clockArea_succ]
    obtain ⟨hv, hlo, hhi, hex⟩ := ih
    refine ⟨add_nonneg hv (mul_nonneg hh (add_nonneg (le_min ha ht)
      (le_min (add_nonneg ha hh) ht))), ?_⟩
    have hab : a ≤ a + h := le_add_of_nonneg_right hh
    rcases lt_or_ge t a with hta | hta
    · rw [min_eq_right hta.le] at hlo hhi
      rw [min_eq_right hta.le, min_eq_right (hta.le.trans hab)]
      exact ⟨by linarith only [hlo], by linarith only [hhi],
        fun hb => (hta.not_ge (hab.trans hb)).elim⟩
    rw [hex hta, min_eq_left hta]
    rcases lt_or_ge t (a+h) with ht' | ht'
    · rw [min_eq_right ht'.le]
      exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr hta) (sub_nonneg.mpr ht'.le)],
        by nlinarith only [sq_nonneg (t-a-h/2)], fun hb => (ht'.not_ge hb).elim⟩
    rw [min_eq_left ht']
    exact ⟨by linarith only [], by linarith only [sq_nonneg h], fun _ => by ring⟩

section Clipped
omit pop support
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ} {m : ℝ → ℝ}

private theorem clockArea_mean_le (hT : Measurable T) (hpos : ∀ ω, 0 ≤ T ω)
    {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (hi : ∀ x, 0 ≤ x → x ≤ (n:ℝ)*h → ENNReal.ofReal (m x) ≤
      ∫⁻ ω, ENNReal.ofReal (min x (T ω)) ∂P) :
    ENNReal.ofReal (clockArea h m n) ≤
      ∫⁻ ω, ENNReal.ofReal (clockArea h (fun x => min x (T ω)) n) ∂P := by
  induction n with
  | zero =>
    change ENNReal.ofReal 0 ≤ _
    rw [ENNReal.ofReal_zero]
    exact zero_le
  | succ n ih =>
    let a := (n:ℝ)*h
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh
    rw [Nat.cast_succ, add_mul, one_mul] at hi
    have hab : a ≤ a + h := le_add_of_nonneg_right hh
    rw [clockArea_succ]
    refine ENNReal.ofReal_add_le.trans ?_
    rw [ENNReal.ofReal_mul hh]
    refine (add_le_add (ih fun x hx hxa => hi x hx (hxa.trans hab))
    (mul_le_mul_right (ENNReal.ofReal_add_le.trans (add_le_add
      (hi a ha hab)
      (hi _ (add_nonneg ha hh) le_rfl))) _)).trans ?_
    have hm (x : ℝ) : Measurable fun ω => ENNReal.ofReal (min x (T ω)) :=
      (measurable_const.min hT).ennreal_ofReal
    have hg : Measurable fun ω => ENNReal.ofReal h *
        (ENNReal.ofReal (min a (T ω)) +
         ENNReal.ofReal (min (a+h) (T ω))) :=
      measurable_const.mul ((hm a).add (hm (a+h)))
    rw [← lintegral_add_left (hm a), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_right _ hg]
    refine le_of_eq (lintegral_congr fun ω => ?_)
    have ht := hpos ω
    have h₀ := le_min ha ht
    have h₁ := le_min (add_nonneg ha hh) ht
    rw [clockArea_succ, ← ENNReal.ofReal_add h₀ h₁, ← ENNReal.ofReal_mul hh,
      ← ENNReal.ofReal_add (clockArea_bounds hh ht n).1 (mul_nonneg hh (add_nonneg h₀ h₁))]

/-- Lower bound on the expected reduction of the squared clock allowance.
The single chord and the grid both charge the same clipped deduction. -/
theorem clockSaving_le (hT : Measurable T) (hpos : ∀ ω, 0 ≤ T ω)
    {s z : ℝ} (hz : 0 ≤ z) (hs : z ≤ s) (pairs : ℕ)
    (hi : ∀ x, 0 ≤ x → x ≤ s-z → ENNReal.ofReal (m x) ≤
      ∫⁻ ω, ENNReal.ofReal (min x (T ω)) ∂P) :
    ENNReal.ofReal (clockSaving s z pairs m) ≤
      ∫⁻ ω, (let d := min (s-z) (T ω)
             ENNReal.ofReal ((s+s-d)*d)) ∂P := by
  let h := (s-z) / ((pairs+1 : ℕ) : ℝ)
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg _)
  have htop : ((pairs+1 : ℕ) : ℝ)*h = s-z := mul_div_cancel₀ _ (by positivity)
  have hm := hi _ (sub_nonneg.mpr hs) le_rfl
  change ENNReal.ofReal (max ((s+z)*m (s-z))
    ((z+z)*m (s-z) + clockArea h m (pairs+1))) ≤ _
  rw [ENNReal.ofReal_max]
  refine max_le ?_ ?_
  · have hsz := add_nonneg (hz.trans hs) hz
    rw [ENNReal.ofReal_mul hsz]
    refine (mul_le_mul_right hm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul hsz]
    have ht := hpos ω
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by linarith only [min_le_left (s-z) (T ω)])
      (le_min (sub_nonneg.mpr hs) ht))
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul (add_nonneg hz hz)]
  have ha := clockArea_mean_le (m := m) (P := P) hT hpos hh (pairs+1) (by rw [htop]; exact hi)
  refine (add_le_add (mul_le_mul_right hm _) ha).trans ?_
  have hg : Measurable fun ω => ENNReal.ofReal (z+z) *
      ENNReal.ofReal (min (s-z) (T ω)) :=
    measurable_const.mul (measurable_const.min hT).ennreal_ofReal
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hg]
  refine lintegral_mono fun ω => ?_
  have ht := hpos ω
  obtain ⟨hv, hlo, _⟩ := clockArea_bounds hh ht (pairs+1)
  rw [htop] at hlo
  rw [← ENNReal.ofReal_mul (add_nonneg hz hz), ← ENNReal.ofReal_add
    (mul_nonneg (add_nonneg hz hz) (le_min (sub_nonneg.mpr hs) ht)) hv]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hlo])

end Clipped

/-! ## The clock cost on a route that can carry playback -/

/-- The full available deduction applies beyond the admission gate.
Within the gate keep the shorter of the two propagation directions. -/
def effectiveCredit (i : H) (room gate : ℝ) (ω : UnifiedSpace H R) : ℝ :=
  if gate < baseRtt (extractHyper ω.1) dep.sender i then room else propagationCredit dep ω i

omit support in
theorem effectiveCredit_measurable (i : H) (room gate : ℝ) :
    Measurable (effectiveCredit dep i room gate) :=
  Measurable.ite (measurableSet_lt measurable_const
    ((measurable_baseRtt_hyper dep.sender i).comp measurable_fst))
    measurable_const (propagation_measurable dep i)

theorem effectiveCredit_nonneg (i : H) {room : ℝ} (hr : 0 ≤ room) (gate : ℝ)
    (ω : UnifiedSpace H R) : 0 ≤ effectiveCredit dep i room gate ω := by
  unfold effectiveCredit
  split
  · exact hr
  exact propagationCredit_nonneg dep ω i

private def halfSaving (s z b : ℝ) : ℝ :=
  let d := min (s-z) (b/2)
  (s+s-d)*d

omit pop support in
private theorem saving_mono {s x y : ℝ} (h : x ≤ y) (hy : y ≤ s) :
    (s+s-x)*x ≤ (s+s-y)*y := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s+s-y-x by linarith only [h, hy])]

omit pop support in
private theorem halfSaving_bounds {s z b : ℝ} (hz : 0 ≤ z) (hs : z ≤ s) (hb : 0 ≤ b) :
    halfSaving s z b ∈ Set.Icc 0 ((s-z)*(s+z)) := by
  have hx := le_min (sub_nonneg.mpr hs) (div_nonneg hb (by norm_num : (0:ℝ) ≤ 2))
  have hy : min (s-z) (b/2) ≤ s-z := min_le_left ..
  constructor
  · exact mul_nonneg (by linarith only [hy, hz, hs]) hx
  exact (saving_mono hy (sub_le_self s hz)).trans_eq (by ring)

omit pop support in
private theorem scaledSaving_le {s z b u : ℝ} (hz : 0 ≤ z) (hs : z ≤ s)
    (hb : 0 ≤ b) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    let d := min (s-z) (u*(b/2))
    u * halfSaving s z b ≤ (s+s-d)*d := by
  let x := min (s-z) (b/2)
  have hx : 0 ≤ x := le_min (sub_nonneg.mpr hs) (div_nonneg hb (by norm_num : (0:ℝ) ≤ 2))
  have hux := mul_le_of_le_one_left hx hu.2
  have hd : u*x ≤ min (s-z) (u*(b/2)) := le_min (hux.trans (min_le_left ..))
    (mul_le_mul_of_nonneg_left (min_le_right ..) hu.1)
  refine le_trans ?_ (saving_mono hd ((min_le_left ..).trans (sub_le_self s hz)))
  change u*((s+s-x)*x) ≤ _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hux _) (mul_nonneg hu.1 hx)

private theorem splitShare_bounds (pairs : ℕ) :
    splitShareLower Real.pi pop.splitCap pairs ∈ Set.Icc (0:ℝ) (1/2) := by
  refine ⟨(le_max_left (0:ℝ) _).trans (le_max_left ..),
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp ?_⟩
  refine (splitShareLower_le support.split_pos.le pairs).trans ?_
  have h (x : ℝ) : smallerShare pop.splitCap x ≤ 1/2 := by
    have hx : sigmoid (-|pop.splitCap*x|) ≤ sigmoid 0 :=
      Real.sigmoid_strictMono.monotone (neg_nonpos.mpr (abs_nonneg _))
    exact hx.trans_eq (by norm_num [sigmoid])
  exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h x)).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one])

omit support in
private theorem clockShare_eq (pairs : ℕ) : clockShare Real.pi pairs =
    (2 * Real.exp (-maxClockLogRate)) * splitShareLower Real.pi pop.splitCap pairs := by
  change Real.exp (0 - maxClockLogRateK) * splitShareLower Real.pi pop.splitCap pairs +
    Real.exp (0 - maxClockLogRateK) * splitShareLower Real.pi pop.splitCap pairs = _
  rw [zero_sub, maxClockLogRateK_eq, two_mul, add_mul]

omit pop support in
private theorem share_scale {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) (1/2)) :
    2 * Real.exp (-maxClockLogRate) * x ∈ Set.Icc (0:ℝ) 1 := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr maxClockLogRate_pos.le)
  refine ⟨mul_nonneg (by positivity) h.1, ?_⟩
  exact (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ 2 * Real.exp (-maxClockLogRate))).trans
    (by linarith only [he])

theorem clockShare_bounds (pairs : ℕ) : clockShare Real.pi pairs ∈ Set.Icc (0:ℝ) 1 := by
  rw [clockShare_eq]
  exact share_scale (splitShare_bounds pairs)

private def directionScale (i : H) (θ : HyperSpace H R) (ω : DynSpace H R) : ℝ :=
  2 * Real.exp (-maxClockLogRate) *
    (1/2 - |baseSplit (extractHyper θ) (extractDyn ω) dep.sender i - 1/2|)

omit support in
private theorem directionScale_bounds (i : H) (θ : HyperSpace H R) (ω : DynSpace H R) :
    directionScale dep i θ ω ∈ Set.Icc (0:ℝ) 1 := by
  apply share_scale
  refine ⟨sub_nonneg.mpr (abs_le.mpr ⟨?_, ?_⟩), sub_le_self _ (abs_nonneg _)⟩
  · linarith only [baseSplit_pos (extractHyper θ) (extractDyn ω) dep.sender i]
  linarith only [baseSplit_lt_one (extractHyper θ) (extractDyn ω) dep.sender i]

private theorem clockShare_le {i : H} (hi : dep.sender ≠ i) (θ : HyperSpace H R) (pairs : ℕ) :
    ENNReal.ofReal (clockShare Real.pi pairs) ≤
      ∫⁻ ω, ENNReal.ofReal (directionScale dep i θ ω) ∂dynMeasure := by
  let m := splitShareLower Real.pi pop.splitCap pairs
  let f := fun ω : DynSpace H R => |baseSplit (extractHyper θ) (extractDyn ω) dep.sender i - 1/2|
  have hm : m ∈ Set.Icc 0 (1/2) := splitShare_bounds pairs
  have hc := sub_nonneg.mpr hm.2
  have hf : Measurable fun ω => ENNReal.ofReal (f ω) :=
    (((measurable_baseSplit dep.sender i).comp
      (measurable_const.prodMk measurable_id)).sub measurable_const).abs.ennreal_ofReal
  have hu : (∫⁻ ω, ENNReal.ofReal (f ω) ∂dynMeasure) ≤ ENNReal.ofReal (1/2-m) := by
    simpa only [max_eq_right hc] using
      splitDeviation_mean hi θ hm.1 (splitShareLower_le support.split_pos.le pairs)
  have he : 0 ≤ 2 * Real.exp (-maxClockLogRate) := by positivity
  rw [clockShare_eq, ENNReal.ofReal_mul he]
  unfold directionScale
  simp_rw [ENNReal.ofReal_mul he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  refine ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := 1/2-m)) ?_
  refine le_trans ?_ (add_le_add le_rfl hu)
  rw [← ENNReal.ofReal_add hm.1 hc, add_sub_cancel, ← lintegral_add_right _ hf]
  rw [← mul_one (ENNReal.ofReal (1/2)), ← measure_univ (μ := dynMeasure (H := H) (R := R)),
    ← lintegral_const]
  refine lintegral_mono fun ω => ?_
  exact (le_of_eq (congrArg ENNReal.ofReal (sub_add_cancel (1/2) (f ω)).symm)).trans
    ENNReal.ofReal_add_le

private theorem scaledMean_le {i : H} (hi : dep.sender ≠ i) {x : ℝ} (hx : 0 ≤ x) (pairs : ℕ) :
    ENNReal.ofReal (propagationMeanLower Real.pi x pairs) ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (min x (baseRtt (extractHyper θ) dep.sender i / 2))
        ∂(ENNReal.ofReal (clockShare Real.pi pairs) • hyperMeasure) := by
  let q := clockShare Real.pi pairs
  have hq : 0 ≤ q := (clockShare_bounds pairs).1
  have he : propagationMeanLower Real.pi x pairs =
      q * ((1/2) * clippedRttMeanLower Real.pi (x+x) pairs) := by
    unfold q
    rw [clockShare_eq]
    change Real.exp (0 - maxClockLogRateK) *
      (clippedRttMeanLower Real.pi (x+x) pairs * splitShareLower Real.pi pop.splitCap pairs) = _
    rw [zero_sub, maxClockLogRateK_eq]
    ring
  rw [he, ENNReal.ofReal_mul hq, lintegral_smul_measure, smul_eq_mul]
  refine mul_le_mul_right ?_ _
  rcases hx.eq_or_lt with h|h
  · subst x
    have hz : clippedRttMeanLower Real.pi (0 : ℝ) pairs = 0 := by
      unfold clippedRttMeanLower
      exact ite_eq_left (decide_eq_true (le_refl _))
    rw [zero_add, hz, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hh : (0:ℝ) ≤ 1/2 := by norm_num
  rw [ENNReal.ofReal_mul hh]
  refine (mul_le_mul_right (clippedRtt_lower (R := R) hi (add_pos h h) pairs) _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_eq (lintegral_congr fun θ => ?_)
  rw [← ENNReal.ofReal_mul hh, mul_min_of_nonneg _ _ hh]
  congr 2 <;> ring

private theorem gridSaving_le {i : H} (hi : dep.sender ≠ i)
    {s z : ℝ} (hz : 0 ≤ z) (hs : z ≤ s) (pairs : ℕ) :
    ENNReal.ofReal (clockSaving s z pairs (fun x => propagationMeanLower Real.pi x pairs)) ≤
      ENNReal.ofReal (clockShare Real.pi pairs) *
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (halfSaving s z
          (baseRtt (extractHyper θ) dep.sender i)) ∂hyperMeasure := by
  rw [← smul_eq_mul, ← lintegral_smul_measure]
  exact clockSaving_le ((measurable_baseRtt_hyper _ _).div_const (2:ℝ))
    (fun θ => div_nonneg (baseRtt_nonneg ..) (by norm_num)) hz hs pairs
    (fun _ hx _ => scaledMean_le dep hi hx pairs)

/-- Average over the dynamic coordinates first. On an excluded route
the two terms sum to at most the available squared reduction. -/
private theorem routeSaving_le {i : H} (hi : dep.sender ≠ i) (θ : HyperSpace H R)
    {s z : ℝ} (hz : 0 ≤ z) (hs : z ≤ s) (gate : ℝ) (pairs : ℕ) :
    let q := clockShare Real.pi pairs
    let b := baseRtt (extractHyper θ) dep.sender i
    ENNReal.ofReal q * ENNReal.ofReal (halfSaving s z b) +
      ENNReal.ofReal ((1-q)*((s-z)*(s+z))) * (if gate < b then 1 else 0) ≤
      ∫⁻ ω, (let d := min (s-z) (effectiveCredit dep i (s-z) gate (θ,ω))
             ENNReal.ofReal ((s+s-d)*d)) ∂dynMeasure := by
  intro q b
  have hq : q ∈ Set.Icc 0 1 := clockShare_bounds pairs
  have hb : 0 ≤ b := baseRtt_nonneg ..
  have hF := halfSaving_bounds hz hs hb
  by_cases hg : gate < b
  · have he (ω : DynSpace H R) : effectiveCredit dep i (s-z) gate (θ,ω) = s-z :=
      ite_eq_left hg
    simp only [he, hg, ite_true, mul_one, min_self, lintegral_const, measure_univ]
    rw [← ENNReal.ofReal_mul hq.1, ← ENNReal.ofReal_add (mul_nonneg hq.1 hF.1)
      (mul_nonneg (sub_nonneg.mpr hq.2) (hF.1.trans hF.2))]
    exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_left hF.2 hq.1])
  rw [ite_eq_right hg, mul_zero, add_zero, mul_comm]
  refine (mul_le_mul_right (clockShare_le dep hi θ pairs) _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  have he : effectiveCredit dep i (s-z) gate (θ,ω) = directionScale dep i θ ω * (b/2) := by
    rw [effectiveCredit, ite_eq_right hg]
    unfold directionScale propagationCredit b
    dsimp only
    rw [abs_mul, abs_of_nonneg hb]
    ring
  rw [he, ← ENNReal.ofReal_mul hF.1, mul_comm]
  exact ENNReal.ofReal_le_ofReal (scaledSaving_le hz hs hb (directionScale_bounds dep i θ ω))

omit pop support in
private theorem halfSaving_identity (s z b : ℝ) :
    let B := (s-z)+(s-z)
    let t := if b ≤ B then b else 0
    s*t + (s-z)*(s+z)*(if B < b then 1 else 0) = halfSaving s z b + (1/4)*t^2 := by
  intro B t
  unfold t halfSaving
  rcases le_or_gt b B with h|h
  · simp only [h, not_lt.mpr h, ite_true, ite_false,
      min_eq_right (show b/2 ≤ s-z by unfold B at h; linarith only [h])]
    ring
  simp only [h, not_le.mpr h, ite_true, ite_false,
    min_eq_left (show s-z ≤ b/2 by unfold B at h; linarith only [h])]
  ring

private theorem clockMomentSaving_le {i : H} (hi : dep.sender ≠ i)
    {s z : ℝ} (hz : 0 ≤ z) (hr : 0 < s-z) (pairs : ℕ) :
    ENNReal.ofReal (clockMomentSaving Real.pi s z pairs) ≤
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        (halfSaving s z (baseRtt (extractHyper θ) dep.sender i)) ∂hyperMeasure := by
  let B := (s-z)+(s-z)
  let cap := (s-z)*(s+z)
  have hB : 0 < B := add_pos hr hr
  have hs := sub_pos.mp hr
  have hs₀ := hz.trans hs.le
  have hc : 0 ≤ cap := mul_nonneg hr.le (add_nonneg hs₀ hz)
  have hu := truncatedRttSqUpper_real B hB pairs
  have hu₀ := (fpBaseRttTruncSq_nonneg B).trans hu
  have h4 : (0:ℝ) ≤ 1/4 := by norm_num
  have he : clockMomentSaving Real.pi s z pairs = max 0
      (s * admittedRttMeanLower Real.pi B pairs + cap * longRttMass Real.pi B pairs -
        (1/4) * truncatedRttSqUpper Real.pi B pairs) := by
    unfold clockMomentSaving
    dsimp only
    rw [ite_eq_left (show AlgScalar.lt s0 (sSub s z) = true from decide_eq_true hr)]
    change max (0:ℝ) (s * admittedRttMeanLower Real.pi B pairs -
      truncatedRttSqUpper Real.pi B pairs / ((1+1)*(1+1)) + cap * longRttMass Real.pi B pairs) = _
    congr 1
    ring
  rw [he, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max, ENNReal.ofReal_sub _
    (mul_nonneg h4 hu₀), tsub_le_iff_right, ENNReal.ofReal_mul h4]
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul hs₀, ENNReal.ofReal_mul hc]
  refine (add_le_add (mul_le_mul_right (admittedRttMeanLower_real (R := R) hi hB pairs) _)
    (mul_le_mul_right (longRttMass_le (R := R) hi hB pairs) _)).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right
    (admittedRtt_sq_le (R := R) hi B hu) _))
  have hm := measurable_admittedRtt (R := R) dep.sender i B
  have h₁ : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal s * ENNReal.ofReal (admittedRtt dep.sender i B θ) :=
    measurable_const.mul hm.ennreal_ofReal
  have h₂ : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (1/4) * ENNReal.ofReal (admittedRtt dep.sender i B θ ^ 2) :=
    measurable_const.mul (hm.pow_const 2).ennreal_ofReal
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left h₁, ← lintegral_add_right _ h₂]
  refine le_of_eq (lintegral_congr fun θ => ?_)
  let b := baseRtt (extractHyper θ) dep.sender i
  have hb : 0 ≤ b := baseRtt_nonneg ..
  have hI : 0 ≤ (if B < b then (1:ℝ) else 0) := by split <;> norm_num
  have hi' : (if B < b then (1:ℝ≥0∞) else 0) =
      ENNReal.ofReal (if B < b then (1:ℝ) else 0) := by split <;> simp
  rw [hi', ← ENNReal.ofReal_mul hs₀, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul h4,
    ← ENNReal.ofReal_add (mul_nonneg hs₀ (admittedRtt_nonneg ..)) (mul_nonneg hc hI),
    ← ENNReal.ofReal_add (halfSaving_bounds hz hs.le hb).1 (mul_nonneg h4 (sq_nonneg _))]
  exact congrArg ENNReal.ofReal (halfSaving_identity s z b)

omit support in
private theorem noClockRoom (s gate : ℝ) (pairs : ℕ) :
    gatedClockSaving Real.pi s s gate pairs = 0 := by
  let m := fun x => propagationMeanLower Real.pi x pairs
  have hm : m 0 = 0 := by
    change Real.exp (0 - maxClockLogRateK) * (clippedRttMeanLower Real.pi (0+0) pairs *
      splitShareLower Real.pi pop.splitCap pairs) = 0
    have h : clippedRttMeanLower Real.pi (0:ℝ) pairs = 0 :=
      ite_eq_left (decide_eq_true (le_refl _))
    rw [zero_add, h, zero_mul, mul_zero]
  have ha (n : ℕ) : clockArea 0 m n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [clockArea_succ, ih, zero_mul, zero_add]
  have hg : clockSaving s s pairs m = 0 := by
    change max ((s+s)*m (s-s))
      ((s+s)*m (s-s) + clockArea ((s-s) / ((pairs+1:ℕ):ℝ)) m (pairs+1)) = 0
    rw [sub_self, hm, mul_zero, zero_div, ha, add_zero, max_self]
  have ht : clockMomentSaving Real.pi s s pairs = 0 := by
    unfold clockMomentSaving
    exact ite_eq_right (show ¬ AlgScalar.lt s0 (sSub s s) = true from
      fun h => (lt_irrefl (0:ℝ)) ((sub_self s) ▸ (of_decide_eq_true h : 0 < s-s)))
  change max (clockSaving s s pairs m) (clockShare Real.pi pairs *
    clockMomentSaving Real.pi s s pairs) +
    (1-clockShare Real.pi pairs)*((s-s)*(s+s))*longRttMass Real.pi gate pairs = 0
  rw [hg, ht, sub_self, zero_mul, mul_zero, mul_zero, zero_mul, max_self, add_zero]

/-- A lower bound on the squared clock saving under the full joint law.
The grid and truncated moments estimate the same directional contribution.
Only its unused fraction can be added back on excluded links. -/
theorem gatedClockSaving_le (i : H) {s z gate : ℝ} (hz : 0 ≤ z) (hs : z ≤ s)
    (hg : 0 < gate) (hi : 0 < s-z → dep.sender ≠ i) (pairs : ℕ) :
    ENNReal.ofReal (gatedClockSaving Real.pi s z gate pairs) ≤
      ∫⁻ ω, (let d := min (s-z) (effectiveCredit dep i (s-z) gate ω)
             ENNReal.ofReal ((s+s-d)*d)) ∂unifiedMeasure := by
  rcases hs.eq_or_lt with h|h
  · subst z
    rw [noClockRoom, ENNReal.ofReal_zero]
    exact zero_le
  have hr := sub_pos.mpr h
  have hij := hi hr
  let q := clockShare Real.pi pairs
  let rem := (1-q)*((s-z)*(s+z))
  have hq : q ∈ Set.Icc 0 1 := clockShare_bounds pairs
  have hc : 0 ≤ rem := mul_nonneg (sub_nonneg.mpr hq.2)
    (mul_nonneg hr.le (add_nonneg (hz.trans hs) hz))
  let d := fun ω : UnifiedSpace H R => min (s-z) (effectiveCredit dep i (s-z) gate ω)
  have hm : Measurable d := measurable_const.min (effectiveCredit_measurable dep i _ _)
  have hf : Measurable fun ω => ENNReal.ofReal ((s+s-d ω)*d ω) :=
    ((measurable_const.sub hm).mul hm).ennreal_ofReal
  have ht : Measurable fun θ : HyperSpace H R => ENNReal.ofReal rem *
      (if gate < baseRtt (extractHyper θ) dep.sender i then (1 : ℝ≥0∞) else 0) :=
    measurable_const.mul (Measurable.ite
      (measurableSet_lt measurable_const (measurable_baseRtt_hyper dep.sender i))
      measurable_const measurable_const)
  change ENNReal.ofReal (max (clockSaving s z pairs (fun x => propagationMeanLower Real.pi x pairs))
    (q * clockMomentSaving Real.pi s z pairs) + rem * longRttMass Real.pi gate pairs) ≤
    ∫⁻ ω, ENNReal.ofReal ((s+s-d ω)*d ω) ∂(hyperMeasure.prod dynMeasure)
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_max, ENNReal.ofReal_mul hq.1, ENNReal.ofReal_mul hc]
  refine (add_le_add (max_le (gridSaving_le dep hij hz hs pairs)
    (mul_le_mul_right (clockMomentSaving_le dep hij hz hr pairs) _))
    (mul_le_mul_right (longRttMass_le (R := R) hij hg pairs) _)).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right _ ht,
    lintegral_prod _ hf.aemeasurable]
  exact lintegral_mono fun θ => routeSaving_le dep hij θ hz hs gate pairs

/-! ## Target at a capture on a long link -/

def captureTargetRegime (n : ℕ) : ℤ :=
  targetRegime (extractHyper p.1) (captureAt (extractHyper p.1) (extractDyn p.2) dep n)

/-- A path event fixed before selecting any played frames. -/
def longForward (i : H) (d : ℝ) : Set (UnifiedSpace H R) :=
  {ω | d ≤ forwardDelay dep ω i}

/-- Keep a low target mark on the long path. The index varies with
the random capture clock and the target switch process. -/
def longLow (i : H) (d : ℝ) (n : ℕ) : Set (UnifiedSpace H R) :=
  longForward dep i d ∩ {ω | ω.1 (.targetRegimeParam (captureTargetRegime dep ω n)) ≤ (0 : ℝ)}

omit support in
theorem measurableSet_longForward (i : H) (d : ℝ) : MeasurableSet (longForward dep i d) :=
  measurableSet_le measurable_const (forwardDelay_measurable dep i)

theorem longLow_target (i : H) (d : ℝ) (n : ℕ) (h : p ∈ longLow dep i d n) :
    (unifiedWorld dep p).target n ≤ pop.target.median := by
  have hm := support.positive pop.target.median (by simp [WorldPrior.positiveInputs])
  have hs := support.positive pop.target.logSd (by simp [WorldPrior.positiveInputs])
  change Real.exp (Real.log pop.target.median + pop.target.logSd *
    p.1 (.targetRegimeParam (captureTargetRegime dep p n))) ≤ _
  exact (Real.exp_le_exp.mpr (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hs.le h.2))).trans_eq (Real.exp_log hm)

omit support in
private theorem forward_no_mark (i : H) (m : ℤ) (θ η : HyperSpace H R) (ω : DynSpace H R)
    (he : ∀ q ≠ .targetRegimeParam m, θ q = η q) :
    forwardDelay dep (θ,ω) i = forwardDelay dep (η,ω) i := by
  by_cases hi : dep.sender = i
  · simp only [forwardDelay, hi, baseRtt_self, mul_zero]
  simp only [forwardDelay, baseSplit, baseRtt, splitSpread, hi, ↓reduceDIte, xiPairNet,
    xiNet, extractHyper, extractHyperCoord, id_eq]
  rw [he .xiGlobalNet (by simp), he (.xiHostNet dep.sender) (by simp),
    he (.xiHostNet i) (by simp), he (.xiPairRoute _) (by simp),
    he (.pairSplitSpreadG _) (by simp), he (.pairBaseRttG _) (by simp)]

omit support in
private theorem active_indep (i : H) (n : ℕ) (m : ℤ) :
    IndepFun (fun ω => (forwardDelay dep ω i, captureTargetRegime dep ω n))
      (fun ω : UnifiedSpace H R => ω.1 (.targetRegimeParam m)) unifiedMeasure := by
  have hm : Measurable fun ω => captureTargetRegime dep ω n :=
    fp_measurable_targetRegime (measurable_captureAt dep n)
  refine indepFun_unified_hyperCoord (.targetRegimeParam m) ⟨0⟩
    ((forwardDelay_measurable dep i).prodMk hm) fun θ η ω he => ?_
  refine Prod.ext (forward_no_mark dep i m θ η ω he) ?_
  have ht : captureAt (extractHyper θ) (extractDyn ω) dep n =
      captureAt (extractHyper η) (extractDyn ω) dep n := by
    refine captureAt_clockDev_only dep n (p₁ := (θ,ω)) (p₂ := (η,ω)) ?_ (fun _ _ => rfl)
    intro q hq
    exact he q (by rintro rfl; exact hq)
  change captureTargetRegime dep (θ,ω) n = captureTargetRegime dep (η,ω) n
  unfold captureTargetRegime
  dsimp only
  rw [ht]
  unfold targetRegime targetSwRate extractHyper extractHyperCoord
  dsimp only
  rw [he .swTargetCells (by simp), he .swTargetRateG (by simp)]

omit [DecidableEq H] pop in
private theorem half_normal : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  have h : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ioi 0) := by
    unfold Measure.real
    rw [gaussianReal_Iic_eq_Ioi_neg, neg_zero]
  have h' := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0:ℝ)))
  rw [Set.compl_Iic] at h'
  linarith only [h,h']

omit support in
/-- Integrate the selected Gaussian mark jointly with the long-link
event. No independence between different capture times is needed. -/
theorem longLow_law (i : H) (d : ℝ) (n : ℕ) :
    MeasurableSet (longLow dep i d n) ∧
      unifiedMeasure.real (longLow dep i d n) = unifiedMeasure.real (longForward dep i d) / 2 := by
  let F (m : ℤ) := longForward dep i d ∩ {ω | captureTargetRegime dep ω n = m}
  let A (m : ℤ) := {ω : UnifiedSpace H R | ω.1 (.targetRegimeParam m) ≤ (0:ℝ)}
  have hM : Measurable fun ω => captureTargetRegime dep ω n :=
    fp_measurable_targetRegime (measurable_captureAt dep n)
  have hF (m) : MeasurableSet (F m) := (measurableSet_longForward dep i d).inter
    (hM (measurableSet_singleton m))
  have hz (m : ℤ) : Measurable fun ω : UnifiedSpace H R => ω.1 (.targetRegimeParam m) :=
    (measurable_pi_apply _).comp measurable_fst
  have hFA (m) : MeasurableSet (F m ∩ A m) := (hF m).inter (hz m measurableSet_Iic)
  have he : longLow dep i d n = ⋃ m, F m ∩ A m := by
    ext ω
    simp [longLow, F, A, and_assoc]
  have hdisj : Pairwise fun i j => Disjoint (F i) (F j) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ a b => h (a.2.symm.trans b.2)
  have hd : Pairwise fun i j => Disjoint (F i ∩ A i) (F j ∩ A j) :=
    fun _ _ h => (hdisj h).mono Set.inter_subset_left Set.inter_subset_left
  have hterm (m : ℤ) : unifiedMeasure (F m ∩ A m) =
      unifiedMeasure (F m) * gaussianReal 0 1 (Set.Iic 0) := by
    have h := (active_indep dep i n m).measure_inter_preimage_eq_mul
      (Set.Ici d ×ˢ {m}) (Set.Iic 0) (measurableSet_Ici.prod (measurableSet_singleton _))
      measurableSet_Iic
    have hlaw : HasLaw (fun ω : UnifiedSpace H R => ω.1 (.targetRegimeParam m))
        (gaussianReal 0 1) unifiedMeasure := hasLaw_unified_hyperCoord (.targetRegimeParam m)
    rw [← Measure.map_apply (hz m) measurableSet_Iic, hlaw.map_eq] at h
    exact h
  rw [he]
  refine ⟨MeasurableSet.iUnion hFA, ?_⟩
  have hull : (⋃ m, F m) = longForward dep i d := by ext ω; simp [F]
  unfold Measure.real
  rw [measure_iUnion hd hFA, show (∑' m, unifiedMeasure (F m ∩ A m)) =
      ∑' m, unifiedMeasure (F m) * gaussianReal 0 1 (Set.Iic 0) from tsum_congr hterm,
    ENNReal.tsum_mul_right, ← measure_iUnion hdisj hF, hull, ENNReal.toReal_mul]
  rw [show (gaussianReal 0 1 (Set.Iic 0)).toReal = 1/2 from half_normal, mul_one_div]

/-! ## Forward propagation in the receipt deadline

Condition only inside the calculation. With every hyperparameter fixed,
the signed Gaussian used to split this link remains standard normal.
The resulting allowance is integrated over the entire hyperprior. -/
section ForwardTail

private def signedSplit {i : H} (hi : dep.sender ≠ i) (ω : DynSpace H R) : ℝ :=
  let pair := pairOf dep.sender i hi
  let x : ℝ := ω (.pairSplitG pair)
  if (Processes.refOrientation H pair).1 = (dep.sender, i) then x else -x

omit pop in
private theorem signedSplit_tail {i : H} (hi : dep.sender ≠ i) (z : ℝ) :
    dynMeasure.real {ω | z < signedSplit dep hi ω} = standardNormalMass (-z) := by
  let c : DynCoord H R := .pairSplitG (pairOf dep.sender i hi)
  let x (ω : DynSpace H R) : ℝ := ω c
  have hx : Measurable x := measurable_pi_apply c
  have law : Measure.map x dynMeasure = gaussianReal 0 1 := (hasLaw_dynCoord_fp c).map_eq
  have hs : Measurable (signedSplit dep hi) ∧
      Measure.map (signedSplit dep hi) dynMeasure = gaussianReal 0 1 := by
    unfold signedSplit
    dsimp only
    split
    · exact ⟨hx, law⟩
    refine ⟨hx.neg, ?_⟩
    change Measure.map (Neg.neg ∘ x) dynMeasure = _
    rw [← Measure.map_map measurable_neg hx, law, gaussianReal_map_neg, neg_zero]
  change (dynMeasure (signedSplit dep hi ⁻¹' Set.Ioi z)).toReal =
    (gaussianReal 0 1 (Set.Iic (-z))).toReal
  rw [← Measure.map_apply hs.1 measurableSet_Ioi, hs.2, gaussianReal_Iic_eq_Ioi_neg, neg_neg]

private theorem forward_cut {i : H} (hi : dep.sender ≠ i) {τ z : ℝ} (hz : 0 ≤ z)
    (θ : HyperSpace H R)
    (hb : PathSample.baseRtt (extractHyper θ) dep.sender i ≤ splitRttLimit τ z) :
    dynMeasure.real {ω | τ < forwardDelay dep (θ,ω) i} ≤ standardNormalMass (-z) := by
  rw [← signedSplit_tail dep hi]
  refine measureReal_mono fun ω h => ?_
  change τ < forwardDelay dep (θ,ω) i at h
  change z < signedSplit dep hi ω
  contrapose! h
  let a := PathSample.splitSpread (extractHyper θ) dep.sender i
  have he : PathSample.baseSplit (extractHyper θ) (extractDyn ω) dep.sender i =
      sigmoid (a * signedSplit dep hi ω) := by
    simp only [PathSample.baseSplit, hi, ↓reduceDIte, signedSplit, a, extractDyn,
      extractDynCoord, id_eq]
    split <;> simp only [mul_neg]
  have hm : a * signedSplit dep hi ω ≤ pop.splitCap * z :=
    (mul_le_mul_of_nonneg_left h (PathSample.splitSpread_pos _ hi).le).trans
      (mul_le_mul_of_nonneg_right (PathSample.splitSpread_lt_cap _ _ _).le hz)
  change PathSample.baseSplit (extractHyper θ) (extractDyn ω) dep.sender i *
      PathSample.baseRtt (extractHyper θ) dep.sender i ≤ τ
  rw [he]
  have hu : sigmoid (a * signedSplit dep hi ω) ≤ sigmoid (pop.splitCap * z) :=
    Real.sigmoid_monotone hm
  refine (mul_le_mul_of_nonneg_right hu (PathSample.baseRtt_nonneg ..)).trans ?_
  rw [sigmoid, inv_mul_le_iff₀' (by positivity)]
  exact hb

def rttLayer (i : H) (d a : ℝ) (θ : HyperSpace H R) : ℝ≥0∞ :=
  if d < PathSample.baseRtt (extractHyper θ) dep.sender i then ENNReal.ofReal a else 0

omit support in
theorem measurable_rttLayer (i : H) (d a : ℝ) : Measurable (rttLayer dep i d a) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_baseRtt_hyper dep.sender i))
    measurable_const measurable_const

omit support in
theorem rttLayer_mass_le {i : H} {d a q : ℝ} (ha : 0 ≤ a)
    (ht : hyperMeasure {θ : HyperSpace H R | d < PathSample.baseRtt (extractHyper θ) dep.sender i}
      ≤ ENNReal.ofReal q) :
    (∫⁻ θ, rttLayer dep i d a θ ∂hyperMeasure) ≤ ENNReal.ofReal (a * q) := by
  let A := {θ : HyperSpace H R | d < PathSample.baseRtt (extractHyper θ) dep.sender i}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (measurable_baseRtt_hyper ..)
  change (∫⁻ θ, A.indicator (fun _ => ENNReal.ofReal a) θ ∂hyperMeasure) ≤ _
  rw [lintegral_indicator hm, setLIntegral_const, ENNReal.ofReal_mul ha]
  exact mul_le_mul_right ht _

theorem rttLayer_mass {i : H} (hi : dep.sender ≠ i) {d a : ℝ}
    (hd : 0 < d) (ha : 0 ≤ a) (pairs : ℕ) :
    (∫⁻ θ, rttLayer dep i d a θ ∂hyperMeasure) ≤
      ENNReal.ofReal (a * forcedMuteProbUpper Real.pi d pairs) :=
  rttLayer_mass_le dep ha (baseRtt_gt_prob_le hi hd pairs)

omit [DecidableEq H] support in
theorem rttTail_nonneg (d : ℝ) (pairs : ℕ) :
    0 ≤ forcedMuteProbUpper Real.pi d pairs := by
  have he : 0 ≤ endpointRttTail Real.pi d pairs :=
    le_min zero_le_one ((standardNormalMass_nonneg _).trans (centralCdfUpper_bounds _ pairs).1)
  unfold forcedMuteProbUpper
  dsimp only
  split
  · exact zero_le_one
  split
  · exact he
  exact le_max_left ..

omit [DecidableEq H] support in
theorem Transit.routeTail_nonneg (d : ℝ) (pairs : ℕ) :
    0 ≤ Transit.routeTail Real.pi d pairs := by
  unfold Transit.routeTail
  dsimp only
  split
  · exact le_min (rttTail_nonneg ..) (le_max_left ..)
  exact rttTail_nonneg ..

omit [DecidableEq H] pop in
private theorem split_mass {z : ℝ} (hz : 0 ≤ z) (pairs : ℕ) :
    standardNormalMass (-z) ≤ min (1/2) (centralCdfUpper Real.pi (-z) pairs) :=
  le_min ((measureReal_mono (μ := gaussianReal 0 1)
    (Set.Iic_subset_Iic.mpr (neg_nonpos.mpr hz))).trans_eq half_normal)
    (centralCdfUpper_bounds _ _).1

private theorem forward_layers {i : H} (hi : dep.sender ≠ i) {τ z q : ℝ}
    (hz : 0 ≤ z) (hl : standardNormalMass (-z) ≤ q) (hu : q ≤ 1/2) (θ : HyperSpace H R) :
    dynMeasure {ω | τ < forwardDelay dep (θ,ω) i} ≤
      rttLayer dep i τ q θ + rttLayer dep i (splitRttLimit τ z) (1/2-q) θ +
        rttLayer dep i (τ+τ) (1/2) θ := by
  let A := {ω | τ < forwardDelay dep (θ,ω) i}
  let b := PathSample.baseRtt (extractHyper θ) dep.sender i
  rcases le_or_gt b τ with h|h
  · have he : A = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => by
      have hs := PathSample.baseSplit_lt_one (extractHyper θ) (extractDyn ω) dep.sender i
      exact not_lt.mpr ((mul_le_of_le_one_left (PathSample.baseRtt_nonneg ..) hs.le).trans h) hω
    change dynMeasure A ≤ _
    rw [he, measure_empty]
    exact zero_le
  unfold rttLayer
  rw [ite_eq_left h, ← ofReal_measureReal (μ := dynMeasure) (s := A)]
  rcases le_or_gt b (splitRttLimit τ z) with hb|hb
  · exact le_add_right (le_add_right (ENNReal.ofReal_le_ofReal
      ((forward_cut dep hi hz θ hb).trans hl)))
  have hq := (standardNormalMass_nonneg _).trans hl
  rw [ite_eq_left hb, ← ENNReal.ofReal_add hq (sub_nonneg.mpr hu), add_sub_cancel]
  rcases le_or_gt b (τ+τ) with h2|h2
  · have hlimit : splitRttLimit τ 0 = τ+τ := by
      change τ * (1 + Real.exp (-(pop.splitCap * 0))) = _
      rw [mul_zero,neg_zero,Real.exp_zero,mul_add,mul_one]
    rw [← hlimit] at h2
    have hs := forward_cut dep hi le_rfl θ h2
    rw [neg_zero, standardNormalMass, half_normal] at hs
    exact le_add_right (ENNReal.ofReal_le_ofReal hs)
  rw [ite_eq_left h2, ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),
    show (1:ℝ)/2+1/2 = 1 by norm_num]
  exact ENNReal.ofReal_le_ofReal measureReal_le_one

/-- Full-prior probability that one-way base propagation exceeds the
packet budget. It precedes any selection by transmission or playback. -/
theorem forward_gt_prob_le {i : H} (hi : dep.sender ≠ i) {τ z : ℝ} (hτ : 0 < τ)
    (hz : 0 ≤ z) (pairs : ℕ) :
    unifiedMeasure {p | τ < forwardDelay dep p i} ≤
      ENNReal.ofReal (forwardTailUpper Real.pi τ z pairs) := by
  let q := min (1/2) (centralCdfUpper Real.pi (-z) pairs)
  let b := splitRttLimit τ z
  have hb : 0 < b := by
    change 0 < τ * (1 + Real.exp (-(pop.splitCap * z)))
    positivity
  have hq : 0 ≤ q := (standardNormalMass_nonneg _).trans (split_mass hz pairs)
  have hr : 0 ≤ 1/2-q := sub_nonneg.mpr (min_le_left ..)
  have hh : (0:ℝ) ≤ 1/2 := by norm_num
  have ht : forwardTailUpper Real.pi τ z pairs =
      q * forcedMuteProbUpper Real.pi τ pairs +
        (1/2-q) * forcedMuteProbUpper Real.pi b pairs +
        1/2 * forcedMuteProbUpper Real.pi (τ+τ) pairs := by
    unfold forwardTailUpper
    rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
    rfl
  rw [unifiedMeasure, Measure.prod_apply
    (measurableSet_lt measurable_const (forwardDelay_measurable dep i))]
  refine (lintegral_mono (fun θ => forward_layers dep hi hz (split_mass hz pairs)
    (min_le_left ..) θ)).trans ?_
  have ha := mul_nonneg hq (rttTail_nonneg τ pairs)
  have hc := mul_nonneg hr (rttTail_nonneg b pairs)
  have hd := mul_nonneg hh (rttTail_nonneg (τ+τ) pairs)
  have hm : Measurable (fun θ => rttLayer dep i τ q θ + rttLayer dep i b (1/2-q) θ) :=
    (measurable_rttLayer dep i τ q).add (measurable_rttLayer dep i b (1/2-q))
  rw [lintegral_add_left hm, lintegral_add_left (measurable_rttLayer dep i τ q), ht,
    ENNReal.ofReal_add (add_nonneg ha hc) hd,
    ENNReal.ofReal_add ha hc]
  exact add_le_add (add_le_add (rttLayer_mass dep hi hτ hq pairs) (rttLayer_mass dep hi hb hr pairs))
    (rttLayer_mass dep hi (add_pos hτ hτ) hh pairs)

end ForwardTail

end Unisono.Solutions.Tight.Bellman
