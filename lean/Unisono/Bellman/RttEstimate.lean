-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timer
public import Unisono.Solutions.Adaptive.UnifiedTightMoments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Network information in a sender's round-trip measurements

The common part of the log round trip is a linear combination of three
independent Gaussian coordinates. Selecting the worse of the two endpoints
changes the signed law. Reflection exchanges the maximum and minimum, so
every even error statistic retains the single-endpoint law. The static
error is shared by all timers on the path. Count its tail only once.

For the Bayesian comparison, reveal the endpoint difference as well.
The remaining observation is a noisy Gaussian average. The optimal
estimator with this extra information gives a lower bound for the
base-RTT posterior. Its residual is independent of both observations.
Only the predictable remainder can contribute to the correction.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.RttEstimate
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec.Processes Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false
local notation "γ" => gaussianReal 0 1

section Symmetry
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W X Y : Ω → ℝ} {v : ℝ≥0} (hw : HasLaw W (gaussianReal 0 v) P)
  (hx : HasLaw X γ P) (hy : HasLaw Y γ P) (hp : IndepFun X Y P)
  (hi : IndepFun W (fun θ => (X θ, Y θ)) P)
  {f : ℝ → ℝ≥0∞} (hf : Measurable f) (he : ∀ x, f (-x) = f x)

omit [IsProbabilityMeasure P] in
private theorem neg_law {Z : Ω → ℝ} (h : HasLaw Z (gaussianReal 0 v) P) :
    HasLaw (fun θ => -Z θ) (gaussianReal 0 v) P := by
  simpa only [neg_zero,Pi.neg_def] using gaussianReal_neg h

include hw hx hy hp hi hf he in
private theorem reflect (b : ℝ) :
    ∫⁻ θ, f (W θ + b * max (X θ) (Y θ)) ∂P =
    ∫⁻ θ, f (W θ + b * min (X θ) (Y θ)) ∂P := by
  let F := fun t : ℝ × ℝ × ℝ => f (t.1 + b * max t.2.1 t.2.2)
  have hm : Measurable F := hf.comp (measurable_fst.add
    ((measurable_fst.comp measurable_snd).max (measurable_snd.comp measurable_snd) |>.const_mul b))
  have h := hi.hasLaw_prod hw (hp.hasLaw_prod hx hy)
  have hn := (hi.comp measurable_neg (measurable_fst.neg.prodMk measurable_snd.neg)).hasLaw_prod
    (neg_law hw) ((hp.comp measurable_neg measurable_neg).hasLaw_prod (neg_law hx) (neg_law hy))
  refine (h.lintegral_comp hm.aemeasurable).trans
    ((hn.lintegral_comp hm.aemeasurable).symm.trans (lintegral_congr fun θ => ?_))
  change f (-W θ + b * max (-X θ) (-Y θ)) = _
  have hx : max (-X θ) (-Y θ) = -min (X θ) (Y θ) := by
    rcases le_total (X θ) (Y θ) with h|h
    · rw [max_eq_left (neg_le_neg h), min_eq_left h]
    rw [max_eq_right (neg_le_neg h), min_eq_right h]
  rw [hx, mul_neg, ← neg_add, he]

include hw hx hy hp hi hf he in
private theorem even_law (b : ℝ) :
    ∫⁻ θ, f (W θ + b * max (X θ) (Y θ)) ∂P =
      ∫⁻ t, f t ∂gaussianReal 0 (v + NNReal.mk (b^2) (sq_nonneg b) * 1) := by
  have left := hasLaw_gaussian_add_indep hw (hasLaw_gaussian_const_mul hx b)
    (hi.comp measurable_id (measurable_fst.const_mul b))
  have right := hasLaw_gaussian_add_indep hw (hasLaw_gaussian_const_mul hy b)
    (hi.comp measurable_id (measurable_snd.const_mul b))
  have hm := hw.aemeasurable.add ((hx.aemeasurable.max hy.aemeasurable).const_mul b)
  apply (ENNReal.mul_right_inj two_ne_zero (by simp)).mp
  rw [two_mul, two_mul]
  nth_rw 2 [reflect hw hx hy hp hi hf he b]
  nth_rw 1 [← left.lintegral_comp hf.aemeasurable]
  have hm₁ : AEMeasurable (fun θ => f (W θ + b * max (X θ) (Y θ))) P :=
    hf.comp_aemeasurable hm
  have hm₂ : AEMeasurable (fun θ => f (W θ + b * X θ)) P :=
    hf.comp_aemeasurable left.aemeasurable
  rw [← right.lintegral_comp hf.aemeasurable, ← lintegral_add_left' hm₁, ← lintegral_add_left' hm₂]
  refine lintegral_congr fun θ => ?_
  rcases le_total (X θ) (Y θ) with h|h
  · rw [max_eq_right h,min_eq_left h,add_comm]
  rw [max_eq_left h,min_eq_right h]

end Symmetry

section Factors
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y Z : Ω → ℝ} {v w u : ℝ≥0}
  (hx : HasLaw X (gaussianReal 0 v) P) (hy : HasLaw Y (gaussianReal 0 w) P)
  (hi : IndepFun X Y P)

include hx hy hi in
private theorem regroup (hz : HasLaw Z (gaussianReal 0 u) P)
    (hj : IndepFun (fun p => (X p,Y p)) Z P) :
    IndepFun X (fun p => (Y p,Z p)) P := by
  have iyz : IndepFun Y Z P := hj.comp measurable_snd measurable_id
  exact (indepFun_iff_hasLaw_prodMk_prod hx (iyz.hasLaw_prod hy hz)).mpr
    ((measurePreserving_prodAssoc _ _ _).hasLaw.comp (hj.hasLaw_prod (hi.hasLaw_prod hx hy) hz))

include hx hy hi in
private theorem linear (a b : ℝ) (hv : (u : ℝ) = a^2 * v + b^2 * w) :
    HasLaw (fun p => a * X p + b * Y p) (gaussianReal 0 u) P := by
  convert hasLaw_gaussian_add_indep (hasLaw_gaussian_const_mul hx a)
    (hasLaw_gaussian_const_mul hy b)
    (hi.comp (measurable_const_mul a) (measurable_const_mul b)) using 2
  exact NNReal.eq hv

include hx hy hi in
private theorem decorrelate (a b c d : ℝ) (h : a * c * v + b * d * w = 0) :
    IndepFun (fun p => a * X p + b * Y p) (fun p => c * X p + d * Y p) P := by
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hj : HasGaussianLaw (fun p => ((a • X + b • Y) p, (c • X + d • Y) p)) P :=
    (hi.hasGaussianLaw hx.hasGaussianLaw hy.hasGaussianLaw).map
      ((a • x + b • y).prod (c • x + d • y))
  have mx := hx.hasGaussianLaw.memLp_two
  have my := hy.hasGaussianLaw.memLp_two
  apply hj.indepFun_of_covariance_eq_zero
  rw [covariance_add_left (mx.const_smul _) (my.const_smul _)
        ((mx.const_smul _).add (my.const_smul _)),
    covariance_smul_left, covariance_smul_left,
    covariance_add_right mx (mx.const_smul _) (my.const_smul _),
    covariance_add_right my (mx.const_smul _) (my.const_smul _)]
  simp only [covariance_smul_right, covariance_self hx.aemeasurable,
    covariance_self hy.aemeasurable, hi.covariance_eq_zero mx my, hi.symm.covariance_eq_zero my mx,
    hx.variance_eq, hy.variance_eq, variance_id_gaussianReal]
  linear_combination h

/- Folding one independent coordinate preserves every even statistic of a
linear combination. Reflect the other coordinate on the negative half. -/
include hx hy hi in
private theorem folded (a b : ℝ) (hv : (u : ℝ) = a^2 * v + b^2 * w)
    {f : ℝ → ℝ} (hf : Measurable f) (he : ∀ x, f (-x) = f x) (hn : ∀ x, 0 ≤ f x) :
    ∫ p, f (a * X p + b * |Y p|) ∂P = ∫ x, f x ∂gaussianReal 0 u := by
  let F := fun x => ENNReal.ofReal (f x)
  have hm : Measurable F := hf.ennreal_ofReal
  have h := hi.hasLaw_prod hx hy
  have h' := (hi.comp measurable_neg measurable_id).hasLaw_prod (neg_law hx) hy
  have flip (d : ℝ → ℝ) (hd : Measurable d) :
      ∫⁻ p, F (a * X p + b * d (Y p)) ∂P = ∫⁻ p, F (a * -X p + b * d (Y p)) ∂P := by
    have hF : Measurable (fun t : ℝ × ℝ => F (a * t.1 + b * d t.2)) :=
      hm.comp ((measurable_fst.const_mul _).add ((hd.comp measurable_snd).const_mul _))
    exact (h.lintegral_comp hF.aemeasurable).trans (h'.lintegral_comp hF.aemeasurable).symm
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p => f (a * X p + b * |Y p|))
        (Filter.Eventually.of_forall fun _ => hn _)
        (hf.comp_aemeasurable ((hx.aemeasurable.const_mul _).add
          (hy.aemeasurable.abs.const_mul _))).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
        hf.aestronglyMeasurable]
  refine congrArg ENNReal.toReal ?_
  change (∫⁻ p, F (a * X p + b * |Y p|) ∂P) = (∫⁻ x, F x ∂gaussianReal 0 u)
  rw [← (linear hx hy hi a b hv).lintegral_comp hm.aemeasurable]
  apply (ENNReal.mul_right_inj two_ne_zero (by simp)).mp
  rw [two_mul, two_mul]
  nth_rw 1 [flip abs measurable_abs]
  have hflip : (∫⁻ p, F (a * X p + b * Y p) ∂P) = ∫⁻ p, F (a * -X p + b * Y p) ∂P :=
    flip id measurable_id
  nth_rw 1 [hflip]
  have ml : AEMeasurable (fun p => F (a * -X p + b * |Y p|)) P :=
    hm.comp_aemeasurable ((hx.aemeasurable.neg.const_mul a).add (hy.aemeasurable.abs.const_mul b))
  have mr : AEMeasurable (fun p => F (a * -X p + b * Y p)) P :=
    hm.comp_aemeasurable ((hx.aemeasurable.neg.const_mul a).add (hy.aemeasurable.const_mul b))
  rw [← lintegral_add_left' ml, ← lintegral_add_left' mr]
  refine lintegral_congr fun p => ?_
  by_cases hs : 0 ≤ Y p
  · rw [abs_of_nonneg hs]
  have e (x) : F (-x) = F x := congrArg ENNReal.ofReal (he x)
  change F (a * -X p + b * |Y p|) + F (a * X p + b * |Y p|) =
    F (a * -X p + b * Y p) + F (a * X p + b * Y p)
  rw [abs_of_neg (not_le.mp hs), add_comm, ← e (a * -X p + b * Y p), ← e (a * X p + b * Y p)]
  ring_nf

private def twoExp (t x : ℝ) : ℝ := Real.exp (t * x) + Real.exp (-t * x)

private theorem twoExp_cont (t : ℝ) : Continuous (twoExp t) := by unfold twoExp; fun_prop

private theorem twoExp_convex (t : ℝ) : ConvexOn ℝ Set.univ (twoExp t) :=
  (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ t)).add
    (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (-t)))

private theorem twoExp_even (t x : ℝ) : twoExp t (-x) = twoExp t x := by
  rw [twoExp,twoExp,mul_neg,neg_mul_neg,neg_mul,add_comm]

private theorem twoExp_nn (t x : ℝ) : 0 ≤ twoExp t x :=
  add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

private theorem twoExp_integral (u : ℝ≥0) (t : ℝ) :
    ∫ x, twoExp t x ∂gaussianReal 0 u = 2 * Real.exp (u * t^2 / 2) := by
  unfold twoExp
  rw [integral_add (integrable_exp_mul_gaussianReal _) (integrable_exp_mul_gaussianReal _)]
  have h : HasLaw id (gaussianReal 0 u) (gaussianReal 0 u) := HasLaw.id
  change mgf id (gaussianReal 0 u) t + mgf id (gaussianReal 0 u) (-t) = _
  rw [mgf_gaussianReal h,mgf_gaussianReal h,neg_sq,zero_mul,zero_mul,zero_add,two_mul]

end Factors

/- A single exponential test works for either sign, without requiring
the conditional mean to have a symmetric distribution. -/
private theorem correction_tail {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (hm : m ≤ m₀) {Z y : Ω → ℝ}
    (hz : Integrable Z ν) (hy : Measurable y)
    (he : y =ᵐ[ν] ν[Z | m]) {r t q : ℝ} (ht : 0 ≤ t)
    (hmg : ∫ x, twoExp t (Z x) ∂ν = 2 * Real.exp (q * t^2 / 2)) :
    ν {x | r < |y x|} ≤ ENNReal.ofReal (min 1 (2 * Real.exp (t * (t * q / 2 - r)))) := by
  have hi : Integrable (twoExp t ∘ Z) ν :=
    Integrable.of_integral_ne_zero (hmg.trans_ne (by positivity))
  have hj := (twoExp_convex t).map_condExp_le hm
    ((twoExp_cont t).lowerSemicontinuous.lowerSemicontinuousOn _)
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) isClosed_univ hz hi
  let s := {x | r < |y x|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hy.abs
  let c := fun _ : Ω => Real.exp (t * r)
  have H : s.indicator c ≤ᵐ[ν] ν[twoExp t ∘ Z | m] := by
    filter_upwards [he,hj] with x hx hx'
    refine le_trans ?_ hx'
    rw [Function.comp_apply, ← hx]
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem h]
      change r < |y x| at h
      rcases lt_abs.mp h with h | h
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ht)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
      rw [neg_mul,← mul_neg]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ht)
    rw [Set.indicator_of_notMem h]
    exact twoExp_nn _ _
  have hi' : Integrable (s.indicator c) ν := (integrable_const _).indicator hs
  have htail := integral_mono_ae hi' integrable_condExp H
  rw [integral_condExp hm,integral_indicator hs,setIntegral_const,smul_eq_mul] at htail
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show t * (t * q / 2 - r) = q * t^2 / 2 - t * r by ring,Real.exp_sub,
    ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  exact htail.trans hmg.le

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)
local notation "Θ" => HyperSpace H R
local notation "g" => (rttScoreGain : ℝ)
local notation "V" => (networkVariance : ℝ)

omit [DecidableEq H] support in
private theorem risk_eq (a : ℝ) :
    rttScoreRisk a = ((1 - a * pop.rtt.slope) * pop.sharedNetwork)^2 +
      (-(a * pop.rtt.slope * pop.routeRtt))^2 + (-(a * pop.rtt.logSd))^2 +
      ((1 - a * pop.rtt.slope) * pop.privateNetwork)^2 := by
  change (1 - a * pop.rtt.slope) * (1 - a * pop.rtt.slope) *
    (pop.sharedNetwork * pop.sharedNetwork + pop.privateNetwork * pop.privateNetwork) +
    a * a * (pop.rtt.slope * pop.routeRtt * (pop.rtt.slope * pop.routeRtt) +
      pop.rtt.logSd * pop.rtt.logSd) = _
  ring

omit [DecidableEq H] in
theorem risk_pos (a : ℝ) : 0 < rttScoreRisk a := by
  rw [risk_eq]
  have hd := support.positive pop.rtt.logSd (by simp [WorldPrior.positiveInputs])
  have hv := support.positive pop.privateNetwork (by simp [WorldPrior.positiveInputs])
  by_cases ha : a = 0
  · rw [ha,zero_mul,sub_zero,one_mul]
    positivity
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero (neg_ne_zero.mpr
      (mul_ne_zero ha hd.ne')))) (sq_nonneg _)

omit [DecidableEq H] in
theorem risk_difference (a : ℝ) :
    rttScoreRisk a = rttScoreRisk g + rttLogVariance * (a - g)^2 := by
  have gain : g = pop.rtt.slope * V / rttLogVariance := by
    rw [rttScoreGain,ite_eq_left (show AlgScalar.lt (s0 : ℝ) rttLogVariance = true from
      decide_eq_true rttLogVariance_pos)]
    rfl
  have eq (x : ℝ) : rttScoreRisk x =
      V - 2 * pop.rtt.slope * V * x + rttLogVariance * x^2 := by
    rw [risk_eq,rttLogVariance_eq]
    change _ = pop.sharedNetwork * pop.sharedNetwork + pop.privateNetwork * pop.privateNetwork -
      2 * pop.rtt.slope * (pop.sharedNetwork * pop.sharedNetwork + pop.privateNetwork * pop.privateNetwork) * x + _
    ring
  have hn : g * rttLogVariance = pop.rtt.slope * V := by
    rw [gain,div_mul_cancel₀ _ rttLogVariance_pos.ne']
  rw [eq,eq]
  linear_combination 2 * (a - g) * hn

/-- Estimation error of a linear readout on the propagation component
only. No sampled value of this diagnostic is available to the sender. -/
def error (i j : H) (a : ℝ) (p : U) : ℝ :=
  let θ := extractHyper p.1
  PathSample.xiPairNet θ i j -
    a * (Real.log (PathSample.baseRtt θ i j) - Real.log pop.rtt.median)


/-- Common part of the error. The private host term uses the selected
endpoint. The route and base-delay innovations enter only once. -/
private def common (z : {p : Sym2 H // ¬ p.IsDiag}) (a : ℝ) (θ : Θ) : ℝ :=
  pop.sharedNetwork * θ .xiGlobalNet - a * sharedRttLog z θ

private def commonVar (a : ℝ) : ℝ≥0 :=
  ⟨((1 - a * pop.rtt.slope) * pop.sharedNetwork)^2 +
    (-(a * pop.rtt.slope * pop.routeRtt))^2 + (-(a * pop.rtt.logSd))^2, by positivity⟩

private def loading (a : ℝ) := (1 - a * pop.rtt.slope) * pop.privateNetwork

omit [DecidableEq H] support in
private theorem common_law (z : {p : Sym2 H // ¬ p.IsDiag}) (a : ℝ) :
    HasLaw (common (R := R) z a) (gaussianReal 0 (commonVar a)) hyperMeasure := by
  convert sharedRoute_law (R := R) z ((1 - a * pop.rtt.slope) * pop.sharedNetwork)
    (-(a * pop.rtt.slope * pop.routeRtt)) (-(a * pop.rtt.logSd)) using 1
  funext θ
  unfold common sharedRttLog
  ring
  rfl

private theorem error_eq {i j : H} (h : i ≠ j) (a : ℝ) (p : U) :
    error i j a p = common (pairOf i j h) a p.1 +
      loading a * max (p.1 (.xiHostNet i)) (p.1 (.xiHostNet j)) := by
  have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  simp only [error]
  rw [network_max,baseRtt_private h,Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
  unfold common loading
  ring

omit [DecidableEq H] support in
private theorem common_measurable (z : {p : Sym2 H // ¬ p.IsDiag}) (a : ℝ) :
    Measurable (common (R := R) z a) := by
  unfold common sharedRttLog
  fun_prop

theorem error_measurable {i j : H} (h : i ≠ j) (a : ℝ) :
    Measurable (error (R := R) i j a) := by
  rw [funext (error_eq (R := R) h a)]
  refine ((common_measurable _ _).comp measurable_fst).add ?_
  fun_prop

omit [DecidableEq H] in
private theorem scale_law (a : ℝ) :
    HasLaw (fun x : ℝ => Real.sqrt (rttScoreRisk a) * x)
      (gaussianReal 0 (commonVar a + NNReal.mk ((loading a)^2) (sq_nonneg _) * 1)) γ := by
  have hl := hasLaw_gaussian_const_mul (HasLaw.id : HasLaw id γ γ) (Real.sqrt (rttScoreRisk a))
  convert hl using 2
  · rfl
  apply NNReal.eq
  simp only [NNReal.coe_add,mul_one,NNReal.coe_mk,
    Real.sq_sqrt (risk_pos a).le]
  exact (risk_eq a).symm

/-- The signed error need not be centered. Every even statistic has
the Gaussian integral at the shared kernel's scale under unifiedMeasure. -/
theorem error_even {i j : H} (h : i ≠ j) (a : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (he : ∀ x, f (-x) = f x) :
    ∫⁻ p : U, f (error i j a p) ∂μ =
      ∫⁻ x, f (Real.sqrt (rttScoreRisk a) * x) ∂γ := by
  let z := pairOf i j h
  let X (i : H) (θ : Θ) : ℝ := θ (.xiHostNet i)
  have hx (k : H) : HasLaw (X k) γ hyperMeasure := hasLaw_hyperCoord_fp (.xiHostNet k)
  have hp : IndepFun (X i) (X j) hyperMeasure :=
    iIndepFun_hyperCoords_fp.indepFun (show HyperCoord.xiHostNet i ≠ .xiHostNet j by simp [h])
  have hi : IndepFun (common z a) (fun θ => (X i θ, X j θ)) hyperMeasure :=
    (joint_private_indep (R := R) i j z).comp
      (measurable_snd.sub (measurable_fst.const_mul a)) measurable_id
  let F := fun θ : Θ => f (common z a θ + loading a * max (X i θ) (X j θ))
  have hm : Measurable F := by
    refine hf.comp ((common_measurable _ _).add ?_)
    unfold X
    fun_prop
  refine (lintegral_congr fun p => congrArg f (error_eq h a p)).trans ?_
  refine (lintegral_unified_fst hm).trans ?_
  exact (even_law (common_law z a) (hx i) (hx j) hp hi hf he (loading a)).trans
    ((scale_law a).lintegral_comp hf.aemeasurable).symm

/-- Exact population error for any zero-intercept linear gain, in
squared network-score units. This is independent of the timer's policy. -/
theorem mse {i j : H} (h : i ≠ j) (a : ℝ) :
    ∫⁻ p : U, ENNReal.ofReal ((error i j a p)^2) ∂μ =
      ENNReal.ofReal (rttScoreRisk a) := by
  rw [error_even h a (f := fun x => ENNReal.ofReal (x^2)) (by fun_prop)
    (fun x => by rw [neg_sq])]
  simp_rw [mul_pow,Real.sq_sqrt (risk_pos a).le, ENNReal.ofReal_mul (risk_pos a).le]
  have hl : MemLp (fun x : ℝ => x) 2 γ := memLp_id_gaussianReal 2
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hl.integrable_sq
      (Filter.Eventually.of_forall fun (x : ℝ) => sq_nonneg x), integral_sq_gaussianReal]
  norm_num


/-- The coefficient used by the sender minimizes squared error among
linear estimates of the form a times log(base RTT / prior median). -/
theorem best_linear {i j : H} (h : i ≠ j) (a : ℝ) :
    ∫⁻ p : U, ENNReal.ofReal ((error i j g p)^2) ∂μ ≤
      ∫⁻ p : U, ENNReal.ofReal ((error i j a p)^2) ∂μ := by
  rw [mse h g, mse h a, risk_difference a]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
    (mul_nonneg rttLogVariance_pos.le (sq_nonneg _)))

omit pop support in
private theorem outside_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (r : ℝ) {u : Ω → ℝ} (hu : Measurable u) :
    P {x | r < |u x|} = ∫⁻ x, (if r < |u x| then 1 else 0) ∂P := by
  rw [← setLIntegral_one, ← lintegral_indicator (measurableSet_lt measurable_const hu.abs)]
  exact lintegral_congr fun x => by simp only [Set.indicator, Set.mem_ofPred_eq]

omit pop support in
private theorem two_sided (r σ : ℝ) (hs : 0 < σ) :
    γ {x : ℝ | r < |σ * x|} ≤
      ENNReal.ofReal (normalCdfUpper Real.pi (-r / σ) + normalCdfUpper Real.pi (-r / σ)) := by
  let z := -r / σ
  have hn : HasLaw (fun x : ℝ => -x) γ γ := neg_law HasLaw.id
  have he : γ {x : ℝ | -x ≤ z} = γ (Set.Iic z) := by
    exact hn.measure_eq (p := fun x => x ≤ z) measurableSet_Iic
  have sub : {x : ℝ | r < |σ * x|} ⊆ Set.Iic z ∪ {x : ℝ | -x ≤ z} := by
    intro x hx
    change r < |σ * x| at hx
    rcases lt_abs.mp hx with h | h
    · right
      change -x ≤ -r / σ
      rw [le_div_iff₀ hs]
      linarith only [h]
    · left
      change x ≤ -r / σ
      rw [le_div_iff₀ hs]
      linarith only [h]
  refine (measure_mono sub).trans ((measure_union_le ..).trans ?_)
  rw [he, normalCdfUpper_real]
  have hh := standardNormalMass_le_komatsu z
  have hp := (standardNormalMass_nonneg z).trans hh
  have hu := ENNReal.ofReal_le_ofReal hh
  rw [standardNormalMass,ofReal_measureReal] at hu
  rw [ENNReal.ofReal_add hp hp]
  exact add_le_add hu hu

/-- A single prior draw fixes the route contribution for every later
decision on this path. Dynamic measurement error is accounted separately. -/
theorem error_tail {i j : H} (h : i ≠ j) (r : ℝ) :
    μ {p | r < |error i j g p|} ≤ ENNReal.ofReal (rttScoreTail Real.pi r) := by
  let σ := Real.sqrt (rttScoreRisk g)
  let u := normalCdfUpper Real.pi (-r / σ)
  let f := fun x : ℝ => if r < |x| then (1 : ℝ≥0∞) else 0
  have hf : Measurable f := Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
    measurable_const measurable_const
  change _ ≤ ENNReal.ofReal (min 1 (u + u))
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  rw [outside_eq r (error_measurable h g)]
  refine (error_even h g hf (fun x => by simp only [f, abs_neg])).le.trans ?_
  exact (outside_eq r (measurable_id'.const_mul σ)).symm.le.trans
    (two_sided r σ (Real.sqrt_pos.mpr (risk_pos g)))

section Posterior
local notation "β" => pop.rtt.slope
local notation "k" => (rttAverageGain : ℝ)
local notation "W" => (rttAverageVar : ℝ)
local notation "J" => (rttNoiseVar : ℝ)
local notation "Vₘ" => (rttAverageLogVar : ℝ)
local notation "Q" => (rttPosteriorGap : ℝ)
local notation "L" => (rttInformedRisk : ℝ)

section Scales
omit [DecidableEq H] support

private def halfVar : ℝ≥0 := ⟨pop.privateNetwork^2 / 2, by positivity⟩

private theorem average_eq : W = pop.sharedNetwork^2 + (halfVar : ℝ) := by
  change pop.sharedNetwork * pop.sharedNetwork + pop.privateNetwork * pop.privateNetwork / (1 + 1)
    = _ + pop.privateNetwork^2 / 2
  ring

private theorem noise_eq : J = (β * pop.routeRtt)^2 + pop.rtt.logSd^2 := by
  simp only [sq]
  rfl

private theorem log_eq : Vₘ = β^2 * W + J := by
  rw [sq]
  rfl

private theorem gap_eq : Q = (k - g)^2 * Vₘ + (1 - g * β)^2 * (halfVar : ℝ) := by
  change (k - g) * (k - g) * Vₘ + (1 - g * β) * (1 - g * β) *
    (pop.privateNetwork * pop.privateNetwork / (1 + 1)) = _ + _ * (pop.privateNetwork^2 / 2)
  ring

private theorem average_nn : 0 ≤ W := by rw [average_eq]; positivity
private theorem noise_nn : 0 ≤ J := by rw [noise_eq]; positivity
private theorem log_nn : 0 ≤ Vₘ := by
  rw [log_eq]
  exact add_nonneg (mul_nonneg (sq_nonneg _) average_nn) noise_nn

private def avgVar : ℝ≥0 := ⟨W, average_nn⟩
private def noiseVar : ℝ≥0 := ⟨J, noise_nn⟩
private def logVar : ℝ≥0 := ⟨Vₘ, log_nn⟩
private def excessVar : ℝ≥0 := ⟨Q, by
  rw [gap_eq]
  exact add_nonneg (mul_nonneg (sq_nonneg _) log_nn) (by positivity)⟩
private def floorVar : ℝ≥0 := ⟨L, div_nonneg (mul_nonneg average_nn noise_nn) log_nn⟩

include support in
private theorem log_pos : 0 < Vₘ := by
  have hd := support.positive pop.rtt.logSd (by simp [WorldPrior.positiveInputs])
  rw [log_eq, noise_eq]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) average_nn)
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd))

include support in
private theorem normal_eq : k * Vₘ = β * W :=
  div_mul_cancel₀ _ log_pos.ne'

include support in
private theorem floor_eq : L = (1 - k * β)^2 * W + (-k)^2 * J := by
  have hn := normal_eq
  rw [log_eq] at hn
  have he : L = W - k * β * W := by
    change W * J / Vₘ = _
    rw [div_eq_iff log_pos.ne', log_eq]
    linear_combination W * β * hn
  rw [he]
  linear_combination -k * hn

include support in
/-- Exact split of the linear readout's error. The lower term remains
even if the contrast between the endpoints is revealed. -/
theorem risk_split : rttScoreRisk g = L + Q := by
  have hn := normal_eq
  rw [log_eq,average_eq,noise_eq] at hn
  rw [risk_eq, floor_eq, gap_eq, log_eq, average_eq, noise_eq]
  rw [show (halfVar : ℝ) = pop.privateNetwork^2 / 2 from rfl] at hn ⊢
  linear_combination 2 * (g - k) * hn

end Scales

section Coordinates
omit [DecidableEq H] support
private def contrast (i j : H) (θ : Θ) : ℝ :=
  pop.privateNetwork / 2 * θ (.xiHostNet i) + -(pop.privateNetwork / 2) * θ (.xiHostNet j)

private def average (i j : H) (θ : Θ) : ℝ :=
  pop.privateNetwork / 2 * θ (.xiHostNet i) + pop.privateNetwork / 2 * θ (.xiHostNet j) +
    pop.sharedNetwork * θ .xiGlobalNet

private def noise (z : {p : Sym2 H // ¬ p.IsDiag}) (θ : Θ) : ℝ :=
  β * pop.routeRtt * θ (.xiPairRoute z) + pop.rtt.logSd * θ (.pairBaseRttG z)

private theorem endpoints {i j : H} (h : i ≠ j) :
    HasLaw (contrast (R := R) i j) (gaussianReal 0 halfVar) hyperMeasure ∧
    HasLaw (average (R := R) i j) (gaussianReal 0 avgVar) hyperMeasure ∧
    IndepFun (contrast (R := R) i j) (average i j) hyperMeasure := by
  let X (i : H) (θ : Θ) : ℝ := θ (.xiHostNet i)
  let a := pop.privateNetwork / 2
  let F (θ : Θ) := a * X i θ + a * X j θ
  let S (θ : Θ) := pop.sharedNetwork * θ .xiGlobalNet
  have hx (l : H) : HasLaw (X l) γ hyperMeasure := hasLaw_hyperCoord_fp (.xiHostNet l)
  have hp : IndepFun (X i) (X j) hyperMeasure :=
    iIndepFun_hyperCoords_fp.indepFun (show HyperCoord.xiHostNet i ≠ .xiHostNet j by simp [h])
  have hd : HasLaw (contrast (R := R) i j) (gaussianReal 0 halfVar) hyperMeasure :=
    linear (hx i) (hx j) hp a (-a) (by
      change pop.privateNetwork^2 / 2 = a^2 * 1 + (-a)^2 * 1
      unfold a
      ring)
  have hf : HasLaw F (gaussianReal 0 halfVar) hyperMeasure :=
    linear (hx i) (hx j) hp a a (by
      change pop.privateNetwork^2 / 2 = a^2 * 1 + a^2 * 1
      unfold a
      ring)
  have hs := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) .xiGlobalNet)
    pop.sharedNetwork
  have hdf : IndepFun (contrast i j) F hyperMeasure :=
    decorrelate (hx i) (hx j) hp a (-a) a a (by ring)
  have hi : IndepFun (fun θ => (contrast i j θ,F θ)) S hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiHostNet i,.xiHostNet j}) (T := {.xiGlobalNet})
      (by simp)
      (f' := fun f => (a * f ⟨.xiHostNet i,by simp⟩ + -a * f ⟨.xiHostNet j,by simp⟩,
        a * f ⟨.xiHostNet i,by simp⟩ + a * f ⟨.xiHostNet j,by simp⟩))
      (g' := fun f => pop.sharedNetwork * f ⟨.xiGlobalNet,by simp⟩)
      (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
  have hfs : IndepFun F S hyperMeasure := hi.comp measurable_snd measurable_id
  refine ⟨hd, ?_, (regroup hd hf hdf hs hi).comp measurable_id (measurable_fst.add measurable_snd)⟩
  convert hasLaw_gaussian_add_indep hf hs hfs using 2
  · rfl
  apply NNReal.eq
  change W = (halfVar : ℝ) + pop.sharedNetwork^2 * 1
  rw [average_eq, mul_one, add_comm]

private theorem route (i j : H) (z : {p : Sym2 H // ¬ p.IsDiag}) :
    HasLaw (noise (R := R) z) (gaussianReal 0 noiseVar) hyperMeasure ∧
    IndepFun (fun θ : Θ => (contrast i j θ,average i j θ)) (noise z) hyperMeasure := by
  constructor
  · exact linear (hasLaw_hyperCoord_fp (.xiPairRoute z)) (hasLaw_hyperCoord_fp (.pairBaseRttG z))
      (iIndepFun_hyperCoords_fp.indepFun (by simp)) (β * pop.routeRtt) pop.rtt.logSd
      (by change J = _ * 1 + _ * 1; rw [noise_eq,mul_one,mul_one])
  exact indepFun_hyper_of_disjoint
    (S := {.xiHostNet i,.xiHostNet j,.xiGlobalNet}) (T := {.xiPairRoute z,.pairBaseRttG z})
    (by simp)
    (f' := fun f =>
      (pop.privateNetwork / 2 * f ⟨.xiHostNet i,by simp⟩ +
        -(pop.privateNetwork / 2) * f ⟨.xiHostNet j,by simp⟩,
       pop.privateNetwork / 2 * f ⟨.xiHostNet i,by simp⟩ +
        pop.privateNetwork / 2 * f ⟨.xiHostNet j,by simp⟩ + pop.sharedNetwork * f ⟨.xiGlobalNet,by simp⟩))
    (g' := fun f => β * pop.routeRtt * f ⟨.xiPairRoute z,by simp⟩ +
      pop.rtt.logSd * f ⟨.pairBaseRttG z,by simp⟩)
    (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)

end Coordinates

/-- Information benchmark. Only the centered log of the propagation
round trip, without queueing or sampling noise, is revealed. -/
def logBase (i j : H) (p : U) : ℝ :=
  Real.log (PathSample.baseRtt (extractHyper p.1) i j) - Real.log pop.rtt.median

abbrev baseInfo (i j : H) : MeasurableSpace U :=
  MeasurableSpace.comap (logBase i j) inferInstance

omit support in
theorem baseInfo_le (i j : H) : baseInfo (R := R) i j ≤ (inferInstance : MeasurableSpace U) :=
  measurable_iff_comap_le.mp
    ((Real.measurable_log.comp (measurable_baseRtt i j)).sub_const _)

/-- The full-prior Bayes prediction error correction for this observation.
This diagnostic never enters an observation, state update or decision. -/
def correction (i j : H) : U → ℝ := μ[error i j g | baseInfo i j]

def posterior (i j : H) (p : U) : ℝ := g * logBase i j p + correction i j p

/- An extra observation of the signed endpoint contrast D leaves a
Gaussian linear regression in M, with independent innovation G. -/
private structure Components (i j : H) where
  G : U → ℝ
  M : U → ℝ
  D : U → ℝ
  mg : Measurable G
  hg : HasLaw G (gaussianReal 0 floorVar) μ
  hm : HasLaw M (gaussianReal 0 logVar) μ
  hd : HasLaw D (gaussianReal 0 halfVar) μ
  imd : IndepFun M D μ
  ig : IndepFun G (fun p => (M p,D p)) μ
  observation (p) : logBase i j p = M p + β * |D p|
  latent (p) : PathSample.xiPairNet (extractHyper p.1) i j = G p + k * M p + |D p|

omit [DecidableEq H] in
private theorem max_eq (i j : H) (θ : Θ) :
    PathSample.xiPairNet (extractHyper θ) i j = average i j θ + |contrast i j θ| := by
  have hp := support.positive pop.privateNetwork (by simp [WorldPrior.positiveInputs])
  rw [network_max]
  unfold contrast average
  rw [show pop.privateNetwork / 2 * θ (.xiHostNet i) + -(pop.privateNetwork / 2) * θ (.xiHostNet j)
      = pop.privateNetwork / 2 * (θ (.xiHostNet i) - θ (.xiHostNet j)) by ring,
    abs_mul,abs_of_pos (half_pos hp)]
  rcases le_total (θ (.xiHostNet i)) (θ (.xiHostNet j)) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

private theorem signal_eq {i j : H} (h : i ≠ j) (p : U) :
    logBase i j p = β * average i j p.1 + noise (pairOf i j h) p.1 + β * |contrast i j p.1| := by
  have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  have hw := max_eq i j p.1
  rw [network_max] at hw
  rw [logBase,baseRtt_private h,Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
  unfold sharedRttLog noise
  linear_combination β * hw

private theorem decompose {i j : H} (h : i ≠ j) : Nonempty (Components (R := R) i j) := by
  let A := average (R := R) i j
  let D := contrast (R := R) i j
  let N := noise (R := R) (pairOf i j h)
  let M := fun θ => β * A θ + 1 * N θ
  let G := fun θ => (1 - k * β) * A θ + -k * N θ
  obtain ⟨hd,ha,hda⟩ := endpoints (R := R) h
  obtain ⟨hn,hjoint⟩ := route (R := R) i j (pairOf i j h)
  have han : IndepFun A N hyperMeasure := hjoint.comp measurable_snd measurable_id
  have hm : HasLaw M (gaussianReal 0 logVar) hyperMeasure :=
    linear ha hn han β 1 (by rw [one_pow,one_mul]; exact log_eq)
  have hg : HasLaw G (gaussianReal 0 floorVar) hyperMeasure :=
    linear ha hn han (1 - k * β) (-k) floor_eq
  have hgm : IndepFun G M hyperMeasure := by
    refine decorrelate ha hn han _ _ _ _ ?_
    change (1 - k * β) * β * W + -k * 1 * J = 0
    have he := normal_eq
    rw [log_eq] at he
    linear_combination -he
  have hpair : IndepFun (fun θ => (G θ,M θ)) D hyperMeasure :=
    ((regroup hd ha hda hn hjoint).comp measurable_id
      (show Measurable (fun x : ℝ × ℝ =>
        ((1 - k * β) * x.1 + -k * x.2, β * x.1 + 1 * x.2)) by fun_prop)).symm
  have hmd : IndepFun M D hyperMeasure := hpair.comp measurable_snd measurable_id
  have hf : HasLaw Prod.fst hyperMeasure μ :=
    ⟨measurable_fst.aemeasurable,measurePreserving_fst.map_eq⟩
  have hg' := hg.comp hf
  have hm' := hm.comp hf
  have hd' := hd.comp hf
  have hmd' := (hmd.hasLaw_prod hm hd).comp hf
  refine ⟨⟨G ∘ Prod.fst,M ∘ Prod.fst,D ∘ Prod.fst,?_,hg',hm',hd',
    (indepFun_iff_hasLaw_prodMk_prod hm' hd').mpr hmd',
    (indepFun_iff_hasLaw_prodMk_prod hg' hmd').mpr
      (((regroup hg hm hgm hd hpair).hasLaw_prod hg (hmd.hasLaw_prod hm hd)).comp hf),?_,?_⟩⟩
  · unfold G A N average noise
    fun_prop
  · intro p
    simpa only [Function.comp_apply,M,one_mul] using signal_eq h p
  intro p
  rw [max_eq]
  simp only [Function.comp_apply, G, M, A, D]
  ring

section Calculations
variable {i j : H}
omit support

private def Components.predictable (s : Components (R := R) i j) (p : U) : ℝ :=
  (k - g) * s.M p + (1 - g * β) * |s.D p|

private theorem Components.error_split (s : Components (R := R) i j) :
    error i j g = s.G + s.predictable := by
  funext p
  change PathSample.xiPairNet (extractHyper p.1) i j - g * logBase i j p = s.G p + s.predictable p
  rw [s.latent,s.observation,Components.predictable]
  ring

private theorem Components.predictable_memLp (s : Components (R := R) i j) :
    MemLp s.predictable 2 μ :=
  (s.hm.hasGaussianLaw.memLp_two.const_smul (k - g)).add
    (s.hd.hasGaussianLaw.memLp_two.abs.const_smul (1 - g * β))

private theorem Components.linear_memLp (s : Components (R := R) i j) :
    MemLp (fun p : U => g * logBase i j p) 2 μ := by
  simp_rw [s.observation]
  exact (s.hm.hasGaussianLaw.memLp_two.add
    (s.hd.hasGaussianLaw.memLp_two.abs.const_smul β)).const_smul g

private theorem Components.error_memLp (s : Components (R := R) i j) :
    MemLp (error (R := R) i j g) 2 μ := by
  rw [s.error_split]
  exact s.hg.hasGaussianLaw.memLp_two.add s.predictable_memLp

private theorem Components.correction_eq (s : Components (R := R) i j) :
    correction i j =ᵐ[μ] μ[s.predictable | baseInfo i j] := by
  have hi : IndepFun s.G (logBase i j) μ := by
    rw [funext s.observation]
    exact s.ig.comp measurable_id (measurable_fst.add (measurable_snd.abs.const_mul β))
  have hz := condExp_indep_eq («μ» := μ) (measurable_iff_comap_le.mp s.mg)
    (baseInfo_le i j) (comap_measurable s.G).stronglyMeasurable hi
  rw [s.hg.integral_eq,integral_id_gaussianReal] at hz
  rw [correction,s.error_split]
  refine (condExp_add (s.hg.hasGaussianLaw.memLp_two.integrable (by norm_num))
    (s.predictable_memLp.integrable (by norm_num)) _).trans ?_
  filter_upwards [hz] with p hp
  rw [Pi.add_apply,hp,zero_add]

private theorem Components.predictable_even (s : Components (R := R) i j)
    {f : ℝ → ℝ} (hf : Measurable f)
    (he : ∀ x, f (-x) = f x) (hn : ∀ x, 0 ≤ f x) :
    ∫ p, f (s.predictable p) ∂μ = ∫ x, f x ∂gaussianReal 0 excessVar :=
  folded (u := excessVar) s.hm s.hd s.imd (k - g) (1 - g * β) gap_eq hf he hn

private theorem Components.correction_sq (s : Components (R := R) i j) :
    ∫ p : U, (correction i j p)^2 ∂μ ≤ Q := by
  have he := projection_squaredLoss (baseInfo_le i j) s.predictable_memLp
    (stronglyMeasurable_const (b := (0 : ℝ))) (memLp_const _)
  have hs : squaredLoss μ s.predictable (fun _ => 0) = Q := by
    simp only [squaredLoss, sub_zero]
    rw [s.predictable_even (f := fun x => x^2) (by fun_prop) neg_sq sq_nonneg]
    have hv := variance_eq_integral («μ» := gaussianReal 0 excessVar) measurable_id'.aemeasurable
    simp only [integral_id_gaussianReal,sub_zero] at hv
    exact hv.symm.trans (variance_id_gaussianReal («μ» := 0) (v := excessVar))
  rw [← hs,he]
  refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
  unfold squaredLoss
  exact le_of_eq (integral_congr_ae (s.correction_eq.mono fun p hp => by simp only [hp,sub_zero]))

end Calculations

/-- The latent score being estimated. This is an analysis target only. -/
def score (i j : H) (p : U) : ℝ := PathSample.xiPairNet (extractHyper p.1) i j

private theorem score_memLp {i j : H} (h : i ≠ j) : MemLp (score (R := R) i j) 2 μ := by
  obtain ⟨s⟩ := decompose (R := R) h
  have he : error (R := R) i j g + (fun p => g * logBase i j p) = score i j := by
    funext p
    exact sub_add_cancel (score i j p) (g * logBase i j p)
  rw [← he]
  exact s.error_memLp.add s.linear_memLp

omit support in
private theorem measurable_linear (i j : H) :
    StronglyMeasurable[baseInfo i j] (fun p : U => g * logBase i j p) :=
  ((comap_measurable _).const_mul g).stronglyMeasurable

/-- The reference readout really is the conditional mean under the
unconditional world law for the stated information. -/
theorem posterior_eq {i j : H} (h : i ≠ j) :
    posterior i j =ᵐ[μ] μ[score i j | baseInfo i j] := by
  obtain ⟨s⟩ := decompose (R := R) h
  have hz := s.linear_memLp.integrable (by norm_num)
  have he := condExp_sub ((score_memLp h).integrable (by norm_num)) hz (baseInfo i j)
  rw [condExp_of_stronglyMeasurable (baseInfo_le i j) (measurable_linear i j) hz] at he
  filter_upwards [he] with p hp
  change correction i j p = μ[score i j | baseInfo i j] p - g * logBase i j p at hp
  rw [posterior,hp,add_sub_cancel]

/-- Price an arbitrary square-integrable nonlinear estimate using only
the base RTT. The second term is its exact excess over the posterior. -/
theorem posterior_projection {i j : H} (h : i ≠ j) {y : U → ℝ}
    (hy : StronglyMeasurable[baseInfo i j] y) (hy₂ : MemLp y 2 μ) :
    squaredLoss μ (score i j) y = squaredLoss μ (score i j) (posterior i j) +
      squaredLoss μ (posterior i j) y := by
  rw [projection_squaredLoss (baseInfo_le i j) (score_memLp h) hy hy₂]
  unfold squaredLoss
  have he := posterior_eq (R := R) h
  exact congrArg₂ (· + ·) (integral_congr_ae (he.mono fun p hp => by simp only [hp]))
    (integral_congr_ae (he.mono fun p hp => by simp only [hp]))

/-- The sender's population projection loses at most the shared kernel
quantity to the best measurable readout of the exact base round trip.
This statement does not assume a Gaussian law for the endpoint maximum. -/
theorem posterior_gap {i j : H} (h : i ≠ j) :
    rttScoreRisk g = squaredLoss μ (score i j) (posterior i j) +
      (∫ p : U, (correction i j p)^2 ∂μ) ∧ (∫ p : U, (correction i j p)^2 ∂μ) ≤ Q := by
  obtain ⟨s⟩ := decompose (R := R) h
  refine ⟨?_,s.correction_sq⟩
  have he := mse (R := R) h g
  rw [← ofReal_integral_eq_lintegral_ofReal s.error_memLp.integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at he
  have he' : squaredLoss μ (score i j) (fun p => g * logBase i j p) = rttScoreRisk g :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (risk_pos g).le).mp he
  rw [← he',posterior_projection h (measurable_linear i j) s.linear_memLp]
  refine congrArg (_ + ·) (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
  simp only [posterior,add_sub_cancel_left]

/-- Lower bound for all square-integrable predictors from the same scalar
observation, including the optimal nonlinear predictor. -/
theorem risk_floor {i j : H} (h : i ≠ j) {y : U → ℝ}
    (hy : StronglyMeasurable[baseInfo i j] y) (hy₂ : MemLp y 2 μ) :
    L ≤ squaredLoss μ (score i j) y := by
  obtain ⟨he,hq⟩ := posterior_gap (R := R) h
  rw [risk_split] at he
  rw [posterior_projection h hy hy₂]
  refine le_trans ?_ (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))
  linarith only [he,hq]

/-- Exponential tail of the excess over the posterior, without
independence assumptions on the timers or the measurement policy. -/
theorem posterior_tail {i j : H} (h : i ≠ j) (r t : ℝ) (ht : 0 ≤ t) :
    μ {p | r < |correction i j p|} ≤ ENNReal.ofReal (rttPosteriorTail r t) := by
  obtain ⟨s⟩ := decompose (R := R) h
  have hm := baseInfo_le (R := R) i j
  have hy : Measurable (correction (R := R) i j) :=
    stronglyMeasurable_condExp.measurable.mono hm le_rfl
  change _ ≤ ENNReal.ofReal (min 1 ((1 + 1) * Real.exp (t * (t * Q / (1 + 1) - r))))
  rw [one_add_one_eq_two]
  exact correction_tail (r := r) (q := Q) hm (s.predictable_memLp.integrable (by norm_num)) hy
    s.correction_eq ht ((s.predictable_even (twoExp_cont t).measurable (twoExp_even t)
      (twoExp_nn t)).trans (twoExp_integral excessVar t))

end Posterior

section Network
open Unisono.Spec.CodedTransport
variable (dep : Deployment H R)

/-- Count remote speakers. No independence between paths is required. -/
def remoteSpeakers : Finset (Fin R) :=
  univ.filter fun r => dep.host r ≠ dep.sender

def outside (radius : ℝ) : Set U :=
  ⋃ r ∈ remoteSpeakers dep, {p | radius < |error dep.sender (dep.host r) g p|}

def tail (radius : ℝ) : ℝ :=
  min 1 ((remoteSpeakers dep).card * rttScoreTail Real.pi radius)

omit pop support in
private theorem remote {r : Fin R} (hr : r ∈ remoteSpeakers dep) : dep.sender ≠ dep.host r :=
  ((mem_filter.mp hr).2).symm

theorem measurable_outside (radius : ℝ) : MeasurableSet (outside dep radius) := by
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun hr =>
    measurableSet_lt measurable_const (error_measurable (R := R) (remote dep hr) g).abs

/-- Simultaneous full-prior bound. A local speaker incurs zero route
charge. Multiple speakers can share a host, route or network innovation. -/
theorem outside_le (radius : ℝ) : μ (outside dep radius) ≤ ENNReal.ofReal (tail dep radius) := by
  rw [tail, ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  refine le_min prob_le_one ((measure_biUnion_finset_le _ _).trans ?_)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun r hr => error_tail (R := R) (remote dep hr) radius

/-- Full-prior correction to a base-RTT projection, shared by all timer
decisions. It only compares the two estimates, without charging the
remaining uncertainty of the network score a second time. -/
def posteriorOutside (radius : ℝ) : Set U :=
  ⋃ r ∈ remoteSpeakers dep, {p | radius < |correction dep.sender (dep.host r) p|}

def posteriorTail (radius tilt : ℝ) : ℝ :=
  min 1 ((remoteSpeakers dep).card * rttPosteriorTail radius tilt)

omit support in
private theorem measurable_posteriorOutside (radius : ℝ) :
    MeasurableSet (posteriorOutside dep radius) := by
  refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => ?_
  have hm := baseInfo_le (R := R) dep.sender (dep.host r)
  exact measurableSet_lt measurable_const
    (stronglyMeasurable_condExp.measurable.mono hm le_rfl).abs

theorem posteriorOutside_le (radius tilt : ℝ) (ht : 0 ≤ tilt) :
    μ (posteriorOutside dep radius) ≤ ENNReal.ofReal (posteriorTail dep radius tilt) := by
  rw [posteriorTail, ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  refine le_min prob_le_one ((measure_biUnion_finset_le _ _).trans ?_)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun r hr => posterior_tail (R := R) (remote dep hr) radius tilt ht

omit support in
private theorem measurement (i j : H) (x obs : ℝ) (p : U) :
    |x - rttNetworkScore obs| ≤ |x - g * logBase i j p| +
      |g| * |Real.log obs - Real.log (PathSample.baseRtt (extractHyper p.1) i j)| := by
  rw [← abs_mul]
  have he : x - rttNetworkScore obs = (x - g * logBase i j p) -
      g * (Real.log obs - Real.log (PathSample.baseRtt (extractHyper p.1) i j)) := by
    change x - g * (Real.log obs - Real.log pop.rtt.median) = _
    unfold logBase
    ring
  rw [he]
  exact abs_sub _ _

omit support in
/-- Transfer the population estimate to any measurement. This is a
pathwise statement, so obtaining the minimum by adaptive probing is allowed. -/
theorem observation_error (i j : H) (obs : ℝ) (p : U) :
    let θ := extractHyper p.1
    |PathSample.xiPairNet θ i j - rttNetworkScore obs| ≤
      |error i j g p| + |g| * |Real.log obs - Real.log (PathSample.baseRtt θ i j)| := by
  exact measurement i j _ obs p

open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
variable [Fintype H] (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

/-- Same post-step edge state and readout as timerRows, including the
population default when the sender has no observation of the host. -/
def timerRtt (b : ℕ) (r : Fin R) (p : U) : ℝ :=
  let st := Timer.retained dep la c (kn := kn) (Timer.view dep la c hk b p)
  forecastRtt kn st.2.edges (dep.host r)

theorem measurable_timerRtt (b : ℕ) (r : Fin R) : Measurable (timerRtt dep la c hk b r) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have ht := measurable_tightState (AlgConfig.ofDeployment dep)
    (tightParamsOfDeployment dep la c kn) dep.sender
  exact measurable_forecastRtt kn (ht.comp (Timer.measurable_view dep la c hk b).snd) (dep.host r)

/-- Band for the actual sender readout, including its fallback. The
target is either the network score or its base-RTT conditional mean.
The band keeps the logged measurement error at each decision. -/
def inBand (target : H → H → U → ℝ) (b : ℕ) (radius : ℝ) : Set U :=
  ⋂ r ∈ remoteSpeakers dep, {p |
    let θ := extractHyper p.1
    let obs := timerRtt dep la c hk b r p
    |target dep.sender (dep.host r) p - rttNetworkScore obs| ≤
      radius + |g| * |Real.log obs - Real.log (PathSample.baseRtt θ dep.sender (dep.host r))|}

abbrev covered := inBand dep la c hk score
abbrev posteriorCovered := inBand dep la c hk posterior

private theorem measurable_inBand (target : H → H → U → ℝ) (hm : ∀ i j, Measurable (target i j))
    (b : ℕ) (radius : ℝ) : MeasurableSet (inBand dep la c hk target b radius) := by
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
  have ho := Real.measurable_log.comp (measurable_timerRtt dep la c hk b r)
  have hb := Real.measurable_log.comp (measurable_baseRtt (R := R) dep.sender (dep.host r))
  have hr : Measurable fun p => rttNetworkScore (timerRtt dep la c hk b r p) :=
    measurable_const.mul (ho.sub_const _)
  exact measurableSet_le ((hm _ _).sub hr).abs (measurable_const.add ((ho.sub hb).abs.const_mul _))

theorem measurable_covered (b : ℕ) (radius : ℝ) :
    MeasurableSet (covered dep la c hk b radius) := by
  refine measurable_inBand dep la c hk score (fun i j => ?_) b radius
  change Measurable (fun p : U => PathSample.xiPairNet (extractHyper p.1) i j)
  simp_rw [network_max]
  fun_prop

theorem measurable_posteriorCovered (b : ℕ) (radius : ℝ) :
    MeasurableSet (posteriorCovered dep la c hk b radius) := by
  refine measurable_inBand dep la c hk posterior (fun i j => ?_) b radius
  have hm := baseInfo_le (R := R) i j
  exact (((measurable_linear i j).measurable.add
    stronglyMeasurable_condExp.measurable).mono hm le_rfl)

theorem covered_of_inside (radius : ℝ) {p : U} (hp : p ∉ outside dep radius) (b : ℕ) :
    p ∈ covered dep la c hk b radius := by
  refine Set.mem_iInter.mpr fun r => Set.mem_iInter.mpr fun hr => ?_
  have he : |error dep.sender (dep.host r) g p| ≤ radius :=
    le_of_not_gt fun h => hp (Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨hr,h⟩⟩)
  exact (observation_error dep.sender (dep.host r) (timerRtt dep la c hk b r p) p).trans
    (add_le_add he le_rfl)

/-- Simultaneous guarantee for the implemented readout at every timer
over an unbounded run. The observation contribution is left explicit. -/
theorem ever_uncovered (radius : ℝ) :
    μ {p | ∃ b, p ∉ covered dep la c hk b radius} ≤ ENNReal.ofReal (tail dep radius) := by
  refine (measure_mono ?_).trans (outside_le dep radius)
  rintro p ⟨b, hb⟩
  exact of_not_not fun hp => hb (covered_of_inside dep la c hk radius hp b)

private theorem posteriorCovered_of_inside (radius : ℝ) {p : U}
    (hp : p ∉ posteriorOutside dep radius) (b : ℕ) :
    p ∈ posteriorCovered dep la c hk b radius := by
  refine Set.mem_iInter.mpr fun r => Set.mem_iInter.mpr fun hr => ?_
  have he : |correction dep.sender (dep.host r) p| ≤ radius :=
    le_of_not_gt fun h => hp (Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨hr,h⟩⟩)
  refine (measurement dep.sender (dep.host r) (posterior dep.sender (dep.host r) p)
    (timerRtt dep la c hk b r p) p).trans (add_le_add ?_ le_rfl)
  rwa [posterior,add_sub_cancel_left]

/-- Compare the actual logged readout to the conditional mean based on
propagation. For every handover the measurement contribution stays in
the band. Only the correction for nonlinearity enters this probability. -/
theorem posterior_ever_uncovered (radius tilt : ℝ) (ht : 0 ≤ tilt) :
    μ {p | ∃ b, p ∉ posteriorCovered dep la c hk b radius} ≤
      ENNReal.ofReal (posteriorTail dep radius tilt) := by
  refine (measure_mono ?_).trans (posteriorOutside_le dep radius tilt ht)
  rintro p ⟨b,hb⟩
  exact of_not_not fun hp => hb (posteriorCovered_of_inside dep la c hk radius hp b)

/-- Retain the exact clipped timer margins on decisions whose actual
readout lies within the stated band on every remote path. -/
def keptFor (band : ℕ → Set U) (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (∑ j ∈ range B, (band j).indicator
    (Timer.allowance dep la c hk j (Timer.exposure dep kn B α)) p) ∂μ

def kept (B : ℕ) (α : ℝ≥0) (radius : ℝ) : ℝ≥0∞ :=
  keptFor dep la c hk (fun b => covered dep la c hk b radius) B α

def posteriorKept (B : ℕ) (α : ℝ≥0) (radius : ℝ) : ℝ≥0∞ :=
  keptFor dep la c hk (fun b => posteriorCovered dep la c hk b radius) B α

private theorem risk_band (B : ℕ) (α : ℝ≥0) (band : ℕ → Set U) {bad : Set U} {q : ℝ}
    (hm : MeasurableSet bad) (ht : μ bad ≤ ENNReal.ofReal q)
    (inside : ∀ {p}, p ∉ bad → ∀ b, p ∈ band b) :
    ∑ j ∈ range B, Timer.risk dep la c hk j (Timer.exposure dep kn B α) ∈
      Set.Icc (keptFor dep la c hk band B α) (keptFor dep la c hk band B α +
        ENNReal.ofReal (α * ((c.missed : ℝ) * dep.rate)) * ENNReal.ofReal q) := by
  let price := (c.missed : ℝ) * dep.rate
  let cap := ENNReal.ofReal (α * price)
  let f := (bad).indicator (fun _ => cap)
  let e := Timer.exposure dep kn B α
  have hf : Measurable f := measurable_const.indicator hm
  have hc : ∫⁻ p, f p ∂μ ≤ cap * ENNReal.ofReal q := by
    unfold f
    rw [lintegral_indicator hm, setLIntegral_const]
    exact mul_le_mul_right ht _
  rw [Timer.risk_sum_eq]
  constructor
  · refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal (sum_le_sum fun j _ => ?_)
    exact Set.indicator_le_self' (fun _ _ => (Timer.allowance_bounds dep la c hk j e _).1) _
  refine le_trans ?_ (add_le_add le_rfl hc)
  unfold keptFor
  rw [← lintegral_add_right _ hf]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ bad
  · refine le_trans ?_ (le_add_self)
    change _ ≤ f p
    rw [show f p = cap from Set.indicator_of_mem hp _]
    exact ENNReal.ofReal_le_ofReal (Timer.exposed_sum dep la c hk p B α
      (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (fun j => (Timer.allowance_bounds dep la c hk j e p).2))
  refine le_trans ?_ le_self_add
  exact ENNReal.ofReal_le_ofReal (sum_le_sum fun j _ =>
    (Set.indicator_of_mem (inside hp j) _).symm.le)

/-- Isolate the timer price of inaccurate RTT estimates in the actual
Bellman calculation. The width is charged once for the entire listening
horizon, even for correlated paths and adaptive observation times. -/
theorem risk_bounds (B : ℕ) (α : ℝ≥0) (radius : ℝ) :
    ∑ j ∈ range B, Timer.risk dep la c hk j (Timer.exposure dep kn B α) ∈
      Set.Icc (kept dep la c hk B α radius) (kept dep la c hk B α radius +
        ENNReal.ofReal (α * ((c.missed : ℝ) * dep.rate)) * ENNReal.ofReal (tail dep radius)) := by
  exact risk_band dep la c hk B α (fun b => covered dep la c hk b radius)
    (measurable_outside dep radius) (outside_le dep radius)
    (covered_of_inside dep la c hk radius)

variable (L : ℝ≥0) (n : ℕ)
local notation "B" => handoversThrough (AlgConfig.ofDeployment dep) n

/-- The allowance above enters precisely the timer part of betweenLoss.
The expected in-band margins and the continuation decisions remain. -/
theorem residual_le (α : ℝ≥0) (radius : ℝ) :
    Timer.residual dep la c hk L n α ≤ residualDecisions dep la c L n hk +
      (kept dep la c hk (B) α radius +
       ENNReal.ofReal (α * ((c.missed : ℝ) * dep.rate)) * ENNReal.ofReal (tail dep radius)) := by
  exact (Timer.residual_bounds_margins dep la c hk L n α).2.trans
    (add_le_add le_rfl (risk_bounds dep la c hk (B) α radius).2)

/-- Price only the nonlinear correction in the timer component of
betweenLoss. The in-band contribution still includes errors from
measured RTT, the forecast and the choice of continuation. -/
theorem posterior_residual_le (α : ℝ≥0) (radius tilt : ℝ) (ht : 0 ≤ tilt) :
    Timer.residual dep la c hk L n α ≤ residualDecisions dep la c L n hk +
      (posteriorKept dep la c hk (B) α radius +
       ENNReal.ofReal (α * ((c.missed : ℝ) * dep.rate)) *
         ENNReal.ofReal (posteriorTail dep radius tilt)) := by
  have hh := risk_band dep la c hk (B) α (fun b => posteriorCovered dep la c hk b radius)
    (measurable_posteriorOutside dep radius) (posteriorOutside_le dep radius tilt ht)
    (posteriorCovered_of_inside dep la c hk radius)
  exact (Timer.residual_bounds_margins dep la c hk L n α).2.trans (add_le_add le_rfl hh.2)

end Network
end Unisono.Solutions.Tight.Bellman.RttEstimate
