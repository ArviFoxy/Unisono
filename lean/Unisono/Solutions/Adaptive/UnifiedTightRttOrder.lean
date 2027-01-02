-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedFullPriorMoments
public import Unisono.Solutions.Adaptive.UnifiedFullPriorTail
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Counting only the endpoint that sets the propagation RTT

The log RTT scores share a global innovation and the two pair innovations. For fixed
shared noise the two private innovations remain independent. Weighting by squared
RTT shifts one private normal by twice its loading. For a nonnegative loading the cutoff
and the comparison favor opposite directions, so the product of the two
probabilities is an upper bound. For a negative loading keep the marginal
cutoff probability and bound the selected delay's full moment separately.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Unisono.Spec (WorldPrior)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (rttPrivateLoad)
open Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive.Unified

theorem hasLaw_gaussian_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (a : ℝ) :
    HasLaw (fun ω => a * X ω) (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * v)) P := by
  refine ⟨hX.aemeasurable.const_mul a, ?_⟩
  have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) a
  rw [mul_zero] at h1
  have hc : (fun ω => a * X ω) = (fun x => a * x) ∘ X := rfl
  rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul a).aemeasurable
    hX.aemeasurable, hX.map_eq, h1]

theorem hasLaw_gaussian_add_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {v₁ v₂ : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v₁) P) (hY : HasLaw Y (gaussianReal 0 v₂) P)
    (hind : IndepFun X Y P) :
    HasLaw (fun ω => X ω + Y ω) (gaussianReal 0 (v₁ + v₂)) P := by
  refine ⟨hX.aemeasurable.add hY.aemeasurable, ?_⟩
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind
  rw [hX.map_eq, hY.map_eq] at hprod
  have hsum : (fun ω => X ω + Y ω) = (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun ω => (X ω, Y ω)) := rfl
  rw [hsum, ← AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
    (hX.aemeasurable.prodMk hY.aemeasurable), hprod]
  have hconv := gaussianReal_conv_gaussianReal (m₁ := (0 : ℝ)) (m₂ := 0) (v₁ := v₁) (v₂ := v₂)
  rw [add_zero] at hconv
  exact hconv

private abbrev γ := gaussianReal 0 1

/-- Shift a standard normal under exponential weighting, including both the
RTT cutoff and any comparison event in the test function. -/
theorem lintegral_normal_shift (α : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (α * x)) * f x ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (α ^ 2 / 2)) * ∫⁻ x, f (x + α) ∂(gaussianReal 0 1) := by
  have hpt : ∀ x : ℝ, gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (α * x))
      = ENNReal.ofReal (Real.exp (α ^ 2 / 2)) * gaussianPDF 0 1 (x - α) := fun x => by
    unfold gaussianPDF gaussianPDFReal
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_sub_right_eq_self (μ := volume)
    (fun y => ENNReal.ofReal (Real.exp (α ^ 2 / 2)) *
      (gaussianPDF 0 1 * fun t => f (t + α)) y) α]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, sub_add_cancel, ← mul_assoc, hpt]

/-- Shift one normal while leaving an arbitrary independent collection
of other readings together, including the competing endpoint. -/
theorem lintegral_indep_normal_shift {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → A}
    (hx : HasLaw X (gaussianReal 0 1) P) (hy : Measurable Y) (hi : IndepFun X Y P) (a : ℝ)
    {f : A × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ θ, ENNReal.ofReal (Real.exp (a * X θ)) * f (Y θ, X θ) ∂P) =
      ENNReal.ofReal (Real.exp (a^2/2)) * ∫⁻ θ, f (Y θ, X θ + a) ∂P := by
  let g := fun p : A × ℝ => ENNReal.ofReal (Real.exp (a * p.2)) * f p
  let k := fun p : A × ℝ => f (p.1, p.2 + a)
  have hg : Measurable g := Measurable.mul (by fun_prop) hf
  have hk : Measurable k := hf.comp (by fun_prop : Measurable (fun p : A × ℝ => (p.1,p.2+a)))
  have hj := hy.aemeasurable.prodMk hx.aemeasurable
  have hm := (indepFun_iff_map_prod_eq_prod_map_map hy.aemeasurable hx.aemeasurable).mp hi.symm
  change (∫⁻ θ, g (Y θ, X θ) ∂P) = _ * ∫⁻ θ, k (Y θ, X θ) ∂P
  rw [← lintegral_map' hg.aemeasurable hj, ← lintegral_map' hk.aemeasurable hj, hm, hx.map_eq,
    lintegral_prod _ hg.aemeasurable, lintegral_prod _ hk.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun y => lintegral_normal_shift a (hf.comp (measurable_const.prodMk measurable_id))

private theorem opposite_events (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s t : Set ℝ} (ht : MeasurableSet t) (hs' : IsUpperSet s) (ht' : IsLowerSet t) :
    μ (s ∩ t) ≤ μ s * μ t := by
  rcases (s ∩ t).eq_empty_or_nonempty with h | ⟨x, hxs, hxt⟩
  · rw [h, measure_empty]; exact zero_le
  have hu : s ∪ t = Set.univ := Set.eq_univ_of_forall fun y =>
    (le_total x y).elim (fun h => Or.inl (hs' h hxs)) (fun h => Or.inr (ht' h hxt))
  have he := measureReal_union_add_inter (μ := μ) (s := s) ht
  rw [hu, probReal_univ] at he
  have hp : μ.real (s ∩ t) ≤ μ.real s * μ.real t := by
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr (measureReal_le_one (μ := μ) (s := s)))
      (sub_nonneg.mpr (measureReal_le_one (μ := μ) (s := t)))]
  have h := ENNReal.ofReal_le_ofReal hp
  rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal,
    ofReal_measureReal] at h
  exact h

/-- Keep the exact CDF throughout the probability calculation. The numerical
precision enters only when converting the result to a computable bound. -/
def standardNormalMass (x : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic x)

theorem standardNormalMass_nonneg (x : ℝ) : 0 ≤ standardNormalMass x := measureReal_nonneg

private theorem normal_difference_eq (a : ℝ) :
    ∫⁻ y, γ {x : ℝ | y ≤ x + a} ∂γ = ENNReal.ofReal (standardNormalMass (a / Real.sqrt 2)) := by
  have hf : HasLaw Prod.fst γ (γ.prod γ) :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hg : HasLaw Prod.snd γ (γ.prod γ) :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hi : IndepFun Prod.fst Prod.snd (γ.prod γ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
      hf.map_eq, hg.map_eq]
    exact Measure.map_id
  have hdiff := hasLaw_gaussian_add_indep hf (hasLaw_gaussian_const_mul hg (-1))
    (hi.comp measurable_id (measurable_const_mul (-1 : ℝ)))
  have hstd := hasLaw_gaussian_const_mul hdiff (Real.sqrt 2)⁻¹
  have hv : NNReal.mk ((Real.sqrt 2)⁻¹ ^ 2) (sq_nonneg _) *
      (1 + NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * 1) = 1 := by
    ext; simp only [
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hv] at hstd
  rw [standardNormalMass, ofReal_measureReal]
  rw [← hstd.map_eq, Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.prod_apply (measurableSet_Iic.preimage (by fun_prop))]
  refine lintegral_congr fun y => congrArg γ ?_
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic, neg_one_mul, ← sub_eq_add_neg]
  rw [← div_eq_inv_mul, div_le_div_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith

set_option linter.concreteInstances false

/-- Log propagation multiplier shared by both endpoints, without
the private host score. All loadings come from the supplied law. -/
def sharedRttLog [p : WorldPrior ℝ] {H : Type} {R : ℕ} (z : {p : Sym2 H // ¬ p.IsDiag})
    (θ : HyperSpace H R) : ℝ :=
  p.rtt.slope * p.sharedNetwork * θ .xiGlobalNet +
    p.rtt.slope * p.routeRtt * θ (.xiPairRoute z) + p.rtt.logSd * θ (.pairBaseRttG z)

section Scores
variable [pop : WorldPrior ℝ]

theorem rttPrivateLoad_eq : (rttPrivateLoad : ℝ) = pop.rtt.slope * pop.privateNetwork := rfl

/-- Squared propagation multiplier for one endpoint, up to log cutoff `b`. -/
def rttScore (b w x : ℝ) : ℝ≥0∞ :=
  if w + (rttPrivateLoad : ℝ) * x ≤ b then ENNReal.ofReal (Real.exp (2 * (w + (rttPrivateLoad : ℝ) * x))) else 0

/-- Charge only a largest endpoint, allowing a tie to count twice. -/
def orderedRttScore (b w x y : ℝ) : ℝ≥0∞ :=
  if y ≤ x then rttScore b w x else 0

theorem measurable_rttScore {Ω : Type*} [MeasurableSpace Ω] {w x : Ω → ℝ} (b : ℝ)
    (hw : Measurable w) (hx : Measurable x) : Measurable fun ω => rttScore b (w ω) (x ω) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const

theorem measurable_orderedRttScore {Ω : Type*} [MeasurableSpace Ω] {w x y : Ω → ℝ} (b : ℝ)
    (hw : Measurable w) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun ω => orderedRttScore b (w ω) (x ω) (y ω) :=
  Measurable.ite (measurableSet_le hy hx) (measurable_rttScore b hw hx) measurable_const

/-- The exponential and the RTT cutoff can have different loadings. -/
def cutWeight (b w α u v x : ℝ) : ℝ≥0∞ :=
  if w + (rttPrivateLoad : ℝ) * x ≤ b then ENNReal.ofReal (Real.exp (α * (u + v * x))) else 0

omit pop in
private theorem weighted_cutoff (α u v : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ x, s.indicator (fun t => ENNReal.ofReal (Real.exp (α * (u + v * t)))) x ∂γ =
      (ENNReal.ofReal (Real.exp (α * u)) * ENNReal.ofReal (Real.exp ((α * v) ^ 2 / 2))) *
        γ {x : ℝ | x + α * v ∈ s} := by
  let a : ℝ := α * v
  have he : ∀ x : ℝ, s.indicator (fun t => ENNReal.ofReal (Real.exp (α * (u + v * t)))) x =
      ENNReal.ofReal (Real.exp (α * u)) *
        (ENNReal.ofReal (Real.exp (a * x)) * s.indicator (1 : ℝ → ℝ≥0∞) x) := by
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      dsimp only [a]; ring_nf
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, mul_zero]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_normal_shift a (measurable_one.indicator hs), ← mul_assoc]
  congr 1
  change _ = γ ((fun x : ℝ => id x + a) ⁻¹' s)
  rw [← lintegral_indicator_one (hs.preimage (measurable_id.add_const a))]
  refine lintegral_congr fun x => ?_
  by_cases hx : x + a ∈ s <;> simp [hx]

private theorem fixed_competitor (hc : 0 ≤ (rttPrivateLoad : ℝ)) (b w α u v y : ℝ) :
    ∫⁻ x, (if y ≤ x then cutWeight b w α u v x else 0) ∂γ ≤
      γ {x : ℝ | y ≤ x + α * v} * ∫⁻ x, cutWeight b w α u v x ∂γ := by
  let a : ℝ := α * v
  let s := {x : ℝ | y ≤ x}
  let t := {x : ℝ | w + (rttPrivateLoad : ℝ) * x ≤ b}
  have ht : MeasurableSet t := measurableSet_le (by fun_prop) measurable_const
  have hs : MeasurableSet s := measurableSet_Ici
  have ho : ∀ x, (if y ≤ x then cutWeight b w α u v x else 0) = (s ∩ t).indicator
      (fun z => ENNReal.ofReal (Real.exp (α * (u + v * z)))) x := by
    intro x
    simp only [cutWeight, Set.indicator, s, t, Set.mem_inter_iff,
      Set.mem_ofPred_eq, ite_and]
  have hu : ∀ x, cutWeight b w α u v x = t.indicator
      (fun z => ENNReal.ofReal (Real.exp (α * (u + v * z)))) x := fun x => by
    simp only [cutWeight, t, Set.indicator, Set.mem_ofPred_eq]
  simp_rw [ho, hu]
  rw [weighted_cutoff α u v (hs.inter ht), weighted_cutoff α u v ht, mul_left_comm (γ _)]
  apply mul_le_mul_right
  refine opposite_events γ (s := {x : ℝ | y ≤ x + a}) (t := {x : ℝ | x + a ∈ t})
    (ht.preimage (measurable_id.add_const a)) ?_ ?_
  · exact fun _ _ h hx => le_trans hx (add_le_add_left h a)
  · intro x₁ x₂ h hv
    simp only [t, Set.mem_ofPred_eq] at hv ⊢
    linarith only [hv, mul_le_mul_of_nonneg_left h hc]

private theorem private_pair (hc : 0 ≤ (rttPrivateLoad : ℝ)) (b w α u v : ℝ) :
    ∫⁻ y, ∫⁻ x, (if y ≤ x then cutWeight b w α u v x else 0) ∂γ ∂γ ≤
      ENNReal.ofReal (standardNormalMass (α * v / Real.sqrt 2)) *
        ∫⁻ x, cutWeight b w α u v x ∂γ := by
  have hp : Antitone (fun y : ℝ => γ {x : ℝ | y ≤ x + α * v}) :=
    fun _ _ h => measure_mono fun _ hx => le_trans h hx
  refine (lintegral_mono (μ := γ) (fixed_competitor hc b w α u v)).trans ?_
  rw [lintegral_mul_const _ hp.measurable]
  exact mul_le_mul_left (normal_difference_eq _).le _

end Scores

/-- Under the exponential tilt the contributing endpoint wins with this exact
probability. Ties have zero mass even though both indicators include equality. -/
private theorem private_max_exp (a : ℝ) :
    ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (a * max x y)) ∂γ ∂γ =
      ENNReal.ofReal (2 * Real.exp (a ^ 2 / 2) * standardNormalMass (a / Real.sqrt 2)) := by
  let f := fun y x : ℝ => ENNReal.ofReal (Real.exp (a * x)) * (Set.Ici y).indicator 1 x
  have hf : Measurable (Function.uncurry f) := by
    change Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (a * p.2)) * (if p.1 ≤ p.2 then 1 else 0)
    exact Measurable.mul (by fun_prop)
      (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        measurable_const measurable_const)
  have hone (y : ℝ) : ∫⁻ x, f y x ∂γ =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2)) * γ {x : ℝ | y ≤ x + a} := by
    unfold f
    rw [lintegral_normal_shift a (measurable_one.indicator measurableSet_Ici)]
    congr 1
    rw [← lintegral_indicator_one (show MeasurableSet {x : ℝ | y ≤ x + a} from
      measurableSet_le measurable_const (measurable_id.add_const a))]
    rfl
  have hsum : ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (a * max x y)) ∂γ ∂γ =
      (∫⁻ y, ∫⁻ x, f y x ∂γ ∂γ) + ∫⁻ y, ∫⁻ x, f x y ∂γ ∂γ := by
    have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
    rw [← lintegral_add_left hf.lintegral_prod_right]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_add_left (show Measurable (f y) from hf.comp measurable_prodMk_left)]
    refine lintegral_congr_ae ?_
    filter_upwards [γ.ae_ne y] with x h
    rcases lt_or_gt_of_ne h with h | h
    · simp [f, h.le, not_le.mpr h]
    · simp [f, h.le, not_le.mpr h]
  rw [hsum, ← lintegral_lintegral_swap (f := f) hf.aemeasurable]
  simp_rw [hone]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, normal_difference_eq,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hn := mul_nonneg (Real.exp_pos (a ^ 2 / 2)).le
    (standardNormalMass_nonneg (a / Real.sqrt 2))
  rw [← ENNReal.ofReal_add hn hn, ← two_mul, mul_assoc]

variable {H : Type} {R : ℕ}

private theorem host_pair_map {i j : H} (hij : i ≠ j) :
    Measure.map (fun θ : HyperSpace H R => (θ (.xiHostNet j), θ (.xiHostNet i)))
      hyperMeasure = γ.prod γ := by
  have hi' := (iIndepFun_hyperCoords_fp (H := H) (R := R)).indepFun
    (show HyperCoord.xiHostNet j ≠ .xiHostNet i by simp [Ne.symm hij])
  have hj := hasLaw_hyperCoord_fp (H := H) (R := R) (.xiHostNet j)
  have hk := hasLaw_hyperCoord_fp (H := H) (R := R) (.xiHostNet i)
  have hh := (indepFun_iff_map_prod_eq_prod_map_map hj.aemeasurable hk.aemeasurable).mp hi'
  rw [hj.map_eq, hk.map_eq] at hh
  exact hh

section SharedNetwork

variable [p : WorldPrior ℝ]

theorem joint_private_indep (i j : H) (z : {p : Sym2 H // ¬ p.IsDiag}) :
    IndepFun (fun θ : HyperSpace H R => (sharedRttLog z θ, p.sharedNetwork * θ .xiGlobalNet))
      (fun θ => (θ (.xiHostNet i), θ (.xiHostNet j))) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiPairRoute z, .pairBaseRttG z})
      (T := {.xiHostNet i, .xiHostNet j})
      (by rw [Set.disjoint_iff]; rintro c ⟨hc, ht⟩;
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc ht
          rcases hc with rfl | rfl | rfl <;> simp at ht)
      (f' := fun g => (p.rtt.slope * p.sharedNetwork * g ⟨.xiGlobalNet, by simp⟩ +
        p.rtt.slope * p.routeRtt * g ⟨.xiPairRoute z, by simp⟩ +
        p.rtt.logSd * g ⟨.pairBaseRttG z, by simp⟩,
        p.sharedNetwork * g ⟨.xiGlobalNet, by simp⟩))
      (g' := fun g => (g ⟨.xiHostNet i, by simp⟩, g ⟨.xiHostNet j, by simp⟩))
      (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)

private theorem shared_private_indep (i j : H) (z : {p : Sym2 H // ¬ p.IsDiag}) :
    IndepFun (sharedRttLog (R := R) z)
      (fun θ => (θ (.xiHostNet i), θ (.xiHostNet j))) hyperMeasure :=
  (joint_private_indep (R := R) i j z).comp measurable_fst measurable_id

omit p in
private theorem pair_decompose {A : Type} [MeasurableSpace A] {i j : H} (hij : i ≠ j)
    {W : HyperSpace H R → A} (hw : Measurable W)
    (hi : IndepFun W (fun θ => (θ (.xiHostNet j), θ (.xiHostNet i))) hyperMeasure)
    {f : A × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ, f (W θ, θ (.xiHostNet j), θ (.xiHostNet i)) ∂hyperMeasure =
      ∫⁻ w, ∫⁻ y, ∫⁻ x, f (w, y, x) ∂γ ∂γ ∂(hyperMeasure.map W) := by
  let V : HyperSpace H R → ℝ × ℝ := fun θ => (θ (.xiHostNet j), θ (.xiHostNet i))
  have hv : Measurable V := by unfold V; fun_prop
  have hmap : Measure.map V hyperMeasure = γ.prod γ := host_pair_map hij
  have hd := (indepFun_iff_map_prod_eq_prod_map_map hw.aemeasurable hv.aemeasurable).mp hi
  rw [hmap] at hd
  refine (lintegral_map hf (hw.prodMk hv)).symm.trans ?_
  rw [hd, lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr fun w => lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable

private theorem rtt_decompose {i j : H} (hij : i ≠ j) (z : {p : Sym2 H // ¬ p.IsDiag})
    {f : ℝ × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ : HyperSpace H R, f (sharedRttLog z θ, θ (.xiHostNet j), θ (.xiHostNet i)) ∂hyperMeasure =
      ∫⁻ w, ∫⁻ y, ∫⁻ x, f (w, y, x) ∂γ ∂γ ∂(hyperMeasure (H := H) (R := R)).map (sharedRttLog z) := by
  have hw : Measurable (sharedRttLog (R := R) z) := by unfold sharedRttLog; fun_prop
  exact pair_decompose hij hw (shared_private_indep j i z) hf

/-- For a given shared score the two endpoints have identical independent
private innovations. Retain a lower bound on the squared deviation
of the conditional probability from a marginal lower bound a. -/
theorem rtt_both_lower {i j : H} (hij : i ≠ j) (z : {p : Sym2 H // ¬ p.IsDiag})
    (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable fun p : ℝ × ℝ => f p.1 p.2)
    (hf1 : ∀ w x, f w x ≤ 1) {a : ℝ} (ha : 0 ≤ a)
    (hm : ENNReal.ofReal a ≤ ∫⁻ θ : HyperSpace H R,
      f (sharedRttLog z θ) (θ (.xiHostNet i)) ∂hyperMeasure)
    {d : ℝ} (hd : ENNReal.ofReal d ≤ ∫⁻ w, ENNReal.ofReal
      ((a - (∫⁻ x, f w x ∂(gaussianReal 0 1)).toReal)^2) ∂(hyperMeasure (H := H) (R := R)).map (sharedRttLog z)) :
    ENNReal.ofReal (a * a + d) ≤ ∫⁻ θ : HyperSpace H R,
      f (sharedRttLog z θ) (θ (.xiHostNet i)) *
        f (sharedRttLog z θ) (θ (.xiHostNet j)) ∂hyperMeasure := by
  let μ := (hyperMeasure (H := H) (R := R)).map (sharedRttLog z)
  have hw : Measurable (sharedRttLog (R := R) z) := by unfold sharedRttLog; fun_prop
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr inferInstance
  let q := fun w => ∫⁻ x, f w x ∂γ
  have hq (w : ℝ) : q w ≤ 1 := by
    refine (lintegral_mono (μ := γ) (hf1 w)).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hx : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.2 :=
    hf.comp (measurable_fst.prodMk measurable_snd.snd)
  have hy : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 :=
    hf.comp (measurable_fst.prodMk measurable_snd.fst)
  rw [rtt_decompose (R := R) hij z hx] at hm
  simp only [lintegral_const, measure_univ, mul_one] at hm
  rw [rtt_decompose (R := R) hij z (show Measurable (fun p : ℝ × ℝ × ℝ =>
    f p.1 p.2.2 * f p.1 p.2.1) from hx.mul hy)]
  have hprod (w : ℝ) : (∫⁻ y, ∫⁻ x, f w x * f w y ∂γ ∂γ) = q w * q w := by
    have hfw : Measurable (f w) := hf.comp measurable_prodMk_left
    simp_rw [lintegral_mul_const _ hfw]
    rw [lintegral_const_mul _ hfw]
  simp_rw [hprod]
  have hpt (w : ℝ) : ENNReal.ofReal (2*a) * q w + ENNReal.ofReal ((a - (q w).toReal)^2) =
      ENNReal.ofReal (a*a) + q w * q w := by
    have ht := ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hq w))
    have h := congrArg ENNReal.ofReal (show 2*a*(q w).toReal + (a - (q w).toReal)^2 =
        a*a + (q w).toReal*(q w).toReal by ring)
    rw [ENNReal.ofReal_add (by positivity) (sq_nonneg _), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg, ht] at h
    exact h
  have hmq : Measurable q := hf.lintegral_prod_right'
  have h := lintegral_mono (μ := μ) (fun w => (hpt w).le)
  rw [lintegral_add_left (hmq.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at h
  refine (ENNReal.ofReal_add_le ..).trans ?_
  refine ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top (le_trans ?_
    ((add_le_add (mul_le_mul_right hm (ENNReal.ofReal (2*a))) hd).trans h))
  rw [← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), two_mul, add_mul]

/-- Hold the global score and the other shared RTT marks together.
The private normals are independent of them. Under the exponential
tilt the order test favors larger private draws and, for nonnegative
RTT loading, the cutoff favors smaller ones. -/
theorem lintegral_orderedCut_le {i j : H} (hij : i ≠ j)
    (z : {p : Sym2 H // ¬ p.IsDiag}) (b α v : ℝ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    let W := fun θ : HyperSpace H R => (sharedRttLog z θ, p.sharedNetwork * θ .xiGlobalNet)
    let f := fun θ => cutWeight b (W θ).1 α (g (W θ)) v (θ (.xiHostNet i))
    ∫⁻ θ, (if (θ (.xiHostNet j) : ℝ) ≤ θ (.xiHostNet i) then f θ else 0) ∂hyperMeasure ≤
      ENNReal.ofReal (if 0 ≤ (rttPrivateLoad : ℝ) then
        standardNormalMass (α * v / Real.sqrt 2) else 1) * ∫⁻ θ, f θ ∂hyperMeasure := by
  intro W f
  by_cases hc : 0 ≤ (rttPrivateLoad : ℝ)
  case neg =>
    rw [ite_eq_right hc, ENNReal.ofReal_one, one_mul]
    exact lintegral_mono fun _ => by split <;> first | exact le_rfl | exact zero_le
  rw [ite_eq_left hc]
  have hw : Measurable W := by unfold W sharedRttLog; fun_prop
  have hi := joint_private_indep (R := R) j i z
  let F := fun d : (ℝ × ℝ) × ℝ × ℝ => cutWeight b d.1.1 α (g d.1) v d.2.2
  have hm : Measurable F := by
    unfold F cutWeight
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have ho : Measurable fun d : (ℝ × ℝ) × ℝ × ℝ =>
      if d.2.1 ≤ d.2.2 then F d else 0 :=
    Measurable.ite (measurableSet_le measurable_snd.fst measurable_snd.snd) hm measurable_const
  refine (pair_decompose hij hw hi ho).le.trans ?_
  refine le_trans ?_ (mul_le_mul_right (pair_decompose hij hw hi hm).symm.le _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  dsimp only [F]
  rw [lintegral_const, measure_univ, mul_one]
  exact private_pair hc b w.1 α (g w) v

/-- All three shared coordinates are integrated with their original joint law.
The sign of the loading determines which comparison bound applies. -/
theorem lintegral_orderedRttScore_le {i j : H} (hij : i ≠ j)
    (z : {p : Sym2 H // ¬ p.IsDiag}) (b : ℝ) :
    ∫⁻ θ : HyperSpace H R, orderedRttScore b (sharedRttLog z θ)
        (θ (.xiHostNet i)) (θ (.xiHostNet j)) ∂hyperMeasure ≤
      ENNReal.ofReal (if 0 ≤ (rttPrivateLoad : ℝ) then
        standardNormalMass (2 * (rttPrivateLoad : ℝ) / Real.sqrt 2) else 1) *
        ∫⁻ θ : HyperSpace H R, rttScore b (sharedRttLog z θ) (θ (.xiHostNet i)) ∂hyperMeasure := by
  exact lintegral_orderedCut_le (R := R) hij z b 2 rttPrivateLoad measurable_fst

end SharedNetwork

private theorem host_max_exp {i j : H} (hij : i ≠ j) (a : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal
        (Real.exp (a * max (θ (.xiHostNet i)) (θ (.xiHostNet j)))) ∂hyperMeasure =
      ENNReal.ofReal (2 * Real.exp (a ^ 2 / 2) * standardNormalMass (a / Real.sqrt 2)) := by
  let V := fun θ : HyperSpace H R => (θ (.xiHostNet j), θ (.xiHostNet i))
  have hmap : Measure.map V hyperMeasure = γ.prod γ := host_pair_map hij
  have hf : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (a * max p.2 p.1)) := by fun_prop
  refine (lintegral_map hf (show Measurable V by unfold V; fun_prop)).symm.trans ?_
  rw [hmap, lintegral_prod _ hf.aemeasurable]
  exact private_max_exp a

/-- Both the log RTT and the log odds of the split spread have this form.
No independence between these two scores is needed. -/
theorem pairScore_exp {i j : H} (hij : i ≠ j) (z : {p : Sym2 H // ¬ p.IsDiag})
    (u : HyperCoord H R) (hu : u ≠ .xiGlobalNet) (hz : u ≠ .xiPairRoute z)
    (hh : ∀ h, u ≠ .xiHostNet h) (read : u.Val → ℝ) (hr : Measurable read)
    (hl : HasLaw (fun θ : HyperSpace H R => read (θ u)) (gaussianReal 0 1) hyperMeasure)
    (globalLoad privateLoad c d : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp
      (globalLoad * θ .xiGlobalNet + c * θ (.xiPairRoute z) + d * read (θ u) +
        privateLoad * max (θ (.xiHostNet i)) (θ (.xiHostNet j)))) ∂hyperMeasure =
      ENNReal.ofReal (2 * Real.exp ((globalLoad ^ 2 + privateLoad ^ 2 + c ^ 2 + d ^ 2) / 2) *
        standardNormalMass (privateLoad / Real.sqrt 2)) := by
  let f := fun (a x : ℝ) => ENNReal.ofReal (Real.exp (a * x))
  let A := fun θ : HyperSpace H R => f globalLoad (θ .xiGlobalNet)
  let B := fun θ : HyperSpace H R => f c (θ (.xiPairRoute z))
  let C := fun θ : HyperSpace H R => f d (read (θ u))
  let D := fun θ : HyperSpace H R => f privateLoad (max (θ (.xiHostNet i)) (θ (.xiHostNet j)))
  have ha : Measurable A := by unfold A f; fun_prop
  have hb : Measurable B := by unfold B f; fun_prop
  have hc : Measurable C := by unfold C f; fun_prop
  have hd : Measurable D := by unfold D f; fun_prop
  have hi : IndepFun (fun θ => A θ * B θ * C θ) D hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiPairRoute z, u})
      (T := {.xiHostNet j, .xiHostNet i}) (by simp [Set.disjoint_left, hh])
      (f' := fun g => f globalLoad (g ⟨.xiGlobalNet, by simp⟩) *
        f c (g ⟨.xiPairRoute z, by simp⟩) * f d (read (g ⟨u, by simp⟩)))
      (g' := fun g => f privateLoad (max (g ⟨.xiHostNet i, by simp⟩) (g ⟨.xiHostNet j, by simp⟩)))
      (fun _ => rfl) (fun _ => rfl) (by unfold f; fun_prop) (by unfold f; fun_prop)
  have hj : IndepFun (fun θ => A θ * B θ) C hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiPairRoute z}) (T := {u})
      (by simp [hu, hz])
      (f' := fun g => f globalLoad (g ⟨.xiGlobalNet, by simp⟩) * f c (g ⟨.xiPairRoute z, by simp⟩))
      (g' := fun g => f d (read (g ⟨u, rfl⟩)))
      (fun _ => rfl) (fun _ => rfl) (by unfold f; fun_prop) (by unfold f; fun_prop)
  have hk : IndepFun A B hyperMeasure :=
    ((iIndepFun_hyperCoords_fp (H := H) (R := R)).indepFun
      (show HyperCoord.xiGlobalNet ≠ .xiPairRoute z by simp)).comp
        (show Measurable (f globalLoad) by unfold f; fun_prop)
        (show Measurable (f c) by unfold f; fun_prop)
  refine Eq.trans ?_ ((lintegral_mul_of_indepFun ((ha.mul hb).mul hc) hd hi).trans ?_)
  · refine lintegral_congr fun θ => ?_
    simp only [Pi.mul_apply, A, B, C, D, f, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp only [Pi.mul_apply]
  rw [lintegral_mul_of_indepFun (f := fun θ => A θ * B θ) (ha.mul hb) hc hj, lintegral_mul_of_indepFun ha hb hk]
  unfold A B C D f
  rw [lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp .xiGlobalNet),
    lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiPairRoute z)),
    lintegral_exp_of_hasLaw_gaussian hl, host_max_exp hij,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [← mul_assoc, mul_left_comm _ (2 : ℝ), ← Real.exp_add]
  rw [show globalLoad ^ 2 / 2 + c ^ 2 / 2 + d ^ 2 / 2 + privateLoad ^ 2 / 2 =
    (globalLoad ^ 2 + privateLoad ^ 2 + c ^ 2 + d ^ 2) / 2 by ring]

/-! ## The geometric mean and the signed log ratio -/

variable [pop : WorldPrior ℝ]

def rttSharedVar : ℝ :=
  (pop.rtt.slope * pop.sharedNetwork)^2 + (pop.rtt.slope * pop.routeRtt)^2 + pop.rtt.logSd^2

/-- Average log delay keeps all common variance and half the private variance. -/
def rttMidVar : ℝ := rttSharedVar + (rttPrivateLoad : ℝ)^2 / 2

theorem rttMidVar_pos [support : TimingSupport pop] : 0 < rttMidVar := by
  have hs := support.positive pop.rtt.logSd (by simp [WorldPrior.positiveInputs])
  unfold rttMidVar rttSharedVar
  positivity

def rttMid (w x y : ℝ) : ℝ := w + ((rttPrivateLoad : ℝ) / 2) * (x + y)

def rttContrast (x y : ℝ) : ℝ := (Real.sqrt 2)⁻¹ * (x - y)

omit pop in
/-- Any linear combination of the three Gaussian coordinates shared
by both endpoints. This also covers the log RTT projection error. -/
theorem sharedRoute_law (z : {p : Sym2 H // ¬ p.IsDiag}) (a b d : ℝ) :
    HasLaw (fun θ : HyperSpace H R => a * θ .xiGlobalNet + b * θ (.xiPairRoute z) +
      d * θ (.pairBaseRttG z))
      (gaussianReal 0 (NNReal.mk (a^2 + b^2 + d^2) (by positivity))) hyperMeasure := by
  have ha := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) .xiGlobalNet) a
  have hb := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) (.xiPairRoute z)) b
  have hc := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (H := H) (R := R) (.pairBaseRttG z)) d
  have hab := hasLaw_gaussian_add_indep ha hb
    (((iIndepFun_hyperCoords_fp (H := H) (R := R)).indepFun
      (show HyperCoord.xiGlobalNet ≠ .xiPairRoute z by simp)).comp
      (measurable_const_mul a) (measurable_const_mul b))
  have hi : IndepFun (fun θ : HyperSpace H R =>
      a * θ .xiGlobalNet + b * θ (.xiPairRoute z))
      (fun θ => d * θ (.pairBaseRttG z)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiPairRoute z}) (T := {.pairBaseRttG z})
      (by simp)
      (f' := fun g => a * g ⟨.xiGlobalNet, by simp⟩ +
        b * g ⟨.xiPairRoute z, by simp⟩)
      (g' := fun g => d * g ⟨.pairBaseRttG z, by simp⟩)
      (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
  convert hasLaw_gaussian_add_indep hab hc hi using 2
  ext
  simp

theorem sharedRttLog_law (z : {p : Sym2 H // ¬ p.IsDiag}) :
    HasLaw (sharedRttLog (R := R) z)
      (gaussianReal 0 (NNReal.mk rttSharedVar (by unfold rttSharedVar; positivity))) hyperMeasure :=
  sharedRoute_law z _ _ _

/-- A common independent Gaussian shift preserves independence of the mean
and the contrast. The two private variances cancel in their covariance. -/
private theorem mid_indep_contrast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W X Y : Ω → ℝ} (hw : HasGaussianLaw W P)
    (hx : HasLaw X γ P) (hy : HasLaw Y γ P) (hxy : IndepFun X Y P)
    (hi : IndepFun W (fun θ => (X θ, Y θ)) P) :
    IndepFun (fun θ => rttMid (W θ) (X θ) (Y θ)) (fun θ => rttContrast (X θ) (Y θ)) P := by
  let w := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let v := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp v
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp v
  have hg := hi.hasGaussianLaw hw (hxy.hasGaussianLaw hx.hasGaussianLaw hy.hasGaussianLaw)
  have hj : HasGaussianLaw (fun θ => ((W + ((rttPrivateLoad : ℝ) / 2) • (X + Y)) θ, (X - Y) θ)) P :=
    hg.map ((w + ((rttPrivateLoad : ℝ) / 2) • (x + y)).prod (x - y))
  have mx := hx.hasGaussianLaw.memLp_two
  have my := hy.hasGaussianLaw.memLp_two
  have hd : IndepFun W (X - Y) P :=
    hi.comp measurable_id (show Measurable (fun p : ℝ × ℝ => p.1 - p.2) by fun_prop)
  suffices IndepFun (W + ((rttPrivateLoad : ℝ) / 2) • (X + Y)) (X - Y) P from
    this.comp measurable_id (measurable_const_mul (Real.sqrt 2)⁻¹)
  apply hj.indepFun_of_covariance_eq_zero
  rw [covariance_add_left hw.memLp_two ((mx.add my).const_smul _) (mx.sub my),
    hd.covariance_eq_zero hw.memLp_two (mx.sub my), covariance_smul_left,
    covariance_add_left mx my (mx.sub my), covariance_sub_right mx mx my,
    covariance_sub_right my mx my, covariance_self hx.aemeasurable, covariance_self hy.aemeasurable,
    hxy.covariance_eq_zero mx my, hxy.symm.covariance_eq_zero my mx,
    ← variance_id_map hx.aemeasurable, ← variance_id_map hy.aemeasurable, hx.map_eq, hy.map_eq]
  ring

/-- The two standard normals used to integrate the admitted smaller endpoint.
No conditioning on the shared route or either host is required. -/
theorem rtt_mid_contrast_laws [TimingSupport pop] {i j : H} (hij : i ≠ j) (z : {p : Sym2 H // ¬ p.IsDiag}) :
    let M := fun θ : HyperSpace H R =>
      rttMid (sharedRttLog z θ) (θ (.xiHostNet i)) (θ (.xiHostNet j))
    let D := fun θ : HyperSpace H R => rttContrast (θ (.xiHostNet i)) (θ (.xiHostNet j))
    HasLaw (fun θ => (Real.sqrt rttMidVar)⁻¹ * M θ) (gaussianReal 0 1) hyperMeasure ∧
    HasLaw D (gaussianReal 0 1) hyperMeasure ∧ IndepFun M D hyperMeasure := by
  intro M D
  have hw := sharedRttLog_law (R := R) z
  have hi := shared_private_indep (R := R) i j z
  have hx := hasLaw_hyperCoord_fp (H := H) (R := R) (.xiHostNet i)
  have hy := hasLaw_hyperCoord_fp (H := H) (R := R) (.xiHostNet j)
  have hxy := (iIndepFun_hyperCoords_fp (H := H) (R := R)).indepFun
    (show HyperCoord.xiHostNet i ≠ .xiHostNet j by simp [hij])
  refine ⟨?_, ?_, mid_indep_contrast hw.hasGaussianLaw hx hy hxy hi⟩
  · have hs := hasLaw_gaussian_const_mul (hasLaw_gaussian_add_indep hx hy hxy) ((rttPrivateLoad : ℝ) / 2)
    have hm := hasLaw_gaussian_add_indep hw hs (hi.comp measurable_id
      (show Measurable (fun p : ℝ × ℝ => ((rttPrivateLoad : ℝ) / 2) * (p.1 + p.2)) by fun_prop))
    convert hasLaw_gaussian_const_mul hm (Real.sqrt rttMidVar)⁻¹ using 2
    · rfl
    ext
    simp only [inv_pow, Real.sq_sqrt rttMidVar_pos.le]
    change (1 : ℝ) = rttMidVar⁻¹ *
      (rttSharedVar + (rttPrivateLoad / 2) ^ 2 * (1 + 1))
    rw [show rttSharedVar + ((rttPrivateLoad : ℝ) / 2) ^ 2 * (1 + 1) = rttMidVar by
      unfold rttMidVar; ring, inv_mul_cancel₀ rttMidVar_pos.ne']
  · have hd := hasLaw_gaussian_add_indep hx (hasLaw_gaussian_const_mul hy (-1))
      (hxy.comp measurable_id (measurable_const_mul (-1 : ℝ)))
    simp only [neg_one_mul, ← sub_eq_add_neg] at hd
    convert hasLaw_gaussian_const_mul hd (Real.sqrt 2)⁻¹ using 2
    · rfl
    ext
    simp only [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

end Unisono.Solutions.Tight
