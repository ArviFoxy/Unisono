-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedFullPriorMoments
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel
public import Unisono.Spec.Models.UnifiedWorldKernelBridge
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified.QueueModulation

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec.UnifiedWorld
open Unisono.Spec Unisono.Spec.Processes
open scoped NNReal

set_option linter.concreteInstances false
/-- The same Gaussian integral controls directional delay splits and
the random sign of the timestamp error caused by an OS pause. -/
theorem gaussian_kernel (a : ℝ) :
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

variable [p : WorldPrior ℝ]

/-- Instantaneous ratio to peak load. The amplitude is refreshed at a
switch. The Gaussian driver remains continuous across the switch. -/
def factorAt (w z g : ℝ) : ℝ :=
  Real.exp (sigmoid (w * z) * Real.tanh g - 1)

def ratioAt (w : ℝ) : ℝ := Real.exp (-1) * Real.cosh (1/2) *
  min (Real.cosh (1/2)) (Real.exp ((w / 4) ^ 2 / 2))

open Unisono.Spec.UnifiedWorldKernel Unisono.Solutions.Adaptive.UnifiedBoundKernel in
omit p in
theorem ratioAt_real (w : ℝ) : queueModulationAt w = ratioAt w := by
  have h (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = (n : ℝ) / (d : ℝ) := rfl
  have two : (sQ 2 1 : ℝ) = 2 := (h 2 1).trans (by norm_num)
  have four : (sQ 4 1 : ℝ) = 4 := (h 4 1).trans (by norm_num)
  have half : (sQ 1 2 : ℝ) = 1/2 := (h 1 2).trans (by norm_num)
  unfold queueModulationAt ratioAt
  simp only [two, four, half, Real.cosh_eq, sq]
  rfl

abbrev factor := factorAt p.loadModulationWidth
abbrev ratio := ratioAt p.loadModulationWidth

theorem ratio_mem : ratio ∈ Set.Ioo (0:ℝ) 1 := by
  have h := Real.cosh_pos (1/2)
  have hlt : Real.cosh (1/2) < Real.exp (1/2) := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_lt_exp.mpr (by norm_num : -(1/2:ℝ) < 1/2)]
  refine ⟨mul_pos (mul_pos (Real.exp_pos _) h) (lt_min h (Real.exp_pos _)), ?_⟩
  calc
    ratio ≤ Real.exp (-1) * Real.cosh (1/2) * Real.cosh (1/2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_pos (Real.exp_pos _) h).le
    _ < Real.exp (-1) * Real.exp (1/2) * Real.exp (1/2) :=
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt (Real.exp_pos _)) h).trans
        (mul_lt_mul_of_pos_left hlt (mul_pos (Real.exp_pos _) (Real.exp_pos _)))
    _ = 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num

theorem factor_pos (z g : ℝ) : 0 < factor z g := Real.exp_pos _

omit p in
theorem factorAt_measurable (w : ℝ) : Measurable (Function.uncurry (factorAt w)) :=
  (((measurable_sigmoid.comp (measurable_fst.const_mul _)).mul
    (Streaming.continuous_tanh.measurable.comp measurable_snd)).sub_const 1).exp

theorem factor_measurable : Measurable (Function.uncurry factor) := factorAt_measurable _

omit p in
theorem sigmoid_shift (b w x : ℝ) : |sigmoid (b + w * x) - sigmoid b| ≤ |w / 4 * x| := by
  have hd (t : ℝ) (_ : t ∈ Set.univ) : ‖Real.sigmoid t * (1 - Real.sigmoid t)‖ ≤ 1/4 := by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _)))]
    nlinarith only [sq_nonneg (Real.sigmoid t - 1/2)]
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (Real.hasDerivAt_sigmoid t).hasDerivWithinAt) hd
    (Set.mem_univ b) (Set.mem_univ (b + w * x))
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [show w / 4 * x = 1/4 * (w*x) by ring, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  exact h

omit p in
private theorem centered (w x : ℝ) : |sigmoid (w * x) - 1/2| ≤ |w / 4 * x| := by
  have h := sigmoid_shift 0 w x
  rw [zero_add, show sigmoid 0 = 1/2 by norm_num [sigmoid, one_div]] at h
  exact h

private abbrev normal := gaussianReal 0 1

-- Reflection at one fixed time. No independence across times is used.
omit p in
theorem reflect_le {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hnf : ∀ z, 0 ≤ f z) (hng : ∀ z, 0 ≤ g z)
    (h : ∀ z, f z + f (-z) ≤ g z + g (-z)) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂gaussianReal 0 1 ≤ ∫⁻ z, ENNReal.ofReal (g z) ∂gaussianReal 0 1 := by
  have hn : HasLaw (fun z : ℝ => -z) normal normal := by
    simpa only [neg_zero, Pi.neg_def, id_eq, normal] using gaussianReal_neg (show HasLaw id (gaussianReal 0 1) normal from
      ⟨measurable_id.aemeasurable, Measure.map_id⟩)
  have pt (z : ℝ) := ENNReal.ofReal_le_ofReal (h z)
  simp_rw [ENNReal.ofReal_add (hnf _) (hnf _), ENNReal.ofReal_add (hng _) (hng _)] at pt
  have hi := lintegral_mono (μ := normal) pt
  erw [lintegral_add_left hf.ennreal_ofReal, lintegral_add_left hg.ennreal_ofReal,
    hn.lintegral_comp hf.ennreal_ofReal.aemeasurable,
    hn.lintegral_comp hg.ennreal_ofReal.aemeasurable] at hi
  by_contra! hlt
  exact (ENNReal.add_lt_add hlt hlt).not_ge hi

omit p in
/-- A signed linear coupling to a bounded, odd driver. -/
theorem exp_tanh_le (a : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (a * Real.tanh g)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.cosh a) := by
  let f (g : ℝ) := Real.exp (a * Real.tanh g)
  have h (g : ℝ) : f g + f (-g) ≤ Real.cosh a + Real.cosh a := by
    have hcosh : Real.cosh (a * Real.tanh g) ≤ Real.cosh a :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Streaming.abs_tanh_le_one _))
    unfold f
    rw [Real.tanh_neg, mul_neg]
    rw [Real.cosh_eq (a * Real.tanh g)] at hcosh
    linarith only [hcosh]
  have hm : Measurable f := (Streaming.continuous_tanh.measurable.const_mul a).exp
  have hi := reflect_le (g := fun _ => Real.cosh a) hm measurable_const (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.cosh_pos _).le) h
  rwa [lintegral_const, measure_univ, mul_one] at hi

omit p in
private theorem amplitude_le (w : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.cosh (sigmoid (w*z))) ∂normal ≤
      ENNReal.ofReal (Real.cosh (1/2) *
        min (Real.cosh (1/2)) (Real.exp ((w / 4)^2 / 2))) := by
  let f (z : ℝ) := Real.cosh (sigmoid (w*z))
  have hm : Measurable f := (measurable_sigmoid.comp (measurable_id.const_mul w)).cosh
  have he (z : ℝ) : f z + f (-z) =
      2 * Real.cosh (1/2) * Real.cosh (sigmoid (w*z) - 1/2) := by
    let d := sigmoid (w*z) - 1/2
    have h₁ : f z = Real.cosh (1/2 + d) := by unfold f d; congr 1; ring
    have h₂ : f (-z) = Real.cosh (1/2 - d) := by
      unfold f d
      rw [mul_neg]
      congr 1
      linarith only [sigmoid_add_neg (w*z)]
    rw [h₁, h₂, Real.cosh_add (1/2) d, Real.cosh_sub (1/2) d]
    unfold d
    ring
  have hp := Real.cosh_pos (1/2)
  rw [mul_min_of_nonneg _ _ hp.le, ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · have hu (z) : |sigmoid (w*z) - 1/2| ≤ |(1/2:ℝ)| := by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2), abs_le]
      constructor <;> linarith only [sigmoid_pos (w*z), sigmoid_lt_one (w*z)]
    have hi := reflect_le (g := fun _ => Real.cosh (1/2) * Real.cosh (1/2))
      hm measurable_const (fun _ => (Real.cosh_pos _).le) (fun _ => (mul_pos hp hp).le)
      (fun z => by
        rw [he]
        exact (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (hu z))
          (by positivity : 0 ≤ 2 * Real.cosh (1/2))).trans_eq (by ring))
    rwa [lintegral_const, measure_univ, mul_one] at hi
  · let g (z : ℝ) := Real.cosh (1/2) * Real.exp (w/4*z)
    have hi := reflect_le (g := g) hm (by unfold g; fun_prop)
      (fun _ => (Real.cosh_pos _).le) (fun _ => (mul_pos hp (Real.exp_pos _)).le)
      (fun z => by
        rw [he]
        refine (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (centered w z))
          (by positivity : 0 ≤ 2 * Real.cosh (1/2))).trans_eq ?_
        unfold g
        rw [Real.cosh_eq (w/4*z), mul_neg]
        ring)
    exact hi.trans_eq (lintegral_const_mul_exp_gaussianReal hp.le)

omit p in
/-- The driver and amplitude can be integrated in the same way for
queue loads and packet drop logits, with their own widths. -/
theorem factor_integral_le (w : ℝ) :
    (∫⁻ z, ∫⁻ g, ENNReal.ofReal (factorAt w z g) ∂gaussianReal 0 1 ∂gaussianReal 0 1)
      ≤ ENNReal.ofReal (ratioAt w) := by
  have driver (z : ℝ) :
      ∫⁻ g, ENNReal.ofReal (factorAt w z g) ∂normal ≤
        ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal (Real.cosh (sigmoid (w*z))) := by
    simp only [factorAt, sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
    exact mul_le_mul_right (exp_tanh_le _) _
  refine (lintegral_mono driver).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ratioAt, mul_assoc,
    ENNReal.ofReal_mul (Real.exp_pos (-1)).le]
  exact mul_le_mul_right (amplitude_le _) _

theorem mean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z G : Ω → ℝ} (hz : HasLaw Z (gaussianReal 0 1) P) (hg : HasLaw G (gaussianReal 0 1) P)
    (hi : IndepFun Z G P) :
    ∫⁻ θ, ENNReal.ofReal (factor (Z θ) (G θ)) ∂P ≤ ENNReal.ofReal ratio := by
  have h := (hi.hasLaw_prod hz hg).lintegral_comp factor_measurable.ennreal_ofReal.aemeasurable
  rw [lintegral_prod _ factor_measurable.ennreal_ofReal.aemeasurable] at h
  exact h.trans_le (factor_integral_le _)

section Coordinates

omit p
variable {H : Type} {R : ℕ} {S T : Set (HyperCoord H R)}
  {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

/-- A measurable function of a specified subset of the product coordinates. -/
structure Reads (S : Set (HyperCoord H R)) (f : HyperSpace H R → α) : Prop where
  meas : Measurable f
  agree : ∀ θ θ' : HyperSpace H R, (∀ i ∈ S, θ i = θ' i) → f θ = f θ'

variable {f : HyperSpace H R → α} {g : HyperSpace H R → β}

theorem Reads.coord (i : HyperCoord H R) :
    Reads {i} (fun θ : HyperSpace H R => θ i) :=
  ⟨measurable_pi_apply i, fun _ _ h => h i rfl⟩

theorem Reads.pair (hf : Reads S f) (hg : Reads T g) :
    Reads (S ∪ T) (fun θ => (f θ, g θ)) :=
  ⟨hf.meas.prodMk hg.meas, fun θ θ' h =>
    Prod.ext (hf.agree θ θ' fun i hi => h i (Or.inl hi))
      (hg.agree θ θ' fun i hi => h i (Or.inr hi))⟩

theorem Reads.comp (hf : Reads S f) {v : α → β} (hv : Measurable v) :
    Reads S (fun θ => v (f θ)) :=
  ⟨hv.comp hf.meas, fun θ θ' h => congrArg v (hf.agree θ θ' h)⟩

private theorem Reads.restrict (hf : Reads S f) :
    ∃ f' : ((c : S) → c.1.Val) → α, Measurable f' ∧ ∀ θ, f θ = f' (fun c => θ c.1) := by
  classical
  let base := Classical.choice (Measure.nonempty_of_neZero (hyperMeasure (H := H) (R := R)))
  let extend (v : (c : S) → c.1.Val) (i : HyperCoord H R) :=
    if hi : i ∈ S then v ⟨i, hi⟩ else base i
  have hm : Measurable extend := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ S
    · simpa only [extend, dite_eq_left hi] using measurable_pi_apply (X := fun c : S => c.1.Val) ⟨i, hi⟩
    · simp only [extend, dite_eq_right hi]
      exact measurable_const
  refine ⟨f ∘ extend, hf.meas.comp hm, fun θ => hf.agree _ _ fun i hi => ?_⟩
  simp only [extend, dite_eq_left hi]

theorem Reads.indep (hf : Reads S f) (hg : Reads T g) (hd : Disjoint S T) :
    IndepFun f g hyperMeasure := by
  obtain ⟨_, hm, he⟩ := hf.restrict
  obtain ⟨_, hn, hk⟩ := hg.restrict
  exact indepFun_hyper_of_disjoint hd he hk hm hn

theorem Reads.indep_switch (hf : Reads S f) (hd : Disjoint S T) :
    IndepFun f (fun θ (k : T) => θ k.1) hyperMeasure := by
  obtain ⟨_, hm, he⟩ := hf.restrict
  exact indepFun_hyper_of_disjoint hd he (g' := id) (fun _ => rfl) hm measurable_id

theorem stationary_evaluation (t : ℝ) :
    HasLaw (fun y => stationaryPath 1 1 y t) (gaussianReal 0 1) (stationaryLaw 1 1) := by
    refine ⟨(measurable_stationaryPath_apply 1 1 t).aemeasurable, ?_⟩
    have hG := (isGaussianProcess_stationaryPath (1 : ℝ) zero_lt_one).hasGaussianLaw_eval t
    have hv := covariance_stationaryPath (1 : ℝ) zero_lt_one t t
    rw [covariance_self hG.memLp_two.aemeasurable] at hv
    have hv' : variance (fun y => stationaryPath 1 1 y t) (stationaryLaw 1 1) = 1 := by
      simpa using hv
    rw [hG.map_eq_gaussianReal, integral_stationaryPath (1 : ℝ) zero_lt_one t, hv', Real.toNNReal_one]

/-- Evaluating a stationary path at an independent random time preserves
its marginal jointly with any other observations made without that path.
The observations can determine the time. -/
theorem sampled {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure β} [IsProbabilityMeasure μ]
    {X : Ω → β} {T : Ω → ℝ} {Y : Ω → ℝ≥0 → ℝ}
    (mx : Measurable X) (mt : Measurable T)
    (hx : HasLaw X μ P) (hy : HasLaw Y (stationaryLaw 1 1) P)
    (hi : IndepFun (fun p => (X p,T p)) Y P) :
    HasLaw (fun p => (stationaryPath 1 1 (Y p) (T p), X p)) ((gaussianReal 0 1).prod μ) P := by
  let U := fun p => (X p,T p)
  have hu : Measurable U := mx.prodMk mt
  have hl : HasLaw U (P.map U) P := ⟨hu.aemeasurable,rfl⟩
  have hp := hi.symm.hasLaw_prod hy hl
  let eval (q : (ℝ≥0 → ℝ) × (β × ℝ)) := (stationaryPath 1 1 q.1 q.2.2, q.2.1)
  have hm : Measurable eval := ((measurable_stationaryPath_uncurry 1 1).comp
    (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst
  refine ⟨hm.comp_aemeasurable hp.aemeasurable, ?_⟩
  change P.map (eval ∘ fun p => (Y p,U p)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hp.aemeasurable, hp.map_eq]
  have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  let mass (x : β) := normal ((fun z => (z,x)) ⁻¹' s)
  have mm : Measurable mass := measurable_measure_prodMk_right hs
  have he (u : β × ℝ) :
      stationaryLaw 1 1 ((fun y => (y,u)) ⁻¹' (eval ⁻¹' s)) = mass u.1 := by
    unfold mass normal
    rw [← (QueueModulation.stationary_evaluation u.2).map_eq, Measure.map_apply
      (measurable_stationaryPath_apply 1 1 u.2) ((show Measurable (fun z : ℝ => (z,u.1)) from measurable_id.prodMk measurable_const) hs)]
    rfl
  simp_rw [he]
  exact hl.lintegral_comp (mm.comp measurable_fst).aemeasurable |>.symm.trans
    (hx.lintegral_comp mm.aemeasurable)

/-- A random time scale preserves the stationary marginal at every
deterministic time if the scale is independent of the path. -/
theorem stationary_eval_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → Time} {Y : Ω → ℝ≥0 → ℝ}
    (hu : Measurable U) (hy : HasLaw Y (stationaryLaw 1 1) P)
    (hind : IndepFun U Y P) :
    HasLaw (fun θ => stationaryPath 1 1 (Y θ) (U θ)) (gaussianReal 0 1) P := by
  have hfn : HasLaw U (P.map U) P := ⟨hu.aemeasurable, rfl⟩
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have h := sampled hu hu hfn hy (hind.comp (measurable_id.prodMk measurable_id) measurable_id)
  have first : HasLaw Prod.fst (gaussianReal 0 1) ((gaussianReal 0 1).prod (P.map U)) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact first.comp h

structure Driver (S : Set (HyperCoord H R)) (G : HyperSpace H R → Time → ℝ) : Prop where
  joint : Measurable (Function.uncurry G)
  reads : ∀ u, Reads S (fun θ => G θ u)
  law : ∀ u, HasLaw (fun θ => G θ u) (gaussianReal 0 1) hyperMeasure

theorem driver (band : Scale ℝ) {Y : HyperSpace H R → ℝ≥0 → ℝ} {Z : HyperSpace H R → ℝ}
    (hy : Reads S Y) (hz : Reads T Z) (hd : Disjoint S T)
    (hl : HasLaw Y (stationaryLaw 1 1) hyperMeasure) :
    Driver (S ∪ T) (fun θ t => stationaryPath 1 1 (Y θ)
      (t / PathSample.logNorm (Real.log band.median) band.logSd (Z θ))) := by
  let rescale (t z : ℝ) := t / PathSample.logNorm (Real.log band.median) band.logSd z
  have hr (t) : Measurable (rescale t) := by unfold rescale PathSample.logNorm; fun_prop
  constructor
  · refine (measurable_stationaryPath_uncurry 1 1).comp
      ((hy.meas.comp measurable_fst).prodMk ?_)
    exact measurable_snd.div ((measurable_const.add
      (measurable_const.mul (hz.meas.comp measurable_fst))).exp)
  · intro t
    exact (hy.pair (hz.comp (hr t))).comp (measurable_stationaryPath_uncurry 1 1)
  · intro t
    exact stationary_eval_law (hu := (hr t).comp hz.meas) hl ((hz.comp (hr t)).indep hy hd.symm)

end Coordinates

variable {H : Type} {R : ℕ} {S T U V : Set (HyperCoord H R)}

/-- A regime cap uses only coordinates outside T. Besides the switch
coordinates, T may include the route draws reserved for a later test. -/
structure Envelope (T : Set (HyperCoord H R)) (C : HyperSpace H R → Time → ℝ) (b : ℝ) : Prop where
  joint : Measurable (Function.uncurry C)
  outside : ∀ u, Reads Tᶜ (fun θ => ENNReal.ofReal (C θ u))
  mean : ∀ u, ∫⁻ θ, ENNReal.ofReal (C θ u) ∂hyperMeasure ≤ ENNReal.ofReal b

omit p in
theorem Envelope.switches {C : HyperSpace H R → Time → ℝ} {b : ℝ}
    (h : Envelope T C b) (u : Time) :
    IndepFun (fun θ => ENNReal.ofReal (C θ u)) (fun θ (k : T) => θ k.1) hyperMeasure :=
  (h.outside u).indep_switch (Set.disjoint_left.mpr fun _ hi ht => hi ht)

omit p in
/-- Restrict the cap before integrating over the regime. Only the cap
must be independent of the event. The underlying load may depend on it. -/
theorem Envelope.restrict {C : HyperSpace H R → Time → ℝ} {b mass : ℝ}
    (h : Envelope (T ∪ S) C b) {A : Set (HyperSpace H R)} (ha : MeasurableSet A)
    (hr : Reads S (A.indicator (fun _ => (1 : ℝ≥0∞)))) (hd : Disjoint S T)
    (hm : hyperMeasure.real A ≤ mass) :
    Envelope T (fun θ u => A.indicator (fun v => C v u) θ) (mass * b) := by
  have eq (u) : (fun θ => ENNReal.ofReal (A.indicator (fun v => C v u) θ)) =
      (fun θ => A.indicator (fun _ => (1 : ℝ≥0∞)) θ * ENNReal.ofReal (C θ u)) := by
    funext θ
    by_cases hθ : θ ∈ A <;> simp [hθ]
  constructor
  · exact h.joint.indicator (measurable_fst ha)
  · intro u
    rw [eq u]
    have hx := (hr.pair (h.outside u)).comp (measurable_fst.mul measurable_snd)
    refine ⟨hx.meas,fun θ θ' e => hx.agree θ θ' ?_⟩
    rintro i (hi | hi)
    · exact e i (Set.disjoint_left.mp hd hi)
    exact e i (fun ht => hi (Or.inl ht))
  · intro u
    have dis : Disjoint S (T ∪ S)ᶜ :=
      Set.disjoint_left.mpr fun _ hi hj => hj (Or.inr hi)
    rw [eq u, lintegral_mul_of_indepFun hr.meas (h.outside u).meas (hr.indep (h.outside u) dis),
      ENNReal.ofReal_mul (measureReal_nonneg.trans hm)]
    refine mul_le_mul' ?_ (h.mean u)
    rw [lintegral_indicator ha, setLIntegral_const, one_mul, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hm

/-- Average over the regime mark and the independent continuous path
before applying the work or rate moment for the unmodulated score. -/
theorem modulated {Z C : HyperSpace H R → ℝ} {G : HyperSpace H R → Time → ℝ} {b : ℝ}
    (hz : Reads U Z) (hl : HasLaw Z (gaussianReal 0 1) hyperMeasure) (hg : Driver V G)
    (hc : Reads S C) (hd : Disjoint U V) (hi : Disjoint (U ∪ V) S)
    (ht : Disjoint ((U ∪ V) ∪ S) T)
    (hb : ∫⁻ θ, ENNReal.ofReal (C θ) ∂hyperMeasure ≤ ENNReal.ofReal b) :
    Envelope T (fun θ u => factor (Z θ) (G θ u) * C θ) (ratio * b) := by
  have hf (u) : Reads (U ∪ V) (fun θ => factor (Z θ) (G θ u)) :=
    (hz.pair (hg.reads u)).comp factor_measurable
  constructor
  · exact (factor_measurable.comp ((hz.meas.comp measurable_fst).prodMk hg.joint)).mul
      (hc.meas.comp measurable_fst)
  · intro u
    have h := ((hf u).pair hc).comp (measurable_fst.mul measurable_snd).ennreal_ofReal
    exact ⟨h.meas,fun θ θ' e => h.agree θ θ' fun i hi => e i (Set.disjoint_left.mp ht hi)⟩
  · intro u
    simp_rw [ENNReal.ofReal_mul (factor_pos _ _).le]
    rw [lintegral_mul_of_indepFun (f := fun θ => ENNReal.ofReal (factor (Z θ) (G θ u)))
      (g := fun θ => ENNReal.ofReal (C θ)) (hf u).meas.ennreal_ofReal hc.meas.ennreal_ofReal
      (((hf u).comp ENNReal.measurable_ofReal).indep (hc.comp ENNReal.measurable_ofReal) hi),
      ENNReal.ofReal_mul ratio_mem.1.le]
    exact mul_le_mul' (mean_le hl (hg.law u) (hz.indep (hg.reads u) hd)) hb

end Unisono.Solutions.Adaptive.Unified.QueueModulation
