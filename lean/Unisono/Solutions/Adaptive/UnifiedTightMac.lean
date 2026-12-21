-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel
public import Unisono.Solutions.Adaptive.UnifiedDeviceLaws
public import Unisono.Spec.Models.UnifiedWorldKernelBridge

/-!
# Background packet loss at the actual packet release

The release time selects the regime. The independent marks and the two
stationary processes retain their marginals because the release and channel
times ignore the corresponding coordinates. Integrate at those random times,
allowing any number of retries, including zero.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Exposure

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive.Unified
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

private theorem sigmoid_cont : Continuous Real.sigmoid :=
  continuous_iff_continuousAt.mpr fun x => (Real.hasDerivAt_sigmoid x).continuousAt

private theorem sigmoid_integral (n : ℕ) (hn : 0 < n) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x) * Real.sigmoid x ^ (n+1))) =
      ENNReal.ofReal (1 / (n:ℝ)) := by
  let f (x : ℝ) := Real.sigmoid x ^ n / (n:ℝ)
  let g (x : ℝ) := Real.exp (-x) * Real.sigmoid x ^ (n+1)
  have hg : Continuous g := (continuous_neg.rexp).mul (sigmoid_cont.pow _)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hnn (x : ℝ) : 0 ≤ g x :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.sigmoid_nonneg _) _)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    convert ((Real.hasDerivAt_sigmoid x).pow n).div_const (n:ℝ) using 1
    unfold g
    rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg, pow_succ]
    have he : Real.sigmoid x ^ (n-1) * Real.sigmoid x = Real.sigmoid x ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    field_simp
    linear_combination -Real.sigmoid x * he
  have hbot : Tendsto f atBot (𝓝 0) := by
    simpa [f, zero_pow hn.ne'] using (Real.tendsto_sigmoid_atBot.pow n).div_const (n:ℝ)
  have htop : Tendsto f atTop (𝓝 (1 / (n:ℝ))) := by
    simpa [f] using (Real.tendsto_sigmoid_atTop.pow n).div_const (n:ℝ)
  have hi : Integrable g := by
    refine integrable_of_intervalIntegral_norm_tendsto (1 / (n:ℝ) - 0)
      (fun _ => hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id ?_
    refine (htop.sub (hbot.comp tendsto_neg_atTop_atBot)).congr' ?_
    filter_upwards with x
    simp only [Real.norm_of_nonneg (hnn _), Function.comp_apply, id_eq]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (hg.intervalIntegrable _ _)).symm
  change (∫⁻ x, ENNReal.ofReal (g x)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn),
    integral_of_hasDerivAt_of_tendsto hd hi hbot htop, sub_zero]

private theorem density_le (μ x : ℝ) {v : ℝ≥0} (hv : 0 < (v:ℝ)) :
    gaussianPDFReal μ v x ≤
      Real.exp (μ + v/2) / Real.sqrt (2 * Real.pi * v) * Real.exp (-x) := by
  unfold gaussianPDFReal
  rw [div_eq_mul_inv (Real.exp _), mul_comm (Real.exp _), mul_assoc _ (Real.exp _) _, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (x - μ - v)]

private theorem density_moment (μ : ℝ) {v : ℝ≥0} (hv : 0 < (v:ℝ)) (n : ℕ) (hn : 0 < n) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.sigmoid x ^ (n+1)) ∂gaussianReal μ v) ≤
      ENNReal.ofReal (Real.exp (μ + v/2) * (1 / (n * Real.sqrt (2 * Real.pi * v)))) := by
  let peak := Real.exp (μ + v/2) / Real.sqrt (2 * Real.pi * v)
  have hp : 0 ≤ peak := by unfold peak; positivity
  have hv' : v ≠ 0 := (NNReal.coe_pos.mp hv).ne'
  rw [gaussianReal_of_var_ne_zero _ hv', lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF _ _) (sigmoid_cont.measurable.pow_const _).ennreal_ofReal,
    show Real.exp (μ + v/2) * (1 / (n * Real.sqrt (2 * Real.pi * v))) = peak * (1/n) by
      unfold peak; ring, ENNReal.ofReal_mul hp, ← sigmoid_integral n hn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [Pi.mul_apply, gaussianPDF_def]
  simp only
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul hp, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (density_le μ x hv)
    (pow_nonneg (Real.sigmoid_nonneg _) _))

private theorem exp_moment (μ : ℝ) (v : ℝ≥0) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂gaussianReal μ v) =
      ENNReal.ofReal (Real.exp (μ + v / 2)) := by
  have hi : Integrable Real.exp (gaussianReal μ v) := by
    simpa using (integrable_exp_mul_gaussianReal (μ := μ) (v := v) 1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos x).le)]
  congr 1
  simpa [mgf] using mgf_gaussianReal (HasLaw.id (μ := gaussianReal μ v)) 1

private theorem retryDensity_real (v : ℝ) (n : ℕ) :
    retryDensity Real.pi v n =
      if n = 0 then (1 : ℝ) else min 1 (1 / (n * Real.sqrt (2 * Real.pi * v))) := by
  have two : (sQ 2 1 : ℝ) = 2 := by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num
  simp only [retryDensity, beq_iff_eq, two]
  rfl

private theorem retry_moment (μ : ℝ) {v : ℝ≥0} (hv : 0 < (v:ℝ)) (n : ℕ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.sigmoid x ^ (n+1)) ∂gaussianReal μ v) ≤
      ENNReal.ofReal (Real.exp (μ + v/2) * retryDensity Real.pi v n) := by
  have he : (∫⁻ x : ℝ, ENNReal.ofReal (Real.sigmoid x ^ (n+1)) ∂gaussianReal μ v) ≤
      ENNReal.ofReal (Real.exp (μ + v/2)) := by
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_).trans_eq (exp_moment μ v)
    rw [pow_succ]
    exact (mul_le_of_le_one_left (Real.sigmoid_nonneg _)
      (pow_le_one₀ (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _))).trans (sigmoid_le_exp _)
  rw [retryDensity_real]
  split
  · rwa [mul_one]
  next hn =>
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ENNReal.ofReal_min]
    exact le_min he (density_moment μ hv n (Nat.pos_of_ne_zero hn))

/-- Selection may correlate with X. It suffices for each mark separately
to be independent of (X, M), with the same marginal law for every index. -/
private theorem selected_mark {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → β} {M : Ω → ℤ} {Z : ℤ → Ω → ℝ}
    {μ : Measure ℝ} (hx : Measurable X) (hm : Measurable M)
    (hz : ∀ m, Measurable (Z m)) (hl : ∀ m, HasLaw (Z m) μ P)
    (hi : ∀ m, IndepFun (fun p => (X p, M p)) (Z m) P) :
    HasLaw (fun p => Z (M p) p) μ P ∧ IndepFun X (fun p => Z (M p) p) P := by
  let Y (p : Ω) := Z (M p) p
  have hy : Measurable Y :=
    (measurable_from_prod_countable_right (f := fun q : ℤ × Ω => Z q.1 q.2) hz).comp
      (hm.prodMk measurable_id)
  have factor (s : Set β) (t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      P (X ⁻¹' s ∩ Y ⁻¹' t) = P (X ⁻¹' s) * μ t := by
    let A : Ω → ℝ≥0∞ := (X ⁻¹' s).indicator 1
    have ha : Measurable A := measurable_one.indicator (hx hs)
    have hind (m : ℤ) : IndepFun (fun p => (A p, M p)) (Z m) P :=
      (hi m).comp (φ := fun q : β × ℤ => (s.indicator (1 : β → ℝ≥0∞) q.1, q.2))
        ((measurable_one.indicator hs |>.comp measurable_fst).prodMk measurable_snd) measurable_id
    have h := lintegral_regimeCoord ha hm hz hl hind
      (F := t.indicator 1) (measurable_one.indicator ht)
    have he : (fun p => A p * t.indicator (1 : ℝ → ℝ≥0∞) (Z (M p) p)) =
        (X ⁻¹' s ∩ Y ⁻¹' t).indicator 1 := by
      funext p
      by_cases a : X p ∈ s <;> by_cases b : Y p ∈ t <;>
        simp [A, Set.indicator, a, b, show Z (M p) p = Y p from rfl]
    rw [he, lintegral_indicator_one ((hx hs).inter (hy ht)), lintegral_indicator_one ht] at h
    exact h.trans (congrArg (· * μ t) (lintegral_indicator_one (hx hs)))
  have law (t : Set ℝ) (ht : MeasurableSet t) : P (Y ⁻¹' t) = μ t := by
    simpa only [Set.preimage_univ, Set.univ_inter, measure_univ, one_mul] using
      factor Set.univ t MeasurableSet.univ ht
  refine ⟨⟨hy.aemeasurable, Measure.ext fun t ht => (Measure.map_apply hy ht).trans (law t ht)⟩,
    indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_⟩
  intro s t hs ht
  exact (factor s t hs ht).trans (congrArg (P (X ⁻¹' s) * ·) (law t ht).symm)

variable {H : Type} {R : ℕ}

private abbrev normal := gaussianReal 0 1

/-- Evaluating a stationary path at an independent random time preserves
its marginal jointly with any other observations made without that path.
The observations can determine the time. -/
private theorem sampled {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure β} [IsProbabilityMeasure μ]
    {X : Ω → β} {T : Ω → ℝ} {Y : Ω → ℝ≥0 → ℝ}
    (mx : Measurable X) (mt : Measurable T)
    (hx : HasLaw X μ P) (hy : HasLaw Y (stationaryLaw 1 1) P)
    (hi : IndepFun (fun p => (X p,T p)) Y P) :
    HasLaw (fun p => (stationaryPath 1 1 (Y p) (T p), X p)) (normal.prod μ) P := by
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

def Ignores {α : Type} (f : UnifiedSpace H R → α) (k : HyperCoord H R) : Prop :=
  ∀ θ θ' ω, (∀ c ≠ k, θ c = θ' c) → f (θ,ω) = f (θ',ω)

/-- The release may see the pause marks in the very same regime. -/
structure ReleaseTimes (i j : H) (rel ct : UnifiedSpace H R → Time) : Prop where
  measurable : Measurable rel
  channel : Measurable ct
  marks : ∀ k, k = LinkDraw.drop ∨ k = LinkDraw.failure ∨ k = LinkDraw.dropModulation →
    ∀ m, Ignores rel (.linkRegimeParam i j k m)
  linkPath : Ignores rel (.linkModGP i j LinkGP.failureAndDrop)
  channelPath : Ignores rel .chModGP
  channelClock : Ignores ct .chModGP

set_option linter.concreteInstances false
variable [law : WorldPrior ℝ]

private def innovation (i j : H) (k : LinkDraw) (rel : UnifiedSpace H R → Time)
    (p : UnifiedSpace H R) : ℝ :=
  p.1 (.linkRegimeParam i j k (PathSample.linkRegime (extractHyper p.1) i j (rel p)))

private theorem innovation_law {β : Type} [MeasurableSpace β] (i j : H) (k : LinkDraw)
    {rel : UnifiedSpace H R → Time} (hr : Measurable rel)
    (off : ∀ m, Ignores rel (.linkRegimeParam i j k m))
    {X : UnifiedSpace H R → β} (hx : Measurable X)
    (hx' : ∀ m, Ignores X (.linkRegimeParam i j k m)) :
    Measurable (innovation i j k rel) ∧ HasLaw (innovation i j k rel) normal unifiedMeasure ∧
      IndepFun X (innovation i j k rel) unifiedMeasure := by
  let M (p : UnifiedSpace H R) := PathSample.linkRegime (extractHyper p.1) i j (rel p)
  let Z (m : ℤ) (p : UnifiedSpace H R) : ℝ := p.1 (.linkRegimeParam i j k m)
  have hm : Measurable M := fp_measurable_linkRegime i j hr
  have hz (m : ℤ) : Measurable (Z m) :=
    (measurable_pi_apply (HyperCoord.linkRegimeParam i j k m : HyperCoord H R)).comp measurable_fst
  have hl (m : ℤ) : HasLaw (Z m) normal unifiedMeasure :=
    hasLaw_unified_hyperCoord (.linkRegimeParam i j k m)
  have hi (m : ℤ) : IndepFun (fun p => (X p, M p)) (Z m) unifiedMeasure := by
    refine indepFun_unified_hyperCoord (.linkRegimeParam i j k m) ⟨0⟩ (hx.prodMk hm) ?_
    intro θ₁ θ₂ ω he
    refine Prod.ext (hx' m _ _ _ he) ?_
    simp (disch := simp) only [M, PathSample.linkRegime, PathSample.linkSwRate,
      extractHyper, extractHyperCoord, he, off m θ₁ θ₂ ω he]
  exact ⟨(measurable_from_prod_countable_right (f := fun q : ℤ × UnifiedSpace H R =>
    Z q.1 q.2) hz).comp (hm.prodMk measurable_id), selected_mark hx hm hz hl hi⟩

private def variance (l : Logit ℝ) : ℝ≥0 :=
  ⟨l.slope ^ 2 * scoreVariance + l.sd ^ 2, by unfold scoreVariance; positivity⟩

private def score (i j h : H) (k : LinkDraw) (l : Logit ℝ) (rel : UnifiedSpace H R → Time)
    (p : UnifiedSpace H R) : ℝ :=
  l.intercept + (l.slope * PathSample.xiNet (extractHyper p.1) h + l.sd * innovation i j k rel p)

private def driver (i j : H) (rel : UnifiedSpace H R → Time) (p : UnifiedSpace H R) : ℝ :=
  PathSample.linkGP (extractHyper p.1) i j LinkGP.failureAndDrop (rel p)

variable {i j : H} {rel ct : UnifiedSpace H R → Time}

private theorem score_ignores (h : H) (k : LinkDraw) (l : Logit ℝ) {key : HyperCoord H R}
    (hr : Ignores rel key)
    (hx : HyperCoord.xiGlobalNet ≠ key) (hy : HyperCoord.xiHostNet h ≠ key)
    (hc : HyperCoord.swLinkCells i j ≠ key) (hs : HyperCoord.swLinkRateG i j ≠ key)
    (hk : ∀ m, HyperCoord.linkRegimeParam i j k m ≠ key) :
    Ignores (score i j h k l rel) key := by
  intro θ θ' ω he
  have hm : PathSample.linkRegime (extractHyper θ) i j (rel (θ, ω)) =
      PathSample.linkRegime (extractHyper θ') i j (rel (θ', ω)) := by
    unfold PathSample.linkRegime PathSample.linkSwRate extractHyper extractHyperCoord
    dsimp only
    rw [he _ hc, he _ hs, hr _ _ _ he]
  unfold score innovation PathSample.xiNet
  dsimp only
  rw [hm, he _ (hk _)]
  simp only [extractHyper,extractHyperCoord,he _ hx,he _ hy]

private theorem score_law (ht : ReleaseTimes i j rel ct) (h : H) (l : Logit ℝ)
    {k : LinkDraw} (hk : k = LinkDraw.drop ∨ k = LinkDraw.failure) :
    Measurable (fun p => (driver i j rel p, score i j h k l rel p)) ∧
    HasLaw (fun p => (driver i j rel p, score i j h k l rel p))
      (normal.prod (gaussianReal l.intercept (variance l))) unifiedMeasure := by
  let X (p : UnifiedSpace H R) := PathSample.xiNet (extractHyper p.1) h
  have hx : Measurable X := by
    unfold X PathSample.xiNet extractHyper extractHyperCoord
    dsimp only
    fun_prop
  have hoff : ∀ m, Ignores X (.linkRegimeParam i j k m) := by
    intro m θ θ' ω he
    simp (disch := simp) only [X,PathSample.xiNet,extractHyper,extractHyperCoord,he]
  obtain ⟨my,hy,hi⟩ := innovation_law i j k ht.measurable
    (ht.marks k (hk.imp_right Or.inl)) hx hoff
  have hfst : HasLaw (fun p : UnifiedSpace H R => p.1) hyperMeasure unifiedMeasure :=
    ⟨measurable_fst.aemeasurable, by
      unfold unifiedMeasure; rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hs := gaussianReal_const_add (fp_hasLaw_gaussian_linear
    ((fp_hasLaw_xiNet h).comp hfst) hy hi l.slope l.sd) l.intercept
  simp only [mul_one, zero_add] at hs
  have ms : Measurable (score i j h k l rel) :=
    measurable_const.add ((measurable_const.mul hx).add (measurable_const.mul my))
  let U (p : UnifiedSpace H R) := rel p / PathSample.logNorm (Real.log law.linkModulationTime.median)
    law.linkModulationTime.logSd (p.1 (.linkModTimeG i j LinkGP.failureAndDrop))
  have mu : Measurable U := ht.measurable.div ((measurable_const.add
    (measurable_const.mul ((measurable_pi_apply (HyperCoord.linkModTimeG i j
      LinkGP.failureAndDrop : HyperCoord H R)).comp measurable_fst))).exp)
  have mg : Measurable (driver i j rel) := (measurable_stationaryPath_uncurry 1 1).comp
    (((measurable_pi_apply (HyperCoord.linkModGP i j LinkGP.failureAndDrop :
      HyperCoord H R)).comp measurable_fst).prodMk mu)
  refine ⟨mg.prodMk ms, sampled ms mu hs (hasLaw_unified_hyperCoord
    (.linkModGP i j LinkGP.failureAndDrop)) ?_⟩
  refine indepFun_unified_hyperCoord (.linkModGP i j LinkGP.failureAndDrop) ⟨fun _ => 0⟩
    (ms.prodMk mu) ?_
  intro θ θ' ω he
  refine Prod.ext (score_ignores h k l ht.linkPath (by simp) (by simp) (by simp) (by simp)
    (fun _ => by simp) _ _ _ he) ?_
  simp (disch := simp) only [extractHyper,extractHyperCoord,he, ht.linkPath θ θ' ω he]

private abbrev triple (l : Logit ℝ) :=
  normal.prod (normal.prod (gaussianReal l.intercept (variance l)))

private def dropDraws (i j h : H) (rel : UnifiedSpace H R → Time) (p : UnifiedSpace H R) :=
  (innovation i j .dropModulation rel p, driver i j rel p, score i j h .drop law.drop rel p)

private def quietDraws (i j h : H) (rel ct : UnifiedSpace H R → Time) (p : UnifiedSpace H R) :=
  (PathSample.chGP (extractHyper p.1) (ct p), driver i j rel p,
    score i j h .failure law.failure rel p)

private theorem drop_law (ht : ReleaseTimes i j rel ct) (h : H) :
    Measurable (dropDraws i j h rel) ∧
    HasLaw (dropDraws i j h rel) (triple law.drop) unifiedMeasure := by
  obtain ⟨mx,hx⟩ := score_law ht h law.drop (Or.inl rfl)
  have hm := ht.marks LinkDraw.dropModulation (Or.inr (Or.inr rfl))
  obtain ⟨mz,hz,hi⟩ := innovation_law i j _ ht.measurable hm mx (by
    intro m θ θ' ω he
    refine Prod.ext ?_ (score_ignores h .drop law.drop (hm m) (by simp) (by simp)
      (by simp) (by simp) (fun _ => by norm_num [LinkDraw.drop,LinkDraw.dropModulation,LinkDraw.count])
        _ _ _ he)
    simp (disch := simp) only [driver,PathSample.linkGP,extractHyper,extractHyperCoord,he,
      hm m θ θ' ω he])
  exact ⟨mz.prodMk mx, hi.symm.hasLaw_prod hz hx⟩

private theorem quiet_law (ht : ReleaseTimes i j rel ct) (h : H) :
    Measurable (quietDraws i j h rel ct) ∧
    HasLaw (quietDraws i j h rel ct) (triple law.failure) unifiedMeasure := by
  obtain ⟨mx,hx⟩ := score_law ht h law.failure (Or.inr rfl)
  let U (p : UnifiedSpace H R) := ct p / PathSample.logNorm (Real.log law.channelModulationTime.median)
    law.channelModulationTime.logSd (p.1 .chModTimeG)
  have mu : Measurable U := ht.channel.div ((measurable_const.add
    (measurable_const.mul ((measurable_pi_apply (HyperCoord.chModTimeG :
      HyperCoord H R)).comp measurable_fst))).exp)
  have mg : Measurable (fun p : UnifiedSpace H R => PathSample.chGP (extractHyper p.1) (ct p)) :=
    (measurable_stationaryPath_uncurry 1 1).comp
      (((measurable_pi_apply (HyperCoord.chModGP : HyperCoord H R)).comp measurable_fst).prodMk mu)
  refine ⟨mg.prodMk mx, sampled mx mu hx (hasLaw_unified_hyperCoord .chModGP) ?_⟩
  refine indepFun_unified_hyperCoord .chModGP ⟨fun _ => 0⟩ (mx.prodMk mu) ?_
  intro θ θ' ω he
  refine Prod.ext (Prod.ext ?_ (score_ignores h .failure law.failure ht.channelPath (by simp)
    (by simp) (by simp) (by simp) (fun _ => by simp) _ _ _ he)) ?_
  · simp (disch := simp) only [driver,PathSample.linkGP,extractHyper,extractHyperCoord,he,
      ht.channelPath θ θ' ω he]
  · simp (disch := simp) only [extractHyper,extractHyperCoord,he,ht.channelClock θ θ' ω he]

private theorem integrate {Y : UnifiedSpace H R → ℝ × ℝ × ℝ} {l : Logit ℝ}
    {F : ℝ × ℝ × ℝ → ℝ} (hy : HasLaw Y (triple l) unifiedMeasure) (hm : Measurable F) :
    (∫⁻ p, ENNReal.ofReal (F (Y p)) ∂unifiedMeasure) =
    ∫⁻ z, ∫⁻ g, ∫⁻ x, ENNReal.ofReal (F (z,g,x)) ∂gaussianReal l.intercept (variance l)
      ∂normal ∂normal := by
  rw [hy.lintegral_comp hm.ennreal_ofReal.aemeasurable,
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun z =>
    lintegral_prod _ (hm.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)).aemeasurable

private def dropValue (q : ℝ × ℝ × ℝ) :=
  Real.exp (q.2.2 + 1) * QueueModulation.factorAt law.dropModWidth q.1 q.2.1

private def dropScale : ℝ := Real.exp (law.drop.intercept + 1 + variance law.drop / 2)

private theorem drop_mean (ht : ReleaseTimes i j rel ct) (h : H) :
    Measurable (fun p => dropValue (dropDraws i j h rel p)) ∧
    (∫⁻ p, ENNReal.ofReal (dropValue (dropDraws i j h rel p)) ∂unifiedMeasure) ≤
      ENNReal.ofReal (dropScale * QueueModulation.ratioAt law.dropModWidth) := by
  obtain ⟨hm,hl⟩ := drop_law ht h
  have mf : Measurable dropValue := (measurable_snd.snd.add_const 1).exp.mul
    ((QueueModulation.factorAt_measurable law.dropModWidth).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine ⟨mf.comp hm, ?_⟩
  have he : (∫⁻ x, ENNReal.ofReal (Real.exp (x + 1)) ∂gaussianReal law.drop.intercept
      (variance law.drop)) = ENNReal.ofReal dropScale :=
    ((gaussianReal_add_const HasLaw.id 1).lintegral_comp
      Real.measurable_exp.ennreal_ofReal.aemeasurable).trans (exp_moment _ _)
  rw [integrate hl mf, ENNReal.ofReal_mul (show 0 ≤ dropScale from (Real.exp_pos _).le)]
  simp only [dropValue, ENNReal.ofReal_mul (Real.exp_pos _).le,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, he,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (QueueModulation.factor_integral_le _) _

private def cap : ℝ := law.failureCap ^ (law.retryLimit + 1)

private def modulation (z g : ℝ) :=
  law.linkFailureMod * Real.tanh g + law.channelFailureMod * Real.tanh z

private def quietValue (q : ℝ × ℝ × ℝ) :=
  cap * Real.sigmoid (q.2.2 + modulation q.1 q.2.1) ^ (law.retryLimit + 1)

private def tilt : ℝ :=
  Real.exp (law.failure.intercept + variance law.failure / 2) *
    retryDensity Real.pi (variance law.failure) law.retryLimit

private def drivers : ℝ := Real.cosh law.linkFailureMod * Real.cosh law.channelFailureMod

private theorem tilt_nonneg : 0 ≤ tilt := by
  unfold tilt
  rw [retryDensity_real]
  split <;> positivity

private theorem driver_mean :
    (∫⁻ z, ∫⁻ g, ENNReal.ofReal (Real.exp (modulation z g)) ∂normal ∂normal) ≤
      ENNReal.ofReal drivers := by
  have h := QueueModulation.exp_tanh_le law.linkFailureMod
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  simp only [modulation, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_const_mul' _ _ hf, drivers, ENNReal.ofReal_mul (Real.cosh_pos _).le]
  exact mul_le_mul' h (QueueModulation.exp_tanh_le _)

variable [support : TimingSupport law]

private theorem failure_mem : law.failureCap ∈ Set.Ioo (0:ℝ) 1 :=
  support.fractions _ (by simp [WorldPrior.fractions])

private theorem cap_nonneg : 0 ≤ cap := pow_nonneg failure_mem.1.le _

private theorem quiet_given (z g : ℝ) :
    (∫⁻ x, ENNReal.ofReal (quietValue (z,g,x))
      ∂gaussianReal law.failure.intercept (variance law.failure)) ≤
        ENNReal.ofReal cap * (ENNReal.ofReal tilt * ENNReal.ofReal (Real.exp (modulation z g))) := by
  let μ := law.failure.intercept
  let v := variance law.failure
  let u := modulation z g
  let n := law.retryLimit
  have hv : 0 < (v:ℝ) := by
    have hs : 0 < law.failure.sd := support.positive _ (by simp [WorldPrior.positiveInputs])
    change 0 < law.failure.slope ^ 2 * scoreVariance + law.failure.sd ^ 2
    unfold scoreVariance
    positivity
  have hs := (sigmoid_cont.measurable.pow_const (n+1)).ennreal_ofReal
  have hl : HasLaw (fun x : ℝ => x + u) (gaussianReal (μ+u) v) (gaussianReal μ v) :=
    gaussianReal_add_const HasLaw.id u
  simp only [quietValue, ENNReal.ofReal_mul cap_nonneg]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  refine (hl.lintegral_comp hs.aemeasurable).trans_le ((retry_moment (μ+u) hv n).trans_eq ?_)
  rw [← ENNReal.ofReal_mul tilt_nonneg, show μ + u + ↑v / 2 = μ + ↑v / 2 + u by ring,
    Real.exp_add, mul_right_comm]
  rfl

private theorem quiet_mean (ht : ReleaseTimes i j rel ct) (h : H) :
    Measurable (fun p => quietValue (quietDraws i j h rel ct p)) ∧
    (∫⁻ p, ENNReal.ofReal (quietValue (quietDraws i j h rel ct p)) ∂unifiedMeasure) ≤
      ENNReal.ofReal (cap * (tilt * drivers)) := by
  obtain ⟨hm,hl⟩ := quiet_law ht h
  have mt := Streaming.continuous_tanh.measurable
  have mf : Measurable quietValue := measurable_const.mul
    ((sigmoid_cont.measurable.comp (measurable_snd.snd.add
      (((mt.comp measurable_snd.fst).const_mul law.linkFailureMod).add
        ((mt.comp measurable_fst).const_mul law.channelFailureMod)))).pow_const _)
  refine ⟨mf.comp hm, ?_⟩
  rw [integrate hl mf]
  refine (lintegral_mono fun z => lintegral_mono (quiet_given z)).trans ?_
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul cap_nonneg,
    ENNReal.ofReal_mul tilt_nonneg]
  exact mul_le_mul_right (mul_le_mul_right driver_mean _) _

omit law support in
theorem queueModulationAt_real (w : ℝ) : queueModulationAt w = QueueModulation.ratioAt w := by
  have h (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = (n : ℝ) / (d : ℝ) := rfl
  have two : (sQ 2 1 : ℝ) = 2 := (h 2 1).trans (by norm_num)
  have four : (sQ 4 1 : ℝ) = 4 := (h 4 1).trans (by norm_num)
  have half : (sQ 1 2 : ℝ) = 1/2 := (h 1 2).trans (by norm_num)
  unfold queueModulationAt QueueModulation.ratioAt
  simp only [two, four, half, Real.cosh_eq, sq]
  rfl

omit support in
private theorem caps_real :
    densityLossCaps Real.pi = (min 1 (2 * (dropScale * QueueModulation.ratioAt law.dropModWidth)),
      min cap (2 * (cap * (tilt * drivers)))) := by
  have two : (sQ 2 1 : ℝ) = 2 := by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num
  unfold densityLossCaps
  simp only [macExhaustionK_eq, queueModulationAt_real, networkVariance_real, two,
    responseVariance, reflectedModulation, dropScale, drivers, tilt, variance, Real.cosh_eq, sq]
  rfl

omit law support in
/-- Use a sum for the worse of the two endpoints, including signed
response slopes. Even for very broad laws the probability ceiling holds. -/
private theorem endpoints {X : UnifiedSpace H R → ℝ} {f : H → UnifiedSpace H R → ℝ} {b c : ℝ}
    (hf : ∀ h, Measurable (f h) ∧ (∫⁻ p, ENNReal.ofReal (f h p) ∂unifiedMeasure) ≤ ENNReal.ofReal b)
    (hn : ∀ h p, 0 ≤ f h p) (hc : ∀ p, X p ≤ c)
    (he : ∀ p, X p ≤ f i p ∨ X p ≤ f j p) :
    ∃ F : UnifiedSpace H R → ℝ, Measurable F ∧ (∀ p, X p ≤ F p) ∧
      (∫⁻ p, ENNReal.ofReal (F p) ∂unifiedMeasure) ≤ ENNReal.ofReal (min c (2*b)) := by
  obtain ⟨mi,bi⟩ := hf i
  obtain ⟨mj,bj⟩ := hf j
  refine ⟨fun p => min c (f i p + f j p), measurable_const.min (mi.add mj), fun p =>
    le_min (hc p) ((he p).elim (fun h => h.trans (le_add_of_nonneg_right (hn _ _)))
      (fun h => h.trans (le_add_of_nonneg_left (hn _ _)))), ?_⟩
  rw [ENNReal.ofReal_min]
  refine le_min ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq
    (by rw [lintegral_const,measure_univ,mul_one])) ?_
  refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
  simp only [ENNReal.ofReal_add (hn i _) (hn j _)]
  rw [lintegral_add_left mi.ennreal_ofReal, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, two_mul]
  exact add_le_add bi bj

omit support in
theorem drop_envelope (ht : ReleaseTimes i j rel ct) :
    ∃ F : UnifiedSpace H R → ℝ, Measurable F ∧
      (∀ p, PathSample.dropProbAt (extractHyper p.1) i j (rel p) ≤ F p) ∧
      (∫⁻ p, ENNReal.ofReal (F p) ∂unifiedMeasure) ≤ ENNReal.ofReal (densityLossCaps Real.pi).1 := by
  rw [caps_real]
  refine endpoints (i := i) (j := j) (drop_mean ht)
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun p => (sigmoid_lt_one _).le) ?_
  intro p
  have endpoint (h : H) (he : PathSample.xiPairNet (extractHyper p.1) i j =
      PathSample.xiNet (extractHyper p.1) h) :
      PathSample.dropProbAt (extractHyper p.1) i j (rel p) ≤ dropValue (dropDraws i j h rel p) := by
    unfold PathSample.dropProbAt
    dsimp only [dropValue,dropDraws,QueueModulation.factorAt]
    rw [he, ← Real.exp_add]
    refine (sigmoid_le_exp _).trans_eq ?_
    rw [show score i j h .drop law.drop rel p + 1 +
      (sigmoid (law.dropModWidth * innovation i j .dropModulation rel p) *
        Real.tanh (driver i j rel p) - 1) = score i j h .drop law.drop rel p +
      sigmoid (law.dropModWidth * innovation i j .dropModulation rel p) *
        Real.tanh (driver i j rel p) by ring]
    rw [add_assoc law.drop.intercept]
    rfl
  rcases le_total (PathSample.xiNet (extractHyper p.1) i)
    (PathSample.xiNet (extractHyper p.1) j) with h|h
  · exact Or.inr (endpoint j (max_eq_right h))
  · exact Or.inl (endpoint i (max_eq_left h))

theorem mac_envelope (ht : ReleaseTimes i j rel ct) :
    ∃ F : UnifiedSpace H R → ℝ, Measurable F ∧
      (∀ p, PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^
        (law.retryLimit + 1) ≤ F p) ∧
      (∫⁻ p, ENNReal.ofReal (F p) ∂unifiedMeasure) ≤ ENNReal.ofReal (densityLossCaps Real.pi).2 := by
  rw [caps_real]
  refine endpoints (i := i) (j := j) (quiet_mean ht)
    (fun _ _ => mul_nonneg cap_nonneg (pow_nonneg (Real.sigmoid_nonneg _) _))
    (fun _ => pow_le_pow_left₀ (mul_nonneg failure_mem.1.le (sigmoid_pos _).le)
      (mul_le_of_le_one_right failure_mem.1.le (sigmoid_lt_one _).le) _) ?_
  intro p
  have endpoint (h : H) (he : PathSample.xiPairNet (extractHyper p.1) i j =
      PathSample.xiNet (extractHyper p.1) h) :
      PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^ (law.retryLimit + 1) ≤
        quietValue (quietDraws i j h rel ct p) := by
    unfold PathSample.macFailProb
    simp only [mul_zero, lt_irrefl, ↓reduceIte, add_zero, mul_pow, he]
    rw [add_assoc law.failure.intercept, add_assoc (law.failure.intercept + _)]
    exact le_rfl
  rcases le_total (PathSample.xiNet (extractHyper p.1) i)
    (PathSample.xiNet (extractHyper p.1) j) with h|h
  · exact Or.inr (endpoint j (max_eq_right h))
  · exact Or.inl (endpoint i (max_eq_left h))

end Unisono.Solutions.Tight.Exposure
