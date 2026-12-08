/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceAggregates
public import Unisono.Solutions.Adaptive.UnifiedSliceLinkDelay
public import Unisono.Solutions.Adaptive.UnifiedIndepWindow

/-!
# Random-Time Device Outlier, Callback-Jitter, Median-L2, and Static-Slice Lifting Bounds

Provides sharp, reusable static-slice probability and expectation bounds on `UnifiedWorld` for
actual **random** device callback times `tOf b q` (`source.capture (b * capBlock)` and
`(speaker r).out (b * outBlock)`):

1. **Mills-ratio Gaussian tail & optimal-tilt binomial Chernoff bound (`Section 1`):**
   - `gaussianReal_Ioi_le_div`: for `0 < a`,
     `gaussianReal 0 1 (Set.Ioi a) ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2)) / (2 * a))`.
   - `dynMeasure_binomial_ge_tilt_le` & `dynMeasure_binomial_ge_chernoff_le`: sharp optimal-tilt
     Chernoff bound `((N * p / K) ^ K) * ((N * (1 - p) / (N - K)) ^ (N - K))` on independent
     `unitUniform` coordinates.
   - `condMeasure_devOutlier_ge_randTime_multiband_le`: generic multi-band device-outlier tail
     bound for **arbitrary** random callback times `tOf b q ∈ [t₀, t₀ + W]`.
   - `condMeasure_devCbJitter_set_randTime_gt_le`: uniform callback-jitter tail bound over a
     finite block set `S` at **arbitrary** random callback times `tOf b q ∈ [t₀, t₀ + W]`.
2. **Random-time Young-tightened median-of-131 L2 bound (`Section 2`):**
   - `condMeasure_devReport_median_sq_le_randTime`: proves the exact sharp L2 expectation bound
     `(131 / 11) * ((21 / 20) * (6 / 10 ^ 8) + 21 * (qStep / 2) ^ 2)` for ANY measurable random
     times `tOf b q` independent of `{devRegimeParam x 2 m, devRegimeParam x 3 m, devReportGP x}`,
     together with `devTimeOf_eq_of_indep_reportCoords` certifying that `UnifiedWorld`'s capture
     and playback device callback times satisfy this independence condition.
3. **Static-slice lifting & pointwise `maxDevWanderLipSq` bounds (`Section 3`):**
   - `sliceMeasure_of_condMeasure_le` and `sliceMeasure_lintegral_of_condMeasure_le`: lift
     pointwise-in-`θ_s ∈ E_s` `condMeasure` probability and expectation bounds directly to
     `sliceMeasure (staticHyperSlice E_s)`.
   - `maxDevWanderLipSq_le_of_bounds`: deterministic pointwise upper bound on
     `maxDevWanderLipSq dep (extractHyper θ)` on any static box bounding wander amplitudes and
     timescales.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub
  Tame backlog)
open Unisono.Spec.StreamingWorld (backlog_nonneg continuous_tanh)

variable {H : Type} {R : ℕ}

/-! ## Local private helpers -/

private theorem nonempty_dynHyperSpace_db : Nonempty (DynHyperSpace H R) := by
  have h1 : (dynHyperMeasure (H := H) (R := R)) Set.univ = 1 := measure_univ
  by_contra h'; rw [not_nonempty_iff] at h'
  have : (Set.univ : Set (DynHyperSpace H R)) = ∅ := Set.eq_empty_of_isEmpty _
  simp [this] at h1

private theorem nonempty_dynSpace_db : Nonempty (DynSpace H R) := by
  have h1 : (dynMeasure (H := H) (R := R)) Set.univ = 1 := measure_univ
  by_contra h'; rw [not_nonempty_iff] at h'
  have : (Set.univ : Set (DynSpace H R)) = ∅ := Set.eq_empty_of_isEmpty _
  simp [this] at h1

private theorem unitUniform_Iio_le_db (p : ℝ) :
    unitUniform (Set.Iio p) ≤ ENNReal.ofReal p := by
  unfold unitUniform
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, inv_one, one_mul]
  have hle : volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio p) ≤ volume (Set.Ioo (0 : ℝ) p) :=
    measure_mono fun x hx => ⟨hx.1.1, hx.2⟩
  exact hle.trans (by rw [Real.volume_Ioo, sub_zero])

private theorem dynHyperMeasure_switch_pos_le_db {sw : DynHyperSpace H R → Cells}
    (hmp : MeasurePreserving sw dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
    {lamSw t₀ W : ℝ} (hlam : 0 ≤ lamSw) (hW : 0 ≤ W) :
    dynHyperMeasure {θ_d : DynHyperSpace H R |
        0 < pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀)}
      ≤ ENNReal.ofReal (lamSw * W) := by
  have hle : lamSw * t₀ ≤ lamSw * (t₀ + W) := by nlinarith
  have hdir0 : Measure.dirac (1 : ℝ) (Set.Iic (0 : ℝ)) = 0 := by simp
  have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) hdir0 hle
  have hm_sub : Measurable fun c : Cells =>
      pausedPath c (lamSw * (t₀ + W)) - pausedPath c (lamSw * t₀) :=
    (measurable_pausedPath _).sub (measurable_pausedPath _)
  have hcomp_law : Measure.map (fun θ_d =>
        pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀))
      dynHyperMeasure
      = pauseLaw (Real.toNNReal (1 * (lamSw * (t₀ + W) - lamSw * t₀))) (Measure.dirac 1) := by
    have heq : (fun θ_d =>
          pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀))
        = (fun c => pausedPath c (lamSw * (t₀ + W)) - pausedPath c (lamSw * t₀)) ∘ sw := rfl
    rw [heq, ← Measure.map_map hm_sub hmp.measurable, hmp.map_eq, hlaw.map_eq]
    simp only [NNReal.coe_one]
  have hset : {θ_d : DynHyperSpace H R |
        0 < pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀)}
      = (fun θ_d =>
          pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀))
        ⁻¹' Set.Ioi 0 := rfl
  have hm_tot : Measurable fun θ_d : DynHyperSpace H R =>
      pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀) :=
    hm_sub.comp hmp.measurable
  rw [hset, ← Measure.map_apply hm_tot measurableSet_Ioi, hcomp_law]
  have hsub_ne : Set.Ioi (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := fun _ hx h0 => by
    rw [Set.mem_singleton_iff] at h0; subst h0; exact lt_irrefl 0 hx
  refine (measure_mono hsub_ne).trans ((pauseLaw_dirac_one_ne_zero_le _).trans ?_)
  have hdiff : 1 * (lamSw * (t₀ + W) - lamSw * t₀) = lamSw * W := by ring
  rw [hdiff, Real.coe_toNNReal _ (mul_nonneg hlam hW)]

private theorem backlog_switchedCox_eq_zero_of_raw_db
    {sw : Time → ℝ} {lamSw : ℝ} {rate₁ rate₂ : ℤ → Time → ℝ}
    {mean₁ mean₂ : ℤ → ℝ} {p₁ p₂ : ℤ → Time → ℝ} {t : Time}
    (h0 : backlog (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ p₁ p₂) t = 0) :
    backlog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ p₁ p₂) t = 0 := by
  unfold switchedCox; dsimp only
  split_ifs with h
  · exact h0
  · refine le_antisymm ?_ (backlog_nonneg _ _)
    unfold backlog
    refine csSup_le ⟨0, t, le_rfl, by ring⟩ ?_
    rintro y ⟨u, hu, rfl⟩; linarith

/-- Joint measurability of `(θ, t) ↦ f θ t` whenever `f · t` is measurable for every `t` and
`f θ ·` is right-continuous at every `t`. -/
private theorem measurable_rightContinuous_prod_db {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → Time → ℝ} (hf_m : ∀ t, Measurable fun θ => f θ t)
    (hf_rc : ∀ θ t, ContinuousWithinAt (f θ) (Set.Ici t) t) :
    Measurable fun p : Θ × Time => f p.1 p.2 := by
  let approx : ℕ → Θ × Time → ℝ := fun n p =>
    f p.1 ((⌈((2 : ℝ) ^ n) * p.2⌉ : ℝ) / ((2 : ℝ) ^ n))
  have hm_approx : ∀ n : ℕ, Measurable (approx n) := fun n => by
    let kOf : Θ × Time → ℤ := fun p => ⌈((2 : ℝ) ^ n) * p.2⌉
    have hk_m : Measurable kOf :=
      Int.measurable_ceil.comp (measurable_const.mul measurable_snd)
    have heq : approx n = fun p =>
        ∑' k : ℤ, if k = kOf p then f p.1 ((k : ℝ) / ((2 : ℝ) ^ n)) else 0 := by
      funext p; rw [tsum_ite_eq]
    rw [heq]
    exact Measurable.tsum fun k =>
      ((hf_m ((k : ℝ) / ((2 : ℝ) ^ n))).comp measurable_fst).ite
        (measurableSet_eq_fun measurable_const hk_m) measurable_const
  refine measurable_of_tendsto_metrizable hm_approx (tendsto_pi_nhds.mpr fun p => ?_)
  have hge : ∀ n : ℕ, p.2 ≤ ((⌈((2 : ℝ) ^ n) * p.2⌉ : ℝ) / ((2 : ℝ) ^ n)) := fun n => by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ h2pos, mul_comm]
    exact Int.le_ceil _
  have hle : ∀ n : ℕ, ((⌈((2 : ℝ) ^ n) * p.2⌉ : ℝ) / ((2 : ℝ) ^ n))
      ≤ p.2 + (1 / 2 : ℝ) ^ n := fun n => by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hlt : (⌈((2 : ℝ) ^ n) * p.2⌉ : ℝ) ≤ ((2 : ℝ) ^ n) * p.2 + 1 :=
      (Int.ceil_lt_add_one _).le
    rw [div_le_iff₀ h2pos, add_mul]
    have hmul : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    linarith
  have htend_t : Tendsto (fun n : ℕ => ((⌈((2 : ℝ) ^ n) * p.2⌉ : ℝ) / ((2 : ℝ) ^ n)))
      atTop (𝓝 p.2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hge hle
    have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have htend_Ici : Tendsto (fun n : ℕ => ((⌈((2 : ℝ) ^ n) * p.2⌉ : ℝ) / ((2 : ℝ) ^ n)))
      atTop (𝓝[Set.Ici p.2] p.2) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_t
      (Eventually.of_forall hge)
  exact (hf_rc p.1 p.2).tendsto.comp htend_Ici

/-- Product-of-products commutation equivalence `(α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ)`. -/
private def prodProdProdCommMeas {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] :
    ((α × β) × (γ × δ)) ≃ᵐ ((α × γ) × (β × δ)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private theorem measurePreserving_prodProdProdComm_db {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ)
    [IsProbabilityMeasure μα] [IsProbabilityMeasure μβ]
    [IsProbabilityMeasure μγ] [IsProbabilityMeasure μδ] :
    MeasurePreserving (prodProdProdCommMeas (α := α) (β := β) (γ := γ) (δ := δ))
      ((μα.prod μβ).prod (μγ.prod μδ)) ((μα.prod μγ).prod (μβ.prod μδ)) := by
  refine ⟨prodProdProdCommMeas.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun S₁ S₂ hS₁ hS₂ => ?_
  rw [Measure.map_apply prodProdProdCommMeas.measurable (hS₁.prod hS₂)]
  -- Verify on rectangles `S₁ = A ×ˢ C`, `S₂ = B ×ˢ D` via `lintegral_prod`!
  have h1 : ((μα.prod μβ).prod (μγ.prod μδ))
        (prodProdProdCommMeas ⁻¹' (S₁ ×ˢ S₂))
      = ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d,
          (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, c), (b, d))
          ∂μδ ∂μγ ∂μβ ∂μα := by
    have hm : Measurable fun p : (α × β) × (γ × δ) =>
        (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) (prodProdProdCommMeas p) :=
      (measurable_const.indicator (hS₁.prod hS₂)).comp prodProdProdCommMeas.measurable
    rw [← setLIntegral_one, ← lintegral_indicator (prodProdProdCommMeas.measurable (hS₁.prod hS₂))]
    have hind : ∀ p : (α × β) × (γ × δ),
        (prodProdProdCommMeas ⁻¹' (S₁ ×ˢ S₂)).indicator (fun _ => (1 : ℝ≥0∞)) p
          = (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) (prodProdProdCommMeas p) := fun p => by
      by_cases hp : prodProdProdCommMeas p ∈ S₁ ×ˢ S₂ <;> simp [hp]
    simp_rw [hind]
    rw [lintegral_prod _ hm.aemeasurable]
    refine (lintegral_prod _ (Measurable.lintegral_prod_right' hm).aemeasurable).trans ?_
    refine lintegral_congr fun a => lintegral_congr fun b => ?_
    exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have h2 : (μα.prod μγ) S₁ * (μβ.prod μδ) S₂
      = ∫⁻ a, ∫⁻ c, ∫⁻ b, ∫⁻ d,
          (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, c), (b, d))
          ∂μδ ∂μβ ∂μγ ∂μα := by
    have hm : Measurable fun q : (α × γ) × (β × δ) =>
        (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) q :=
      measurable_const.indicator (hS₁.prod hS₂)
    rw [← Measure.prod_prod, ← setLIntegral_one, ← lintegral_indicator (hS₁.prod hS₂)]
    rw [lintegral_prod _ hm.aemeasurable]
    refine (lintegral_prod _ (Measurable.lintegral_prod_right' hm).aemeasurable).trans ?_
    refine lintegral_congr fun a => lintegral_congr fun c => ?_
    exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [h1, h2]
  refine lintegral_congr fun a => ?_
  have hinner_m : Measurable fun q : γ × β =>
      ∫⁻ d, (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, q.1), (q.2, d)) ∂μδ := by
    have hm0 : Measurable fun x : (γ × β) × δ =>
        (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, x.1.1), (x.1.2, x.2)) :=
      (measurable_const.indicator (hS₁.prod hS₂)).comp
        ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact Measurable.lintegral_prod_right' hm0
  exact (lintegral_lintegral_swap (f := fun c b =>
    ∫⁻ d, (S₁ ×ˢ S₂).indicator (fun _ => (1 : ℝ≥0∞)) ((a, c), (b, d)) ∂μδ)
    hinner_m.aemeasurable).symm

/-- Regime-indexed `Set.Ioi` bound on `dynHyperMeasure` for any `mOf` depending only on
`swHostCells h`, via `dynHyperMeasure_lintegral_at_regime_le`. -/
private theorem dynHyperMeasure_devRegime_Ioi_le (x : Option (Fin R)) (idx : Fin 8) (h : H)
    {mOf : DynHyperSpace H R → ℤ} (hm : Measurable mOf)
    (hm_dep : ∀ θ₁ θ₂ : DynHyperSpace H R,
      θ₁ ⟨.swHostCells h, rfl⟩ = θ₂ ⟨.swHostCells h, rfl⟩ → mOf θ₁ = mOf θ₂)
    (a : ℝ) :
    dynHyperMeasure {θ_d : DynHyperSpace H R |
        a < θ_d ⟨.devRegimeParam x idx (mOf θ_d), rfl⟩}
      ≤ gaussianReal 0 1 (Set.Ioi a) := by
  classical
  let P : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.devRegimeParam x idx m, rfl⟩
  let f : ℤ → DynHyperSpace H R → ℝ≥0∞ := fun m θ_d =>
    ({θ_d' : DynHyperSpace H R | a < θ_d' ⟨.devRegimeParam x idx m, rfl⟩}).indicator
      (fun _ => (1 : ℝ≥0∞)) θ_d
  have hAm : ∀ m : ℤ,
      MeasurableSet {θ_d : DynHyperSpace H R | a < θ_d ⟨.devRegimeParam x idx m, rfl⟩} :=
    fun m => measurableSet_lt measurable_const
      (mp_dynHyper_coord ⟨.devRegimeParam x idx m, rfl⟩).measurable
  have hfm : ∀ m : ℤ, Measurable (f m) := fun m => measurable_const.indicator (hAm m)
  have hEq : dynHyperMeasure {θ_d : DynHyperSpace H R |
        a < θ_d ⟨.devRegimeParam x idx (mOf θ_d), rfl⟩}
      = ∫⁻ θ_d, f (mOf θ_d) θ_d ∂dynHyperMeasure := by
    have hSm : MeasurableSet {θ_d : DynHyperSpace H R |
        a < θ_d ⟨.devRegimeParam x idx (mOf θ_d), rfl⟩} := by
      have hu : {θ_d : DynHyperSpace H R | a < θ_d ⟨.devRegimeParam x idx (mOf θ_d), rfl⟩}
          = ⋃ m : ℤ, ({θ_d | mOf θ_d = m} ∩ {θ_d | a < θ_d ⟨.devRegimeParam x idx m, rfl⟩}) := by
        ext θ_d; simp
      rw [hu]
      exact MeasurableSet.iUnion fun m =>
        (measurableSet_eq_fun hm measurable_const).inter (hAm m)
    rw [← setLIntegral_one, ← lintegral_indicator hSm]
    refine lintegral_congr fun θ_d => ?_
    by_cases hmem : a < θ_d ⟨.devRegimeParam x idx (mOf θ_d), rfl⟩ <;> simp [f, hmem]
  rw [hEq]
  refine dynHyperMeasure_lintegral_at_regime_le hm P hfm ?_ ?_ fun m => ?_
  · intro u v u'
    refine hm_dep _ _ ?_
    have hnot : ¬ P ⟨.swHostCells h, rfl⟩ := by rintro ⟨m, hm'⟩; cases hm'
    simp [splitPiEquiv, hnot]
  · intro m u v v'
    have hmemP : P ⟨.devRegimeParam x idx m, rfl⟩ := ⟨m, rfl⟩
    dsimp only [f]
    have hsame : (splitPiEquiv P (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)
          ⟨.devRegimeParam x idx m, rfl⟩
        = (splitPiEquiv P (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')
          ⟨.devRegimeParam x idx m, rfl⟩ := by
      change dite (P ⟨.devRegimeParam x idx m, rfl⟩) _ _
          = dite (P ⟨.devRegimeParam x idx m, rfl⟩) _ _
      rw [dite_eq_left hmemP, dite_eq_left hmemP]
    show ({θ_d' : DynHyperSpace H R |
        a < θ_d' ⟨.devRegimeParam x idx m, rfl⟩}).indicator (fun _ => (1 : ℝ≥0∞)) _
      = ({θ_d' : DynHyperSpace H R |
        a < θ_d' ⟨.devRegimeParam x idx m, rfl⟩}).indicator (fun _ => (1 : ℝ≥0∞)) _
    by_cases hlt : a < (splitPiEquiv P (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)
        ⟨.devRegimeParam x idx m, rfl⟩
    · rw [Set.indicator_of_mem hlt, Set.indicator_of_mem (by show a < _; rwa [← hsame])]
    · rw [Set.indicator_of_notMem hlt, Set.indicator_of_notMem (by show ¬ a < _; rwa [← hsame])]
  · rw [lintegral_indicator (hAm m), setLIntegral_one]
    have hmp : MeasurePreserving (fun θ_d : DynHyperSpace H R =>
        θ_d ⟨.devRegimeParam x idx m, rfl⟩) dynHyperMeasure (gaussianReal 0 1) := by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.devRegimeParam x idx m, rfl⟩
    change dynHyperMeasure ((fun θ_d : DynHyperSpace H R =>
      θ_d ⟨.devRegimeParam x idx m, rfl⟩) ⁻¹' Set.Ioi a) ≤ _
    rw [hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet]

/-! ## Section 1: Mills-ratio Gaussian tail, optimal binomial Chernoff, and random-time bounds -/

section MillsAndRandomTimeDevice

/-- **Elementary Mills-ratio Gaussian tail bound:** for every `0 < a`,
`gaussianReal 0 1 (Set.Ioi a) ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2)) / (2 * a))`. -/
theorem gaussianReal_Ioi_le_div {a : ℝ} (ha : 0 < a) :
    gaussianReal 0 1 (Set.Ioi a)
      ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2)) / (2 * a)) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ measurableSet_Ioi]
  have hpi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    have h4 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith)
  have hpdf_le : ∀ x ∈ Set.Ioi a,
      gaussianPDF 0 1 x
        ≤ ENNReal.ofReal ((1 / (2 * a)) * (x * Real.exp (-(x ^ 2 / 2)))) := fun x hx => by
    have hxa : a < x := Set.mem_Ioi.mp hx
    unfold gaussianPDF gaussianPDFReal
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hcoeff : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hpi
    have hfrac : (1 : ℝ) ≤ x / a := (one_le_div ha).mpr hxa.le
    have hexp_eq : -x ^ 2 / 2 = -(x ^ 2 / 2) := by ring
    rw [hexp_eq]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))
        ≤ (1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
      _ ≤ (1 / 2 : ℝ) * ((x / a) * Real.exp (-(x ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (Real.exp_pos _).le hfrac) (by norm_num)
      _ = (1 / (2 * a)) * (x * Real.exp (-(x ^ 2 / 2))) := by ring
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2 / 2)))
        (x * Real.exp (-(x ^ 2 / 2))) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hdiv : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (2 * x / 2) x := hsq.div_const 2
      have hneg := hdiv.neg
      rw [show -(2 * x / 2) = -x by ring] at hneg
      exact hneg
    have h2 : HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2 / 2)))
        (-(Real.exp (-(x ^ 2 / 2)) * (-x))) x := ((Real.hasDerivAt_exp _).comp x h1).neg
    rwa [show -(Real.exp (-(x ^ 2 / 2)) * (-x)) = x * Real.exp (-(x ^ 2 / 2)) by ring] at h2
  have htend : Tendsto (fun t : ℝ => -Real.exp (-(t ^ 2 / 2))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => -(t ^ 2 / 2)) atTop atBot := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hdiv : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
        Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsq
      exact tendsto_neg_atTop_atBot.comp hdiv
    have h0 : Tendsto (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa only [neg_zero] using h0.neg
  have hnn : ∀ x ∈ Set.Ioi a, 0 ≤ x * Real.exp (-(x ^ 2 / 2)) := fun x hx =>
    mul_nonneg (ha.trans (Set.mem_Ioi.mp hx)).le (Real.exp_pos _).le
  have hint_eq : IntegrableOn (fun x : ℝ => x * Real.exp (-(x ^ 2 / 2))) (Set.Ioi a) volume
      ∧ ∫ x in Set.Ioi a, x * Real.exp (-(x ^ 2 / 2)) = Real.exp (-(a ^ 2 / 2)) := by
    have h1 := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
    have h2 := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
    exact ⟨h2, by simpa using h1⟩
  calc ∫⁻ x in Set.Ioi a, gaussianPDF 0 1 x
      ≤ ∫⁻ x in Set.Ioi a, ENNReal.ofReal ((1 / (2 * a)) * (x * Real.exp (-(x ^ 2 / 2)))) :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpdf_le)
    _ = ENNReal.ofReal (∫ x in Set.Ioi a, (1 / (2 * a)) * (x * Real.exp (-(x ^ 2 / 2)))) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal (hint_eq.1.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
            mul_nonneg (by positivity) (hnn x hx))
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2 / 2)) / (2 * a)) := by
        rw [integral_const_mul, hint_eq.2, one_div_mul_eq_div]

/-- Optimal-tilt Chernoff upper bound on `P(Bin(N, p) ≥ K)` for `0 < p`, `1 ≤ K < N`:
`((N * p / K) ^ K) * ((N * (1 - p) / (N - K)) ^ (N - K))`. -/
def binomChernoffUB (N : ℕ) (p : ℝ) (K : ℕ) : ℝ :=
  ((N : ℝ) * p / (K : ℝ)) ^ K * ((N : ℝ) * (1 - p) / ((N - K : ℕ) : ℝ)) ^ (N - K)

theorem binomChernoffUB_nonneg {N K : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomChernoffUB N p K := by
  unfold binomChernoffUB
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- **Arbitrary-tilt Chernoff bound (`α ≥ 1`) for independent `unitUniform` coordinates on
`dynMeasure`:** `P(K ≤ #{b ∈ S | val b (ω (c b)) < p}) ≤ α^(-K) * (1 + p * (α - 1))^S.card`. -/
theorem dynMeasure_binomial_ge_tilt_le {ι : Type*} [DecidableEq ι]
    (c : ι → DynCoord H R) (hc_inj : Function.Injective c)
    (val : (b : ι) → (c b).Val → ℝ) (hval_m : ∀ b, Measurable (val b))
    (hval_law : ∀ b, Measure.map (val b) (dynCoordLaw (c b)) = unitUniform)
    (S : Finset ι) {p α : ℝ} (hp : 0 ≤ p) (hα : 1 ≤ α) (K : ℕ) :
    dynMeasure {ω : DynSpace H R | K ≤ (S.filter fun b => val b (ω (c b)) < p).card}
      ≤ ENNReal.ofReal ((α ^ K)⁻¹ * (1 + p * (α - 1)) ^ S.card) := by
  let A : ι → Set (DynSpace H R) := fun b => {ω | val b (ω (c b)) < p}
  have hAm : ∀ b, MeasurableSet (A b) := fun b =>
    measurableSet_lt ((hval_m b).comp (mp_dyn_coord (c b)).measurable) measurable_const
  let e1 : ℝ≥0∞ := ENNReal.ofReal (α - 1)
  have he1_nn : 0 ≤ α - 1 := sub_nonneg.mpr hα
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  let X : ι → DynSpace H R → ℝ≥0∞ := fun b ω => 1 + (A b).indicator (fun _ => e1) ω
  have hind : iIndepFun (fun b (ω : DynSpace H R) => val b (ω (c b)))
      (dynMeasure (H := H) (R := R)) := by
    have hi0 : iIndepFun (fun i (ω : DynSpace H R) => ω i) dynMeasure :=
      iIndepFun_infinitePi (P := dynCoordLaw (H := H) (R := R)) (fun _ => measurable_id)
    exact (hi0.precomp hc_inj).comp val hval_m
  have hmeasA : ∀ b, dynMeasure (A b) ≤ ENNReal.ofReal p := fun b => by
    have hmp := mp_dyn_coord (H := H) (R := R) (c b)
    have hmp' : MeasurePreserving (fun ω : DynSpace H R => val b (ω (c b)))
        dynMeasure unitUniform := by
      refine ⟨(hval_m b).comp hmp.measurable, ?_⟩
      have hcomp : (fun ω : DynSpace H R => val b (ω (c b)))
          = val b ∘ (fun ω : DynSpace H R => ω (c b)) := rfl
      rw [hcomp, ← Measure.map_map (hval_m b) hmp.measurable, hmp.map_eq, hval_law b]
    change dynMeasure ((fun ω : DynSpace H R => val b (ω (c b))) ⁻¹' Set.Iio p) ≤ _
    rw [hmp'.measure_preimage measurableSet_Iio.nullMeasurableSet]
    exact unitUniform_Iio_le_db p
  have hprod_le : ∫⁻ ω, (∏ b ∈ S, X b ω) ∂dynMeasure
      ≤ ENNReal.ofReal ((1 + p * (α - 1)) ^ S.card) := by
    have hexpand : ∀ ω : DynSpace H R,
        ∏ b ∈ S, X b ω
          = ∑ T ∈ S.powerset, (⋂ b ∈ T, A b).indicator (fun _ => e1 ^ T.card) ω := fun ω => by
      have h1 : ∏ b ∈ S, X b ω
          = ∑ T ∈ S.powerset, ∏ b ∈ T, (A b).indicator (fun _ => e1) ω := by
        have hcomm : ∏ b ∈ S, X b ω
            = ∏ b ∈ S, ((A b).indicator (fun _ => e1) ω + 1) :=
          Finset.prod_congr rfl fun b _ => add_comm _ _
        rw [hcomm, Finset.prod_add]
        refine Finset.sum_congr rfl fun T _ => by simp
      rw [h1]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hmem : ω ∈ ⋂ b ∈ T, A b
      · rw [Set.indicator_of_mem hmem]
        have hall : ∀ b ∈ T, (A b).indicator (fun _ => e1) ω = e1 := fun b hb =>
          Set.indicator_of_mem (Set.mem_iInter₂.mp hmem b hb) _
        rw [Finset.prod_congr rfl hall, Finset.prod_const]
      · rw [Set.indicator_of_notMem hmem]
        simp only [Set.mem_iInter, not_forall] at hmem
        obtain ⟨b, hbT, hnb⟩ := hmem
        exact Finset.prod_eq_zero hbT (Set.indicator_of_notMem hnb _)
    simp_rw [hexpand]
    rw [lintegral_finsetSum _ fun T _ =>
      measurable_const.indicator (Finset.measurableSet_biInter T fun b _ => hAm b)]
    have hterm : ∀ T ∈ S.powerset,
        ∫⁻ ω, (⋂ b ∈ T, A b).indicator (fun _ => e1 ^ T.card) ω ∂dynMeasure
          ≤ (ENNReal.ofReal p * e1) ^ T.card := fun T _ => by
      rw [lintegral_indicator (Finset.measurableSet_biInter T fun b _ => hAm b),
        setLIntegral_const]
      have hmeas_inter : dynMeasure (⋂ b ∈ T, A b) = ∏ b ∈ T, dynMeasure (A b) :=
        iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind T
          (sets := fun _ => Set.Iio p) (fun _ _ => measurableSet_Iio)
      rw [hmeas_inter, mul_pow, mul_comm]
      have hpr : ∏ b ∈ T, dynMeasure (A b) ≤ ∏ _b ∈ T, ENNReal.ofReal p :=
        Finset.prod_le_prod fun b _ => hmeasA b
      rw [Finset.prod_const] at hpr
      exact mul_le_mul_left hpr _
    calc ∑ T ∈ S.powerset,
            ∫⁻ ω, (⋂ b ∈ T, A b).indicator (fun _ => e1 ^ T.card) ω ∂dynMeasure
        ≤ ∑ T ∈ S.powerset, (ENNReal.ofReal p * e1) ^ T.card := Finset.sum_le_sum hterm
      _ = (1 + ENNReal.ofReal p * e1) ^ S.card := by
          have h1 : (1 + ENNReal.ofReal p * e1) ^ S.card
              = ∏ _b ∈ S, (ENNReal.ofReal p * e1 + 1) := by
            rw [add_comm, Finset.prod_const]
          rw [h1, Finset.prod_add]
          refine Finset.sum_congr rfl fun T _ => by simp [Finset.prod_const]
      _ = ENNReal.ofReal ((1 + p * (α - 1)) ^ S.card) := by
          rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg hp he1_nn),
            ENNReal.ofReal_pow (by nlinarith)]
  have hmarkov : ENNReal.ofReal (α ^ K)
        * dynMeasure {ω : DynSpace H R | K ≤ (S.filter fun b => val b (ω (c b)) < p).card}
      ≤ ∫⁻ ω, (∏ b ∈ S, X b ω) ∂dynMeasure := by
    let E : Set (DynSpace H R) :=
      {ω : DynSpace H R | K ≤ (S.filter fun b => val b (ω (c b)) < p).card}
    have hE_meas : MeasurableSet E := by
      have heq : E = ⋃ T ∈ S.powerset.filter (fun T => K ≤ T.card), ⋂ b ∈ T, A b := by
        ext ω
        simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
          Set.mem_iInter, A]
        constructor
        · intro hK
          exact ⟨S.filter fun b => val b (ω (c b)) < p,
            ⟨Finset.filter_subset _ S, hK⟩, fun b hb => (Finset.mem_filter.mp hb).2⟩
        · rintro ⟨T, ⟨hTS, hKT⟩, hmem⟩
          exact hKT.trans (Finset.card_le_card fun b hb =>
            Finset.mem_filter.mpr ⟨hTS hb, hmem b hb⟩)
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun T _ =>
        Finset.measurableSet_biInter T fun b _ => hAm b
    rw [← setLIntegral_const, ← lintegral_indicator hE_meas]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      set F := S.filter fun b => val b (ω (c b)) < p
      have hFS : F ⊆ S := Finset.filter_subset _ S
      have hge1 : ∀ b ∈ S, (1 : ℝ≥0∞) ≤ X b ω := fun b _ => le_add_right le_rfl
      have hX_eq : ∀ b ∈ F, X b ω = ENNReal.ofReal α := fun b hb => by
        dsimp only [X, e1]
        have hmemA : ω ∈ A b := (Finset.mem_filter.mp hb).2
        rw [Set.indicator_of_mem hmemA, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one he1_nn]
        congr 1; ring
      calc ENNReal.ofReal (α ^ K)
          = (ENNReal.ofReal α) ^ K := ENNReal.ofReal_pow hα_pos.le K
        _ ≤ (ENNReal.ofReal α) ^ F.card :=
            pow_le_pow_right₀ (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα) hω
        _ = ∏ b ∈ F, X b ω := by rw [Finset.prod_congr rfl hX_eq, Finset.prod_const]
        _ ≤ ∏ b ∈ S, X b ω := Finset.prod_le_prod_of_subset_of_one_le hFS fun b hb _ => hge1 b hb
    · rw [Set.indicator_of_notMem hω]; exact zero_le
  have hmul := mul_le_mul_right (hmarkov.trans hprod_le) (ENNReal.ofReal (α ^ K))⁻¹
  have hαK_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (α ^ K) :=
    ENNReal.ofReal_pos.mpr (pow_pos hα_pos K)
  rw [← mul_assoc, ENNReal.inv_mul_cancel hαK_pos.ne' ENNReal.ofReal_ne_top, one_mul] at hmul
  refine hmul.trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos (pow_pos hα_pos K),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hα_pos.le K))]

/-- **Exact optimal-tilt binomial Chernoff bound on `dynMeasure`:**
for `S.card ≤ N`, `1 ≤ K < N`, `0 < p`, and `N * p ≤ K`,
`P(K ≤ #{b ∈ S | val b (ω (c b)) < p}) ≤ ENNReal.ofReal (binomChernoffUB N p K)`. -/
theorem dynMeasure_binomial_ge_chernoff_le {ι : Type*} [DecidableEq ι]
    (c : ι → DynCoord H R) (hc_inj : Function.Injective c)
    (val : (b : ι) → (c b).Val → ℝ) (hval_m : ∀ b, Measurable (val b))
    (hval_law : ∀ b, Measure.map (val b) (dynCoordLaw (c b)) = unitUniform)
    (S : Finset ι) {N K : ℕ} (hSN : S.card ≤ N) (hK1 : 1 ≤ K) (hKN : K < N)
    {p : ℝ} (hp0 : 0 < p) (hNpK : (N : ℝ) * p ≤ (K : ℝ)) :
    dynMeasure {ω : DynSpace H R | K ≤ (S.filter fun b => val b (ω (c b)) < p).card}
      ≤ ENNReal.ofReal (binomChernoffUB N p K) := by
  have hNK_pos : (0 : ℝ) < ((N - K : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hKN
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have hK0 : 0 < K := Nat.pos_of_ne_zero (by omega)
    exact_mod_cast hK0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hN0 : 0 < N := by omega
    exact_mod_cast hN0
  have hp1 : p < 1 := by
    have hKltN : (K : ℝ) < (N : ℝ) := by exact_mod_cast hKN
    nlinarith
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  let α : ℝ := ((K : ℝ) * (1 - p)) / (((N - K : ℕ) : ℝ) * p)
  have hα_ge1 : 1 ≤ α := by
    dsimp only [α]
    rw [one_le_div (mul_pos hNK_pos hp0)]
    have hsub : ((N - K : ℕ) : ℝ) = (N : ℝ) - (K : ℝ) := Nat.cast_sub hKN.le
    rw [hsub]; nlinarith
  have h1pa : 1 + p * (α - 1) = (N : ℝ) * (1 - p) / ((N - K : ℕ) : ℝ) := by
    dsimp only [α]
    have hsub : ((N - K : ℕ) : ℝ) = (N : ℝ) - (K : ℝ) := Nat.cast_sub hKN.le
    have hNK_ne : ((N - K : ℕ) : ℝ) ≠ 0 := hNK_pos.ne'
    have hp_ne : p ≠ 0 := hp0.ne'
    field_simp [hNK_ne, hp_ne]
    rw [hsub]; ring
  have h1pa_ge1 : 1 ≤ 1 + p * (α - 1) := by nlinarith
  refine (dynMeasure_binomial_ge_tilt_le c hc_inj val hval_m hval_law S hp0.le hα_ge1 K).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow_le : (1 + p * (α - 1)) ^ S.card ≤ (1 + p * (α - 1)) ^ N :=
    pow_le_pow_right₀ h1pa_ge1 hSN
  calc (α ^ K)⁻¹ * (1 + p * (α - 1)) ^ S.card
      ≤ (α ^ K)⁻¹ * (1 + p * (α - 1)) ^ N :=
        mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr (pow_nonneg (by linarith) K))
    _ = binomChernoffUB N p K := by
        rw [show (1 + p * (α - 1)) ^ N
            = (1 + p * (α - 1)) ^ K * (1 + p * (α - 1)) ^ (N - K) by
          rw [← pow_add, Nat.add_sub_of_le hKN.le]]
        rw [h1pa]
        unfold binomChernoffUB
        dsimp only [α]
        have hNK_ne : ((N - K : ℕ) : ℝ) ≠ 0 := hNK_pos.ne'
        have hp_ne : p ≠ 0 := hp0.ne'
        have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
        have h1mp_ne : (1 - p) ≠ 0 := h1mp.ne'
        rw [← inv_pow, ← mul_assoc, ← mul_pow]
        congr 1; congr 1
        field_simp [hNK_ne, hp_ne, hK_ne, h1mp_ne]

/-- **Multi-band random-time device outlier tail bound on `condMeasure`:**
for **ARBITRARY** random callback times `tOf : ℕ → DynHyperSpace H R × DynSpace H R → Time`
staying in `[t₀, t₀ + W]`, any ascending partition `z : Fin (M + 1) → ℝ` with `0 < z 0`, and any
upper bounds `p_hi : Fin (M + 1) → ℝ` with
`(1 / 2) * sigmoid (-7 / 2 + (1 / 2) * z i) ≤ p_hi i`, `N * p_hi i ≤ K`,
bounds `condMeasure {q | K ≤ #{b ∈ S | devOutU x b < outProb(tOf b q)}}` by the exact Mills-ratio
multi-band sum. -/
theorem condMeasure_devOutlier_ge_randTime_multiband_le (dep : Deployment H R)
    (x : Option (Fin R)) (θ_s : StaticHyperSpace H R) (t₀ W : Time) (hW : 0 ≤ W)
    (S : Finset ℕ) {N K M : ℕ} (hSN : S.card ≤ N) (hK1 : 1 ≤ K) (hKN : K < N)
    (tOf : ℕ → DynHyperSpace H R × DynSpace H R → Time)
    (ht : ∀ q, ∀ b ∈ S, t₀ ≤ tOf b q ∧ tOf b q ≤ t₀ + W)
    (z p_hi : Fin (M + 1) → ℝ)
    (hz0 : 0 < z 0) (hz_mono : ∀ j : Fin M, z j.castSucc ≤ z j.succ)
    (hp_ge : ∀ i : Fin (M + 1),
      (1 / 2 : ℝ) * sigmoid (-9 / 2 + (2 / 5) * θ_s ⟨.xiHostOs (PathSample.devHost dep x), rfl⟩
        + (3 / 10) * z i) ≤ p_hi i)
    (hp_le : ∀ i : Fin (M + 1), (N : ℝ) * p_hi i ≤ (K : ℝ)) :
    let h := PathSample.devHost dep x
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        K ≤ (S.filter fun b => q.2 (.devOutU x b) <
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              h (tOf b q))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b q)))).card}
      ≤ ENNReal.ofReal (staticHostSwRate θ_s h * W
          + binomChernoffUB N (p_hi 0) K
          + (∑ j : Fin M,
              (Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc))
                * binomChernoffUB N (p_hi j.succ) K)
          + Real.exp (-(z (Fin.last M) ^ 2 / 2)) / (2 * z (Fin.last M))) := by
  intro h
  let lamSw := staticHostSwRate θ_s h
  have hlam_pos : 0 < lamSw := PathSample.logNorm_pos _ _ _
  have hz_pos : ∀ i : Fin (M + 1), 0 < z i := fun i => by
    induction i using Fin.induction with
    | zero => exact hz0
    | succ j ih => exact lt_of_lt_of_le ih (hz_mono j)
  have hp_pos : ∀ i : Fin (M + 1), 0 < p_hi i := fun i =>
    lt_of_lt_of_le (mul_pos (by norm_num) (sigmoid_pos _)) (hp_ge i)
  have hp_lt1 : ∀ i : Fin (M + 1), p_hi i ≤ 1 := fun i => by
    have hKltN : (K : ℝ) < (N : ℝ) := by exact_mod_cast hKN
    have hN0 : 0 < N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
    nlinarith [hp_le i]
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) lamSw t₀
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
  let E_sw : Set (DynHyperSpace H R) :=
    {θ_d | 0 < pausedPath (θ_d ⟨.swHostCells h, rfl⟩) (lamSw * (t₀ + W))
             - pausedPath (θ_d ⟨.swHostCells h, rfl⟩) (lamSw * t₀)}
  let E_bin : ℝ → Set (DynSpace H R) := fun p =>
    {ω : DynSpace H R | K ≤ (S.filter fun b => ω (.devOutU x b) < p).card}
  let E_zgt : ℝ → Set (DynHyperSpace H R) := fun a =>
    {θ_d : DynHyperSpace H R | a < θ_d ⟨.devRegimeParam x 4 (mOf θ_d), rfl⟩}
  let E_band : Fin M → Set (DynHyperSpace H R × DynSpace H R) := fun j =>
    E_zgt (z j.castSucc) ×ˢ E_bin (p_hi j.succ)
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        K ≤ (S.filter fun b => q.2 (.devOutU x b) <
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              h (tOf b q))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b q)))).card}
      ⊆ (E_sw ×ˢ Set.univ)
        ∪ (Set.univ ×ˢ E_bin (p_hi 0))
        ∪ (⋃ j : Fin M, E_band j)
        ∪ (E_zgt (z (Fin.last M)) ×ˢ Set.univ) := by
    intro q hcard
    by_cases hsw : q.1 ∈ E_sw
    · exact Or.inl (Or.inl (Or.inl ⟨hsw, Set.mem_univ _⟩))
    · have hsw_eq : pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * (t₀ + W))
          = pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * t₀) := by
        have hle := pausedPath_monotone (q.1 ⟨.swHostCells h, rfl⟩)
          (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
        simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw
        linarith
      have hreg_eq : ∀ b ∈ S,
          PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1) h (tOf b q) = mOf q.1 := by
        intro b hb
        rw [sliceHyper_eq θ_s q]
        have hlo := pausedPath_monotone (q.1 ⟨.swHostCells h, rfl⟩)
          (mul_le_mul_of_nonneg_left (ht q b hb).1 hlam_pos.le)
        have hhi := pausedPath_monotone (q.1 ⟨.swHostCells h, rfl⟩)
          (mul_le_mul_of_nonneg_left (ht q b hb).2 hlam_pos.le)
        change ⌊pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * tOf b q)⌋
          = ⌊pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * t₀)⌋
        rw [show pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * tOf b q)
            = pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * t₀) by linarith]
      let z4 : ℝ := q.1 ⟨.devRegimeParam x 4 (mOf q.1), rfl⟩
      have hout_le : ∀ (i : Fin (M + 1)), z4 ≤ z i → q.2 ∈ E_bin (p_hi i) := fun i hzi => by
        have hprob_le : ∀ b ∈ S,
            (1 / 2) * sigmoid ((-5 + (2 / 5)
                * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
              + (3 / 10) * extractHyper (assembleRaw θ_s q).1
              (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
                h (tOf b q))))
              + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
                x 2 (tOf b q)))
            ≤ p_hi i := fun b hb => by
          rw [hreg_eq b hb, sliceHyper_eq θ_s q]
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (hp_ge i)
          unfold sigmoid
          refine inv_anti₀ (by positivity) (add_le_add_right (Real.exp_le_exp.mpr ?_) 1)
          have ht1 : Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 2 (tOf b q)) ≤ 1 :=
            (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
          change -(-9 / 2 + (2 / 5) * (θ_s ⟨.xiHostOs h, rfl⟩ : ℝ) + (3 / 10) * z i)
            ≤ -(-5 + (2 / 5) * (θ_s ⟨.xiHostOs h, rfl⟩ : ℝ) + (3 / 10) * z4
              + (1 / 2) * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 2 (tOf b q)))
          linarith
        refine le_trans hcard (Finset.card_le_card fun b hb => ?_)
        rcases Finset.mem_filter.mp hb with ⟨hbS, hlt⟩
        exact Finset.mem_filter.mpr ⟨hbS, lt_of_lt_of_le hlt (hprob_le b hbS)⟩
      by_cases htail : z (Fin.last M) < z4
      · exact Or.inr ⟨htail, Set.mem_univ _⟩
      · push Not at htail
        by_cases hfirst : z4 ≤ z 0
        · exact Or.inl (Or.inl (Or.inr ⟨Set.mem_univ _, hout_le 0 hfirst⟩))
        · push Not at hfirst
          -- Since `z 0 < z4 ≤ z (Fin.last M)`, pick least `k` with `z4 ≤ z k`; then `k = j.succ`.
          have hexN : ∃ k : ℕ, ∃ hk : k < M + 1, z4 ≤ z ⟨k, hk⟩ := ⟨M, Nat.lt_succ_self M, htail⟩
          classical
          let k := Nat.find hexN
          obtain ⟨hk_lt, hk_le⟩ := Nat.find_spec hexN
          have hk_pos : 0 < k := by
            by_contra h0
            have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
            have hle0 : z4 ≤ z 0 := by
              have heq : (⟨k, hk_lt⟩ : Fin (M + 1)) = 0 := by ext; exact hk0
              rwa [heq] at hk_le
            exact not_lt_of_ge hle0 hfirst
          let j : Fin M := ⟨k - 1, by omega⟩
          have hj_succ : j.succ = ⟨k, hk_lt⟩ := by ext; simp [j]; omega
          have hj_lt : z j.castSucc < z4 := by
            by_contra hle
            push Not at hle
            exact Nat.find_min hexN (show k - 1 < k by omega) ⟨by omega, hle⟩
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨hj_lt, hj_succ ▸ hout_le _ hk_le⟩⟩))
  have hP_sw : condMeasure (E_sw ×ˢ Set.univ) ≤ ENNReal.ofReal (lamSw * W) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    have hmp_sw : MeasurePreserving (fun θ_d : DynHyperSpace H R => θ_d ⟨.swHostCells h, rfl⟩)
        dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
      simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swHostCells h, rfl⟩
    exact dynHyperMeasure_switch_pos_le_db hmp_sw hlam_pos.le hW
  have hP_zgt : ∀ {a : ℝ}, 0 < a →
      dynHyperMeasure (E_zgt a)
        ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2)) / (2 * a)) := fun {a} ha =>
    (dynHyperMeasure_devRegime_Ioi_le x 4 h hm_mOf
      (fun _ _ heq => by dsimp only [mOf]; rw [heq]) a).trans (gaussianReal_Ioi_le_div ha)
  have hP_bin : ∀ i : Fin (M + 1),
      dynMeasure (E_bin (p_hi i)) ≤ ENNReal.ofReal (binomChernoffUB N (p_hi i) K) := fun i =>
    dynMeasure_binomial_ge_chernoff_le (c := fun b => .devOutU x b)
      (fun _ _ heq => by cases heq; rfl) (fun _ => id) (fun _ => measurable_id)
      (fun _ => by simp [dynCoordLaw]) S hSN hK1 hKN (hp_pos i) (hp_le i)
  calc condMeasure _
      ≤ condMeasure (((E_sw ×ˢ Set.univ) ∪ (Set.univ ×ˢ E_bin (p_hi 0))
          ∪ (⋃ j : Fin M, E_band j)) ∪ (E_zgt (z (Fin.last M)) ×ˢ Set.univ)) :=
        measure_mono hsub
    _ ≤ condMeasure (E_sw ×ˢ Set.univ)
        + condMeasure (Set.univ ×ˢ E_bin (p_hi 0))
        + (∑ j : Fin M, condMeasure (E_band j))
        + condMeasure (E_zgt (z (Fin.last M)) ×ˢ Set.univ) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ (measure_iUnion_fintype_le _ _))
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (lamSw * W)
        + ENNReal.ofReal (binomChernoffUB N (p_hi 0) K)
        + (∑ j : Fin M,
            ENNReal.ofReal ((Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc))
              * binomChernoffUB N (p_hi j.succ) K))
        + ENNReal.ofReal (Real.exp (-(z (Fin.last M) ^ 2 / 2)) / (2 * z (Fin.last M))) := by
        refine add_le_add (add_le_add (add_le_add hP_sw ?_) ?_) ?_
        · unfold condMeasure; rw [Measure.prod_prod, measure_univ, one_mul]; exact hP_bin 0
        · refine Finset.sum_le_sum fun j _ => ?_
          dsimp only [E_band]; unfold condMeasure; rw [Measure.prod_prod]
          refine (mul_le_mul' (hP_zgt (hz_pos j.castSucc)) (hP_bin j.succ)).trans_eq ?_
          have hnn : 0 ≤ Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc) :=
            div_nonneg (Real.exp_pos _).le (by linarith [hz_pos j.castSucc])
          rw [← ENNReal.ofReal_mul hnn]
        · unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
          exact hP_zgt (hz_pos (Fin.last M))
    _ = ENNReal.ofReal (lamSw * W
          + binomChernoffUB N (p_hi 0) K
          + (∑ j : Fin M,
              (Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc))
                * binomChernoffUB N (p_hi j.succ) K)
          + Real.exp (-(z (Fin.last M) ^ 2 / 2)) / (2 * z (Fin.last M))) := by
        have hsum_eq : ∑ j : Fin M,
              ENNReal.ofReal ((Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc))
                * binomChernoffUB N (p_hi j.succ) K)
            = ENNReal.ofReal (∑ j : Fin M,
                (Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc))
                  * binomChernoffUB N (p_hi j.succ) K) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ =>
            mul_nonneg (div_nonneg (Real.exp_pos _).le (by linarith [hz_pos j.castSucc]))
              (binomChernoffUB_nonneg (hp_pos _).le (hp_lt1 _))).symm
        rw [hsum_eq]
        have h1 : 0 ≤ lamSw * W := mul_nonneg hlam_pos.le hW
        have h2 : 0 ≤ binomChernoffUB N (p_hi 0) K :=
          binomChernoffUB_nonneg (hp_pos 0).le (hp_lt1 0)
        have h3 : 0 ≤ ∑ j : Fin M,
            (Real.exp (-(z j.castSucc ^ 2 / 2)) / (2 * z j.castSucc))
              * binomChernoffUB N (p_hi j.succ) K :=
          Finset.sum_nonneg fun j _ =>
            mul_nonneg (div_nonneg (Real.exp_pos _).le (by linarith [hz_pos j.castSucc]))
              (binomChernoffUB_nonneg (hp_pos _).le (hp_lt1 _))
        have h4 : 0 ≤ Real.exp (-(z (Fin.last M) ^ 2 / 2)) / (2 * z (Fin.last M)) :=
          div_nonneg (Real.exp_pos _).le (by linarith [hz_pos (Fin.last M)])
        rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) h3) h4]

/-- **Uniform random-time device callback-jitter tail bound on `condMeasure`:**
for any finite block set `S`, **arbitrary** random callback times `tOf b q ∈ [t₀, t₀ + W]`,
and `staticXiOs θ_s h ≤ xi_hi`, `0 ≤ z₀`, `0 ≤ a`,
`condMeasure {q | ∃ b ∈ S, a < devCbJitter ... b (tOf b q)}`
`≤ ENNReal.ofReal (staticHostSwRate θ_s h * W + exp (-(z₀^2 / 2)) + S.card * exp (-(a / S_hi)))`. -/
theorem condMeasure_devCbJitter_set_randTime_gt_le (dep : Deployment H R) (x : Option (Fin R))
    (θ_s : StaticHyperSpace H R) (t₀ W : Time) (hW : 0 ≤ W) (S : Finset ℕ)
    (tOf : ℕ → DynHyperSpace H R × DynSpace H R → Time)
    (ht : ∀ q, ∀ b ∈ S, t₀ ≤ tOf b q ∧ tOf b q ≤ t₀ + W)
    {xi_hi z₀ a : ℝ} (hxi : staticXiOs θ_s (PathSample.devHost dep x) ≤ xi_hi)
    (hz0 : 0 ≤ z₀) (ha : 0 ≤ a) :
    let h := PathSample.devHost dep x
    let S_hi : ℝ := (3 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * xi_hi + (2 / 5 : ℝ) * z₀)
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ b ∈ S, a < PathSample.devCbJitter (extractHyper (assembleRaw θ_s q).1)
          (extractDyn q.2) dep x b (tOf b q)}
      ≤ ENNReal.ofReal (staticHostSwRate θ_s h * W
          + Real.exp (-(z₀ ^ 2 / 2))
          + (S.card : ℝ) * Real.exp (-(a / S_hi))) := by
  intro h S_hi
  let lamSw := staticHostSwRate θ_s h
  have hlam_pos : 0 < lamSw := PathSample.logNorm_pos _ _ _
  have hS_pos : 0 < S_hi := by dsimp only [S_hi]; positivity
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) lamSw t₀
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
  let E_sw : Set (DynHyperSpace H R) :=
    {θ_d | 0 < pausedPath (θ_d ⟨.swHostCells h, rfl⟩) (lamSw * (t₀ + W))
             - pausedPath (θ_d ⟨.swHostCells h, rfl⟩) (lamSw * t₀)}
  let E_z : Set (DynHyperSpace H R) :=
    {θ_d | z₀ < θ_d ⟨.devRegimeParam x 0 (mOf θ_d), rfl⟩}
  let E_cb : ℕ → Set (DynSpace H R) := fun b =>
    {ω | a / S_hi < ω (.devCbExp x b)}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        ∃ b ∈ S, a < PathSample.devCbJitter (extractHyper (assembleRaw θ_s q).1)
          (extractDyn q.2) dep x b (tOf b q)}
      ⊆ (E_sw ×ˢ Set.univ) ∪ (E_z ×ˢ Set.univ) ∪ (⋃ b ∈ S, Set.univ ×ˢ E_cb b) := by
    intro q ⟨b, hbS, hgt⟩
    by_cases hsw : q.1 ∈ E_sw
    · exact Or.inl (Or.inl ⟨hsw, Set.mem_univ _⟩)
    · by_cases hz : q.1 ∈ E_z
      · exact Or.inl (Or.inr ⟨hz, Set.mem_univ _⟩)
      · right
        refine Set.mem_biUnion hbS ⟨Set.mem_univ _, ?_⟩
        have hsw_eq : pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * (t₀ + W))
            = pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * t₀) := by
          have hle := pausedPath_monotone (q.1 ⟨.swHostCells h, rfl⟩)
            (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
          simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw
          linarith
        have hreg_eq : PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1) h (tOf b q)
            = mOf q.1 := by
          rw [sliceHyper_eq θ_s q]
          have hlo := pausedPath_monotone (q.1 ⟨.swHostCells h, rfl⟩)
            (mul_le_mul_of_nonneg_left (ht q b hbS).1 hlam_pos.le)
          have hhi := pausedPath_monotone (q.1 ⟨.swHostCells h, rfl⟩)
            (mul_le_mul_of_nonneg_left (ht q b hbS).2 hlam_pos.le)
          change ⌊pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * tOf b q)⌋
            = ⌊pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * t₀)⌋
          rw [show pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * tOf b q)
              = pausedPath (q.1 ⟨.swHostCells h, rfl⟩) (lamSw * t₀) by linarith]
        have hz_le : q.1 ⟨.devRegimeParam x 0 (mOf q.1), rfl⟩ ≤ z₀ := not_lt.mp hz
        have hscale_le : PathSample.logNorm (Real.log (1 / 10000)
              + (1 / 2) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h) (2 / 5)
              (extractHyper (assembleRaw θ_s q).1 (.devRegimeParam x 0 (mOf q.1)))
            * Real.exp (sigmoid (-1 / 2 + (1 / 2) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 1 (mOf q.1)))
              * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1) x 0 (tOf b q)))
            ≤ S_hi := by
          have h1 : PathSample.logNorm (Real.log (1 / 10000)
                + (1 / 2) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h) (2 / 5)
                (extractHyper (assembleRaw θ_s q).1 (.devRegimeParam x 0 (mOf q.1)))
              ≤ (1 / 10000 : ℝ) * Real.exp ((1 / 2) * xi_hi + (2 / 5) * z₀) := by
            unfold PathSample.logNorm
            rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num)]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hxi_eq : PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
                = staticXiOs θ_s h := by rw [sliceHyper_eq θ_s q]; rfl
            rw [hxi_eq, sliceHyper_eq θ_s q]
            change (1 / 2 : ℝ) * staticXiOs θ_s h
                + (2 / 5 : ℝ) * q.1 ⟨.devRegimeParam x 0 (mOf q.1), rfl⟩
              ≤ (1 / 2 : ℝ) * xi_hi + (2 / 5 : ℝ) * z₀
            linarith
          have h2 : Real.exp (sigmoid (-1 / 2 + (1 / 2) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 1 (mOf q.1)))
              * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1) x 0 (tOf b q)))
              ≤ 3 := by
            have hsig : sigmoid (-1 / 2 + (1 / 2) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 1 (mOf q.1))) ≤ 1 := (sigmoid_lt_one _).le
            have hsig0 : 0 ≤ sigmoid (-1 / 2 + (1 / 2) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 1 (mOf q.1))) := (sigmoid_pos _).le
            have hth : Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
                x 0 (tOf b q)) ≤ 1 := (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
            have hprod : sigmoid (-1 / 2 + (1 / 2) * extractHyper (assembleRaw θ_s q).1
                  (.devRegimeParam x 1 (mOf q.1)))
                * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
                  x 0 (tOf b q)) ≤ 1 := by nlinarith
            exact (Real.exp_le_exp.mpr hprod).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
          calc _ ≤ ((1 / 10000 : ℝ) * Real.exp ((1 / 2) * xi_hi + (2 / 5) * z₀)) * 3 :=
                mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
            _ = S_hi := by dsimp only [S_hi]; ring
        unfold PathSample.devCbJitter at hgt
        dsimp only at hgt
        rw [show PathSample.devHost dep x = h from rfl, hreg_eq] at hgt
        have hgt' : a < PathSample.logNorm (Real.log (1 / 10000)
              + (1 / 2) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h) (2 / 5)
              (extractHyper (assembleRaw θ_s q).1 (.devRegimeParam x 0 (mOf q.1)))
            * Real.exp (sigmoid (-1 / 2 + (1 / 2) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 1 (mOf q.1)))
              * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1) x 0 (tOf b q)))
            * max 0 (q.2 (.devCbExp x b)) := hgt
        have hexp_pos : 0 < max 0 (q.2 (.devCbExp x b)) := by
          by_contra hle
          push Not at hle
          have h0 : max 0 (q.2 (.devCbExp x b)) = 0 := le_antisymm hle (le_max_left _ _)
          rw [h0, mul_zero] at hgt'
          linarith
        have hmax_eq : max 0 (q.2 (.devCbExp x b)) = q.2 (.devCbExp x b) := by
          rcases max_cases 0 (q.2 (.devCbExp x b)) with ⟨heq, _⟩ | ⟨heq, _⟩
          · exfalso; linarith
          · exact heq
        rw [hmax_eq] at hgt'
        have hcb_pos : 0 < q.2 (.devCbExp x b) := by rwa [hmax_eq] at hexp_pos
        show a / S_hi < q.2 (.devCbExp x b)
        rw [div_lt_iff₀ hS_pos]
        have hmul := mul_le_mul_of_nonneg_right hscale_le hcb_pos.le
        linarith
  have hP_sw : condMeasure (E_sw ×ˢ Set.univ) ≤ ENNReal.ofReal (lamSw * W) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    have hmp_sw : MeasurePreserving (fun θ_d : DynHyperSpace H R => θ_d ⟨.swHostCells h, rfl⟩)
        dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
      simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swHostCells h, rfl⟩
    exact dynHyperMeasure_switch_pos_le_db hmp_sw hlam_pos.le hW
  have hP_z : condMeasure (E_z ×ˢ Set.univ) ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
    exact (dynHyperMeasure_devRegime_Ioi_le x 0 h hm_mOf
      (fun _ _ heq => by dsimp only [mOf]; rw [heq]) z₀).trans (gaussianReal_Ioi_le_exp hz0)
  have hP_cb : ∀ b ∈ S,
      condMeasure (Set.univ ×ˢ E_cb b) ≤ ENNReal.ofReal (Real.exp (-(a / S_hi))) := fun b _ => by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, one_mul]
    have hmp : MeasurePreserving (fun ω : DynSpace H R => ω (.devCbExp x b))
        dynMeasure unitExp := by
      simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.devCbExp x b)
    change dynMeasure ((fun ω : DynSpace H R => ω (.devCbExp x b)) ⁻¹' Set.Ioi (a / S_hi)) ≤ _
    rw [hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet,
      unitExp_Ioi_eq (div_nonneg ha hS_pos.le)]
  calc condMeasure _
      ≤ condMeasure ((E_sw ×ˢ Set.univ) ∪ (E_z ×ˢ Set.univ)
          ∪ (⋃ b ∈ S, Set.univ ×ˢ E_cb b)) := measure_mono hsub
    _ ≤ condMeasure (E_sw ×ˢ Set.univ) + condMeasure (E_z ×ˢ Set.univ)
          + ∑ b ∈ S, condMeasure (Set.univ ×ˢ E_cb b) := by
        refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_)
        exact measure_biUnion_finset_le S _
    _ ≤ ENNReal.ofReal (lamSw * W) + ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2)))
          + ∑ _b ∈ S, ENNReal.ofReal (Real.exp (-(a / S_hi))) :=
        add_le_add (add_le_add hP_sw hP_z) (Finset.sum_le_sum hP_cb)
    _ = ENNReal.ofReal (lamSw * W + Real.exp (-(z₀ ^ 2 / 2))
          + (S.card : ℝ) * Real.exp (-(a / S_hi))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (mul_nonneg hlam_pos.le hW) (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

end MillsAndRandomTimeDevice

/-! ## Section 2: Random-time Young-tightened median-of-131 L2 device timestamp bound -/

section RandomTimeDevReportL2

/-- Predicate identifying the dynamic-hyperparameter coordinates used by `devTotalReportErr`'s
GP amplitude/volatility (`devRegimeParam x 2 m` and `devRegimeParam x 3 m`). -/
def isDevGpHyperCoord (x : Option (Fin R)) (c : DynHyperCoord H R) : Prop :=
  ∃ m : ℤ, c = ⟨.devRegimeParam x 2 m, rfl⟩ ∨ c = ⟨.devRegimeParam x 3 m, rfl⟩

/-- **Random-time `gpErr` second-moment bound on `condMeasure`:**
for ANY measurable random time `tOf : DynHyperSpace H R × DynSpace H R → Time` that does NOT
depend on `{devRegimeParam x 2 m, devRegimeParam x 3 m}` (in `DynHyperCoord`) or
`devReportGP x` (in `DynCoord`),
`∫⁻ q, ENNReal.ofReal (gpErr (tOf q) q ^ 2) ∂condMeasure ≤ ENNReal.ofReal (6 / 10 ^ 8)`. -/
theorem condMeasure_devGpErr_sq_randTime_lintegral_le (dep : Deployment H R)
    (x : Option (Fin R)) (θ_s : StaticHyperSpace H R)
    (tOf : DynHyperSpace H R × DynSpace H R → Time) (ht_m : Measurable tOf)
    (ht_indep : ∀ q₁ q₂ : DynHyperSpace H R × DynSpace H R,
      (∀ c : DynHyperCoord H R, ¬ isDevGpHyperCoord x c → q₁.1 c = q₂.1 c) →
      (∀ d : DynCoord H R, d ≠ .devReportGP x → q₁.2 d = q₂.2 d) →
      tOf q₁ = tOf q₂) :
    let h := PathSample.devHost dep x
    let repTime := PathSample.logNorm (Real.log 2) (3 / 5) (θ_s ⟨.devReportTimeG x, rfl⟩)
    ∫⁻ q : DynHyperSpace H R × DynSpace H R,
        ENNReal.ofReal ((
          PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
              (q.1 ⟨.devRegimeParam x 2 (regimeIdx (pausedPath (q.1 ⟨.swHostCells h, rfl⟩))
                (staticHostSwRate θ_s h) (tOf q)), rfl⟩)
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3
              (regimeIdx (pausedPath (q.1 ⟨.swHostCells h, rfl⟩))
                (staticHostSwRate θ_s h) (tOf q)), rfl⟩)
              * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 1 (tOf q)))
          * stationaryPath 1 1 (q.2 (.devReportGP x)) (tOf q / repTime)) ^ 2) ∂condMeasure
      ≤ ENNReal.ofReal (6 / 10 ^ 8) := by
  classical
  intro h repTime
  let mOf : DynHyperSpace H R × DynSpace H R → ℤ := fun q =>
    regimeIdx (pausedPath (q.1 ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) (tOf q)
  have hm_mOf : Measurable mOf := by
    have hsw : Measurable fun p : DynHyperSpace H R × Time =>
        pausedPath (p.1 ⟨.swHostCells h, rfl⟩) p.2 :=
      measurable_rightContinuous_prod_db
        (fun t => (measurable_pausedPath t).comp
          (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
        (fun _ t => pausedPath_rightContinuous _ t)
    exact Int.measurable_floor.comp (hsw.comp (measurable_fst.prodMk (measurable_const.mul ht_m)))
  let g2 : ℤ → DynHyperSpace H R → ℝ≥0∞ := fun m θ_d =>
    ENNReal.ofReal ((1 / 10 ^ 8 : ℝ)
      * Real.exp ((4 / 5 : ℝ) * θ_d ⟨.devRegimeParam x 2 m, rfl⟩))
  let g3 : ℤ → DynHyperSpace H R → ℝ≥0∞ := fun m θ_d =>
    ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2)
      * θ_d ⟨.devRegimeParam x 3 m, rfl⟩)))
  have hpt : ∀ q : DynHyperSpace H R × DynSpace H R,
      ENNReal.ofReal ((
          PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
              (q.1 ⟨.devRegimeParam x 2 (mOf q), rfl⟩)
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3 (mOf q), rfl⟩)
              * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 1 (tOf q)))
          * stationaryPath 1 1 (q.2 (.devReportGP x)) (tOf q / repTime)) ^ 2)
        ≤ (g2 (mOf q) q.1 * g3 (mOf q) q.1)
          * ENNReal.ofReal (stationaryPath 1 1 (q.2 (.devReportGP x)) (tOf q / repTime) ^ 2) := by
    intro q
    dsimp only [g2, g3]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hln : (PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
          (q.1 ⟨.devRegimeParam x 2 (mOf q), rfl⟩)) ^ 2
        = (1 / 10 ^ 8 : ℝ)
          * Real.exp ((4 / 5 : ℝ) * q.1 ⟨.devRegimeParam x 2 (mOf q), rfl⟩) := by
      unfold PathSample.logNorm
      rw [Real.exp_add, Real.exp_log (by norm_num), mul_pow, ← Real.exp_natCast_mul]
      congr 1; · norm_num
      · congr 1; push_cast; ring
    have hexp : (Real.exp (sigmoid (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3 (mOf q), rfl⟩)
          * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 1 (tOf q)))) ^ 2
        ≤ Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3 (mOf q), rfl⟩)) := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hs0 := (sigmoid_pos (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3 (mOf q), rfl⟩)).le
      have ht1 : Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 1 (tOf q)) ≤ 1 :=
        (le_abs_self _).trans (StreamingWorld.abs_tanh_lt_one _).le
      push_cast; nlinarith
    rw [hln]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  let P_h : DynHyperCoord H R → Prop := isDevGpHyperCoord x
  let P_d : DynCoord H R → Prop := fun d => d = .devReportGP x
  let eH := splitPiEquiv P_h (fun c : DynHyperCoord H R => c.1.Val)
  let eD := splitPiEquiv P_d (DynCoord.Val (H := H) (R := R))
  let μH₁ : Measure (∀ c : {c : DynHyperCoord H R // P_h c}, c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  let μH₂ : Measure (∀ c : {c : DynHyperCoord H R // ¬ P_h c}, c.1.1.Val) :=
    Measure.infinitePi fun c => hyperCoordLaw c.1.1
  let μD₁ : Measure (∀ d : {d : DynCoord H R // P_d d}, d.1.Val) :=
    Measure.infinitePi fun d => dynCoordLaw d.1
  let μD₂ : Measure (∀ d : {d : DynCoord H R // ¬ P_d d}, d.1.Val) :=
    Measure.infinitePi fun d => dynCoordLaw d.1
  have hmpH : MeasurePreserving eH dynHyperMeasure (μH₁.prod μH₂) :=
    measurePreserving_splitPiEquiv P_h (fun c : DynHyperCoord H R => hyperCoordLaw c.1)
  have hmpD : MeasurePreserving eD dynMeasure (μD₁.prod μD₂) :=
    measurePreserving_splitPiEquiv P_d (dynCoordLaw (H := H) (R := R))
  let e : (DynHyperSpace H R × DynSpace H R)
      ≃ᵐ (((∀ c : {c : DynHyperCoord H R // P_h c}, c.1.1.Val)
            × (∀ d : {d : DynCoord H R // P_d d}, d.1.Val))
          × ((∀ c : {c : DynHyperCoord H R // ¬ P_h c}, c.1.1.Val)
            × (∀ d : {d : DynCoord H R // ¬ P_d d}, d.1.Val))) :=
    (eH.prodCongr eD).trans prodProdProdCommMeas
  have hmp_e : MeasurePreserving e condMeasure ((μH₁.prod μD₁).prod (μH₂.prod μD₂)) :=
    (measurePreserving_prodProdProdComm_db μH₁ μH₂ μD₁ μD₂).comp (hmpH.prod hmpD)
  let F : ((∀ c : {c : DynHyperCoord H R // P_h c}, c.1.1.Val)
            × (∀ d : {d : DynCoord H R // P_d d}, d.1.Val))
          × ((∀ c : {c : DynHyperCoord H R // ¬ P_h c}, c.1.1.Val)
            × (∀ d : {d : DynCoord H R // ¬ P_d d}, d.1.Val)) → ℝ≥0∞ := fun y =>
    let q := e.symm y
    (g2 (mOf q) q.1 * g3 (mOf q) q.1)
      * ENNReal.ofReal (stationaryPath 1 1 (q.2 (.devReportGP x)) (tOf q / repTime) ^ 2)
  have hmF : Measurable F := by
    have hq : Measurable (fun y => e.symm y) := e.symm.measurable
    have hm_g2 : Measurable fun q : DynHyperSpace H R × DynSpace H R => g2 (mOf q) q.1 := by
      have heq : (fun q : DynHyperSpace H R × DynSpace H R => g2 (mOf q) q.1)
          = fun q => ∑' m : ℤ, if m = mOf q then g2 m q.1 else 0 := by
        funext q; rw [tsum_ite_eq]
      rw [heq]
      refine Measurable.tsum fun m => ?_
      have hm_m : Measurable fun q : DynHyperSpace H R × DynSpace H R => g2 m q.1 := by
        dsimp only [g2]
        exact (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul ((mp_dynHyper_coord ⟨.devRegimeParam x 2 m, rfl⟩).measurable.comp
            measurable_fst)))).ennreal_ofReal
      exact hm_m.ite (measurableSet_eq_fun measurable_const hm_mOf) measurable_const
    have hm_g3 : Measurable fun q : DynHyperSpace H R × DynSpace H R => g3 (mOf q) q.1 := by
      have heq : (fun q : DynHyperSpace H R × DynSpace H R => g3 (mOf q) q.1)
          = fun q => ∑' m : ℤ, if m = mOf q then g3 m q.1 else 0 := by
        funext q; rw [tsum_ite_eq]
      rw [heq]
      refine Measurable.tsum fun m => ?_
      have hm_m : Measurable fun q : DynHyperSpace H R × DynSpace H R => g3 m q.1 := by
        dsimp only [g3]
        exact (Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
            ((mp_dynHyper_coord ⟨.devRegimeParam x 3 m, rfl⟩).measurable.comp
              measurable_fst)))))).ennreal_ofReal
      exact hm_m.ite (measurableSet_eq_fun measurable_const hm_mOf) measurable_const
    have hm_sp : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
        ENNReal.ofReal (stationaryPath 1 1 (q.2 (.devReportGP x)) (tOf q / repTime) ^ 2) := by
      have h1 : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
          stationaryPath 1 1 (q.2 (.devReportGP x)) (tOf q / repTime) :=
        (measurable_stationaryPath_uncurry 1 1).comp
          (((mp_dyn_coord (.devReportGP x)).measurable.comp measurable_snd).prodMk
            (ht_m.div_const repTime))
      exact (h1.pow_const 2).ennreal_ofReal
    exact ((hm_g2.mul hm_g3).mul hm_sp).comp hq
  let y10 := (e (Classical.choice nonempty_dynHyperSpace_db,
    Classical.choice nonempty_dynSpace_db)).1
  have hinner : ∀ y₂ : (∀ c : {c : DynHyperCoord H R // ¬ P_h c}, c.1.1.Val)
      × (∀ d : {d : DynCoord H R // ¬ P_d d}, d.1.Val),
      ∫⁻ y₁, F (y₁, y₂) ∂(μH₁.prod μD₁) ≤ ENNReal.ofReal (6 / 10 ^ 8) := fun y₂ => by
    let t_fix : Time := tOf (e.symm (y10, y₂))
    let m_fix : ℤ := mOf (e.symm (y10, y₂))
    have hconst : ∀ y₁, tOf (e.symm (y₁, y₂)) = t_fix ∧ mOf (e.symm (y₁, y₂)) = m_fix :=
      fun y₁ => by
        have hagreeH : ∀ c : DynHyperCoord H R, ¬ P_h c →
            (e.symm (y₁, y₂)).1 c = (e.symm (y10, y₂)).1 c := fun c hnc => by
          change eH.symm (y₁.1, y₂.1) c = eH.symm (y10.1, y₂.1) c
          simp [eH, splitPiEquiv, hnc]
        have hagreeD : ∀ d : DynCoord H R, ¬ P_d d →
            (e.symm (y₁, y₂)).2 d = (e.symm (y10, y₂)).2 d := fun d hnd => by
          change eD.symm (y₁.2, y₂.2) d = eD.symm (y10.2, y₂.2) d
          simp [eD, splitPiEquiv, hnd]
        have ht_eq : tOf (e.symm (y₁, y₂)) = t_fix := ht_indep _ _ hagreeH hagreeD
        have hsw_notP : ¬ P_h ⟨.swHostCells h, rfl⟩ := by
          rintro ⟨m, hm | hm⟩ <;> cases hm
        have hm_eq : mOf (e.symm (y₁, y₂)) = m_fix := by
          dsimp only [mOf, m_fix]
          rw [ht_eq, hagreeH ⟨.swHostCells h, rfl⟩ hsw_notP]
        exact ⟨ht_eq, hm_eq⟩
    let c2 : {c : DynHyperCoord H R // P_h c} :=
      ⟨⟨.devRegimeParam x 2 m_fix, rfl⟩, ⟨m_fix, Or.inl rfl⟩⟩
    let c3 : {c : DynHyperCoord H R // P_h c} :=
      ⟨⟨.devRegimeParam x 3 m_fix, rfl⟩, ⟨m_fix, Or.inr rfl⟩⟩
    let dR : {d : DynCoord H R // P_d d} := ⟨.devReportGP x, rfl⟩
    let fH : (∀ c : {c : DynHyperCoord H R // P_h c}, c.1.1.Val) → ℝ≥0∞ := fun h₁ =>
      ENNReal.ofReal ((1 / 10 ^ 8 : ℝ) * Real.exp ((4 / 5 : ℝ) * h₁ c2))
        * ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * h₁ c3)))
    let fD : (∀ d : {d : DynCoord H R // P_d d}, d.1.Val) → ℝ≥0∞ := fun d₁ =>
      ENNReal.ofReal (stationaryPath 1 1 (d₁ dR) (t_fix / repTime) ^ 2)
    have hF_eq : ∀ y₁, F (y₁, y₂) = fH y₁.1 * fD y₁.2 := fun y₁ => by
      obtain ⟨ht_eq, hm_eq⟩ := hconst y₁
      dsimp only [F, g2, g3, fH, fD]
      rw [ht_eq, hm_eq]
      have h2_eq : (e.symm (y₁, y₂)).1 ⟨.devRegimeParam x 2 m_fix, rfl⟩ = y₁.1 c2 := by
        change eH.symm (y₁.1, y₂.1) c2.1 = y₁.1 c2
        simp [eH, splitPiEquiv, c2.2]
      have h3_eq : (e.symm (y₁, y₂)).1 ⟨.devRegimeParam x 3 m_fix, rfl⟩ = y₁.1 c3 := by
        change eH.symm (y₁.1, y₂.1) c3.1 = y₁.1 c3
        simp [eH, splitPiEquiv, c3.2]
      have hd_eq : (e.symm (y₁, y₂)).2 (.devReportGP x) = y₁.2 dR := by
        change eD.symm (y₁.2, y₂.2) dR.1 = y₁.2 dR
        simp [eD, splitPiEquiv, dR.2]
      rw [h2_eq, h3_eq, hd_eq]
    have hm_fH : Measurable fH := by
      dsimp only [fH]
      have hm2 : Measurable fun h₁ : ∀ c : {c : DynHyperCoord H R // P_h c}, c.1.1.Val => h₁ c2 :=
        measurable_pi_apply c2
      have hm3 : Measurable fun h₁ : ∀ c : {c : DynHyperCoord H R // P_h c}, c.1.1.Val => h₁ c3 :=
        measurable_pi_apply c3
      have h3m : Measurable fun h₁ : ∀ c : {c : DynHyperCoord H R // P_h c}, c.1.1.Val =>
          ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * h₁ c3))) :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_sigmoid.comp (measurable_const.add
            (measurable_const.mul hm3))))).ennreal_ofReal
      exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul hm2))).ennreal_ofReal).mul h3m
    have hm_fD : Measurable fD := by
      dsimp only [fD]
      exact (((measurable_stationaryPath_apply 1 1 (t_fix / repTime)).comp
        (measurable_pi_apply dR)).pow_const 2).ennreal_ofReal
    simp_rw [hF_eq]
    rw [lintegral_prod_mul hm_fH.aemeasurable hm_fD.aemeasurable]
    have hD_le : ∫⁻ d₁, fD d₁ ∂μD₁ ≤ 1 := by
      have hmp_dR : MeasurePreserving
          (fun d₁ : ∀ d : {d : DynCoord H R // P_d d}, d.1.Val => d₁ dR)
          μD₁ (stationaryLaw 1 1) := by
        simpa [μD₁, dR, dynCoordLaw] using
          measurePreserving_eval_infinitePi
            (fun d : {d : DynCoord H R // P_d d} => dynCoordLaw d.1) dR
      have heq_int : ∫⁻ d₁, fD d₁ ∂μD₁
          = ∫⁻ z, ENNReal.ofReal (stationaryPath 1 1 z (t_fix / repTime) ^ 2)
              ∂stationaryLaw 1 1 :=
        hmp_dR.lintegral_comp
          (((measurable_stationaryPath_apply 1 1 (t_fix / repTime)).pow_const 2).ennreal_ofReal)
      rw [heq_int]
      exact (lintegral_sq_stationaryPath_one (t_fix / repTime)).le
    have hH_le : ∫⁻ h₁, fH h₁ ∂μH₁ ≤ ENNReal.ofReal (6 / 10 ^ 8) := by
      have hc23 : c2 ≠ c3 := by intro heq; have := congrArg (fun c => c.1.1) heq; cases this
      let P2 : {c : DynHyperCoord H R // P_h c} → Prop := fun c => c = c2
      let e2 := splitPiEquiv P2 (fun c : {c : DynHyperCoord H R // P_h c} => c.1.1.Val)
      let ν₁ : Measure (∀ c : {c // P2 c}, c.1.1.1.Val) :=
        Measure.infinitePi fun c => hyperCoordLaw c.1.1.1
      let ν₂ : Measure (∀ c : {c // ¬ P2 c}, c.1.1.1.Val) :=
        Measure.infinitePi fun c => hyperCoordLaw c.1.1.1
      have hmp2 : MeasurePreserving e2 μH₁ (ν₁.prod ν₂) :=
        measurePreserving_splitPiEquiv P2 (fun c => hyperCoordLaw c.1.1)
      let c2' : {c : {c : DynHyperCoord H R // P_h c} // P2 c} := ⟨c2, rfl⟩
      let c3' : {c : {c : DynHyperCoord H R // P_h c} // ¬ P2 c} := ⟨c3, hc23.symm⟩
      let a2 : (∀ c : {c // P2 c}, c.1.1.1.Val) → ℝ≥0∞ := fun u =>
        ENNReal.ofReal ((1 / 10 ^ 8 : ℝ) * Real.exp ((4 / 5 : ℝ) * u c2'))
      let a3 : (∀ c : {c // ¬ P2 c}, c.1.1.1.Val) → ℝ≥0∞ := fun v =>
        ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * v c3')))
      have hm_a2 : Measurable a2 :=
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_pi_apply c2')))).ennreal_ofReal
      have hm_a3 : Measurable a3 :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
            (measurable_pi_apply c3')))))).ennreal_ofReal
      have hfH_eq : ∀ h₁, fH h₁ = a2 (e2 h₁).1 * a3 (e2 h₁).2 := fun h₁ => by
        dsimp only [fH, a2, a3, e2, c2', c3', splitPiEquiv]; rfl
      have hrew : ∫⁻ h₁, fH h₁ ∂μH₁ = ∫⁻ p, a2 p.1 * a3 p.2 ∂(ν₁.prod ν₂) := by
        have hm_p : Measurable fun p : ((∀ c : {c // P2 c}, c.1.1.1.Val)
            × (∀ c : {c // ¬ P2 c}, c.1.1.1.Val)) => a2 p.1 * a3 p.2 :=
          (hm_a2.comp measurable_fst).mul (hm_a3.comp measurable_snd)
        have hcomp_eq : ∫⁻ p, a2 p.1 * a3 p.2 ∂(ν₁.prod ν₂)
            = ∫⁻ h₁, a2 (e2 h₁).1 * a3 (e2 h₁).2 ∂μH₁ := (hmp2.lintegral_comp hm_p).symm
        rw [hcomp_eq]; exact lintegral_congr hfH_eq
      rw [hrew, lintegral_prod_mul hm_a2.aemeasurable hm_a3.aemeasurable]
      have hmp_c2 : MeasurePreserving (fun u : ∀ c : {c // P2 c}, c.1.1.1.Val => u c2')
          ν₁ (gaussianReal 0 1) := by
        simpa [ν₁, c2', c2, hyperCoordLaw] using
          measurePreserving_eval_infinitePi
            (fun c : {c // P2 c} => hyperCoordLaw c.1.1.1) c2'
      have hmp_c3 : MeasurePreserving
          (fun v : ∀ c : {c // ¬ P2 c}, c.1.1.1.Val => v c3')
          ν₂ (gaussianReal 0 1) := by
        simpa [ν₂, c3', c3, hyperCoordLaw] using
          measurePreserving_eval_infinitePi
            (fun c : {c // ¬ P2 c} => hyperCoordLaw c.1.1.1) c3'
      have hI2 : ∫⁻ u, a2 u ∂ν₁ ≤ ENNReal.ofReal (14 / 10 ^ 9 : ℝ) := by
        let g2r : ℝ → ℝ≥0∞ := fun z =>
          ENNReal.ofReal ((1 / 10 ^ 8 : ℝ) * Real.exp ((4 / 5 : ℝ) * z))
        have hg2r : Measurable g2r :=
          (measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id))).ennreal_ofReal
        have heq_int : ∫⁻ u, a2 u ∂ν₁ = ∫⁻ z : ℝ, g2r z ∂gaussianReal 0 1 :=
          hmp_c2.lintegral_comp hg2r
        rw [heq_int]
        dsimp only [g2r]
        have hint : Integrable (fun z : ℝ => (1 / 10 ^ 8 : ℝ) * Real.exp ((4 / 5 : ℝ) * z))
            (gaussianReal 0 1) := (integrable_exp_mul_gaussianReal _).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
          integral_const_mul, integral_exp_mul_gaussianReal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp32 : Real.exp ((4 / 5 : ℝ) ^ 2 / 2) ≤ 14 / 10 := by
          have h1 : (4 / 5 : ℝ) ^ 2 / 2 = 8 / 25 := by norm_num
          rw [h1]
          have hcube : Real.exp (8 / 25 : ℝ) ^ 3 ≤ (14 / 10 : ℝ) ^ 3 := by
            rw [← Real.exp_natCast_mul]
            calc Real.exp ((3 : ℕ) * (8 / 25 : ℝ))
                ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
              _ ≤ (14 / 10 : ℝ) ^ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          have hpos := (Real.exp_pos (8 / 25 : ℝ)).le
          nlinarith [sq_nonneg (Real.exp (8 / 25 : ℝ) - 14 / 10)]
        calc (1 / 10 ^ 8 : ℝ) * Real.exp ((4 / 5 : ℝ) ^ 2 / 2)
            ≤ (1 / 10 ^ 8 : ℝ) * (14 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_left hexp32 (by norm_num)
          _ = 14 / 10 ^ 9 := by norm_num
      have hI3 : ∫⁻ v, a3 v ∂ν₂ ≤ ENNReal.ofReal (42 / 10 : ℝ) := by
        let g3r : ℝ → ℝ≥0∞ := fun z =>
          ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * z)))
        have hg3r : Measurable g3r :=
          (Real.continuous_exp.measurable.comp (measurable_const.mul
            (measurable_sigmoid.comp (measurable_const.add
              (measurable_const.mul measurable_id))))).ennreal_ofReal
        have heq_int : ∫⁻ v, a3 v ∂ν₂ = ∫⁻ z : ℝ, g3r z ∂gaussianReal 0 1 :=
          hmp_c3.lintegral_comp hg3r
        rw [heq_int]
        dsimp only [g3r]
        have hpt3 : ∀ z : ℝ,
            ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * z)))
              ≤ ENNReal.ofReal (272 / 100 : ℝ)
                + (Set.Ioi (1 : ℝ)).indicator (fun _ => ENNReal.ofReal (468 / 100 : ℝ)) z :=
          fun z => by
            by_cases hz : z ≤ 1
            · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_add_right le_rfl)
              have hsig : sigmoid (-1 / 2 + (1 / 2) * z) ≤ 1 / 2 := by
                calc sigmoid (-1 / 2 + (1 / 2) * z)
                    ≤ sigmoid (0 : ℝ) := sigmoid_strictMono.monotone (by linarith)
                  _ = 1 / 2 := by unfold sigmoid; norm_num
              exact (Real.exp_le_exp.mpr (by linarith)).trans
                (Real.exp_one_lt_d9.le.trans (by norm_num))
            · push Not at hz
              rw [Set.indicator_of_mem hz, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hsig : sigmoid (-1 / 2 + (1 / 2) * z) ≤ 1 := (sigmoid_lt_one _).le
              have he2 : Real.exp 2 ≤ 272 / 100 + 468 / 100 := by
                rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
                have he1 := Real.exp_one_lt_d9.le
                nlinarith [Real.exp_pos 1]
              exact (Real.exp_le_exp.mpr (by linarith)).trans he2
        calc ∫⁻ z, ENNReal.ofReal (Real.exp (2 * sigmoid (-1 / 2 + (1 / 2) * z))) ∂gaussianReal 0 1
            ≤ ∫⁻ z, (ENNReal.ofReal (272 / 100 : ℝ)
                + (Set.Ioi (1 : ℝ)).indicator (fun _ => ENNReal.ofReal (468 / 100 : ℝ)) z)
                ∂gaussianReal 0 1 := lintegral_mono hpt3
          _ = ENNReal.ofReal (272 / 100 : ℝ)
                + ENNReal.ofReal (468 / 100 : ℝ) * gaussianReal 0 1 (Set.Ioi (1 : ℝ)) := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_indicator measurableSet_Ioi, setLIntegral_const]
          _ ≤ ENNReal.ofReal (272 / 100 : ℝ)
                + ENNReal.ofReal (468 / 100 : ℝ) * ENNReal.ofReal (4 / 13 : ℝ) := by
              refine add_le_add le_rfl (mul_le_mul_right ?_ _)
              refine (gaussianReal_Ioi_le_div (by norm_num : (0 : ℝ) < 1)).trans ?_
              refine ENNReal.ofReal_le_ofReal ?_
              have hehalf : (13 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
                have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 3
                norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
                linarith
              have hinv : Real.exp (-(1 ^ 2 / 2 : ℝ)) ≤ 8 / 13 := by
                rw [show -(1 ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg]
                calc (Real.exp (1 / 2 : ℝ))⁻¹ ≤ (13 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hehalf
                  _ = 8 / 13 := by norm_num
              linarith
          _ ≤ ENNReal.ofReal (42 / 10 : ℝ) := by
              rw [← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (by norm_num)
      calc (∫⁻ u, a2 u ∂ν₁) * (∫⁻ v, a3 v ∂ν₂)
          ≤ ENNReal.ofReal (14 / 10 ^ 9 : ℝ) * ENNReal.ofReal (42 / 10 : ℝ) :=
            mul_le_mul' hI2 hI3
        _ ≤ ENNReal.ofReal (6 / 10 ^ 8 : ℝ) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]
            exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc (∫⁻ h₁, fH h₁ ∂μH₁) * (∫⁻ d₁, fD d₁ ∂μD₁)
        ≤ ENNReal.ofReal (6 / 10 ^ 8) * 1 := mul_le_mul' hH_le hD_le
      _ = ENNReal.ofReal (6 / 10 ^ 8) := mul_one _
  calc ∫⁻ q, _ ∂condMeasure
      ≤ ∫⁻ q, (g2 (mOf q) q.1 * g3 (mOf q) q.1)
          * ENNReal.ofReal (stationaryPath 1 1 (q.2 (.devReportGP x)) (tOf q / repTime) ^ 2)
          ∂condMeasure := lintegral_mono hpt
    _ = ∫⁻ y, F y ∂((μH₁.prod μD₁).prod (μH₂.prod μD₂)) := by
        rw [← hmp_e.lintegral_comp hmF]
        exact lintegral_congr fun q => by dsimp only [F]; rw [e.symm_apply_apply]
    _ = ∫⁻ y₂, (∫⁻ y₁, F (y₁, y₂) ∂(μH₁.prod μD₁)) ∂(μH₂.prod μD₂) :=
        lintegral_prod_symm F hmF.aemeasurable
    _ ≤ ∫⁻ _y₂, ENNReal.ofReal (6 / 10 ^ 8) ∂(μH₂.prod μD₂) := lintegral_mono hinner
    _ = ENNReal.ofReal (6 / 10 ^ 8) := by rw [lintegral_const, measure_univ, mul_one]

/-- **Generalized random-time Young-tightened median device timestamp L2 bound on `condMeasure`:**
for ANY window parameters `(N_w m k_out : ℕ)` with `k_out ≤ m`, ANY measurable random callback
times `tOf b q` independent of `{devRegimeParam x 2 m, devRegimeParam x 3 m, devReportGP x}`,
and ANY query times `qOf b q`, on the good event `G` (at most `k_out` outliers in `S` and
`hostPaused = 0` at every `qOf b q`), any median `M` of `devTotalReportErr` over `S` (`#S ≤ N_w`)
satisfies:
`∫⁻ q, G.indicator (fun q => ENNReal.ofReal (M q ^ 2)) q ∂condMeasure`
`≤ ENNReal.ofReal (((N_w : ℝ) / ((m + 1 - k_out : ℕ) : ℝ))`
`    * ((21 / 20) * (6 / 10 ^ 8) + 21 * (qStep / 2) ^ 2))`. -/
theorem condMeasure_devReport_median_sq_le_randTime_of (dep : Deployment H R) (x : Option (Fin R))
    (θ_s : StaticHyperSpace H R)
    (N_w m k_out : ℕ) (hk : k_out ≤ m)
    (S : Finset ℕ) (hS : S.card ≤ N_w)
    (tOf qOf : ℕ → DynHyperSpace H R × DynSpace H R → Time)
    (ht_m : ∀ b ∈ S, Measurable (tOf b))
    (ht_indep : ∀ b ∈ S, ∀ q₁ q₂ : DynHyperSpace H R × DynSpace H R,
      (∀ c : DynHyperCoord H R, ¬ isDevGpHyperCoord x c → q₁.1 c = q₂.1 c) →
      (∀ d : DynCoord H R, d ≠ .devReportGP x → q₁.2 d = q₂.2 d) →
      tOf b q₁ = tOf b q₂)
    (M : DynHyperSpace H R × DynSpace H R → ℝ)
    (hM_lo : ∀ q, m + 1 ≤ (S.filter fun b =>
      PathSample.devTotalReportErr (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
        dep x b (tOf b q) (qOf b q) ≤ M q).card)
    (hM_hi : ∀ q, m + 1 ≤ (S.filter fun b =>
      M q ≤ PathSample.devTotalReportErr (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
        dep x b (tOf b q) (qOf b q)).card) :
    let h := PathSample.devHost dep x
    let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ_s ⟨.devQuantStepG x, rfl⟩)
    let G : Set (DynHyperSpace H R × DynSpace H R) :=
      {q | (S.filter fun b => q.2 (.devOutU x b) <
              (1 / 2) * sigmoid ((-5 + (2 / 5)
                  * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
                + (3 / 10) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
                  h (tOf b q))))
                + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
                  x 2 (tOf b q)))).card ≤ k_out
          ∧ (∀ b ∈ S,
              backlog (hostPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h)
                (qOf b q) = 0)
          ∧ (∀ b ∈ S,
              backlog (PathSample.devBiasEp (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
                dep x) (tOf b q) = 0)}
    ∫⁻ q, G.indicator (fun q => ENNReal.ofReal (M q ^ 2)) q ∂condMeasure
      ≤ ENNReal.ofReal (((N_w : ℝ) / ((m + 1 - k_out : ℕ) : ℝ))
          * ((21 / 20 : ℝ) * (6 / 10 ^ 8 : ℝ) + 21 * (qStep / 2) ^ 2)) := by
  intro h qStep G
  have hd_pos : (0 : ℝ) < ((m + 1 - k_out : ℕ) : ℝ) := by
    have : 0 < m + 1 - k_out := by omega
    exact Nat.cast_pos.mpr this
  let repTime := PathSample.logNorm (Real.log 2) (3 / 5) (θ_s ⟨.devReportTimeG x, rfl⟩)
  let gpErr : ℕ → DynHyperSpace H R × DynSpace H R → ℝ := fun b q =>
    PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
      (q.1 ⟨.devRegimeParam x 2 (regimeIdx (pausedPath (q.1 ⟨.swHostCells h, rfl⟩))
        (staticHostSwRate θ_s h) (tOf b q)), rfl⟩)
    * Real.exp (sigmoid (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3
        (regimeIdx (pausedPath (q.1 ⟨.swHostCells h, rfl⟩))
          (staticHostSwRate θ_s h) (tOf b q)), rfl⟩)
        * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 1 (tOf b q)))
    * stationaryPath 1 1 (q.2 (.devReportGP x)) (tOf b q / repTime)
  let qErr : ℕ → DynHyperSpace H R × DynSpace H R → ℝ := fun b q =>
    qStep * (Int.fract (tOf b q / qStep + q.2 (.devQuantU x 0)) - 1 / 2)
  have hpt : ∀ q ∈ G, ENNReal.ofReal (M q ^ 2)
      ≤ ENNReal.ofReal ((1 / ((m + 1 - k_out : ℕ) : ℝ))
          * ∑ b ∈ S, ((21 / 20 : ℝ) * gpErr b q ^ 2 + 21 * (qStep / 2) ^ 2)) :=
    fun q ⟨hout, hp0, hdb0⟩ => by
    refine ENNReal.ofReal_le_ofReal ?_
    let f : ℕ → ℝ := fun b =>
      PathSample.devTotalReportErr (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
        dep x b (tOf b q) (qOf b q)
    let g : ℕ → ℝ := fun b => gpErr b q + qErr b q
    have hneq_sub : (S.filter fun b => f b ≠ g b) ⊆
        (S.filter fun b => q.2 (.devOutU x b) <
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              h (tOf b q))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b q)))) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbS, hne⟩
      refine Finset.mem_filter.mpr ⟨hbS, ?_⟩
      by_contra hnot
      apply hne
      dsimp only [f, g, gpErr, qErr]
      have hbl0 : backlog (PathSample.hostPaused (extractHyper (assembleRaw θ_s q).1)
          (extractDyn q.2) h) (qOf b q) = 0 :=
        backlog_switchedCox_eq_zero_of_raw_db (hp0 b hbS)
      unfold PathSample.devTotalReportErr
      dsimp only
      rw [show PathSample.devHost dep x = h from rfl, hbl0, mul_zero, add_zero]
      have hnot' : ¬ extractDyn q.2 (.devOutU x b) <
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              h (tOf b q))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b q))) := hnot
      have hbias0 : PathSample.devBiasStep (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
          dep x (tOf b q) = 0 := by
        unfold PathSample.devBiasStep; simp only [hdb0 b hbS, lt_self_iff_false, ↓reduceIte]
      rw [ite_eq_right hnot', add_zero, hbias0, add_zero, sliceHyper_eq θ_s q]
      rfl
    have hmed := median_sq_le_of_nonoutlier_sq S f g (M q) m k_out (hM_lo q) (hM_hi q)
      ((Finset.card_le_card hneq_sub).trans hout)
    have hsum_le : ∑ b ∈ S, g b ^ 2
        ≤ ∑ b ∈ S, ((21 / 20 : ℝ) * gpErr b q ^ 2 + 21 * (qStep / 2) ^ 2) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hqabs : |qErr b q| ≤ qStep / 2 := devQuantErr_abs_le x (tOf b q) θ_s q.2
      have hqsq : qErr b q ^ 2 ≤ (qStep / 2) ^ 2 := by
        rw [← sq_abs (qErr b q)]
        exact pow_le_pow_left₀ (abs_nonneg _) hqabs 2
      have hyoung : (gpErr b q + qErr b q) ^ 2
          ≤ (21 / 20 : ℝ) * gpErr b q ^ 2 + 21 * qErr b q ^ 2 := by
        nlinarith [sq_nonneg (gpErr b q - 20 * qErr b q)]
      dsimp only [g]; linarith
    rw [one_div_mul_eq_div, le_div_iff₀' hd_pos]
    exact hmed.trans hsum_le
  have hmono_int : ∫⁻ q, G.indicator (fun q => ENNReal.ofReal (M q ^ 2)) q ∂condMeasure
      ≤ ∫⁻ q : DynHyperSpace H R × DynSpace H R,
          ENNReal.ofReal ((1 / ((m + 1 - k_out : ℕ) : ℝ))
            * ∑ b ∈ S, ((21 / 20 : ℝ) * gpErr b q ^ 2 + 21 * (qStep / 2) ^ 2)) ∂condMeasure := by
    refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ G
    · rw [Set.indicator_of_mem hq]; exact hpt q hq
    · rw [Set.indicator_of_notMem hq]; exact zero_le
  have hrew : ∀ q : DynHyperSpace H R × DynSpace H R,
      ENNReal.ofReal ((1 / ((m + 1 - k_out : ℕ) : ℝ))
        * ∑ b ∈ S, ((21 / 20 : ℝ) * gpErr b q ^ 2 + 21 * (qStep / 2) ^ 2))
      = ENNReal.ofReal (1 / ((m + 1 - k_out : ℕ) : ℝ)) * ∑ b ∈ S,
          (ENNReal.ofReal (21 / 20 : ℝ) * ENNReal.ofReal (gpErr b q ^ 2)
            + ENNReal.ofReal (21 * (qStep / 2) ^ 2)) := fun q => by
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity]
    congr 1; refine Finset.sum_congr rfl fun b _ => ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num)]
  have hgp_m : ∀ b ∈ S, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
      ENNReal.ofReal (gpErr b q ^ 2) := fun b hbS => by
    have hsw : Measurable fun p : DynHyperSpace H R × Time =>
        pausedPath (p.1 ⟨.swHostCells h, rfl⟩) p.2 :=
      measurable_rightContinuous_prod_db
        (fun t => (measurable_pausedPath t).comp
          (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
        (fun _ t => pausedPath_rightContinuous _ t)
    let mOfb : DynHyperSpace H R × DynSpace H R → ℤ := fun q =>
      regimeIdx (pausedPath (q.1 ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) (tOf b q)
    have hm_mOfb : Measurable mOfb :=
      Int.measurable_floor.comp
        (hsw.comp (measurable_fst.prodMk (measurable_const.mul (ht_m b hbS))))
    have hgp_dev : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
        PathSample.devGP (sliceHyper θ_s q.1) x 1 (tOf b q) := by
      have hcomp : (fun q : DynHyperSpace H R × DynSpace H R =>
            PathSample.devGP (sliceHyper θ_s q.1) x 1 (tOf b q))
          = (fun p : (ℝ≥0 → ℝ) × Time => stationaryPath 1 1 p.1 p.2) ∘
            (fun q => (q.1 ⟨.devModGP x 1, rfl⟩,
              tOf b q / PathSample.logNorm (Real.log 120) (3 / 5)
                (θ_s ⟨.devModTimeG x 1, rfl⟩))) := rfl
      rw [hcomp]
      have hm_arg : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
          (q.1 ⟨.devModGP x 1, rfl⟩,
            tOf b q / PathSample.logNorm (Real.log 120) (3 / 5)
              (θ_s ⟨.devModTimeG x 1, rfl⟩)) :=
        ((mp_dynHyper_coord ⟨.devModGP x 1, rfl⟩).measurable.comp measurable_fst).prodMk
          ((ht_m b hbS).div_const _)
      exact (measurable_stationaryPath_uncurry 1 1).comp hm_arg
    have h1 : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
        PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
          (q.1 ⟨.devRegimeParam x 2 (mOfb q), rfl⟩) := by
      have heq : (fun q : DynHyperSpace H R × DynSpace H R =>
            PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
              (q.1 ⟨.devRegimeParam x 2 (mOfb q), rfl⟩))
          = fun q => ∑' m : ℤ, if m = mOfb q then
              PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
                (q.1 ⟨.devRegimeParam x 2 m, rfl⟩) else 0 := by
        funext q; rw [tsum_ite_eq]
      rw [heq]
      exact Measurable.tsum fun m =>
        (Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul
          ((mp_dynHyper_coord ⟨.devRegimeParam x 2 m, rfl⟩).measurable.comp measurable_fst)))).ite
          (measurableSet_eq_fun measurable_const hm_mOfb) measurable_const
    have h2 : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
        Real.exp (sigmoid (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3 (mOfb q), rfl⟩)
          * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 1 (tOf b q))) := by
      have h3 : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
          q.1 ⟨.devRegimeParam x 3 (mOfb q), rfl⟩ := by
        have heq : (fun q : DynHyperSpace H R × DynSpace H R =>
              q.1 ⟨.devRegimeParam x 3 (mOfb q), rfl⟩)
            = fun q => ∑' m : ℤ, if m = mOfb q then
                q.1 ⟨.devRegimeParam x 3 m, rfl⟩ else 0 := by
          funext q; rw [tsum_ite_eq]
        rw [heq]
        exact Measurable.tsum fun m =>
          ((mp_dynHyper_coord ⟨.devRegimeParam x 3 m, rfl⟩).measurable.comp measurable_fst).ite
            (measurableSet_eq_fun measurable_const hm_mOfb) measurable_const
      exact Real.continuous_exp.measurable.comp
        ((measurable_sigmoid.comp (measurable_const.add (measurable_const.mul h3))).mul
          (continuous_tanh.measurable.comp hgp_dev))
    have h3 : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
        stationaryPath 1 1 (q.2 (.devReportGP x)) (tOf b q / repTime) :=
      (measurable_stationaryPath_uncurry 1 1).comp
        (((mp_dyn_coord (.devReportGP x)).measurable.comp measurable_snd).prodMk
          ((ht_m b hbS).div_const repTime))
    exact (((h1.mul h2).mul h3).pow_const 2).ennreal_ofReal
  refine hmono_int.trans ?_
  simp_rw [hrew]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsum_comm : ∫⁻ q : DynHyperSpace H R × DynSpace H R,
        (∑ b ∈ S, (ENNReal.ofReal (21 / 20 : ℝ) * ENNReal.ofReal (gpErr b q ^ 2)
          + ENNReal.ofReal (21 * (qStep / 2) ^ 2))) ∂condMeasure
      = ∑ b ∈ S, ∫⁻ q : DynHyperSpace H R × DynSpace H R,
          (ENNReal.ofReal (21 / 20 : ℝ) * ENNReal.ofReal (gpErr b q ^ 2)
            + ENNReal.ofReal (21 * (qStep / 2) ^ 2)) ∂condMeasure := by
    let term : ℕ → DynHyperSpace H R × DynSpace H R → ℝ≥0∞ := fun b q =>
      ENNReal.ofReal (21 / 20 : ℝ) * ENNReal.ofReal (gpErr b q ^ 2)
        + ENNReal.ofReal (21 * (qStep / 2) ^ 2)
    have hgen : ∀ T : Finset ℕ, (∀ b ∈ T, b ∈ S) →
        ∫⁻ q, (∑ b ∈ T, term b q) ∂condMeasure = ∑ b ∈ T, ∫⁻ q, term b q ∂condMeasure := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hsub
        have haS : a ∈ S := hsub a (Finset.mem_insert_self a s)
        have htm : Measurable (term a) := ((hgp_m a haS).const_mul _).add measurable_const
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left htm, ih fun b hb => hsub b (Finset.mem_insert_of_mem hb)]
    exact hgen S fun _ h => h
  rw [hsum_comm]
  have hterm : ∀ b ∈ S,
      ∫⁻ q : DynHyperSpace H R × DynSpace H R,
          (ENNReal.ofReal (21 / 20 : ℝ) * ENNReal.ofReal (gpErr b q ^ 2)
            + ENNReal.ofReal (21 * (qStep / 2) ^ 2)) ∂condMeasure
        ≤ ENNReal.ofReal ((21 / 20 : ℝ) * (6 / 10 ^ 8 : ℝ) + 21 * (qStep / 2) ^ 2) :=
    fun b hbS => by
      rw [lintegral_add_left ((hgp_m b hbS).const_mul _), lintegral_const_mul _ (hgp_m b hbS),
        lintegral_const, measure_univ, mul_one]
      have hgb := condMeasure_devGpErr_sq_randTime_lintegral_le dep x θ_s (tOf b)
        (ht_m b hbS) (ht_indep b hbS)
      refine (add_le_add (mul_le_mul_right hgb _) le_rfl).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (mul_le_mul_right (Finset.sum_le_sum hterm) _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hSc : (S.card : ℝ) ≤ (N_w : ℝ) := Nat.cast_le.mpr hS
  have hfac : (1 / ((m + 1 - k_out : ℕ) : ℝ)) * (S.card : ℝ)
      ≤ (N_w : ℝ) / ((m + 1 - k_out : ℕ) : ℝ) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hSc hd_pos.le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfac (by positivity)

/-- **Random-time Young-tightened median-of-131 device timestamp L2 bound on `condMeasure`:**
specialization of `condMeasure_devReport_median_sq_le_randTime_of` to `(131, 65, 54)`. -/
theorem condMeasure_devReport_median_sq_le_randTime (dep : Deployment H R) (x : Option (Fin R))
    (θ_s : StaticHyperSpace H R)
    (S : Finset ℕ) (hS : S.card ≤ 131)
    (tOf qOf : ℕ → DynHyperSpace H R × DynSpace H R → Time)
    (ht_m : ∀ b ∈ S, Measurable (tOf b))
    (ht_indep : ∀ b ∈ S, ∀ q₁ q₂ : DynHyperSpace H R × DynSpace H R,
      (∀ c : DynHyperCoord H R, ¬ isDevGpHyperCoord x c → q₁.1 c = q₂.1 c) →
      (∀ d : DynCoord H R, d ≠ .devReportGP x → q₁.2 d = q₂.2 d) →
      tOf b q₁ = tOf b q₂)
    (M : DynHyperSpace H R × DynSpace H R → ℝ)
    (hM_lo : ∀ q, 66 ≤ (S.filter fun b =>
      PathSample.devTotalReportErr (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
        dep x b (tOf b q) (qOf b q) ≤ M q).card)
    (hM_hi : ∀ q, 66 ≤ (S.filter fun b =>
      M q ≤ PathSample.devTotalReportErr (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
        dep x b (tOf b q) (qOf b q)).card) :
    let h := PathSample.devHost dep x
    let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ_s ⟨.devQuantStepG x, rfl⟩)
    let G : Set (DynHyperSpace H R × DynSpace H R) :=
      {q | (S.filter fun b => q.2 (.devOutU x b) <
              (1 / 2) * sigmoid ((-5 + (2 / 5)
                  * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
                + (3 / 10) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
                  h (tOf b q))))
                + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
                  x 2 (tOf b q)))).card ≤ 54
          ∧ (∀ b ∈ S,
              backlog (hostPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h)
                (qOf b q) = 0)
          ∧ (∀ b ∈ S,
              backlog (PathSample.devBiasEp (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
                dep x) (tOf b q) = 0)}
    ∫⁻ q, G.indicator (fun q => ENNReal.ofReal (M q ^ 2)) q ∂condMeasure
      ≤ ENNReal.ofReal ((131 / 11 : ℝ) * ((21 / 20 : ℝ) * (6 / 10 ^ 8 : ℝ)
          + 21 * (qStep / 2) ^ 2)) := by
  intro h qStep G
  have h1 := condMeasure_devReport_median_sq_le_randTime_of dep x θ_s 131 65 54 (by norm_num)
    S hS tOf qOf ht_m ht_indep M hM_lo hM_hi
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have h12 : ((131 : ℝ) / ((65 + 1 - 54 : ℕ) : ℝ)) ≤ 131 / 11 := by norm_num
  exact mul_le_mul_of_nonneg_right h12 (by positivity)

/-- `PathSample.devLogRateAt` depends ONLY on clock-wander coordinates, never on
`{devRegimeParam x 2 m, devRegimeParam x 3 m, devReportGP x}`. -/
theorem devLogRateAt_eq_of_indep_reportCoords (dep : Deployment H R) (x y : Option (Fin R))
    (θ_s : StaticHyperSpace H R) {q₁ q₂ : DynHyperSpace H R × DynSpace H R}
    (h1 : ∀ c : DynHyperCoord H R, ¬ isDevGpHyperCoord x c → q₁.1 c = q₂.1 c)
    (h2 : ∀ d : DynCoord H R, d ≠ .devReportGP x → q₁.2 d = q₂.2 d) (t : Time) :
    PathSample.devLogRateAt (extractHyper (assembleRaw θ_s q₁).1) (extractDyn q₁.2) dep y t
      = PathSample.devLogRateAt (extractHyper (assembleRaw θ_s q₂).1) (extractDyn q₂.2)
          dep y t := by
  have _ := h1
  rw [sliceHyper_eq θ_s q₁, sliceHyper_eq θ_s q₂]
  have hhw : ∀ h k, extractDyn q₁.2 (.hostWanderGP h k) = extractDyn q₂.2 (.hostWanderGP h k) :=
    fun h k => congrArg (stationaryPath 1 1) (h2 (.hostWanderGP h k) (by intro heq; cases heq))
  have hdw : ∀ z k, extractDyn q₁.2 (.devWanderGP z k) = extractDyn q₂.2 (.devWanderGP z k) :=
    fun z k => congrArg (stationaryPath 1 1) (h2 (.devWanderGP z k) (by intro heq; cases heq))
  have hhl : ∀ h, extractDyn q₁.2 (.hostLogRateG h) = extractDyn q₂.2 (.hostLogRateG h) :=
    fun h => h2 (.hostLogRateG h) (by intro heq; cases heq)
  have hdl : ∀ z, extractDyn q₁.2 (.devLogRateG z) = extractDyn q₂.2 (.devLogRateG z) :=
    fun z => h2 (.devLogRateG z) (by intro heq; cases heq)
  have hst : ∀ c : StaticHyperCoord H R, sliceHyper θ_s q₁.1 c.1 = sliceHyper θ_s q₂.1 c.1 :=
    fun c => by
      rcases c with ⟨c, hc⟩
      have hne : ¬ (isDynHyper c = true) := by simp [hc]
      unfold sliceHyper assembleHyper mergePi
      rw [dite_eq_right hne, dite_eq_right hne]
  unfold PathSample.devLogRateAt PathSample.rawHostLogRateAt PathSample.ownDevLogRateAt
    PathSample.hostSkewScale PathSample.devSkewScale
    PathSample.hostWanderAmp PathSample.hostWanderTime
    PathSample.devWanderAmp PathSample.devWanderTime
  have hcpl : sliceHyper θ_s q₁.1 (.devHostCouplingG y)
      = sliceHyper θ_s q₂.1 (.devHostCouplingG y) := hst ⟨.devHostCouplingG y, rfl⟩
  have hbH : sliceHyper θ_s q₁.1 (.hostSkewScaleG (PathSample.devHost dep y))
      = sliceHyper θ_s q₂.1 (.hostSkewScaleG (PathSample.devHost dep y)) :=
    hst ⟨.hostSkewScaleG _, rfl⟩
  have hbD : sliceHyper θ_s q₁.1 (.devSkewScaleG y)
      = sliceHyper θ_s q₂.1 (.devSkewScaleG y) := hst ⟨.devSkewScaleG _, rfl⟩
  have haH : ∀ k, sliceHyper θ_s q₁.1 (.hostWanderAmpG (PathSample.devHost dep y) k)
      = sliceHyper θ_s q₂.1 (.hostWanderAmpG (PathSample.devHost dep y) k) :=
    fun k => hst ⟨.hostWanderAmpG _ k, rfl⟩
  have htH : ∀ k, sliceHyper θ_s q₁.1 (.hostWanderTimeG (PathSample.devHost dep y) k)
      = sliceHyper θ_s q₂.1 (.hostWanderTimeG (PathSample.devHost dep y) k) :=
    fun k => hst ⟨.hostWanderTimeG _ k, rfl⟩
  have haD : ∀ k, sliceHyper θ_s q₁.1 (.devWanderAmpG y k)
      = sliceHyper θ_s q₂.1 (.devWanderAmpG y k) := fun k => hst ⟨.devWanderAmpG y k, rfl⟩
  have htD : ∀ k, sliceHyper θ_s q₁.1 (.devWanderTimeG y k)
      = sliceHyper θ_s q₂.1 (.devWanderTimeG y k) := fun k => hst ⟨.devWanderTimeG y k, rfl⟩
  simp only [hcpl, hbH, hbD, haH, htH, haD, htD, hhw, hdw, hhl, hdl]

/-- Both `source.capture n` and `(speaker r).out k` in `UnifiedWorld` are independent of
`{devRegimeParam x 2 m, devRegimeParam x 3 m, devReportGP x}`, so they satisfy the independence
hypothesis of `condMeasure_devReport_median_sq_le_randTime` directly! -/
theorem devTimeOf_eq_of_indep_reportCoords (dep : Deployment H R) (x y : Option (Fin R))
    (θ_s : StaticHyperSpace H R) {q₁ q₂ : DynHyperSpace H R × DynSpace H R}
    (h1 : ∀ c : DynHyperCoord H R, ¬ isDevGpHyperCoord x c → q₁.1 c = q₂.1 c)
    (h2 : ∀ d : DynCoord H R, d ≠ .devReportGP x → q₁.2 d = q₂.2 d)
    {tStart₁ tStart₂ : Time} (hts : tStart₁ = tStart₂) (s : ℝ) :
    PathSample.devTimeOf (extractHyper (assembleRaw θ_s q₁).1) (extractDyn q₁.2) dep y tStart₁ s
      = PathSample.devTimeOf (extractHyper (assembleRaw θ_s q₂).1) (extractDyn q₂.2)
          dep y tStart₂ s := by
  subst hts
  unfold PathSample.devTimeOf
  have hℓ : PathSample.devLogRateAt (extractHyper (assembleRaw θ_s q₁).1) (extractDyn q₁.2) dep y
      = PathSample.devLogRateAt (extractHyper (assembleRaw θ_s q₂).1) (extractDyn q₂.2) dep y :=
    funext fun t => devLogRateAt_eq_of_indep_reportCoords dep x y θ_s h1 h2 t
  rw [hℓ]

end RandomTimeDevReportL2

/-! ## Section 3: Static-slice lifting & pointwise `maxDevWanderLipSq` bounds -/

section SliceLiftingAndWander

/-- **Lift pointwise `condMeasure` `lintegral` bounds to `sliceMeasure (staticHyperSlice E_s)`:**
if `f : UnifiedSpace H R → ℝ≥0∞` is measurable and
`∀ θ_s ∈ E_s, ∫⁻ q, f (assembleRaw θ_s q) ∂condMeasure ≤ B`, then
`∫⁻ p, f p ∂sliceMeasure (staticHyperSlice E_s) ≤ B`. -/
theorem sliceMeasure_lintegral_of_condMeasure_le {E_s : Set (StaticHyperSpace H R)}
    (hE_s : MeasurableSet E_s) (hpos : 0 < staticHyperMeasure E_s)
    {f : UnifiedSpace H R → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0∞}
    (hB : ∀ θ_s ∈ E_s, ∫⁻ q, f (assembleRaw θ_s q) ∂condMeasure ≤ B) :
    ∫⁻ p, f p ∂sliceMeasure (staticHyperSlice E_s) ≤ B := by
  have hmp : MeasurePreserving
      (fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) => assembleRaw a.1 a.2)
      ((staticHyperSliceMeasure E_s).prod (condMeasure (H := H) (R := R)))
      (sliceMeasure (staticHyperSlice E_s)) :=
    ⟨measurable_assembleRaw, map_assembleRaw_staticSlice_eq hE_s⟩
  have hprob : IsProbabilityMeasure (staticHyperSliceMeasure E_s) := by
    refine ⟨?_⟩
    unfold staticHyperSliceMeasure
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)]
  rw [← hmp.lintegral_comp hf]
  have hprod_eq : ∫⁻ a, f (assembleRaw a.1 a.2)
        ∂((staticHyperSliceMeasure E_s).prod (condMeasure (H := H) (R := R)))
      = ∫⁻ θ_s, (∫⁻ q, f (assembleRaw θ_s q) ∂condMeasure) ∂staticHyperSliceMeasure E_s :=
    lintegral_prod (fun a => f (assembleRaw a.1 a.2)) (hf.comp measurable_assembleRaw).aemeasurable
  rw [hprod_eq]
  unfold staticHyperSliceMeasure
  rw [lintegral_smul_measure, smul_eq_mul]
  calc (staticHyperMeasure E_s)⁻¹
        * ∫⁻ θ_s in E_s, (∫⁻ q, f (assembleRaw θ_s q) ∂condMeasure) ∂staticHyperMeasure
      ≤ (staticHyperMeasure E_s)⁻¹ * ∫⁻ _θ_s in E_s, B ∂staticHyperMeasure :=
        mul_le_mul_right (setLIntegral_mono_ae' hE_s (ae_of_all _ fun θ_s hθ => hB θ_s hθ)) _
    _ = (staticHyperMeasure E_s)⁻¹ * (B * staticHyperMeasure E_s) := by rw [setLIntegral_const]
    _ = B := by
        rw [mul_comm B, ← mul_assoc, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _), one_mul]

/-- **Lift pointwise `condMeasure` event probability bounds to
`sliceMeasure (staticHyperSlice E_s)`:** if `A : Set (UnifiedSpace H R)` is measurable and
`∀ θ_s ∈ E_s, condMeasure {q | assembleRaw θ_s q ∈ A} ≤ B`, then
`sliceMeasure (staticHyperSlice E_s) A ≤ B`. -/
theorem sliceMeasure_of_condMeasure_le {E_s : Set (StaticHyperSpace H R)}
    (hE_s : MeasurableSet E_s) (hpos : 0 < staticHyperMeasure E_s)
    {A : Set (UnifiedSpace H R)} (hA : MeasurableSet A) {B : ℝ≥0∞}
    (hB : ∀ θ_s ∈ E_s, condMeasure {q | assembleRaw θ_s q ∈ A} ≤ B) :
    sliceMeasure (staticHyperSlice E_s) A ≤ B := by
  have h1 := sliceMeasure_lintegral_of_condMeasure_le hE_s hpos
    (f := A.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hA) (B := B)
    (fun θ_s hθ => by
      have hset : MeasurableSet {q : DynHyperSpace H R × DynSpace H R | assembleRaw θ_s q ∈ A} :=
        hA.preimage (measurable_assembleRaw.comp (measurable_const.prodMk measurable_id))
      have hind : (fun q => A.indicator (fun _ => (1 : ℝ≥0∞)) (assembleRaw θ_s q))
          = ({q | assembleRaw θ_s q ∈ A}).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext q; by_cases hq : assembleRaw θ_s q ∈ A <;> simp [hq]
      rw [hind, lintegral_indicator hset, setLIntegral_one]
      exact hB θ_s hθ)
  rwa [lintegral_indicator hA, setLIntegral_one] at h1

/-- **Deterministic pointwise upper bound on `maxDevWanderLipSq`** when all host and device
wander-amplitude coordinates are `≤ a_hi` and all wander-timescale coordinates are `≥ t_lo`:
`maxDevWanderLipSq dep θ ≤ R * ((16 / 60000000) * exp ((2 / 5) * (a_hi - t_lo))) ^ 2`. -/
theorem maxDevWanderLipSq_le_of_bounds (dep : Deployment H R) (θ : HyperPaths H R)
    {a_hi t_lo : ℝ}
    (hH_a : ∀ (h : H) (k : Fin 2), θ (.hostWanderAmpG h k) ≤ a_hi)
    (hH_t : ∀ (h : H) (k : Fin 2), t_lo ≤ θ (.hostWanderTimeG h k))
    (hD_a : ∀ (x : Option (Fin R)) (k : Fin 2), θ (.devWanderAmpG x k) ≤ a_hi)
    (hD_t : ∀ (x : Option (Fin R)) (k : Fin 2), t_lo ≤ θ (.devWanderTimeG x k)) :
    maxDevWanderLipSq dep θ
      ≤ (R : ℝ) * ((16 / 60000000 : ℝ) * Real.exp ((2 / 5 : ℝ) * (a_hi - t_lo))) ^ 2 := by
  have h1term : ∀ (a t mT : ℝ), 300 ≤ mT → a ≤ a_hi → t_lo ≤ t →
      2 * PathSample.logNorm (Real.log (1 / 200000)) (2 / 5) a
          / PathSample.logNorm (Real.log mT) (2 / 5) t
        ≤ (2 / 60000000 : ℝ) * Real.exp ((2 / 5 : ℝ) * (a_hi - t_lo)) := fun a t mT hmT ha ht => by
    have hmT_pos : 0 < mT := by linarith
    unfold PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_add, Real.exp_log hmT_pos]
    have hnum : 2 * ((1 / 200000 : ℝ) * Real.exp ((2 / 5 : ℝ) * a))
        ≤ (2 / 200000 : ℝ) * Real.exp ((2 / 5 : ℝ) * a_hi) := by
      have := Real.exp_le_exp.mpr (show (2 / 5 : ℝ) * a ≤ (2 / 5 : ℝ) * a_hi by linarith)
      nlinarith
    have hden : 300 * Real.exp ((2 / 5 : ℝ) * t_lo) ≤ mT * Real.exp ((2 / 5 : ℝ) * t) :=
      mul_le_mul hmT (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hmT_pos.le
    calc 2 * ((1 / 200000 : ℝ) * Real.exp ((2 / 5 : ℝ) * a))
          / (mT * Real.exp ((2 / 5 : ℝ) * t))
        ≤ ((2 / 200000 : ℝ) * Real.exp ((2 / 5 : ℝ) * a_hi))
            / (300 * Real.exp ((2 / 5 : ℝ) * t_lo)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (2 / 60000000 : ℝ) * Real.exp ((2 / 5 : ℝ) * (a_hi - t_lo)) := by
          rw [show (2 / 5 : ℝ) * (a_hi - t_lo) = (2 / 5 : ℝ) * a_hi - (2 / 5 : ℝ) * t_lo by ring,
            Real.exp_sub]
          ring
  have h1ne0 : ¬ ((1 : Fin 2) = 0) := by decide
  have hH_le : ∀ h : H,
      hostWanderLip θ h ≤ (4 / 60000000 : ℝ) * Real.exp ((2 / 5 : ℝ) * (a_hi - t_lo)) :=
    fun h => by
      unfold hostWanderLip PathSample.hostWanderAmp PathSample.hostWanderTime
      rw [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_right h1ne0]
      have h0 := h1term (θ (.hostWanderAmpG h 0)) (θ (.hostWanderTimeG h 0)) 300
        le_rfl (hH_a h 0) (hH_t h 0)
      have h1 := h1term (θ (.hostWanderAmpG h 1)) (θ (.hostWanderTimeG h 1)) 1200
        (by norm_num) (hH_a h 1) (hH_t h 1)
      linarith
  have hD_le : ∀ x : Option (Fin R),
      ownDevWanderLip θ x ≤ (4 / 60000000 : ℝ) * Real.exp ((2 / 5 : ℝ) * (a_hi - t_lo)) :=
    fun x => by
      unfold ownDevWanderLip PathSample.devWanderAmp PathSample.devWanderTime
      rw [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_right h1ne0]
      have h0 := h1term (θ (.devWanderAmpG x 0)) (θ (.devWanderTimeG x 0)) 300
        le_rfl (hD_a x 0) (hD_t x 0)
      have h1 := h1term (θ (.devWanderAmpG x 1)) (θ (.devWanderTimeG x 1)) 1200
        (by norm_num) (hD_a x 1) (hD_t x 1)
      linarith
  unfold maxDevWanderLipSq
  calc ∑ r : Fin R, (devWanderLip θ dep none + devWanderLip θ dep (some (dep.device r))) ^ 2
      ≤ ∑ _r : Fin R, ((16 / 60000000 : ℝ) * Real.exp ((2 / 5 : ℝ) * (a_hi - t_lo))) ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hsum_le : devWanderLip θ dep none + devWanderLip θ dep (some (dep.device r))
            ≤ (16 / 60000000 : ℝ) * Real.exp ((2 / 5 : ℝ) * (a_hi - t_lo)) := by
          unfold devWanderLip
          have h1 := hH_le (PathSample.devHost dep none)
          have h2 := hD_le none
          have h3 := hH_le (PathSample.devHost dep (some (dep.device r)))
          have h4 := hD_le (some (dep.device r))
          linarith
        have hnn : 0 ≤ devWanderLip θ dep none + devWanderLip θ dep (some (dep.device r)) := by
          unfold devWanderLip hostWanderLip ownDevWanderLip
          refine add_nonneg (add_nonneg ?_ ?_) (add_nonneg ?_ ?_) <;>
            exact Finset.sum_nonneg fun _ _ => div_nonneg
              (mul_nonneg zero_le_two (PathSample.logNorm_pos _ _ _).le)
              (PathSample.logNorm_pos _ _ _).le
        exact pow_le_pow_left₀ hnn hsum_le 2
    _ = (R : ℝ) * ((16 / 60000000 : ℝ) * Real.exp ((2 / 5 : ℝ) * (a_hi - t_lo))) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end SliceLiftingAndWander

end Unisono.Solutions.Adaptive.Unified
