/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingCoupledLower
public import Unisono.Spec.Models.StreamingCodedLower

/-!
# Coupled multi-speaker sync, causal packet-loss, and coded end-to-end lower bounds

Completes the coupled lower-bound stack on top of `StreamingCoupledLower` and
`StreamingCodedLower`:

* **Section 4:** Rational-grid measurability (`iInf_Ici_eq_iInf_rat`), `Beta` symmetry
  (`integral_bayesShift_eq_zero`), fiber variance residual (`fiber_frame_capped_sync_with_var_ge`),
  exact quadratic Fenchel duality (`sync_varFin_dual_le`), and tight tilted level bridge
  (`sum_buf_level_le_accrued_target`).
* **Section 5:** Coupled floor definitions (`coupledLevelAndRxFloor`, `coupledEndToEndFloor`,
  `coupledCodedEndToEndFloor`), primal weak duality (`coupledLevelAndRxFloor_le_primal`),
  exact monotonicity (`endToEndLowerFloor_le_coupledEndToEndFloor`), and strict separation
  (`coupledLevelFloor_strict_gt_decoupled`).
* **Section 6A–6E.2:** Split-prior fiber-measure identity, sender-anchored gauge invariance,
  local-speaker interior independence, tilted cell observables and packing, finite-`n` full-space
  and gauge-fiber expectation lower bounds, frame-level unplayed-duration and coupled gauge-fiber
  bounds, shared coupled observable helpers (`cplGaugeObs`, `cplAccruedObs`,
  `cplAccruedObs_limsup_le`), and the full-space Branch 3 lower bound
  (`coupled_branch3_param_lower_bound`).
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology CodedTransport
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf Tame)

variable {H : Type} {R : ℕ}

/-! ## 4. Cross-speaker coupling: rational-grid measurability, `Beta` symmetry,
fiber variance residual, quadratic duality, and tight tilted level bridge -/

/-! ### 4A. Countable rational-grid infimum identity -/

/-- For any continuous `g : ℝ → ℝ≥0∞` and antitone `φ : ℝ → ℝ≥0∞`, the infimum of `g + φ` over
`[0, ∞)` equals its infimum over the countable dense subset `{q : ℚ // (0 : ℝ) ≤ q}`. -/
theorem iInf_Ici_eq_iInf_rat {g φ : ℝ → ℝ≥0∞}
    (hg : Continuous g) (hφ : Antitone φ) :
    (⨅ B ∈ Set.Ici (0 : ℝ), (g B + φ B))
      = ⨅ q : {q : ℚ // (0 : ℝ) ≤ q}, (g q.1 + φ q.1) := by
  refine le_antisymm (le_iInf fun q => iInf₂_le (q.1 : ℝ) q.2) ?_
  refine le_iInf fun B => le_iInf fun hB => ?_
  have hrat : ∀ n : ℕ, ∃ q : ℚ, B < (q : ℝ) ∧ (q : ℝ) < B + 1 / ((n : ℝ) + 1) := fun n =>
    exists_rat_btwn (lt_add_of_pos_right B (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  choose q hq_lo hq_hi using hrat
  have hq_lim : Tendsto (fun n : ℕ => (q n : ℝ)) atTop (𝓝 B) := by
    have hhi : Tendsto (fun n : ℕ => B + 1 / ((n : ℝ) + 1)) atTop (𝓝 B) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using tendsto_const_nhds.add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun n => (hq_lo n).le) (fun n => (hq_hi n).le)
  have hg_lim : Tendsto (fun n : ℕ => g (q n) + φ B) atTop (𝓝 (g B + φ B)) :=
    ((hg.tendsto B).comp hq_lim).add tendsto_const_nhds
  refine ge_of_tendsto hg_lim (Eventually.of_forall fun n => ?_)
  have hq0 : (0 : ℝ) ≤ (q n : ℝ) := le_trans hB (hq_lo n).le
  have h1 : (⨅ r : {r : ℚ // (0 : ℝ) ≤ r}, (g r.1 + φ r.1)) ≤ g (q n) + φ (q n) :=
    iInf_le (fun r : {r : ℚ // (0 : ℝ) ≤ r} => g r.1 + φ r.1) ⟨q n, hq0⟩
  exact h1.trans (add_le_add le_rfl (hφ (hq_lo n).le))

/-- Measurability of `x ↦ ⨅ B ≥ 0, (g x B + φ x B)` when `g x` is continuous in `B`, `φ x` is
antitone in `B`, and both `x ↦ g x B` and `x ↦ φ x B` are measurable for every `B ≥ 0`. -/
theorem measurable_iInf_Ici_cont_antitone {α : Type*} [MeasurableSpace α]
    {g φ : α → ℝ → ℝ≥0∞}
    (hg_c : ∀ x, Continuous (g x)) (hφ_a : ∀ x, Antitone (φ x))
    (hg_m : ∀ B : ℝ, 0 ≤ B → Measurable fun x => g x B)
    (hφ_m : ∀ B : ℝ, 0 ≤ B → Measurable fun x => φ x B) :
    Measurable fun x => ⨅ B ∈ Set.Ici (0 : ℝ), (g x B + φ x B) := by
  have heq : (fun x => ⨅ B ∈ Set.Ici (0 : ℝ), (g x B + φ x B))
      = fun x => ⨅ q : {q : ℚ // (0 : ℝ) ≤ q}, (g x q.1 + φ x q.1) :=
    funext fun x => iInf_Ici_eq_iInf_rat (hg_c x) (hφ_a x)
  rw [heq]
  exact Measurable.iInf fun q => (hg_m q.1 q.2).add (hφ_m q.1 q.2)

/-! ### 4B. Exact `Beta(a, a)` symmetry and `∫ bayesShift ∂splitPrior = 0` -/

/-- Coordinatewise split reversal `s ↦ (1 - s ·)` on undirected edges. -/
def revSplit (s : Edge H → ℝ) (z : Edge H) : ℝ := 1 - s z

theorem revSplit_involutive (s : Edge H → ℝ) : revSplit (revSplit s) = s := by
  funext z; simp [revSplit]

theorem measurable_revSplit : Measurable (revSplit (H := H)) :=
  measurable_pi_iff.mpr fun z => measurable_const.sub (measurable_pi_apply z)

/-- Symmetric `Beta(a, a)` density satisfies `betaPDF a a (1 - x) = betaPDF a a x`. -/
theorem betaPDF_symm (a x : ℝ) : betaPDF a a (1 - x) = betaPDF a a x := by
  unfold betaPDF betaPDFReal
  by_cases hx : 0 < x ∧ x < 1
  · have hx' : 0 < 1 - x ∧ 1 - x < 1 := ⟨by linarith, by linarith⟩
    rw [ite_eq_left hx', ite_eq_left hx, sub_sub_cancel]; congr 1; ring
  · have hx' : ¬ (0 < 1 - x ∧ 1 - x < 1) := fun h => hx ⟨by linarith, by linarith⟩
    rw [ite_eq_right hx', ite_eq_right hx]

private theorem measurePreserving_pi_coord {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    {g : ι → ℝ → ℝ} (hg : ∀ i, MeasurePreserving (g i) (μ i) (μ i)) :
    MeasurePreserving (fun (x : ι → ℝ) (i : ι) => g i (x i)) (Measure.pi μ) (Measure.pi μ) := by
  have hm : Measurable fun (x : ι → ℝ) (i : ι) => g i (x i) :=
    measurable_pi_iff.mpr fun i => (hg i).measurable.comp (measurable_pi_apply i)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : ι → ℝ) (i : ι) => g i (x i)) ⁻¹' Set.univ.pi s
      = Set.univ.pi fun i => g i ⁻¹' s i := by ext x; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (hg i).measurable (hs i), (hg i).map_eq]

theorem measurePreserving_sub_one_betaMeasure (a : ℝ) :
    MeasurePreserving (fun x : ℝ => 1 - x) (betaMeasure a a) (betaMeasure a a) := by
  have hm : Measurable fun x : ℝ => 1 - x := measurable_const.sub measurable_id
  refine ⟨hm, ?_⟩
  ext t ht
  rw [Measure.map_apply hm ht, betaMeasure, withDensity_apply _ (hm ht),
    withDensity_apply _ ht, ← lintegral_indicator (hm ht), ← lintegral_indicator ht]
  have hmp : MeasurePreserving (fun x : ℝ => 1 - x) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_sub_left volume 1
  have hpdf_m : Measurable (betaPDF a a) := (measurable_betaPDFReal a a).ennreal_ofReal
  calc ∫⁻ x, ((fun y : ℝ => 1 - y) ⁻¹' t).indicator (betaPDF a a) x ∂volume
      = ∫⁻ x, (t.indicator (betaPDF a a)) (1 - x) ∂volume := by
        refine lintegral_congr fun x => ?_
        by_cases hx : 1 - x ∈ t
        · have hx' : x ∈ (fun y : ℝ => 1 - y) ⁻¹' t := hx
          rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, betaPDF_symm]
        · have hx' : x ∉ (fun y : ℝ => 1 - y) ⁻¹' t := hx
          rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    _ = ∫⁻ x, t.indicator (betaPDF a a) x ∂volume := hmp.lintegral_comp (hpdf_m.indicator ht)

theorem shiftEdgeSplits_revSplit [DecidableEq H] (m : Told H R) (f : Member m)
    (s : Edge H → ℝ) (δ : NonSender m → ℝ) :
    shiftEdgeSplits m f (revSplit s) (-δ) = revSplit (shiftEdgeSplits m f s δ) := by
  funext z
  simp only [shiftEdgeSplits, revSplit, extendDelta_neg]
  ring

theorem fiberWeight_revSplit [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s : Edge H → ℝ) (δ : NonSender m → ℝ) :
    fiberWeight m f (revSplit s) (-δ) = fiberWeight m f s δ := by
  unfold fiberWeight
  rw [shiftEdgeSplits_revSplit]
  refine Finset.prod_congr rfl fun z _ => ?_
  exact betaPDF_symm (m.edgeShape z) (shiftEdgeSplits m f s δ z)

private theorem measurePreserving_neg_pi {ι : Type*} [Fintype ι] :
    MeasurePreserving (fun δ : ι → ℝ => -δ) (volume : Measure (ι → ℝ)) volume := by
  have hvol : (volume : Measure (ι → ℝ)) = Measure.pi fun _ : ι => (volume : Measure ℝ) := rfl
  rw [hvol]
  exact measurePreserving_pi_coord fun _ => Measure.measurePreserving_neg (volume : Measure ℝ)

theorem fiberZ_revSplit [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s : Edge H → ℝ) :
    fiberZ m f (revSplit s) = fiberZ m f s := by
  unfold fiberZ
  have hmp := measurePreserving_neg_pi (ι := NonSender m)
  have hme : MeasurableEmbedding (fun δ : NonSender m → ℝ => -δ) :=
    (MeasurableEquiv.neg (NonSender m → ℝ)).measurableEmbedding
  calc ∫⁻ δ, fiberWeight m f (revSplit s) δ ∂volume
      = ∫⁻ δ, fiberWeight m f (revSplit s) (-δ) ∂volume :=
        (hmp.lintegral_comp_emb hme (fiberWeight m f (revSplit s))).symm
    _ = ∫⁻ δ, fiberWeight m f s δ ∂volume :=
        lintegral_congr fun δ => fiberWeight_revSplit m f s δ

theorem bayesShift_revSplit [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s : Edge H → ℝ) (h : H) :
    bayesShift m f (revSplit s) h = -bayesShift m f s h := by
  unfold bayesShift
  have hmp_vol := measurePreserving_neg_pi (ι := NonSender m)
  have hme : MeasurableEmbedding (fun δ : NonSender m → ℝ => -δ) :=
    (MeasurableEquiv.neg (NonSender m → ℝ)).measurableEmbedding
  have hmp_fib : MeasurePreserving (fun δ : NonSender m → ℝ => -δ)
      (fiberMeasure m f s) (fiberMeasure m f (revSplit s)) := by
    refine ⟨measurable_neg, ?_⟩
    ext A hA
    rw [Measure.map_apply measurable_neg hA]
    simp only [fiberMeasure, smul_apply, smul_eq_mul, fiberZ_revSplit]
    congr 1
    rw [withDensity_apply _ (measurable_neg hA), withDensity_apply _ hA,
      ← lintegral_indicator (measurable_neg hA), ← lintegral_indicator hA]
    calc ∫⁻ δ, ((- ·) ⁻¹' A).indicator (fiberWeight m f s) δ ∂volume
        = ∫⁻ δ, (A.indicator (fiberWeight m f (revSplit s))) (-δ) ∂volume := by
          refine lintegral_congr fun δ => ?_
          by_cases hδ : -δ ∈ A
          · have hδ' : δ ∈ (- ·) ⁻¹' A := hδ
            rw [Set.indicator_of_mem hδ', Set.indicator_of_mem hδ, fiberWeight_revSplit]
          · have hδ' : δ ∉ (- ·) ⁻¹' A := hδ
            rw [Set.indicator_of_notMem hδ', Set.indicator_of_notMem hδ]
      _ = ∫⁻ δ, A.indicator (fiberWeight m f (revSplit s)) δ ∂volume :=
          hmp_vol.lintegral_comp_emb hme (A.indicator (fiberWeight m f (revSplit s)))
  calc ∫ δ, extendDelta m δ h ∂(fiberMeasure m f (revSplit s))
      = ∫ δ, extendDelta m (-δ) h ∂(fiberMeasure m f s) :=
        (hmp_fib.integral_comp hme _).symm
    _ = ∫ δ, (-extendDelta m δ h) ∂(fiberMeasure m f s) :=
        integral_congr_ae (Eventually.of_forall fun δ => extendDelta_neg m δ h)
    _ = -(∫ δ, extendDelta m δ h ∂(fiberMeasure m f s)) := integral_neg _

private def bayesShiftMeas [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (s : Edge H → ℝ) (h : H) : ℝ :=
  ((fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ
      * ENNReal.ofReal (max (extendDelta m δ h) 0) ∂volume).toReal
    - ((fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ
        * ENNReal.ofReal (max (-extendDelta m δ h) 0) ∂volume).toReal

private theorem measurable_bayesShiftMeas [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (h : H) :
    Measurable fun s : Edge H → ℝ => bayesShiftMeas m f s h := by
  have hpos : Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      fiberWeight m f p.1 p.2 * ENNReal.ofReal (max (extendDelta m p.2 h) 0) :=
    (measurable_fiberWeight m f).mul
      ((((measurable_extendDelta m h).comp measurable_snd).max measurable_const).ennreal_ofReal)
  have hneg : Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      fiberWeight m f p.1 p.2 * ENNReal.ofReal (max (-extendDelta m p.2 h) 0) :=
    (measurable_fiberWeight m f).mul
      (((measurable_neg.comp ((measurable_extendDelta m h).comp measurable_snd)).max
        measurable_const).ennreal_ofReal)
  exact (((measurable_fiberZ m f).inv.mul hpos.lintegral_prod_right').ennreal_toReal).sub
    (((measurable_fiberZ m f).inv.mul hneg.lintegral_prod_right').ennreal_toReal)

private theorem bayesShiftMeas_eq [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {s : Edge H → ℝ} (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤) (h : H) :
    bayesShiftMeas m f s h = bayesShift m f s h := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  let μ := fiberMeasure m f s
  have hint := integrable_extendDelta_fiber hs hpos hfin h
  have hp_int : Integrable (fun δ => max (extendDelta m δ h) 0) μ :=
    hint.sup (integrable_const 0)
  have hn_int : Integrable (fun δ => max (-extendDelta m δ h) 0) μ :=
    hint.neg.sup (integrable_const 0)
  have hfw_m : Measurable (fiberWeight m f s) :=
    (measurable_fiberWeight m f).comp ((measurable_const (a := s)).prodMk measurable_id)
  have hsplit : (fun δ => extendDelta m δ h)
      = fun δ => max (extendDelta m δ h) 0 - max (-extendDelta m δ h) 0 := by
    funext δ
    rcases le_total (extendDelta m δ h) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
  have hlint_eq : ∀ (g : (NonSender m → ℝ) → ℝ), Measurable g → (∀ δ, 0 ≤ g δ) →
      Integrable g μ →
      ∫ δ, g δ ∂μ = ((fiberZ m f s)⁻¹
        * ∫⁻ δ, fiberWeight m f s δ * ENNReal.ofReal (g δ) ∂volume).toReal := by
    intro g hg hgnn _
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hgnn) hg.aestronglyMeasurable]
    congr 1
    simp only [μ, fiberMeasure, lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact lintegral_withDensity_eq_lintegral_mul volume hfw_m hg.ennreal_ofReal
  have hp_eq := hlint_eq (fun δ => max (extendDelta m δ h) 0)
    ((measurable_extendDelta m h).max measurable_const) (fun _ => le_max_right _ _) hp_int
  have hn_eq := hlint_eq (fun δ => max (-extendDelta m δ h) 0)
    ((measurable_neg.comp (measurable_extendDelta m h)).max measurable_const)
    (fun _ => le_max_right _ _) hn_int
  unfold bayesShift bayesShiftMeas
  rw [hsplit, integral_sub hp_int hn_int, hp_eq, hn_eq]

theorem integrable_bayesShift [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (h : H) :
    Integrable (fun s => bayesShift m f s h) (splitPrior m) := by
  have _ : ∀ z : Edge H, IsProbabilityMeasure (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
    fun z => isProbabilityMeasureBeta (m.edgeShape_pos z) (m.edgeShape_pos z)
  have _ : IsProbabilityMeasure (splitPrior m) := by unfold splitPrior; infer_instance
  have hae_eq : (fun s => bayesShiftMeas m f s h) =ᵐ[splitPrior m] (fun s => bayesShift m f s h) :=
    (ae_fiberZ_pos_lt_top m f).mono fun s ⟨hs, hp, hf⟩ => bayesShiftMeas_eq hs hp hf h
  have haesm : AEStronglyMeasurable (fun s => bayesShift m f s h) (splitPrior m) :=
    (measurable_bayesShiftMeas m f h).aestronglyMeasurable.congr hae_eq
  refine Integrable.of_bound haesm (maxHostRtt m f) ?_
  filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨hs, hp, hf⟩
  rw [Real.norm_eq_abs]
  exact abs_bayesShift_le_maxHostRtt hs hp hf h

/-- Exact prior centering of the Bayes gauge shift under symmetric `Beta(a, a)` splits:
`∫ s, bayesShift m f s h ∂(splitPrior m) = 0`. -/
theorem integral_bayesShift_eq_zero [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (h : H) :
    ∫ s, bayesShift m f s h ∂(splitPrior m) = 0 := by
  have _ : ∀ z : Edge H, IsProbabilityMeasure (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
    fun z => isProbabilityMeasureBeta (m.edgeShape_pos z) (m.edgeShape_pos z)
  have hmp : MeasurePreserving (revSplit (H := H)) (splitPrior m) (splitPrior m) := by
    unfold splitPrior
    exact measurePreserving_pi_coord fun z =>
      measurePreserving_sub_one_betaMeasure (m.edgeShape z)
  have hme : MeasurableEmbedding (revSplit (H := H)) := by
    let e : (Edge H → ℝ) ≃ᵐ (Edge H → ℝ) :=
      { toFun := revSplit
        invFun := revSplit
        left_inv := revSplit_involutive
        right_inv := revSplit_involutive
        measurable_toFun := measurable_revSplit
        measurable_invFun := measurable_revSplit }
    exact e.measurableEmbedding
  have hneg : ∫ s, bayesShift m f s h ∂(splitPrior m)
      = -(∫ s, bayesShift m f s h ∂(splitPrior m)) := by
    calc ∫ s, bayesShift m f s h ∂(splitPrior m)
        = ∫ s, bayesShift m f (revSplit s) h ∂(splitPrior m) :=
          (hmp.integral_comp hme _).symm
      _ = ∫ s, (-bayesShift m f s h) ∂(splitPrior m) :=
          integral_congr_ae (Eventually.of_forall fun s => bayesShift_revSplit m f s h)
      _ = -(∫ s, bayesShift m f s h ∂(splitPrior m)) := integral_neg _
  linarith

/-! ### 4C. Fiber variance-residual inequality -/

/-- **Fiber variance-residual lower bound (zero double-counting with `bayesAsymRiskAt`):**
on a subset `Q ⊆ shiftBox m f` with complement mass `α = (μ (shiftBox \ Q)).toReal`, the
capped `c.sync * varFin` average over `Q` retains BOTH `bayesAsymRiskAt (syncWeights c) s` AND
the gauge-centered residual `min (c.sync * varFin (ℓ + bayesShift)) C_var`, at cap
`4 * C_var + 10 * maxSyncFrameCost m f c`. -/
theorem fiber_frame_capped_sync_with_var_ge [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (c : Weights) (hR : 0 < R) (ℓ : Fin R → ℝ)
    {Q : Set (NonSender m → ℝ)} (hQm : MeasurableSet Q) (hQsub : Q ⊆ shiftBox m f)
    {C_var : ℝ} (hCvar : 0 ≤ C_var) :
    let μ := fiberMeasure m f s
    let C_sync := maxSyncFrameCost m f c
    let K_cap := 4 * C_var + 10 * C_sync
    let α := (μ (shiftBox m f \ Q)).toReal
    let a : Fin R → ℝ := fun r => ℓ r + bayesShift m f s (m.host r)
    ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s
        + min ((c.sync : ℝ) * varFin a) C_var
        - 2 * α * (C_sync + C_var))
      ≤ ∫⁻ δ in Q, min (ENNReal.ofReal K_cap)
          (ENNReal.ofReal ((c.sync : ℝ)
            * varFin (fun r => ℓ r + extendDelta m δ (m.host r)))) ∂μ := by
  dsimp only
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  let μ := fiberMeasure m f s
  let cs := syncWeights c
  set C_sync := maxSyncFrameCost m f c
  set K_cap := 4 * C_var + 10 * C_sync
  have hCs_nn : 0 ≤ C_sync := maxSyncFrameCost_nonneg m f c
  have hC_eq : maxAsymFrameCost m f cs = C_sync := rfl
  let H_hi : Set (NonSender m → ℝ) := shiftBox m f \ Q
  have hHm : MeasurableSet H_hi := (measurableSet_shiftBox m f).diff hQm
  set α := (μ H_hi).toReal
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hbox_meas : μ (shiftBox m f) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (measurableSet_shiftBox m f)
    rw [fiberMeasure_compl_shiftBox hs, add_zero, measure_univ] at h1
    exact h1
  have hQH_union : Q ∪ H_hi = shiftBox m f := Set.union_sdiff_cancel hQsub
  have hQH_disj : Disjoint Q H_hi := disjoint_sdiff_self_right
  have hμQ_add : μ Q + μ H_hi = 1 := by
    rw [← measure_union hQH_disj hHm, hQH_union, hbox_meas]
  have hμQ_real : (μ Q).toReal = 1 - α := by
    have h1 := congrArg ENNReal.toReal hμQ_add
    rw [ENNReal.toReal_add (measure_ne_top μ Q) (measure_ne_top μ H_hi),
      ENNReal.toReal_one] at h1
    linarith
  have hα_le1 : α ≤ 1 := by
    have : 0 ≤ (μ Q).toReal := ENNReal.toReal_nonneg
    linarith
  have hbar_le : bayesAsymRiskAt m f cs s ≤ C_sync := by
    rw [← hC_eq]; exact bayesAsymRiskAt_le_maxAsymFrameCost hs hpos hfin cs hR
  let a : Fin R → ℝ := fun r => ℓ r + bayesShift m f s (m.host r)
  let η : (NonSender m → ℝ) → Fin R → ℝ :=
    fun δ r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r)
  have hsplit_a : ∀ δ, (fun r => ℓ r + extendDelta m δ (m.host r)) = fun r => a r + η δ r :=
    fun δ => funext fun r => by simp only [a, η]; ring
  have hfc_eq : ∀ v : Fin R → ℝ, frameCost cs v m.targetLatency = (c.sync : ℝ) * varFin v := by
    intro v; simp [frameCost, cs, syncWeights]
  have hV_nn : 0 ≤ (c.sync : ℝ) * varFin a := by
    rw [← hfc_eq a]; exact frameCost_nonneg cs a m.targetLatency
  -- If `1/2 ≤ α`, the LHS is `≤ 0`, hence `ENNReal.ofReal (≤ 0) = 0 ≤ RHS`!
  rcases le_or_gt (1 / 2 : ℝ) α with hα_big | hα_lt
  · have hnonpos : bayesAsymRiskAt m f cs s + min ((c.sync : ℝ) * varFin a) C_var
        - 2 * α * (C_sync + C_var) ≤ 0 := by
      have hm_le : min ((c.sync : ℝ) * varFin a) C_var ≤ C_var := min_le_right _ _
      nlinarith
    rw [ENNReal.ofReal_of_nonpos hnonpos]
    exact zero_le
  -- Now `α < 1 / 2`!
  by_cases hbig : (c.sync : ℝ) * varFin a ≤ 2 * C_var + 4 * C_sync
  · have hfc_le : ∀ δ ∈ shiftBox m f,
        frameCost cs (fun r => ℓ r + extendDelta m δ (m.host r)) m.targetLatency
          ≤ 2 * ((c.sync : ℝ) * varFin a) + 2 * C_sync := fun δ hδ => by
      rw [hsplit_a δ]
      have h1 := frameCost_add_le cs hR a (η δ) m.targetLatency
      have h2 := shiftCost_le_maxAsymFrameCost hs hpos hfin cs hR hδ
      rw [hfc_eq a] at h1; rw [hC_eq] at h2
      linarith
    have hfc_cap : ∀ δ ∈ Q,
        min (ENNReal.ofReal K_cap)
            (ENNReal.ofReal ((c.sync : ℝ)
              * varFin (fun r => ℓ r + extendDelta m δ (m.host r))))
          = ENNReal.ofReal (frameCost cs
              (fun r => ℓ r + extendDelta m δ (m.host r)) m.targetLatency) := fun δ hδ => by
      rw [← hfc_eq]
      refine min_eq_right (ENNReal.ofReal_le_ofReal ?_)
      have h1 := hfc_le δ (hQsub hδ)
      dsimp only [K_cap]
      linarith
    have hfc_int : Integrable (fun δ =>
        frameCost cs (fun r => ℓ r + extendDelta m δ (m.host r)) m.targetLatency) μ := by
      have hfc_m : Measurable fun δ : NonSender m → ℝ =>
          frameCost cs (fun r => ℓ r + extendDelta m δ (m.host r)) m.targetLatency := by
        unfold frameCost varFin meanFin
        have hcoord : ∀ r : Fin R, Measurable fun δ : NonSender m → ℝ =>
            ℓ r + extendDelta m δ (m.host r) := fun r =>
          measurable_const.add (measurable_extendDelta m (m.host r))
        have hmean : Measurable fun δ : NonSender m → ℝ =>
            (∑ r : Fin R, (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ) :=
          (Finset.measurable_sum Finset.univ fun r _ => hcoord r).div_const _
        exact (measurable_const.mul ((Finset.measurable_sum Finset.univ fun r _ =>
          ((hcoord r).sub hmean).pow_const 2).div_const _)).add
          (measurable_const.mul ((hmean.sub measurable_const).pow_const 2))
      refine Integrable.of_bound hfc_m.aestronglyMeasurable
        (2 * ((c.sync : ℝ) * varFin a) + 2 * C_sync) ?_
      have hbox : ∀ᵐ δ ∂μ, δ ∈ shiftBox m f := by
        rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
      filter_upwards [hbox] with δ hδ
      rw [Real.norm_of_nonneg (frameCost_nonneg cs _ _)]
      exact hfc_le δ hδ
    have hfull := integral_frameCost_gaugeShift hs hpos hfin cs hR ℓ m.targetLatency
    rw [hfc_eq a] at hfull
    have hpart : ∫ δ in Q, frameCost cs (fun r =>
        ℓ r + extendDelta m δ (m.host r)) m.targetLatency ∂μ
        + ∫ δ in H_hi, frameCost cs (fun r => ℓ r + extendDelta m δ (m.host r)) m.targetLatency ∂μ
        = ∫ δ, frameCost cs (fun r => ℓ r + extendDelta m δ (m.host r)) m.targetLatency ∂μ := by
      rw [← setIntegral_union hQH_disj hHm hfc_int.integrableOn hfc_int.integrableOn, hQH_union]
      exact (setIntegral_congr_set (ae_eq_univ.mpr (fiberMeasure_compl_shiftBox hs))).trans
        setIntegral_univ
    have hH_ub : ∫ δ in H_hi,
          frameCost cs (fun r => ℓ r + extendDelta m δ (m.host r)) m.targetLatency ∂μ
        ≤ α * (2 * ((c.sync : ℝ) * varFin a) + 2 * C_sync) := by
      have h1 : ∫ δ in H_hi,
            frameCost cs (fun r => ℓ r + extendDelta m δ (m.host r)) m.targetLatency ∂μ
          ≤ ∫ _ in H_hi, (2 * ((c.sync : ℝ) * varFin a) + 2 * C_sync) ∂μ :=
        setIntegral_mono_on hfc_int.integrableOn (integrable_const _).integrableOn hHm
          fun δ hδ => hfc_le δ hδ.1
      rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
      exact h1
    have hQ_ge : bayesAsymRiskAt m f cs s + min ((c.sync : ℝ) * varFin a) C_var
          - 2 * α * (C_sync + C_var)
        ≤ ∫ δ in Q, frameCost cs
            (fun r => ℓ r + extendDelta m δ (m.host r)) m.targetLatency ∂μ := by
      have hm_le_V : min ((c.sync : ℝ) * varFin a) C_var ≤ (c.sync : ℝ) * varFin a :=
        min_le_left _ _
      have hm_le_C : min ((c.sync : ℝ) * varFin a) C_var ≤ C_var := min_le_right _ _
      have h12 : (1 - 2 * α) * min ((c.sync : ℝ) * varFin a) C_var
          ≤ (1 - 2 * α) * ((c.sync : ℝ) * varFin a) :=
        mul_le_mul_of_nonneg_left hm_le_V (by linarith)
      have h2α : 2 * α * min ((c.sync : ℝ) * varFin a) C_var ≤ 2 * α * C_var :=
        mul_le_mul_of_nonneg_left hm_le_C (by linarith)
      linarith
    rw [setLIntegral_congr_fun hQm hfc_cap]
    rw [← ofReal_integral_eq_lintegral_ofReal hfc_int.integrableOn
      (Eventually.of_forall fun _ => frameCost_nonneg cs _ _)]
    exact ENNReal.ofReal_le_ofReal hQ_ge
  · have hgt : 2 * C_var + 4 * C_sync < (c.sync : ℝ) * varFin a := not_le.mp hbig
    have hpt : ∀ δ ∈ Q, ENNReal.ofReal (C_sync + C_var)
        ≤ min (ENNReal.ofReal K_cap)
            (ENNReal.ofReal ((c.sync : ℝ)
              * varFin (fun r => ℓ r + extendDelta m δ (m.host r)))) := by
      intro δ hδ
      refine le_min (ENNReal.ofReal_le_ofReal (by dsimp only [K_cap]; linarith))
        (ENNReal.ofReal_le_ofReal ?_)
      have hrev : a = fun r => (a r + η δ r) + (-η δ r) := funext fun r => by ring
      have htri : frameCost cs a m.targetLatency
          ≤ 2 * frameCost cs (fun r => a r + η δ r) m.targetLatency
            + 2 * shiftCost cs (fun r => -η δ r) := by
        conv_lhs => rw [hrev]
        exact frameCost_add_le cs hR (fun r => a r + η δ r) (fun r => -η δ r) m.targetLatency
      rw [shiftCost_neg, ← hsplit_a δ, hfc_eq a, hfc_eq] at htri
      have hsc := shiftCost_le_maxAsymFrameCost hs hpos hfin cs hR (hQsub hδ)
      rw [hC_eq] at hsc
      linarith
    have hle_Q : ENNReal.ofReal (C_sync + C_var) * μ Q
        ≤ ∫⁻ δ in Q, min (ENNReal.ofReal K_cap)
            (ENNReal.ofReal ((c.sync : ℝ)
              * varFin (fun r => ℓ r + extendDelta m δ (m.host r)))) ∂μ := by
      calc ENNReal.ofReal (C_sync + C_var) * μ Q
          = ∫⁻ _ in Q, ENNReal.ofReal (C_sync + C_var) ∂μ := (setLIntegral_const _ _).symm
        _ ≤ _ := setLIntegral_mono_ae' hQm (Eventually.of_forall hpt)
    have hμQ_eq : μ Q = ENNReal.ofReal (1 - α) := by
      rw [← hμQ_real, ENNReal.ofReal_toReal (measure_ne_top μ Q)]
    refine le_trans ?_ hle_Q
    rw [hμQ_eq, ← ENNReal.ofReal_mul (add_nonneg hCs_nn hCvar)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm_le : min ((c.sync : ℝ) * varFin a) C_var ≤ C_var := min_le_right _ _
    nlinarith

/-! ### 4D. Admissible dual multipliers, tilted weights/targets, quadratic duality, and
bounded `O(‖λ‖)` pointwise frame lemma -/

/-- Dual multiplier `lam : Fin R → ℝ` for the cross-speaker `c.sync * varFin` Fenchel dual:
zero-sum across speakers, zero whenever `c.sync = 0`, and keeping `c.latency + lam r > 0`
whenever `c.tracking = 0`. -/
def AdmissibleDual (c : Weights) (lam : Fin R → ℝ) : Prop :=
  (∑ r : Fin R, lam r = 0)
  ∧ ((c.sync : ℝ) = 0 → ∀ r, lam r = 0)
  ∧ ((c.tracking : ℝ) = 0 → ∀ r, -(c.latency : ℝ) < lam r)

theorem admissibleDual_zero (c : Weights)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) :
    AdmissibleDual c (fun _ : Fin R => (0 : ℝ)) := by
  refine ⟨by simp, fun _ _ => rfl, fun ht _ => ?_⟩
  have hlat : 0 < (c.latency : ℝ) := hpos.resolve_right (by linarith)
  linarith

/-- Dual quadratic penalty `(1 / (4 c.sync)) * (∑ (lam r)^2) / R`. -/
def dualQuadPen (c : Weights) (lam : Fin R → ℝ) : ℝ :=
  if 0 < (c.sync : ℝ) then
    (1 / (4 * (c.sync : ℝ))) * ((∑ r : Fin R, (lam r) ^ 2) / (R : ℝ))
  else 0

theorem dualQuadPen_nonneg (c : Weights) (lam : Fin R → ℝ) : 0 ≤ dualQuadPen c lam := by
  unfold dualQuadPen
  split_ifs with hs
  · exact mul_nonneg (by positivity)
      (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R))
  · exact le_rfl

theorem dualQuadPen_zero (c : Weights) : dualQuadPen c (fun _ : Fin R => (0 : ℝ)) = 0 := by
  unfold dualQuadPen; split_ifs <;> simp

/-- Per-speaker tilted weights: preserves `c` when `c.tracking > 0`, and tilts `latency` to
`c.latency + μ` when `c.tracking = 0`. -/
def tiltedWeights (c : Weights) (μ : ℝ) : Weights :=
  if 0 < (c.tracking : ℝ) then c
  else { c with latency := Real.toNNReal ((c.latency : ℝ) + μ) }

/-- Per-speaker tilted target latency: shifts `target` by `-μ / (2 c.tracking)` when
`c.tracking > 0`, and leaves `target` unchanged when `c.tracking = 0`. -/
def tiltedTarget (c : Weights) (target μ : ℝ) : ℝ :=
  if 0 < (c.tracking : ℝ) then target - μ / (2 * (c.tracking : ℝ)) else target

/-- Completing-the-square quadratic shift `μ^2 / (4 c.tracking)` (zero when `c.tracking = 0`). -/
def tiltQuadShift (c : Weights) (μ : ℝ) : ℝ :=
  if 0 < (c.tracking : ℝ) then μ ^ 2 / (4 * (c.tracking : ℝ)) else 0

theorem tiltQuadShift_nonneg (c : Weights) (μ : ℝ) : 0 ≤ tiltQuadShift c μ := by
  unfold tiltQuadShift; split_ifs with ht
  · exact div_nonneg (sq_nonneg μ) (by positivity)
  · exact le_rfl

theorem tiltQuadShift_zero (c : Weights) : tiltQuadShift c 0 = 0 := by
  unfold tiltQuadShift; split_ifs <;> simp

theorem tiltedWeights_zero (c : Weights) : tiltedWeights c 0 = c := by
  unfold tiltedWeights
  split_ifs
  · rfl
  · cases c with
    | mk sync latency tracking roughness missed disc =>
      simp only [add_zero, Real.toNNReal_coe]

theorem tiltedTarget_zero (c : Weights) (target : ℝ) : tiltedTarget c target 0 = target := by
  unfold tiltedTarget; split_ifs <;> simp

theorem tiltedWeights_pos {c : Weights} {lam : Fin R → ℝ}
    (_hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hlam : AdmissibleDual c lam) (r : Fin R) :
    0 < ((tiltedWeights c (lam r)).latency : ℝ)
      ∨ 0 < ((tiltedWeights c (lam r)).tracking : ℝ) := by
  unfold tiltedWeights
  by_cases ht : 0 < (c.tracking : ℝ)
  · rw [ite_eq_left ht]; exact Or.inr ht
  · rw [ite_eq_right ht]
    have ht0 : (c.tracking : ℝ) = 0 := le_antisymm (not_lt.mp ht) c.tracking.coe_nonneg
    have hlt := hlam.2.2 ht0 r
    left
    change 0 < ((Real.toNNReal ((c.latency : ℝ) + lam r) : ℝ≥0) : ℝ)
    rw [Real.coe_toNNReal _ (by linarith)]
    linarith

/-- **Exact quadratic Fenchel duality for `c.sync * varFin`:**
for every zero-sum `AdmissibleDual c lam` and every vector `a : Fin R → ℝ`,
`(∑ r, lam r * a r) / R - dualQuadPen c lam ≤ c.sync * varFin a`. -/
theorem sync_varFin_dual_le {c : Weights} {lam : Fin R → ℝ}
    (hR : 0 < R) (hlam : AdmissibleDual c lam) (a : Fin R → ℝ) :
    (∑ r : Fin R, lam r * a r) / (R : ℝ) - dualQuadPen c lam
      ≤ (c.sync : ℝ) * varFin a := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  by_cases hs : 0 < (c.sync : ℝ)
  · have hsum_shift : ∑ r : Fin R, lam r * a r = ∑ r : Fin R, lam r * (a r - meanFin a) := by
      have h1 : ∑ r : Fin R, lam r * (a r - meanFin a)
          = (∑ r : Fin R, lam r * a r) - (∑ r : Fin R, lam r) * meanFin a := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [h1, hlam.1, zero_mul, sub_zero]
    have hpt : ∀ r : Fin R,
        lam r * (a r - meanFin a) - (lam r) ^ 2 / (4 * (c.sync : ℝ))
          ≤ (c.sync : ℝ) * (a r - meanFin a) ^ 2 := fun r => by
      have hsq : 0 ≤ (2 * (c.sync : ℝ) * (a r - meanFin a) - lam r) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq (show 0 ≤ 4 * (c.sync : ℝ) by positivity)
      have hid : (2 * (c.sync : ℝ) * (a r - meanFin a) - lam r) ^ 2 / (4 * (c.sync : ℝ))
          = (c.sync : ℝ) * (a r - meanFin a) ^ 2 - lam r * (a r - meanFin a)
            + (lam r) ^ 2 / (4 * (c.sync : ℝ)) := by
        field_simp [hs.ne']; ring
      linarith
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hRpos.le
    unfold dualQuadPen varFin
    rw [ite_eq_left hs, hsum_shift]
    have hrew : (∑ r : Fin R, lam r * (a r - meanFin a)) / (R : ℝ)
          - 1 / (4 * (c.sync : ℝ)) * ((∑ r : Fin R, lam r ^ 2) / (R : ℝ))
        = ((∑ r : Fin R, lam r * (a r - meanFin a))
            - (∑ r : Fin R, lam r ^ 2) / (4 * (c.sync : ℝ))) / (R : ℝ) := by ring
    have hrew2 : (c.sync : ℝ) * ((∑ r : Fin R, (a r - meanFin a) ^ 2) / (R : ℝ))
        = (c.sync : ℝ) * (∑ r : Fin R, (a r - meanFin a) ^ 2) / (R : ℝ) := by ring
    linarith
  · have hs0 : (c.sync : ℝ) = 0 := le_antisymm (not_lt.mp hs) c.sync.coe_nonneg
    have hl0 : ∀ r, lam r = 0 := hlam.2.1 hs0
    simp [dualQuadPen, hs0, hl0]

/-- Capped per-frame level penalty for a single frame latency `l : ℝ`. -/
def frameLevelVal (c : Weights) (target C_cap l : ℝ) : ℝ :=
  min ((c.latency : ℝ) * max l 0 + (c.tracking : ℝ) * (l - target) ^ 2) C_cap

theorem frameLevelVal_nonneg (c : Weights) (target : ℝ) {C_cap : ℝ} (hC : 0 ≤ C_cap) (l : ℝ) :
    0 ≤ frameLevelVal c target C_cap l := by
  unfold frameLevelVal
  exact le_min (add_nonneg (mul_nonneg c.latency.coe_nonneg (le_max_right l 0))
    (mul_nonneg c.tracking.coe_nonneg (sq_nonneg _))) hC

theorem frameLevelVal_le_cap (c : Weights) (target C_cap l : ℝ) :
    frameLevelVal c target C_cap l ≤ C_cap := min_le_right _ _

/-- Latency deviation scale `L_sc` corresponding to frame cap `excessMult κ u * C_lvl`. -/
def levelScaleCap (m : Told H R) (c : Weights) (u C_lvl : ℝ) : ℝ :=
  let C_eff := excessMult m.clockTolerance u * C_lvl
  if 0 < (c.tracking : ℝ) then Real.sqrt (C_eff / (c.tracking : ℝ))
  else if 0 < (c.latency : ℝ) then C_eff / (c.latency : ℝ) else 0

theorem levelScaleCap_nonneg (m : Told H R) (c : Weights) {u C_lvl : ℝ}
    (hu1 : u < 1) (hC : 0 ≤ C_lvl) : 0 ≤ levelScaleCap m c u C_lvl := by
  unfold levelScaleCap
  dsimp only
  have hCeff : 0 ≤ excessMult m.clockTolerance u * C_lvl :=
    mul_nonneg (zero_lt_one.trans (one_lt_excessMult m.clockTolerance hu1)).le hC
  split_ifs with ht hl
  · exact Real.sqrt_nonneg _
  · exact div_nonneg hCeff hl.le
  · exact le_rfl

/-- Parameterized `O(‖lam‖)` variance cap for shift radius `R_b ≥ 0` (`coupledVarCapAt ... 0 = 0`).
-/
def coupledVarCapAt (m : Told H R) (c : Weights) (u C_lvl R_b : ℝ) (lam : Fin R → ℝ) : ℝ :=
  (∑ r : Fin R, (|lam r| * (levelScaleCap m c u C_lvl + R_b) + tiltQuadShift c (lam r))) / (R : ℝ)

theorem coupledVarCapAt_nonneg (m : Told H R) (c : Weights) {u C_lvl R_b : ℝ}
    (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hRb : 0 ≤ R_b) (lam : Fin R → ℝ) :
    0 ≤ coupledVarCapAt m c u C_lvl R_b lam :=
  div_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg
    (mul_nonneg (abs_nonneg _) (add_nonneg (levelScaleCap_nonneg m c hu1 hC) hRb))
    (tiltQuadShift_nonneg c _)) (Nat.cast_nonneg R)

theorem coupledVarCapAt_zero (m : Told H R) (c : Weights) (u C_lvl R_b : ℝ) :
    coupledVarCapAt m c u C_lvl R_b (fun _ => 0) = 0 := by
  unfold coupledVarCapAt; simp [tiltQuadShift_zero]

theorem coupledVarCapAt_mono_radius (m : Told H R) (c : Weights) (u C_lvl : ℝ)
    {R₁ R₂ : ℝ} (h12 : R₁ ≤ R₂) (lam : Fin R → ℝ) :
    coupledVarCapAt m c u C_lvl R₁ lam ≤ coupledVarCapAt m c u C_lvl R₂ lam := by
  unfold coupledVarCapAt
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => add_le_add ?_ le_rfl)
    (Nat.cast_nonneg R)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h12) (abs_nonneg _)

/-- `O(‖lam‖)` variance cap for the bounded Pointwise Frame Lemma (`coupledVarCap ... 0 = 0`). -/
def coupledVarCap [Fintype H] (m : Told H R) (f : Member m) (c : Weights)
    (u C_lvl : ℝ) (lam : Fin R → ℝ) : ℝ :=
  coupledVarCapAt m c u C_lvl (maxHostRtt m f) lam

theorem coupledVarCap_nonneg [Fintype H] (m : Told H R) (f : Member m) (c : Weights)
    {u C_lvl : ℝ} (hu1 : u < 1) (hC : 0 ≤ C_lvl) (lam : Fin R → ℝ) :
    0 ≤ coupledVarCap m f c u C_lvl lam :=
  coupledVarCapAt_nonneg m c hu1 hC (maxHostRtt_pos m f).le lam

theorem coupledVarCap_zero [Fintype H] (m : Told H R) (f : Member m) (c : Weights)
    (u C_lvl : ℝ) : coupledVarCap m f c u C_lvl (fun _ => 0) = 0 :=
  coupledVarCapAt_zero m c u C_lvl (maxHostRtt m f)

/-- Parameterized `O(‖lam‖)` shift budget `((∑ |lam r|) / R) * R_b` (vanishes at `lam = 0`). -/
def coupledShiftBudgetAt (R_b : ℝ) (lam : Fin R → ℝ) : ℝ :=
  ((∑ r : Fin R, |lam r|) / (R : ℝ)) * R_b

theorem coupledShiftBudgetAt_nonneg {R_b : ℝ} (hRb : 0 ≤ R_b) (lam : Fin R → ℝ) :
    0 ≤ coupledShiftBudgetAt R_b lam :=
  mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg R)) hRb

theorem coupledShiftBudgetAt_zero (R_b : ℝ) :
    coupledShiftBudgetAt R_b (fun _ : Fin R => (0 : ℝ)) = 0 := by
  unfold coupledShiftBudgetAt; simp

/-- `O(‖lam‖)` gauge-shift budget `((∑ |lam r|) / R) * maxHostRtt` (vanishes at `lam = 0`). -/
def coupledShiftBudget [Fintype H] (m : Told H R) (f : Member m) (lam : Fin R → ℝ) : ℝ :=
  coupledShiftBudgetAt (maxHostRtt m f) lam

theorem coupledShiftBudget_nonneg [Fintype H] (m : Told H R) (f : Member m) (lam : Fin R → ℝ) :
    0 ≤ coupledShiftBudget m f lam :=
  coupledShiftBudgetAt_nonneg (maxHostRtt_pos m f).le lam

theorem coupledShiftBudget_zero [Fintype H] (m : Told H R) (f : Member m) :
    coupledShiftBudget m f (fun _ => 0) = 0 :=
  coupledShiftBudgetAt_zero (maxHostRtt m f)

/-- `O(‖lam‖ / m.rate)` negative-latency interpolation residual when `c.tracking = 0`
(identically zero when `c.tracking > 0` or `lam = 0`). -/
def coupledNegErr (m : Told H R) (c : Weights) (lam : Fin R → ℝ) : ℝ :=
  if 0 < (c.tracking : ℝ) then 0
  else ((∑ r : Fin R, |lam r|) / (R : ℝ)) * (Real.exp m.clockTolerance / m.rate)

theorem coupledNegErr_nonneg (m : Told H R) (c : Weights) (lam : Fin R → ℝ) :
    0 ≤ coupledNegErr m c lam := by
  unfold coupledNegErr
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg R))
      (div_nonneg (Real.exp_pos _).le m.rate_pos.le)

theorem coupledNegErr_zero (m : Told H R) (c : Weights) :
    coupledNegErr m c (fun _ => 0) = 0 := by
  unfold coupledNegErr; split_ifs <;> simp

/-- Tightened per-speaker bridge rate error (`4 * Lq * exp(2κ)` instead of `6 * Lq * exp(2κ)`),
freeing `2 * Lq * exp(2κ) * Δ₀` to absorb `coupledNegErr` completely with zero extra RHS error. -/
def tightBridgeRateErr (m : Told H R) (c : Weights) (C_lvl u : ℝ) : ℝ :=
  let κ := m.clockTolerance
  let Lq := levelLipBound c (excessMult κ u * C_lvl)
  let Lf := levelFLip c C_lvl
  (Real.exp κ / m.rate)
    * (4 * Lq * Real.exp (2 * κ) + 4 * Lf * Real.exp (2 * κ) + 3 * Lq)

theorem tightBridgeRateErr_nonneg (m : Told H R) (c : Weights) {C_lvl u : ℝ} (hC : 0 ≤ C_lvl) :
    0 ≤ tightBridgeRateErr m c C_lvl u := by
  unfold tightBridgeRateErr
  have h1 : 0 ≤ levelLipBound c (excessMult m.clockTolerance u * C_lvl) := levelLipBound_nonneg c _
  have h2 : 0 ≤ levelFLip c C_lvl := levelFLip_nonneg c hC
  have h3 : 0 ≤ Real.exp m.clockTolerance / m.rate := div_nonneg (Real.exp_pos _).le m.rate_pos.le
  positivity

/-- Target-parameterized `T`-independent boundary constant in the sample-to-frame bridge. -/
def bridgeConstTarget (m : Told H R) (c : Weights) (target C_lvl u : ℝ) : ℝ :=
  C_lvl * (2 * (levelCutoff c target C_lvl m.clockTolerance u + 1
      + Real.exp m.clockTolerance / m.rate)
    + (4 * Real.exp m.clockTolerance
      + 2 * Real.exp (-m.clockTolerance) * (excessMult m.clockTolerance u - 1)) / m.rate)

theorem bridgeConstTarget_nonneg (m : Told H R) (c : Weights) (target : ℝ) {C_lvl u : ℝ}
    (hC : 0 ≤ C_lvl) (hu1 : u < 1) : 0 ≤ bridgeConstTarget m c target C_lvl u := by
  unfold bridgeConstTarget
  have hM : 1 < excessMult m.clockTolerance u := one_lt_excessMult m.clockTolerance hu1
  have hcut : 0 ≤ levelCutoff c target C_lvl m.clockTolerance u :=
    levelCutoff_nonneg c target C_lvl m.clockTolerance u
  have hr : 0 < m.rate := m.rate_pos
  have he1 : 0 < Real.exp m.clockTolerance := Real.exp_pos _
  have he2 : 0 < Real.exp (-m.clockTolerance) := Real.exp_pos _
  have hM1 : 0 < excessMult m.clockTolerance u - 1 := sub_pos.mpr hM
  positivity

/-- **Exact `bridgeRateErr` conservation under dual tilting:** the speaker average of
`tightBridgeRateErr (tiltedWeights c (lam r))` plus `coupledNegErr` is ALWAYS bounded above by
the untitled `bridgeRateErr m c C_lvl u`! -/
theorem avg_tightBridgeRateErr_add_negErr_le
    (m : Told H R) (c : Weights) {u C_lvl : ℝ} {lam : Fin R → ℝ}
    (hR : 0 < R) (_hC : 0 ≤ C_lvl) (hlam : AdmissibleDual c lam) :
    (∑ r : Fin R, tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u) / (R : ℝ)
      + coupledNegErr m c lam
      ≤ bridgeRateErr m c C_lvl u := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set κ := m.clockTolerance
  set Δ₀ := Real.exp κ / m.rate
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  by_cases ht : 0 < (c.tracking : ℝ)
  · have htw : ∀ r, tiltedWeights c (lam r) = c := fun r => by
      unfold tiltedWeights; exact ite_eq_left ht
    have hneg : coupledNegErr m c lam = 0 := by
      unfold coupledNegErr; exact ite_eq_left ht
    simp_rw [htw]
    rw [hneg, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hRpos.ne']
    unfold tightBridgeRateErr bridgeRateErr
    have hLq : 0 ≤ levelLipBound c (excessMult κ u * C_lvl) := levelLipBound_nonneg c _
    have he2 : 0 < Real.exp (2 * κ) := Real.exp_pos _
    have h1 : 4 * levelLipBound c (excessMult κ u * C_lvl) * Real.exp (2 * κ)
        ≤ 6 * levelLipBound c (excessMult κ u * C_lvl) * Real.exp (2 * κ) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left (show
        4 * levelLipBound c (excessMult κ u * C_lvl) * Real.exp (2 * κ)
          + 4 * levelFLip c C_lvl * Real.exp (2 * κ)
          + 3 * levelLipBound c (excessMult κ u * C_lvl)
        ≤ 6 * levelLipBound c (excessMult κ u * C_lvl) * Real.exp (2 * κ)
          + 4 * levelFLip c C_lvl * Real.exp (2 * κ)
          + 3 * levelLipBound c (excessMult κ u * C_lvl) by linarith) hΔ₀.le
    exact hmul
  · have ht0 : (c.tracking : ℝ) = 0 := le_antisymm (not_lt.mp ht) c.tracking.coe_nonneg
    have htr_eq : ∀ r : Fin R,
        tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u
          = tightBridgeRateErr m c C_lvl u
            + Δ₀ * (8 * Real.exp (2 * κ) + 3) * lam r := fun r => by
      have hlat_pos : 0 < (c.latency : ℝ) + lam r := by linarith [hlam.2.2 ht0 r]
      have htw_lat : ((tiltedWeights c (lam r)).latency : ℝ) = (c.latency : ℝ) + lam r := by
        unfold tiltedWeights; rw [ite_eq_right ht]
        exact Real.coe_toNNReal _ hlat_pos.le
      have htw_trk : ((tiltedWeights c (lam r)).tracking : ℝ) = 0 := by
        unfold tiltedWeights; rw [ite_eq_right ht]; exact ht0
      have hLq_r : levelLipBound (tiltedWeights c (lam r)) (excessMult κ u * C_lvl)
          = (c.latency : ℝ) + lam r := by
        unfold levelLipBound; rw [htw_lat, htw_trk, zero_mul, Real.sqrt_zero, mul_zero, add_zero]
      have hLf_r : levelFLip (tiltedWeights c (lam r)) C_lvl
          = (c.latency : ℝ) + lam r + C_lvl := by
        unfold levelFLip levelLipBound
        rw [htw_lat, htw_trk, zero_mul, Real.sqrt_zero, mul_zero, add_zero]
      have hLq_0 : levelLipBound c (excessMult κ u * C_lvl) = (c.latency : ℝ) := by
        unfold levelLipBound; rw [ht0, zero_mul, Real.sqrt_zero, mul_zero, add_zero]
      have hLf_0 : levelFLip c C_lvl = (c.latency : ℝ) + C_lvl := by
        unfold levelFLip levelLipBound; rw [ht0, zero_mul, Real.sqrt_zero, mul_zero, add_zero]
      unfold tightBridgeRateErr
      dsimp only
      rw [hLq_r, hLf_r, hLq_0, hLf_0]
      change Δ₀ * _ = Δ₀ * _ + _
      ring
    have havg : (∑ r : Fin R, tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u) / (R : ℝ)
        = tightBridgeRateErr m c C_lvl u := by
      simp_rw [htr_eq]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hlam.1, mul_zero, add_zero,
        mul_div_cancel_left₀ _ hRpos.ne']
    have habs_sum : (∑ r : Fin R, |lam r|) / (R : ℝ) ≤ 2 * (c.latency : ℝ) := by
      rw [div_le_iff₀ hRpos]
      have hpt : ∀ r : Fin R, |lam r| ≤ lam r + 2 * (c.latency : ℝ) := fun r => by
        have hlt := hlam.2.2 ht0 r
        rcases le_or_gt 0 (lam r) with hnn | hneg
        · rw [abs_of_nonneg hnn]; linarith [c.latency.coe_nonneg]
        · rw [abs_of_neg hneg]; linarith
      calc ∑ r : Fin R, |lam r|
          ≤ ∑ r : Fin R, (lam r + 2 * (c.latency : ℝ)) := Finset.sum_le_sum fun r _ => hpt r
        _ = (∑ r : Fin R, lam r) + ∑ _ : Fin R, (2 * (c.latency : ℝ)) := Finset.sum_add_distrib
        _ = 2 * (c.latency : ℝ) * (R : ℝ) := by
            rw [hlam.1, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; ring
    have hneg_le : coupledNegErr m c lam ≤ 2 * (c.latency : ℝ) * Real.exp (2 * κ) * Δ₀ := by
      unfold coupledNegErr; rw [ite_eq_right ht]
      have he1 : 1 ≤ Real.exp (2 * κ) := Real.one_le_exp (by linarith [m.clockTolerance_nonneg])
      have h1 : ((∑ r : Fin R, |lam r|) / (R : ℝ)) * Δ₀ ≤ (2 * (c.latency : ℝ)) * Δ₀ :=
        mul_le_mul_of_nonneg_right habs_sum hΔ₀.le
      have h2 : 0 ≤ 2 * (c.latency : ℝ) * Δ₀ := by positivity
      nlinarith
    have hdiff : bridgeRateErr m c C_lvl u - tightBridgeRateErr m c C_lvl u
        = 2 * (c.latency : ℝ) * Real.exp (2 * κ) * Δ₀ := by
      have hLq_0 : levelLipBound c (excessMult κ u * C_lvl) = (c.latency : ℝ) := by
        unfold levelLipBound; rw [ht0, zero_mul, Real.sqrt_zero, mul_zero, add_zero]
      unfold bridgeRateErr tightBridgeRateErr
      dsimp only
      rw [hLq_0]
      change Δ₀ * _ - Δ₀ * _ = _
      ring
    linarith

/-- Per-speaker excess bound: for ANY single speaker `r` and ANY frame latency `l`,
the `C_eff`-capped tilted frame level cost exceeds the `K_main`-capped untitled frame level cost
(whenever `C_eff ≤ K_main`) by at most `|lam r| * levelScaleCap + tiltQuadShift c (lam r)`. -/
theorem frameLevelVal_tilted_le_base
    (m : Told H R) (c : Weights) {u C_lvl K_main : ℝ} {lam : Fin R → ℝ}
    (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hlam : AdmissibleDual c lam)
    (hK : excessMult m.clockTolerance u * C_lvl ≤ K_main)
    (r : Fin R) (l : ℝ) :
    frameLevelVal (tiltedWeights c (lam r)) (tiltedTarget c m.targetLatency (lam r))
        (excessMult m.clockTolerance u * C_lvl) l
      ≤ frameLevelVal c m.targetLatency K_main l
        + |lam r| * levelScaleCap m c u C_lvl + tiltQuadShift c (lam r) := by
  set C_eff := excessMult m.clockTolerance u * C_lvl
  set L_sc := levelScaleCap m c u C_lvl
  have hLsc_nn : 0 ≤ L_sc := levelScaleCap_nonneg m c hu1 hC
  set baseVal : ℝ := (c.latency : ℝ) * max l 0 + (c.tracking : ℝ) * (l - m.targetLatency) ^ 2
  by_cases hge : C_eff ≤ baseVal
  · have hmin_ge : C_eff ≤ frameLevelVal c m.targetLatency K_main l :=
      le_min hge hK
    exact (frameLevelVal_le_cap _ _ _ _).trans
      (by linarith [mul_nonneg (abs_nonneg (lam r)) hLsc_nn, tiltQuadShift_nonneg c (lam r)])
  · have hlt : baseVal < C_eff := not_le.mp hge
    have hmain : frameLevelVal c m.targetLatency K_main l = baseVal :=
      min_eq_left (hlt.le.trans hK)
    rw [hmain]
    refine (min_le_left _ _).trans ?_
    by_cases ht : 0 < (c.tracking : ℝ)
    · have hsq : (l - m.targetLatency) ^ 2 ≤ C_eff / (c.tracking : ℝ) := by
        rw [le_div_iff₀ ht]
        have hlat_nn : 0 ≤ (c.latency : ℝ) * max l 0 :=
          mul_nonneg c.latency.coe_nonneg (le_max_right _ _)
        dsimp only [baseVal] at hlt
        linarith
      have habs : |l - m.targetLatency| ≤ L_sc := by
        have h1 : |l - m.targetLatency| ≤ Real.sqrt (C_eff / (c.tracking : ℝ)) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
        simpa only [L_sc, levelScaleCap, ite_eq_left ht] using h1
      have htw : tiltedWeights c (lam r) = c := by unfold tiltedWeights; exact ite_eq_left ht
      have htg : tiltedTarget c m.targetLatency (lam r)
          = m.targetLatency - lam r / (2 * (c.tracking : ℝ)) := by
        unfold tiltedTarget; exact ite_eq_left ht
      have htq : tiltQuadShift c (lam r) = (lam r) ^ 2 / (4 * (c.tracking : ℝ)) := by
        unfold tiltQuadShift; exact ite_eq_left ht
      rw [htw, htg, htq]
      have hid : (c.tracking : ℝ)
            * (l - (m.targetLatency - lam r / (2 * (c.tracking : ℝ)))) ^ 2
          = (c.tracking : ℝ) * (l - m.targetLatency) ^ 2
            + lam r * (l - m.targetLatency)
            + (lam r) ^ 2 / (4 * (c.tracking : ℝ)) := by
        field_simp [ht.ne']; ring
      have hmul : lam r * (l - m.targetLatency) ≤ |lam r| * L_sc := by
        calc lam r * (l - m.targetLatency)
            ≤ |lam r * (l - m.targetLatency)| := le_abs_self _
          _ = |lam r| * |l - m.targetLatency| := abs_mul _ _
          _ ≤ |lam r| * L_sc := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      dsimp only [baseVal]
      linarith
    · have ht0 : (c.tracking : ℝ) = 0 := le_antisymm (not_lt.mp ht) c.tracking.coe_nonneg
      have hlat : 0 < (c.latency : ℝ) := hpos.resolve_right (by linarith)
      have hmax_le : max l 0 ≤ L_sc := by
        have h1 : max l 0 ≤ C_eff / (c.latency : ℝ) := by
          rw [le_div_iff₀ hlat]
          dsimp only [baseVal] at hlt
          rw [ht0, zero_mul, add_zero] at hlt
          linarith
        simpa only [L_sc, levelScaleCap, ite_eq_right ht, ite_eq_left hlat] using h1
      have hlat_pos : 0 < (c.latency : ℝ) + lam r := by linarith [hlam.2.2 ht0 r]
      have htw_lat : ((tiltedWeights c (lam r)).latency : ℝ) = (c.latency : ℝ) + lam r := by
        unfold tiltedWeights; rw [ite_eq_right ht]
        exact Real.coe_toNNReal _ hlat_pos.le
      have htw_trk : ((tiltedWeights c (lam r)).tracking : ℝ) = 0 := by
        unfold tiltedWeights; rw [ite_eq_right ht]; exact ht0
      rw [htw_lat, htw_trk, zero_mul, add_zero]
      have hmul : lam r * max l 0 ≤ |lam r| * L_sc := by
        calc lam r * max l 0 ≤ |lam r| * max l 0 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (le_max_right _ _)
          _ ≤ |lam r| * L_sc := mul_le_mul_of_nonneg_left hmax_le (abs_nonneg _)
      dsimp only [baseVal]
      rw [ht0, zero_mul, add_zero]
      linarith [tiltQuadShift_nonneg c (lam r)]

/-- **Parameterized Bounded `O(‖lam‖)` Pointwise Frame Lemma:** for every frame with signed
latencies `l r ≥ -Δ₀` and bounded shifts `|b r| ≤ R_b` (valid for `R_b = 0` in full-space
Branch 3 and `R_b = 2 * maxHostRtt m f` on the gauge fiber in Branch 2!). -/
theorem pointwise_frame_coupled_le_at
    (m : Told H R) (c : Weights) {u C_lvl R_b : ℝ} {lam : Fin R → ℝ}
    (hR : 0 < R) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hRb : 0 ≤ R_b)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hlam : AdmissibleDual c lam)
    {l b : Fin R → ℝ}
    (hl_ge : ∀ r : Fin R, -(Real.exp m.clockTolerance / m.rate) ≤ l r)
    (hb_le : ∀ r : Fin R, |b r| ≤ R_b) :
    let C_eff := excessMult m.clockTolerance u * C_lvl
    let B_lam := coupledShiftBudgetAt R_b lam
    let C_var := coupledVarCapAt m c u C_lvl R_b lam
    let K_main := (R : ℝ) * (C_eff + B_lam)
    let Q_tilt := (∑ r : Fin R, tiltQuadShift c (lam r)) / (R : ℝ)
    (∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
        (tiltedTarget c m.targetLatency (lam r)) C_eff (l r)) / (R : ℝ)
      + B_lam
      ≤ min ((c.sync : ℝ) * varFin (fun r => l r + b r)) C_var
        + (∑ r : Fin R, frameLevelVal c m.targetLatency K_main (l r)) / (R : ℝ)
        + (B_lam - (∑ r : Fin R, lam r * b r) / (R : ℝ)
            + dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) := by
  dsimp only
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  set C_eff := excessMult m.clockTolerance u * C_lvl
  have hCeff : 0 ≤ C_eff :=
    mul_nonneg (zero_lt_one.trans (one_lt_excessMult m.clockTolerance hu1)).le hC
  set B_lam := coupledShiftBudgetAt R_b lam
  have hBlam : 0 ≤ B_lam := coupledShiftBudgetAt_nonneg hRb lam
  set C_var := coupledVarCapAt m c u C_lvl R_b lam
  have hCvar : 0 ≤ C_var := coupledVarCapAt_nonneg m c hu1 hC hRb lam
  set K_main := (R : ℝ) * (C_eff + B_lam)
  have hKmain : 0 ≤ K_main := mul_nonneg hRpos.le (add_nonneg hCeff hBlam)
  have hCeff_le_K : C_eff ≤ K_main := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    dsimp only [K_main]; nlinarith
  set Q_tilt := (∑ r : Fin R, tiltQuadShift c (lam r)) / (R : ℝ)
  have hQtilt : 0 ≤ Q_tilt :=
    div_nonneg (Finset.sum_nonneg fun _ _ => tiltQuadShift_nonneg c _) hRpos.le
  have hdual : 0 ≤ dualQuadPen c lam := dualQuadPen_nonneg c lam
  have hneg_nn : 0 ≤ coupledNegErr m c lam := coupledNegErr_nonneg m c lam
  have hvar_nn : 0 ≤ (c.sync : ℝ) * varFin (fun r => l r + b r) :=
    mul_nonneg c.sync.coe_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hRpos.le)
  have hshift_bd : (∑ r : Fin R, lam r * b r) / (R : ℝ) ≤ B_lam := by
    unfold B_lam coupledShiftBudgetAt
    rw [← mul_div_right_comm, Finset.sum_mul]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) hRpos.le
    calc lam r * b r ≤ |lam r * b r| := le_abs_self _
      _ = |lam r| * |b r| := abs_mul _ _
      _ ≤ |lam r| * R_b := mul_le_mul_of_nonneg_left (hb_le r) (abs_nonneg _)
  let baseVal : Fin R → ℝ := fun r =>
    (c.latency : ℝ) * max (l r) 0 + (c.tracking : ℝ) * (l r - m.targetLatency) ^ 2
  let tiltVal : Fin R → ℝ := fun r =>
    ((tiltedWeights c (lam r)).latency : ℝ) * max (l r) 0
      + ((tiltedWeights c (lam r)).tracking : ℝ)
        * (l r - tiltedTarget c m.targetLatency (lam r)) ^ 2
  -- Case 1: some speaker exceeds `K_main`!
  by_cases hex : ∃ r₀ : Fin R, K_main < baseVal r₀
  · obtain ⟨r₀, hr₀⟩ := hex
    have hlhs_le : (∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) C_eff (l r)) / (R : ℝ) ≤ C_eff := by
      rw [div_le_iff₀ hRpos]
      calc ∑ r : Fin R, frameLevelVal _ _ C_eff (l r)
          ≤ ∑ _ : Fin R, C_eff := Finset.sum_le_sum fun r _ => frameLevelVal_le_cap _ _ _ _
        _ = C_eff * (R : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hrhs_ge : C_eff + B_lam
        ≤ (∑ r : Fin R, frameLevelVal c m.targetLatency K_main (l r)) / (R : ℝ) := by
      have h1 : K_main ≤ ∑ r : Fin R, frameLevelVal c m.targetLatency K_main (l r) := by
        calc K_main = frameLevelVal c m.targetLatency K_main (l r₀) := (min_eq_right hr₀.le).symm
          _ ≤ ∑ r : Fin R, frameLevelVal c m.targetLatency K_main (l r) :=
            Finset.single_le_sum (f := fun r => frameLevelVal c m.targetLatency K_main (l r))
              (fun r _ => frameLevelVal_nonneg c _ hKmain (l r)) (Finset.mem_univ r₀)
      have h2 := div_le_div_of_nonneg_right h1 hRpos.le
      dsimp only [K_main] at h2
      rwa [mul_div_cancel_left₀ _ hRpos.ne'] at h2
    have hmin_nn : 0 ≤ min ((c.sync : ℝ) * varFin (fun r => l r + b r)) C_var :=
      le_min hvar_nn hCvar
    linarith
  have hall_le : ∀ r : Fin R, baseVal r ≤ K_main := fun r => not_lt.mp fun h => hex ⟨r, h⟩
  have hmain_eq : ∀ r : Fin R, frameLevelVal c m.targetLatency K_main (l r) = baseVal r :=
    fun r => min_eq_left (hall_le r)
  -- Case 2: `C_var < c.sync * varFin (l + b)`!
  by_cases hvar_big : C_var < (c.sync : ℝ) * varFin (fun r => l r + b r)
  · rw [min_eq_right hvar_big.le]
    have hpt : ∀ r : Fin R,
        frameLevelVal (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) C_eff (l r)
          ≤ frameLevelVal c m.targetLatency K_main (l r)
            + |lam r| * levelScaleCap m c u C_lvl + tiltQuadShift c (lam r) := fun r =>
      frameLevelVal_tilted_le_base m c hu1 hC hpos hlam hCeff_le_K r (l r)
    have hsum := div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r) hRpos.le
    have hCvar_eq : C_var = (∑ r : Fin R,
          (|lam r| * levelScaleCap m c u C_lvl + tiltQuadShift c (lam r))) / (R : ℝ) + B_lam := by
      unfold C_var coupledVarCapAt B_lam coupledShiftBudgetAt
      rw [← mul_div_right_comm, ← add_div, Finset.sum_mul, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun r _ => by ring
    have hsplit_sum : (∑ r : Fin R, (frameLevelVal c m.targetLatency K_main (l r)
            + |lam r| * levelScaleCap m c u C_lvl + tiltQuadShift c (lam r))) / (R : ℝ)
        = (∑ r : Fin R, frameLevelVal c m.targetLatency K_main (l r)) / (R : ℝ)
          + (∑ r : Fin R, (|lam r| * levelScaleCap m c u C_lvl + tiltQuadShift c (lam r)))
              / (R : ℝ) := by
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun r _ => by ring
    linarith
  -- Case 3: `c.sync * varFin (l + b) ≤ C_var`!
  simp_rw [hmain_eq]
  have hvar_le : (c.sync : ℝ) * varFin (fun r => l r + b r) ≤ C_var := not_lt.mp hvar_big
  rw [min_eq_left hvar_le]
  have hdual_lb := sync_varFin_dual_le hR hlam (fun r => l r + b r)
  have hsum_lb : (∑ r : Fin R, lam r * (l r + b r)) / (R : ℝ)
      = (∑ r : Fin R, lam r * l r) / (R : ℝ) + (∑ r : Fin R, lam r * b r) / (R : ℝ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun r _ => by ring
  have hlhs_le : (∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
        (tiltedTarget c m.targetLatency (lam r)) C_eff (l r)) / (R : ℝ)
      ≤ (∑ r : Fin R, tiltVal r) / (R : ℝ) :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun r _ => min_le_left _ _) hRpos.le
  have htilt_sum : (∑ r : Fin R, tiltVal r) / (R : ℝ)
      ≤ (∑ r : Fin R, baseVal r) / (R : ℝ) + (∑ r : Fin R, lam r * l r) / (R : ℝ)
        + Q_tilt + coupledNegErr m c lam := by
    by_cases ht : 0 < (c.tracking : ℝ)
    · have hpt : ∀ r : Fin R,
          tiltVal r = baseVal r + lam r * l r - lam r * m.targetLatency
            + tiltQuadShift c (lam r) := fun r => by
        dsimp only [tiltVal, baseVal]
        have htw : tiltedWeights c (lam r) = c := by unfold tiltedWeights; exact ite_eq_left ht
        have htg : tiltedTarget c m.targetLatency (lam r)
            = m.targetLatency - lam r / (2 * (c.tracking : ℝ)) := by
          unfold tiltedTarget; exact ite_eq_left ht
        have htq : tiltQuadShift c (lam r) = (lam r) ^ 2 / (4 * (c.tracking : ℝ)) := by
          unfold tiltQuadShift; exact ite_eq_left ht
        rw [htw, htg, htq]
        field_simp [ht.ne']; ring
      have heq : (∑ r : Fin R, tiltVal r)
          = (∑ r : Fin R, baseVal r) + (∑ r : Fin R, lam r * l r)
            + (∑ r : Fin R, tiltQuadShift c (lam r)) := by
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, hlam.1, zero_mul, sub_zero]
      rw [heq, add_div, add_div]
      linarith
    · have ht0 : (c.tracking : ℝ) = 0 := le_antisymm (not_lt.mp ht) c.tracking.coe_nonneg
      have hpt : ∀ r : Fin R,
          tiltVal r ≤ baseVal r + lam r * l r + |lam r| * Δ₀ := fun r => by
        have hlat_pos : 0 < (c.latency : ℝ) + lam r := by linarith [hlam.2.2 ht0 r]
        have htw_lat : ((tiltedWeights c (lam r)).latency : ℝ) = (c.latency : ℝ) + lam r := by
          unfold tiltedWeights; rw [ite_eq_right ht]
          exact Real.coe_toNNReal _ hlat_pos.le
        have htw_trk : ((tiltedWeights c (lam r)).tracking : ℝ) = 0 := by
          unfold tiltedWeights; rw [ite_eq_right ht]; exact ht0
        dsimp only [tiltVal, baseVal]
        rw [htw_lat, htw_trk, ht0, zero_mul, zero_mul, add_zero, add_zero]
        rcases le_or_gt 0 (l r) with hlnn | hlneg
        · rw [max_eq_left hlnn]
          linarith [mul_nonneg (abs_nonneg (lam r)) hΔ₀.le]
        · rw [max_eq_right hlneg.le, mul_zero, mul_zero, zero_add]
          have h1 : -(lam r * l r) ≤ |lam r| * Δ₀ := by
            have habs : |l r| ≤ Δ₀ := by rw [abs_of_neg hlneg]; linarith [hl_ge r]
            calc -(lam r * l r) ≤ |-(lam r * l r)| := le_abs_self _
              _ = |lam r * l r| := abs_neg _
              _ = |lam r| * |l r| := abs_mul _ _
              _ ≤ |lam r| * Δ₀ := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
          linarith
      have hsum := div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r) hRpos.le
      have hrhs_eq : (∑ r : Fin R, (baseVal r + lam r * l r + |lam r| * Δ₀)) / (R : ℝ)
          = (∑ r : Fin R, baseVal r) / (R : ℝ) + (∑ r : Fin R, lam r * l r) / (R : ℝ)
            + ((∑ r : Fin R, |lam r|) / (R : ℝ)) * Δ₀ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          add_div, add_div, mul_div_right_comm]
      have hneg_eq : coupledNegErr m c lam = ((∑ r : Fin R, |lam r|) / (R : ℝ)) * Δ₀ := by
        unfold coupledNegErr; exact ite_eq_right ht
      linarith
  linarith

/-- **Bounded `O(‖lam‖)` Pointwise Frame Lemma** at radius `maxHostRtt m f`. -/
theorem pointwise_frame_coupled_le [Fintype H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ} {lam : Fin R → ℝ}
    (hR : 0 < R) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hlam : AdmissibleDual c lam)
    {l b : Fin R → ℝ}
    (hl_ge : ∀ r : Fin R, -(Real.exp m.clockTolerance / m.rate) ≤ l r)
    (hb_le : ∀ r : Fin R, |b r| ≤ maxHostRtt m f) :
    let C_eff := excessMult m.clockTolerance u * C_lvl
    let B_lam := coupledShiftBudget m f lam
    let C_var := coupledVarCap m f c u C_lvl lam
    let K_main := (R : ℝ) * (C_eff + B_lam)
    let Q_tilt := (∑ r : Fin R, tiltQuadShift c (lam r)) / (R : ℝ)
    (∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
        (tiltedTarget c m.targetLatency (lam r)) C_eff (l r)) / (R : ℝ)
      + B_lam
      ≤ min ((c.sync : ℝ) * varFin (fun r => l r + b r)) C_var
        + (∑ r : Fin R, frameLevelVal c m.targetLatency K_main (l r)) / (R : ℝ)
        + (B_lam - (∑ r : Fin R, lam r * b r) / (R : ℝ)
            + dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) :=
  pointwise_frame_coupled_le_at m c hR hu1 hC (maxHostRtt_pos m f).le hpos hlam hl_ge hb_le

/-! ### 4E. Tight target-parameterized sample-to-frame level bridge (capped frame RHS) -/

/-- On every played frame `n` of any speaker `r` (local or remote), signed latency satisfies
`-(exp(κ) / m.rate) ≤ t_n - captureAt f n`. -/
theorem playTime_sub_capture_ge_neg_step [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {r : Fin R} {n : ℕ} {t : Time}
    (hpt : (drawWorld m f hex d hd).playTime (σ.plays (drawWorld m f hex d hd) lookahead) r n
      = some t) :
    -(Real.exp m.clockTolerance / m.rate) ≤ t - d.captureAt f n := by
  classical
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead r
  unfold World.playTime Spec.playTime at hpt
  by_cases hc : ∃ k, Covers plays k n
  · rw [dite_eq_left hc] at hpt
    set k := Nat.find hc
    obtain ⟨x, y, hx, hy, hxy, _, hxn, hny⟩ := Nat.find_spec hc
    change (match plays k, plays (k + 1) with
      | some x', some y' =>
          some ((w.speaker r).out k + (↑n - x') / (y' - x')
            * ((w.speaker r).out (k + 1) - (w.speaker r).out k))
      | _, _ => none) = some t at hpt
    rw [hx, hy] at hpt
    simp only [Option.some.injEq] at hpt
    have hout_k : (w.speaker r).out k = d.outAt f r k := rfl
    have hout_k1 : (w.speaker r).out (k + 1) = d.outAt f r (k + 1) := rfl
    have hout_bounds := hd.outAt_succ_sub_bounds r k
    have hp₀ : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
    have hfrac0 : 0 ≤ ((n : ℝ) - x) / (y - x) := div_nonneg (by linarith) (by linarith)
    have ht_ge : d.outAt f r k ≤ t := by
      rw [← hpt, hout_k, hout_k1]
      have : 0 ≤ ((n : ℝ) - x) / (y - x) * (d.outAt f r (k + 1) - d.outAt f r k) :=
        mul_nonneg hfrac0 (by linarith [hout_bounds.1])
      linarith
    have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg n) hny
    have hn_le : n ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0).mpr hny
    have hcap_le : d.captureAt f n ≤ d.captureAt f ⌊y⌋₊ :=
      (hd.deviceTime_strict none _).monotone
        (div_le_div_of_nonneg_right (by exact_mod_cast hn_le) m.rate_pos.le)
    have hcap_lt : d.captureAt f ⌊y⌋₊ < d.outAt f r (k + 1) :=
      captureAt_lt_outAt_any hex hd σ lookahead hframes hy
    linarith [hout_bounds.2]
  · rw [dite_eq_right hc] at hpt; simp at hpt

private theorem abs_min_quad_sub_le_coupled (c : Weights) (target : ℝ) {K : ℝ}
    (_hK : 0 ≤ K) (x y : ℝ) :
    |frameLevelVal c target K y - frameLevelVal c target K x|
      ≤ levelLipBound c K * |y - x| := by
  unfold frameLevelVal
  let ψ : ℝ → ℝ := fun z => (c.latency : ℝ) * max z 0 + (c.tracking : ℝ) * (z - target) ^ 2
  have hcont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hboth : ∀ a b : ℝ, ψ a ≤ K → ψ b ≤ K → |ψ b - ψ a| ≤ levelLipBound c K * |b - a| := by
    intro a b haK hbK
    have hta : (c.tracking : ℝ) * |a - target| ≤ Real.sqrt ((c.tracking : ℝ) * K) := by
      have h1 : (c.tracking : ℝ) * (a - target) ^ 2 ≤ K := by
        have : 0 ≤ (c.latency : ℝ) * max a 0 := mul_nonneg c.latency.coe_nonneg (le_max_right a 0)
        linarith
      have hsq : ((c.tracking : ℝ) * |a - target|) ^ 2 ≤ (c.tracking : ℝ) * K := by
        calc ((c.tracking : ℝ) * |a - target|) ^ 2
            = (c.tracking : ℝ) * ((c.tracking : ℝ) * (a - target) ^ 2) := by
              rw [mul_pow, sq_abs]; ring
          _ ≤ (c.tracking : ℝ) * K := mul_le_mul_of_nonneg_left h1 c.tracking.coe_nonneg
      exact (Real.le_sqrt (mul_nonneg c.tracking.coe_nonneg (abs_nonneg _))
        (mul_nonneg c.tracking.coe_nonneg _hK)).mpr hsq
    have htb : (c.tracking : ℝ) * |b - target| ≤ Real.sqrt ((c.tracking : ℝ) * K) := by
      have h1 : (c.tracking : ℝ) * (b - target) ^ 2 ≤ K := by
        have : 0 ≤ (c.latency : ℝ) * max b 0 := mul_nonneg c.latency.coe_nonneg (le_max_right b 0)
        linarith
      have hsq : ((c.tracking : ℝ) * |b - target|) ^ 2 ≤ (c.tracking : ℝ) * K := by
        calc ((c.tracking : ℝ) * |b - target|) ^ 2
            = (c.tracking : ℝ) * ((c.tracking : ℝ) * (b - target) ^ 2) := by
              rw [mul_pow, sq_abs]; ring
          _ ≤ (c.tracking : ℝ) * K := mul_le_mul_of_nonneg_left h1 c.tracking.coe_nonneg
      exact (Real.le_sqrt (mul_nonneg c.tracking.coe_nonneg (abs_nonneg _))
        (mul_nonneg c.tracking.coe_nonneg _hK)).mpr hsq
    have hdiff : ψ b - ψ a = (c.latency : ℝ) * (max b 0 - max a 0)
        + (c.tracking : ℝ) * ((b - target) + (a - target)) * (b - a) := by dsimp only [ψ]; ring
    rw [hdiff]
    calc |(c.latency : ℝ) * (max b 0 - max a 0)
            + (c.tracking : ℝ) * ((b - target) + (a - target)) * (b - a)|
        ≤ |(c.latency : ℝ) * (max b 0 - max a 0)|
            + |(c.tracking : ℝ) * ((b - target) + (a - target)) * (b - a)| := abs_add_le _ _
      _ = (c.latency : ℝ) * |max b 0 - max a 0|
            + (c.tracking : ℝ) * |(b - target) + (a - target)| * |b - a| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg c.latency.coe_nonneg,
              abs_of_nonneg c.tracking.coe_nonneg]
      _ ≤ (c.latency : ℝ) * |b - a|
            + ((c.tracking : ℝ) * |b - target| + (c.tracking : ℝ) * |a - target|) * |b - a| := by
            refine add_le_add (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs b a 0)
              c.latency.coe_nonneg) (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
            calc (c.tracking : ℝ) * |(b - target) + (a - target)|
                ≤ (c.tracking : ℝ) * (|b - target| + |a - target|) :=
                  mul_le_mul_of_nonneg_left (abs_add_le _ _) c.tracking.coe_nonneg
              _ = _ := by ring
      _ ≤ ((c.latency : ℝ) + 2 * Real.sqrt ((c.tracking : ℝ) * K)) * |b - a| := by
            have : (c.tracking : ℝ) * |b - target| + (c.tracking : ℝ) * |a - target|
                ≤ 2 * Real.sqrt ((c.tracking : ℝ) * K) := by linarith
            nlinarith [abs_nonneg (b - a)]
  have h1dir : ∀ a b : ℝ, ψ a ≤ K → K ≤ ψ b → K - ψ a ≤ levelLipBound c K * |b - a| := by
    intro a b haK hbK
    rcases le_total a b with hab | hba
    · obtain ⟨z, hz, hψz⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨haK, hbK⟩
      have hza : |z - a| ≤ |b - a| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hab)]
        linarith [hz.2]
      calc K - ψ a ≤ |ψ z - ψ a| := by rw [hψz]; exact le_abs_self _
        _ ≤ levelLipBound c K * |z - a| := hboth a z haK hψz.le
        _ ≤ levelLipBound c K * |b - a| :=
            mul_le_mul_of_nonneg_left hza (levelLipBound_nonneg c K)
    · obtain ⟨z, hz, hψz⟩ := intermediate_value_Icc' hba hcont.continuousOn ⟨haK, hbK⟩
      have hza : |z - a| ≤ |b - a| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hba)]
        linarith [hz.1]
      calc K - ψ a ≤ |ψ z - ψ a| := by rw [hψz]; exact le_abs_self _
        _ ≤ levelLipBound c K * |z - a| := hboth a z haK hψz.le
        _ ≤ levelLipBound c K * |b - a| :=
            mul_le_mul_of_nonneg_left hza (levelLipBound_nonneg c K)
  change |min (ψ y) K - min (ψ x) K| ≤ levelLipBound c K * |y - x|
  rcases le_total (ψ x) K with hx | hx <;> rcases le_total (ψ y) K with hy | hy
  · rw [min_eq_left hy, min_eq_left hx]; exact hboth x y hx hy
  · rw [min_eq_right hy, min_eq_left hx, abs_of_nonneg (by linarith)]; exact h1dir x y hx hy
  · rw [min_eq_left hy, min_eq_right hx, abs_of_nonpos (by linarith), neg_sub, abs_sub_comm]
    exact h1dir y x hy hx
  · rw [min_eq_right hy, min_eq_right hx, sub_self, abs_zero]
    exact mul_nonneg (levelLipBound_nonneg c K) (abs_nonneg _)

private theorem sum_Ioc_sub_succ_coupled (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (g (n + 1) - g n) = g (b + 1) - g (a + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    have hdisj : Disjoint (Finset.Ioc a k) {k + 1} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Ioc]; omega
    have hunion : Finset.Ioc a (k + 1) = Finset.Ioc a k ∪ {k + 1} := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton, ih]; ring

/-- Tight per-`GoodStep` frame-cost lower bound for arbitrary `(c, target)` into the CAPPED
frame-level sum `frameLevelVal c target (excessMult κ u * C_lvl)` with `2 * Δ₀` error! -/
private theorem good_step_frame_lower_target [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {u C_lvl : ℝ}
    (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    (hstep : σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    {r : Fin R} (hr : m.host r ≠ m.sender)
    (c : Weights) (target : ℝ) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    {k : ℕ} (hgk : GoodStep (σ.plays (drawWorld m f hex d hd) lookahead r) k) :
    let w := drawWorld m f hex d hd
    let plays := σ.plays w lookahead r
    let κ := m.clockTolerance
    let δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
    let Δ₀ := Real.exp κ / m.rate
    let M := excessMult κ u
    let Lq := levelLipBound c (M * C_lvl)
    let fP := levelF c target C_lvl κ u δ
    let qP := levelQ c target C_lvl κ u δ
    let S := max (d.outAt f r k - d.captureAt f (⌊(lastPlayed plays (k + 1)).getD 0⌋₊ + 1)
        - δ) (-Δ₀)
    ∃ x y : ℝ, plays k = some x ∧ plays (k + 1) = some y
      ∧ maxPlayed plays (k + 1) = x ∧ maxPlayed plays (k + 2) = y
      ∧ 1 - u ≤ y - x ∧ y - x < 2
      ∧ ENNReal.ofReal ((d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1))
          * max (fP S + qP S - Lq * (2 * Δ₀)) 0)
        ≤ ∑ n ∈ Finset.Ioc ⌊maxPlayed plays (k + 1)⌋₊ ⌊maxPlayed plays (k + 2)⌋₊,
            if (w.playTime (σ.plays w lookahead) r n).isSome then
              ENNReal.ofReal (frameLevelVal c target (M * C_lvl)
                ((w.playTime (σ.plays w lookahead) r n).getD 0 - w.source.capture n))
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
            else 0 := by
  classical
  dsimp only
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead r
  set κ := m.clockTolerance
  set δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  set Δ₀ := Real.exp κ / m.rate
  set p₀ := Real.exp (-κ) / m.rate
  set M := excessMult κ u
  set Lq := levelLipBound c (M * C_lvl)
  set fP := levelF c target C_lvl κ u δ
  set qP := levelQ c target C_lvl κ u δ
  let lastPos : ℕ → ℝ := fun j => (lastPlayed plays (j + 1)).getD 0
  let S : ℕ → ℝ := fun j => max (d.outAt f r j - d.captureAt f (⌊lastPos j⌋₊ + 1) - δ) (-Δ₀)
  let Δt : ℕ → ℝ := fun j => d.outAt f r (j + 1) - d.outAt f r j
  have hδ : 0 ≤ δ := mul_nonneg (hd.split_mem m.sender (m.host r)).1.le (f.roundTrip_pos _ _).le
  have hp₀ : 0 < p₀ := div_pos (Real.exp_pos (-κ)) m.rate_pos
  have hM1 : 1 < M := one_lt_excessMult κ hu1
  have hLq : 0 ≤ Lq := levelLipBound_nonneg c _
  have hΔt_bounds : ∀ j, p₀ ≤ Δt j ∧ Δt j ≤ Δ₀ := fun j => hd.outAt_succ_sub_bounds r j
  have hcap_bounds : ∀ n, p₀ ≤ d.captureAt f (n + 1) - d.captureAt f n
      ∧ d.captureAt f (n + 1) - d.captureAt f n ≤ Δ₀ := fun n => hd.captureAt_succ_sub_bounds n
  have hnn : ∀ j x, plays j = some x → 0 ≤ x := fun _ _ h =>
    plays_nonneg_streaming hex hd σ lookahead hframes hr h
  obtain ⟨hk1, hprev, hng⟩ := hgk
  have ⟨x, y, hx, hy, hxy, hyx2, _⟩ := hng
  have hmp1 : maxPlayed plays (k + 1) = x := by
    have heq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have h1 := hprev.maxPlayed_eq (by rwa [heq])
    rwa [heq] at h1
  have hmp2 : maxPlayed plays (k + 2) = y := hng.maxPlayed_eq hy
  have hadv : 1 - u ≤ y - x := by
    have hws := hstep r k x y hx hy hxy hyx2
    linarith [abs_le.mp hws]
  have hx0 : 0 ≤ x := hnn k x hx
  have hy0 : 0 ≤ y := hnn (k + 1) y hy
  have hfl_le : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy.le
  have hSeq : S k = d.outAt f r k - d.captureAt f (⌊x⌋₊ + 1) - δ := by
    have hlt := captureAt_add_split_lt_outAt hex hd σ lookahead hframes hr hx
    have hcs := (hcap_bounds ⌊x⌋₊).2
    have hlp : lastPos k = x := by simp [lastPos, lastPlayed_succ_some hx]
    dsimp only [S]; rw [hlp]; exact max_eq_left (by linarith)
  have hSk_ge : -Δ₀ ≤ S k := le_max_right _ _
  refine ⟨x, y, hx, hy, hmp1, hmp2, hadv, by linarith, ?_⟩
  rw [hmp1, hmp2]
  have hterm : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
      ENNReal.ofReal ((d.captureAt f (n + 1) - d.captureAt f n)
          * max (fP (S k) + qP (S k) - Lq * (2 * Δ₀)) 0)
        ≤ if (w.playTime (σ.plays w lookahead) r n).isSome then
            ENNReal.ofReal (frameLevelVal c target (M * C_lvl)
              ((w.playTime (σ.plays w lookahead) r n).getD 0 - w.source.capture n))
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0 := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hlo : maxPlayed plays (k + 1) < (n : ℝ) := by
      rw [hmp1]; exact (Nat.floor_lt hx0).mp hn.1
    have hhi : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0).mp hn.2
    have hlat := w.latency_of_newGround (σ.plays w lookahead) hng hx hy hlo hhi
    set t_n := (w.speaker r).out k
      + ((n : ℝ) - x) / (y - x) * ((w.speaker r).out (k + 1) - (w.speaker r).out k)
    set l := t_n - w.source.capture n
    have hpt_some : w.playTime (σ.plays w lookahead) r n = some t_n := by
      unfold World.latency at hlat
      cases hpt : w.playTime (σ.plays w lookahead) r n with
      | none => rw [hpt] at hlat; simp at hlat
      | some t' =>
        rw [hpt, Option.map_some, Option.some.injEq] at hlat
        congr 1; linarith
    rw [hpt_some]
    simp only [Option.isSome_some, ite_true, Option.getD_some]
    have hfrac0 : 0 ≤ ((n : ℝ) - x) / (y - x) := div_nonneg (by linarith [hmp1]) (by linarith)
    have hfrac1 : ((n : ℝ) - x) / (y - x) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hout_k : (w.speaker r).out k = d.outAt f r k := rfl
    have hout_k1 : (w.speaker r).out (k + 1) = d.outAt f r (k + 1) := rfl
    have hcap_n : w.source.capture n = d.captureAt f n := rfl
    have hcap_n1 : w.source.capture (n + 1) = d.captureAt f (n + 1) := rfl
    have hΔt_nn : 0 ≤ Δt k := hp₀.le.trans (hΔt_bounds k).1
    have hn_ge1 : ⌊x⌋₊ + 1 ≤ n := hn.1
    have hn_le2 : n ≤ ⌊x⌋₊ + 2 := by
      have : (n : ℝ) < (⌊x⌋₊ : ℝ) + 3 := by
        have := Nat.lt_floor_add_one x; linarith
      have : n < ⌊x⌋₊ + 3 := by exact_mod_cast this
      omega
    -- Tight `|l - (δ + S k)| ≤ Δ₀` and hence `|l - (δ + max (S k) 0)| ≤ 2 * Δ₀`!
    have hcap_diff1 : 0 ≤ d.captureAt f n - d.captureAt f (⌊x⌋₊ + 1)
        ∧ d.captureAt f n - d.captureAt f (⌊x⌋₊ + 1) ≤ Δ₀ := by
      have h1 : d.captureAt f (⌊x⌋₊ + 1) ≤ d.captureAt f n :=
        (hd.deviceTime_strict none _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast hn_ge1) m.rate_pos.le)
      have h2 : d.captureAt f n ≤ d.captureAt f (⌊x⌋₊ + 2) :=
        (hd.deviceTime_strict none _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast hn_le2) m.rate_pos.le)
      have h3 := (hcap_bounds (⌊x⌋₊ + 1)).2
      exact ⟨by linarith, by linarith⟩
    have hl_near_Sk : |l - (δ + S k)| ≤ Δ₀ := by
      have hsub : l - (δ + S k)
          = ((n : ℝ) - x) / (y - x) * Δt k
            - (d.captureAt f n - d.captureAt f (⌊x⌋₊ + 1)) := by
        dsimp only [l, t_n, Δt]; rw [hout_k, hout_k1, hcap_n, hSeq]; ring
      rw [hsub, abs_le]
      have hprod1 : 0 ≤ ((n : ℝ) - x) / (y - x) * Δt k := mul_nonneg hfrac0 hΔt_nn
      have hprod2 : ((n : ℝ) - x) / (y - x) * Δt k ≤ Δ₀ :=
        (mul_le_mul_of_nonneg_right hfrac1 hΔt_nn).trans ((one_mul _).le.trans (hΔt_bounds k).2)
      exact ⟨by linarith [hcap_diff1.2], by linarith [hcap_diff1.1]⟩
    have hl_near_S : |l - (δ + max (S k) 0)| ≤ 2 * Δ₀ := by
      have hmx : |max (S k) 0 - S k| ≤ Δ₀ := by
        rcases le_or_gt (S k) 0 with hle | hgt
        · rw [max_eq_right hle, zero_sub, abs_neg, abs_of_nonpos hle]; linarith
        · rw [max_eq_left hgt.le, sub_self,
              abs_zero]; exact div_nonneg (Real.exp_pos _).le m.rate_pos.le
      calc |l - (δ + max (S k) 0)|
          = |(l - (δ + S k)) - (max (S k) 0 - S k)| := by ring_nf
        _ ≤ |l - (δ + S k)| + |max (S k) 0 - S k| := abs_sub _ _
        _ ≤ Δ₀ + Δ₀ := add_le_add hl_near_Sk hmx
        _ = 2 * Δ₀ := by ring
    have hlip_l : min (levelPenalty c target δ (max (S k) 0)) (M * C_lvl) - Lq * (2 * Δ₀)
        ≤ frameLevelVal c target (M * C_lvl) l := by
      have h1 := abs_min_quad_sub_le_coupled c target
        (K := M * C_lvl) (mul_nonneg (zero_lt_one.trans hM1).le hC) (δ + max (S k) 0) l
      unfold levelPenalty frameLevelVal at h1 ⊢
      rw [max_eq_left (add_nonneg hδ (le_max_right (S k) 0))] at h1
      linarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_left hl_near_S hLq]
    have hfq := levelF_add_levelQ_le (κ := κ) c target hC hu1 hδ hpos (S k)
    have hcap_nn : 0 ≤ d.captureAt f (n + 1) - d.captureAt f n := hp₀.le.trans (hcap_bounds n).1
    rw [hcap_n, hcap_n1, ← ENNReal.ofReal_mul (frameLevelVal_nonneg c target
      (mul_nonneg (zero_lt_one.trans hM1).le hC) _), mul_comm (d.captureAt f (n + 1) - _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hcap_nn)
    refine max_le ?_ (frameLevelVal_nonneg c target (mul_nonneg (zero_lt_one.trans hM1).le hC) _)
    have hfl_eq : frameLevelVal c target (M * C_lvl) (t_n - d.captureAt f n)
        = frameLevelVal c target (M * C_lvl) l := by dsimp only [l]; rw [hcap_n]
    rw [hfl_eq]; linarith
  calc ENNReal.ofReal ((d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1))
          * max (fP (S k) + qP (S k) - Lq * (2 * Δ₀)) 0)
      = ENNReal.ofReal ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (d.captureAt f (n + 1) - d.captureAt f n))
          * max (fP (S k) + qP (S k) - Lq * (2 * Δ₀)) 0) := by
        rw [sum_Ioc_sub_succ_coupled (d.captureAt f) hfl_le]
    _ = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
          ENNReal.ofReal ((d.captureAt f (n + 1) - d.captureAt f n)
            * max (fP (S k) + qP (S k) - Lq * (2 * Δ₀)) 0) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun n _ =>
          mul_nonneg (hp₀.le.trans (hcap_bounds n).1) (le_max_right _ _)]
    _ ≤ _ := Finset.sum_le_sum hterm

/-- **Tight target-parameterized sample-to-frame level bridge (capped frame RHS):**
identical to `sum_buf_level_le_accrued` but for arbitrary `(c, target)`, landing directly inside
the CAPPED frame-level sum `frameLevelVal c target (excessMult κ u * C_lvl)` with the tightened
`tightBridgeRateErr m c C_lvl u`! -/
theorem sum_buf_level_le_accrued_target [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {u C_lvl : ℝ}
    (_hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    (hstep : σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    {r : Fin R} (hr : m.host r ≠ m.sender)
    (c : Weights) (target : ℝ) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    {K : ℕ} {T : Time} (hKT : d.outAt f r K ≤ T) :
    let w := drawWorld m f hex d hd
    let plays := σ.plays w lookahead
    ∑ k ∈ Finset.range K,
        (if (plays r k).isSome then
          ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
            * min (levelPenalty c target
                (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                (bufAtM m f d r k ((plays r k).getD 0)))
              C_lvl)
        else 0)
      ≤ (∑' n, if w.source.capture n < T ∧ (w.playTime plays r n).isSome then
            ENNReal.ofReal (frameLevelVal c target (excessMult m.clockTolerance u * C_lvl)
              ((w.playTime plays r n).getD 0 - w.source.capture n))
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate
            * (missedBefore (plays r) (K + 1) : ℝ))
        + ENNReal.ofReal (tightBridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0)
        + ENNReal.ofReal (bridgeConstTarget m c target C_lvl u) := by
  classical
  dsimp only
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead r
  set κ := m.clockTolerance
  set δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  set Δ₀ := Real.exp κ / m.rate
  set p₀ := Real.exp (-κ) / m.rate
  set M := excessMult κ u
  set Lf := levelFLip c C_lvl
  set Lq := levelLipBound c (M * C_lvl)
  set fP := levelF c target C_lvl κ u δ
  set qP := levelQ c target C_lvl κ u δ
  set gP := levelG c target C_lvl κ u δ
  have hδ : 0 ≤ δ := mul_nonneg (hd.split_mem m.sender (m.host r)).1.le (f.roundTrip_pos _ _).le
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos κ) m.rate_pos
  have hp₀ : 0 < p₀ := div_pos (Real.exp_pos (-κ)) m.rate_pos
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hM1 : 1 < M := one_lt_excessMult κ hu1
  have hLf : 0 ≤ Lf := levelFLip_nonneg c hC
  have hLq : 0 ≤ Lq := levelLipBound_nonneg c _
  have hnn : ∀ k x, plays k = some x → 0 ≤ x := fun _ _ h =>
    plays_nonneg_streaming hex hd σ lookahead hframes hr h
  have hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 →
      x + (1 - u) ≤ y := fun k x y hx hy h1 h2 => by
    have hws := hstep r k x y hx hy h1 h2
    linarith [abs_le.mp hws]
  let lastPos : ℕ → ℝ := fun k => (lastPlayed plays (k + 1)).getD 0
  let S : ℕ → ℝ := fun k => max (d.outAt f r k - d.captureAt f (⌊lastPos k⌋₊ + 1) - δ) (-Δ₀)
  let Δt : ℕ → ℝ := fun k => d.outAt f r (k + 1) - d.outAt f r k
  let rFrac : ℕ → ℝ := fun k => maxPlayed plays (k + 1) - (⌊maxPlayed plays (k + 1)⌋₊ : ℝ)
  have hS_ge : ∀ k, -Δ₀ ≤ S k := fun _ => le_max_right _ _
  have hΔt_bounds : ∀ k, p₀ ≤ Δt k ∧ Δt k ≤ Δ₀ := fun k => hd.outAt_succ_sub_bounds r k
  have hcap_bounds : ∀ n, p₀ ≤ d.captureAt f (n + 1) - d.captureAt f n
      ∧ d.captureAt f (n + 1) - d.captureAt f n ≤ Δ₀ := fun n => hd.captureAt_succ_sub_bounds n
  have hrFrac_bounds : ∀ k, 0 ≤ rFrac k ∧ rFrac k ≤ 1 := fun k => by
    refine ⟨sub_nonneg.mpr (Nat.floor_le (maxPlayed_nonneg plays (k + 1))), ?_⟩
    have := Nat.lt_floor_add_one (maxPlayed plays (k + 1))
    linarith
  have hS_of_some : ∀ k x, lastPlayed plays (k + 1) = some x →
      S k = d.outAt f r k - d.captureAt f (⌊x⌋₊ + 1) - δ := by
    intro k x hl
    obtain ⟨_, hpx⟩ := lastPlayed_some hl
    have hj_le : k + 1 - 1 - trailing plays (k + 1) ≤ k := by omega
    have hout_le : d.outAt f r (k + 1 - 1 - trailing plays (k + 1)) ≤ d.outAt f r k :=
      (hd.deviceTime_strict (some (m.device r)) _).monotone
        (div_le_div_of_nonneg_right (by exact_mod_cast hj_le) m.rate_pos.le)
    have hlt := captureAt_add_split_lt_outAt hex hd σ lookahead hframes hr hpx
    have hcs := (hcap_bounds ⌊x⌋₊).2
    have hlp : lastPos k = x := by simp [lastPos, hl]
    dsimp only [S]; rw [hlp]; exact max_eq_left (by linarith)
  have hS_of_plays : ∀ k x, plays k = some x →
      S k = bufAtM m f d r k x - (d.captureAt f (⌊x⌋₊ + 1) - d.captureAt f ⌊x⌋₊)
        ∧ |bufAtM m f d r k x - S k| ≤ Δ₀ := by
    intro k x hx
    have hSeq := hS_of_some k x (lastPlayed_succ_some hx)
    have hBeq := bufAtM_eq_sub hex hd σ lookahead hframes hr hx
    have hcs := hcap_bounds ⌊x⌋₊
    refine ⟨by linarith, ?_⟩
    rw [show bufAtM m f d r k x - S k = d.captureAt f (⌊x⌋₊ + 1) - d.captureAt f ⌊x⌋₊ by linarith,
      abs_of_nonneg (by linarith [hp₀])]
    exact hcs.2
  let frameCost : ℕ → ℝ≥0∞ := fun n =>
    if (w.playTime (σ.plays w lookahead) r n).isSome then
      ENNReal.ofReal (frameLevelVal c target (M * C_lvl)
        ((w.playTime (σ.plays w lookahead) r n).getD 0 - w.source.capture n))
      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
    else 0
  have hnew_le_tsum : ∑ n ∈ newFrames plays 0 K, frameCost n
      ≤ ∑' n, if w.source.capture n < T ∧ (w.playTime (σ.plays w lookahead) r n).isSome then
          ENNReal.ofReal (frameLevelVal c target (M * C_lvl)
            ((w.playTime (σ.plays w lookahead) r n).getD 0 - w.source.capture n))
          * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0 := by
    have hcap_lt_T : ∀ n ∈ newFrames plays 0 K, w.source.capture n < T := by
      intro n hn
      obtain ⟨k, _, hkK, hng, _, hhi⟩ := exists_of_mem_newFrames 0 K n hn
      have ⟨_, y, _, hy, _, _, _⟩ := hng
      rw [hng.maxPlayed_eq hy] at hhi
      have hy0 : 0 ≤ y := hnn (k + 1) y hy
      have hn_le : n ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0).mpr hhi
      have h1 : d.captureAt f n ≤ d.captureAt f ⌊y⌋₊ :=
        (hd.deviceTime_strict none _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast hn_le) m.rate_pos.le)
      have h2 := captureAt_add_split_lt_outAt hex hd σ lookahead hframes hr hy
      have h3 : d.outAt f r (k + 1) ≤ d.outAt f r K :=
        (hd.deviceTime_strict (some (m.device r)) _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast hkK) m.rate_pos.le)
      change d.captureAt f n < T
      linarith
    calc ∑ n ∈ newFrames plays 0 K, frameCost n
        = ∑ n ∈ newFrames plays 0 K,
            if w.source.capture n < T ∧ (w.playTime (σ.plays w lookahead) r n).isSome then
              ENNReal.ofReal (frameLevelVal c target (M * C_lvl)
                ((w.playTime (σ.plays w lookahead) r n).getD 0 - w.source.capture n))
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          dsimp only [frameCost]
          by_cases hpt : (w.playTime (σ.plays w lookahead) r n).isSome
          · rw [ite_eq_left hpt, ite_eq_left ⟨hcap_lt_T n hn, hpt⟩]
          · rw [ite_eq_right hpt, ite_eq_right fun h => hpt h.2]
      _ ≤ _ := sum_le_tsum _
  have hsum_good_frames : ∀ N : ℕ,
      ∑ k ∈ (Finset.range N).filter (fun k => GoodStep plays k),
          ∑ n ∈ Finset.Ioc ⌊maxPlayed plays (k + 1)⌋₊ ⌊maxPlayed plays (k + 2)⌋₊, frameCost n
        ≤ ∑ n ∈ newFrames plays 0 N, frameCost n := by
    intro N
    induction N with
    | zero => simp [newFrames]
    | succ N ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hg : GoodStep plays N
      · rw [ite_eq_left hg, Finset.sum_insert (by simp),
          newFrames_succ_of ⟨Nat.zero_le N, hg.2.2⟩]
        have hdisj : Disjoint (newFrames plays 0 N)
            (Finset.Ioc ⌊maxPlayed plays (N + 1)⌋₊ ⌊maxPlayed plays (N + 1 + 1)⌋₊) := by
          rw [Finset.disjoint_left]
          intro n h1 h2
          have hle := le_floor_of_mem_newFrames 0 N n h1
          rw [Finset.mem_Ioc] at h2
          omega
        rw [Finset.sum_union hdisj, add_comm]
        exact add_le_add ih le_rfl
      · rw [ite_eq_right hg]
        by_cases hng : NewGround plays N
        · rw [newFrames_succ_of ⟨Nat.zero_le N, hng⟩]
          exact ih.trans (Finset.sum_le_sum_of_subset Finset.subset_union_left)
        · rw [newFrames_succ_of_not fun h => hng h.2]
          exact ih
  have hgood_step : ∀ k, GoodStep plays k →
      ∃ x y : ℝ, plays k = some x ∧ plays (k + 1) = some y
        ∧ maxPlayed plays (k + 1) = x ∧ maxPlayed plays (k + 2) = y
        ∧ 1 - u ≤ y - x ∧ y - x < 2
        ∧ ENNReal.ofReal ((d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1))
            * max (fP (S k) + qP (S k) - Lq * (2 * Δ₀)) 0)
          ≤ ∑ n ∈ Finset.Ioc ⌊maxPlayed plays (k + 1)⌋₊ ⌊maxPlayed plays (k + 2)⌋₊, frameCost n :=
    fun _ hgk => good_step_frame_lower_target hex hd σ lookahead hu1 hC hframes hstep hr c target
      hpos hgk
  set Good := (Finset.range K).filter fun k => GoodStep plays k
  set Bad := (Finset.range K).filter fun k => ¬ GoodStep plays k
  have hG_add_B : ∀ φ : ℕ → ℝ,
      (∑ k ∈ Good, φ k) + (∑ k ∈ Bad, φ k) = ∑ k ∈ Finset.range K, φ k :=
    fun φ => Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun k => GoodStep plays k) φ
  let stepFrameVal : ℕ → ℝ := fun k =>
    if GoodStep plays k then
      (d.captureAt f (⌊maxPlayed plays (k + 2)⌋₊ + 1)
        - d.captureAt f (⌊maxPlayed plays (k + 1)⌋₊ + 1))
        * max (fP (S k) + qP (S k) - Lq * (2 * Δ₀)) 0
    else 0
  have hstepFrame_nn : ∀ k, 0 ≤ stepFrameVal k := fun k => by
    dsimp only [stepFrameVal]
    split_ifs
    · refine mul_nonneg (sub_nonneg.mpr ((hd.deviceTime_strict none _).monotone
        (div_le_div_of_nonneg_right ?_ m.rate_pos.le))) (le_max_right _ _)
      exact_mod_cast Nat.succ_le_succ (Nat.floor_le_floor (maxPlayed_mono plays (Nat.le_succ (k
          + 1))))
    · exact le_rfl
  have hsum_stepFrame_le : ENNReal.ofReal (∑ k ∈ Good, stepFrameVal k)
      ≤ ∑ n ∈ newFrames plays 0 K, frameCost n := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hstepFrame_nn k]
    refine (Finset.sum_le_sum fun k hk => ?_).trans (hsum_good_frames K)
    have hgk : GoodStep plays k := (Finset.mem_filter.mp hk).2
    obtain ⟨x, y, _, _, hmp1, hmp2, _, _, hle⟩ := hgood_step k hgk
    simpa only [stepFrameVal, ite_eq_left hgk, hmp1, hmp2] using hle
  have hΔ_ratio : Δ₀ = Real.exp (2 * κ) * p₀ := by
    dsimp only [Δ₀, p₀]
    rw [show Real.exp (2 * κ) * (Real.exp (-κ) / m.rate)
        = (Real.exp (2 * κ) * Real.exp (-κ)) / m.rate by ring,
      ← Real.exp_add, show 2 * κ + -κ = κ by ring]
  have hp_ratio : p₀ = Real.exp (-(2 * κ)) * Δ₀ := by
    dsimp only [Δ₀, p₀]
    rw [show Real.exp (-(2 * κ)) * (Real.exp κ / m.rate)
        = (Real.exp (-(2 * κ)) * Real.exp κ) / m.rate by ring,
      ← Real.exp_add, show -(2 * κ) + κ = -κ by ring]
  have hgood_pt : ∀ k ∈ Good,
      Δt k * min (levelPenalty c target δ (bufAtM m f d r k ((plays k).getD 0))) C_lvl
        ≤ stepFrameVal k
          + (gP (S (k + 1)) - gP (S k))
          + p₀ * (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k))
          + Δt k * tightBridgeRateErr m c C_lvl u := by
    intro k hk
    have hgk : GoodStep plays k := (Finset.mem_filter.mp hk).2
    obtain ⟨x, y, hx, hy, hmp1, hmp2, hadv, hyx2, _⟩ := hgood_step k hgk
    have hfl_le : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor (by linarith)
    have hfl_le2 : ⌊y⌋₊ ≤ ⌊x⌋₊ + 2 := by
      have h1 : (⌊y⌋₊ : ℝ) < (⌊x⌋₊ : ℝ) + 3 := by
        have := Nat.floor_le (hnn (k + 1) y hy)
        have := Nat.lt_floor_add_one x
        linarith
      have h2 : ⌊y⌋₊ < ⌊x⌋₊ + 3 := by exact_mod_cast h1
      omega
    set Δc := d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1)
    have hΔc_nn : 0 ≤ Δc := sub_nonneg.mpr ((hd.deviceTime_strict none _).monotone
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hfl_le) m.rate_pos.le))
    have hΔc_ub : Δc ≤ 2 * Δ₀ := by
      have h1 : d.captureAt f (⌊y⌋₊ + 1) ≤ d.captureAt f (⌊x⌋₊ + 3) :=
        (hd.deviceTime_strict none _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hfl_le2) m.rate_pos.le)
      linarith [(hcap_bounds (⌊x⌋₊ + 1)).2, (hcap_bounds (⌊x⌋₊ + 2)).2]
    have hΔc_lb : p₀ * ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) ≤ Δc := by
      have hsum := sum_Ioc_sub_succ_coupled (d.captureAt f) hfl_le
      have hlb : ∑ _ ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, p₀
          ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (d.captureAt f (n + 1) - d.captureAt f n) :=
        Finset.sum_le_sum fun n _ => (hcap_bounds n).1
      rw [hsum, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_comm] at hlb
      exact hlb
    have hSk : S k = d.outAt f r k - d.captureAt f (⌊x⌋₊ + 1) - δ :=
      hS_of_some k x (lastPlayed_succ_some hx)
    have hSk1 : S (k + 1) = d.outAt f r (k + 1) - d.captureAt f (⌊y⌋₊ + 1) - δ :=
      hS_of_some (k + 1) y (lastPlayed_succ_some hy)
    have hSdiff : S (k + 1) - S k = Δt k - Δc := by dsimp only [Δt, Δc]; linarith
    have hSdiff_abs : |S (k + 1) - S k| ≤ 2 * Δ₀ := by
      rw [hSdiff, abs_le]
      exact ⟨by linarith [(hΔt_bounds k).1], by linarith [(hΔt_bounds k).2]⟩
    have hB_to_S : min (levelPenalty c target δ (bufAtM m f d r k ((plays k).getD 0))) C_lvl
        ≤ min (levelPenalty c target δ (max (S k) 0)) C_lvl + Lq * Δ₀ := by
      rw [hx, Option.getD_some]
      have h1 := abs_min_quad_sub_le_coupled c target hC
        (δ + max (S k) 0) (δ + bufAtM m f d r k x)
      unfold frameLevelVal at h1
      rw [max_eq_left (add_nonneg hδ (le_max_right (S k) 0)),
        max_eq_left (add_nonneg hδ (bufAtM_nonneg m f d r k x))] at h1
      have hS_near_B : |bufAtM m f d r k x - max (S k) 0| ≤ Δ₀ := by
        have ha := (hS_of_plays k x hx).2
        have hb := abs_max_sub_max_le_abs (bufAtM m f d r k x) (S k) 0
        rw [max_eq_left (bufAtM_nonneg m f d r k x)] at hb
        exact hb.trans ha
      have hsub_eq : |(δ + bufAtM m f d r k x) - (δ + max (S k) 0)|
          = |bufAtM m f d r k x - max (S k) 0| := by ring_nf
      rw [hsub_eq] at h1
      have hLip_le : levelLipBound c C_lvl ≤ Lq := by
        unfold Lq levelLipBound
        have hsq : Real.sqrt ((c.tracking : ℝ) * C_lvl)
            ≤ Real.sqrt ((c.tracking : ℝ) * (M * C_lvl)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) c.tracking.coe_nonneg)
        linarith
      have h2 : levelLipBound c C_lvl * |bufAtM m f d r k x - max (S k) 0| ≤ Lq * Δ₀ :=
        mul_le_mul hLip_le hS_near_B (abs_nonneg _) hLq
      unfold levelPenalty
      linarith [(abs_le.mp h1).2]
    have hsplit :=
      min_levelPenalty_le_levelF_add_scaled_levelQ (κ := κ) c target hC hu1 hδ hpos (S k)
    have hf_step : Δt k * fP (S k)
        ≤ Δc * fP (S k) + (gP (S (k + 1)) - gP (S k))
          + Δt k * (4 * Lf * Real.exp (2 * κ) * Δ₀) := by
      have htay := abs_levelG_sub_linear_le (κ := κ) (u := u) c target hC hδ (S k) (S (k + 1))
      have hsq : (S (k + 1) - S k) ^ 2 ≤ (2 * Δ₀) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hSdiff_abs 2
      have hLf_err : Lf * (2 * Δ₀) ^ 2 ≤ Δt k * (4 * Lf * Real.exp (2 * κ) * Δ₀) := by
        have h1 : Lf * (2 * Δ₀) ^ 2 = p₀ * (4 * Lf * Real.exp (2 * κ) * Δ₀) := by
          rw [hΔ_ratio]; ring
        rw [h1]; exact mul_le_mul_of_nonneg_right (hΔt_bounds k).1 (by positivity)
      have hmul_eq : fP (S k) * (S (k + 1) - S k) = Δt k * fP (S k) - Δc * fP (S k) := by
        rw [hSdiff]; ring
      linarith [(abs_le.mp htay).1, mul_le_mul_of_nonneg_left hsq hLf]
    have hq_step : Δt k * (((1 - u) * Real.exp (-(2 * κ))) * qP (S k))
        ≤ Δc * qP (S k) + p₀ * (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k))
          + Δt k * (2 * Lq * Δ₀) := by
      have hfl_id : ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) = (y - x) + rFrac k - rFrac (k + 1) := by
        rw [Nat.cast_sub hfl_le]; dsimp only [rFrac]; rw [hmp1, hmp2]; ring
      have hΔc_q : p₀ * ((1 - u) + rFrac k - rFrac (k + 1)) ≤ Δc := by
        have h1 : p₀ * ((1 - u) + rFrac k - rFrac (k + 1)) ≤ p₀ * ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := by
          rw [hfl_id]; exact mul_le_mul_of_nonneg_left (by linarith) hp₀.le
        exact h1.trans hΔc_lb
      have hΔt_p0 : Δt k * ((1 - u) * Real.exp (-(2 * κ))) ≤ p₀ * (1 - u) := by
        have h1 : Δt k * ((1 - u) * Real.exp (-(2 * κ))) ≤ Δ₀ * ((1 - u) * Real.exp (-(2 * κ))) :=
          mul_le_mul_of_nonneg_right (hΔt_bounds k).2 (by positivity)
        have h2 : Δ₀ * ((1 - u) * Real.exp (-(2 * κ))) = p₀ * (1 - u) := by rw [hp_ratio]; ring
        linarith
      have hqnn : 0 ≤ qP (S k) := levelQ_nonneg c target C_lvl κ u δ (S k)
      have hq_lip : |qP (S (k + 1)) - qP (S k)| ≤ Lq * (2 * Δ₀) :=
        (abs_levelQ_sub_le (κ := κ) c target hC hu1 hδ (S k) (S (k + 1))).trans
          (mul_le_mul_of_nonneg_left hSdiff_abs hLq)
      have hrq_err : -(p₀ * (rFrac (k + 1) * (qP (S (k + 1)) - qP (S k))))
          ≤ Δt k * (2 * Lq * Δ₀) := by
        have h1 : rFrac (k + 1) * (qP (S k) - qP (S (k + 1))) ≤ 1 * (Lq * (2 * Δ₀)) := by
          have hb := hrFrac_bounds (k + 1)
          have h2 : qP (S k) - qP (S (k + 1)) ≤ Lq * (2 * Δ₀) := by linarith [(abs_le.mp hq_lip).1]
          rcases le_or_gt (qP (S k) - qP (S (k + 1))) 0 with hneg | hpos'
          · exact (mul_nonpos_of_nonneg_of_nonpos hb.1 hneg).trans (by positivity)
          · exact mul_le_mul hb.2 h2 hpos'.le zero_le_one
        have hneg_eq : -(p₀ * (rFrac (k + 1) * (qP (S (k + 1)) - qP (S k))))
            = p₀ * (rFrac (k + 1) * (qP (S k) - qP (S (k + 1)))) := by ring
        rw [hneg_eq]
        calc p₀ * (rFrac (k + 1) * (qP (S k) - qP (S (k + 1))))
            ≤ p₀ * (2 * Lq * Δ₀) := mul_le_mul_of_nonneg_left (by linarith) hp₀.le
          _ ≤ Δt k * (2 * Lq * Δ₀) := mul_le_mul_of_nonneg_right (hΔt_bounds k).1 (by positivity)
      have hmul_q := mul_le_mul_of_nonneg_right hΔc_q hqnn
      have hmul_p := mul_le_mul_of_nonneg_right hΔt_p0 hqnn
      rw [mul_assoc] at hmul_p
      have halg : p₀ * ((1 - u) + rFrac k - rFrac (k + 1)) * qP (S k)
          = p₀ * (1 - u) * qP (S k)
            - p₀ * (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k))
            + p₀ * (rFrac (k + 1) * (qP (S (k + 1)) - qP (S k))) := by ring
      linarith
    have hsf_eq : stepFrameVal k = Δc * max (fP (S k) + qP (S k) - Lq * (2 * Δ₀)) 0 := by
      dsimp only [stepFrameVal, Δc]; rw [ite_eq_left hgk, hmp1, hmp2]
    have hsf_step : Δc * (fP (S k) + qP (S k))
        ≤ stepFrameVal k + Δt k * (4 * Lq * Real.exp (2 * κ) * Δ₀) := by
      rw [hsf_eq]
      have h1 : fP (S k) + qP (S k) - Lq * (2 * Δ₀)
          ≤ max (fP (S k) + qP (S k) - Lq * (2 * Δ₀)) 0 := le_max_left _ _
      have h2 : Δc * (Lq * (2 * Δ₀)) ≤ Δt k * (4 * Lq * Real.exp (2 * κ) * Δ₀) := by
        have ha : Δc * (Lq * (2 * Δ₀)) ≤ (2 * Δ₀) * (Lq * (2 * Δ₀)) :=
          mul_le_mul_of_nonneg_right hΔc_ub (by positivity)
        have hb : (2 * Δ₀) * (Lq * (2 * Δ₀)) = p₀ * (4 * Lq * Real.exp (2 * κ) * Δ₀) := by
          rw [hΔ_ratio]; ring
        have hc : p₀ * (4 * Lq * Real.exp (2 * κ) * Δ₀) ≤ Δt k * (4 * Lq * Real.exp (2 * κ) * Δ₀) :=
          mul_le_mul_of_nonneg_right (hΔt_bounds k).1 (by positivity)
        linarith
      nlinarith
    have hΔt_nn : 0 ≤ Δt k := hp₀.le.trans (hΔt_bounds k).1
    have hstep1 : Δt k * min (levelPenalty c target δ (bufAtM m f d r k ((plays k).getD 0))) C_lvl
        ≤ Δt k * fP (S k) + Δt k * (((1 - u) * Real.exp (-(2 * κ))) * qP (S k))
          + Δt k * (Lq * Δ₀) := by
      have := mul_le_mul_of_nonneg_left (show min (levelPenalty c target δ
            (bufAtM m f d r k ((plays k).getD 0))) C_lvl
          ≤ fP (S k) + ((1 - u) * Real.exp (-(2 * κ))) * qP (S k) + Lq * Δ₀ by linarith) hΔt_nn
      linarith
    have herr_eq : Δt k * (Lq * Δ₀) + Δt k * (4 * Lf * Real.exp (2 * κ) * Δ₀)
          + Δt k * (2 * Lq * Δ₀) + Δt k * (4 * Lq * Real.exp (2 * κ) * Δ₀)
        = Δt k * tightBridgeRateErr m c C_lvl u := by
      unfold tightBridgeRateErr
      change _ = Δt k * (Δ₀ * (4 * Lq * Real.exp (2 * κ) + 4 * Lf * Real.exp (2 * κ) + 3 * Lq))
      ring
    linarith
  have hgP_bad_sum : ∑ k ∈ Good, (gP (S (k + 1)) - gP (S k))
      ≤ 2 * C_lvl * (levelCutoff c target C_lvl κ u + 1 + Δ₀)
        + C_lvl * Δ₀ * (2 * (missedBefore plays (K + 1) : ℝ) + 3 * (Bad.card : ℝ)) := by
    have htele : (∑ k ∈ Good, (gP (S (k + 1)) - gP (S k)))
          + (∑ k ∈ Bad, (gP (S (k + 1)) - gP (S k)))
        = gP (S K) - gP (S 0) := by
      rw [hG_add_B, Finset.sum_range_sub (fun k => gP (S k)) K]
    have hglob : gP (S K) - gP (S 0) ≤ C_lvl * (levelCutoff c target C_lvl κ u + 1 + Δ₀) :=
      levelG_sub_le_global (κ := κ) (u := u) c target hC hδ hΔ₀.le (hS_ge 0) (S K)
    let FirstPlay : Finset ℕ := Bad.filter fun k =>
      lastPlayed plays (k + 1) = none ∧ (plays (k + 1)).isSome
    have hFP_card : FirstPlay.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      rw [Finset.mem_filter] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hab | hba
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ha.2.2
        have h1 : (lastPlayed plays (a + 2)).isSome := by
          rw [show a + 2 = (a + 1) + 1 by omega, lastPlayed_succ_some hy]; rfl
        have h2 := lastPlayed_isSome_of_le (show a + 2 ≤ b + 1 by omega) h1
        rw [hb.2.1] at h2; simp at h2
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb.2.2
        have h1 : (lastPlayed plays (b + 2)).isSome := by
          rw [show b + 2 = (b + 1) + 1 by omega, lastPlayed_succ_some hy]; rfl
        have h2 := lastPlayed_isSome_of_le (show b + 2 ≤ a + 1 by omega) h1
        rw [ha.2.1] at h2; simp at h2
    have hbad_pt : ∀ k ∈ Bad,
        gP (S k) - gP (S (k + 1))
          ≤ (if k ∈ FirstPlay then C_lvl * (levelCutoff c target C_lvl κ u + 1 + Δ₀) else 0)
            + C_lvl * Δ₀ * ((if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0)
              + (missedAt plays (k + 1) : ℝ) + 3) := by
      intro k hk
      have hterm2_nn : 0 ≤ C_lvl * Δ₀
          * ((if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0)
            + (missedAt plays (k + 1) : ℝ) + 3) := by
        have : 0 ≤ (if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0) := by
          split_ifs <;> positivity
        positivity
      have hterm1_nn : 0 ≤ (if k ∈ FirstPlay then
          C_lvl * (levelCutoff c target C_lvl κ u + 1 + Δ₀) else 0) := by
        split_ifs
        · have := levelCutoff_nonneg c target C_lvl κ u; positivity
        · exact le_rfl
      cases hpk1 : plays (k + 1) with
      | none =>
        rw [hpk1] at hterm2_nn
        have hlp_eq : lastPos (k + 1) = lastPos k := by
          dsimp only [lastPos]; rw [lastPlayed_succ_none hpk1]
        have hSle : S k ≤ S (k + 1) := by
          dsimp only [S]; rw [hlp_eq]
          exact max_le_max (by linarith [(hΔt_bounds k).1, hp₀]) le_rfl
        have hdrop := levelG_sub_le (κ := κ) (u := u) c target hC hδ (S k) (S (k + 1))
        rw [max_eq_right (sub_nonpos.mpr hSle), mul_zero] at hdrop
        linarith
      | some y =>
        rw [hpk1] at hterm2_nn
        cases hlk1 : lastPlayed plays (k + 1) with
        | none =>
          have hmem : k ∈ FirstPlay := Finset.mem_filter.mpr ⟨hk, hlk1, by simp [hpk1]⟩
          rw [ite_eq_left hmem]
          have hgl := levelG_sub_le_global (κ := κ) (u := u) c target hC hδ hΔ₀.le
            (hS_ge (k + 1)) (S k)
          linarith
        | some x =>
          have hSk : S k = d.outAt f r k - d.captureAt f (⌊x⌋₊ + 1) - δ := hS_of_some k x hlk1
          have hSk1 : S (k + 1) = d.outAt f r (k + 1) - d.captureAt f (⌊y⌋₊ + 1) - δ :=
            hS_of_some (k + 1) y (lastPlayed_succ_some hpk1)
          have hdrop := levelG_sub_le (κ := κ) (u := u) c target hC hδ (S k) (S (k + 1))
          rcases le_total y x with hyx | hxy
          · have hfl : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hyx
            have hcap : d.captureAt f (⌊y⌋₊ + 1) ≤ d.captureAt f (⌊x⌋₊ + 1) :=
              (hd.deviceTime_strict none _).monotone
                (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hfl) m.rate_pos.le)
            have hSle : S k ≤ S (k + 1) := by rw [hSk, hSk1]; linarith [(hΔt_bounds k).1, hp₀]
            rw [max_eq_right (sub_nonpos.mpr hSle), mul_zero] at hdrop
            linarith
          · have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
            have hmiss_eq := missedAt_of_lastPlayed hpk1 hlk1
            have hyx_bd : y - x ≤ (trailing plays (k + 1) : ℝ)
                + (missedAt plays (k + 1) : ℝ) + 2 := by
              rw [hmiss_eq]; push_cast
              have h1 : ((⌊y - x - 1⌋ - (trailing plays (k + 1) : ℤ) : ℤ) : ℝ)
                  ≤ (((⌊y - x - 1⌋ - (trailing plays (k + 1) : ℤ)).toNat : ℕ) : ℝ) := by
                exact_mod_cast Int.self_le_toNat _
              have h2 : (0 : ℝ) ≤ (⌊1 - (y - x)⌋.toNat : ℝ) := Nat.cast_nonneg _
              have h3 := Int.lt_floor_add_one (y - x - 1)
              push_cast at h1; linarith
            have hy0 : 0 ≤ y := hnn (k + 1) y hpk1
            have hfl_diff : ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ)
                ≤ (trailing plays (k + 1) : ℝ) + (missedAt plays (k + 1) : ℝ) + 3 := by
              rw [Nat.cast_sub hfl]
              linarith [Nat.floor_le hy0, Nat.lt_floor_add_one x]
            have hcap_diff : d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1)
                ≤ Δ₀ * ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := by
              rw [← sum_Ioc_sub_succ_coupled (d.captureAt f) hfl]
              calc ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (d.captureAt f (n + 1) - d.captureAt f n)
                  ≤ ∑ _ ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, Δ₀ :=
                    Finset.sum_le_sum fun n _ => (hcap_bounds n).2
                _ = Δ₀ * ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := by
                    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_comm]
            have hSsub : max (S k - S (k + 1)) 0
                ≤ Δ₀ * ((trailing plays (k + 1) : ℝ) + (missedAt plays (k + 1) : ℝ) + 3) := by
              refine max_le ?_ (by positivity)
              have h1 : S k - S (k + 1) ≤ d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1) := by
                rw [hSk, hSk1]; linarith [(hΔt_bounds k).1, hp₀]
              exact h1.trans (hcap_diff.trans (mul_le_mul_of_nonneg_left hfl_diff hΔ₀.le))
            have hdrop2 : gP (S k) - gP (S (k + 1))
                ≤ C_lvl * Δ₀ * ((trailing plays (k + 1) : ℝ) + (missedAt plays (k + 1) : ℝ) + 3) :=
              hdrop.trans ((mul_le_mul_of_nonneg_left hSsub hC).trans_eq (by ring))
            simp only [Option.isSome_some, ite_true]
            linarith
    have hsum_bad : ∑ k ∈ Bad, (gP (S k) - gP (S (k + 1)))
        ≤ C_lvl * (levelCutoff c target C_lvl κ u + 1 + Δ₀)
          + C_lvl * Δ₀ * (2 * (missedBefore plays (K + 1) : ℝ) + 3 * (Bad.card : ℝ)) := by
      have h1 := Finset.sum_le_sum hbad_pt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul] at h1
      have hFP_sum : ∑ k ∈ Bad,
            (if k ∈ FirstPlay then C_lvl * (levelCutoff c target C_lvl κ u + 1 + Δ₀) else 0)
          ≤ C_lvl * (levelCutoff c target C_lvl κ u + 1 + Δ₀) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hsub : Bad.filter (· ∈ FirstPlay) ⊆ FirstPlay :=
          fun _ hx => (Finset.mem_filter.mp hx).2
        have hc1 : ((Bad.filter (· ∈ FirstPlay)).card : ℝ) ≤ 1 := by
          exact_mod_cast (Finset.card_le_card hsub).trans hFP_card
        have hnn_c : 0 ≤ C_lvl * (levelCutoff c target C_lvl κ u + 1 + Δ₀) := by
          have := levelCutoff_nonneg c target C_lvl κ u; positivity
        exact (mul_le_mul_of_nonneg_right hc1 hnn_c).trans_eq (one_mul _)
      have htr_sum : ∑ k ∈ Bad, (if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0)
          ≤ (missedBefore plays (K + 1) : ℝ) := by
        have hsub : ∑ k ∈ Bad, (if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0)
            ≤ ∑ k ∈ Finset.range K,
                (if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
            split_ifs <;> positivity
        have hshift : (∑ k ∈ Finset.range K,
              if (plays (k + 1)).isSome then trailing plays (k + 1) else 0)
            ≤ ∑ j ∈ Finset.range (K + 1), if (plays j).isSome then trailing plays j else 0 := by
          rw [Finset.sum_range_succ']; exact Nat.le_add_right _ _
        have hnat : (∑ k ∈ Finset.range K,
              if (plays (k + 1)).isSome then trailing plays (k + 1) else 0)
            ≤ missedBefore plays (K + 1) :=
          hshift.trans (Nat.le_trans (Nat.le_add_right _ _) (sum_trailing_at_some_le plays (K + 1)))
        have hcast : (∑ k ∈ Finset.range K,
              (if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0))
            = ((∑ k ∈ Finset.range K,
                if (plays (k + 1)).isSome then trailing plays (k + 1) else 0 : ℕ) : ℝ) := by
          push_cast; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
        rw [hcast] at hsub
        exact hsub.trans (by exact_mod_cast hnat)
      have hmiss_sum : ∑ k ∈ Bad, (missedAt plays (k + 1) : ℝ)
          ≤ (missedBefore plays (K + 1) : ℝ) := by
        have hsub : ∑ k ∈ Bad, (missedAt plays (k + 1) : ℝ)
            ≤ ∑ k ∈ Finset.range K, (missedAt plays (k + 1) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Nat.cast_nonneg _
        have hnat : ∑ k ∈ Finset.range K, missedAt plays (k + 1) ≤ missedBefore plays (K + 1) := by
          have h1 : ∀ N, ∑ j ∈ Finset.range N, missedAt plays j = missedBefore plays N := by
            intro N; induction N with
            | zero => rfl
            | succ N ih => rw [Finset.sum_range_succ, missedBefore_succ, ih]
          rw [← h1 (K + 1), Finset.sum_range_succ']; exact Nat.le_add_right _ _
        exact hsub.trans (by exact_mod_cast hnat)
      have hCΔ : 0 ≤ C_lvl * Δ₀ := mul_nonneg hC hΔ₀.le
      have hmul_le := mul_le_mul_of_nonneg_left
        (show (∑ k ∈ Bad, if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0)
            + (∑ k ∈ Bad, (missedAt plays (k + 1) : ℝ)) + (Bad.card : ℝ) * 3
          ≤ 2 * (missedBefore plays (K + 1) : ℝ) + 3 * (Bad.card : ℝ) by linarith) hCΔ
      linarith
    have hneg : -(∑ k ∈ Bad, (gP (S (k + 1)) - gP (S k)))
        = ∑ k ∈ Bad, (gP (S k) - gP (S (k + 1))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hrq_bad_sum : ∑ k ∈ Good, p₀ * (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k))
      ≤ p₀ * ((M - 1) * C_lvl) * (1 + (Bad.card : ℝ)) := by
    rw [← Finset.mul_sum]
    have htele : (∑ k ∈ Good, (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k)))
          + (∑ k ∈ Bad, (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k)))
        = rFrac K * qP (S K) - rFrac 0 * qP (S 0) := by
      rw [hG_add_B, Finset.sum_range_sub (fun k => rFrac k * qP (S k)) K]
    have hbd : ∀ k, 0 ≤ rFrac k * qP (S k) ∧ rFrac k * qP (S k) ≤ (M - 1) * C_lvl := fun k =>
      ⟨mul_nonneg (hrFrac_bounds k).1 (levelQ_nonneg _ _ _ _ _ _ _),
        (mul_le_mul (hrFrac_bounds k).2 (levelQ_le (κ := κ) c target hC hu1 (S k))
          (levelQ_nonneg _ _ _ _ _ _ _) zero_le_one).trans (by rw [one_mul])⟩
    have hbad_le : ∑ k ∈ Bad, (rFrac k * qP (S k) - rFrac (k + 1) * qP (S (k + 1)))
        ≤ (Bad.card : ℝ) * ((M - 1) * C_lvl) := by
      calc _ ≤ ∑ _ ∈ Bad, ((M - 1) * C_lvl) :=
            Finset.sum_le_sum fun k _ => by linarith [(hbd k).2, (hbd (k + 1)).1]
        _ = (Bad.card : ℝ) * ((M - 1) * C_lvl) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hneg : -(∑ k ∈ Bad, (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k)))
        = ∑ k ∈ Bad, (rFrac k * qP (S k) - rFrac (k + 1) * qP (S (k + 1))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hinner : ∑ k ∈ Good, (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k))
        ≤ ((M - 1) * C_lvl) * (1 + (Bad.card : ℝ)) := by linarith [(hbd K).2, (hbd 0).1]
    exact (mul_le_mul_of_nonneg_left hinner hp₀.le).trans_eq (by ring)
  let lhsReal : ℕ → ℝ := fun k =>
    if (plays k).isSome then
      Δt k * min (levelPenalty c target δ (bufAtM m f d r k ((plays k).getD 0))) C_lvl
    else 0
  have hlhs_nn : ∀ k, 0 ≤ lhsReal k := fun k => by
    dsimp only [lhsReal]
    split_ifs
    · exact mul_nonneg (hp₀.le.trans (hΔt_bounds k).1)
        (le_min (levelPenalty_nonneg c target hδ (bufAtM_nonneg m f d r k _)) hC)
    · exact le_rfl
  have hlhs_eq : ∑ k ∈ Finset.range K,
        (if (plays k).isSome then
          ENNReal.ofReal (Δt k * min (levelPenalty c target δ
            (bufAtM m f d r k ((plays k).getD 0))) C_lvl)
        else 0)
      = ENNReal.ofReal (∑ k ∈ Finset.range K, lhsReal k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hlhs_nn k]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [lhsReal]; split_ifs <;> simp
  have hGood_sum : ∑ k ∈ Good, lhsReal k
      ≤ (∑ k ∈ Good, stepFrameVal k)
        + (∑ k ∈ Good, (gP (S (k + 1)) - gP (S k)))
        + (∑ k ∈ Good, p₀ * (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k)))
        + (∑ k ∈ Good, Δt k * tightBridgeRateErr m c C_lvl u) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hgk : GoodStep plays k := (Finset.mem_filter.mp hk).2
    obtain ⟨x, _, hx, _, _, _, _, _, _⟩ := hgood_step k hgk
    have hsome : (plays k).isSome = true := by simp [hx]
    dsimp only [lhsReal]; rw [ite_eq_left hsome]
    exact hgood_pt k hk
  have hBad_sum : ∑ k ∈ Bad, lhsReal k ≤ (Bad.card : ℝ) * (Δ₀ * C_lvl) := by
    calc _ ≤ ∑ _ ∈ Bad, (Δ₀ * C_lvl) := Finset.sum_le_sum fun k _ => by
          dsimp only [lhsReal]
          split_ifs
          · exact mul_le_mul (hΔt_bounds k).2 (min_le_right _ _)
              (le_min (levelPenalty_nonneg c target hδ (bufAtM_nonneg m f d r k _)) hC) hΔ₀.le
          · exact mul_nonneg hΔ₀.le hC
      _ = (Bad.card : ℝ) * (Δ₀ * C_lvl) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hΔt_sum : ∑ k ∈ Good, Δt k * tightBridgeRateErr m c C_lvl u
      ≤ tightBridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0 := by
    rw [← Finset.sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (tightBridgeRateErr_nonneg m c hC)
    calc ∑ k ∈ Good, Δt k ≤ ∑ k ∈ Finset.range K, Δt k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
            hp₀.le.trans (hΔt_bounds k).1
      _ = d.outAt f r K - d.outAt f r 0 := Finset.sum_range_sub (d.outAt f r) K
      _ ≤ T - d.outAt f r 0 := by linarith
      _ ≤ max (T - d.outAt f r 0) 0 := le_max_left _ _
  have hBad_card := card_not_goodStep_le h1u hnn hslow K
  have hreal_bound : ∑ k ∈ Finset.range K, lhsReal k
      ≤ (∑ k ∈ Good, stepFrameVal k)
        + bridgeMissCoeff κ u * C_lvl / m.rate * (missedBefore plays (K + 1) : ℝ)
        + tightBridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0
        + bridgeConstTarget m c target C_lvl u := by
    rw [← hG_add_B lhsReal]
    have hcoeff_nn : 0 ≤ 4 * C_lvl * Δ₀ + p₀ * ((M - 1) * C_lvl) := by
      have : 0 ≤ (M - 1) * C_lvl := mul_nonneg (by linarith) hC
      positivity
    have hBad_mul := mul_le_mul_of_nonneg_right hBad_card hcoeff_nn
    have hident : (2 * (2 + 1 / (1 - u)) * (missedBefore plays (K + 1) : ℝ))
          * (4 * C_lvl * Δ₀ + p₀ * ((M - 1) * C_lvl))
        + C_lvl * Δ₀ * (2 * (missedBefore plays (K + 1) : ℝ))
        = bridgeMissCoeff κ u * C_lvl / m.rate * (missedBefore plays (K + 1) : ℝ) := by
      unfold bridgeMissCoeff; dsimp only [Δ₀, p₀, M]; ring
    have hconst_id : 2 * C_lvl * (levelCutoff c target C_lvl κ u + 1 + Δ₀)
          + (4 * C_lvl * Δ₀ + 2 * (p₀ * ((M - 1) * C_lvl)))
        = bridgeConstTarget m c target C_lvl u := by
      unfold bridgeConstTarget; dsimp only [Δ₀, p₀, M, κ]; ring
    linarith
  have h1_nn : 0 ≤ ∑ k ∈ Good, stepFrameVal k := Finset.sum_nonneg fun k _ => hstepFrame_nn k
  have h2_nn : 0 ≤ bridgeMissCoeff κ u * C_lvl / m.rate * (missedBefore plays (K + 1) : ℝ) :=
    mul_nonneg (div_nonneg (mul_nonneg (bridgeMissCoeff_nonneg κ hu1) hC) m.rate_pos.le)
      (Nat.cast_nonneg _)
  have h3_nn : 0 ≤ tightBridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0 :=
    mul_nonneg (tightBridgeRateErr_nonneg m c hC) (le_max_right _ _)
  have h4_nn : 0 ≤ bridgeConstTarget m c target C_lvl u :=
    bridgeConstTarget_nonneg m c target hC hu1
  rw [hlhs_eq]
  calc ENNReal.ofReal (∑ k ∈ Finset.range K, lhsReal k)
      ≤ ENNReal.ofReal ((∑ k ∈ Good, stepFrameVal k)
          + bridgeMissCoeff κ u * C_lvl / m.rate * (missedBefore plays (K + 1) : ℝ)
          + tightBridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0
          + bridgeConstTarget m c target C_lvl u) := ENNReal.ofReal_le_ofReal hreal_bound
    _ = ENNReal.ofReal (∑ k ∈ Good, stepFrameVal k)
          + ENNReal.ofReal (bridgeMissCoeff κ u * C_lvl / m.rate * (missedBefore plays (K + 1) : ℝ))
          + ENNReal.ofReal (tightBridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0)
          + ENNReal.ofReal (bridgeConstTarget m c target C_lvl u) := by
        rw [ENNReal.ofReal_add (by linarith) h4_nn,
          ENNReal.ofReal_add (by linarith) h3_nn, ENNReal.ofReal_add h1_nn h2_nn]
    _ ≤ _ := add_le_add (add_le_add (add_le_add
          (hsum_stepFrame_le.trans hnew_le_tsum) le_rfl) le_rfl) le_rfl

/-! ## 5. Coupled floor definitions, weak duality, monotonicity, and strict improvement -/

/-! ### 5A. Causal 1-RTT blind-loss step cost and budget rate -/

theorem minCycleRttOfSplits_pos [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {s : Edge H → ℝ} (hs : ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1) (u v : H) :
    0 < minCycleRttOfSplits m f s u v := by
  unfold minCycleRttOfSplits minPathDelay
  have h1 := fwdDelayOf_splitFromEdge_pos (m := m) (f := f) hs u v
  have h2 := minHopDist_nonneg (fun i j =>
      (fwdDelayOf_splitFromEdge_pos (m := m) (f := f) hs i j).le)
    (Fintype.card H) v u
  linarith

/-- Per-second causal 1-RTT blind-loss penalty at buffer level `B` on speaker `r` and split
vector `s`, active when `m.host r ≠ m.sender` and `B < blindBufThresholdEff`. -/
def blindStepCost [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) (B : ℝ) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let R_cyc := minCycleRttOfSplits m f s m.sender (m.host r)
    let p := f.lossProbability m.sender (m.host r)
    let ρ_lo := m.rate * Real.exp (-m.clockTolerance)
    let A := p ^ k₀ * (1 + (k₀ : ℝ) * (1 - p))
    if B < blindBufThresholdEff m u α_b R_cyc then
      ENNReal.ofReal (w_b * blindEffCoeff m u α_b R_cyc * ρ_lo * A)
    else 0

theorem blindStepCost_antitone [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) :
    Antitone (blindStepCost m f u α_b w_b k₀ r s) := by
  intro B₁ B₂ h12
  unfold blindStepCost
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    dsimp only
    split_ifs with h2 h1
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt h12 h2) h1
    · exact zero_le
    · exact le_rfl

theorem blindStepCost_eq_zero_of_ge [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) {B : ℝ}
    (hB : blindBufThresholdEff m u α_b (minCycleRttOfSplits m f s m.sender (m.host r)) ≤ B) :
    blindStepCost m f u α_b w_b k₀ r s B = 0 := by
  unfold blindStepCost
  by_cases hr : m.host r = m.sender
  · exact ite_eq_left hr
  · rw [ite_eq_right hr]; exact ite_eq_right (not_lt.mpr hB)

theorem blindStepCost_zero_weight [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b : ℝ) (k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) (B : ℝ) :
    blindStepCost m f u α_b 0 k₀ r s B = 0 := by
  unfold blindStepCost
  split_ifs <;> simp

theorem mul_blindStepCost_eq [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b : ℝ) {γ w_b : ℝ} (hγ : 0 ≤ γ) (k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) (B : ℝ) :
    ENNReal.ofReal γ * blindStepCost m f u α_b w_b k₀ r s B
      = blindStepCost m f u α_b (γ * w_b) k₀ r s B := by
  unfold blindStepCost
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr, mul_zero]
  · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
    split_ifs
    · rw [← ENNReal.ofReal_mul hγ]; congr 1; ring
    · rw [mul_zero]

theorem measurable_blindStepCost [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) (B : ℝ) :
    Measurable fun s : Edge H → ℝ => blindStepCost m f u α_b w_b k₀ r s B := by
  unfold blindStepCost
  by_cases hr : m.host r = m.sender
  · simp_rw [ite_eq_left hr]; exact measurable_const
  · simp_rw [ite_eq_right hr]
    have hR : Measurable fun s : Edge H → ℝ => minCycleRttOfSplits m f s m.sender (m.host r) :=
      measurable_minCycleRttOfSplits m f m.sender (m.host r)
    have hthr : Measurable fun s : Edge H → ℝ =>
        blindBufThresholdEff m u α_b (minCycleRttOfSplits m f s m.sender (m.host r)) :=
      (measurable_blindBufThresholdEff m u α_b).comp hR
    have hval : Measurable fun s : Edge H → ℝ =>
        ENNReal.ofReal (w_b * blindEffCoeff m u α_b (minCycleRttOfSplits m f s m.sender (m.host r))
          * (m.rate * Real.exp (-m.clockTolerance))
          * (f.lossProbability m.sender (m.host r) ^ k₀
              * (1 + (k₀ : ℝ) * (1 - f.lossProbability m.sender (m.host r))))) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_const.mul ((measurable_blindEffCoeff m u α_b).comp hR)).mul
          measurable_const).mul measurable_const)
    exact Measurable.ite (measurableSet_lt measurable_const hthr) hval measurable_const

/-- Per-second repetition-budget offset at split vector `s` for speaker `r`. -/
def blindBudgetRateAt [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) : ℝ :=
  if m.host r = m.sender then 0
  else
    let R_cyc := minCycleRttOfSplits m f s m.sender (m.host r)
    let p := f.lossProbability m.sender (m.host r)
    w_b * blindEffCoeff m u α_b R_cyc * (p ^ k₀ * (1 - p)) * (m.frames : ℝ)

theorem blindBudgetRateAt_zero_weight [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b : ℝ) (k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) :
    blindBudgetRateAt m f u α_b 0 k₀ r s = 0 := by
  unfold blindBudgetRateAt; split_ifs <;> simp

theorem measurable_blindBudgetRateAt [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) :
    Measurable fun s : Edge H → ℝ => blindBudgetRateAt m f u α_b w_b k₀ r s := by
  unfold blindBudgetRateAt
  by_cases hr : m.host r = m.sender
  · simp_rw [ite_eq_left hr]; exact measurable_const
  · simp_rw [ite_eq_right hr]
    exact ((measurable_const.mul ((measurable_blindEffCoeff m u α_b).comp
      (measurable_minCycleRttOfSplits m f m.sender (m.host r)))).mul measurable_const).mul
      measurable_const

/-- Split-prior averaged per-second repetition-budget offset for speaker `r`. -/
def blindBudgetRate [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (blindBudgetRateAt m f u α_b w_b k₀ r s) ∂(splitPrior m)

theorem blindBudgetRate_zero_weight [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b : ℝ) (k₀ : ℕ) (r : Fin R) :
    blindBudgetRate m f u α_b 0 k₀ r = 0 := by
  unfold blindBudgetRate
  simp [blindBudgetRateAt_zero_weight]

/-! ### 5B. Tilted primal infimum values with causal 1-RTT blind loss -/

/-- Discrete tilted primal infimum values at split vector `s` (combining tilted level cost,
causal 1-RTT blind-loss step cost, and discrete disturbance curves). -/
def tiltedV1Disc [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) : ℝ≥0∞ :=
  let δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c_r target_r δ B) C_lvl)
      + blindStepCost m f u α_b w_b k₀ r s B
      + hostCurveDisc m f wM wD u C_cap ℓ M r B)

def tiltedV2Disc [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) : ℝ≥0∞ :=
  let δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c_r target_r δ B) C_lvl)
      + blindStepCost m f u α_b w_b k₀ r s B
      + hostCurveDisc m f wM wD u C_cap ℓ M r B
      + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B)

def tiltedV3Disc [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) : ℝ≥0∞ :=
  let δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c_r target_r δ B) C_lvl)
      + blindStepCost m f u α_b w_b k₀ r s B
      + hostCurveDisc m f wM wD u C_cap ℓ M r B
      + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B
      + jitterCurveDisc m f wM wD u C_cap ℓ M r B)

/-- Continuous-time tilted primal infimum values at split vector `s`. -/
def tiltedV1Cont [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_lvl α_b w_b : ℝ) (k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) : ℝ≥0∞ :=
  let δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c_r target_r δ B) C_lvl)
      + blindStepCost m f u α_b w_b k₀ r s B
      + hostDisturbanceRaw m f wM wD u r B)

def tiltedV2Cont [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_lvl α_b w_b : ℝ) (k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) : ℝ≥0∞ :=
  let δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c_r target_r δ B) C_lvl)
      + blindStepCost m f u α_b w_b k₀ r s B
      + hostDisturbanceRaw m f wM wD u r B
      + linkSlowDisturbanceRaw m f wM wD u r B)

def tiltedV3Cont [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_lvl α_b w_b : ℝ) (k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) : ℝ≥0∞ :=
  let δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c_r target_r δ B) C_lvl)
      + blindStepCost m f u α_b w_b k₀ r s B
      + hostDisturbanceRaw m f wM wD u r B
      + linkSlowDisturbanceRaw m f wM wD u r B
      + jitterDisturbanceRaw m f wM wD u r B)

/-- Uncapped continuous-time tilted primal infimum values at split vector `s`. -/
def tiltedV1Uncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u α_b w_b : ℝ) (k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) : ℝ≥0∞ :=
  let δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (levelPenalty c_r target_r δ B)
      + blindStepCost m f u α_b w_b k₀ r s B
      + hostDisturbanceRaw m f wM wD u r B)

def tiltedV2Uncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u α_b w_b : ℝ) (k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) : ℝ≥0∞ :=
  let δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (levelPenalty c_r target_r δ B)
      + blindStepCost m f u α_b w_b k₀ r s B
      + hostDisturbanceRaw m f wM wD u r B
      + linkSlowDisturbanceRaw m f wM wD u r B)

def tiltedV3Uncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u α_b w_b : ℝ) (k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) : ℝ≥0∞ :=
  let δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (levelPenalty c_r target_r δ B)
      + blindStepCost m f u α_b w_b k₀ r s B
      + hostDisturbanceRaw m f wM wD u r B
      + linkSlowDisturbanceRaw m f wM wD u r B
      + jitterDisturbanceRaw m f wM wD u r B)

theorem tiltedV1Disc_le_tiltedV2Disc [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) :
    tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
      ≤ tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s :=
  le_iInf fun B => le_iInf fun hB => (iInf₂_le B hB).trans le_self_add

theorem tiltedV2Disc_le_tiltedV3Disc [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) :
    tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
      ≤ tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s :=
  le_iInf fun B => le_iInf fun hB => (iInf₂_le B hB).trans le_self_add

theorem tiltedV1Cont_le_tiltedV2Cont [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_lvl α_b w_b : ℝ) (k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) :
    tiltedV1Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
      ≤ tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s :=
  le_iInf fun B => le_iInf fun hB => (iInf₂_le B hB).trans le_self_add

theorem tiltedV2Cont_le_tiltedV3Cont [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_lvl α_b w_b : ℝ) (k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) :
    tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
      ≤ tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s :=
  le_iInf fun B => le_iInf fun hB => (iInf₂_le B hB).trans le_self_add

private theorem hostDisturbanceRaw_antitone [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1) (r : Fin R) :
    Antitone (hostDisturbanceRaw m f wM wD u r) := by
  intro B₁ B₂ h12
  unfold hostDisturbanceRaw
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
    exact mul_le_mul_right (lintegral_mono fun L =>
      expTruncate_mono_fn _ (fun t => eventStall_antitone_B m hwM hwD hu1 _ t h12) L) _

private theorem linkSlowDisturbanceRaw_antitone [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1) (r : Fin R) :
    Antitone (linkSlowDisturbanceRaw m f wM wD u r) := by
  intro B₁ B₂ h12
  unfold linkSlowDisturbanceRaw
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
    exact add_le_add
      (mul_le_mul_right (lintegral_mono fun L =>
        expTruncate_mono_fn _ (fun t => eventStall_antitone_B m hwM hwD hu1 _ t h12) L) _)
      (mul_le_mul_right (lintegral_mono fun L =>
        expTruncate_mono_fn _ (fun t => eventStall_antitone_B m hwM hwD hu1 _ t h12) L) _)

private theorem jitterDisturbanceRaw_antitone [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1) (r : Fin R) :
    Antitone (jitterDisturbanceRaw m f wM wD u r) := by
  intro B₁ B₂ h12
  unfold jitterDisturbanceRaw
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
    exact mul_le_mul_right (lintegral_mono fun L =>
      expTruncate_mono_fn _ (fun t => eventStall_antitone_B m hwM hwD hu1 _ t h12) L) _

theorem tiltedV3Disc_le_cap [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_cap C_lvl ℓ α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (_hC : 0 ≤ C_lvl) (hℓ : 0 ≤ ℓ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (M k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) :
    tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
      ≤ ENNReal.ofReal C_lvl := by
  have hv0 : v3Disc m f c_r wM wD u C_cap 0 ℓ M r 0 ≤ ENNReal.ofReal 0 :=
    v3Disc_le_cap m f c_r le_rfl hℓ hu0 hu1 M r 0
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hv0
  set B_thr := blindBufThresholdEff m u α_b (minCycleRttOfSplits m f s m.sender (m.host r))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hlt : v3Disc m f c_r wM wD u C_cap 0 ℓ M r 0 < (ε : ℝ≥0∞) := by
    rw [hv0]; exact ENNReal.coe_pos.mpr hε
  obtain ⟨B, hB⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hB0, hB_lt⟩ := iInf_lt_iff.mp hB
  set B' := max B (max B_thr 0)
  have hB'0 : 0 ≤ B' := (le_max_right _ _).trans (le_max_right _ _)
  have hBB' : B ≤ B' := le_max_left _ _
  have hB'thr : B_thr ≤ B' := (le_max_left _ _).trans (le_max_right _ _)
  have hbl0 : blindStepCost m f u α_b w_b k₀ r s B' = 0 :=
    blindStepCost_eq_zero_of_ge m f u α_b w_b k₀ r s hB'thr
  have hdist_le : hostCurveDisc m f wM wD u C_cap ℓ M r B'
        + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B'
        + jitterCurveDisc m f wM wD u C_cap ℓ M r B' ≤ (ε : ℝ≥0∞) := by
    calc _ ≤ hostCurveDisc m f wM wD u C_cap ℓ M r B
              + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B
              + jitterCurveDisc m f wM wD u C_cap ℓ M r B :=
            add_le_add (add_le_add
              (hostCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r hBB')
              (linkSlowCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r hBB'))
              (jitterCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r hBB')
      _ ≤ ENNReal.ofReal (min (levelPenalty c_r m.targetLatency 0 B) 0)
            + hostCurveDisc m f wM wD u C_cap ℓ M r B
            + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B
            + jitterCurveDisc m f wM wD u C_cap ℓ M r B := by
          simp only [add_assoc]; exact le_add_self
      _ ≤ (ε : ℝ≥0∞) := hB_lt.le
  refine (iInf₂_le B' hB'0).trans ?_
  rw [hbl0, add_zero, add_assoc, add_assoc]
  exact add_le_add (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      (by simpa only [add_assoc] using hdist_le)

theorem tiltedV3Cont_le_cap [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_lvl α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) :
    tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s ≤ ENNReal.ofReal C_lvl := by
  have hv0 : v3Cont m f c_r wM wD u 0 r 0 ≤ ENNReal.ofReal 0 :=
    v3Cont_le_cap m f c_r hwM hwD hu0 hu1 r 0
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hv0
  set B_thr := blindBufThresholdEff m u α_b (minCycleRttOfSplits m f s m.sender (m.host r))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hlt : v3Cont m f c_r wM wD u 0 r 0 < (ε : ℝ≥0∞) := by
    rw [hv0]; exact ENNReal.coe_pos.mpr hε
  obtain ⟨B, hB⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hB0, hB_lt⟩ := iInf_lt_iff.mp hB
  set B' := max B (max B_thr 0)
  have hB'0 : 0 ≤ B' := (le_max_right _ _).trans (le_max_right _ _)
  have hBB' : B ≤ B' := le_max_left _ _
  have hB'thr : B_thr ≤ B' := (le_max_left _ _).trans (le_max_right _ _)
  have hbl0 : blindStepCost m f u α_b w_b k₀ r s B' = 0 :=
    blindStepCost_eq_zero_of_ge m f u α_b w_b k₀ r s hB'thr
  have hdist_le : hostDisturbanceRaw m f wM wD u r B'
        + linkSlowDisturbanceRaw m f wM wD u r B'
        + jitterDisturbanceRaw m f wM wD u r B' ≤ (ε : ℝ≥0∞) := by
    calc _ ≤ hostDisturbanceRaw m f wM wD u r B
              + linkSlowDisturbanceRaw m f wM wD u r B
              + jitterDisturbanceRaw m f wM wD u r B :=
            add_le_add (add_le_add
              (hostDisturbanceRaw_antitone m f hwM hwD hu1 r hBB')
              (linkSlowDisturbanceRaw_antitone m f hwM hwD hu1 r hBB'))
              (jitterDisturbanceRaw_antitone m f hwM hwD hu1 r hBB')
      _ ≤ ENNReal.ofReal (min (levelPenalty c_r m.targetLatency 0 B) 0)
            + hostDisturbanceRaw m f wM wD u r B
            + linkSlowDisturbanceRaw m f wM wD u r B
            + jitterDisturbanceRaw m f wM wD u r B := by
          simp only [add_assoc]; exact le_add_self
      _ ≤ (ε : ℝ≥0∞) := hB_lt.le
  refine (iInf₂_le B' hB'0).trans ?_
  rw [hbl0, add_zero, add_assoc, add_assoc]
  exact add_le_add (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      (by simpa only [add_assoc] using hdist_le)

private theorem measurable_tiltedInf_helper [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c_r : Weights) (target_r C_lvl : ℝ) (r : Fin R)
    {φ : (Edge H → ℝ) → ℝ → ℝ≥0∞}
    (hφ_a : ∀ s, Antitone (φ s))
    (hφ_m : ∀ B : ℝ, 0 ≤ B → Measurable fun s : Edge H → ℝ => φ s B) :
    Measurable fun s : Edge H → ℝ =>
      ⨅ B ∈ Set.Ici (0 : ℝ),
        (ENNReal.ofReal (min (levelPenalty c_r target_r
            (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl)
          + φ s B) := by
  refine measurable_iInf_Ici_cont_antitone
    (g := fun s B => ENNReal.ofReal (min (levelPenalty c_r target_r
      (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl))
    (φ := φ) (fun s => ?_) hφ_a (fun B _ => ?_) hφ_m
  · unfold levelPenalty; exact ENNReal.continuous_ofReal.comp (by fun_prop)
  · unfold levelPenalty
    have hδ : Measurable fun s : Edge H → ℝ =>
        splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
      (measurable_splitFromEdge m.sender (m.host r)).mul measurable_const
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.mul (hδ.add measurable_const)).add
        (measurable_const.mul (((hδ.add measurable_const).sub measurable_const).pow_const 2))).min
        measurable_const)

theorem measurable_tiltedV1Disc [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ) (r : Fin R) :
    Measurable (tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r) := by
  have heq : tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
      = fun s => ⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c_r target_r
              (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl)
            + (blindStepCost m f u α_b w_b k₀ r s B
              + hostCurveDisc m f wM wD u C_cap ℓ M r B)) := by
    funext s; unfold tiltedV1Disc; refine iInf_congr fun B => iInf_congr fun _ => add_assoc _ _ _
  rw [heq]
  exact measurable_tiltedInf_helper m f c_r target_r C_lvl r
    (fun s B₁ B₂ h => add_le_add (blindStepCost_antitone m f u α_b w_b k₀ r s h)
      (hostCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r h))
    (fun B _ => (measurable_blindStepCost m f u α_b w_b k₀ r B).add measurable_const)

theorem measurable_tiltedV2Disc [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ) (r : Fin R) :
    Measurable (tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r) := by
  have heq : tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
      = fun s => ⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c_r target_r
              (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl)
            + (blindStepCost m f u α_b w_b k₀ r s B
              + hostCurveDisc m f wM wD u C_cap ℓ M r B
              + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B)) := by
    funext s; unfold tiltedV2Disc; refine iInf_congr fun B => iInf_congr fun _ => by ac_rfl
  rw [heq]
  exact measurable_tiltedInf_helper m f c_r target_r C_lvl r
    (fun s B₁ B₂ h => add_le_add (add_le_add (blindStepCost_antitone m f u α_b w_b k₀ r s h)
      (hostCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r h))
      (linkSlowCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r h))
    (fun B _ => ((measurable_blindStepCost m f u α_b w_b k₀ r B).add measurable_const).add
      measurable_const)

theorem measurable_tiltedV3Disc [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ) (r : Fin R) :
    Measurable (tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r) := by
  have heq : tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
      = fun s => ⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c_r target_r
              (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl)
            + (blindStepCost m f u α_b w_b k₀ r s B
              + hostCurveDisc m f wM wD u C_cap ℓ M r B
              + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B
              + jitterCurveDisc m f wM wD u C_cap ℓ M r B)) := by
    funext s; unfold tiltedV3Disc; refine iInf_congr fun B => iInf_congr fun _ => by ac_rfl
  rw [heq]
  exact measurable_tiltedInf_helper m f c_r target_r C_lvl r
    (fun s B₁ B₂ h => add_le_add (add_le_add (add_le_add
      (blindStepCost_antitone m f u α_b w_b k₀ r s h)
      (hostCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r h))
      (linkSlowCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r h))
      (jitterCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r h))
    (fun B _ => (((measurable_blindStepCost m f u α_b w_b k₀ r B).add measurable_const).add
      measurable_const).add measurable_const)

theorem measurable_tiltedV1Cont [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_lvl α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) :
    Measurable (tiltedV1Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r) := by
  have heq : tiltedV1Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r
      = fun s => ⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c_r target_r
              (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl)
            + (blindStepCost m f u α_b w_b k₀ r s B
              + hostDisturbanceRaw m f wM wD u r B)) := by
    funext s; unfold tiltedV1Cont; refine iInf_congr fun B => iInf_congr fun _ => add_assoc _ _ _
  rw [heq]
  exact measurable_tiltedInf_helper m f c_r target_r C_lvl r
    (fun s B₁ B₂ h => add_le_add (blindStepCost_antitone m f u α_b w_b k₀ r s h)
      (hostDisturbanceRaw_antitone m f hwM hwD hu1 r h))
    (fun B _ => (measurable_blindStepCost m f u α_b w_b k₀ r B).add measurable_const)

theorem measurable_tiltedV2Cont [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_lvl α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) :
    Measurable (tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r) := by
  have heq : tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r
      = fun s => ⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c_r target_r
              (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl)
            + (blindStepCost m f u α_b w_b k₀ r s B
              + hostDisturbanceRaw m f wM wD u r B
              + linkSlowDisturbanceRaw m f wM wD u r B)) := by
    funext s; unfold tiltedV2Cont; refine iInf_congr fun B => iInf_congr fun _ => by ac_rfl
  rw [heq]
  exact measurable_tiltedInf_helper m f c_r target_r C_lvl r
    (fun s B₁ B₂ h => add_le_add (add_le_add (blindStepCost_antitone m f u α_b w_b k₀ r s h)
      (hostDisturbanceRaw_antitone m f hwM hwD hu1 r h))
      (linkSlowDisturbanceRaw_antitone m f hwM hwD hu1 r h))
    (fun B _ => ((measurable_blindStepCost m f u α_b w_b k₀ r B).add measurable_const).add
      measurable_const)

theorem measurable_tiltedV3Cont [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_lvl α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) :
    Measurable (tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r) := by
  have heq : tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r
      = fun s => ⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c_r target_r
              (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl)
            + (blindStepCost m f u α_b w_b k₀ r s B
              + hostDisturbanceRaw m f wM wD u r B
              + linkSlowDisturbanceRaw m f wM wD u r B
              + jitterDisturbanceRaw m f wM wD u r B)) := by
    funext s; unfold tiltedV3Cont; refine iInf_congr fun B => iInf_congr fun _ => by ac_rfl
  rw [heq]
  exact measurable_tiltedInf_helper m f c_r target_r C_lvl r
    (fun s B₁ B₂ h => add_le_add (add_le_add (add_le_add
      (blindStepCost_antitone m f u α_b w_b k₀ r s h)
      (hostDisturbanceRaw_antitone m f hwM hwD hu1 r h))
      (linkSlowDisturbanceRaw_antitone m f hwM hwD hu1 r h))
      (jitterDisturbanceRaw_antitone m f hwM hwD hu1 r h))
    (fun B _ => (((measurable_blindStepCost m f u α_b w_b k₀ r B).add measurable_const).add
      measurable_const).add measurable_const)

private theorem capped_level_props_coupled (c : Weights) (target : ℝ) {C_lvl δ : ℝ}
    (hC : 0 ≤ C_lvl) (hδ : 0 ≤ δ) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) :
    ∃ B_M ≥ 0,
      (∀ B ≥ B_M, ENNReal.ofReal (min (levelPenalty c target δ B) C_lvl) = ENNReal.ofReal C_lvl)
      ∧ (∀ B₁ B₂ : ℝ, 0 ≤ B₁ → B₁ ≤ B₂ →
          ENNReal.ofReal (min (levelPenalty c target δ B₂) C_lvl)
            ≤ ENNReal.ofReal (min (levelPenalty c target δ B₁) C_lvl)
              + ENNReal.ofReal (levelLipBound c C_lvl * (B₂ - B₁))) := by
  refine ⟨levelCutoff c target C_lvl 0 0, levelCutoff_nonneg c target C_lvl 0 0, ?_, ?_⟩
  · intro B hB
    have h1 := le_levelPenalty_of_ge_cutoff c target hC zero_lt_one hδ hpos hB
    have hM : 1 < excessMult 0 0 := one_lt_excessMult 0 zero_lt_one
    rw [min_eq_right (by nlinarith)]
  · intro B₁ B₂ hB₁ h12
    have hB₂ : 0 ≤ B₂ := hB₁.trans h12
    have hlip := abs_min_quad_sub_le_coupled c target hC (δ + B₁) (δ + B₂)
    unfold frameLevelVal at hlip
    rw [max_eq_left (add_nonneg hδ hB₂), max_eq_left (add_nonneg hδ hB₁),
      show (δ + B₂) - (δ + B₁) = B₂ - B₁ by ring, abs_of_nonneg (sub_nonneg.mpr h12)] at hlip
    rw [← ENNReal.ofReal_add (le_min (levelPenalty_nonneg c target hδ hB₁) hC)
      (mul_nonneg (levelLipBound_nonneg c C_lvl) (sub_nonneg.mpr h12))]
    unfold levelPenalty
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hlip).2])

theorem liminf_tiltedV1Disc_ge [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_lvl α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c_r.latency : ℝ) ∨ 0 < (c_r.tracking : ℝ))
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) (k₀ : ℕ) (r : Fin R) {s : Edge H → ℝ}
    (hs0 : 0 ≤ splitFromEdge s m.sender (m.host r)) :
    tiltedV1Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
      ≤ liminf (fun n => tiltedV1Disc m f c_r target_r wM wD u (C n) C_lvl (ℓ n) α_b w_b
          (M n) k₀ r s) atTop := by
  have hδ : 0 ≤ splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
    mul_nonneg hs0 (f.roundTrip_pos _ _).le
  obtain ⟨B_M, hBM, htail, hlip⟩ := capped_level_props_coupled c_r target_r hC hδ hpos
  have hlim := liminf_inf_antitone_ge
    (φ := fun B => blindStepCost m f u α_b w_b k₀ r s B + hostDisturbanceRaw m f wM wD u r B)
    (φn := fun n B => blindStepCost m f u α_b w_b k₀ r s B
      + hostCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B)
    hC hBM (levelLipBound_nonneg c_r C_lvl) htail hlip
    (by
      have heq : (⨅ B ∈ Set.Ici (0 : ℝ),
            (ENNReal.ofReal (min (levelPenalty c_r target_r
                (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl)
              + (blindStepCost m f u α_b w_b k₀ r s B + hostDisturbanceRaw m f wM wD u r B)))
          = tiltedV1Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s := by
        unfold tiltedV1Cont; congr 1; funext B; congr 1; funext _; rw [add_assoc]
      rw [heq]
      exact (tiltedV1Cont_le_tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s).trans
        ((tiltedV2Cont_le_tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s).trans
          (tiltedV3Cont_le_cap m f c_r target_r hwM hwD hu0 hu1 k₀ r s)))
    (fun n B₁ B₂ hB => add_le_add (blindStepCost_antitone m f u α_b w_b k₀ r s hB)
      (hostCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r hB))
    (fun B _ => tendsto_const_nhds.add
      (tendsto_hostCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B))
  simpa only [tiltedV1Cont, tiltedV1Disc, add_assoc] using hlim

theorem liminf_tiltedV2Disc_ge [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_lvl α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c_r.latency : ℝ) ∨ 0 < (c_r.tracking : ℝ))
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) (k₀ : ℕ) (r : Fin R) {s : Edge H → ℝ}
    (hs0 : 0 ≤ splitFromEdge s m.sender (m.host r)) :
    tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
      ≤ liminf (fun n => tiltedV2Disc m f c_r target_r wM wD u (C n) C_lvl (ℓ n) α_b w_b
          (M n) k₀ r s) atTop := by
  have hδ : 0 ≤ splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
    mul_nonneg hs0 (f.roundTrip_pos _ _).le
  obtain ⟨B_M, hBM, htail, hlip⟩ := capped_level_props_coupled c_r target_r hC hδ hpos
  have hlim := liminf_inf_antitone_ge
    (φ := fun B => blindStepCost m f u α_b w_b k₀ r s B
      + hostDisturbanceRaw m f wM wD u r B + linkSlowDisturbanceRaw m f wM wD u r B)
    (φn := fun n B => blindStepCost m f u α_b w_b k₀ r s B
      + hostCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B
      + linkSlowCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B)
    hC hBM (levelLipBound_nonneg c_r C_lvl) htail hlip
    (by
      have heq : (⨅ B ∈ Set.Ici (0 : ℝ),
            (ENNReal.ofReal (min (levelPenalty c_r target_r
                (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl)
              + (blindStepCost m f u α_b w_b k₀ r s B
                + hostDisturbanceRaw m f wM wD u r B + linkSlowDisturbanceRaw m f wM wD u r B)))
          = tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s := by
        unfold tiltedV2Cont; congr 1; funext B; congr 1; funext _; ac_rfl
      rw [heq]
      exact (tiltedV2Cont_le_tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s).trans
        (tiltedV3Cont_le_cap m f c_r target_r hwM hwD hu0 hu1 k₀ r s))
    (fun n B₁ B₂ hB => add_le_add (add_le_add (blindStepCost_antitone m f u α_b w_b k₀ r s hB)
      (hostCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r hB))
      (linkSlowCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r hB))
    (fun B _ => (tendsto_const_nhds.add
      (tendsto_hostCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B)).add
      (tendsto_linkSlowCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B))
  simpa only [tiltedV2Cont, tiltedV2Disc, add_assoc] using hlim

theorem liminf_tiltedV3Disc_ge [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_lvl α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c_r.latency : ℝ) ∨ 0 < (c_r.tracking : ℝ))
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) (k₀ : ℕ) (r : Fin R) {s : Edge H → ℝ}
    (hs0 : 0 ≤ splitFromEdge s m.sender (m.host r)) :
    tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
      ≤ liminf (fun n => tiltedV3Disc m f c_r target_r wM wD u (C n) C_lvl (ℓ n) α_b w_b
          (M n) k₀ r s) atTop := by
  have hδ : 0 ≤ splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
    mul_nonneg hs0 (f.roundTrip_pos _ _).le
  obtain ⟨B_M, hBM, htail, hlip⟩ := capped_level_props_coupled c_r target_r hC hδ hpos
  have hlim := liminf_inf_antitone_ge
    (φ := fun B => blindStepCost m f u α_b w_b k₀ r s B
      + hostDisturbanceRaw m f wM wD u r B
      + linkSlowDisturbanceRaw m f wM wD u r B
      + jitterDisturbanceRaw m f wM wD u r B)
    (φn := fun n B => blindStepCost m f u α_b w_b k₀ r s B
      + hostCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B
      + linkSlowCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B
      + jitterCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B)
    hC hBM (levelLipBound_nonneg c_r C_lvl) htail hlip
    (by
      have heq : (⨅ B ∈ Set.Ici (0 : ℝ),
            (ENNReal.ofReal (min (levelPenalty c_r target_r
                (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl)
              + (blindStepCost m f u α_b w_b k₀ r s B
                + hostDisturbanceRaw m f wM wD u r B
                + linkSlowDisturbanceRaw m f wM wD u r B
                + jitterDisturbanceRaw m f wM wD u r B)))
          = tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s := by
        unfold tiltedV3Cont; congr 1; funext B; congr 1; funext _; ac_rfl
      rw [heq]
      exact tiltedV3Cont_le_cap m f c_r target_r hwM hwD hu0 hu1 k₀ r s)
    (fun n B₁ B₂ hB => add_le_add (add_le_add (add_le_add
      (blindStepCost_antitone m f u α_b w_b k₀ r s hB)
      (hostCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r hB))
      (linkSlowCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r hB))
      (jitterCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r hB))
    (fun B _ => ((tendsto_const_nhds.add
      (tendsto_hostCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B)).add
      (tendsto_linkSlowCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B)).add
      (tendsto_jitterCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B))
  simpa only [tiltedV3Cont, tiltedV3Disc, add_assoc] using hlim

theorem tiltedV1Cont_eq_uncapped_of_le [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_lvl α_b w_b : ℝ} {k₀ : ℕ}
    {r : Fin R} {s : Edge H → ℝ}
    (h1 : tiltedV1Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s ≤ ENNReal.ofReal C_lvl) :
    tiltedV1Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
      = tiltedV1Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s := by
  apply le_antisymm
  · refine iInf_mono fun B => iInf_mono fun _ =>
      add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl) le_rfl
  · refine le_iInf fun B => le_iInf fun hB => ?_
    rcases le_total (levelPenalty c_r target_r
        (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl
      with hle | hge
    · rw [min_eq_left hle]; exact iInf₂_le B hB
    · rw [min_eq_right hge]; exact h1.trans (le_self_add.trans le_self_add)

theorem tiltedV2Cont_eq_uncapped_of_le [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_lvl α_b w_b : ℝ} {k₀ : ℕ}
    {r : Fin R} {s : Edge H → ℝ}
    (h2 : tiltedV2Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s ≤ ENNReal.ofReal C_lvl) :
    tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
      = tiltedV2Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s := by
  apply le_antisymm
  · refine iInf_mono fun B => iInf_mono fun _ =>
      add_le_add (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl)
        le_rfl) le_rfl
  · refine le_iInf fun B => le_iInf fun hB => ?_
    rcases le_total (levelPenalty c_r target_r
        (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl
      with hle | hge
    · rw [min_eq_left hle]; exact iInf₂_le B hB
    · rw [min_eq_right hge]; exact h2.trans (le_self_add.trans (le_self_add.trans le_self_add))

theorem tiltedV3Cont_eq_uncapped_of_le [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_lvl α_b w_b : ℝ} {k₀ : ℕ}
    {r : Fin R} {s : Edge H → ℝ}
    (h3 : tiltedV3Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s ≤ ENNReal.ofReal C_lvl) :
    tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
      = tiltedV3Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s := by
  apply le_antisymm
  · refine iInf_mono fun B => iInf_mono fun _ =>
      add_le_add (add_le_add (add_le_add (add_le_add
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl) le_rfl) le_rfl) le_rfl
  · refine le_iInf fun B => le_iInf fun hB => ?_
    rcases le_total (levelPenalty c_r target_r
        (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) B) C_lvl
      with hle | hge
    · rw [min_eq_left hle]; exact iInf₂_le B hB
    · rw [min_eq_right hge]
      exact h3.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))

theorem tiltedV1Cont_eq_v1Cont_zero [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM wD u C_lvl α_b : ℝ) (k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) :
    tiltedV1Cont m f c m.targetLatency wM wD u C_lvl α_b 0 k₀ r s
      = v1Cont m f c wM wD u C_lvl r
          (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) := by
  unfold tiltedV1Cont v1Cont
  simp_rw [blindStepCost_zero_weight, add_zero]

theorem tiltedV2Cont_eq_v2Cont_zero [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM wD u C_lvl α_b : ℝ) (k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) :
    tiltedV2Cont m f c m.targetLatency wM wD u C_lvl α_b 0 k₀ r s
      = v2Cont m f c wM wD u C_lvl r
          (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) := by
  unfold tiltedV2Cont v2Cont
  simp_rw [blindStepCost_zero_weight, add_zero]

theorem tiltedV3Cont_eq_v3Cont_zero [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM wD u C_lvl α_b : ℝ) (k₀ : ℕ) (r : Fin R) (s : Edge H → ℝ) :
    tiltedV3Cont m f c m.targetLatency wM wD u C_lvl α_b 0 k₀ r s
      = v3Cont m f c wM wD u C_lvl r
          (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) := by
  unfold tiltedV3Cont v3Cont
  simp_rw [blindStepCost_zero_weight, add_zero]

private theorem stallSampleCost_mono_wM {wM₁ wM₂ wD u : ℝ} (h12 : wM₁ ≤ wM₂) (x : ℝ) :
    stallSampleCost wM₁ wD u x ≤ stallSampleCost wM₂ wD u x := by
  unfold stallSampleCost
  split_ifs
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_min h12 le_rfl) (le_max_right _ _))
  · exact le_rfl

private theorem expTruncate_eventStall_mono_wM (m : Told H R) {wM₁ wM₂ wD u lam B off : ℝ}
    (h12 : wM₁ ≤ wM₂) (L : ℝ) :
    expTruncate lam (eventStall m wM₁ wD u B off) L
      ≤ expTruncate lam (eventStall m wM₂ wD u B off) L := by
  have hev : ∀ t, eventStall m wM₁ wD u B off t ≤ eventStall m wM₂ wD u B off t := fun t =>
    ENNReal.ofReal_le_ofReal (stallSampleCost_mono_wM h12 _)
  unfold expTruncate
  split_ifs
  · exact le_rfl
  · exact add_le_add (mul_le_mul_right (hev L) _)
      (setLIntegral_mono' measurableSet_Ioo fun t _ => mul_le_mul_right (hev t) _)

private theorem disturbance_mono_wM [DecidableEq H] (m : Told H R) (f : Member m)
    {wM₁ wM₂ wD u : ℝ} (h12 : wM₁ ≤ wM₂) (r : Fin R) (B : ℝ) :
    hostDisturbanceRaw m f wM₁ wD u r B ≤ hostDisturbanceRaw m f wM₂ wD u r B
      ∧ linkSlowDisturbanceRaw m f wM₁ wD u r B ≤ linkSlowDisturbanceRaw m f wM₂ wD u r B
      ∧ jitterDisturbanceRaw m f wM₁ wD u r B ≤ jitterDisturbanceRaw m f wM₂ wD u r B := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hostDisturbanceRaw
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
      exact mul_le_mul_right (lintegral_mono fun L => expTruncate_eventStall_mono_wM m h12 L) _
  · unfold linkSlowDisturbanceRaw
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
      exact add_le_add
        (mul_le_mul_right (lintegral_mono fun L => expTruncate_eventStall_mono_wM m h12 L) _)
        (mul_le_mul_right (lintegral_mono fun L => expTruncate_eventStall_mono_wM m h12 L) _)
  · unfold jitterDisturbanceRaw
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
      exact mul_le_mul_right (lintegral_mono fun L => expTruncate_eventStall_mono_wM m h12 L) _

private theorem mul_stallSampleCost_le_coupled {γ wM wD u : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hwD : 0 ≤ wD) (hu1 : u < 1) (x : ℝ) :
    γ * stallSampleCost wM wD u x ≤ stallSampleCost (γ * wM) wD u x := by
  unfold stallSampleCost
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  split_ifs
  · have hmin : γ * min wM (wD / (1 - u)) ≤ min (γ * wM) (wD / (1 - u)) := by
      refine le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) hγ0) ?_
      calc γ * min wM (wD / (1 - u))
          ≤ γ * (wD / (1 - u)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hγ0
        _ ≤ 1 * (wD / (1 - u)) := mul_le_mul_of_nonneg_right hγ1 (div_nonneg hwD h1u.le)
        _ = wD / (1 - u) := one_mul _
    have hprod : γ * (min wM (wD / (1 - u)) * max (x - 2 * (1 - u)) 0)
        ≤ min (γ * wM) (wD / (1 - u)) * max (x - 2 * (1 - u)) 0 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmin (le_max_right _ _)
    nlinarith
  · simp

private theorem mul_expTruncate_le_coupled (m : Told H R) {γ wM wD u lam B off : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hwD : 0 ≤ wD) (hu1 : u < 1) (L : ℝ) :
    ENNReal.ofReal γ * expTruncate lam (eventStall m wM wD u B off) L
      ≤ expTruncate lam (eventStall m (γ * wM) wD u B off) L := by
  have hev : ∀ t, ENNReal.ofReal γ * eventStall m wM wD u B off t
      ≤ eventStall m (γ * wM) wD u B off t := fun t => by
    unfold eventStall
    rw [← ENNReal.ofReal_mul hγ0]
    exact ENNReal.ofReal_le_ofReal (mul_stallSampleCost_le_coupled hγ0 hγ1 hwD hu1 _)
  unfold expTruncate
  split_ifs
  · rw [mul_zero]
  · rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm]; exact mul_le_mul_right (hev L) _
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun t _ => ?_
      rw [mul_left_comm]; exact mul_le_mul_right (hev t) _

private theorem mul_disturbance_le_coupled [DecidableEq H] (m : Told H R) (f : Member m)
    {γ wM wD u : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (r : Fin R) (B : ℝ) :
    ENNReal.ofReal γ * hostDisturbanceRaw m f wM wD u r B
        ≤ hostDisturbanceRaw m f (γ * wM) wD u r B
      ∧ ENNReal.ofReal γ * linkSlowDisturbanceRaw m f wM wD u r B
        ≤ linkSlowDisturbanceRaw m f (γ * wM) wD u r B
      ∧ ENNReal.ofReal γ * jitterDisturbanceRaw m f wM wD u r B
        ≤ jitterDisturbanceRaw m f (γ * wM) wD u r B := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hostDisturbanceRaw
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr, ite_eq_left hr, mul_zero]
    · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
      rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (lintegral_mono fun L =>
          mul_expTruncate_le_coupled m hγ0 hγ1 hwD hu1 L) _
  · unfold linkSlowDisturbanceRaw
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr, ite_eq_left hr, mul_zero]
    · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
      rw [mul_add]
      refine add_le_add ?_ ?_
      · rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (lintegral_mono fun L =>
            mul_expTruncate_le_coupled m hγ0 hγ1 hwD hu1 L) _
      · rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (lintegral_mono fun L =>
            mul_expTruncate_le_coupled m hγ0 hγ1 hwD hu1 L) _
  · unfold jitterDisturbanceRaw
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr, ite_eq_left hr, mul_zero]
    · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
      rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (lintegral_mono fun L =>
          mul_expTruncate_le_coupled m hγ0 hγ1 hwD hu1 L) _

/-! ### 5C. Split-prior averaged tilted remote floors -/

/-- Discrete tilted remote floor for speaker `r` integrated over `splitPrior m`. -/
def tiltedRemoteLevelFloorDisc [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ) (r : Fin R) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let pH := hostClearProb m f r
    let pL := linkIdleProb m f r
    ∫⁻ s,
      (ENNReal.ofReal (1 - pH)
          * tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
        + ENNReal.ofReal (pH * (1 - pL))
          * tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
        + ENNReal.ofReal (pH * pL)
          * tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s)
      ∂(splitPrior m)

/-- Continuous-time tilted remote floor for speaker `r` integrated over `splitPrior m`. -/
def tiltedRemoteLevelFloor [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_lvl α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let pH := hostClearProb m f r
    let pL := linkIdleProb m f r
    ∫⁻ s,
      (ENNReal.ofReal (1 - pH) * tiltedV1Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
        + ENNReal.ofReal (pH * (1 - pL))
            * tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
        + ENNReal.ofReal (pH * pL) * tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s)
      ∂(splitPrior m)

/-- Uncapped continuous-time tilted remote floor for speaker `r` integrated over `splitPrior m`. -/
def tiltedRemoteLevelFloorUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let pH := hostClearProb m f r
    let pL := linkIdleProb m f r
    ∫⁻ s,
      (ENNReal.ofReal (1 - pH) * tiltedV1Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s
        + ENNReal.ofReal (pH * (1 - pL)) * tiltedV2Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s
        + ENNReal.ofReal (pH * pL) * tiltedV3Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s)
      ∂(splitPrior m)

/-- Pushforward of `splitPrior m` under `s ↦ splitFromEdge s m.sender h` (`h ≠ m.sender`)
equals the symmetric marginal `betaMeasure (m.pairShape m.sender h) (m.pairShape m.sender h)`. -/
theorem splitPrior_map_splitFromEdge [Fintype H] [DecidableEq H] (m : Told H R)
    {h : H} (hh : h ≠ m.sender) :
    (splitPrior m).map (fun s : Edge H → ℝ => splitFromEdge s m.sender h)
      = betaMeasure (m.pairShape m.sender h) (m.pairShape m.sender h) := by
  have _ : ∀ z : Edge H, IsProbabilityMeasure (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
    fun z => isProbabilityMeasureBeta (m.edgeShape_pos z) (m.edgeShape_pos z)
  set z := pairOf m.sender h hh.symm
  have hshape : m.edgeShape z = m.pairShape m.sender h := by
    have h1 := m.edgeShape_orient (refOrientation H) z
    rcases refOrientation_pairOf m.sender h hh.symm with hp | hp
    · rw [hp] at h1; exact h1
    · rw [hp] at h1; rw [h1, m.pairShape_symm]
  have heval : MeasurePreserving (fun s : Edge H → ℝ => s z) (splitPrior m)
      (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
    MeasureTheory.measurePreserving_eval (fun z' => betaMeasure (m.edgeShape z') (m.edgeShape z')) z
  have hfun : (fun s : Edge H → ℝ => splitFromEdge s m.sender h)
      = if (refOrientation H z).1.1 = m.sender then (fun s => s z)
        else (fun x : ℝ => 1 - x) ∘ (fun s => s z) := by
    funext s
    unfold splitFromEdge
    rw [dite_eq_right hh.symm]
    dsimp only [z]
    split_ifs <;> rfl
  rw [hfun]
  split_ifs
  · rw [heval.map_eq, hshape]
  · rw [← hshape]
    exact ((measurePreserving_sub_one_betaMeasure (m.edgeShape z)).comp heval).map_eq

theorem tiltedRemoteLevelFloor_eq_remoteLevelFloor_zero [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) (wM wD u C_lvl α_b : ℝ) (k₀ : ℕ) (r : Fin R) :
    tiltedRemoteLevelFloor m f c m.targetLatency wM wD u C_lvl α_b 0 k₀ r
      = remoteLevelFloor m f c wM wD u C_lvl r := by
  unfold tiltedRemoteLevelFloor remoteLevelFloor
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    dsimp only
    simp_rw [tiltedV1Cont_eq_v1Cont_zero, tiltedV2Cont_eq_v2Cont_zero, tiltedV3Cont_eq_v3Cont_zero]
    set Rtt := f.roundTrip m.sender (m.host r)
    let g : ℝ → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (1 - hostClearProb m f r) * v1Cont m f c wM wD u C_lvl r (x * Rtt)
        + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
            * v2Cont m f c wM wD u C_lvl r (x * Rtt)
        + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
            * v3Cont m f c wM wD u C_lvl r (x * Rtt)
    have hgm : Measurable g := by
      have hm1 := (measurable_v1Cont m f c wM wD u C_lvl r).comp (measurable_id.mul_const Rtt)
      have hm2 := (measurable_v2Cont m f c wM wD u C_lvl r).comp (measurable_id.mul_const Rtt)
      have hm3 := (measurable_v3Cont m f c wM wD u C_lvl r).comp (measurable_id.mul_const Rtt)
      exact ((measurable_const.mul hm1).add (measurable_const.mul hm2)).add
        (measurable_const.mul hm3)
    have hmp : MeasurePreserving (fun s : Edge H → ℝ => splitFromEdge s m.sender (m.host r))
        (splitPrior m) (betaMeasure (m.pairShape m.sender (m.host r))
          (m.pairShape m.sender (m.host r))) :=
      ⟨measurable_splitFromEdge m.sender (m.host r), splitPrior_map_splitFromEdge m hr⟩
    exact hmp.lintegral_comp hgm

theorem tiltedRemoteLevelFloorDisc_le_cap [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c_r : Weights) (target_r : ℝ)
    {wM wD u C_cap C_lvl ℓ α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hC : 0 ≤ C_lvl) (hℓ : 0 ≤ ℓ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (M k₀ : ℕ) (r : Fin R) :
    tiltedRemoteLevelFloorDisc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
      ≤ ENNReal.ofReal C_lvl := by
  unfold tiltedRemoteLevelFloorDisc
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr]; exact zero_le
  · rw [ite_eq_right hr]; dsimp only
    calc _ ≤ ∫⁻ _, ENNReal.ofReal C_lvl ∂(splitPrior m) := by
          refine lintegral_mono fun s => ?_
          have h3 := tiltedV3Disc_le_cap (C_cap := C_cap) (α_b := α_b) (w_b := w_b)
            m f c_r target_r hwM hwD hC hℓ hu0 hu1 M k₀ r s
          have h2 := (tiltedV2Disc_le_tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b
            M k₀ r s).trans h3
          have h1 := (tiltedV1Disc_le_tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b
            M k₀ r s).trans h2
          calc _ ≤ ENNReal.ofReal (1 - hostClearProb m f r) * ENNReal.ofReal C_lvl
                  + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
                    * ENNReal.ofReal C_lvl
                  + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
                    * ENNReal.ofReal C_lvl :=
                add_le_add (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _))
                  (mul_le_mul_right h3 _)
            _ = (ENNReal.ofReal (1 - hostClearProb m f r)
                  + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
                  + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r))
                * ENNReal.ofReal C_lvl := by ring
            _ = ENNReal.ofReal C_lvl := by
                have hpH0 := (hostClearProb_pos m f r).le
                have hpH1 := hostClearProb_le_one m f r
                have hpL0 := (linkIdleProb_pos m f r).le
                have hpL1 := linkIdleProb_le_one m f r
                rw [← ENNReal.ofReal_add (sub_nonneg.mpr hpH1)
                    (mul_nonneg hpH0 (sub_nonneg.mpr hpL1)),
                  ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hpH1)
                    (mul_nonneg hpH0 (sub_nonneg.mpr hpL1))) (mul_nonneg hpH0 hpL0),
                  show (1 - hostClearProb m f r)
                    + hostClearProb m f r * (1 - linkIdleProb m f r)
                    + hostClearProb m f r * linkIdleProb m f r = 1 by ring,
                  ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal C_lvl := by rw [lintegral_const, measure_univ, mul_one]

theorem tiltedRemoteLevelFloor_le_cap [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c_r : Weights) (target_r : ℝ)
    {wM wD u C_lvl α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (k₀ : ℕ) (r : Fin R) :
    tiltedRemoteLevelFloor m f c_r target_r wM wD u C_lvl α_b w_b k₀ r
      ≤ ENNReal.ofReal C_lvl := by
  unfold tiltedRemoteLevelFloor
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr]; exact zero_le
  · rw [ite_eq_right hr]; dsimp only
    calc _ ≤ ∫⁻ _, ENNReal.ofReal C_lvl ∂(splitPrior m) := by
          refine lintegral_mono fun s => ?_
          have h3 := tiltedV3Cont_le_cap (C_lvl := C_lvl) (α_b := α_b) (w_b := w_b)
            m f c_r target_r hwM hwD hu0 hu1 k₀ r s
          have h2 := (tiltedV2Cont_le_tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b
            k₀ r s).trans h3
          have h1 := (tiltedV1Cont_le_tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b
            k₀ r s).trans h2
          calc _ ≤ ENNReal.ofReal (1 - hostClearProb m f r) * ENNReal.ofReal C_lvl
                  + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
                    * ENNReal.ofReal C_lvl
                  + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
                    * ENNReal.ofReal C_lvl :=
                add_le_add (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _))
                  (mul_le_mul_right h3 _)
            _ = (ENNReal.ofReal (1 - hostClearProb m f r)
                  + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
                  + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r))
                * ENNReal.ofReal C_lvl := by ring
            _ = ENNReal.ofReal C_lvl := by
                have hpH0 := (hostClearProb_pos m f r).le
                have hpH1 := hostClearProb_le_one m f r
                have hpL0 := (linkIdleProb_pos m f r).le
                have hpL1 := linkIdleProb_le_one m f r
                rw [← ENNReal.ofReal_add (sub_nonneg.mpr hpH1)
                    (mul_nonneg hpH0 (sub_nonneg.mpr hpL1)),
                  ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hpH1)
                    (mul_nonneg hpH0 (sub_nonneg.mpr hpL1))) (mul_nonneg hpH0 hpL0),
                  show (1 - hostClearProb m f r)
                    + hostClearProb m f r * (1 - linkIdleProb m f r)
                    + hostClearProb m f r * linkIdleProb m f r = 1 by ring,
                  ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal C_lvl := by rw [lintegral_const, measure_univ, mul_one]

private theorem ennreal_const_mul_liminf_le_coupled (a : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    a * liminf u atTop ≤ liminf (fun n => a * u n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  exact iSup_mono fun _ => le_iInf fun m => le_iInf fun hm => mul_le_mul_right (iInf₂_le m hm) a

private theorem ennreal_add_liminf_le_coupled (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n => u n + v n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat,
    Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add]
  refine iSup_le fun n₁ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun n₂ => le_iSup_of_le (max n₁ n₂) (le_iInf fun m => le_iInf fun hm =>
    add_le_add (iInf₂_le m (le_trans (le_max_left _ _) hm))
      (iInf₂_le m (le_trans (le_max_right _ _) hm)))

private theorem ennreal_limsup_add_le_coupled (u v : ℕ → ℝ≥0∞) :
    limsup (fun n => u n + v n) atTop ≤ limsup u atTop + limsup v atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
    Filter.limsup_eq_iInf_iSup_of_nat, ENNReal.iInf_add]
  refine le_iInf fun n₁ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun n₂ => iInf_le_of_le (max n₁ n₂) (iSup₂_le fun m hm =>
    add_le_add (le_iSup₂_of_le m (le_trans (le_max_left _ _) hm) le_rfl)
      (le_iSup₂_of_le m (le_trans (le_max_right _ _) hm) le_rfl))

theorem liminf_tiltedRemoteLevelFloorDisc_ge [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c_r : Weights) (target_r : ℝ)
    {wM wD u C_lvl α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c_r.latency : ℝ) ∨ 0 < (c_r.tracking : ℝ))
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) (k₀ : ℕ) (r : Fin R) :
    tiltedRemoteLevelFloor m f c_r target_r wM wD u C_lvl α_b w_b k₀ r
      ≤ liminf (fun n => tiltedRemoteLevelFloorDisc m f c_r target_r wM wD u (C n) C_lvl
          (ℓ n) α_b w_b (M n) k₀ r) atTop := by
  unfold tiltedRemoteLevelFloor tiltedRemoteLevelFloorDisc
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr]; simp_rw [ite_eq_left hr, Filter.liminf_const]; exact le_rfl
  · rw [ite_eq_right hr]; simp_rw [ite_eq_right hr]
    have hae : ∀ᵐ s ∂(splitPrior m),
        ENNReal.ofReal (1 - hostClearProb m f r)
            * tiltedV1Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
          + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
            * tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
          + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
            * tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
        ≤ liminf (fun n =>
            ENNReal.ofReal (1 - hostClearProb m f r)
              * tiltedV1Disc m f c_r target_r wM wD u (C n) C_lvl (ℓ n) α_b w_b (M n) k₀ r s
            + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
              * tiltedV2Disc m f c_r target_r wM wD u (C n) C_lvl (ℓ n) α_b w_b (M n) k₀ r s
            + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
              * tiltedV3Disc m f c_r target_r wM wD u (C n) C_lvl (ℓ n) α_b w_b (M n) k₀ r s)
          atTop := by
      filter_upwards [ae_fiberZ_pos_lt_top m f] with s hs
      have hs0 : 0 ≤ splitFromEdge s m.sender (m.host r) :=
        (splitFromEdge_mem_Ioo hs.1 m.sender (m.host r)).1.le
      have h1 := (mul_le_mul_right (liminf_tiltedV1Disc_ge (α_b := α_b) (w_b := w_b)
        m f c_r target_r hwM hwD hu0 hu1 hC hpos hℓ0 hℓ_lim hRM_lim hC_lim k₀ r hs0)
        (ENNReal.ofReal (1 - hostClearProb m f r))).trans
        (ennreal_const_mul_liminf_le_coupled _ _)
      have h2 := (mul_le_mul_right (liminf_tiltedV2Disc_ge (α_b := α_b) (w_b := w_b)
        m f c_r target_r hwM hwD hu0 hu1 hC hpos hℓ0 hℓ_lim hRM_lim hC_lim k₀ r hs0)
        (ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r)))).trans
        (ennreal_const_mul_liminf_le_coupled _ _)
      have h3 := (mul_le_mul_right (liminf_tiltedV3Disc_ge (α_b := α_b) (w_b := w_b)
        m f c_r target_r hwM hwD hu0 hu1 hC hpos hℓ0 hℓ_lim hRM_lim hC_lim k₀ r hs0)
        (ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r))).trans
        (ennreal_const_mul_liminf_le_coupled _ _)
      exact (add_le_add (add_le_add h1 h2) h3).trans
        ((add_le_add (ennreal_add_liminf_le_coupled _ _) le_rfl).trans
          (ennreal_add_liminf_le_coupled _ _))
    have hm_n : ∀ n, Measurable fun s : Edge H → ℝ =>
        ENNReal.ofReal (1 - hostClearProb m f r)
          * tiltedV1Disc m f c_r target_r wM wD u (C n) C_lvl (ℓ n) α_b w_b (M n) k₀ r s
        + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
          * tiltedV2Disc m f c_r target_r wM wD u (C n) C_lvl (ℓ n) α_b w_b (M n) k₀ r s
        + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
          * tiltedV3Disc m f c_r target_r wM wD u (C n) C_lvl (ℓ n) α_b w_b (M n) k₀ r s := fun n =>
      ((measurable_const.mul (measurable_tiltedV1Disc m f c_r target_r hwM hwD hu1
          (C n) C_lvl (ℓ n) α_b w_b (M n) k₀ r)).add
        (measurable_const.mul (measurable_tiltedV2Disc m f c_r target_r hwM hwD hu1
          (C n) C_lvl (ℓ n) α_b w_b (M n) k₀ r))).add
        (measurable_const.mul (measurable_tiltedV3Disc m f c_r target_r hwM hwD hu1
          (C n) C_lvl (ℓ n) α_b w_b (M n) k₀ r))
    exact (lintegral_mono_ae hae).trans (lintegral_liminf_le hm_n)

theorem mul_tiltedRemoteLevelFloor_le [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c_r : Weights) (target_r : ℝ)
    {γ wM wD u C_lvl α_b w_b : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hwD : 0 ≤ wD) (hu1 : u < 1) (k₀ : ℕ) (r : Fin R) :
    ENNReal.ofReal γ * tiltedRemoteLevelFloor m f c_r target_r wM wD u C_lvl α_b w_b k₀ r
      ≤ tiltedRemoteLevelFloor m f c_r target_r (γ * wM) wD u C_lvl α_b (γ * w_b) k₀ r := by
  unfold tiltedRemoteLevelFloor
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr, mul_zero]
  · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
    have hγ_le1 : ENNReal.ofReal γ ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hγ1
    have hv1 : ∀ s, ENNReal.ofReal γ
          * tiltedV1Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
        ≤ tiltedV1Cont m f c_r target_r (γ * wM) wD u C_lvl α_b (γ * w_b) k₀ r s := fun s =>
      le_iInf fun B => le_iInf fun hB => by
        calc _ ≤ ENNReal.ofReal γ * (ENNReal.ofReal (min (levelPenalty c_r target_r _ B) C_lvl)
                + blindStepCost m f u α_b w_b k₀ r s B
                + hostDisturbanceRaw m f wM wD u r B) := mul_le_mul_right (iInf₂_le B hB) _
          _ = ENNReal.ofReal γ * ENNReal.ofReal (min (levelPenalty c_r target_r _ B) C_lvl)
                + ENNReal.ofReal γ * blindStepCost m f u α_b w_b k₀ r s B
                + ENNReal.ofReal γ * hostDisturbanceRaw m f wM wD u r B := by rw [mul_add, mul_add]
          _ ≤ 1 * ENNReal.ofReal (min (levelPenalty c_r target_r _ B) C_lvl)
                + blindStepCost m f u α_b (γ * w_b) k₀ r s B
                + hostDisturbanceRaw m f (γ * wM) wD u r B :=
              add_le_add (add_le_add (mul_le_mul_left hγ_le1 _)
                (mul_blindStepCost_eq m f u α_b hγ0 k₀ r s B).le)
                (mul_disturbance_le_coupled m f hγ0 hγ1 hwD hu1 r B).1
          _ = _ := by rw [one_mul]
    have hv2 : ∀ s, ENNReal.ofReal γ
          * tiltedV2Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
        ≤ tiltedV2Cont m f c_r target_r (γ * wM) wD u C_lvl α_b (γ * w_b) k₀ r s := fun s =>
      le_iInf fun B => le_iInf fun hB => by
        have hd := mul_disturbance_le_coupled (wM := wM) m f hγ0 hγ1 hwD hu1 r B
        calc _ ≤ ENNReal.ofReal γ * (ENNReal.ofReal (min (levelPenalty c_r target_r _ B) C_lvl)
                + blindStepCost m f u α_b w_b k₀ r s B
                + hostDisturbanceRaw m f wM wD u r B
                + linkSlowDisturbanceRaw m f wM wD u r B) := mul_le_mul_right (iInf₂_le B hB) _
          _ = ENNReal.ofReal γ * ENNReal.ofReal (min (levelPenalty c_r target_r _ B) C_lvl)
                + ENNReal.ofReal γ * blindStepCost m f u α_b w_b k₀ r s B
                + ENNReal.ofReal γ * hostDisturbanceRaw m f wM wD u r B
                + ENNReal.ofReal γ * linkSlowDisturbanceRaw m f wM wD u r B := by
              rw [mul_add, mul_add, mul_add]
          _ ≤ 1 * ENNReal.ofReal (min (levelPenalty c_r target_r _ B) C_lvl)
                + blindStepCost m f u α_b (γ * w_b) k₀ r s B
                + hostDisturbanceRaw m f (γ * wM) wD u r B
                + linkSlowDisturbanceRaw m f (γ * wM) wD u r B :=
              add_le_add (add_le_add (add_le_add (mul_le_mul_left hγ_le1 _)
                (mul_blindStepCost_eq m f u α_b hγ0 k₀ r s B).le) hd.1) hd.2.1
          _ = _ := by rw [one_mul]
    have hv3 : ∀ s, ENNReal.ofReal γ
          * tiltedV3Cont m f c_r target_r wM wD u C_lvl α_b w_b k₀ r s
        ≤ tiltedV3Cont m f c_r target_r (γ * wM) wD u C_lvl α_b (γ * w_b) k₀ r s := fun s =>
      le_iInf fun B => le_iInf fun hB => by
        have hd := mul_disturbance_le_coupled (wM := wM) m f hγ0 hγ1 hwD hu1 r B
        calc _ ≤ ENNReal.ofReal γ * (ENNReal.ofReal (min (levelPenalty c_r target_r _ B) C_lvl)
                + blindStepCost m f u α_b w_b k₀ r s B
                + hostDisturbanceRaw m f wM wD u r B
                + linkSlowDisturbanceRaw m f wM wD u r B
                + jitterDisturbanceRaw m f wM wD u r B) := mul_le_mul_right (iInf₂_le B hB) _
          _ = ENNReal.ofReal γ * ENNReal.ofReal (min (levelPenalty c_r target_r _ B) C_lvl)
                + ENNReal.ofReal γ * blindStepCost m f u α_b w_b k₀ r s B
                + ENNReal.ofReal γ * hostDisturbanceRaw m f wM wD u r B
                + ENNReal.ofReal γ * linkSlowDisturbanceRaw m f wM wD u r B
                + ENNReal.ofReal γ * jitterDisturbanceRaw m f wM wD u r B := by
              rw [mul_add, mul_add, mul_add, mul_add]
          _ ≤ 1 * ENNReal.ofReal (min (levelPenalty c_r target_r _ B) C_lvl)
                + blindStepCost m f u α_b (γ * w_b) k₀ r s B
                + hostDisturbanceRaw m f (γ * wM) wD u r B
                + linkSlowDisturbanceRaw m f (γ * wM) wD u r B
                + jitterDisturbanceRaw m f (γ * wM) wD u r B :=
              add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_left hγ_le1 _)
                (mul_blindStepCost_eq m f u α_b hγ0 k₀ r s B).le) hd.1) hd.2.1) hd.2.2
          _ = _ := by rw [one_mul]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => ?_
    rw [mul_add, mul_add, mul_left_comm, mul_left_comm (ENNReal.ofReal γ),
      mul_left_comm (ENNReal.ofReal γ)]
    exact add_le_add (add_le_add (mul_le_mul_right (hv1 s) _) (mul_le_mul_right (hv2 s) _))
      (mul_le_mul_right (hv3 s) _)

theorem tiltedRemoteLevelFloor_eq_uncapped_of_le [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c_r : Weights) (target_r : ℝ)
    {wM wD u C_lvl α_b w_b : ℝ} {k₀ : ℕ} {r : Fin R}
    (hcap : ∀ s : Edge H → ℝ, (∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) →
      tiltedV3Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s ≤ ENNReal.ofReal C_lvl) :
    tiltedRemoteLevelFloor m f c_r target_r wM wD u C_lvl α_b w_b k₀ r
      = tiltedRemoteLevelFloorUncapped m f c_r target_r wM wD u α_b w_b k₀ r := by
  unfold tiltedRemoteLevelFloor tiltedRemoteLevelFloorUncapped
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
    refine lintegral_congr_ae ?_
    filter_upwards [ae_fiberZ_pos_lt_top m f] with s hs
    have h3 := hcap s hs.1
    have h2 : tiltedV2Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s ≤ ENNReal.ofReal C_lvl :=
      (le_iInf fun B => le_iInf fun hB => (iInf₂_le B hB).trans le_self_add).trans h3
    have h1 : tiltedV1Uncapped m f c_r target_r wM wD u α_b w_b k₀ r s ≤ ENNReal.ofReal C_lvl :=
      (le_iInf fun B => le_iInf fun hB => (iInf₂_le B hB).trans le_self_add).trans h2
    rw [tiltedV1Cont_eq_uncapped_of_le m f c_r target_r h1,
      tiltedV2Cont_eq_uncapped_of_le m f c_r target_r h2,
      tiltedV3Cont_eq_uncapped_of_le m f c_r target_r h3]

/-! ### 5D. Coupled end-to-end floors, weak duality, exact monotonicity, and strict improvement -/

/-- Full-space `O(‖lam‖ / m.rate)` unplayed-frame missed-sample deduction (vanishes identically
at `lam = 0` and as `m.rate → ∞`). -/
def coupledUnplMissWeight (m : Told H R) (c : Weights) (u C_lvl : ℝ) (lam : Fin R → ℝ) : ℝ :=
  syncMissCoeff u * (R : ℝ) * coupledVarCapAt m c u C_lvl 0 lam
    * Real.exp m.clockTolerance / m.rate

theorem coupledUnplMissWeight_nonneg (m : Told H R) (c : Weights) {u C_lvl : ℝ}
    (hu1 : u < 1) (hC : 0 ≤ C_lvl) (lam : Fin R → ℝ) :
    0 ≤ coupledUnplMissWeight m c u C_lvl lam := by
  unfold coupledUnplMissWeight
  have h1 := (syncMissCoeff_pos u).le
  have h2 := coupledVarCapAt_nonneg m c hu1 hC le_rfl lam
  have h3 := (Real.exp_pos m.clockTolerance).le
  have h4 := m.rate_pos.le
  positivity

theorem coupledUnplMissWeight_zero (m : Told H R) (c : Weights) (u C_lvl : ℝ) :
    coupledUnplMissWeight m c u C_lvl (fun _ => 0) = 0 := by
  unfold coupledUnplMissWeight; rw [coupledVarCapAt_zero]; simp

/-- Gauge-fiber `O(1 / m.rate)` unplayed-frame and stall missed-sample deduction for Branch 2
(simultaneous Bayes asymmetry + cross-speaker sync coupling + causal 1-RTT blind loss). -/
def coupledFiberMissWeight [Fintype H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) (lam : Fin R → ℝ) : ℝ :=
  2 * syncMissCoeff u * (R : ℝ)
    * (maxSyncFrameCost m f c
      + coupledVarCapAt m c u C_lvl (2 * maxHostRtt m f) lam
      + coupledShiftBudgetAt (2 * maxHostRtt m f) lam
      + C_lvl)
    * Real.exp m.clockTolerance / m.rate

theorem coupledFiberMissWeight_nonneg [Fintype H] (m : Told H R) (f : Member m)
    (c : Weights) {u C_lvl : ℝ} (hu1 : u < 1) (hC : 0 ≤ C_lvl) (lam : Fin R → ℝ) :
    0 ≤ coupledFiberMissWeight m f c u C_lvl lam := by
  unfold coupledFiberMissWeight
  have h1 : 0 ≤ syncMissCoeff u := (syncMissCoeff_pos u).le
  have h2 : 0 ≤ maxSyncFrameCost m f c := maxSyncFrameCost_nonneg m f c
  have h3 : 0 ≤ coupledVarCapAt m c u C_lvl (2 * maxHostRtt m f) lam :=
    coupledVarCapAt_nonneg m c hu1 hC (by linarith [maxHostRtt_pos m f]) lam
  have h4 : 0 ≤ coupledShiftBudgetAt (2 * maxHostRtt m f) lam :=
    coupledShiftBudgetAt_nonneg (by linarith [maxHostRtt_pos m f]) lam
  have h5 : 0 ≤ Real.exp m.clockTolerance := (Real.exp_pos m.clockTolerance).le
  have h6 : 0 ≤ m.rate := m.rate_pos.le
  positivity

theorem coupledUnplMissWeight_le_fiber [Fintype H] (m : Told H R) (f : Member m)
    (c : Weights) {u C_lvl : ℝ} (hu1 : u < 1) (hC : 0 ≤ C_lvl) (lam : Fin R → ℝ) :
    coupledUnplMissWeight m c u C_lvl lam ≤ coupledFiberMissWeight m f c u C_lvl lam := by
  unfold coupledUnplMissWeight coupledFiberMissWeight
  have h1 : 0 ≤ syncMissCoeff u := (syncMissCoeff_pos u).le
  have h2 : 0 ≤ maxSyncFrameCost m f c := maxSyncFrameCost_nonneg m f c
  have h3 : coupledVarCapAt m c u C_lvl 0 lam
      ≤ coupledVarCapAt m c u C_lvl (2 * maxHostRtt m f) lam :=
    coupledVarCapAt_mono_radius m c u C_lvl (by linarith [maxHostRtt_pos m f]) lam
  have h4 : 0 ≤ coupledShiftBudgetAt (2 * maxHostRtt m f) lam :=
    coupledShiftBudgetAt_nonneg (by linarith [maxHostRtt_pos m f]) lam
  have h5 : 0 ≤ coupledVarCapAt m c u C_lvl 0 lam :=
    coupledVarCapAt_nonneg m c hu1 hC le_rfl lam
  have hR : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.exp_pos _).le) m.rate_pos.le
  have ha : syncMissCoeff u * (R : ℝ) ≤ 2 * syncMissCoeff u * (R : ℝ) := by nlinarith
  have hb : coupledVarCapAt m c u C_lvl 0 lam
      ≤ maxSyncFrameCost m f c + coupledVarCapAt m c u C_lvl (2 * maxHostRtt m f) lam
        + coupledShiftBudgetAt (2 * maxHostRtt m f) lam + C_lvl := by linarith
  exact mul_le_mul ha hb h5 (by nlinarith)

/-- Parameter bundle `(lam, wDist, wBlind, αBlind, kBlind)` for the coupled sync +
disturbance + causal 1-RTT blind-loss lower bound. -/
structure CoupledParam (R : ℕ) where
  lam : Fin R → ℝ
  wDist : Fin R → ℝ
  wBlind : Fin R → ℝ
  αBlind : ℝ
  kBlind : ℕ

/-- Admissibility of `p : CoupledParam R` against available remote/local missed-sample budgets
`(wM, wM_loc)` with a given `lam`-dependent unplayed-frame deduction `deduct`. -/
def CoupledParam.Admissible (c : Weights) (wM wM_loc : ℝ)
    (deduct : (Fin R → ℝ) → ℝ) (p : CoupledParam R) : Prop :=
  AdmissibleDual c p.lam
    ∧ p.αBlind < 1
    ∧ (∀ r : Fin R, 0 ≤ p.wDist r)
    ∧ (∀ r : Fin R, 0 ≤ p.wBlind r)
    ∧ (∀ r : Fin R, p.wDist r + p.wBlind r + deduct p.lam ≤ wM)
    ∧ deduct p.lam ≤ wM_loc

/-- Speaker-averaged coupled Stage 2 + Stage 3 lower bound for parameter bundle `p`. -/
def coupledStage23ForParam [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM_loc_eff u C_lvl : ℝ) (p : CoupledParam R) : ℝ≥0∞ :=
  let raw : ℝ≥0∞ :=
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then
        ENNReal.ofReal wM_loc_eff * rxXrunRateLower m f r
      else
        tiltedRemoteLevelFloor m f (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r))
          (p.wDist r) (c.discontinuities : ℝ) u C_lvl p.αBlind (p.wBlind r) p.kBlind r
  let offset : ℝ≥0∞ :=
    ENNReal.ofReal (dualQuadPen c p.lam + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ))
      + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
  raw - offset

/-- Uncapped speaker-averaged coupled Stage 2 + Stage 3 lower bound for parameter bundle `p`. -/
def coupledStage23ForParamUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM_loc_eff u : ℝ) (p : CoupledParam R) : ℝ≥0∞ :=
  let raw : ℝ≥0∞ :=
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then
        ENNReal.ofReal wM_loc_eff * rxXrunRateLower m f r
      else
        tiltedRemoteLevelFloorUncapped m f (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r))
          (p.wDist r) (c.discontinuities : ℝ) u p.αBlind (p.wBlind r) p.kBlind r
  let offset : ℝ≥0∞ :=
    ENNReal.ofReal (dualQuadPen c p.lam + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ))
      + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
  raw - offset

/-- Coupled Stage 2 + Stage 3 floor optimized over all admissible parameter bundles `p` for
a given deduction function `deduct`. -/
def coupledFloorWithDeduct [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM wM_loc u C_lvl : ℝ) (deduct : (Fin R → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (p : CoupledParam R) (_ : p.Admissible c wM wM_loc deduct),
    coupledStage23ForParam m f c (wM_loc - deduct p.lam) u C_lvl p

/-- Uncapped version of `coupledFloorWithDeduct`. -/
def coupledFloorWithDeductUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM wM_loc u : ℝ) (deduct : (Fin R → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (p : CoupledParam R) (_ : p.Admissible c wM wM_loc deduct),
    coupledStage23ForParamUncapped m f c (wM_loc - deduct p.lam) u p

/-- **Coupled Level, Disturbance, Blind-Loss, and Local-Xrun Floor** (full-space dual
optimization over `lam`, disturbance/blind split, and blind-loss tuning). -/
def coupledLevelAndRxFloor [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM wM_loc u C_lvl : ℝ) : ℝ≥0∞ :=
  coupledFloorWithDeduct m f c wM wM_loc u C_lvl (coupledUnplMissWeight m c u C_lvl)

/-- Uncapped version of `coupledLevelAndRxFloor`. -/
def coupledLevelAndRxFloorUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM wM_loc u C_lvl : ℝ) : ℝ≥0∞ :=
  coupledFloorWithDeductUncapped m f c wM wM_loc u (coupledUnplMissWeight m c u C_lvl)

/-- Primal causal 1-RTT blind-loss penalty at buffer level `B` and split vector `s`. -/
def primalBlindPenalty [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u wM : ℝ) (r : Fin R) (s : Edge H → ℝ) (B : ℝ) : ℝ≥0∞ :=
  ⨆ (α_b : ℝ) (_ : α_b < 1) (k₀ : ℕ),
    (blindStepCost m f u α_b wM k₀ r s B
      - ENNReal.ofReal (blindBudgetRateAt m f u α_b wM k₀ r s))

/-- Primal remote disturbance + causal 1-RTT blind-loss penalty at buffer level `B`. -/
def primalRemoteDistAndBlind [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM u : ℝ) (r : Fin R) (s : Edge H → ℝ) (B : ℝ) : ℝ≥0∞ :=
  let pH := hostClearProb m f r
  let pL := linkIdleProb m f r
  ENNReal.ofReal (1 - pH) * hostDisturbanceRaw m f wM c.discontinuities u r B
    + ENNReal.ofReal (pH * (1 - pL))
        * (hostDisturbanceRaw m f wM c.discontinuities u r B
          + linkSlowDisturbanceRaw m f wM c.discontinuities u r B)
    + ENNReal.ofReal (pH * pL)
        * (hostDisturbanceRaw m f wM c.discontinuities u r B
          + linkSlowDisturbanceRaw m f wM c.discontinuities u r B
          + jitterDisturbanceRaw m f wM c.discontinuities u r B)
    + primalBlindPenalty m f u wM r s B

/-- **Explicit Primal Coupled Objective** at split vector `s`: minimizes over all feasible
per-speaker latency vectors `L : Fin R → ℝ` (`L r ≥ δ_r(s)` for remote `r`, `L r ≥ 0` for
local `r`) the sum of cross-speaker `c.sync * varFin L`, speaker-averaged level penalty,
remote disturbance + causal 1-RTT blind loss, and local receiver xruns. -/
def coupledPrimalAt [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM wM_loc u : ℝ) (s : Edge H → ℝ) : ℝ≥0∞ :=
  ⨅ (L : Fin R → ℝ)
    (_ : ∀ r : Fin R, (if m.host r = m.sender then 0
      else splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)) ≤ L r),
    (ENNReal.ofReal ((c.sync : ℝ) * varFin L)
      + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (ENNReal.ofReal (levelPenalty c m.targetLatency 0 (L r))
            + if m.host r = m.sender then
                ENNReal.ofReal wM_loc * rxXrunRateLower m f r
              else
                primalRemoteDistAndBlind m f c wM u r s
                  (L r - splitFromEdge s m.sender (m.host r)
                    * f.roundTrip m.sender (m.host r))))

/-- Split-prior expected primal coupled floor. -/
def coupledPrimalFloor [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (wM wM_loc u : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, coupledPrimalAt m f c wM wM_loc u s ∂(splitPrior m)

private theorem blindStepCost_le_primal_add_budget [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (u α_b : ℝ) {w_b wM : ℝ}
    (hα1 : α_b < 1) (hwb0 : 0 ≤ w_b) (hwb_le : w_b ≤ wM) (k₀ : ℕ)
    (r : Fin R) (s : Edge H → ℝ) (B : ℝ) :
    blindStepCost m f u α_b w_b k₀ r s B
      ≤ primalBlindPenalty m f u wM r s B
        + ENNReal.ofReal (blindBudgetRateAt m f u α_b w_b k₀ r s) := by
  have hsub : blindStepCost m f u α_b w_b k₀ r s B
        - ENNReal.ofReal (blindBudgetRateAt m f u α_b w_b k₀ r s)
      ≤ blindStepCost m f u α_b wM k₀ r s B
        - ENNReal.ofReal (blindBudgetRateAt m f u α_b wM k₀ r s) := by
    rcases eq_or_lt_of_le (hwb0.trans hwb_le) with hwM0 | hwM_pos
    · have hwb_eq : w_b = 0 := le_antisymm (hwb_le.trans hwM0.symm.le) hwb0
      rw [hwb_eq, ← hwM0]
    · set γ := w_b / wM
      have hγ0 : 0 ≤ γ := div_nonneg hwb0 hwM_pos.le
      have hγ1 : γ ≤ 1 := (div_le_one hwM_pos).mpr hwb_le
      have hwb_eq : w_b = γ * wM := by dsimp only [γ]; field_simp [hwM_pos.ne']
      have h1 : blindStepCost m f u α_b w_b k₀ r s B
          = ENNReal.ofReal γ * blindStepCost m f u α_b wM k₀ r s B := by
        rw [hwb_eq, mul_blindStepCost_eq m f u α_b hγ0]
      have h2 : ENNReal.ofReal (blindBudgetRateAt m f u α_b w_b k₀ r s)
          = ENNReal.ofReal γ * ENNReal.ofReal (blindBudgetRateAt m f u α_b wM k₀ r s) := by
        rw [← ENNReal.ofReal_mul hγ0]
        congr 1; unfold blindBudgetRateAt; split_ifs
        · rw [mul_zero]
        · rw [hwb_eq]; ring
      rw [h1, h2, ← ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top)]
      have hγ_le1 : ENNReal.ofReal γ ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hγ1
      exact (mul_le_mul_left hγ_le1 _).trans_eq (one_mul _)
  have hpr : blindStepCost m f u α_b wM k₀ r s B
        - ENNReal.ofReal (blindBudgetRateAt m f u α_b wM k₀ r s)
      ≤ primalBlindPenalty m f u wM r s B :=
    le_iSup_of_le α_b (le_iSup_of_le hα1 (le_iSup_of_le k₀ le_rfl))
  exact tsub_le_iff_right.mp (hsub.trans hpr)

/-- **Weak Duality (`coupledLevelAndRxFloor_le_primal`):** for every admissible dual/blind
parameter bundle (and hence for the supremum `coupledLevelAndRxFloor` and its uncapped version),
the dual coupled lower bound never exceeds the explicit `⨅ L` primal coupled objective
`coupledPrimalFloor`. -/
theorem coupledStage23ForParamUncapped_le_primal [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {wM wM_loc u : ℝ}
    (hR : 0 < R) (_hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    {deduct : (Fin R → ℝ) → ℝ} (hded0 : ∀ lam, 0 ≤ deduct lam)
    {p : CoupledParam R} (hp : p.Admissible c wM wM_loc deduct) :
    coupledStage23ForParamUncapped m f c (wM_loc - deduct p.lam) u p
      ≤ coupledPrimalFloor m f c wM wM_loc u := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have hRinv_eq : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
  obtain ⟨hlam, hα1, hwD0, hwB0, hw_sum, hded_loc⟩ := hp
  have hwD_le : ∀ r, p.wDist r ≤ wM := fun r => by linarith [hw_sum r, hwB0 r, hded0 p.lam]
  have hwB_le : ∀ r, p.wBlind r ≤ wM := fun r => by linarith [hw_sum r, hwD0 r, hded0 p.lam]
  have hloc_le : wM_loc - deduct p.lam ≤ wM_loc := by linarith [hded0 p.lam]
  unfold coupledStage23ForParamUncapped
  dsimp only
  refine tsub_le_iff_right.mpr ?_
  -- Rewrite the LHS speaker sum as a single `splitPrior m` integral!
  let remF : Fin R → (Edge H → ℝ) → ℝ≥0∞ := fun r s =>
    if m.host r = m.sender then
      ENNReal.ofReal (wM_loc - deduct p.lam) * rxXrunRateLower m f r
    else
      ENNReal.ofReal (1 - hostClearProb m f r)
          * tiltedV1Uncapped m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r))
              (p.wDist r) (c.discontinuities : ℝ) u p.αBlind (p.wBlind r) p.kBlind r s
        + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
          * tiltedV2Uncapped m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r))
              (p.wDist r) (c.discontinuities : ℝ) u p.αBlind (p.wBlind r) p.kBlind r s
        + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
          * tiltedV3Uncapped m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r))
              (p.wDist r) (c.discontinuities : ℝ) u p.αBlind (p.wBlind r) p.kBlind r s
  have hpt : ∀ s : Edge H → ℝ, (∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) →
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, remF r s
        ≤ coupledPrimalAt m f c wM wM_loc u s
          + ENNReal.ofReal (dualQuadPen c p.lam
              + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s) := by
    intro s hs
    unfold coupledPrimalAt
    rw [ENNReal.iInf_add, ENNReal.iInf_add]
    refine le_iInf fun L => ?_
    rw [ENNReal.iInf_add, ENNReal.iInf_add]
    refine le_iInf fun hL => ?_
    have hL_nn : ∀ r : Fin R, 0 ≤ L r := fun r => by
      have h1 := hL r
      by_cases hr : m.host r = m.sender
      · rwa [ite_eq_left hr] at h1
      · rw [ite_eq_right hr] at h1
        have hδ0 : 0 ≤ splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
          mul_nonneg (splitFromEdge_mem_Ioo hs m.sender (m.host r)).1.le (f.roundTrip_pos _ _).le
        linarith
    -- Upper bound each speaker `r`'s `remF r s` by its tilted level penalty at `L r` + primal dist
    -- + blind!
    have hper_r : ∀ r : Fin R,
        remF r s
          ≤ ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
            + (if m.host r = m.sender then
                ENNReal.ofReal wM_loc * rxXrunRateLower m f r
              else
                primalRemoteDistAndBlind m f c wM u r s
                  (L r - splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)))
            + ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s) := by
      intro r
      dsimp only [remF]
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr, ite_eq_left hr]
        refine le_trans ?_ le_self_add
        refine le_trans ?_ le_add_self
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hloc_le) _
      · rw [ite_eq_right hr, ite_eq_right hr]
        set δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
        set B := L r - δ
        have hB0 : 0 ≤ B := by
          have h1 := hL r; rw [ite_eq_right hr] at h1; dsimp only [B, δ]; linarith
        have hlp_eq : levelPenalty (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) δ B
            = levelPenalty (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r) := by
          unfold levelPenalty; congr 2 <;> dsimp only [B] <;> ring
        have hd := disturbance_mono_wM m f (wD := (c.discontinuities : ℝ)) (u := u) (hwD_le r) r B
        have hbl := blindStepCost_le_primal_add_budget m f u p.αBlind hα1 (hwB0 r) (hwB_le r)
          p.kBlind r s B
        have hv1 : tiltedV1Uncapped m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r))
              (p.wDist r) (c.discontinuities : ℝ) u p.αBlind (p.wBlind r) p.kBlind r s
            ≤ ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
              + primalBlindPenalty m f u wM r s B
              + ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s)
              + hostDisturbanceRaw m f wM c.discontinuities u r B := by
          refine (iInf₂_le B hB0).trans ?_
          rw [hlp_eq]
          calc _ ≤ ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
                      (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
                    + (primalBlindPenalty m f u wM r s B
                      + ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s))
                    + hostDisturbanceRaw m f wM c.discontinuities u r B :=
                  add_le_add (add_le_add le_rfl hbl) hd.1
            _ = _ := by ring
        have hv2 : tiltedV2Uncapped m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r))
              (p.wDist r) (c.discontinuities : ℝ) u p.αBlind (p.wBlind r) p.kBlind r s
            ≤ ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
              + primalBlindPenalty m f u wM r s B
              + ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s)
              + (hostDisturbanceRaw m f wM c.discontinuities u r B
                + linkSlowDisturbanceRaw m f wM c.discontinuities u r B) := by
          refine (iInf₂_le B hB0).trans ?_
          rw [hlp_eq]
          calc _ ≤ ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
                      (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
                    + (primalBlindPenalty m f u wM r s B
                      + ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s))
                    + hostDisturbanceRaw m f wM c.discontinuities u r B
                    + linkSlowDisturbanceRaw m f wM c.discontinuities u r B :=
                  add_le_add (add_le_add (add_le_add le_rfl hbl) hd.1) hd.2.1
            _ = _ := by ring
        have hv3 : tiltedV3Uncapped m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r))
              (p.wDist r) (c.discontinuities : ℝ) u p.αBlind (p.wBlind r) p.kBlind r s
            ≤ ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
              + primalBlindPenalty m f u wM r s B
              + ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s)
              + (hostDisturbanceRaw m f wM c.discontinuities u r B
                + linkSlowDisturbanceRaw m f wM c.discontinuities u r B
                + jitterDisturbanceRaw m f wM c.discontinuities u r B) := by
          refine (iInf₂_le B hB0).trans ?_
          rw [hlp_eq]
          calc _ ≤ ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
                      (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
                    + (primalBlindPenalty m f u wM r s B
                      + ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s))
                    + hostDisturbanceRaw m f wM c.discontinuities u r B
                    + linkSlowDisturbanceRaw m f wM c.discontinuities u r B
                    + jitterDisturbanceRaw m f wM c.discontinuities u r B :=
                  add_le_add (add_le_add (add_le_add (add_le_add le_rfl hbl) hd.1) hd.2.1) hd.2.2
            _ = _ := by ring
        set w1 := ENNReal.ofReal (1 - hostClearProb m f r)
        set w2 := ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
        set w3 := ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
        have hw123 : w1 + w2 + w3 = 1 := by
          have hpH0 := (hostClearProb_pos m f r).le
          have hpH1 := hostClearProb_le_one m f r
          have hpL0 := (linkIdleProb_pos m f r).le
          have hpL1 := linkIdleProb_le_one m f r
          dsimp only [w1, w2, w3]
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr hpH1) (mul_nonneg hpH0 (sub_nonneg.mpr hpL1)),
            ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hpH1)
              (mul_nonneg hpH0 (sub_nonneg.mpr hpL1))) (mul_nonneg hpH0 hpL0),
            show (1 - hostClearProb m f r) + hostClearProb m f r * (1 - linkIdleProb m f r)
              + hostClearProb m f r * linkIdleProb m f r = 1 by ring, ENNReal.ofReal_one]
        calc w1 * tiltedV1Uncapped m f _ _ _ _ _ _ _ _ r s
              + w2 * tiltedV2Uncapped m f _ _ _ _ _ _ _ _ r s
              + w3 * tiltedV3Uncapped m f _ _ _ _ _ _ _ _ r s
            ≤ w1 * _ + w2 * _ + w3 * _ :=
              add_le_add (add_le_add (mul_le_mul_right hv1 _) (mul_le_mul_right hv2 _))
                (mul_le_mul_right hv3 _)
          _ = (w1 + w2 + w3) * (ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
                + primalBlindPenalty m f u wM r s B
                + ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s))
              + w1 * hostDisturbanceRaw m f wM c.discontinuities u r B
              + w2 * (hostDisturbanceRaw m f wM c.discontinuities u r B
                + linkSlowDisturbanceRaw m f wM c.discontinuities u r B)
              + w3 * (hostDisturbanceRaw m f wM c.discontinuities u r B
                + linkSlowDisturbanceRaw m f wM c.discontinuities u r B
                + jitterDisturbanceRaw m f wM c.discontinuities u r B) := by ring
          _ = _ := by rw [hw123, one_mul]; unfold primalRemoteDistAndBlind; ring
    -- Apply `sync_varFin_dual_le` to the tilted level penalty sum across all speakers!
    have hlvl_dual : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
            (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
        ≤ ENNReal.ofReal ((c.sync : ℝ) * varFin L)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (levelPenalty c m.targetLatency 0 (L r))
          + ENNReal.ofReal (dualQuadPen c p.lam
              + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ)) := by
      have hreal : (∑ r : Fin R, levelPenalty (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r)) / (R : ℝ)
          ≤ (c.sync : ℝ) * varFin L
            + (∑ r : Fin R, levelPenalty c m.targetLatency 0 (L r)) / (R : ℝ)
            + (dualQuadPen c p.lam + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ)) := by
        have hdual := sync_varFin_dual_le hR hlam L
        by_cases ht : 0 < (c.tracking : ℝ)
        · have hpt_r : ∀ r : Fin R,
              levelPenalty (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r)
                = levelPenalty c m.targetLatency 0 (L r) + p.lam r * L r
                  - p.lam r * m.targetLatency + tiltQuadShift c (p.lam r) := fun r => by
            unfold levelPenalty tiltedWeights tiltedTarget tiltQuadShift
            rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht]
            simp only [zero_add]
            field_simp [ht.ne']; ring
          have hsum_eq : ∑ r : Fin R, levelPenalty (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r)
              = (∑ r : Fin R, levelPenalty c m.targetLatency 0 (L r))
                + (∑ r : Fin R, p.lam r * L r)
                + (∑ r : Fin R, tiltQuadShift c (p.lam r)) := by
            simp_rw [hpt_r]
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.sum_mul, hlam.1, zero_mul, sub_zero]
          rw [hsum_eq, add_div, add_div]; linarith
        · have ht0 : (c.tracking : ℝ) = 0 := le_antisymm (not_lt.mp ht) c.tracking.coe_nonneg
          have hpt_r : ∀ r : Fin R,
              levelPenalty (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r)
                = levelPenalty c m.targetLatency 0 (L r) + p.lam r * L r := fun r => by
            have hlat_pos : 0 < (c.latency : ℝ) + p.lam r := by linarith [hlam.2.2 ht0 r]
            unfold levelPenalty tiltedWeights tiltedTarget
            rw [ite_eq_right ht, ite_eq_right ht]
            simp only [zero_add]
            change ((Real.toNNReal ((c.latency : ℝ) + p.lam r) : ℝ≥0) : ℝ) * L r
                + (c.tracking : ℝ) * _ = _
            rw [Real.coe_toNNReal _ hlat_pos.le, ht0]
            simp only [zero_mul, add_zero]
            ring
          have hsum_eq : ∑ r : Fin R, levelPenalty (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r)
              = (∑ r : Fin R, levelPenalty c m.targetLatency 0 (L r))
                + (∑ r : Fin R, p.lam r * L r) := by
            simp_rw [hpt_r]; rw [Finset.sum_add_distrib]
          have hqt0 : (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ) = 0 := by
            simp [tiltQuadShift, ht]
          rw [hsum_eq, add_div, hqt0]; linarith
      have hnn1 : ∀ r : Fin R, 0 ≤ levelPenalty (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r) := fun r =>
        levelPenalty_nonneg _ _ le_rfl (hL_nn r)
      have hnn2 : ∀ r : Fin R, 0 ≤ levelPenalty c m.targetLatency 0 (L r) := fun r =>
        levelPenalty_nonneg _ _ le_rfl (hL_nn r)
      have hnn_v : 0 ≤ (c.sync : ℝ) * varFin L :=
        mul_nonneg c.sync.coe_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ =>
            sq_nonneg _) hRpos.le)
      have hnn_off : 0 ≤ dualQuadPen c p.lam + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ) :=
        add_nonneg (dualQuadPen_nonneg c p.lam)
          (div_nonneg (Finset.sum_nonneg fun _ _ => tiltQuadShift_nonneg c _) hRpos.le)
      have hnn_s2 : 0 ≤ (∑ r : Fin R, levelPenalty c m.targetLatency 0 (L r)) / (R : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun r _ => hnn2 r) hRpos.le
      have hL_rew : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
          = ENNReal.ofReal ((∑ r : Fin R, levelPenalty (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r)) / (R : ℝ)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => hnn1 r), hRinv_eq,
          ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
      have hR_rew : (R : ℝ≥0∞)⁻¹
          * ∑ r : Fin R, ENNReal.ofReal (levelPenalty c m.targetLatency 0 (L r))
          = ENNReal.ofReal ((∑ r : Fin R, levelPenalty c m.targetLatency 0 (L r)) / (R : ℝ)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => hnn2 r), hRinv_eq,
          ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
      rw [hL_rew, hR_rew, ← ENNReal.ofReal_add hnn_v hnn_s2,
        ← ENNReal.ofReal_add (add_nonneg hnn_v hnn_s2) hnn_off]
      exact ENNReal.ofReal_le_ofReal hreal
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, remF r s
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
              + (if m.host r = m.sender then
                  ENNReal.ofReal wM_loc * rxXrunRateLower m f r
                else
                  primalRemoteDistAndBlind m f c wM u r s
                    (L r - splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)))
              + ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s)) :=
          mul_le_mul_right (Finset.sum_le_sum fun r _ => hper_r r) _
      _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ENNReal.ofReal (levelPenalty (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) 0 (L r))
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then
                  ENNReal.ofReal wM_loc * rxXrunRateLower m f r
                else
                  primalRemoteDistAndBlind m f c wM u r s
                    (L r - splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)))
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s) := by
          simp only [Finset.sum_add_distrib, mul_add]
      _ ≤ (ENNReal.ofReal ((c.sync : ℝ) * varFin L)
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (levelPenalty c m.targetLatency 0 (L r))
            + ENNReal.ofReal (dualQuadPen c p.lam
                + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ)))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then
                  ENNReal.ofReal wM_loc * rxXrunRateLower m f r
                else
                  primalRemoteDistAndBlind m f c wM u r s
                    (L r - splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s) :=
          add_le_add (add_le_add hlvl_dual le_rfl) le_rfl
      _ = _ := by
          simp only [Finset.sum_add_distrib, mul_add]
          ring
  -- Integrate `hpt` over `splitPrior m`!
  have hlhs_eq : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then ENNReal.ofReal (wM_loc - deduct p.lam) * rxXrunRateLower m f r
         else tiltedRemoteLevelFloorUncapped m f (tiltedWeights c (p.lam r))
           (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
           u p.αBlind (p.wBlind r) p.kBlind r)
      ≤ ∫⁻ s, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, remF r s ∂(splitPrior m) := by
    have hle_sum : ∀ (S : Finset (Fin R)) (g : Fin R → (Edge H → ℝ) → ℝ≥0∞),
        ∑ r ∈ S, ∫⁻ s, g r s ∂(splitPrior m) ≤ ∫⁻ s, ∑ r ∈ S, g r s ∂(splitPrior m) := by
      intro S g
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a S ha ih =>
        rw [Finset.sum_cons]; simp_rw [Finset.sum_cons]
        exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne)]
    refine mul_le_mul_right ((Finset.sum_le_sum fun r _ => ?_).trans (hle_sum Finset.univ remF)) _
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr]; dsimp only [remF]; simp_rw [ite_eq_left hr]
      rw [lintegral_const, measure_univ, mul_one]
    · rw [ite_eq_right hr]; unfold tiltedRemoteLevelFloorUncapped; rw [ite_eq_right hr]
      dsimp only [remF]; simp_rw [ite_eq_right hr]; exact le_rfl
  have hrhs_int : ∫⁻ s, (coupledPrimalAt m f c wM wM_loc u s
          + ENNReal.ofReal (dualQuadPen c p.lam
              + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s))
        ∂(splitPrior m)
      = coupledPrimalFloor m f c wM wM_loc u
        + (ENNReal.ofReal (dualQuadPen c p.lam
              + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r) := by
    have hm_b : Measurable fun s : Edge H → ℝ =>
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
        ENNReal.measurable_ofReal.comp (measurable_blindBudgetRateAt m f u p.αBlind (p.wBlind r)
          p.kBlind r))
    have hsum_b : ∫⁻ s, (∑ r : Fin R,
          ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s))
          ∂(splitPrior m)
        = ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r :=
      lintegral_finsetSum Finset.univ
        (f := fun r s =>
            ENNReal.ofReal (blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r s))
        fun r _ => ENNReal.measurable_ofReal.comp
          (measurable_blindBudgetRateAt m f u p.αBlind (p.wBlind r) p.kBlind r)
    rw [lintegral_add_right _ hm_b, lintegral_add_right _ measurable_const,
      lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne), hsum_b, add_assoc]
    rfl
  refine hlhs_eq.trans ((lintegral_mono_ae ?_).trans_eq hrhs_int)
  filter_upwards [ae_fiberZ_pos_lt_top m f] with s hs using hpt s hs.1

theorem coupledLevelAndRxFloorUncapped_le_primal [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {wM wM_loc u C_lvl : ℝ}
    (hR : 0 < R) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) :
    coupledLevelAndRxFloorUncapped m f c wM wM_loc u C_lvl
      ≤ coupledPrimalFloor m f c wM wM_loc u :=
  iSup₂_le fun _ hp =>
    coupledStage23ForParamUncapped_le_primal m f c hR hpos
      (fun lam => coupledUnplMissWeight_nonneg m c hu1 hC lam) hp

theorem coupledLevelAndRxFloor_le_primal [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {wM wM_loc u C_lvl : ℝ}
    (hR : 0 < R) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) :
    coupledLevelAndRxFloor m f c wM wM_loc u C_lvl
      ≤ coupledPrimalFloor m f c wM wM_loc u := by
  refine (iSup₂_mono fun p _ => ?_).trans
    (coupledLevelAndRxFloorUncapped_le_primal m f c hR hu1 hC hpos)
  unfold coupledStage23ForParam coupledStage23ForParamUncapped
  dsimp only
  refine tsub_le_tsub_right (mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _) _
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    unfold tiltedRemoteLevelFloor tiltedRemoteLevelFloorUncapped
    rw [ite_eq_right hr, ite_eq_right hr]
    refine lintegral_mono fun s => add_le_add (add_le_add
      (mul_le_mul_right (iInf_mono fun B => iInf_mono fun _ =>
        add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl) le_rfl) _)
      (mul_le_mul_right (iInf_mono fun B => iInf_mono fun _ =>
        add_le_add (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl)
          le_rfl) le_rfl) _))
      (mul_le_mul_right (iInf_mono fun B => iInf_mono fun _ =>
        add_le_add (add_le_add (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (min_le_left _ _))
          le_rfl) le_rfl) le_rfl) le_rfl) _)

/-- Branch 1 (`lam = 0` + causal 1-RTT blind loss + Stage-1 Bayes): dominates `endToEndLowerFloor`
identically at every finite `m.rate` and every `interiorProb ∈ [0, 1]`. -/
def coupledBranch1Floor [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  interiorProb m f * bayesAsymRisk m f (syncWeights c)
    + ⨆ (p : CoupledParam R)
        (_ : p.lam = 0 ∧ p.Admissible c (effMissedWeightE2E m f c C_lvl u)
          (localMissedWeightE2E m f c u) (fun _ => 0)),
        coupledStage23ForParam m f c (localMissedWeightE2E m f c u) u C_lvl p

/-- Uncapped Branch 1 floor. -/
def coupledBranch1FloorUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  interiorProb m f * bayesAsymRisk m f (syncWeights c)
    + ⨆ (p : CoupledParam R)
        (_ : p.lam = 0 ∧ p.Admissible c (effMissedWeightE2E m f c C_lvl u)
          (localMissedWeightE2E m f c u) (fun _ => 0)),
        coupledStage23ForParamUncapped m f c (localMissedWeightE2E m f c u) u p

/-- Per-parameter Stage 2 + Stage 3 gauge-coupled excess for Branch 2: equals
`interiorProb * coupledStage23ForParam` identically when `p.wBlind = 0`, and captures
simultaneous cross-speaker sync coupling + causal 1-RTT blind loss for all admissible `p`. -/
def coupledBranch2ExtraForParam [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) (p : CoupledParam R) : ℝ≥0∞ :=
  let ded := coupledFiberMissWeight m f c u C_lvl p.lam
  let raw : ℝ≥0∞ :=
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then
        ENNReal.ofReal ((c.missed : ℝ) - ded) * rxXrunRateLower m f r
      else
        tiltedRemoteLevelFloor m f (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r))
          (p.wDist r) (c.discontinuities : ℝ) u C_lvl p.αBlind (p.wBlind r) p.kBlind r
  let quadPen : ℝ≥0∞ :=
    ENNReal.ofReal (dualQuadPen c p.lam + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ))
  let blindPen : ℝ≥0∞ :=
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
  interiorProb m f * raw - (interiorProb m f * quadPen + blindPen)

/-- Uncapped per-parameter Stage 2 + Stage 3 gauge-coupled excess for Branch 2. -/
def coupledBranch2ExtraForParamUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) (p : CoupledParam R) : ℝ≥0∞ :=
  let ded := coupledFiberMissWeight m f c u C_lvl p.lam
  let raw : ℝ≥0∞ :=
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then
        ENNReal.ofReal ((c.missed : ℝ) - ded) * rxXrunRateLower m f r
      else
        tiltedRemoteLevelFloorUncapped m f (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r))
          (p.wDist r) (c.discontinuities : ℝ) u p.αBlind (p.wBlind r) p.kBlind r
  let quadPen : ℝ≥0∞ :=
    ENNReal.ofReal (dualQuadPen c p.lam + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ))
  let blindPen : ℝ≥0∞ :=
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
  interiorProb m f * raw - (interiorProb m f * quadPen + blindPen)

/-- Branch 2 (simultaneous gauge-coupled Bayes asymmetry + cross-speaker `c.sync * varFin`
coupling + causal 1-RTT blind loss, with zero double-counting). -/
def coupledBranch2Floor [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  interiorProb m f * bayesAsymRisk m f (syncWeights c)
    + ⨆ (p : CoupledParam R)
        (_ : p.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
          (coupledFiberMissWeight m f c u C_lvl)),
        coupledBranch2ExtraForParam m f c u C_lvl p

/-- Uncapped Branch 2 floor. -/
def coupledBranch2FloorUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  interiorProb m f * bayesAsymRisk m f (syncWeights c)
    + ⨆ (p : CoupledParam R)
        (_ : p.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
          (coupledFiberMissWeight m f c u C_lvl)),
        coupledBranch2ExtraForParamUncapped m f c u C_lvl p

/-- Branch 3 (full-space cross-speaker `c.sync * varFin` coupling + disturbance + causal 1-RTT
blind loss, with zero `interiorProb` loss). -/
def coupledBranch3Floor [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  coupledLevelAndRxFloor m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u C_lvl

/-- Uncapped Branch 3 floor. -/
def coupledBranch3FloorUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  coupledLevelAndRxFloorUncapped m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u C_lvl

/-- **Coupled End-to-End Lower Bound Floor:** combines all four zero-double-counting branches:
1. `coupledBranch1Floor` (exact monotonicity over `endToEndLowerFloor` + causal 1-RTT blind loss),
2. `coupledBranch2Floor` (simultaneous gauge-coupled Bayes + cross-speaker sync + blind loss),
3. `coupledBranch3Floor` (full-space cross-speaker sync + disturbance + blind loss, no
`interiorProb` loss),
4. `lossCapacityFloor` (unconditional capacity-overload packet-loss floor). -/
def coupledEndToEndFloor [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  max (max (coupledBranch1Floor m f c u C_lvl) (coupledBranch2Floor m f c u C_lvl))
      (max (coupledBranch3Floor m f c u C_lvl) (lossCapacityFloor m f c u))

/-- Uncapped coupled end-to-end lower bound floor. -/
def coupledEndToEndFloorUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  max (max (coupledBranch1FloorUncapped m f c u C_lvl) (coupledBranch2FloorUncapped m f c u C_lvl))
      (max (coupledBranch3FloorUncapped m f c u C_lvl) (lossCapacityFloor m f c u))

/-- Exact monotonicity of `coupledLevelAndRxFloor` over `jointLevelAndRxFloor` at EVERY
finite `m.rate`. -/
theorem jointLevelAndRxFloor_le_coupledLevelAndRxFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {wM wM_loc u C_lvl : ℝ}
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM : 0 ≤ wM) (hwM_loc : 0 ≤ wM_loc) :
    jointLevelAndRxFloor m f c wM wM_loc u C_lvl
      ≤ coupledLevelAndRxFloor m f c wM wM_loc u C_lvl := by
  let p₀ : CoupledParam R :=
    { lam := fun _ => 0, wDist := fun _ => wM, wBlind := fun _ => 0, αBlind := 0, kBlind := 0 }
  have hp₀ : p₀.Admissible c wM wM_loc (coupledUnplMissWeight m c u C_lvl) := by
    refine ⟨admissibleDual_zero c hpos, zero_lt_one, fun _ => hwM, fun _ => le_rfl, fun _ => ?_, ?_⟩
    · rw [coupledUnplMissWeight_zero]; linarith
    · rw [coupledUnplMissWeight_zero]; exact hwM_loc
  refine le_trans ?_ (le_iSup₂_of_le p₀ hp₀ le_rfl)
  unfold coupledStage23ForParam jointLevelAndRxFloor
  dsimp only [p₀]
  rw [coupledUnplMissWeight_zero, sub_zero, dualQuadPen_zero]
  simp only [tiltQuadShift_zero, Finset.sum_const_zero, zero_div, add_zero, ENNReal.ofReal_zero,
    blindBudgetRate_zero_weight, mul_zero, tsub_zero, tiltedWeights_zero, tiltedTarget_zero,
    tiltedRemoteLevelFloor_eq_remoteLevelFloor_zero]
  exact le_rfl

/-- **Exact Monotonicity (`endToEndLowerFloor_le_coupledEndToEndFloor`):**
`coupledEndToEndFloor` dominates `endToEndLowerFloor` identically at EVERY finite `m.rate`
and EVERY `interiorProb ∈ [0, 1]`. -/
theorem endToEndLowerFloor_le_coupledEndToEndFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM : 0 ≤ effMissedWeightE2E m f c C_lvl u) :
    endToEndLowerFloor m f c u C_lvl ≤ coupledEndToEndFloor m f c u C_lvl := by
  refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
  unfold endToEndLowerFloor coupledBranch1Floor
  refine add_le_add le_rfl ?_
  set wM := effMissedWeightE2E m f c C_lvl u
  set wM_loc := localMissedWeightE2E m f c u
  have hwM_loc : 0 ≤ wM_loc := hwM.trans (effMissedWeightE2E_le_local m f c hC hu1)
  let p₀ : CoupledParam R :=
    { lam := fun _ => 0, wDist := fun _ => wM, wBlind := fun _ => 0, αBlind := 0, kBlind := 0 }
  have hp₀ : p₀.lam = 0 ∧ p₀.Admissible c wM wM_loc (fun _ => 0) :=
    ⟨rfl, admissibleDual_zero c hpos, zero_lt_one, fun _ => hwM, fun _ => le_rfl,
      fun _ => by linarith, hwM_loc⟩
  refine le_trans ?_ (le_iSup₂_of_le p₀ hp₀ le_rfl)
  unfold coupledStage23ForParam jointLevelAndRxFloor
  dsimp only [p₀]
  rw [dualQuadPen_zero]
  simp only [tiltQuadShift_zero, Finset.sum_const_zero, zero_div, add_zero, ENNReal.ofReal_zero,
    blindBudgetRate_zero_weight, mul_zero, tsub_zero, tiltedWeights_zero, tiltedTarget_zero,
    tiltedRemoteLevelFloor_eq_remoteLevelFloor_zero]
  exact le_rfl

private theorem strict_tilt_shift_neg (c : Weights) (target C_lvl η ε L₁_hi t_shift L_cap M_lin : ℝ)
    (hC : 0 ≤ C_lvl) (hη : 0 < η) (hε : 0 < ε) (hMlin : 0 < M_lin)
    (hεM : ε * M_lin ≤ η / 4) (hqtη : tiltQuadShift c (-ε) ≤ η / 4)
    (hML1 : 0 ≤ M_lin - (L₁_hi - t_shift)) (hML2 : -(L₁_hi - t_shift) ≤ M_lin)
    (hML3 : L_cap - L₁_hi ≤ M_lin)
    (htilt : ∀ δ ≥ 0, ∀ B ≥ 0,
      levelPenalty (tiltedWeights c (-ε)) (tiltedTarget c target (-ε)) δ B
        = levelPenalty c target δ B + (-ε) * (δ + B - t_shift) + tiltQuadShift c (-ε))
    (hcap : ∀ δ ≥ 0, ∀ B ≥ 0, L_cap < δ + B →
      C_lvl ≤ levelPenalty (tiltedWeights c (-ε)) (tiltedTarget c target (-ε)) δ B)
    (δ₁ : ℝ) (hδ₁0 : 0 ≤ δ₁) (D₁ : ℝ → ℝ≥0∞)
    (hV1_le : (⨅ B ∈ Set.Ici (0 : ℝ),
        (ENNReal.ofReal (min (levelPenalty c target δ₁ B) C_lvl) + D₁ B))
      + ENNReal.ofReal η ≤ ENNReal.ofReal C_lvl)
    (hS1 : ∀ B ≥ 0, L₁_hi < δ₁ + B →
      (⨅ B' ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c target δ₁ B') C_lvl) + D₁ B'))
        + ENNReal.ofReal η
      ≤ ENNReal.ofReal (min (levelPenalty c target δ₁ B) C_lvl) + D₁ B) :
    (⨅ B ∈ Set.Ici (0 : ℝ),
        (ENNReal.ofReal (min (levelPenalty c target δ₁ B) C_lvl) + D₁ B))
      + ENNReal.ofReal (ε * (M_lin - (L₁_hi - t_shift)) + tiltQuadShift c (-ε))
      ≤ (⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty (tiltedWeights c (-ε))
            (tiltedTarget c target (-ε)) δ₁ B) C_lvl) + D₁ B))
        + ENNReal.ofReal (ε * M_lin) := by
  set V₁ := ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c target δ₁ B) C_lvl) + D₁ B)
  set A₁ : ℝ := ε * (M_lin - (L₁_hi - t_shift)) + tiltQuadShift c (-ε)
  have hA₁_nn : 0 ≤ A₁ := add_nonneg (mul_nonneg hε.le hML1) (tiltQuadShift_nonneg c (-ε))
  rw [ENNReal.iInf_add (f := fun B : ℝ => ⨅ (_ : B ∈ Set.Ici (0 : ℝ)),
    (ENNReal.ofReal (min (levelPenalty (tiltedWeights c (-ε))
      (tiltedTarget c target (-ε)) δ₁ B) C_lvl) + D₁ B))]
  refine le_iInf fun B => ?_
  by_cases hB0 : (0 : ℝ) ≤ B
  · have hmem : B ∈ Set.Ici (0 : ℝ) := hB0
    rw [iInf_pos hmem]
    set P₀ := levelPenalty c target δ₁ B
    set P_t := levelPenalty (tiltedWeights c (-ε)) (tiltedTarget c target (-ε)) δ₁ B
    have hP₀_nn : 0 ≤ P₀ := levelPenalty_nonneg c target hδ₁0 hB0
    have hPt_nn : 0 ≤ P_t := levelPenalty_nonneg _ _ hδ₁0 hB0
    rcases le_or_gt C_lvl P_t with hcap_b | huncap_b
    · rw [min_eq_right hcap_b]
      have hA₁_le : A₁ ≤ η + ε * M_lin := by dsimp only [A₁]; nlinarith
      calc V₁ + ENNReal.ofReal A₁
          ≤ V₁ + ENNReal.ofReal (η + ε * M_lin) :=
            add_le_add_right (ENNReal.ofReal_le_ofReal hA₁_le) _
        _ = (V₁ + ENNReal.ofReal η) + ENNReal.ofReal (ε * M_lin) := by
            rw [ENNReal.ofReal_add hη.le (mul_nonneg hε.le hMlin.le), add_assoc]
        _ ≤ ENNReal.ofReal C_lvl + ENNReal.ofReal (ε * M_lin) := add_le_add_left hV1_le _
        _ ≤ ENNReal.ofReal C_lvl + D₁ B + ENNReal.ofReal (ε * M_lin) :=
            add_le_add_left le_self_add _
    · rw [min_eq_left huncap_b.le]
      have hB_cap : δ₁ + B ≤ L_cap := by
        by_contra hgt; exact huncap_b.not_ge (hcap δ₁ hδ₁0 B hB0 (not_le.mp hgt))
      have hid : P_t = P₀ + (-ε) * (δ₁ + B - t_shift) + tiltQuadShift c (-ε) :=
        htilt δ₁ hδ₁0 B hB0
      rcases le_or_gt (δ₁ + B) L₁_hi with hle | hgt
      · have hle_r : min P₀ C_lvl + A₁ ≤ P_t + ε * M_lin := by
          have : min P₀ C_lvl ≤ P₀ := min_le_left _ _
          dsimp only [A₁]; nlinarith
        calc V₁ + ENNReal.ofReal A₁
            ≤ (ENNReal.ofReal (min P₀ C_lvl) + D₁ B) + ENNReal.ofReal A₁ :=
              add_le_add_left (iInf₂_le B hB0) _
          _ = ENNReal.ofReal (min P₀ C_lvl + A₁) + D₁ B := by
              rw [add_right_comm, ← ENNReal.ofReal_add (le_min hP₀_nn hC) hA₁_nn]
          _ ≤ ENNReal.ofReal (P_t + ε * M_lin) + D₁ B :=
              add_le_add_left (ENNReal.ofReal_le_ofReal hle_r) _
          _ = ENNReal.ofReal P_t + D₁ B + ENNReal.ofReal (ε * M_lin) := by
              rw [ENNReal.ofReal_add hPt_nn (mul_nonneg hε.le hMlin.le), add_right_comm]
      · have hle_r : min P₀ C_lvl + A₁ ≤ P_t + ε * M_lin + η := by
          have : min P₀ C_lvl ≤ P₀ := min_le_left _ _
          have : δ₁ + B - L₁_hi ≤ M_lin := by linarith
          dsimp only [A₁]; nlinarith
        have hstep : (V₁ + ENNReal.ofReal A₁) + ENNReal.ofReal η
            ≤ (ENNReal.ofReal P_t + D₁ B + ENNReal.ofReal (ε * M_lin)) + ENNReal.ofReal η := by
          calc (V₁ + ENNReal.ofReal A₁) + ENNReal.ofReal η
              = (V₁ + ENNReal.ofReal η) + ENNReal.ofReal A₁ := by rw [add_right_comm]
            _ ≤ (ENNReal.ofReal (min P₀ C_lvl) + D₁ B) + ENNReal.ofReal A₁ :=
                add_le_add_left (hS1 B hB0 hgt) _
            _ = ENNReal.ofReal (min P₀ C_lvl + A₁) + D₁ B := by
                rw [add_right_comm, ← ENNReal.ofReal_add (le_min hP₀_nn hC) hA₁_nn]
            _ ≤ ENNReal.ofReal (P_t + ε * M_lin + η) + D₁ B :=
                add_le_add_left (ENNReal.ofReal_le_ofReal hle_r) _
            _ = (ENNReal.ofReal P_t + D₁ B + ENNReal.ofReal (ε * M_lin)) + ENNReal.ofReal η := by
                rw [ENNReal.ofReal_add (add_nonneg hPt_nn (mul_nonneg hε.le hMlin.le)) hη.le,
                  ENNReal.ofReal_add hPt_nn (mul_nonneg hε.le hMlin.le)]
                ac_rfl
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hstep
  · have hnot : B ∉ Set.Ici (0 : ℝ) := hB0
    rw [iInf_neg hnot, top_add]; exact le_top

private theorem strict_tilt_shift_pos (c : Weights) (target C_lvl η ε L₂_lo t_shift M_lin : ℝ)
    (hC : 0 ≤ C_lvl) (hη : 0 < η) (hε : 0 < ε) (hMlin : 0 < M_lin)
    (hεM : ε * M_lin ≤ η / 4) (hqtη : tiltQuadShift c ε ≤ η / 4)
    (hML1 : 0 ≤ M_lin + (L₂_lo - t_shift)) (hML2 : L₂_lo - t_shift ≤ M_lin)
    (hML3 : L₂_lo ≤ M_lin)
    (htilt : ∀ δ ≥ 0, ∀ B ≥ 0,
      levelPenalty (tiltedWeights c ε) (tiltedTarget c target ε) δ B
        = levelPenalty c target δ B + ε * (δ + B - t_shift) + tiltQuadShift c ε)
    (δ₂ : ℝ) (hδ₂0 : 0 ≤ δ₂) (D₂ : ℝ → ℝ≥0∞)
    (hV2_le : (⨅ B ∈ Set.Ici (0 : ℝ),
        (ENNReal.ofReal (min (levelPenalty c target δ₂ B) C_lvl) + D₂ B))
      + ENNReal.ofReal η ≤ ENNReal.ofReal C_lvl)
    (hS2 : ∀ B ≥ 0, δ₂ + B < L₂_lo →
      (⨅ B' ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c target δ₂ B') C_lvl) + D₂ B'))
        + ENNReal.ofReal η
      ≤ ENNReal.ofReal (min (levelPenalty c target δ₂ B) C_lvl) + D₂ B) :
    (⨅ B ∈ Set.Ici (0 : ℝ),
        (ENNReal.ofReal (min (levelPenalty c target δ₂ B) C_lvl) + D₂ B))
      + ENNReal.ofReal (ε * (M_lin + (L₂_lo - t_shift)) + tiltQuadShift c ε)
      ≤ (⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty (tiltedWeights c ε)
            (tiltedTarget c target ε) δ₂ B) C_lvl) + D₂ B))
        + ENNReal.ofReal (ε * M_lin) := by
  set V₂ := ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c target δ₂ B) C_lvl) + D₂ B)
  set A₂ : ℝ := ε * (M_lin + (L₂_lo - t_shift)) + tiltQuadShift c ε
  have hA₂_nn : 0 ≤ A₂ := add_nonneg (mul_nonneg hε.le hML1) (tiltQuadShift_nonneg c ε)
  rw [ENNReal.iInf_add (f := fun B : ℝ => ⨅ (_ : B ∈ Set.Ici (0 : ℝ)),
    (ENNReal.ofReal (min (levelPenalty (tiltedWeights c ε)
      (tiltedTarget c target ε) δ₂ B) C_lvl) + D₂ B))]
  refine le_iInf fun B => ?_
  by_cases hB0 : (0 : ℝ) ≤ B
  · have hmem : B ∈ Set.Ici (0 : ℝ) := hB0
    rw [iInf_pos hmem]
    set P₀ := levelPenalty c target δ₂ B
    set P_t := levelPenalty (tiltedWeights c ε) (tiltedTarget c target ε) δ₂ B
    have hP₀_nn : 0 ≤ P₀ := levelPenalty_nonneg c target hδ₂0 hB0
    have hPt_nn : 0 ≤ P_t := levelPenalty_nonneg _ _ hδ₂0 hB0
    rcases le_or_gt C_lvl P_t with hcap_b | huncap_b
    · rw [min_eq_right hcap_b]
      have hA₂_le : A₂ ≤ η + ε * M_lin := by dsimp only [A₂]; nlinarith
      calc V₂ + ENNReal.ofReal A₂
          ≤ V₂ + ENNReal.ofReal (η + ε * M_lin) :=
            add_le_add_right (ENNReal.ofReal_le_ofReal hA₂_le) _
        _ = (V₂ + ENNReal.ofReal η) + ENNReal.ofReal (ε * M_lin) := by
            rw [ENNReal.ofReal_add hη.le (mul_nonneg hε.le hMlin.le), add_assoc]
        _ ≤ ENNReal.ofReal C_lvl + ENNReal.ofReal (ε * M_lin) := add_le_add_left hV2_le _
        _ ≤ ENNReal.ofReal C_lvl + D₂ B + ENNReal.ofReal (ε * M_lin) :=
            add_le_add_left le_self_add _
    · rw [min_eq_left huncap_b.le]
      have hid : P_t = P₀ + ε * (δ₂ + B - t_shift) + tiltQuadShift c ε := htilt δ₂ hδ₂0 B hB0
      rcases le_or_gt L₂_lo (δ₂ + B) with hge | hlt
      · have hle_r : min P₀ C_lvl + A₂ ≤ P_t + ε * M_lin := by
          have : min P₀ C_lvl ≤ P₀ := min_le_left _ _
          dsimp only [A₂]; nlinarith
        calc V₂ + ENNReal.ofReal A₂
            ≤ (ENNReal.ofReal (min P₀ C_lvl) + D₂ B) + ENNReal.ofReal A₂ :=
              add_le_add_left (iInf₂_le B hB0) _
          _ = ENNReal.ofReal (min P₀ C_lvl + A₂) + D₂ B := by
              rw [add_right_comm, ← ENNReal.ofReal_add (le_min hP₀_nn hC) hA₂_nn]
          _ ≤ ENNReal.ofReal (P_t + ε * M_lin) + D₂ B :=
              add_le_add_left (ENNReal.ofReal_le_ofReal hle_r) _
          _ = ENNReal.ofReal P_t + D₂ B + ENNReal.ofReal (ε * M_lin) := by
              rw [ENNReal.ofReal_add hPt_nn (mul_nonneg hε.le hMlin.le), add_right_comm]
      · have hle_r : min P₀ C_lvl + A₂ ≤ P_t + ε * M_lin + η := by
          have : min P₀ C_lvl ≤ P₀ := min_le_left _ _
          have : L₂_lo - (δ₂ + B) ≤ M_lin := by linarith
          dsimp only [A₂]; nlinarith
        have hstep : (V₂ + ENNReal.ofReal A₂) + ENNReal.ofReal η
            ≤ (ENNReal.ofReal P_t + D₂ B + ENNReal.ofReal (ε * M_lin)) + ENNReal.ofReal η := by
          calc (V₂ + ENNReal.ofReal A₂) + ENNReal.ofReal η
              = (V₂ + ENNReal.ofReal η) + ENNReal.ofReal A₂ := by rw [add_right_comm]
            _ ≤ (ENNReal.ofReal (min P₀ C_lvl) + D₂ B) + ENNReal.ofReal A₂ :=
                add_le_add_left (hS2 B hB0 hlt) _
            _ = ENNReal.ofReal (min P₀ C_lvl + A₂) + D₂ B := by
                rw [add_right_comm, ← ENNReal.ofReal_add (le_min hP₀_nn hC) hA₂_nn]
            _ ≤ ENNReal.ofReal (P_t + ε * M_lin + η) + D₂ B :=
                add_le_add_left (ENNReal.ofReal_le_ofReal hle_r) _
            _ = (ENNReal.ofReal P_t + D₂ B + ENNReal.ofReal (ε * M_lin)) + ENNReal.ofReal η := by
                rw [ENNReal.ofReal_add (add_nonneg hPt_nn (mul_nonneg hε.le hMlin.le)) hη.le,
                  ENNReal.ofReal_add hPt_nn (mul_nonneg hε.le hMlin.le)]
                ac_rfl
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hstep
  · have hnot : B ∉ Set.Ici (0 : ℝ) := hB0
    rw [iInf_neg hnot, top_add]; exact le_top

private theorem strict_speaker_int_shift [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {wM u C_lvl μ a b : ℝ}
    {r : Fin R} (hr : m.host r ≠ m.sender)
    (h123 : ∀ s : Edge H → ℝ, (∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) →
      let δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
      (v1Cont m f c wM c.discontinuities u C_lvl r δ + ENNReal.ofReal a
        ≤ tiltedV1Cont m f (tiltedWeights c μ) (tiltedTarget c m.targetLatency μ)
            wM c.discontinuities u C_lvl 0 0 0 r s + ENNReal.ofReal b)
      ∧ (v2Cont m f c wM c.discontinuities u C_lvl r δ + ENNReal.ofReal a
        ≤ tiltedV2Cont m f (tiltedWeights c μ) (tiltedTarget c m.targetLatency μ)
            wM c.discontinuities u C_lvl 0 0 0 r s + ENNReal.ofReal b)
      ∧ (v3Cont m f c wM c.discontinuities u C_lvl r δ + ENNReal.ofReal a
        ≤ tiltedV3Cont m f (tiltedWeights c μ) (tiltedTarget c m.targetLatency μ)
            wM c.discontinuities u C_lvl 0 0 0 r s + ENNReal.ofReal b)) :
    remoteLevelFloor m f c wM c.discontinuities u C_lvl r + ENNReal.ofReal a
      ≤ tiltedRemoteLevelFloor m f (tiltedWeights c μ) (tiltedTarget c m.targetLatency μ)
          wM c.discontinuities u C_lvl 0 0 0 r + ENNReal.ofReal b := by
  rw [← tiltedRemoteLevelFloor_eq_remoteLevelFloor_zero m f c wM c.discontinuities u C_lvl 0 0 r]
  unfold tiltedRemoteLevelFloor; rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
  have hc1 : ENNReal.ofReal a = ∫⁻ _ : Edge H → ℝ, ENNReal.ofReal a ∂splitPrior m := by
    rw [lintegral_const, measure_univ, mul_one]
  have hc2 : ENNReal.ofReal b = ∫⁻ _ : Edge H → ℝ, ENNReal.ofReal b ∂splitPrior m := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [hc1, hc2, ← lintegral_add_right _ measurable_const, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_fiberZ_pos_lt_top m f] with s hs
  obtain ⟨h1, h2, h3⟩ := h123 s hs.1
  rw [tiltedV1Cont_eq_v1Cont_zero, tiltedV2Cont_eq_v2Cont_zero, tiltedV3Cont_eq_v3Cont_zero]
  set p1 := ENNReal.ofReal (1 - hostClearProb m f r)
  set p2 := ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
  set p3 := ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
  have hp123 : p1 + p2 + p3 = 1 := by
    have hh0 : 0 ≤ hostClearProb m f r := (hostClearProb_pos m f r).le
    have hh1 : hostClearProb m f r ≤ 1 := hostClearProb_le_one m f r
    have hl0 : 0 ≤ linkIdleProb m f r := (linkIdleProb_pos m f r).le
    have hl1 : linkIdleProb m f r ≤ 1 := linkIdleProb_le_one m f r
    rw [← ENNReal.ofReal_add (by linarith) (mul_nonneg hh0 (by linarith)),
      ← ENNReal.ofReal_add (by nlinarith) (mul_nonneg hh0 hl0)]
    convert ENNReal.ofReal_one using 2; ring
  have hsum := add_le_add (add_le_add (mul_le_mul_right h1 p1) (mul_le_mul_right h2 p2))
    (mul_le_mul_right h3 p3)
  simp only [mul_add] at hsum
  have hfac : ∀ x : ℝ≥0∞, p1 * x + p2 * x + p3 * x = x := fun x => by
    rw [← add_mul, ← add_mul, hp123, one_mul]
  set v1 := v1Cont m f c wM c.discontinuities u C_lvl r
    (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r))
  set v2 := v2Cont m f c wM c.discontinuities u C_lvl r
    (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r))
  set v3 := v3Cont m f c wM c.discontinuities u C_lvl r
    (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r))
  set t1 := tiltedV1Cont m f (tiltedWeights c μ) (tiltedTarget c m.targetLatency μ)
    wM c.discontinuities u C_lvl 0 0 0 r s
  set t2 := tiltedV2Cont m f (tiltedWeights c μ) (tiltedTarget c m.targetLatency μ)
    wM c.discontinuities u C_lvl 0 0 0 r s
  set t3 := tiltedV3Cont m f (tiltedWeights c μ) (tiltedTarget c m.targetLatency μ)
    wM c.discontinuities u C_lvl 0 0 0 r s
  calc p1 * v1 + p2 * v2 + p3 * v3 + ENNReal.ofReal a
      = p1 * v1 + p2 * v2 + p3 * v3
        + (p1 * ENNReal.ofReal a + p2 * ENNReal.ofReal a + p3 * ENNReal.ofReal a) := by
          rw [hfac (ENNReal.ofReal a)]
    _ = (p1 * v1 + p1 * ENNReal.ofReal a) + (p2 * v2 + p2 * ENNReal.ofReal a)
        + (p3 * v3 + p3 * ENNReal.ofReal a) := by ac_rfl
    _ ≤ (p1 * t1 + p1 * ENNReal.ofReal b) + (p2 * t2 + p2 * ENNReal.ofReal b)
        + (p3 * t3 + p3 * ENNReal.ofReal b) := hsum
    _ = p1 * t1 + p2 * t2 + p3 * t3
        + (p1 * ENNReal.ofReal b + p2 * ENNReal.ofReal b + p3 * ENNReal.ofReal b) := by ac_rfl
    _ = p1 * t1 + p2 * t2 + p3 * t3 + ENNReal.ofReal b := by rw [hfac (ENNReal.ofReal b)]

private theorem strict_coupled_real_gain {R : ℕ} (c : Weights)
    {w_min J0 gap L_sc Δ₀ syncC ded_den Q_coef ε ded avgQt dualQ : ℝ}
    (hRpos : (0 : ℝ) < R) (hsync : 0 < (c.sync : ℝ)) (hwm : 0 < w_min)
    (hJ0 : 0 ≤ J0) (hgap : 0 < gap) (hLsc : 0 ≤ L_sc) (hΔ₀ : 0 < Δ₀) (hSyncC : 0 ≤ syncC)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hded_eq : ded = 2 * syncC * L_sc * Δ₀ * ε + 2 * syncC * Δ₀ * tiltQuadShift c ε)
    (hded_half : ded ≤ w_min / 2)
    (hded_den : ded_den = 2 * syncC * (L_sc + 1) * Δ₀
      + (if 0 < (c.tracking : ℝ) then syncC * Δ₀ / (2 * (c.tracking : ℝ)) else 0) + 1)
    (hQ_eq : Q_coef = 1 / (2 * (R : ℝ) * (c.sync : ℝ))
      + (if 0 < (c.tracking : ℝ) then
          syncC * Δ₀ * J0 / (2 * (c.tracking : ℝ) * w_min)
          + 1 / (4 * (R : ℝ) * (c.tracking : ℝ))
        else 0)
      + (ded_den / w_min) * gap + 1)
    (hdual_eq : dualQ = (1 / (2 * (R : ℝ) * (c.sync : ℝ))) * ε ^ 2)
    (havg_eq : avgQt = 2 * tiltQuadShift c ε / (R : ℝ))
    (hslope : 2 * syncC * L_sc * Δ₀ * J0 / w_min < gap)
    (hε_sl : ε ≤ (gap - 2 * syncC * L_sc * Δ₀ * J0 / w_min) / (4 * Q_coef)) :
    J0 + (dualQ + avgQt) < (1 - ded / w_min) * (J0 + (ε * gap + avgQt)) := by
  set slope := 2 * syncC * L_sc * Δ₀ * J0 / w_min
  set slack := gap - slope
  have hslack : 0 < slack := sub_pos.mpr hslope
  have havg_nn : 0 ≤ avgQt := by
    rw [havg_eq]; exact div_nonneg (mul_nonneg zero_le_two (tiltQuadShift_nonneg c ε)) hRpos.le
  have hQ_pos : 0 < Q_coef := by
    rw [hQ_eq]
    have h1 : 0 < 1 / (2 * (R : ℝ) * (c.sync : ℝ)) := by positivity
    have h2 : 0 ≤ (if 0 < (c.tracking : ℝ) then
        syncC * Δ₀ * J0 / (2 * (c.tracking : ℝ) * w_min) + 1 / (4 * (R : ℝ) * (c.tracking : ℝ))
      else 0) := by split_ifs with ht <;> [positivity; exact le_rfl]
    have hd_nn : 0 ≤ ded_den := by
      rw [hded_den]
      have : 0 ≤ (if 0 < (c.tracking : ℝ) then syncC * Δ₀ / (2 * (c.tracking : ℝ)) else 0) := by
        split_ifs with ht <;> [positivity; exact le_rfl]
      positivity
    have h3 : 0 ≤ ded_den / w_min * gap := by positivity
    linarith
  have hqt_J0 : 2 * syncC * Δ₀ * tiltQuadShift c ε / w_min * J0
      ≤ (if 0 < (c.tracking : ℝ) then syncC * Δ₀ * J0 / (2 * (c.tracking : ℝ) * w_min) else 0)
        * ε ^ 2 := by
    unfold tiltQuadShift; split_ifs with ht
    · have : 2 * syncC * Δ₀ * (ε ^ 2 / (4 * (c.tracking : ℝ))) / w_min * J0
          = syncC * Δ₀ * J0 / (2 * (c.tracking : ℝ) * w_min) * ε ^ 2 := by
        field_simp [ht.ne', hwm.ne']; ring
      linarith
    · simp
  have hded_avgQt : ded / w_min * avgQt
      ≤ (if 0 < (c.tracking : ℝ) then 1 / (4 * (R : ℝ) * (c.tracking : ℝ)) else 0) * ε ^ 2 := by
    have h1 : ded / w_min ≤ 1 / 2 := (div_le_iff₀ hwm).mpr (by linarith)
    have h2 : ded / w_min * avgQt ≤ (1 / 2) * avgQt := mul_le_mul_of_nonneg_right h1 havg_nn
    rw [havg_eq] at h2 ⊢; unfold tiltQuadShift at h2 ⊢; split_ifs at h2 ⊢ with ht
    · have h3 : (1 / 2) * (2 * (ε ^ 2 / (4 * (c.tracking : ℝ))) / (R : ℝ))
          = 1 / (4 * (R : ℝ) * (c.tracking : ℝ)) * ε ^ 2 := by field_simp [ht.ne', hRpos.ne']
      linarith
    · simp at h2 ⊢
  have hded_gap : ded / w_min * (ε * gap) ≤ (ded_den / w_min * gap) * ε ^ 2 := by
    have hqt_le : 2 * syncC * Δ₀ * tiltQuadShift c ε
        ≤ (if 0 < (c.tracking : ℝ) then syncC * Δ₀ / (2 * (c.tracking : ℝ)) else 0) * ε := by
      unfold tiltQuadShift; split_ifs with ht
      · have hsq : ε ^ 2 ≤ ε := by nlinarith
        have hc : 0 ≤ syncC * Δ₀ / (2 * (c.tracking : ℝ)) := by positivity
        have hrew : 2 * syncC * Δ₀ * (ε ^ 2 / (4 * (c.tracking : ℝ)))
            = (syncC * Δ₀ / (2 * (c.tracking : ℝ))) * ε ^ 2 := by field_simp [ht.ne']; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hsq hc
      · simp
    have hded_le : ded ≤ ded_den * ε := by
      rw [hded_eq, hded_den]; have : 0 ≤ syncC * Δ₀ := mul_nonneg hSyncC hΔ₀.le; nlinarith
    have hdiv : ded / w_min ≤ (ded_den / w_min) * ε := by
      have := div_le_div_of_nonneg_right hded_le hwm.le
      linarith [show ded_den * ε / w_min = ded_den / w_min * ε by ring]
    have h3 := mul_le_mul_of_nonneg_right hdiv (mul_nonneg hε0.le hgap.le)
    linarith [show ded_den / w_min * ε * (ε * gap) = ded_den / w_min * gap * ε ^ 2 by ring]
  have hQ_bound : dualQ + 2 * syncC * Δ₀ * tiltQuadShift c ε / w_min * J0
      + ded / w_min * avgQt + ded / w_min * (ε * gap) ≤ Q_coef * ε ^ 2 := by
    have hsplit_if : (if 0 < (c.tracking : ℝ) then
          syncC * Δ₀ * J0 / (2 * (c.tracking : ℝ) * w_min) + 1 / (4 * (R : ℝ) * (c.tracking : ℝ))
        else 0)
        = (if 0 < (c.tracking : ℝ) then syncC * Δ₀ * J0 / (2 * (c.tracking : ℝ) * w_min) else 0)
          + (if 0 < (c.tracking : ℝ) then 1 / (4 * (R : ℝ) * (c.tracking : ℝ)) else 0) := by
      split_ifs <;> ring
    rw [hQ_eq, hsplit_if, hdual_eq]; nlinarith [sq_nonneg ε]
  have hQ_small : Q_coef * ε ^ 2 ≤ (slack / 4) * ε := by
    have h1 : Q_coef * ε ≤ slack / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Q_coef)).mp hε_sl; linarith
    nlinarith
  have hlin_id : ded / w_min * J0
      = slope * ε + 2 * syncC * Δ₀ * tiltQuadShift c ε / w_min * J0 := by
    rw [hded_eq]; dsimp only [slope]; ring
  have hexp_diff : (1 - ded / w_min) * (J0 + (ε * gap + avgQt)) - (J0 + (dualQ + avgQt))
      = ε * slack - (dualQ + 2 * syncC * Δ₀ * tiltQuadShift c ε / w_min * J0
        + ded / w_min * avgQt + ded / w_min * (ε * gap)) := by
    have h1 : (1 - ded / w_min) * (J0 + (ε * gap + avgQt)) - (J0 + (dualQ + avgQt))
        = ε * gap - ded / w_min * J0 - ded / w_min * (ε * gap) - ded / w_min * avgQt - dualQ := by
      ring
    rw [h1, hlin_id]; dsimp only [slack]; ring
  nlinarith [mul_pos hε0 hslack]

private theorem strict_speaker_bound [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {wM u C_lvl η μ a b : ℝ}
    {r : Fin R} (hr : m.host r ≠ m.sender) {P : ℝ → ℝ → Prop}
    (hshift : ∀ (δ : ℝ), 0 ≤ δ → ∀ (D : ℝ → ℝ≥0∞),
      (⨅ B ∈ Set.Ici (0 : ℝ), (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
        + D B)) + ENNReal.ofReal η ≤ ENNReal.ofReal C_lvl →
      (∀ B ≥ 0, P δ B →
        (⨅ B' ∈ Set.Ici (0 : ℝ), (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B') C_lvl)
          + D B')) + ENNReal.ofReal η
        ≤ ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl) + D B) →
      (⨅ B ∈ Set.Ici (0 : ℝ), (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
        + D B)) + ENNReal.ofReal a
      ≤ (⨅ B ∈ Set.Ici (0 : ℝ), (ENNReal.ofReal (min (levelPenalty (tiltedWeights c μ)
          (tiltedTarget c m.targetLatency μ) δ B) C_lvl) + D B)) + ENNReal.ofReal b)
    (hcap : ∀ s : Edge H → ℝ, (∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) →
      v3Cont m f c wM c.discontinuities u C_lvl r
        (splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r))
      + ENNReal.ofReal η ≤ ENNReal.ofReal C_lvl)
    (hsep : ∀ s : Edge H → ℝ, (∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) → ∀ B ≥ 0,
      let δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
      P δ B →
        v1Cont m f c wM c.discontinuities u C_lvl r δ + ENNReal.ofReal η
          ≤ ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
            + hostDisturbanceRaw m f wM c.discontinuities u r B
        ∧ v2Cont m f c wM c.discontinuities u C_lvl r δ + ENNReal.ofReal η
          ≤ ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
            + hostDisturbanceRaw m f wM c.discontinuities u r B
            + linkSlowDisturbanceRaw m f wM c.discontinuities u r B
        ∧ v3Cont m f c wM c.discontinuities u C_lvl r δ + ENNReal.ofReal η
          ≤ ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
            + hostDisturbanceRaw m f wM c.discontinuities u r B
            + linkSlowDisturbanceRaw m f wM c.discontinuities u r B
            + jitterDisturbanceRaw m f wM c.discontinuities u r B) :
    remoteLevelFloor m f c wM c.discontinuities u C_lvl r + ENNReal.ofReal a
      ≤ tiltedRemoteLevelFloor m f (tiltedWeights c μ) (tiltedTarget c m.targetLatency μ)
          wM c.discontinuities u C_lvl 0 0 0 r + ENNReal.ofReal b := by
  refine strict_speaker_int_shift m f c hr fun s hs => ?_
  set δ := splitFromEdge s m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  have hδ0 : 0 ≤ δ :=
    mul_nonneg (splitFromEdge_mem_Ioo hs m.sender (m.host r)).1.le (f.roundTrip_pos _ _).le
  have hv12 := v1Cont_le_v2Cont m f c wM c.discontinuities u C_lvl r δ
  have hv23 := v2Cont_le_v3Cont m f c wM c.discontinuities u C_lvl r δ
  have hcap3 := hcap s hs
  have ht1 : tiltedV1Cont m f (tiltedWeights c μ) (tiltedTarget c m.targetLatency μ)
      wM c.discontinuities u C_lvl 0 0 0 r s
      = ⨅ B ∈ Set.Ici (0 : ℝ), (ENNReal.ofReal (min (levelPenalty (tiltedWeights c μ)
          (tiltedTarget c m.targetLatency μ) δ B) C_lvl)
        + hostDisturbanceRaw m f wM c.discontinuities u r B) :=
    iInf_congr fun B => iInf_congr fun _ => by rw [blindStepCost_zero_weight, add_zero]
  have ht2 : tiltedV2Cont m f (tiltedWeights c μ) (tiltedTarget c m.targetLatency μ)
      wM c.discontinuities u C_lvl 0 0 0 r s
      = ⨅ B ∈ Set.Ici (0 : ℝ), (ENNReal.ofReal (min (levelPenalty (tiltedWeights c μ)
          (tiltedTarget c m.targetLatency μ) δ B) C_lvl)
        + (hostDisturbanceRaw m f wM c.discontinuities u r B
          + linkSlowDisturbanceRaw m f wM c.discontinuities u r B)) :=
    iInf_congr fun B => iInf_congr fun _ => by rw [blindStepCost_zero_weight, add_zero, add_assoc]
  have ht3 : tiltedV3Cont m f (tiltedWeights c μ) (tiltedTarget c m.targetLatency μ)
      wM c.discontinuities u C_lvl 0 0 0 r s
      = ⨅ B ∈ Set.Ici (0 : ℝ), (ENNReal.ofReal (min (levelPenalty (tiltedWeights c μ)
          (tiltedTarget c m.targetLatency μ) δ B) C_lvl)
        + (hostDisturbanceRaw m f wM c.discontinuities u r B
          + linkSlowDisturbanceRaw m f wM c.discontinuities u r B
          + jitterDisturbanceRaw m f wM c.discontinuities u r B)) :=
    iInf_congr fun B => iInf_congr fun _ => by rw [blindStepCost_zero_weight, add_zero]; ac_rfl
  have hv2_eq : v2Cont m f c wM c.discontinuities u C_lvl r δ
      = ⨅ B ∈ Set.Ici (0 : ℝ), (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
        + (hostDisturbanceRaw m f wM c.discontinuities u r B
          + linkSlowDisturbanceRaw m f wM c.discontinuities u r B)) :=
    iInf_congr fun B => iInf_congr fun _ => add_assoc _ _ _
  have hv3_eq : v3Cont m f c wM c.discontinuities u C_lvl r δ
      = ⨅ B ∈ Set.Ici (0 : ℝ), (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
        + (hostDisturbanceRaw m f wM c.discontinuities u r B
          + linkSlowDisturbanceRaw m f wM c.discontinuities u r B
          + jitterDisturbanceRaw m f wM c.discontinuities u r B)) :=
    iInf_congr fun B => iInf_congr fun _ => by ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [ht1]
    exact hshift δ hδ0 _ ((add_le_add_left (hv12.trans hv23) _).trans hcap3)
      (fun B hB hp => (hsep s hs B hB hp).1)
  · rw [ht2, hv2_eq]
    exact hshift δ hδ0 _ (hv2_eq ▸ (add_le_add_left hv23 _).trans hcap3)
      (fun B hB hp => by rw [← hv2_eq, ← add_assoc]; exact (hsep s hs B hB hp).2.1)
  · rw [ht3, hv3_eq]
    exact hshift δ hδ0 _ (hv3_eq ▸ hcap3)
      (fun B hB hp => by rw [← hv3_eq, ← add_assoc, ← add_assoc]; exact (hsep s hs B hB hp).2.2)

private theorem strict_combine_and_scale [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights)
    {wM wM_loc u C_lvl ε L₁_hi L₂_lo t_shift M_lin ded γ : ℝ}
    (hR : 0 < R) (hu1 : u < 1) (hε0 : 0 < ε) (hL12 : L₁_hi < L₂_lo) (hMlin : 0 < M_lin)
    (hA1_nn : 0 ≤ ε * (M_lin - (L₁_hi - t_shift)) + tiltQuadShift c (-ε))
    (hA2_nn : 0 ≤ ε * (M_lin + (L₂_lo - t_shift)) + tiltQuadShift c ε)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ_loc : γ * wM_loc ≤ wM_loc - ded)
    {r₁ r₂ : Fin R} (hr_ne : r₁ ≠ r₂)
    (hr₁ : m.host r₁ ≠ m.sender) (hr₂ : m.host r₂ ≠ m.sender)
    (hr1_int : remoteLevelFloor m f c wM c.discontinuities u C_lvl r₁
          + ENNReal.ofReal (ε * (M_lin - (L₁_hi - t_shift)) + tiltQuadShift c (-ε))
        ≤ tiltedRemoteLevelFloor m f (tiltedWeights c (-ε)) (tiltedTarget c m.targetLatency (-ε))
            wM c.discontinuities u C_lvl 0 0 0 r₁ + ENNReal.ofReal (ε * M_lin))
    (hr2_int : remoteLevelFloor m f c wM c.discontinuities u C_lvl r₂
          + ENNReal.ofReal (ε * (M_lin + (L₂_lo - t_shift)) + tiltQuadShift c ε)
        ≤ tiltedRemoteLevelFloor m f (tiltedWeights c ε) (tiltedTarget c m.targetLatency ε)
            wM c.discontinuities u C_lvl 0 0 0 r₂ + ENNReal.ofReal (ε * M_lin)) :
    let lam : Fin R → ℝ := fun r => if r = r₁ then -ε else if r = r₂ then ε else 0
    ENNReal.ofReal γ * (jointLevelAndRxFloor m f c wM wM_loc u C_lvl
        + ENNReal.ofReal (ε * ((L₂_lo - L₁_hi) / (R : ℝ)) + 2 * tiltQuadShift c ε / (R : ℝ)))
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if m.host r = m.sender then ENNReal.ofReal (wM_loc - ded) * rxXrunRateLower m f r
          else tiltedRemoteLevelFloor m f (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) (γ
                * wM) c.discontinuities u C_lvl 0 0 0 r := by
  classical
  dsimp only
  set lam : Fin R → ℝ := fun r => if r = r₁ then -ε else if r = r₂ then ε else 0
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hqt_symm : tiltQuadShift c (-ε) = tiltQuadShift c ε := by
    unfold tiltQuadShift; split_ifs <;> ring
  have hr12_comb : remoteLevelFloor m f c wM c.discontinuities u C_lvl r₁
        + remoteLevelFloor m f c wM c.discontinuities u C_lvl r₂
        + ENNReal.ofReal (ε * (L₂_lo - L₁_hi) + 2 * tiltQuadShift c ε)
      ≤ tiltedRemoteLevelFloor m f (tiltedWeights c (-ε)) (tiltedTarget c m.targetLatency (-ε))
          wM c.discontinuities u C_lvl 0 0 0 r₁
        + tiltedRemoteLevelFloor m f (tiltedWeights c ε) (tiltedTarget c m.targetLatency ε)
          wM c.discontinuities u C_lvl 0 0 0 r₂ := by
    have hsum := add_le_add hr1_int hr2_int
    have hadd_arg : (ε * (M_lin - (L₁_hi - t_shift)) + tiltQuadShift c (-ε))
        + (ε * (M_lin + (L₂_lo - t_shift)) + tiltQuadShift c ε)
        = (ε * (L₂_lo - L₁_hi) + 2 * tiltQuadShift c ε) + 2 * (ε * M_lin) := by
      rw [hqt_symm]; ring
    have hadd_nn : 0 ≤ ε * (L₂_lo - L₁_hi) + 2 * tiltQuadShift c ε := by
      have := tiltQuadShift_nonneg c ε; nlinarith
    have h1 : ENNReal.ofReal (ε * (M_lin - (L₁_hi - t_shift)) + tiltQuadShift c (-ε))
        + ENNReal.ofReal (ε * (M_lin + (L₂_lo - t_shift)) + tiltQuadShift c ε)
        = ENNReal.ofReal (ε * (L₂_lo - L₁_hi) + 2 * tiltQuadShift c ε)
          + ENNReal.ofReal (2 * (ε * M_lin)) := by
      rw [← ENNReal.ofReal_add hA1_nn hA2_nn, hadd_arg,
        ENNReal.ofReal_add hadd_nn (by positivity)]
    have h2 : ENNReal.ofReal (ε * M_lin) + ENNReal.ofReal (ε * M_lin)
        = ENNReal.ofReal (2 * (ε * M_lin)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hε0.le hMlin.le) (mul_nonneg hε0.le hMlin.le)]
      congr 1; ring
    have hL : (remoteLevelFloor m f c wM c.discontinuities u C_lvl r₁
          + ENNReal.ofReal (ε * (M_lin - (L₁_hi - t_shift)) + tiltQuadShift c (-ε)))
        + (remoteLevelFloor m f c wM c.discontinuities u C_lvl r₂
          + ENNReal.ofReal (ε * (M_lin + (L₂_lo - t_shift)) + tiltQuadShift c ε))
        = (remoteLevelFloor m f c wM c.discontinuities u C_lvl r₁
          + remoteLevelFloor m f c wM c.discontinuities u C_lvl r₂
          + ENNReal.ofReal (ε * (L₂_lo - L₁_hi) + 2 * tiltQuadShift c ε))
          + ENNReal.ofReal (2 * (ε * M_lin)) := by
      calc _ = remoteLevelFloor m f c wM c.discontinuities u C_lvl r₁
            + remoteLevelFloor m f c wM c.discontinuities u C_lvl r₂
            + (ENNReal.ofReal (ε * (M_lin - (L₁_hi - t_shift)) + tiltQuadShift c (-ε))
              + ENNReal.ofReal (ε * (M_lin + (L₂_lo - t_shift)) + tiltQuadShift c ε)) := by ac_rfl
        _ = _ := by rw [h1]; ac_rfl
    have hR' : (tiltedRemoteLevelFloor m f (tiltedWeights c (-ε)) (tiltedTarget c m.targetLatency
        (-ε))
            wM c.discontinuities u C_lvl 0 0 0 r₁ + ENNReal.ofReal (ε * M_lin))
        + (tiltedRemoteLevelFloor m f (tiltedWeights c ε) (tiltedTarget c m.targetLatency ε)
            wM c.discontinuities u C_lvl 0 0 0 r₂ + ENNReal.ofReal (ε * M_lin))
        = (tiltedRemoteLevelFloor m f (tiltedWeights c (-ε)) (tiltedTarget c m.targetLatency (-ε))
            wM c.discontinuities u C_lvl 0 0 0 r₁
          + tiltedRemoteLevelFloor m f (tiltedWeights c ε) (tiltedTarget c m.targetLatency ε)
            wM c.discontinuities u C_lvl 0 0 0 r₂)
          + ENNReal.ofReal (2 * (ε * M_lin)) := by
      calc _ = (tiltedRemoteLevelFloor m f (tiltedWeights c (-ε)) (tiltedTarget c m.targetLatency
          (-ε))
              wM c.discontinuities u C_lvl 0 0 0 r₁
            + tiltedRemoteLevelFloor m f (tiltedWeights c ε) (tiltedTarget c m.targetLatency ε)
              wM c.discontinuities u C_lvl 0 0 0 r₂)
            + (ENNReal.ofReal (ε * M_lin) + ENNReal.ofReal (ε * M_lin)) := by ac_rfl
        _ = _ := by rw [h2]
    rw [hL, hR'] at hsum
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum
  have hsum_all : (∑ r : Fin R,
        if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
        else remoteLevelFloor m f c wM c.discontinuities u C_lvl r)
        + ENNReal.ofReal (ε * (L₂_lo - L₁_hi) + 2 * tiltQuadShift c ε)
      ≤ ∑ r : Fin R,
        if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
        else tiltedRemoteLevelFloor m f (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) wM c.discontinuities u C_lvl 0 0 0 r := by
    have hsplit : ∀ g : Fin R → ℝ≥0∞,
        ∑ r : Fin R, g r = (g r₁ + g r₂) + ∑ r ∈ Finset.univ \ {r₁, r₂}, g r := fun g => by
      rw [← Finset.sum_pair hr_ne, ← Finset.sum_sdiff (Finset.subset_univ {r₁, r₂}), add_comm]
    rw [hsplit, hsplit]
    have hrest : ∑ r ∈ Finset.univ \ {r₁, r₂},
          (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
            else remoteLevelFloor m f c wM c.discontinuities u C_lvl r)
        = ∑ r ∈ Finset.univ \ {r₁, r₂},
          (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
            else tiltedRemoteLevelFloor m f (tiltedWeights c (lam r))
              (tiltedTarget c m.targetLatency (lam r)) wM c.discontinuities u C_lvl 0 0 0 r) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hr
      by_cases hloc : m.host r = m.sender
      · rw [ite_eq_left hloc, ite_eq_left hloc]
      · rw [ite_eq_right hloc, ite_eq_right hloc]
        have hl0 : lam r = 0 := by dsimp only [lam]; rw [ite_eq_right hr.1, ite_eq_right hr.2]
        rw [hl0, tiltedWeights_zero, tiltedTarget_zero,
            tiltedRemoteLevelFloor_eq_remoteLevelFloor_zero]
    rw [ite_eq_right hr₁, ite_eq_right hr₂, ite_eq_right hr₁, ite_eq_right hr₂, ← hrest,
        add_right_comm]
    have hl1 : lam r₁ = -ε := by dsimp only [lam]; rw [ite_eq_left rfl]
    have hl2 : lam r₂ = ε := by dsimp only [lam]; rw [ite_eq_right hr_ne.symm, ite_eq_left rfl]
    rw [hl1, hl2]; exact add_le_add_left hr12_comb _
  have hS_unscaled : jointLevelAndRxFloor m f c wM wM_loc u C_lvl
        + ENNReal.ofReal (ε * ((L₂_lo - L₁_hi) / (R : ℝ)) + 2 * tiltQuadShift c ε / (R : ℝ))
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
          else tiltedRemoteLevelFloor m f (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) wM c.discontinuities u C_lvl 0 0 0 r := by
    have hmul := mul_le_mul_right hsum_all (R : ℝ≥0∞)⁻¹
    rw [mul_add] at hmul
    have hdiv_arg : (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (ε * (L₂_lo - L₁_hi) + 2 * tiltQuadShift c ε)
        = ENNReal.ofReal (ε * ((L₂_lo - L₁_hi) / (R : ℝ)) + 2 * tiltQuadShift c ε / (R : ℝ)) := by
      have hRinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
      rw [hRinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le)]; congr 1; ring
    simpa only [jointLevelAndRxFloor, hdiv_arg] using hmul
  calc ENNReal.ofReal γ * (jointLevelAndRxFloor m f c wM wM_loc u C_lvl
          + ENNReal.ofReal (ε * ((L₂_lo - L₁_hi) / (R : ℝ)) + 2 * tiltQuadShift c ε / (R : ℝ)))
      ≤ ENNReal.ofReal γ * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
          else tiltedRemoteLevelFloor m f (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) wM c.discontinuities u C_lvl 0 0 0 r) :=
        mul_le_mul_right hS_unscaled _
    _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal γ *
          (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
          else tiltedRemoteLevelFloor m f (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) wM c.discontinuities u C_lvl 0 0 0 r) := by
        rw [mul_left_comm, Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
        by_cases hloc : m.host r = m.sender
        · rw [ite_eq_left hloc, ite_eq_left hloc, ← mul_assoc, ← ENNReal.ofReal_mul hγ0]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hγ_loc) _
        · rw [ite_eq_right hloc, ite_eq_right hloc]
          simpa only [mul_zero, lam] using mul_tiltedRemoteLevelFloor_le m f
            (tiltedWeights c (lam r)) (tiltedTarget c m.targetLatency (lam r))
            (wM := wM) (C_lvl := C_lvl) (α_b := 0) (w_b := 0)
            hγ0 hγ1 c.discontinuities.coe_nonneg hu1 0 r

private theorem strict_J0_ne_top [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {wM wM_loc u C_lvl : ℝ}
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) :
    jointLevelAndRxFloor m f c wM wM_loc u C_lvl ≠ ⊤ := by
  unfold jointLevelAndRxFloor
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')) ?_
  refine ENNReal.sum_ne_top.mpr fun r _ => ?_
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    unfold rxXrunRateLower
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun j _ => ?_)
    have _ := f.deviceJitterLaw_prob (some (m.device r))
    have _ := f.hostPauseLength_prob (m.host r)
    have _ : IsProbabilityMeasure (GenerativeWorld.cellsLaw
        (Real.toNNReal (f.hostPauseRate (m.host r))) (f.hostPauseLength (m.host r))) := by
      unfold GenerativeWorld.cellsLaw; infer_instance
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono fun _ =>
          prob_le_one).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
  · rw [ite_eq_right hr]
    rw [← tiltedRemoteLevelFloor_eq_remoteLevelFloor_zero m f c wM c.discontinuities u C_lvl 0 0 r]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (tiltedRemoteLevelFloor_le_cap m f c m.targetLatency hwM c.discontinuities.coe_nonneg
        hu0 hu1 0 r)

private theorem strict_tilt_identity (c : Weights) (tgt μ δ B : ℝ)
    (hμ : (c.tracking : ℝ) = 0 → -(c.latency : ℝ) < μ) :
    levelPenalty (tiltedWeights c μ) (tiltedTarget c tgt μ) δ B
      = levelPenalty c tgt δ B + μ * (δ + B - (if 0 < (c.tracking : ℝ) then tgt else 0))
        + tiltQuadShift c μ := by
  by_cases ht : 0 < (c.tracking : ℝ)
  · unfold levelPenalty tiltedWeights tiltedTarget tiltQuadShift
    rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht, ite_eq_left ht]
    field_simp [ht.ne']; ring
  · have ht0 : (c.tracking : ℝ) = 0 := le_antisymm (not_lt.mp ht) c.tracking.coe_nonneg
    have hlat_pos : 0 < (c.latency : ℝ) + μ := by linarith only [hμ ht0]
    unfold levelPenalty tiltedWeights tiltedTarget tiltQuadShift
    rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht, ite_eq_right ht]
    change ((Real.toNNReal ((c.latency : ℝ) + μ) : ℝ≥0) : ℝ) * (δ + B)
        + (c.tracking : ℝ) * _ = _
    rw [Real.coe_toNNReal _ hlat_pos.le, ht0]
    simp only [zero_mul, add_zero, sub_zero]; ring

private theorem strict_Lcap_ge (c : Weights) (tgt C_lvl ε L₁_hi L₂_lo μ δ B : ℝ)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) (hC : 0 ≤ C_lvl)
    (hε1 : ε ≤ 1) (hε_lat : ε ≤ if 0 < (c.tracking : ℝ) then 1 else (c.latency : ℝ) / 2)
    (hμ : |μ| ≤ ε) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hgt : (if 0 < (c.tracking : ℝ) then
        |tgt| + 1 / (2 * (c.tracking : ℝ)) + Real.sqrt (C_lvl / (c.tracking : ℝ)) + 1
      else 2 * C_lvl / (c.latency : ℝ) + 1) + |L₁_hi| + |L₂_lo| + 1 < δ + B) :
    C_lvl ≤ levelPenalty (tiltedWeights c μ) (tiltedTarget c tgt μ) δ B := by
  have hμ_lo : -ε ≤ μ := (abs_le.mp hμ).1
  by_cases ht : 0 < (c.tracking : ℝ)
  · rw [ite_eq_left ht] at hgt
    have hL_lb : |tgt| + 1 / (2 * (c.tracking : ℝ))
        + Real.sqrt (C_lvl / (c.tracking : ℝ)) ≤ δ + B := by
      linarith only [hgt, abs_nonneg L₁_hi, abs_nonneg L₂_lo]
    have htgt_le : tiltedTarget c tgt μ ≤ |tgt| + 1 / (2 * (c.tracking : ℝ)) := by
      unfold tiltedTarget; rw [ite_eq_left ht]
      have hdiv : -(1 / (2 * (c.tracking : ℝ))) ≤ μ / (2 * (c.tracking : ℝ)) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [hμ_lo,
            hε1]) (by positivity)
      linarith only [le_abs_self tgt, hdiv]
    have hdiff : Real.sqrt (C_lvl / (c.tracking : ℝ)) ≤ δ + B - tiltedTarget c tgt μ := by
      linarith only [hL_lb, htgt_le]
    have hsq : C_lvl / (c.tracking : ℝ) ≤ (δ + B - tiltedTarget c tgt μ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2
      rwa [Real.sq_sqrt (div_nonneg hC ht.le)] at h1
    have htr : C_lvl ≤ (c.tracking : ℝ) * (δ + B - tiltedTarget c tgt μ) ^ 2 :=
      (div_le_iff₀ ht).mp hsq |> fun h => by linarith only [h]
    unfold levelPenalty tiltedWeights; rw [ite_eq_left ht]
    have hlat_nn : 0 ≤ (c.latency : ℝ) * (δ + B) :=
      mul_nonneg c.latency.coe_nonneg (by linarith only [hδ, hB])
    linarith only [htr, hlat_nn]
  · rw [ite_eq_right ht] at hgt hε_lat
    have ht0 : (c.tracking : ℝ) = 0 := le_antisymm (not_lt.mp ht) c.tracking.coe_nonneg
    have hlat : 0 < (c.latency : ℝ) := hpos.resolve_right ht
    have hL_lb : 2 * C_lvl / (c.latency : ℝ) ≤ δ + B := by
      linarith only [hgt, abs_nonneg L₁_hi, abs_nonneg L₂_lo]
    have hlat_t : (c.latency : ℝ) / 2 ≤ (c.latency : ℝ) + μ := by linarith only [hμ_lo, hε_lat]
    unfold levelPenalty tiltedWeights; rw [ite_eq_right ht]
    change C_lvl ≤ ((Real.toNNReal ((c.latency : ℝ) + μ) : ℝ≥0) : ℝ) * (δ + B) + (c.tracking : ℝ)
        * _
    rw [Real.coe_toNNReal _ (by linarith only [hlat, hlat_t]), ht0, zero_mul, add_zero]
    have h1 : (c.latency : ℝ) / 2 * (2 * C_lvl / (c.latency : ℝ))
        ≤ ((c.latency : ℝ) + μ) * (δ + B) :=
      mul_le_mul hlat_t hL_lb (by positivity) (by linarith only [hlat, hlat_t])
    have h2 : (c.latency : ℝ) / 2 * (2 * C_lvl / (c.latency : ℝ)) = C_lvl :=
      by field_simp [hlat.ne']
    linarith only [h1, h2]

/-- **Strict Improvement (`coupledLevelFloor_strict_gt_decoupled`):**
whenever `2 ≤ R`, `0 < c.sync`, two distinct remote speakers `r₁ ≠ r₂` have strictly separated
decoupled optimal latency bands `L₁_hi < L₂_lo` (with slack `η > 0` below `C_lvl`), and the
`O(1 / m.rate)` unplayed-frame deduction slope is strictly smaller than `(L₂_lo - L₁_hi) / R`,
`coupledLevelAndRxFloor` is **STRICTLY** larger than `jointLevelAndRxFloor`. -/
theorem coupledLevelFloor_strict_gt_decoupled [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {wM wM_loc u C_lvl : ℝ}
    (hR2 : 2 ≤ R) (hsync : 0 < (c.sync : ℝ))
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hwM : 0 < wM) (hwM_loc : 0 < wM_loc)
    {r₁ r₂ : Fin R} (hr_ne : r₁ ≠ r₂)
    (hr₁ : m.host r₁ ≠ m.sender) (hr₂ : m.host r₂ ≠ m.sender)
    {L₁_hi L₂_lo η : ℝ} (hL12 : L₁_hi < L₂_lo) (hη : 0 < η)
    (hcap₁ : ∀ s : Edge H → ℝ, (∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) →
      v3Cont m f c wM c.discontinuities u C_lvl r₁
        (splitFromEdge s m.sender (m.host r₁) * f.roundTrip m.sender (m.host r₁))
      + ENNReal.ofReal η ≤ ENNReal.ofReal C_lvl)
    (hcap₂ : ∀ s : Edge H → ℝ, (∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) →
      v3Cont m f c wM c.discontinuities u C_lvl r₂
        (splitFromEdge s m.sender (m.host r₂) * f.roundTrip m.sender (m.host r₂))
      + ENNReal.ofReal η ≤ ENNReal.ofReal C_lvl)
    (hsep₁ : ∀ s : Edge H → ℝ, (∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) → ∀ B ≥ 0,
      let δ₁ := splitFromEdge s m.sender (m.host r₁) * f.roundTrip m.sender (m.host r₁)
      L₁_hi < δ₁ + B →
        v1Cont m f c wM c.discontinuities u C_lvl r₁ δ₁ + ENNReal.ofReal η
          ≤ ENNReal.ofReal (min (levelPenalty c m.targetLatency δ₁ B) C_lvl)
            + hostDisturbanceRaw m f wM c.discontinuities u r₁ B
        ∧ v2Cont m f c wM c.discontinuities u C_lvl r₁ δ₁ + ENNReal.ofReal η
          ≤ ENNReal.ofReal (min (levelPenalty c m.targetLatency δ₁ B) C_lvl)
            + hostDisturbanceRaw m f wM c.discontinuities u r₁ B
            + linkSlowDisturbanceRaw m f wM c.discontinuities u r₁ B
        ∧ v3Cont m f c wM c.discontinuities u C_lvl r₁ δ₁ + ENNReal.ofReal η
          ≤ ENNReal.ofReal (min (levelPenalty c m.targetLatency δ₁ B) C_lvl)
            + hostDisturbanceRaw m f wM c.discontinuities u r₁ B
            + linkSlowDisturbanceRaw m f wM c.discontinuities u r₁ B
            + jitterDisturbanceRaw m f wM c.discontinuities u r₁ B)
    (hsep₂ : ∀ s : Edge H → ℝ, (∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) → ∀ B ≥ 0,
      let δ₂ := splitFromEdge s m.sender (m.host r₂) * f.roundTrip m.sender (m.host r₂)
      δ₂ + B < L₂_lo →
        v1Cont m f c wM c.discontinuities u C_lvl r₂ δ₂ + ENNReal.ofReal η
          ≤ ENNReal.ofReal (min (levelPenalty c m.targetLatency δ₂ B) C_lvl)
            + hostDisturbanceRaw m f wM c.discontinuities u r₂ B
        ∧ v2Cont m f c wM c.discontinuities u C_lvl r₂ δ₂ + ENNReal.ofReal η
          ≤ ENNReal.ofReal (min (levelPenalty c m.targetLatency δ₂ B) C_lvl)
            + hostDisturbanceRaw m f wM c.discontinuities u r₂ B
            + linkSlowDisturbanceRaw m f wM c.discontinuities u r₂ B
        ∧ v3Cont m f c wM c.discontinuities u C_lvl r₂ δ₂ + ENNReal.ofReal η
          ≤ ENNReal.ofReal (min (levelPenalty c m.targetLatency δ₂ B) C_lvl)
            + hostDisturbanceRaw m f wM c.discontinuities u r₂ B
            + linkSlowDisturbanceRaw m f wM c.discontinuities u r₂ B
            + jitterDisturbanceRaw m f wM c.discontinuities u r₂ B)
    (hrate : 2 * syncMissCoeff u * levelScaleCap m c u C_lvl * (Real.exp m.clockTolerance / m.rate)
        * (jointLevelAndRxFloor m f c wM wM_loc u C_lvl).toReal / min wM wM_loc
      < (L₂_lo - L₁_hi) / (R : ℝ)) :
    jointLevelAndRxFloor m f c wM wM_loc u C_lvl
      < coupledLevelAndRxFloor m f c wM wM_loc u C_lvl := by
  classical
  have hR : 0 < R := by omega
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have hw_min_pos : 0 < min wM wM_loc := lt_min hwM hwM_loc
  set J₀ := jointLevelAndRxFloor m f c wM wM_loc u C_lvl
  have hJ₀_fin : J₀ ≠ ⊤ := strict_J0_ne_top m f c hR hu0 hu1 hwM.le
  set gap : ℝ := (L₂_lo - L₁_hi) / (R : ℝ)
  have hgap_pos : 0 < gap := div_pos (sub_pos.mpr hL12) hRpos
  set L_sc := levelScaleCap m c u C_lvl
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  have hLsc_nn : 0 ≤ L_sc := levelScaleCap_nonneg m c hu1 hC
  have hΔ₀_pos : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  set slope : ℝ := 2 * syncMissCoeff u * L_sc * Δ₀ * J₀.toReal / min wM wM_loc
  have hslope_lt : slope < gap := hrate
  set slack : ℝ := gap - slope
  have hslack_pos : 0 < slack := sub_pos.mpr hslope_lt
  set t_shift : ℝ := if 0 < (c.tracking : ℝ) then m.targetLatency else 0
  set L_cap : ℝ :=
    (if 0 < (c.tracking : ℝ) then
      |m.targetLatency| + 1 / (2 * (c.tracking : ℝ)) + Real.sqrt (C_lvl / (c.tracking : ℝ)) + 1
    else
      2 * C_lvl / (c.latency : ℝ) + 1) + |L₁_hi| + |L₂_lo| + 1
  have hLcap_pos : 0 < L_cap := by
    have h0 : 0 ≤ (if 0 < (c.tracking : ℝ) then
        |m.targetLatency| + 1 / (2 * (c.tracking : ℝ)) + Real.sqrt (C_lvl / (c.tracking : ℝ)) + 1
      else 2 * C_lvl / (c.latency : ℝ) + 1) := by
      split_ifs with ht
      · positivity
      · have hl := hpos.resolve_right ht; positivity
    linarith [abs_nonneg L₁_hi, abs_nonneg L₂_lo]
  set M_lin : ℝ := L_cap + |t_shift| + |L₁_hi| + |L₂_lo| + 1
  have hMlin_pos : 0 < M_lin := by positivity
  -- Choose `ε > 0` small enough for admissibility, separation, non-binding cap, and strict gain!
  set lat_lim : ℝ := if 0 < (c.tracking : ℝ) then 1 else (c.latency : ℝ) / 2
  have hlat_lim_pos : 0 < lat_lim := by
    dsimp only [lat_lim]; split_ifs with ht
    · exact zero_lt_one
    · have hl := hpos.resolve_right ht; linarith
  set q_lim : ℝ := if 0 < (c.tracking : ℝ) then (c.tracking : ℝ) * η else 1
  have hqlim_pos : 0 < q_lim := by
    dsimp only [q_lim]; split_ifs with ht
    · positivity
    · exact zero_lt_one
  set ded_den : ℝ := 2 * syncMissCoeff u * (L_sc + 1) * Δ₀
    + (if 0 < (c.tracking : ℝ) then syncMissCoeff u * Δ₀ / (2 * (c.tracking : ℝ)) else 0) + 1
  have hded_den_pos : 0 < ded_den := by
    have := (syncMissCoeff_pos u).le
    have h2 : 0 ≤ (if 0 < (c.tracking : ℝ) then
        syncMissCoeff u * Δ₀ / (2 * (c.tracking : ℝ)) else 0) := by
      split_ifs with ht
      · positivity
      · exact le_rfl
    positivity
  -- Quadratic coefficient bound for `dualQuadPen` + `deduct(lam)` quadratic term:
  set Q_coef : ℝ := 1 / (2 * (R : ℝ) * (c.sync : ℝ))
    + (if 0 < (c.tracking : ℝ) then
        syncMissCoeff u * Δ₀ * J₀.toReal / (2 * (c.tracking : ℝ) * min wM wM_loc)
        + 1 / (4 * (R : ℝ) * (c.tracking : ℝ))
      else 0)
    + (ded_den / min wM wM_loc) * gap + 1
  have hQ_pos : 0 < Q_coef := by
    have h1 : 0 < 1 / (2 * (R : ℝ) * (c.sync : ℝ)) := by positivity
    have h2 : 0 ≤ (if 0 < (c.tracking : ℝ) then
        syncMissCoeff u * Δ₀ * J₀.toReal / (2 * (c.tracking : ℝ) * min wM wM_loc)
        + 1 / (4 * (R : ℝ) * (c.tracking : ℝ))
      else 0) := by
      split_ifs with ht
      · have := (syncMissCoeff_pos u).le; have := ENNReal.toReal_nonneg (a := J₀); positivity
      · exact le_rfl
    have h3 : 0 ≤ (ded_den / min wM wM_loc) * gap := by positivity
    linarith
  set ε : ℝ := min (min (min lat_lim (min q_lim 1))
      (min (η / (4 * M_lin)) (min wM wM_loc / (2 * ded_den))))
    (slack / (4 * Q_coef))
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min (lt_min hlat_lim_pos (lt_min hqlim_pos zero_lt_one))
      (lt_min (by positivity) (by positivity))) (by positivity)
  have hε_lat : ε ≤ lat_lim :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_qlim : ε ≤ q_lim :=
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_le1 : ε ≤ 1 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε_η : ε ≤ η / (4 * M_lin) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_ded : ε ≤ min wM wM_loc / (2 * ded_den) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_sl : ε ≤ slack / (4 * Q_coef) := min_le_right _ _
  -- Construct the perturbation `lam = (-ε on r₁, +ε on r₂, 0 elsewhere)`:
  let lam : Fin R → ℝ := fun r => if r = r₁ then -ε else if r = r₂ then ε else 0
  have hlam_sum : ∑ r : Fin R, lam r = 0 := by
    have hrew : ∑ r : Fin R, lam r = lam r₁ + lam r₂ := by
      rw [← Finset.sum_subset (s₁ := {r₁, r₂}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hr_ne]
      · intro r _ hrnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
        dsimp only [lam]; rw [ite_eq_right hrnot.1, ite_eq_right hrnot.2]
    rw [hrew]; dsimp only [lam]; rw [ite_eq_left rfl, ite_eq_right hr_ne.symm,
        ite_eq_left rfl]; ring
  have hlam_adm : AdmissibleDual c lam := by
    refine ⟨hlam_sum, fun hs0 => absurd hsync (by linarith), fun ht0 r => ?_⟩
    have hlat : 0 < (c.latency : ℝ) := hpos.resolve_right (by linarith)
    have hε_lt : ε < (c.latency : ℝ) := by
      have : lat_lim = (c.latency : ℝ) / 2 :=
        by dsimp only [lat_lim]; rw [ite_eq_right (by linarith)]
      linarith
    dsimp only [lam]; split_ifs <;> linarith
  have hlam_abs_sum : ∑ r : Fin R, |lam r| = 2 * ε := by
    have hrew : ∑ r : Fin R, |lam r| = |lam r₁| + |lam r₂| := by
      rw [← Finset.sum_subset (s₁ := {r₁, r₂}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hr_ne]
      · intro r _ hrnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
        dsimp only [lam]; rw [ite_eq_right hrnot.1, ite_eq_right hrnot.2, abs_zero]
    rw [hrew]; dsimp only [lam]
    rw [ite_eq_left rfl, ite_eq_right hr_ne.symm, ite_eq_left rfl, abs_neg, abs_of_pos hε_pos]; ring
  have hlam_sq_sum : ∑ r : Fin R, (lam r) ^ 2 = 2 * ε ^ 2 := by
    have hrew : ∑ r : Fin R, (lam r) ^ 2 = (lam r₁) ^ 2 + (lam r₂) ^ 2 := by
      rw [← Finset.sum_subset (s₁ := {r₁, r₂}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hr_ne]
      · intro r _ hrnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
        dsimp only [lam]; rw [ite_eq_right hrnot.1, ite_eq_right hrnot.2]; ring
    rw [hrew]; dsimp only [lam]
    rw [ite_eq_left rfl, ite_eq_right hr_ne.symm, ite_eq_left rfl]; ring
  have hlam_qt_sum : ∑ r : Fin R, tiltQuadShift c (lam r)
      = tiltQuadShift c (-ε) + tiltQuadShift c ε := by
    rw [← Finset.sum_subset (s₁ := {r₁, r₂}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hr_ne]; dsimp only [lam]
      rw [ite_eq_left rfl, ite_eq_right hr_ne.symm, ite_eq_left rfl]
    · intro r _ hrnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
      dsimp only [lam]; rw [ite_eq_right hrnot.1, ite_eq_right hrnot.2, tiltQuadShift_zero]
  have hqt_symm : tiltQuadShift c (-ε) = tiltQuadShift c ε := by
    unfold tiltQuadShift; split_ifs <;> ring
  -- Bound `ded := coupledUnplMissWeight m c u C_lvl lam`:
  set ded : ℝ := coupledUnplMissWeight m c u C_lvl lam
  have hded_eq : ded = 2 * syncMissCoeff u * L_sc * Δ₀ * ε
      + 2 * syncMissCoeff u * Δ₀ * tiltQuadShift c ε := by
    unfold ded coupledUnplMissWeight coupledVarCapAt
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hlam_abs_sum, hlam_qt_sum, hqt_symm, add_zero]
    dsimp only [L_sc, Δ₀]; field_simp [hRpos.ne', m.rate_pos.ne']; ring
  have hded_nn : 0 ≤ ded := coupledUnplMissWeight_nonneg m c hu1 hC lam
  have hded_le_half : ded ≤ min wM wM_loc / 2 := by
    have hqt_le : 2 * syncMissCoeff u * Δ₀ * tiltQuadShift c ε
        ≤ (if 0 < (c.tracking : ℝ) then syncMissCoeff u * Δ₀ / (2 * (c.tracking : ℝ)) else 0)
            * ε := by
      unfold tiltQuadShift; split_ifs with ht
      · have hsq : ε ^ 2 ≤ ε := by nlinarith
        have hc : 0 ≤ syncMissCoeff u * Δ₀ / (2 * (c.tracking : ℝ)) := by
          have := (syncMissCoeff_pos u).le; positivity
        have hrew : 2 * syncMissCoeff u * Δ₀ * (ε ^ 2 / (4 * (c.tracking : ℝ)))
            = (syncMissCoeff u * Δ₀ / (2 * (c.tracking : ℝ))) * ε ^ 2 :=
              by field_simp [ht.ne']; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hsq hc
      · simp
    have h1 : ded ≤ ded_den * ε := by
      rw [hded_eq]; dsimp only [ded_den]
      have hsc_pos : 0 ≤ syncMissCoeff u * Δ₀ := mul_nonneg (syncMissCoeff_pos u).le hΔ₀_pos.le
      nlinarith [hε_pos, hLsc_nn]
    have h2 : ded_den * ε ≤ min wM wM_loc / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ded_den)).mp hε_ded
      linarith
    exact h1.trans h2
  set γ : ℝ := 1 - ded / min wM wM_loc
  have hγ_ge_half : 1 / 2 ≤ γ := by
    dsimp only [γ]
    have : ded / min wM wM_loc ≤ 1 / 2 := (div_le_iff₀ hw_min_pos).mpr (by linarith)
    linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : γ ≤ 1 := by dsimp only [γ]; linarith [div_nonneg hded_nn hw_min_pos.le]
  have hγ_wM : γ * wM + ded ≤ wM := by
    dsimp only [γ]
    have h1 : ded / min wM wM_loc * wM ≥ ded := by
      have hmin : min wM wM_loc ≤ wM := min_le_left _ _
      have := mul_le_mul_of_nonneg_left hmin (div_nonneg hded_nn hw_min_pos.le)
      rwa [div_mul_cancel₀ _ hw_min_pos.ne'] at this
    linarith
  have hγ_loc : γ * wM_loc ≤ wM_loc - ded := by
    dsimp only [γ]
    have h1 : ded / min wM wM_loc * wM_loc ≥ ded := by
      have hmin : min wM wM_loc ≤ wM_loc := min_le_right _ _
      have := mul_le_mul_of_nonneg_left hmin (div_nonneg hded_nn hw_min_pos.le)
      rwa [div_mul_cancel₀ _ hw_min_pos.ne'] at this
    linarith
  -- Admissible parameter bundle `p_ε`:
  let p_ε : CoupledParam R :=
    { lam := lam, wDist := fun _ => γ * wM, wBlind := fun _ => 0, αBlind := 0, kBlind := 0 }
  have hp_adm : p_ε.Admissible c wM wM_loc (coupledUnplMissWeight m c u C_lvl) :=
    ⟨hlam_adm, zero_lt_one, fun _ => mul_nonneg hγ0 hwM.le, fun _ => le_rfl,
      fun _ => by dsimp only [p_ε]; change γ * wM + 0 + ded ≤ wM; linarith,
      by change ded ≤ wM_loc; linarith [min_le_right wM wM_loc]⟩
  -- Pointwise tilted-infimum lower bounds on `r₁` (`-ε`) and `r₂` (`+ε`) at full `wM`!
  have hε_Mlin : ε * M_lin ≤ η / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_lin)).mp hε_η; linarith only [this]
  have hqt_le_η : tiltQuadShift c (-ε) ≤ η / 4 := by
    rw [hqt_symm]; unfold tiltQuadShift; split_ifs with ht
    · have hq : ε ≤ (c.tracking : ℝ) * η := by
        have : q_lim = (c.tracking : ℝ) * η := by dsimp only [q_lim]; rw [ite_eq_left ht]
        linarith only [hε_qlim, this]
      have hsq : ε ^ 2 ≤ (c.tracking : ℝ) * η := by nlinarith only [hε_pos, hε_le1, hq]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (c.tracking : ℝ))]; linarith only [hsq]
    · linarith only [hη]
  have hμ1 : (c.tracking : ℝ) = 0 → -(c.latency : ℝ) < -ε := fun ht0 => by
    have := hlam_adm.2.2 ht0 r₁; dsimp only [lam] at this; rw [ite_eq_left rfl] at this; exact this
  have hμ2 : (c.tracking : ℝ) = 0 → -(c.latency : ℝ) < ε := fun ht0 => by
    have := hlam_adm.2.2 ht0 r₂; dsimp only [lam] at this
    rw [ite_eq_right hr_ne.symm, ite_eq_left rfl] at this; exact this
  have hMlin_eq : M_lin = L_cap + |t_shift| + |L₁_hi| + |L₂_lo| + 1 := rfl
  have hshift1 := strict_tilt_shift_neg c m.targetLatency C_lvl η ε L₁_hi t_shift L_cap M_lin
    hC hη hε_pos hMlin_pos hε_Mlin hqt_le_η
    (by linarith only [hMlin_eq, hLcap_pos, le_abs_self L₁_hi, neg_le_abs t_shift,
        abs_nonneg L₂_lo])
    (by linarith only [hMlin_eq, hLcap_pos, neg_le_abs L₁_hi, le_abs_self t_shift,
        abs_nonneg L₂_lo])
    (by linarith only [hMlin_eq, neg_le_abs L₁_hi, abs_nonneg t_shift, abs_nonneg L₂_lo])
    (fun δ _ B _ => strict_tilt_identity c m.targetLatency (-ε) δ B hμ1)
    (fun δ hδ B hB hgt => strict_Lcap_ge c m.targetLatency C_lvl ε L₁_hi L₂_lo (-ε) δ B
      hpos hC hε_le1 hε_lat (by rw [abs_neg, abs_of_pos hε_pos]) hδ hB hgt)
  have hshift2 := strict_tilt_shift_pos c m.targetLatency C_lvl η ε L₂_lo t_shift M_lin
    hC hη hε_pos hMlin_pos hε_Mlin (by rwa [← hqt_symm])
    (by linarith only [hMlin_eq, hLcap_pos, neg_le_abs L₂_lo, le_abs_self t_shift,
        abs_nonneg L₁_hi])
    (by linarith only [hMlin_eq, hLcap_pos, le_abs_self L₂_lo, neg_le_abs t_shift,
        abs_nonneg L₁_hi])
    (by linarith only [hMlin_eq, hLcap_pos, le_abs_self L₂_lo, abs_nonneg t_shift,
        abs_nonneg L₁_hi])
    (fun δ _ B _ => strict_tilt_identity c m.targetLatency ε δ B hμ2)
  -- Integrate `hshift1` and `hshift2` over `splitPrior m`, combine, and scale by `γ`:
  have hr1_int := strict_speaker_bound m f c hr₁ (P := fun δ B => L₁_hi < δ + B)
    hshift1 hcap₁ hsep₁
  have hr2_int := strict_speaker_bound m f c hr₂ (P := fun δ B => δ + B < L₂_lo)
    hshift2 hcap₂ hsep₂
  have hA1_nn : 0 ≤ ε * (M_lin - (L₁_hi - t_shift)) + tiltQuadShift c (-ε) := by
    have hqt := tiltQuadShift_nonneg c (-ε)
    have hML : 0 ≤ M_lin - (L₁_hi - t_shift) := by
      linarith only [hMlin_eq, hLcap_pos, le_abs_self L₁_hi, neg_le_abs t_shift, abs_nonneg L₂_lo]
    nlinarith only [hε_pos, hqt, hML]
  have hA2_nn : 0 ≤ ε * (M_lin + (L₂_lo - t_shift)) + tiltQuadShift c ε := by
    have hqt := tiltQuadShift_nonneg c ε
    have hML : 0 ≤ M_lin + (L₂_lo - t_shift) := by
      linarith only [hMlin_eq, hLcap_pos, neg_le_abs L₂_lo, le_abs_self t_shift, abs_nonneg L₁_hi]
    nlinarith only [hε_pos, hqt, hML]
  set avgQt : ℝ := (R : ℝ)⁻¹ * ∑ r : Fin R, tiltQuadShift c (lam r)
  have havgQt_eq : avgQt = 2 * tiltQuadShift c ε / (R : ℝ) := by
    dsimp only [avgQt]; rw [hlam_qt_sum, hqt_symm]; ring
  have havgQt_nn : 0 ≤ avgQt := by
    rw [havgQt_eq]; exact div_nonneg (mul_nonneg zero_le_two (tiltQuadShift_nonneg c ε)) hRpos.le
  set raw : ℝ≥0∞ := (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
    if m.host r = m.sender then
      ENNReal.ofReal (wM_loc - ded) * rxXrunRateLower m f r
    else
      tiltedRemoteLevelFloor m f (tiltedWeights c (lam r))
        (tiltedTarget c m.targetLatency (lam r)) (γ * wM) c.discontinuities u C_lvl 0 0 0 r
  have hγ_raw : ENNReal.ofReal γ * (J₀ + ENNReal.ofReal (ε * gap + avgQt)) ≤ raw := by
    have hcomb := strict_combine_and_scale m f c (by omega) hu1 hε_pos hL12 hMlin_pos
      hA1_nn hA2_nn hγ0 hγ1 hγ_loc hr_ne hr₁ hr₂ hr1_int hr2_int
    simpa only [J₀, raw, gap, havgQt_eq, lam] using hcomb
  set offset : ℝ := dualQuadPen c lam + avgQt
  have hoff_nn : 0 ≤ offset := add_nonneg (dualQuadPen_nonneg c lam) havgQt_nn
  have hdual_eq : dualQuadPen c lam = (1 / (2 * (R : ℝ) * (c.sync : ℝ))) * ε ^ 2 := by
    unfold dualQuadPen; rw [ite_eq_left hsync, hlam_sq_sum]; field_simp [hsync.ne', hRpos.ne']; ring
  have hstrict_real : J₀.toReal + offset < γ * (J₀.toReal + (ε * gap + avgQt)) :=
    strict_coupled_real_gain c hRpos hsync hw_min_pos ENNReal.toReal_nonneg hgap_pos hLsc_nn
      hΔ₀_pos (syncMissCoeff_pos u).le hε_pos hε_le1 hded_eq hded_le_half rfl rfl
      hdual_eq havgQt_eq hslope_lt hε_sl
  have hlt_raw : J₀ + ENNReal.ofReal offset < raw := by
    have h1 : J₀ + ENNReal.ofReal offset = ENNReal.ofReal (J₀.toReal + offset) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hoff_nn, ENNReal.ofReal_toReal hJ₀_fin]
    have h2 : ENNReal.ofReal (γ * (J₀.toReal + (ε * gap + avgQt)))
        = ENNReal.ofReal γ * (J₀ + ENNReal.ofReal (ε * gap + avgQt)) := by
      rw [ENNReal.ofReal_mul hγ0,
        ENNReal.ofReal_add ENNReal.toReal_nonneg (add_nonneg
            (mul_nonneg hε_pos.le hgap_pos.le) havgQt_nn),
        ENNReal.ofReal_toReal hJ₀_fin]
    have hpos_rhs : 0 < γ * (J₀.toReal + (ε * gap + avgQt)) := by
      have := ENNReal.toReal_nonneg (a := J₀); linarith
    calc J₀ + ENNReal.ofReal offset
        = ENNReal.ofReal (J₀.toReal + offset) := h1
      _ < ENNReal.ofReal (γ * (J₀.toReal + (ε * gap + avgQt))) :=
          (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr hstrict_real
      _ = ENNReal.ofReal γ * (J₀ + ENNReal.ofReal (ε * gap + avgQt)) := h2
      _ ≤ raw := hγ_raw
  have hlt_stage : J₀ < coupledStage23ForParam m f c (wM_loc - ded) u C_lvl p_ε := by
    have hstage_eq : coupledStage23ForParam m f c (wM_loc - ded) u C_lvl p_ε
        = raw - ENNReal.ofReal offset := by
      unfold coupledStage23ForParam
      dsimp only [p_ε, raw, offset, avgQt, ded]
      simp only [blindBudgetRate_zero_weight, Finset.sum_const_zero, mul_zero, add_zero]
      congr 2; ring
    rw [hstage_eq]
    exact lt_tsub_iff_right.mpr hlt_raw
  exact hlt_stage.trans_le (le_iSup₂_of_le p_ε hp_adm le_rfl)

/-! ### 5E. Budget-free coded coupled floors and `bridgeRateErr` cap monotonicity -/

/-- Coded-transport Branch 2 floor (`wBlind = 0`, preserving zero double-counting between
peer-graph Bayes asymmetry and cross-speaker `c.sync * varFin` coupling). -/
def coupledCodedBranch2Floor [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  interiorProb m f * (bayesAsymRisk m f (syncWeights c)
    + ⨆ (p : CoupledParam R)
        (_ : p.wBlind = 0 ∧ p.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
          (coupledFiberMissWeight m f c u C_lvl)),
        coupledStage23ForParam m f c
          ((c.missed : ℝ) - coupledFiberMissWeight m f c u C_lvl p.lam) u C_lvl p)

/-- Uncapped coded-transport Branch 2 floor (`wBlind = 0`). -/
def coupledCodedBranch2FloorUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  interiorProb m f * (bayesAsymRisk m f (syncWeights c)
    + ⨆ (p : CoupledParam R)
        (_ : p.wBlind = 0 ∧ p.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
          (coupledFiberMissWeight m f c u C_lvl)),
        coupledStage23ForParamUncapped m f c
          ((c.missed : ℝ) - coupledFiberMissWeight m f c u C_lvl p.lam) u p)

/-- Coded-transport Branch 3 floor (`wBlind = 0`, full-space cross-speaker `c.sync * varFin`
coupling + disturbance + local receiver xruns, zero `interiorProb` loss). -/
def coupledCodedBranch3Floor [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  ⨆ (p : CoupledParam R)
    (_ : p.wBlind = 0 ∧ p.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
      (coupledUnplMissWeight m c u C_lvl)),
    coupledStage23ForParam m f c
      ((c.missed : ℝ) - coupledUnplMissWeight m c u C_lvl p.lam) u C_lvl p

/-- Uncapped coded-transport Branch 3 floor (`wBlind = 0`). -/
def coupledCodedBranch3FloorUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  ⨆ (p : CoupledParam R)
    (_ : p.wBlind = 0 ∧ p.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
      (coupledUnplMissWeight m c u C_lvl)),
    coupledStage23ForParamUncapped m f c
      ((c.missed : ℝ) - coupledUnplMissWeight m c u C_lvl p.lam) u p

/-- **Coupled End-to-End Lower Bound Floor for Coded Transport (`CodedCompared`):**
combines `endToEndLowerFloor` with the budget-free (`wBlind = 0`) coupled Branch 2 and
Branch 3 cross-speaker Fenchel floors. -/
def coupledCodedEndToEndFloor [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  max (endToEndLowerFloor m f c u C_lvl)
    (max (coupledCodedBranch2Floor m f c u C_lvl) (coupledCodedBranch3Floor m f c u C_lvl))

/-- Uncapped coded-transport coupled end-to-end lower bound floor. -/
def coupledCodedEndToEndFloorUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  max (endToEndLowerFloorUncapped m f c u C_lvl)
    (max (coupledCodedBranch2FloorUncapped m f c u C_lvl)
      (coupledCodedBranch3FloorUncapped m f c u C_lvl))

theorem endToEndLowerFloor_le_coupledCodedEndToEndFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) :
    endToEndLowerFloor m f c u C_lvl ≤ coupledCodedEndToEndFloor m f c u C_lvl :=
  le_max_left _ _

theorem coupledCodedEndToEndFloor_le_coupledEndToEndFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM : 0 ≤ effMissedWeightE2E m f c C_lvl u) :
    coupledCodedEndToEndFloor m f c u C_lvl ≤ coupledEndToEndFloor m f c u C_lvl := by
  refine max_le (endToEndLowerFloor_le_coupledEndToEndFloor m f c hu1 hC hpos hwM) (max_le ?_ ?_)
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
    unfold coupledCodedBranch2Floor coupledBranch2Floor
    rw [mul_add, ENNReal.mul_iSup]
    refine add_le_add le_rfl (iSup_le fun p => ?_)
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hp => le_iSup₂_of_le p hp.2 ?_
    have hint_ne : interiorProb m f ≠ ⊤ := by
      unfold interiorProb; exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
    have hb0 : ∀ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r = 0 :=
      fun r => by
      have hr0 : p.wBlind r = 0 := congrFun hp.1 r
      rw [hr0, blindBudgetRate_zero_weight]
    unfold coupledStage23ForParam coupledBranch2ExtraForParam
    dsimp only
    simp_rw [hb0, Finset.sum_const_zero, mul_zero, add_zero]
    rw [ENNReal.mul_sub fun _ _ => hint_ne]
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    unfold coupledCodedBranch3Floor coupledBranch3Floor coupledLevelAndRxFloor
        coupledFloorWithDeduct
    exact iSup₂_le fun p hp => le_iSup₂_of_le p hp.2 le_rfl

theorem bridgeRateErr_mono_cap (m : Told H R) (c : Weights) {C₁ C₂ u : ℝ}
    (hu1 : u < 1) (h12 : C₁ ≤ C₂) :
    bridgeRateErr m c C₁ u ≤ bridgeRateErr m c C₂ u := by
  unfold bridgeRateErr levelFLip levelLipBound
  have hM : 0 ≤ excessMult m.clockTolerance u :=
    (zero_lt_one.trans (one_lt_excessMult m.clockTolerance hu1)).le
  have hsq1 : Real.sqrt ((c.tracking : ℝ) * (excessMult m.clockTolerance u * C₁))
      ≤ Real.sqrt ((c.tracking : ℝ) * (excessMult m.clockTolerance u * C₂)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 hM)
      c.tracking.coe_nonneg)
  have hsq2 : Real.sqrt ((c.tracking : ℝ) * C₁) ≤ Real.sqrt ((c.tracking : ℝ) * C₂) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h12 c.tracking.coe_nonneg)
  have hΔ : 0 ≤ Real.exp m.clockTolerance / m.rate := div_nonneg (Real.exp_pos _).le m.rate_pos.le
  have he2 : 0 ≤ Real.exp (2 * m.clockTolerance) := (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left ?_ hΔ
  nlinarith

/-! ## 6. Headline coupled end-to-end lower bounds on `leastExpectedCost` -/

/-! ### 6A. Split-prior fiber-measure identity and sender-anchored gauge invariance -/

/-- Integrating `F (shiftEdgeSplits m f s δ)` over `fiberMeasure m f s` and then over
`splitPrior m` recovers the exact `splitPrior m` integral of `F`! -/
theorem lintegral_splitPrior_fiberMeasure_eq [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) {F : (Edge H → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, (∫⁻ δ, F (shiftEdgeSplits m f s δ) ∂(fiberMeasure m f s)) ∂(splitPrior m)
      = ∫⁻ s, F s ∂(splitPrior m) := by
  let w₀ : (Edge H → ℝ) → ℝ≥0∞ := fun s =>
    ∏ z : Edge H, betaPDF (m.edgeShape z) (m.edgeShape z) (s z)
  have hw₀_m : Measurable w₀ :=
    Finset.measurable_prod Finset.univ fun z _ =>
      ((measurable_betaPDFReal (m.edgeShape z) (m.edgeShape z)).ennreal_ofReal).comp
        (measurable_pi_apply z)
  have hsp_eq : splitPrior m = volume.withDensity w₀ := splitPrior_eq_withDensity m
  have hinner_eq : ∀ s : Edge H → ℝ,
      ∫⁻ δ, F (shiftEdgeSplits m f s δ) ∂(fiberMeasure m f s)
        = (fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ * F (shiftEdgeSplits m f s δ) ∂volume := by
    intro s
    unfold fiberMeasure
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    have hfw_m : Measurable (fiberWeight m f s) :=
      (measurable_fiberWeight m f).comp (measurable_const.prodMk measurable_id)
    have hFs_m : Measurable fun δ : NonSender m → ℝ => F (shiftEdgeSplits m f s δ) :=
      hF.comp ((measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id))
    exact lintegral_withDensity_eq_lintegral_mul volume hfw_m hFs_m
  have hinner_m : Measurable fun s : Edge H → ℝ =>
      (fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ * F (shiftEdgeSplits m f s δ) ∂volume :=
    (measurable_fiberZ m f).inv.mul
      (((measurable_fiberWeight m f).mul (hF.comp
          (measurable_shiftEdgeSplits m f))).lintegral_prod_right')
  let shiftVec : (NonSender m → ℝ) → (Edge H → ℝ) := fun δ z =>
    (extendDelta m δ (refOrientation H z).1.2 - extendDelta m δ (refOrientation H z).1.1)
      / f.roundTrip (refOrientation H z).1.1 (refOrientation H z).1.2
  have hshift_eq : ∀ s δ, shiftEdgeSplits m f s δ = s + shiftVec δ := fun _ _ => rfl
  have hshift_neg : ∀ s' δ, shiftEdgeSplits m f s' (-δ) + shiftVec δ = s' := fun s' δ => by
    have := shiftEdgeSplits_add m f s' (-δ) δ
    rw [neg_add_cancel, shiftEdgeSplits_zero] at this
    exact this
  have hbody_m : Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      w₀ p.1 * ((fiberZ m f p.1)⁻¹ * (fiberWeight m f p.1 p.2
        * F (shiftEdgeSplits m f p.1 p.2))) :=
    (hw₀_m.comp measurable_fst).mul
      ((((measurable_fiberZ m f).comp measurable_fst).inv).mul
        ((measurable_fiberWeight m f).mul (hF.comp (measurable_shiftEdgeSplits m f))))
  have hbody2_m : Measurable fun p : (NonSender m → ℝ) × (Edge H → ℝ) =>
      w₀ (shiftEdgeSplits m f p.2 (-p.1)) * ((fiberZ m f p.2)⁻¹ * (w₀ p.2 * F p.2)) := by
    have hsh2 : Measurable fun p : (NonSender m → ℝ) × (Edge H → ℝ) =>
        shiftEdgeSplits m f p.2 (-p.1) :=
      (measurable_shiftEdgeSplits m f).comp (measurable_snd.prodMk measurable_fst.neg)
    exact (hw₀_m.comp hsh2).mul
      ((((measurable_fiberZ m f).comp measurable_snd).inv).mul
        ((hw₀_m.comp measurable_snd).mul (hF.comp measurable_snd)))
  have htrans : ∀ δ : NonSender m → ℝ,
      ∫⁻ s, w₀ s * ((fiberZ m f s)⁻¹ * (fiberWeight m f s δ
          * F (shiftEdgeSplits m f s δ))) ∂volume
        = ∫⁻ s', w₀ (shiftEdgeSplits m f s' (-δ)) * ((fiberZ m f s')⁻¹ * (w₀ s'
            * F s')) ∂volume := by
    intro δ
    let G : (Edge H → ℝ) → ℝ≥0∞ := fun s' =>
      w₀ (shiftEdgeSplits m f s' (-δ)) * ((fiberZ m f s')⁻¹ * (w₀ s' * F s'))
    have hrew : (fun s : Edge H → ℝ =>
          w₀ s * ((fiberZ m f s)⁻¹ * (fiberWeight m f s δ * F (shiftEdgeSplits m f s δ))))
        = fun s => G (s + shiftVec δ) := by
      funext s
      dsimp only [G]
      have h1 : shiftEdgeSplits m f (s + shiftVec δ) (-δ) = s := by
        rw [← hshift_eq, shiftEdgeSplits_add, add_neg_cancel, shiftEdgeSplits_zero]
      have h2 : fiberZ m f (s + shiftVec δ) = fiberZ m f s := by
        rw [← hshift_eq, fiberZ_shift]
      have h3 : fiberWeight m f s δ = w₀ (s + shiftVec δ) := rfl
      rw [h1, h2, h3, ← hshift_eq]
    rw [hrew]
    exact (measurePreserving_add_right (volume : Measure (Edge H
        → ℝ)) (shiftVec δ)).lintegral_comp_emb
      (measurableEmbedding_addRight (shiftVec δ)) G
  have hneg_int : ∀ s' : Edge H → ℝ,
      ∫⁻ δ, w₀ (shiftEdgeSplits m f s' (-δ)) ∂volume = fiberZ m f s' := fun s' => by
    exact (measurePreserving_neg_pi (ι := NonSender m)).lintegral_comp_emb
      (MeasurableEquiv.neg (NonSender m → ℝ)).measurableEmbedding (fiberWeight m f s')
  have hae_Z : ∀ᵐ s' ∂(splitPrior m),
      (∀ z : Edge H, s' z ∈ Set.Ioo (0 : ℝ) 1) ∧ 0 < fiberZ m f s' ∧ fiberZ m f s' < ⊤ :=
    ae_fiberZ_pos_lt_top m f
  have hcancel : ∫⁻ s', (fiberZ m f s')⁻¹ * (w₀ s' * F s') * fiberZ m f s' ∂volume
      = ∫⁻ s', w₀ s' * F s' ∂volume := by
    have hae_vol : ∀ᵐ s' ∂(volume.withDensity w₀),
        0 < fiberZ m f s' ∧ fiberZ m f s' < ⊤ := by
      rw [← hsp_eq]; exact hae_Z.mono fun _ h => h.2
    have h1 : ∀ᵐ s' ∂volume, w₀ s' ≠ 0 → 0 < fiberZ m f s' ∧ fiberZ m f s' < ⊤ := by
      have := (ae_withDensity_iff hw₀_m).mp hae_vol
      exact this
    refine lintegral_congr_ae (h1.mono fun s' hs' => ?_)
    by_cases hw : w₀ s' = 0
    · simp [hw]
    · obtain ⟨hpos, hfin⟩ := hs' hw
      calc (fiberZ m f s')⁻¹ * (w₀ s' * F s') * fiberZ m f s'
          = (fiberZ m f s')⁻¹ * fiberZ m f s' * (w₀ s' * F s') := by ring
        _ = 1 * (w₀ s' * F s') := by rw [ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
        _ = w₀ s' * F s' := one_mul _
  simp_rw [hinner_eq]
  rw [hsp_eq, lintegral_withDensity_eq_lintegral_mul volume hw₀_m hinner_m,
    lintegral_withDensity_eq_lintegral_mul volume hw₀_m hF]
  have hswap1 : ∫⁻ s, w₀ s * ((fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ
        * F (shiftEdgeSplits m f s δ) ∂volume) ∂volume
      = ∫⁻ s, ∫⁻ δ, w₀ s * ((fiberZ m f s)⁻¹ * (fiberWeight m f s δ
          * F (shiftEdgeSplits m f s δ))) ∂volume ∂volume := by
    refine lintegral_congr fun s => ?_
    rw [← mul_assoc]
    by_cases htop : w₀ s * (fiberZ m f s)⁻¹ = ⊤
    · -- Even cleaner: `lintegral_const_mul` works for ALL `c : ℝ≥0∞` when integrand is measurable!
      have hm_d : Measurable fun δ : NonSender m → ℝ =>
          fiberWeight m f s δ * F (shiftEdgeSplits m f s δ) :=
        ((measurable_fiberWeight m f).comp (measurable_const.prodMk measurable_id)).mul
          (hF.comp ((measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id)))
      rw [← lintegral_const_mul _ hm_d]
      refine lintegral_congr fun δ => by ring
    · rw [← lintegral_const_mul' _ _ htop]
      refine lintegral_congr fun δ => by ring
  calc ∫⁻ s, w₀ s * ((fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ
          * F (shiftEdgeSplits m f s δ) ∂volume) ∂volume
      = ∫⁻ s, ∫⁻ δ, w₀ s * ((fiberZ m f s)⁻¹ * (fiberWeight m f s δ
          * F (shiftEdgeSplits m f s δ))) ∂volume ∂volume := hswap1
    _ = ∫⁻ δ, ∫⁻ s, w₀ s * ((fiberZ m f s)⁻¹ * (fiberWeight m f s δ
          * F (shiftEdgeSplits m f s δ))) ∂volume ∂volume :=
        lintegral_lintegral_swap hbody_m.aemeasurable
    _ = ∫⁻ δ, ∫⁻ s', w₀ (shiftEdgeSplits m f s' (-δ))
          * ((fiberZ m f s')⁻¹ * (w₀ s' * F s')) ∂volume ∂volume :=
        lintegral_congr htrans
    _ = ∫⁻ s', ∫⁻ δ, w₀ (shiftEdgeSplits m f s' (-δ))
          * ((fiberZ m f s')⁻¹ * (w₀ s' * F s')) ∂volume ∂volume :=
        lintegral_lintegral_swap hbody2_m.aemeasurable
    _ = ∫⁻ s', (fiberZ m f s')⁻¹ * (w₀ s' * F s') * fiberZ m f s' ∂volume := by
        refine lintegral_congr fun s' => ?_
        have hm_d : Measurable fun δ : NonSender m → ℝ => w₀ (shiftEdgeSplits m f s' (-δ)) :=
          hw₀_m.comp ((measurable_shiftEdgeSplits m f).comp
            (measurable_const.prodMk measurable_id.neg))
        rw [lintegral_mul_const _ hm_d, hneg_int s', mul_comm]
    _ = ∫⁻ s', w₀ s' * F s' ∂volume := hcancel

/-- On any shaped draw `d`, sender-anchored `hostClearSet` is invariant under `gaugeShift`. -/
theorem gaugeShift_mem_hostClearSet_iff [DecidableEq H] {m : Told H R} {f : Member m}
    {d : Draw H R} (hs : d.Shaped f) (δ : NonSender m → ℝ) (r : Fin R) (θ : Time) :
    d.gaugeShift m f (extendDelta m δ) ∈ hostClearSet m f r θ ↔ d ∈ hostClearSet m f r θ := by
  have hhp : (d.gaugeShift m f (extendDelta m δ)).hostPaused m.sender = d.hostPaused m.sender := by
    funext u
    simp [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels,
      extendDelta_sender, hs.hostPaused_zero]
  unfold hostClearSet
  split_ifs
  · rfl
  · simp only [Set.mem_ofPred_eq, hhp]

/-- On any shaped draw `d`, sender-anchored `linkIdleSet` is invariant under `gaugeShift`. -/
theorem gaugeShift_mem_linkIdleSet_iff [DecidableEq H] {m : Told H R} {f : Member m}
    {d : Draw H R} (hs : d.Shaped f) (δ : NonSender m → ℝ) (r : Fin R) (θ : Time) :
    d.gaugeShift m f (extendDelta m δ) ∈ linkIdleSet m r θ ↔ d ∈ linkIdleSet m r θ := by
  have hlp : (d.gaugeShift m f (extendDelta m δ)).linkPaused m.sender (m.host r)
      = d.linkPaused m.sender (m.host r) := by
    funext u
    simp [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels,
      extendDelta_sender, hs.linkPaused_zero]
  have hout : (d.gaugeShift m f (extendDelta m δ)).outage m.sender (m.host r)
      = d.outage m.sender (m.host r) := by
    funext u
    simp [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels,
      extendDelta_sender, hs.outage_zero]
  simp only [linkIdleSet, Set.mem_ofPred_eq, hlp, hout]

private theorem indepFun_lintegral_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hind : IndepFun X Y P) :
    ∫⁻ ω, X ω * Y ω ∂P = (∫⁻ ω, X ω ∂P) * ∫⁻ ω, Y ω ∂P := by
  rw [IndepFun.lintegral_eq_lintegral_lintegral hX hY hind
    (f := fun a b => a * b) (measurable_fst.mul measurable_snd)]
  simp_rw [lintegral_const_mul'' _ hY]
  exact lintegral_mul_const'' _ hX

/-- For a local speaker `m.host r = m.sender`, `localHorizonObs` is independent of
`interiorOffsets m f` (which constrains only non-sender host offsets), so restricting
`localHorizonObs` to `interiorOffsets m f` multiplies its expectation by `interiorProb m f`. -/
theorem lintegral_interior_localHorizonObs_eq [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (wM_loc : ℝ) {r : Fin R} (hr : m.host r = m.sender) (n_blk : ℕ) :
    ∫⁻ ω, (interiorOffsets m f).indicator (localHorizonObs m f wM_loc r n_blk) (D ω) ∂P
      = interiorProb m f * ∫⁻ ω, localHorizonObs m f wM_loc r n_blk (D ω) ∂P := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  let S_off : Set (Part H R) := {p | match p with | .offset h => h ≠ m.sender | _ => false}
  let S_loc : Set (Part H R) := S_offᶜ
  have hdisj : Disjoint S_off S_loc := disjoint_compl_right
  have hind := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
    fun p => (measurable_part o p).comp_aemeasurable hm
  let X_off : Ω → (p : S_off) → p.1.Val := fun ω p => (D ω).part o p.1
  let X_loc : Ω → (p : S_loc) → p.1.Val := fun ω p => (D ω).part o p.1
  have hXoff_m : AEMeasurable X_off P :=
    (measurable_pi_iff.mpr fun p : S_off => measurable_part o p.1).comp_aemeasurable hm
  have hXloc_m : AEMeasurable X_loc P :=
    (measurable_pi_iff.mpr fun p : S_loc => measurable_part o p.1).comp_aemeasurable hm
  let I_off : Set ((p : S_off) → p.1.Val) :=
    {v | ∀ h : NonSender m,
      |(v ⟨.offset h.1, h.2⟩ : ℝ)|
        ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
  have hIoff_m : MeasurableSet I_off := by
    have : I_off = ⋂ h : NonSender m, {v : (p : S_off) → p.1.Val |
        |(v ⟨.offset h.1, h.2⟩ : ℝ)|
          ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
      ext v; simp [I_off]
    rw [this]
    exact MeasurableSet.iInter fun h =>
      measurableSet_le (measurable_pi_apply (⟨.offset h.1, h.2⟩ : S_off)).abs measurable_const
  let fromLoc : ((p : S_loc) → p.1.Val) → Draw H R := fun v =>
    Draw.ofParts fun p =>
      match p with
      | .offset h => if hh : h = m.sender then v ⟨.offset h, by simp [S_loc, S_off, hh]⟩ else 0
      | .split z => v ⟨.split z, by simp [S_loc, S_off]⟩
      | .logRate h => v ⟨.logRate h, by simp [S_loc, S_off]⟩
      | .wander h k => v ⟨.wander h k, by simp [S_loc, S_off]⟩
      | .deviceLogRate x => v ⟨.deviceLogRate x, by simp [S_loc, S_off]⟩
      | .deviceWander x k => v ⟨.deviceWander x k, by simp [S_loc, S_off]⟩
      | .reportError x => v ⟨.reportError x, by simp [S_loc, S_off]⟩
      | .deviceJitter x => v ⟨.deviceJitter x, by simp [S_loc, S_off]⟩
      | .jitterCount i j => v ⟨.jitterCount i j, by simp [S_loc, S_off]⟩
      | .jitterLevel i j => v ⟨.jitterLevel i j, by simp [S_loc, S_off]⟩
      | .linkPaused i j => v ⟨.linkPaused i j, by simp [S_loc, S_off]⟩
      | .outage i j => v ⟨.outage i j, by simp [S_loc, S_off]⟩
      | .dropped i j q => v ⟨.dropped i j q, by simp [S_loc, S_off]⟩
      | .hostPaused h => v ⟨.hostPaused h, by simp [S_loc, S_off]⟩
      | .reportQuant x => v ⟨.reportQuant x, by simp [S_loc, S_off]⟩
      | .reportOutlier x => v ⟨.reportOutlier x, by simp [S_loc, S_off]⟩
      | .txJitterCount i => v ⟨.txJitterCount i, by simp [S_loc, S_off]⟩
      | .txJitterLevel i => v ⟨.txJitterLevel i, by simp [S_loc, S_off]⟩
      | .rxJitterCount j => v ⟨.rxJitterCount j, by simp [S_loc, S_off]⟩
      | .rxJitterLevel j => v ⟨.rxJitterLevel j, by simp [S_loc, S_off]⟩
      | .pktJitter i j => v ⟨.pktJitter i j, by simp [S_loc, S_off]⟩
      | .mediumStorm h => v ⟨.mediumStorm h, by simp [S_loc, S_off]⟩
      | .stormLoss i j => v ⟨.stormLoss i j, by simp [S_loc, S_off]⟩
      | .channelStorm => v ⟨.channelStorm, by simp [S_loc, S_off]⟩
  have hfromLoc_m : Measurable fromLoc := by
    refine measurable_ofParts.comp (measurable_pi_iff.mpr fun p => ?_)
    cases p with
    | offset h =>
      by_cases hh : h = m.sender
      · simp only [dite_eq_left hh]; exact measurable_pi_apply _
      · simp only [dite_eq_right hh]; exact measurable_const
    | _ => exact measurable_pi_apply _
  have hloc_of_eq : ∀ d₁ d₂ : Draw H R,
      d₁.offset m.sender = d₂.offset m.sender →
      d₁.logRate m.sender = d₂.logRate m.sender →
      d₁.wander m.sender = d₂.wander m.sender →
      d₁.deviceLogRate (some (m.device r)) = d₂.deviceLogRate (some (m.device r)) →
      d₁.deviceWander (some (m.device r)) = d₂.deviceWander (some (m.device r)) →
      d₁.deviceJitter (some (m.device r)) = d₂.deviceJitter (some (m.device r)) →
      d₁.hostPaused m.sender = d₂.hostPaused m.sender →
      localHorizonObs m f wM_loc r n_blk d₁ = localHorizonObs m f wM_loc r n_blk d₂ := by
    intro d₁ d₂ hoff_s hlog_s hwan_s hdlr hdwan hdj hhp_s
    have hreq : ∀ b, d₁.requestAtM f r b = d₂.requestAtM f r b := fun b => by
      have hlogM : ∀ u, d₁.logRateAtM f m.sender u = d₂.logRateAtM f m.sender u := fun u => by
        unfold Draw.logRateAtM; rw [hlog_s, hwan_s]
      have hcaM : d₁.clockAdvanceM f m.sender = d₂.clockAdvanceM f m.sender := funext fun t => by
        unfold Draw.clockAdvanceM; simp_rw [hlogM]
      have htimeM : ∀ t, d₁.timeOfM f m.sender t = d₂.timeOfM f m.sender t := fun t => by
        unfold Draw.timeOfM; rw [hoff_s, hcaM]
      have hdlogM : ∀ u, d₁.deviceLogRateAtM f (some (m.device r)) u
          = d₂.deviceLogRateAtM f (some (m.device r)) u := fun u => by
        unfold Draw.deviceLogRateAtM; rw [hdlr, hdwan]
      have hdreadM : d₁.deviceReadingM f (some (m.device r))
          = d₂.deviceReadingM f (some (m.device r)) := funext fun t => by
        unfold Draw.deviceReadingM; simp_rw [hdlogM]
      have hdreadAtM : ∀ t, d₁.deviceReadingAtM f (some (m.device r)) t
          = d₂.deviceReadingAtM f (some (m.device r)) t := fun t => by
        unfold Draw.deviceReadingAtM; rw [hdreadM]
      unfold Draw.requestAtM; rw [hr, hdreadM, htimeM, hdreadAtM]
    unfold localHorizonObs
    congr 1
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    have hiff : d₁ ∈ rxSuffEvent m f r b j ↔ d₂ ∈ rxSuffEvent m f r b j := by
      simp only [rxSuffEvent, Set.mem_ofPred_eq, hr, hdj, hhp_s, hreq]
    by_cases hmem : d₂ ∈ rxSuffEvent m f r b j
    · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
  have hloc_eq : ∀ ω, localHorizonObs m f wM_loc r n_blk (fromLoc (X_loc ω))
      = localHorizonObs m f wM_loc r n_blk (D ω) := fun ω =>
    hloc_of_eq (fromLoc (X_loc ω)) (D ω)
      (by dsimp only [fromLoc, Draw.ofParts]; rw [dite_eq_left rfl]; rfl)
      rfl rfl rfl rfl rfl rfl
  have hF1_m : Measurable (I_off.indicator (fun _ : (p : S_off) → p.1.Val => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hIoff_m
  have hF2_m : Measurable fun v : (p : S_loc) → p.1.Val =>
      localHorizonObs m f wM_loc r n_blk (fromLoc v) :=
    (measurable_localHorizonObs m f wM_loc r n_blk).comp hfromLoc_m
  have hind_f : IndepFun (fun ω => I_off.indicator (fun _ => (1 : ℝ≥0∞)) (X_off ω))
      (fun ω => localHorizonObs m f wM_loc r n_blk (fromLoc (X_loc ω))) P := hind.comp hF1_m hF2_m
  have hrew : ∀ ω, (interiorOffsets m f).indicator (localHorizonObs m f wM_loc r n_blk) (D ω)
      = I_off.indicator (fun _ => (1 : ℝ≥0∞)) (X_off ω)
        * localHorizonObs m f wM_loc r n_blk (fromLoc (X_loc ω)) := fun ω => by
    rw [hloc_eq ω]
    have hiff : D ω ∈ interiorOffsets m f ↔ X_off ω ∈ I_off := Iff.rfl
    by_cases hmem : D ω ∈ interiorOffsets m f
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem), one_mul]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem), zero_mul]
  simp_rw [hrew]
  rw [indepFun_lintegral_mul (X := fun ω => I_off.indicator (fun _ => (1 : ℝ≥0∞)) (X_off ω))
    (Y := fun ω => localHorizonObs m f wM_loc r n_blk (fromLoc (X_loc ω)))
    (hF1_m.comp_aemeasurable hXoff_m)
    (hF2_m.comp_aemeasurable hXloc_m) hind_f]
  have h1 : ∫⁻ ω, I_off.indicator (fun _ => (1 : ℝ≥0∞)) (X_off ω) ∂P = interiorProb m f := by
    rw [← lintegral_map' hF1_m.aemeasurable hXoff_m]
    change ∫⁻ v, I_off.indicator (1 : ((p : S_off) → p.1.Val) → ℝ≥0∞) v ∂(P.map X_off) = _
    rw [lintegral_indicator_one hIoff_m, Measure.map_apply_of_aemeasurable hXoff_m hIoff_m]
    have hpre : X_off ⁻¹' I_off = D ⁻¹' interiorOffsets m f := rfl
    rw [hpre, hD.measure_interiorOffsets]
  have h2 : ∫⁻ ω, localHorizonObs m f wM_loc r n_blk (fromLoc (X_loc ω)) ∂P
      = ∫⁻ ω, localHorizonObs m f wM_loc r n_blk (D ω) ∂P :=
    lintegral_congr hloc_eq
  rw [h1, h2]

/-! ### 6B. Tilted grid-cell packing, unready deficit, and exact finite-`n` expectations -/

/-- Measurable sample-level buffer-cost sum for arbitrary `(c_r, target_r)` capped at `C_lvl`. -/
def bufLevelSumSGTarget [DecidableEq H] (m : Told H R) (f : Member m) (c_r : Weights)
    (target_r C_lvl : ℝ) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (K : Draw H R → ℕ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑' k : ℕ,
    if k < K d ∧ d ∈ S r k then
      ENNReal.ofReal ((d.outAtM f r (k + 1) - d.outAtM f r k)
        * min (levelPenalty c_r target_r
            (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
            (bufAtM m f d r k (G r k d))) C_lvl)
    else 0

theorem measurable_bufLevelSumSGTarget [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r C_lvl : ℝ)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (r : Fin R) {K : Draw H R → ℕ} (hKm : Measurable K) :
    Measurable (bufLevelSumSGTarget m f c_r target_r C_lvl S G r K) := by
  classical
  have hδm : Measurable fun d : Draw H R =>
      d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
    ((measurable_pi_apply (m.host r)).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul measurable_const
  have hterm : ∀ k : ℕ, Measurable fun d : Draw H R =>
      if k < K d ∧ d ∈ S r k then
        ENNReal.ofReal ((d.outAtM f r (k + 1) - d.outAtM f r k)
          * min (levelPenalty c_r target_r
              (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
              (bufAtM m f d r k (G r k d))) C_lvl)
      else 0 := fun k => by
    have hcond : MeasurableSet {d : Draw H R | k < K d ∧ d ∈ S r k} :=
      (measurableSet_lt measurable_const hKm).inter (hSm r k)
    have hdt : Measurable fun d : Draw H R => d.outAtM f r (k + 1) - d.outAtM f r k :=
      (measurable_outAtM f r (k + 1)).sub (measurable_outAtM f r k)
    have hbuf : Measurable fun d : Draw H R => bufAtM m f d r k (G r k d) :=
      measurable_bufAtM f r measurable_const (hGm r k)
    have hlp : Measurable fun d : Draw H R =>
        min (levelPenalty c_r target_r
          (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
          (bufAtM m f d r k (G r k d))) C_lvl := by
      unfold levelPenalty
      exact ((measurable_const.mul (hδm.add hbuf)).add
        (measurable_const.mul (((hδm.add hbuf).sub measurable_const).pow_const 2))).min
        measurable_const
    exact Measurable.ite hcond (ENNReal.measurable_ofReal.comp (hdt.mul hlp)) measurable_const
  have heq : bufLevelSumSGTarget m f c_r target_r C_lvl S G r K
      = fun d => ⨆ N : ℕ, ∑ k ∈ Finset.range N,
          if k < K d ∧ d ∈ S r k then
            ENNReal.ofReal ((d.outAtM f r (k + 1) - d.outAtM f r k)
              * min (levelPenalty c_r target_r
                  (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                  (bufAtM m f d r k (G r k d))) C_lvl)
          else 0 := funext fun d => by unfold bufLevelSumSGTarget; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun k _ => hterm k

open Classical in
theorem bufLevelSumSGTarget_eq_finset [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (c_r : Weights) (target_r C_lvl : ℝ)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (K : Draw H R → ℕ) :
    bufLevelSumSGTarget m f c_r target_r C_lvl S G r K d
      = ∑ k ∈ Finset.range (K d),
          if d ∈ S r k then
            ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
              * min (levelPenalty c_r target_r
                  (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                  (bufAtM m f d r k (G r k d))) C_lvl)
          else 0 := by
  unfold bufLevelSumSGTarget
  rw [tsum_eq_sum (s := Finset.range (K d)) fun k hk =>
    ite_eq_right fun h => hk (Finset.mem_range.mpr h.1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hklt : k < K d := Finset.mem_range.mp hk
  by_cases hS : d ∈ S r k
  · rw [ite_eq_left ⟨hklt, hS⟩, ite_eq_left hS, Draw.outAtM_eq hd, Draw.outAtM_eq hd]
  · rw [ite_eq_right fun h => hS h.2, ite_eq_right hS]

/-- Measurable tilted unready-cell deficit on `Finset.Ico J₀ J₁`. -/
def tiltedUnreadyDeficitSG [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ) (r : Fin R)
    (S : Fin R → ℕ → Set (Draw H R)) (J₀ J₁ : ℕ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  let s := d.edgeSplits
  let v1 := tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  let v2 := tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  let v3 := tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  exact (∑ j ∈ Finset.Ico J₀ J₁,
      if d ∉ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
    + (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∉ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v2 - v1) else 0)
    + (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∧ d ∉ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v3 - v2) else 0)

theorem measurable_tiltedUnreadyDeficitSG [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ) (r : Fin R)
    {S : Fin R → ℕ → Set (Draw H R)} (hSm : ∀ r k, MeasurableSet (S r k)) (J₀ J₁ : ℕ) :
    Measurable (tiltedUnreadyDeficitSG m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
      S J₀ J₁) := by
  classical
  have hv1m :=
      (measurable_tiltedV1Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r).comp
    (measurable_edgeSplits (R := R))
  have hv2m :=
      (measurable_tiltedV2Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r).comp
    (measurable_edgeSplits (R := R))
  have hv3m :=
      (measurable_tiltedV3Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r).comp
    (measurable_edgeSplits (R := R))
  unfold tiltedUnreadyDeficitSG
  refine ((Finset.measurable_sum _ fun j _ => ?_).add (Finset.measurable_sum _ fun j _ => ?_)).add
    (Finset.measurable_sum _ fun j _ => ?_)
  · exact Measurable.ite (measurableSet_readyHostSet hSm m f ℓ r j).compl
      (measurable_const.mul hv1m) measurable_const
  · exact Measurable.ite ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
        (measurableSet_readyLinkSet hSm m f ℓ r j).compl)
      (measurable_const.mul (hv2m.sub hv1m)) measurable_const
  · exact Measurable.ite (((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
        (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ))).inter
        (measurableSet_readyLinkSet hSm m f ℓ r j).compl)
      (measurable_const.mul (hv3m.sub hv2m)) measurable_const

theorem tiltedUnreadyDeficitSG_le_cap [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_cap C_lvl ℓ α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hC : 0 ≤ C_lvl) (hℓ : 0 ≤ ℓ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (M k₀ : ℕ) (r : Fin R) (S : Fin R → ℕ → Set (Draw H R)) (J₀ J₁ : ℕ) (d : Draw H R) :
    tiltedUnreadyDeficitSG m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r S J₀ J₁ d
      ≤ ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ * C_lvl) := by
  classical
  set s := d.edgeSplits
  set v1 := tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  set v2 := tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  set v3 := tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  have hv12 : v1 ≤ v2 := tiltedV1Disc_le_tiltedV2Disc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hv23 : v2 ≤ v3 := tiltedV2Disc_le_tiltedV3Disc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hv3C : v3 ≤ ENNReal.ofReal C_lvl :=
    tiltedV3Disc_le_cap m f c_r target_r hwM hwD hC hℓ hu0 hu1 M k₀ r s
  unfold tiltedUnreadyDeficitSG
  dsimp only
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc ∑ j ∈ Finset.Ico J₀ J₁, _
      ≤ ∑ _ ∈ Finset.Ico J₀ J₁, (ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : (if d ∉ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
            ≤ ENNReal.ofReal ℓ * v1 := by split_ifs <;> simp
        have h2 : (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∉ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v2 - v1) else 0) ≤ ENNReal.ofReal ℓ * (v2 - v1) := by
          split_ifs <;> simp
        have h3 : (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
              ∧ d ∉ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v3 - v2) else 0) ≤ ENNReal.ofReal ℓ * (v3 - v2) := by
          split_ifs <;> simp
        calc _ ≤ ENNReal.ofReal ℓ * v1 + ENNReal.ofReal ℓ * (v2 - v1) + ENNReal.ofReal ℓ * (v3
            - v2) :=
              add_le_add (add_le_add h1 h2) h3
          _ = ENNReal.ofReal ℓ * (v1 + (v2 - v1) + (v3 - v2)) := by ring
          _ = ENNReal.ofReal ℓ * v3 := by
              rw [add_tsub_cancel_of_le hv12, add_tsub_cancel_of_le hv23]
          _ ≤ ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl := mul_le_mul_right hv3C _
    _ = ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ * C_lvl) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul hℓ, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring

/-- **Sharp tilted unready-cell deficit bound (NO `ℓ * C_lvl` deduction from `c.missed`!):**
bounds `tiltedUnreadyDeficitSG` by `Δ₀ * C_lvl * missedBefore K + K * ℓ * C_lvl`, separating
the `Δ₀ * C_lvl` term (already reserved in `effMissedWeight`) from the vanishing `O(ℓ)` grid
error `K * ℓ * C_lvl`. -/
theorem tiltedUnreadyDeficitSG_le_missed_add_grid [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (c_r : Weights) (target_r : ℝ) {wM wD u C_cap C_lvl ℓ α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    {M k₀ : ℕ} {r : Fin R} {J₀ J₁ K : ℕ}
    (hJ₀_cap : d.captureAt f (m.devBlockSize none - 1) + Real.exp m.clockTolerance / m.rate
      < ((J₀ : ℝ) * ℓ))
    (hJ₀_out : d.outAt f r 0 + Real.exp m.clockTolerance / m.rate < ((J₀ : ℝ) * ℓ))
    (hJ₁_K : ((J₁ : ℝ) * ℓ) + f.roundTrip m.sender (m.host r) ≤ d.outAt f r K) :
    tiltedUnreadyDeficitSG m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r S J₀ J₁ d
      ≤ ENNReal.ofReal ((Real.exp m.clockTolerance / m.rate) * C_lvl)
          * (missedBefore (playsSG S G d r) K : ℝ≥0∞)
        + ENNReal.ofReal ((K : ℝ) * ℓ * C_lvl) := by
  classical
  set δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set s := d.edgeSplits
  set v1 := tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  set v2 := tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  set v3 := tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  have hδ0 : 0 ≤ δ := mul_nonneg (hd.split_mem _ _).1.le (f.roundTrip_pos _ _).le
  have hδR : δ ≤ f.roundTrip m.sender (m.host r) := by
    have := (hd.split_mem m.sender (m.host r)).2; nlinarith [f.roundTrip_pos m.sender (m.host r)]
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hv12 : v1 ≤ v2 := tiltedV1Disc_le_tiltedV2Disc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hv23 : v2 ≤ v3 := tiltedV2Disc_le_tiltedV3Disc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hv3C : v3 ≤ ENNReal.ofReal C_lvl :=
    tiltedV3Disc_le_cap m f c_r target_r hwM hwD hC hℓ.le hu0 hu1 M k₀ r s
  have hmiss_sum : (∑ k ∈ Finset.range K, (if d ∉ S r k then (1 : ℝ) else 0))
      ≤ (missedBefore (playsSG S G d r) K : ℝ) := by
    have hnat : ∑ k ∈ Finset.range K, (if d ∉ S r k then (1 : ℕ) else 0)
        ≤ missedBefore (playsSG S G d r) K := by
      have hmb : ∀ N, ∑ k ∈ Finset.range N, missedAt (playsSG S G d r) k
          = missedBefore (playsSG S G d r) N := by
        intro N; induction N with
        | zero => rfl
        | succ N ih => rw [Finset.sum_range_succ, missedBefore_succ, ih]
      rw [← hmb K]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hS : d ∈ S r k
      · rw [ite_eq_right (not_not.mpr hS)]; exact Nat.zero_le _
      · rw [ite_eq_left hS]
        have hp : playsSG S G d r k = none := by unfold playsSG; exact ite_eq_right hS
        unfold missedAt; rw [hp]
    have hcast : (∑ k ∈ Finset.range K, (if d ∉ S r k then (1 : ℝ) else 0))
        = ((∑ k ∈ Finset.range K, if d ∉ S r k then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hcast]; exact_mod_cast hnat
  have hcard_le_K : (∑ k ∈ Finset.range K, (if d ∉ S r k then (1 : ℝ) else 0)) ≤ (K : ℝ) := by
    calc _ ≤ ∑ _ ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (K : ℝ) := by simp
  -- Helper bounding `card(A) * ℓ ≤ Δ₀ * missedBefore + K * ℓ` for any `A ⊆ Ico J₀ J₁` mapped by
  -- `cut`:
  have hfiber_bound : ∀ (A : Finset ℕ) (cut : ℕ → ℕ) (shift : ℝ),
      0 ≤ shift → shift ≤ f.roundTrip m.sender (m.host r) →
      (∀ j ∈ A, j ∈ Finset.Ico J₀ J₁ ∧ 1 ≤ cut j ∧ cut j - 1 < K ∧ d ∉ S r (cut j - 1)
        ∧ d.outAt f r (cut j - 1) < (j : ℝ) * ℓ + shift
        ∧ (j : ℝ) * ℓ + shift ≤ d.outAt f r (cut j)) →
      (A.card : ℝ) * ℓ ≤ Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ := by
    intro A cut shift _ _ hA
    have hmaps : ∀ j ∈ A, cut j - 1 ∈ Finset.range K := fun j hj =>
      Finset.mem_range.mpr (hA j hj).2.2.1
    have hpart : (A.card : ℝ) * ℓ
        = ∑ k ∈ Finset.range K, (((A.filter fun j => cut j - 1 = k).card : ℝ) * ℓ) := by
      rw [← Finset.sum_mul]
      congr 1
      have h1 : A.card = ∑ k ∈ Finset.range K, (A.filter fun j => cut j - 1 = k).card := by
        simpa using (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))).symm
      rw [h1]; push_cast; rfl
    rw [hpart]
    have hstep : ∑ k ∈ Finset.range K, (((A.filter fun j => cut j - 1 = k).card : ℝ) * ℓ)
        ≤ ∑ k ∈ Finset.range K, (if d ∉ S r k then Δ₀ + ℓ else 0) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hns : d ∉ S r k
      · rw [ite_eq_left hns]
        set Fk := A.filter fun j => cut j - 1 = k
        by_cases hne : Fk.Nonempty
        · set jMin := Fk.min' hne
          set jMax := Fk.max' hne
          have hmin_mem : jMin ∈ Fk := Finset.min'_mem Fk hne
          have hmax_mem : jMax ∈ Fk := Finset.max'_mem Fk hne
          have hsub : Fk ⊆ Finset.Icc jMin jMax := fun j hj =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le Fk j hj, Finset.le_max' Fk j hj⟩
          have hle : jMin ≤ jMax := Finset.min'_le Fk jMax hmax_mem
          have hcard : Fk.card ≤ jMax - jMin + 1 := by
            have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
          have hmin_a := hA jMin (Finset.mem_filter.mp hmin_mem).1
          have hmax_a := hA jMax (Finset.mem_filter.mp hmax_mem).1
          have hk1 : cut jMin - 1 = k := (Finset.mem_filter.mp hmin_mem).2
          have hk2 : cut jMax = k + 1 := by
            have := (Finset.mem_filter.mp hmax_mem).2; omega
          have hlo : d.outAt f r k < (jMin : ℝ) * ℓ + shift := by
            simpa only [hk1] using hmin_a.2.2.2.2.1
          have hhi : (jMax : ℝ) * ℓ + shift ≤ d.outAt f r (k + 1) := by
            simpa only [hk2] using hmax_a.2.2.2.2.2
          have hdt : d.outAt f r (k + 1) - d.outAt f r k ≤ Δ₀ := (hd.outAt_succ_sub_bounds r k).2
          have hcardR : (Fk.card : ℝ) ≤ (jMax : ℝ) - (jMin : ℝ) + 1 := by
            have : (Fk.card : ℝ) ≤ ((jMax - jMin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
            rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one] at this; exact this
          have hmul := mul_le_mul_of_nonneg_right hcardR hℓ.le
          nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
          linarith
      · rw [ite_eq_right hns]
        have hemp : A.filter (fun j => cut j - 1 = k) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun j hj => by
            rw [Finset.mem_filter] at hj
            have := (hA j hj.1).2.2.2.1; rw [hj.2] at this; exact hns this
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine hstep.trans ?_
    have hsplit : ∑ k ∈ Finset.range K, (if d ∉ S r k then Δ₀ + ℓ else 0)
        = Δ₀ * (∑ k ∈ Finset.range K, if d ∉ S r k then (1 : ℝ) else 0)
          + ℓ * (∑ k ∈ Finset.range K, if d ∉ S r k then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hmiss_sum hΔ₀.le
    have h2 := mul_le_mul_of_nonneg_left hcard_le_K hℓ.le
    linarith
  have hH_maps : ∀ j ∈ Finset.Ico J₀ J₁,
      1 ≤ hostCutSample m f ℓ r d j ∧ hostCutSample m f ℓ r d j - 1 < K
        ∧ d.outAt f r (hostCutSample m f ℓ r d j - 1) < (j : ℝ) * ℓ
        ∧ (j : ℝ) * ℓ ≤ d.outAt f r (hostCutSample m f ℓ r d j) := fun j hj => by
    rw [Finset.mem_Ico] at hj
    have hj_ge : (J₀ : ℝ) * ℓ ≤ (j : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1) hℓ.le
    have hout0 : d.outAt f r 0 < (j : ℝ) * ℓ := by linarith
    have hb := outSampleFromM_bounds hd r hout0
    have hltK : hostCutSample m f ℓ r d j ≤ K := by
      have hjR : (j : ℝ) * ℓ ≤ d.outAt f r K := by
        have hjlt : (j : ℝ) < (J₁ : ℝ) := by exact_mod_cast hj.2
        nlinarith [f.roundTrip_pos m.sender (m.host r)]
      by_contra hgt
      have h1 := outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ) (not_le.mp hgt)
      linarith
    exact ⟨hb.1, by unfold hostCutSample at hltK ⊢; omega, hb.2.1, le_outAt_outSampleFromM hd r _⟩
  have hL_maps : ∀ j ∈ Finset.Ico J₀ J₁,
      1 ≤ linkCutSample m f ℓ r d j ∧ linkCutSample m f ℓ r d j - 1 < K
        ∧ d.outAt f r (linkCutSample m f ℓ r d j - 1) < (j : ℝ) * ℓ + δ
        ∧ (j : ℝ) * ℓ + δ ≤ d.outAt f r (linkCutSample m f ℓ r d j) := fun j hj => by
    rw [Finset.mem_Ico] at hj
    have hj_ge : (J₀ : ℝ) * ℓ ≤ (j : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1) hℓ.le
    have hout0 : d.outAt f r 0 < (j : ℝ) * ℓ + δ := by linarith
    have hb := outSampleFromM_bounds hd r hout0
    have hltK : linkCutSample m f ℓ r d j ≤ K := by
      have hjR : (j : ℝ) * ℓ + δ ≤ d.outAt f r K := by
        have hjlt : (j : ℝ) < (J₁ : ℝ) := by exact_mod_cast hj.2
        nlinarith
      by_contra hgt
      have h1 := outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ + δ) (not_le.mp hgt)
      linarith
    have hb1 : 1 ≤ linkCutSample m f ℓ r d j := hb.1
    exact ⟨hb1, by omega, hb.2.1, le_outAt_outSampleFromM hd r _⟩
  have hcardH : (((Finset.Ico J₀ J₁).filter fun j => d ∉ readyHostSet S m f ℓ r j).card : ℝ) * ℓ
      ≤ Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ := by
    refine hfiber_bound _ (hostCutSample m f ℓ r d) 0 le_rfl (f.roundTrip_pos _ _).le fun j hj => ?_
    rw [Finset.mem_filter] at hj
    have hm := hH_maps j hj.1
    have hns : d ∉ S r (hostCutSample m f ℓ r d j - 1) := fun hS => by
      apply hj.2
      have hj_ge : (J₀ : ℝ) * ℓ ≤ (j : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hj.1).1) hℓ.le
      exact ⟨by rw [Draw.captureAtM_eq hd]; push_cast; linarith,
        by rw [Draw.outAtM_eq hd]; linarith, hS⟩
    refine ⟨hj.1, hm.1, hm.2.1, hns, by simpa using hm.2.2.1, by simpa using hm.2.2.2⟩
  have hcardL : (((Finset.Ico J₀ J₁).filter fun j => d ∉ readyLinkSet S m f ℓ r j).card : ℝ) * ℓ
      ≤ Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ := by
    refine hfiber_bound _ (linkCutSample m f ℓ r d) δ hδ0 hδR fun j hj => ?_
    rw [Finset.mem_filter] at hj
    have hm := hL_maps j hj.1
    have hns : d ∉ S r (linkCutSample m f ℓ r d j - 1) := fun hS => by
      apply hj.2
      have hj_ge : (J₀ : ℝ) * ℓ ≤ (j : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hj.1).1) hℓ.le
      exact ⟨by rw [Draw.captureAtM_eq hd]; push_cast; linarith,
        by rw [Draw.outAtM_eq hd]; linarith, hS⟩
    exact ⟨hj.1, hm.1, hm.2.1, hns, hm.2.2.1, hm.2.2.2⟩
  have hT_le : ∀ (A : Finset ℕ) (val : ℝ≥0∞),
      (A.card : ℝ) * ℓ ≤ Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ →
      (A.card : ℝ≥0∞) * (ENNReal.ofReal ℓ * val)
        ≤ ENNReal.ofReal (Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ) * val :=
    fun A val hle => by
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) val
  have hS1 : (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∉ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
      ≤ ENNReal.ofReal (Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ) * v1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact hT_le _ v1 hcardH
  have hS2 : (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∉ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v2 - v1) else 0)
      ≤ ENNReal.ofReal (Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ) * (v2 - v1) := by
    calc _ ≤ ∑ j ∈ Finset.Ico J₀ J₁,
              if d ∉ readyLinkSet S m f ℓ r j then ENNReal.ofReal ℓ * (v2 - v1) else 0 :=
            Finset.sum_le_sum fun j _ => by by_cases h1 : d ∈ hostClearSet m f r ((j : ℝ) * ℓ) <;>
              by_cases h2 : d ∉ readyLinkSet S m f ℓ r j <;> simp [h1, h2]
      _ = (((Finset.Ico J₀ J₁).filter fun j => d ∉ readyLinkSet S m f ℓ r j).card : ℝ≥0∞)
            * (ENNReal.ofReal ℓ * (v2 - v1)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := hT_le _ (v2 - v1) hcardL
  have hS3 : (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∧ d ∉ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v3 - v2) else 0)
      ≤ ENNReal.ofReal (Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ) * (v3 - v2) := by
    calc _ ≤ ∑ j ∈ Finset.Ico J₀ J₁,
              if d ∉ readyLinkSet S m f ℓ r j then ENNReal.ofReal ℓ * (v3 - v2) else 0 :=
            Finset.sum_le_sum fun j _ => by
              by_cases h1 : d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) <;>
              by_cases h2 : d ∉ readyLinkSet S m f ℓ r j <;> simp [h1, h2]
      _ = (((Finset.Ico J₀ J₁).filter fun j => d ∉ readyLinkSet S m f ℓ r j).card : ℝ≥0∞)
            * (ENNReal.ofReal ℓ * (v3 - v2)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := hT_le _ (v3 - v2) hcardL
  unfold tiltedUnreadyDeficitSG; dsimp only
  calc _ ≤ ENNReal.ofReal (Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ) * v1
            + ENNReal.ofReal (Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ) * (v2 - v1)
            + ENNReal.ofReal (Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ) * (v3
                - v2) :=
          add_le_add (add_le_add hS1 hS2) hS3
    _ = ENNReal.ofReal (Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ)
          * (v1 + (v2 - v1) + (v3 - v2)) := by ring
    _ = ENNReal.ofReal (Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ) * v3 := by
          rw [add_tsub_cancel_of_le hv12, add_tsub_cancel_of_le hv23]
    _ ≤ ENNReal.ofReal (Δ₀ * (missedBefore (playsSG S G d r) K : ℝ) + (K : ℝ) * ℓ)
          * ENNReal.ofReal C_lvl := mul_le_mul_right hv3C _
    _ = ENNReal.ofReal (Δ₀ * C_lvl) * (missedBefore (playsSG S G d r) K : ℝ≥0∞)
          + ENNReal.ofReal ((K : ℝ) * ℓ * C_lvl) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul,
            ENNReal.ofReal_mul hΔ₀.le, ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg K) hℓ.le),
            ENNReal.ofReal_mul hΔ₀.le]
          ring

/-- Measurable tilted cell-sum observable on `Finset.Ico J₀ J₁` (depends ONLY on `d.edgeSplits`,
`d.hostPaused m.sender`, `d.linkPaused m.sender (m.host r)`, and `d.outage m.sender (m.host r)`!).
-/
def tiltedCellObs [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r wM wD u C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ)
    (r : Fin R) (J₀ J₁ : ℕ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  let s := d.edgeSplits
  let v1 := tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  let v2 := tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  let v3 := tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  exact (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1)
    + (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) then ENNReal.ofReal ℓ * (v2 - v1) else 0)
    + (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
          ENNReal.ofReal ℓ * (v3 - v2) else 0)

theorem measurable_tiltedCellObs [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_cap C_lvl ℓ α_b w_b : ℝ) (M k₀ : ℕ) (r : Fin R) (J₀ J₁ : ℕ) :
    Measurable (tiltedCellObs m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r J₀ J₁) := by
  classical
  have hv1m : Measurable fun d : Draw H R =>
      tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r d.edgeSplits :=
    (measurable_tiltedV1Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r).comp
      (measurable_edgeSplits (R := R))
  have hv2m : Measurable fun d : Draw H R =>
      tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r d.edgeSplits :=
    (measurable_tiltedV2Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r).comp
      (measurable_edgeSplits (R := R))
  have hv3m : Measurable fun d : Draw H R =>
      tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r d.edgeSplits :=
    (measurable_tiltedV3Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r).comp
      (measurable_edgeSplits (R := R))
  have h1m : Measurable fun d : Draw H R =>
      ∑ _ ∈ Finset.Ico J₀ J₁,
        ENNReal.ofReal ℓ
            * tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r d.edgeSplits :=
    Finset.measurable_sum _ fun _ _ => measurable_const.mul hv1m
  have h2m : Measurable fun d : Draw H R =>
      ∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
          ENNReal.ofReal ℓ
              * (tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r d.edgeSplits
            - tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r d.edgeSplits) else
                0 :=
    Finset.measurable_sum _ fun j _ => Measurable.ite
      (measurableSet_hostClearSet m f r ((j : ℝ) * ℓ))
      (measurable_const.mul (hv2m.sub hv1m)) measurable_const
  have h3m : Measurable fun d : Draw H R =>
      ∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
          ENNReal.ofReal ℓ
              * (tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r d.edgeSplits
            - tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r d.edgeSplits) else
                0 :=
    Finset.measurable_sum _ fun j _ => Measurable.ite
      ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
        (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ)))
      (measurable_const.mul (hv3m.sub hv2m)) measurable_const
  exact (h1m.add h2m).add h3m

theorem tiltedCellObs_le_cap [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_cap C_lvl ℓ α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hC : 0 ≤ C_lvl) (hℓ : 0 ≤ ℓ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (M k₀ : ℕ) (r : Fin R) (J₀ J₁ : ℕ) (d : Draw H R) :
    tiltedCellObs m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r J₀ J₁ d
      ≤ ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ * C_lvl) := by
  classical
  set s := d.edgeSplits
  set v1 := tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  set v2 := tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  set v3 := tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s
  have hv12 : v1 ≤ v2 := tiltedV1Disc_le_tiltedV2Disc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hv23 : v2 ≤ v3 := tiltedV2Disc_le_tiltedV3Disc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hv3C : v3 ≤ ENNReal.ofReal C_lvl :=
    tiltedV3Disc_le_cap m f c_r target_r hwM hwD hC hℓ hu0 hu1 M k₀ r s
  unfold tiltedCellObs; dsimp only
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc ∑ j ∈ Finset.Ico J₀ J₁, _
      ≤ ∑ _ ∈ Finset.Ico J₀ J₁, (ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h2 : (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v2 - v1) else 0) ≤ ENNReal.ofReal ℓ * (v2 - v1) := by
          split_ifs <;> simp
        have h3 : (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v3 - v2) else 0) ≤ ENNReal.ofReal ℓ * (v3 - v2) := by
          split_ifs <;> simp
        calc _ ≤ ENNReal.ofReal ℓ * v1 + ENNReal.ofReal ℓ * (v2 - v1) + ENNReal.ofReal ℓ * (v3
            - v2) :=
              add_le_add (add_le_add le_rfl h2) h3
          _ = ENNReal.ofReal ℓ * (v1 + (v2 - v1) + (v3 - v2)) := by ring
          _ = ENNReal.ofReal ℓ * v3 := by
              rw [add_tsub_cancel_of_le hv12, add_tsub_cancel_of_le hv23]
          _ ≤ ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl := mul_le_mul_right hv3C _
    _ = ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ * C_lvl) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul hℓ, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring

open Classical in
/-- **Tilted grid-cell primal packing lemma (with causal 1-RTT blind-loss step cost):**
packs `tiltedCellObs` into `bufLevelSumSGTarget` + `blindStepCost * lowBufTimeSG` + the three
spliced disturbance curves + `tiltedUnreadyDeficitSG` + `5 * K * ℓ * C_lvl`. -/
theorem tilted_sum_cells_packed_le [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (hswap : ∀ i j, d.split i j + d.split j i = 1)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (c_r : Weights) (target_r : ℝ) {wM wD u C_cap C_lvl ℓ α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ)
    (hu0 : 0 ≤ u) (hu1 : u < 1) {M k₀ : ℕ} {r : Fin R} (hr : m.host r ≠ m.sender)
    {J₀ J₁ J : ℕ} (K_fn : Draw H R → ℕ)
    (_hJ₀J₁ : J₀ ≤ J₁) (hJ₁J : J₁ ≤ J)
    (hJ₀_cap : d.captureAt f (m.devBlockSize none - 1) + Real.exp m.clockTolerance / m.rate
      < ((J₀ : ℝ) * ℓ))
    (hJ₀_out : d.outAt f r 0 + Real.exp m.clockTolerance / m.rate < ((J₀ : ℝ) * ℓ))
    (hJ₀_pos : Real.exp m.clockTolerance / m.rate < ((J₀ : ℝ) * ℓ))
    (hJ₁_J : ((J₁ : ℝ) * ℓ) + f.roundTrip m.sender (m.host r)
        + Real.exp m.clockTolerance / m.rate < ((J : ℝ) * ℓ))
    (hJ_K : ((J : ℝ) * ℓ) + f.roundTrip m.sender (m.host r) ≤ d.outAt f r (K_fn d)) :
    let K := K_fn d
    let s := m.sender
    let h := m.host r
    let p := f.lossProbability s h
    let ρ_lo := m.rate * Real.exp (-m.clockTolerance)
    let A := p ^ k₀ * (1 + (k₀ : ℝ) * (1 - p))
    tiltedCellObs m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r J₀ J₁ d
      ≤ bufLevelSumSGTarget m f c_r target_r C_lvl S G r K_fn d
        + ENNReal.ofReal (w_b * blindEffCoeff m u α_b (minCycleRtt m f d s h) * ρ_lo * A)
            * lowBufTimeSG m f u α_b S G r K_fn d
        + (∑ j ∈ Finset.range J,
            if d ∈ readyHostSet S m f ℓ r j then
              ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j d)
            else 0)
        + (∑ j ∈ Finset.range J,
            if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
            else 0)
        + (∑ j ∈ Finset.range J,
            if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
                ∩ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
            else 0)
        + tiltedUnreadyDeficitSG m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r S J₀ J₁ d
        + ENNReal.ofReal (5 * (K : ℝ) * ℓ * C_lvl) := by
  classical
  dsimp only
  set K := K_fn d
  set s_ed := d.edgeSplits
  set δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  set Rtt := f.roundTrip m.sender (m.host r)
  set v1 := tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s_ed
  set v2 := tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s_ed
  set v3 := tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r s_ed
  have hδ_eq : splitFromEdge s_ed m.sender (m.host r) * Rtt = δ := by
    dsimp only [δ, s_ed, Rtt]; rw [splitFromEdge_eq_split hswap hr.symm]
  have hδ0 : 0 ≤ δ := mul_nonneg (hd.split_mem _ _).1.le (f.roundTrip_pos _ _).le
  have hδR : δ ≤ Rtt := by
    have := (hd.split_mem m.sender (m.host r)).2; nlinarith [f.roundTrip_pos m.sender (m.host r)]
  have hv12 : v1 ≤ v2 := tiltedV1Disc_le_tiltedV2Disc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hv23 : v2 ≤ v3 := tiltedV2Disc_le_tiltedV3Disc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hv3C : v3 ≤ ENNReal.ofReal C_lvl :=
    tiltedV3Disc_le_cap m f c_r target_r hwM hwD hC hℓ.le hu0 hu1 M k₀ r s_ed
  have hv1C : v1 ≤ ENNReal.ofReal C_lvl := hv12.trans (hv23.trans hv3C)
  have hv21C : v2 - v1 ≤ ENNReal.ofReal C_lvl := tsub_le_self.trans (hv23.trans hv3C)
  have hv32C : v3 - v2 ≤ ENNReal.ofReal C_lvl := tsub_le_self.trans hv3C
  -- Split `tiltedCellObs` into ready cells + `tiltedUnreadyDeficitSG`:
  have hsplit_unr : tiltedCellObs m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r J₀ J₁ d
      = ((∑ j ∈ Finset.Ico J₀ J₁,
            if d ∈ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
          + (∑ j ∈ Finset.Ico J₀ J₁,
            if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v2 - v1) else 0)
          + (∑ j ∈ Finset.Ico J₀ J₁,
            if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
                ∩ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v3 - v2) else 0))
        + tiltedUnreadyDeficitSG m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r S J₀ J₁
            d := by
    unfold tiltedCellObs tiltedUnreadyDeficitSG; dsimp only
    have h1 : (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1)
        = (∑ j ∈ Finset.Ico J₀ J₁,
            if d ∈ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
          + (∑ j ∈ Finset.Ico J₀ J₁,
            if d ∉ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ =>
          by by_cases hc : d ∈ readyHostSet S m f ℓ r j <;> simp [hc]
    have h2 : (∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) then ENNReal.ofReal ℓ * (v2 - v1) else 0)
        = (∑ j ∈ Finset.Ico J₀ J₁,
            if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v2 - v1) else 0)
          + (∑ j ∈ Finset.Ico J₀ J₁,
            if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∉ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v2 - v1) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        by_cases h1' : d ∈ hostClearSet m f r ((j : ℝ) * ℓ) <;>
        by_cases h2' : d ∈ readyLinkSet S m f ℓ r j <;> simp [h1', h2']
    have h3 : (∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v3 - v2) else 0)
        = (∑ j ∈ Finset.Ico J₀ J₁,
            if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
                ∩ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v3 - v2) else 0)
          + (∑ j ∈ Finset.Ico J₀ J₁,
            if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
                ∧ d ∉ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v3 - v2) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        by_cases h1' : d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) <;>
        by_cases h2' : d ∈ readyLinkSet S m f ℓ r j <;> simp [h1', h2']
    change ((∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1) + _) + _
        = _ + ((∑ j ∈ Finset.Ico J₀ J₁,
            if d ∉ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
          + (∑ j ∈ Finset.Ico J₀ J₁,
            if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∉ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v2 - v1) else 0)
          + (∑ j ∈ Finset.Ico J₀ J₁,
            if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
                ∧ d ∉ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v3 - v2) else 0))
    rw [h1, h2, h3]; ac_rfl
  rw [hsplit_unr]
  -- Reduce to packing the ready cells (identical fiberwise sum as `sum_cells_packed_le`!).
  suffices hpack :
      (∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
        + (∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ * (v2 - v1) else 0)
        + (∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
              ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ * (v3 - v2) else 0)
        ≤ bufLevelSumSGTarget m f c_r target_r C_lvl S G r K_fn d
          + ENNReal.ofReal (w_b * blindEffCoeff m u α_b (minCycleRtt m f d m.sender (m.host r))
              * (m.rate * Real.exp (-m.clockTolerance))
              * (f.lossProbability m.sender (m.host r) ^ k₀
                  * (1 + (k₀ : ℝ) * (1 - f.lossProbability m.sender (m.host r)))))
              * lowBufTimeSG m f u α_b S G r K_fn d
          + (∑ j ∈ Finset.range J,
              if d ∈ readyHostSet S m f ℓ r j then
                ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j d)
              else 0)
          + (∑ j ∈ Finset.range J,
              if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
                ENNReal.ofReal ℓ
                    * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
              else 0)
          + (∑ j ∈ Finset.range J,
              if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
                  ∩ readyLinkSet S m f ℓ r j then
                ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
              else 0)
          + ENNReal.ofReal (5 * (K : ℝ) * ℓ * C_lvl) by
    calc _ ≤ _ + tiltedUnreadyDeficitSG m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
              S J₀ J₁ d := add_le_add hpack le_rfl
      _ = _ := by ac_rfl
  -- Combine `bufLevelSumSGTarget` + `blind * lowBufTimeSG` into a single `k ∈ range K` sum!
  have hrc_eq : minCycleRtt m f d m.sender (m.host r)
      = minCycleRttOfSplits m f s_ed m.sender (m.host r) :=
    minCycleRtt_eq_ofSplits hd hswap hr.symm
  have hbl_sum : ENNReal.ofReal (w_b * blindEffCoeff m u α_b (minCycleRtt m f d m.sender (m.host r))
          * (m.rate * Real.exp (-m.clockTolerance))
          * (f.lossProbability m.sender (m.host r) ^ k₀
              * (1 + (k₀ : ℝ) * (1 - f.lossProbability m.sender (m.host r)))))
        * lowBufTimeSG m f u α_b S G r K_fn d
      = ∑ k ∈ Finset.range K,
          if d ∈ S r k then
            ENNReal.ofReal (d.outAt f r (k + 1) - d.outAt f r k)
              * blindStepCost m f u α_b w_b k₀ r s_ed (bufAtM m f d r k (G r k d))
          else 0 := by
    rw [lowBufTimeSG_eq_finset hd u α_b S G r K_fn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold blindStepCost
    rw [ite_eq_right hr, hrc_eq]
    by_cases hS : d ∈ S r k
    · by_cases hlt : bufAtM m f d r k (G r k d)
          < blindBufThresholdEff m u α_b (minCycleRttOfSplits m f s_ed m.sender (m.host r))
      · rw [ite_eq_left ⟨hS, hlt⟩, ite_eq_left hS, ite_eq_left hlt, mul_comm]
      · rw [ite_eq_right fun h => hlt h.2, ite_eq_left hS, ite_eq_right hlt, mul_zero, mul_zero]
    · rw [ite_eq_right fun h => hS h.1, ite_eq_right hS, mul_zero]
  rw [bufLevelSumSGTarget_eq_finset hd c_r target_r C_lvl S G r K_fn, hbl_sum]
  have hIco_sub : Finset.Ico J₀ J₁ ⊆ Finset.range J := fun j hj =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hJ₁J)
  let JH_all : ℕ → Finset ℕ := fun k =>
    (Finset.range J).filter fun j =>
      d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1
  let JL_all : ℕ → Finset ℕ := fun k =>
    (Finset.range J).filter fun j =>
      d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j
        ∧ linkCutSample m f ℓ r d j = k + 1
  let JJ_all : ℕ → Finset ℕ := fun k =>
    (Finset.range J).filter fun j =>
      d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          ∩ readyLinkSet S m f ℓ r j
        ∧ linkCutSample m f ℓ r d j = k + 1
  let JH_int : ℕ → Finset ℕ := fun k =>
    (Finset.Ico J₀ J₁).filter fun j =>
      d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1
  let JL_int : ℕ → Finset ℕ := fun k =>
    (Finset.Ico J₀ J₁).filter fun j =>
      d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j
        ∧ linkCutSample m f ℓ r d j = k + 1
  let JJ_int : ℕ → Finset ℕ := fun k =>
    (Finset.Ico J₀ J₁).filter fun j =>
      d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          ∩ readyLinkSet S m f ℓ r j
        ∧ linkCutSample m f ℓ r d j = k + 1
  have hH_maps : ∀ j ∈ Finset.range J, d ∈ readyHostSet S m f ℓ r j →
      1 ≤ hostCutSample m f ℓ r d j ∧ hostCutSample m f ℓ r d j - 1 < K := fun j hj hA => by
    have hout0 : d.outAt f r 0 < (j : ℝ) * ℓ := by
      have := hA.2.1; rwa [Draw.outAtM_eq hd] at this
    have hb : 1 ≤ hostCutSample m f ℓ r d j := (outSampleFromM_bounds hd r hout0).1
    have hltK : hostCutSample m f ℓ r d j ≤ K := by
      have hjR : (j : ℝ) * ℓ ≤ d.outAt f r K := by
        have hjlt : (j : ℝ) < (J : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
        nlinarith [f.roundTrip_pos m.sender (m.host r)]
      by_contra hgt
      have h1 := outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ) (not_le.mp hgt)
      linarith
    exact ⟨hb, by omega⟩
  have hL_maps : ∀ j ∈ Finset.range J, d ∈ readyLinkSet S m f ℓ r j →
      1 ≤ linkCutSample m f ℓ r d j ∧ linkCutSample m f ℓ r d j - 1 < K := fun j hj hA => by
    have hout0 : d.outAt f r 0 < (j : ℝ) * ℓ + δ := by
      have := hA.2.1; rwa [Draw.outAtM_eq hd] at this
    have hb : 1 ≤ linkCutSample m f ℓ r d j := (outSampleFromM_bounds hd r hout0).1
    have hltK : linkCutSample m f ℓ r d j ≤ K := by
      have hjR : (j : ℝ) * ℓ + δ ≤ d.outAt f r K := by
        have hjlt : (j : ℝ) < (J : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
        nlinarith
      by_contra hgt
      have h1 := outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ + δ) (not_le.mp hgt)
      linarith
    exact ⟨hb, by omega⟩
  have hfiber_H : ∀ (I : Finset ℕ) (hI : I ⊆ Finset.range J) (val : ℕ → ℝ≥0∞),
      ∑ j ∈ I, (if d ∈ readyHostSet S m f ℓ r j then val (hostCutSample m f ℓ r d j - 1) else 0)
        = ∑ k ∈ Finset.range K,
            ((I.filter fun j =>
              d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1).card : ℝ≥0∞)
              * val k := by
    intro I hI val
    rw [← Finset.sum_filter]
    have hmaps : ∀ j ∈ I.filter (fun j => d ∈ readyHostSet S m f ℓ r j),
        hostCutSample m f ℓ r d j - 1 ∈ Finset.range K := fun j hj =>
      Finset.mem_range.mpr (hH_maps j (hI (Finset.mem_filter.mp hj).1)
          (Finset.mem_filter.mp hj).2).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (I.filter fun j => d ∈ readyHostSet S m f ℓ r j).filter
          (fun j => hostCutSample m f ℓ r d j - 1 = k)
        = I.filter (fun j => d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1) := by
      ext j; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hj, hA⟩, hk⟩ => ⟨hj, hA, by have := (hH_maps j (hI hj) hA).1; omega⟩,
        fun ⟨hj, hA, hk⟩ => ⟨⟨hj, hA⟩, by omega⟩⟩
    rw [hfilt]
    have hcon : ∑ j ∈ I.filter (fun j =>
          d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1),
          val (hostCutSample m f ℓ r d j - 1)
        = ∑ _ ∈ I.filter (fun j =>
          d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1), val k :=
      Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2.2]; simp
    rw [hcon, Finset.sum_const, nsmul_eq_mul]
  have hfiber_L : ∀ (I : Finset ℕ) (hI : I ⊆ Finset.range J) (P : ℕ → Prop)
      [DecidablePred P] (val : ℕ → ℝ≥0∞),
      ∑ j ∈ I, (if P j
          ∧ d ∈ readyLinkSet S m f ℓ r j then val (linkCutSample m f ℓ r d j - 1) else 0)
        = ∑ k ∈ Finset.range K,
            ((I.filter fun j =>
              (P j ∧ d ∈ readyLinkSet S m f ℓ r j) ∧ linkCutSample m f ℓ r d j = k + 1).card : ℝ≥0∞)
              * val k := by
    intro I hI P _ val
    rw [← Finset.sum_filter]
    have hmaps : ∀ j ∈ I.filter (fun j => P j ∧ d ∈ readyLinkSet S m f ℓ r j),
        linkCutSample m f ℓ r d j - 1 ∈ Finset.range K := fun j hj =>
      Finset.mem_range.mpr
        (hL_maps j (hI (Finset.mem_filter.mp hj).1) (Finset.mem_filter.mp hj).2.2).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (I.filter fun j => P j ∧ d ∈ readyLinkSet S m f ℓ r j).filter
          (fun j => linkCutSample m f ℓ r d j - 1 = k)
        = I.filter (fun j =>
            (P j ∧ d ∈ readyLinkSet S m f ℓ r j) ∧ linkCutSample m f ℓ r d j = k + 1) := by
      ext j; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hj, hP, hA⟩, hk⟩ => ⟨hj, ⟨hP, hA⟩, by have := (hL_maps j (hI hj) hA).1; omega⟩,
        fun ⟨hj, ⟨hP, hA⟩, hk⟩ => ⟨⟨hj, hP, hA⟩, by omega⟩⟩
    rw [hfilt]
    have hcon : ∑ j ∈ I.filter (fun j =>
          (P j ∧ d ∈ readyLinkSet S m f ℓ r j) ∧ linkCutSample m f ℓ r d j = k + 1),
          val (linkCutSample m f ℓ r d j - 1)
        = ∑ _ ∈ I.filter (fun j =>
          (P j ∧ d ∈ readyLinkSet S m f ℓ r j) ∧ linkCutSample m f ℓ r d j = k + 1), val k :=
      Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2.2]; simp
    rw [hcon, Finset.sum_const, nsmul_eq_mul]
  let Δt : ℕ → ℝ := fun k => d.outAt f r (k + 1) - d.outAt f r k
  have hΔt_nn : ∀ k, 0 ≤ Δt k := fun k => by
    have h1 := (hd.outAt_succ_sub_bounds r k).1
    have h2 : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
    linarith
  -- Per-sample cell-count bounds (reusing `card_cells_Ioc_le` and `le_card_cells_Ioc` geometry!):
  let wHint : ℕ → ℝ := fun k => (JH_int k).card * ℓ
  let wLint : ℕ → ℝ := fun k => (JL_int k).card * ℓ
  let wJint : ℕ → ℝ := fun k => (JJ_int k).card * ℓ
  let wH : ℕ → ℝ := fun k => (JH_all k).card * ℓ
  let wL : ℕ → ℝ := fun k => (JL_all k).card * ℓ
  let wJ : ℕ → ℝ := fun k => (JJ_all k).card * ℓ
  have hcard_Ioc_ub : ∀ (I : Finset ℕ) (a b shift : ℝ), a ≤ b →
      (∀ j ∈ I, a < (j : ℝ) * ℓ + shift ∧ (j : ℝ) * ℓ + shift ≤ b) →
      (I.card : ℝ) * ℓ ≤ (b - a) + ℓ := fun I a b shift hab hI => by
    by_cases hne : I.Nonempty
    · set jMin := I.min' hne
      set jMax := I.max' hne
      have hsub : I ⊆ Finset.Icc jMin jMax := fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le I j hj, Finset.le_max' I j hj⟩
      have hle : jMin ≤ jMax := Finset.min'_le I jMax (Finset.max'_mem I hne)
      have hcard : I.card ≤ jMax - jMin + 1 := by
        have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
      have hcardR : (I.card : ℝ) ≤ (jMax : ℝ) - (jMin : ℝ) + 1 := by
        have : (I.card : ℝ) ≤ ((jMax - jMin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one] at this; exact this
      have hlo := (hI jMin (Finset.min'_mem I hne)).1
      have hhi := (hI jMax (Finset.max'_mem I hne)).2
      have hmul := mul_le_mul_of_nonneg_right hcardR hℓ.le
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
      linarith
  have hcard_Ioc_lb : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b < (J : ℝ) * ℓ →
      (b - a) - ℓ
        ≤ (((Finset.range J).filter fun j : ℕ =>
            a < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ b).card : ℝ) * ℓ := by
    intro a b ha hab hbJ
    set S_c := (Finset.range J).filter fun j : ℕ => a < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ b
    set lo := ⌊a / ℓ⌋₊ + 1
    set hi := ⌊b / ℓ⌋₊
    have hsub : Finset.Icc lo hi ⊆ S_c := fun j hj => by
      rw [Finset.mem_Icc] at hj
      have hj_gt : a < (j : ℝ) * ℓ := by
        have h1 : a / ℓ < (lo : ℝ) :=
          by dsimp only [lo]; push_cast; exact Nat.lt_floor_add_one (a / ℓ)
        have h2 : (lo : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
        exact (div_lt_iff₀ hℓ).mp (lt_of_lt_of_le h1 h2)
      have hj_le : (j : ℝ) * ℓ ≤ b := by
        have h1 : (hi : ℝ) ≤ b / ℓ := Nat.floor_le (div_nonneg (ha.trans hab) hℓ.le)
        have h2 : (j : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hj.2
        exact (le_div_iff₀ hℓ).mp (h2.trans h1)
      have hj_lt : j < J := by
        exact_mod_cast lt_of_mul_lt_mul_right (lt_of_le_of_lt hj_le hbJ) hℓ.le
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hj_gt, hj_le⟩
    have hcard : hi + 1 - lo ≤ S_c.card := by
      have := Finset.card_le_card hsub; rwa [Nat.card_Icc] at this
    have hcardR : (hi : ℝ) + 1 - (lo : ℝ) ≤ (S_c.card : ℝ) := by
      rcases le_or_gt lo (hi + 1) with hle | hgt
      · have : ((hi + 1 - lo : ℕ) : ℝ) ≤ (S_c.card : ℝ) := by exact_mod_cast hcard
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] at this; exact this
      · have : (hi : ℝ) + 1 < (lo : ℝ) := by exact_mod_cast hgt
        linarith [Nat.cast_nonneg (α := ℝ) S_c.card]
    have hlo_le : (lo : ℝ) ≤ a / ℓ + 1 := by
      dsimp only [lo]; push_cast; linarith [Nat.floor_le (div_nonneg ha hℓ.le)]
    have hhi_gt : b / ℓ - 1 < (hi : ℝ) :=
      by dsimp only [hi]; linarith [Nat.lt_floor_add_one (b / ℓ)]
    have hdiff : (b - a) / ℓ - 1 ≤ (S_c.card : ℝ) := by rw [sub_div]; linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff hℓ.le
    rwa [sub_mul, div_mul_cancel₀ _ hℓ.ne', one_mul] at hmul
  have hwHint_le_Δ : ∀ k, wHint k ≤ Δt k + ℓ := fun k =>
    hcard_Ioc_ub (JH_int k) (d.outAt f r k) (d.outAt f r (k + 1)) 0 (by linarith [hΔt_nn k])
      fun j hj => by
        rw [Finset.mem_filter] at hj
        have hout0 : d.outAt f r 0 < (j : ℝ) * ℓ := by
          have := hj.2.1.2.1; rwa [Draw.outAtM_eq hd] at this
        have hlo : d.outAt f r (hostCutSample m f ℓ r d j - 1) < (j : ℝ) * ℓ :=
          (outSampleFromM_bounds hd r hout0).2.1
        have hhi : (j : ℝ) * ℓ ≤ d.outAt f r (hostCutSample m f ℓ r d j) :=
          le_outAt_outSampleFromM hd r _
        rw [hj.2.2] at hlo hhi; simp only [add_tsub_cancel_right, add_zero] at hlo hhi ⊢
        exact ⟨hlo, hhi⟩
  have hwLint_le_Δ : ∀ k, wLint k ≤ Δt k + ℓ := fun k =>
    hcard_Ioc_ub (JL_int k) (d.outAt f r k) (d.outAt f r (k + 1)) δ (by linarith [hΔt_nn k])
      fun j hj => by
        rw [Finset.mem_filter] at hj
        have hout0 : d.outAt f r 0 < (j : ℝ) * ℓ + δ := by
          have := hj.2.1.2.2.1; rwa [Draw.outAtM_eq hd] at this
        have hlo : d.outAt f r (linkCutSample m f ℓ r d j - 1) < (j : ℝ) * ℓ + δ :=
          (outSampleFromM_bounds hd r hout0).2.1
        have hhi : (j : ℝ) * ℓ + δ ≤ d.outAt f r (linkCutSample m f ℓ r d j) :=
          le_outAt_outSampleFromM hd r _
        rw [hj.2.2] at hlo hhi; simp only [add_tsub_cancel_right] at hlo hhi
        exact ⟨hlo, hhi⟩
  have hwJint_le_wLint : ∀ k, wJint k ≤ wLint k := fun k =>
    mul_le_mul_of_nonneg_right (by
      exact_mod_cast Finset.card_le_card fun j hj => by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, ⟨hj.2.1.1.1, hj.2.1.2⟩, hj.2.2⟩) hℓ.le
  have hwHint_le_wH : ∀ k, wHint k ≤ wH k := fun k =>
    mul_le_mul_of_nonneg_right (by
      exact_mod_cast Finset.card_le_card fun j hj => by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hIco_sub hj.1, hj.2⟩) hℓ.le
  have hwLint_le_wL : ∀ k, wLint k ≤ wL k := fun k =>
    mul_le_mul_of_nonneg_right (by
      exact_mod_cast Finset.card_le_card fun j hj => by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hIco_sub hj.1, hj.2⟩) hℓ.le
  have hwJint_le_wJ : ∀ k, wJint k ≤ wJ k := fun k =>
    mul_le_mul_of_nonneg_right (by
      exact_mod_cast Finset.card_le_card fun j hj => by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hIco_sub hj.1, hj.2⟩) hℓ.le
  have hwLint_le_wH : ∀ k, wLint k ≤ wH k + 2 * ℓ := fun k => by
    by_cases hne : (JL_int k).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hne
      rw [Finset.mem_filter] at hj₀
      have hj₀_ge : (J₀ : ℝ) * ℓ ≤ (j₀ : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hj₀.1).1) hℓ.le
      have hj₀_lt : (j₀ : ℝ) * ℓ < (J₁ : ℝ) * ℓ :=
        mul_lt_mul_of_pos_right (by exact_mod_cast (Finset.mem_Ico.mp hj₀.1).2) hℓ
      have hSk : d ∈ S r k := by
        have := hj₀.2.1.2.2.2; rw [hj₀.2.2] at this; simpa using this
      have hout0 : d.outAt f r 0 < (j₀ : ℝ) * ℓ + δ := by
        have := hj₀.2.1.2.2.1; rwa [Draw.outAtM_eq hd] at this
      have hlo : d.outAt f r (linkCutSample m f ℓ r d j₀ - 1) < (j₀ : ℝ) * ℓ + δ :=
        (outSampleFromM_bounds hd r hout0).2.1
      have hhi : (j₀ : ℝ) * ℓ + δ ≤ d.outAt f r (linkCutSample m f ℓ r d j₀) :=
        le_outAt_outSampleFromM hd r _
      rw [hj₀.2.2] at hlo hhi; simp only [add_tsub_cancel_right] at hlo hhi
      have hstep_k : d.outAt f r (k + 1) - d.outAt f r k ≤ Real.exp m.clockTolerance / m.rate :=
        (hd.outAt_succ_sub_bounds r k).2
      have hka_gt : d.outAt f r k > 0 := by linarith
      have hkb_lt : d.outAt f r (k + 1) < (J : ℝ) * ℓ := by linarith
      have hsub : (Finset.range J).filter (fun j : ℕ =>
            d.outAt f r k < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ d.outAt f r (k + 1)) ⊆ JH_all k := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        have hcut : hostCutSample m f ℓ r d j = k + 1 := by
          unfold hostCutSample
          have hge : k + 1 ≤ outSampleFromM m f d r ((j : ℝ) * ℓ) := by
            by_contra hlt'
            have hle' : outSampleFromM m f d r ((j : ℝ) * ℓ) ≤ k := by omega
            have h1 := le_outAt_outSampleFromM hd r ((j : ℝ) * ℓ)
            have h2 : d.outAt f r (outSampleFromM m f d r ((j : ℝ) * ℓ)) ≤ d.outAt f r k :=
              (hd.deviceTime_strict (some (m.device r)) _).monotone
                (div_le_div_of_nonneg_right (by exact_mod_cast hle') m.rate_pos.le)
            linarith [hj.2.1]
          have hle : outSampleFromM m f d r ((j : ℝ) * ℓ) ≤ k + 1 := by
            by_contra hgt'
            have h1 := outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ) (not_le.mp hgt')
            linarith [hj.2.2]
          omega
        refine ⟨hj.1, ⟨?_, ?_, by rw [hcut]; simpa using hSk⟩, hcut⟩
        · rw [Draw.captureAtM_eq hd]; push_cast; linarith [hj.2.1]
        · rw [Draw.outAtM_eq hd]; linarith [hj.2.1]
      have hlb := hcard_Ioc_lb (d.outAt f r k) (d.outAt f r (k + 1)) hka_gt.le
        (by linarith [hΔt_nn k]) hkb_lt
      have hwH_ge : Δt k - ℓ ≤ wH k := hlb.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card hsub) hℓ.le)
      linarith [hwLint_le_Δ k]
    · have : wLint k = 0 :=
        by dsimp only [wLint]; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      rw [this]; positivity
  -- Clamped per-sample weights `wJ' ≤ wL' ≤ wH' ≤ Δt k` and `telescoping_primal_le`!
  let wH' : ℕ → ℝ := fun k => min (wH k) (Δt k)
  let wL' : ℕ → ℝ := fun k => min (wL k) (wH' k)
  let wJ' : ℕ → ℝ := fun k => min (wJ k) (wL' k)
  have hk_bound : ∀ k ∈ Finset.range K,
      ENNReal.ofReal (wHint k) * v1 + ENNReal.ofReal (wLint k) * (v2 - v1)
        + ENNReal.ofReal (wJint k) * (v3 - v2)
      ≤ (if d ∈ S r k then
            ENNReal.ofReal (Δt k
                * min (levelPenalty c_r target_r δ (bufAtM m f d r k (G r k d))) C_lvl)
          else 0)
        + (if d ∈ S r k then
            ENNReal.ofReal (Δt k)
              * blindStepCost m f u α_b w_b k₀ r s_ed (bufAtM m f d r k (G r k d))
          else 0)
        + ENNReal.ofReal (wH k) * hostCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d))
        + ENNReal.ofReal (wL k)
            * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d))
        + ENNReal.ofReal (wJ k)
            * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d))
        + ENNReal.ofReal (5 * ℓ * C_lvl) := by
    intro k _
    have hH'_nn : 0 ≤ wH' k := le_min (mul_nonneg (Nat.cast_nonneg _) hℓ.le) (hΔt_nn k)
    have hL'_nn : 0 ≤ wL' k := le_min (mul_nonneg (Nat.cast_nonneg _) hℓ.le) hH'_nn
    have hJ'_nn : 0 ≤ wJ' k := le_min (mul_nonneg (Nat.cast_nonneg _) hℓ.le) hL'_nn
    have ha1 : ENNReal.ofReal (wHint k) ≤ ENNReal.ofReal (wH' k) + ENNReal.ofReal ℓ := by
      rw [← ENNReal.ofReal_add hH'_nn hℓ.le]
      exact ENNReal.ofReal_le_ofReal (by
        have h1 : wHint k ≤ wH k + ℓ := by linarith [hwHint_le_wH k]
        have h2 : wHint k ≤ Δt k + ℓ := hwHint_le_Δ k
        dsimp only [wH']; rcases le_total (wH k) (Δt k) with h | h
        · rw [min_eq_left h]; exact h1
        · rw [min_eq_right h]; exact h2)
    have hwL'_ub : wLint k ≤ wL' k + 2 * ℓ := by
      have h1 : wLint k ≤ wL k + 2 * ℓ := by linarith [hwLint_le_wL k]
      have h2 : wLint k ≤ wH' k + 2 * ℓ := by
        dsimp only [wH']; rcases le_total (wH k) (Δt k) with h | h
        · rw [min_eq_left h]; exact hwLint_le_wH k
        · rw [min_eq_right h]; linarith [hwLint_le_Δ k]
      dsimp only [wL']; rcases le_total (wL k) (wH' k) with h | h
      · rw [min_eq_left h]; exact h1
      · rw [min_eq_right h]; exact h2
    have ha2 : ENNReal.ofReal (wLint k) ≤ ENNReal.ofReal (wL' k) + ENNReal.ofReal (2 * ℓ) := by
      rw [← ENNReal.ofReal_add hL'_nn (by positivity)]
      exact ENNReal.ofReal_le_ofReal hwL'_ub
    have ha3 : ENNReal.ofReal (wJint k) ≤ ENNReal.ofReal (wJ' k) + ENNReal.ofReal (2 * ℓ) := by
      rw [← ENNReal.ofReal_add hJ'_nn (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        have h1 : wJint k ≤ wJ k + 2 * ℓ := by linarith [hwJint_le_wJ k]
        have h2 : wJint k ≤ wL' k + 2 * ℓ := by linarith [hwJint_le_wLint k, hwL'_ub]
        dsimp only [wJ']; rcases le_total (wJ k) (wL' k) with h | h
        · rw [min_eq_left h]; exact h1
        · rw [min_eq_right h]; exact h2)
    have hstepA : ENNReal.ofReal (wHint k) * v1 + ENNReal.ofReal (wLint k) * (v2 - v1)
          + ENNReal.ofReal (wJint k) * (v3 - v2)
        ≤ ENNReal.ofReal (wH' k) * v1 + ENNReal.ofReal (wL' k) * (v2 - v1)
          + ENNReal.ofReal (wJ' k) * (v3 - v2) + ENNReal.ofReal (5 * ℓ * C_lvl) := by
      have hm1 : ENNReal.ofReal (wHint k) * v1
          ≤ ENNReal.ofReal (wH' k) * v1 + ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl := by
        calc _ ≤ (ENNReal.ofReal (wH' k) + ENNReal.ofReal ℓ) * v1 := mul_le_mul_left ha1 _
          _ = ENNReal.ofReal (wH' k) * v1 + ENNReal.ofReal ℓ * v1 := add_mul _ _ _
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hv1C _)
      have hm2 : ENNReal.ofReal (wLint k) * (v2 - v1)
          ≤ ENNReal.ofReal (wL' k) * (v2 - v1) + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl := by
        calc _ ≤ (ENNReal.ofReal (wL' k) + ENNReal.ofReal (2 * ℓ)) * (v2 - v1) :=
              mul_le_mul_left ha2 _
          _ = ENNReal.ofReal (wL' k) * (v2 - v1) + ENNReal.ofReal (2 * ℓ) * (v2 - v1) :=
              add_mul _ _ _
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hv21C _)
      have hm3 : ENNReal.ofReal (wJint k) * (v3 - v2)
          ≤ ENNReal.ofReal (wJ' k) * (v3 - v2) + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl := by
        calc _ ≤ (ENNReal.ofReal (wJ' k) + ENNReal.ofReal (2 * ℓ)) * (v3 - v2) :=
              mul_le_mul_left ha3 _
          _ = ENNReal.ofReal (wJ' k) * (v3 - v2) + ENNReal.ofReal (2 * ℓ) * (v3 - v2) :=
              add_mul _ _ _
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hv32C _)
      have h5 : ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl
            + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl
            + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl
          = ENNReal.ofReal (5 * ℓ * C_lvl) := by
        rw [← ENNReal.ofReal_mul hℓ.le, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      calc _ ≤ _ := add_le_add (add_le_add hm1 hm2) hm3
        _ = ENNReal.ofReal (wH' k) * v1 + ENNReal.ofReal (wL' k) * (v2 - v1)
              + ENNReal.ofReal (wJ' k) * (v3 - v2)
              + (ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl
                + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl
                + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl) := by ring
        _ = _ := by rw [h5]
    by_cases hSk : d ∈ S r k
    · rw [ite_eq_left hSk, ite_eq_left hSk]
      set B := bufAtM m f d r k (G r k d)
      have hB0 : 0 ≤ B := bufAtM_nonneg m f d r k (G r k d)
      have hv1_le : v1 ≤ (ENNReal.ofReal (min (levelPenalty c_r target_r δ B) C_lvl)
          + blindStepCost m f u α_b w_b k₀ r s_ed B) + hostCurveDisc m f wM wD u C_cap ℓ M r B := by
        dsimp only [v1]; unfold tiltedV1Disc; dsimp only; rw [hδ_eq]
        exact iInf₂_le B (Set.mem_Ici.mpr hB0)
      have hv2_le : v2 ≤ (ENNReal.ofReal (min (levelPenalty c_r target_r δ B) C_lvl)
          + blindStepCost m f u α_b w_b k₀ r s_ed B) + hostCurveDisc m f wM wD u C_cap ℓ M r B
          + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B := by
        dsimp only [v2]; unfold tiltedV2Disc; dsimp only; rw [hδ_eq]
        exact iInf₂_le B (Set.mem_Ici.mpr hB0)
      have hv3_le : v3 ≤ (ENNReal.ofReal (min (levelPenalty c_r target_r δ B) C_lvl)
          + blindStepCost m f u α_b w_b k₀ r s_ed B) + hostCurveDisc m f wM wD u C_cap ℓ M r B
          + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B
          + jitterCurveDisc m f wM wD u C_cap ℓ M r B := by
        dsimp only [v3]; unfold tiltedV3Disc; dsimp only; rw [hδ_eq]
        exact iInf₂_le B (Set.mem_Ici.mpr hB0)
      have htel := telescoping_primal_le
        (Δ := ENNReal.ofReal (Δt k))
        (wH := ENNReal.ofReal (wH' k)) (wL := ENNReal.ofReal (wL' k)) (wJ := ENNReal.ofReal (wJ' k))
        (v1 := v1) (v2 := v2) (v3 := v3)
        (g := ENNReal.ofReal (min (levelPenalty c_r target_r δ B) C_lvl)
          + blindStepCost m f u α_b w_b k₀ r s_ed B)
        (φH := hostCurveDisc m f wM wD u C_cap ℓ M r B)
        (φL := linkSlowCurveDisc m f wM wD u C_cap ℓ M r B)
        (φJ := jitterCurveDisc m f wM wD u C_cap ℓ M r B)
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
        hv12 hv23 hv1_le hv2_le hv3_le
      have hmul_g : ENNReal.ofReal (Δt k)
          * (ENNReal.ofReal (min (levelPenalty c_r target_r δ B) C_lvl)
            + blindStepCost m f u α_b w_b k₀ r s_ed B)
          = ENNReal.ofReal (Δt k * min (levelPenalty c_r target_r δ B) C_lvl)
            + ENNReal.ofReal (Δt k) * blindStepCost m f u α_b w_b k₀ r s_ed B := by
        rw [mul_add, ENNReal.ofReal_mul (hΔt_nn k)]
      have hwH_le : ENNReal.ofReal (wH' k) ≤ ENNReal.ofReal (wH k) :=
        ENNReal.ofReal_le_ofReal (min_le_left _ _)
      have hwL_le : ENNReal.ofReal (wL' k) ≤ ENNReal.ofReal (wL k) :=
        ENNReal.ofReal_le_ofReal (min_le_left _ _)
      have hwJ_le : ENNReal.ofReal (wJ' k) ≤ ENNReal.ofReal (wJ k) :=
        ENNReal.ofReal_le_ofReal (min_le_left _ _)
      refine hstepA.trans (add_le_add (htel.trans ?_) le_rfl)
      rw [hmul_g]
      gcongr
    · have hJH0 : JH_all k = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
        rw [Finset.mem_filter] at hj
        have h := hj.2.1.2.2; rw [hj.2.2] at h; exact hSk (by simpa using h)
      have hwH0 : wH k = 0 := by dsimp only [wH]; rw [hJH0]; simp
      have hwH'0 : wH' k = 0 := by dsimp only [wH']; rw [hwH0, min_eq_left (hΔt_nn k)]
      have hwL'0 : wL' k = 0 := by
        dsimp only [wL']; rw [hwH'0, min_eq_right (mul_nonneg (Nat.cast_nonneg _) hℓ.le)]
      have hwJ'0 : wJ' k = 0 := by
        dsimp only [wJ']; rw [hwL'0, min_eq_right (mul_nonneg (Nat.cast_nonneg _) hℓ.le)]
      refine hstepA.trans ?_
      rw [hwH'0, hwL'0, hwJ'0, ENNReal.ofReal_zero, zero_mul, zero_mul, zero_mul,
        zero_add, zero_add, zero_add]
      exact le_add_self
  have hLHS1 : ∑ j ∈ Finset.Ico J₀ J₁,
        (if d ∈ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
      = ∑ k ∈ Finset.range K, ENNReal.ofReal (wHint k) * v1 := by
    rw [hfiber_H (Finset.Ico J₀ J₁) hIco_sub (fun _ => ENNReal.ofReal ℓ * v1)]
    refine Finset.sum_congr rfl fun k _ => by
      dsimp only [wHint, JH_int]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hLHS2 : ∑ j ∈ Finset.Ico J₀ J₁,
        (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v2 - v1) else 0)
      = ∑ k ∈ Finset.range K, ENNReal.ofReal (wLint k) * (v2 - v1) := by
    simp_rw [Set.mem_inter_iff]
    rw [hfiber_L (Finset.Ico J₀ J₁) hIco_sub (fun j => d ∈ hostClearSet m f r ((j : ℝ) * ℓ))
      (fun _ => ENNReal.ofReal ℓ * (v2 - v1))]
    refine Finset.sum_congr rfl fun k _ => by
      dsimp only [wLint, JL_int]; simp_rw [Set.mem_inter_iff]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hLHS3 : ∑ j ∈ Finset.Ico J₀ J₁,
        (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v3 - v2) else 0)
      = ∑ k ∈ Finset.range K, ENNReal.ofReal (wJint k) * (v3 - v2) := by
    simp_rw [Set.mem_inter_iff]
    rw [hfiber_L (Finset.Ico J₀ J₁) hIco_sub
      (fun j => d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∈ linkIdleSet m r ((j : ℝ) * ℓ))
      (fun _ => ENNReal.ofReal ℓ * (v3 - v2))]
    refine Finset.sum_congr rfl fun k _ => by
      dsimp only [wJint, JJ_int]; simp_rw [Set.mem_inter_iff]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hRHS1 : ∑ j ∈ Finset.range J,
        (if d ∈ readyHostSet S m f ℓ r j then
          ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j d)
        else 0)
      = ∑ k ∈ Finset.range K,
          ENNReal.ofReal (wH k)
            * hostCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)) := by
    unfold bufHostAt
    rw [hfiber_H (Finset.range J) (Finset.Subset.refl _)
      (fun k => ENNReal.ofReal ℓ
          * hostCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)))]
    refine Finset.sum_congr rfl fun k _ => by
      dsimp only [wH, JH_all]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hRHS2 : ∑ j ∈ Finset.range J,
        (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
        else 0)
      = ∑ k ∈ Finset.range K,
          ENNReal.ofReal (wL k)
            * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)) := by
    unfold bufLinkAt; simp_rw [Set.mem_inter_iff]
    rw [hfiber_L (Finset.range J) (Finset.Subset.refl _)
      (fun j => d ∈ hostClearSet m f r ((j : ℝ) * ℓ))
      (fun k => ENNReal.ofReal ℓ
          * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)))]
    refine Finset.sum_congr rfl fun k _ => by
      dsimp only [wL, JL_all]; simp_rw [Set.mem_inter_iff]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hRHS3 : ∑ j ∈ Finset.range J,
        (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
        else 0)
      = ∑ k ∈ Finset.range K,
          ENNReal.ofReal (wJ k)
            * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)) := by
    unfold bufLinkAt; simp_rw [Set.mem_inter_iff]
    rw [hfiber_L (Finset.range J) (Finset.Subset.refl _)
      (fun j => d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∈ linkIdleSet m r ((j : ℝ) * ℓ))
      (fun k => ENNReal.ofReal ℓ
          * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)))]
    refine Finset.sum_congr rfl fun k _ => by
      dsimp only [wJ, JJ_all]; simp_rw [Set.mem_inter_iff]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  rw [hLHS1, hLHS2, hLHS3, hRHS1, hRHS2, hRHS3]
  have hsum := Finset.sum_le_sum hk_bound
  simp only [Finset.sum_add_distrib] at hsum
  have h5K : ∑ _ ∈ Finset.range K, ENNReal.ofReal (5 * ℓ * C_lvl)
      = ENNReal.ofReal (5 * (K : ℝ) * ℓ * C_lvl) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
    congr 1; ring
  rwa [h5K] at hsum

/-- Exact full-space finite-`n` expectation lower bound on `tiltedCellObs` using independence of
`edgeSplits` from sender-anchored `hostClearSet` / `linkIdleSet`! -/
theorem lintegral_tiltedCellObs_ge [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_cap C_lvl ℓ α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1) (hℓ : 0 ≤ ℓ)
    (M k₀ : ℕ) {r : Fin R} (hr : m.host r ≠ m.sender) (J₀ J₁ : ℕ) :
    ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ)
        * tiltedRemoteLevelFloorDisc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
      ≤ ∫⁻ ω, tiltedCellObs m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r J₀ J₁
          (D ω) ∂P := by
  classical
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  set v1 : (Edge H → ℝ) → ℝ≥0∞ :=
    tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
  set v2 : (Edge H → ℝ) → ℝ≥0∞ :=
    tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
  set v3 : (Edge H → ℝ) → ℝ≥0∞ :=
    tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
  have hv1m : Measurable v1 :=
    measurable_tiltedV1Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r
  have hv2m : Measurable v2 :=
    measurable_tiltedV2Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r
  have hv3m : Measurable v3 :=
    measurable_tiltedV3Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r
  have hlaw_s : P.map (fun ω => (D ω).edgeSplits) = splitPrior m := by
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    have hind_s : iIndepFun (fun (z : Edge H) ω => (D ω).part o (.split z)) P :=
      (hD.independent o).precomp fun _ _ h => by injection h
    have hmap := hind_s.map_fun_eq_infinitePi_map₀ hXsm
    have _ : ∀ z : Edge H, IsProbabilityMeasure (P.map fun ω => (D ω).edgeSplits z) :=
      fun z => (Measure.isProbabilityMeasure_map_iff (hXsm.eval z)).mpr hprob
    rw [hmap, Measure.infinitePi_eq_pi]
    congr 1; funext z
    have hne : (o z).1.1 ≠ (o z).1.2 := fun he =>
      z.2 (by rw [← (o z).2, he]; exact Sym2.mk_isDiag_iff.mpr rfl)
    rw [m.edgeShape_orient o z]; exact (hD.split_law _ _ hne).map_eq
  -- Independence of `edgeSplits` from `(hostPaused m.sender, linkPaused m.sender (m.host r), outage
  -- ...)`!
  let S_sp : Set (Part H R) := {p | match p with | .split _ => true | _ => false}
  let S_hl : Set (Part H R) :=
    {.hostPaused m.sender, .linkPaused m.sender (m.host r), .outage m.sender (m.host r)}
  have hdisj : Disjoint S_sp S_hl := Set.disjoint_left.mpr fun p h1 h2 => by
    rcases h2 with rfl | rfl | rfl <;> simp [S_sp] at h1
  have hind_set := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
    fun p => (measurable_part o p).comp_aemeasurable hm
  have hφ_sp : Measurable fun (v : (p : S_sp) → p.1.Val) (z : Edge H) => (v ⟨.split z, rfl⟩ : ℝ) :=
    measurable_pi_iff.mpr fun z => measurable_pi_apply (⟨.split z, rfl⟩ : S_sp)
  have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
    measurable_edgeSplits.comp_aemeasurable hm
  have hcell_ind : ∀ (E : Set (Draw H R)) (fE : ((p : S_hl) → p.1.Val) → ℝ≥0∞)
      (hfE : Measurable fE)
      (hE_eq : ∀ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) (D ω) = fE (fun p => (D ω).part o p.1))
      (g : (Edge H → ℝ) → ℝ≥0∞) (hg : Measurable g),
      ∫⁻ ω, (if D ω ∈ E then g (D ω).edgeSplits else 0) ∂P
        = (∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P) * ∫⁻ s, g s ∂(splitPrior m) := by
    intro E fE hfE hE_eq g hg
    have hind_fg : IndepFun (fun ω => g (D ω).edgeSplits)
        (fun ω => fE (fun p => (D ω).part o p.1)) P := hind_set.comp (hg.comp hφ_sp) hfE
    have hrew : ∀ ω, (if D ω ∈ E then g (D ω).edgeSplits else 0)
        = g (D ω).edgeSplits * fE (fun p => (D ω).part o p.1) := fun ω => by
      rw [← hE_eq ω]; by_cases h : D ω ∈ E <;> simp [h]
    simp_rw [hrew]
    rw [indepFun_lintegral_mul (X := fun ω => g (D ω).edgeSplits)
      (Y := fun ω => fE (fun p => (D ω).part o p.1))
      (hg.comp_aemeasurable hXsm)
      (hfE.comp_aemeasurable
        ((measurable_pi_iff.mpr fun p : S_hl => measurable_part o p.1).comp_aemeasurable hm))
      hind_fg,
      ← lintegral_map' hg.aemeasurable hXsm, hlaw_s, mul_comm]
    congr 1; exact lintegral_congr fun ω => (hE_eq ω).symm
  have hhc_fac : ∀ j : ℕ, ∃ fE : ((p : S_hl) → p.1.Val) → ℝ≥0∞, Measurable fE ∧
      ∀ ω, (hostClearSet m f r ((j : ℝ) * ℓ)).indicator (fun _ => (1 : ℝ≥0∞)) (D ω)
        = fE (fun p => (D ω).part o p.1) := fun j => by
    let θ := (j : ℝ) * ℓ
    let A : Set ((p : S_hl) → p.1.Val) :=
      if f.hostPauseRate m.sender = 0 then Set.univ
      else {v | GenerativeWorld.backlogM (v ⟨.hostPaused m.sender, Or.inl rfl⟩ : Time → ℝ) θ = 0
        ∧ (v ⟨.hostPaused m.sender, Or.inl rfl⟩ : Time → ℝ) (θ + f.roundTrip m.sender (m.host r))
          - (v ⟨.hostPaused m.sender, Or.inl rfl⟩ : Time → ℝ) θ = 0}
    have hAm : MeasurableSet A := by
      dsimp only [A]; split_ifs
      · exact MeasurableSet.univ
      · have hmH : Measurable fun v : (p : S_hl) → p.1.Val =>
            (v ⟨.hostPaused m.sender, Or.inl rfl⟩ : Time → ℝ) :=
          measurable_pi_apply _
        exact ((measurableSet_singleton 0).preimage
            (GenerativeWorld.measurable_backlogM_comp hmH measurable_const)).inter
          ((measurableSet_singleton 0).preimage
            (((measurable_pi_apply _).comp hmH).sub ((measurable_pi_apply _).comp hmH)))
    refine ⟨A.indicator (fun _ => (1 : ℝ≥0∞)), measurable_const.indicator hAm, fun ω => ?_⟩
    have hiff : D ω ∈ hostClearSet m f r θ ↔ (fun p : S_hl => (D ω).part o p.1) ∈ A := by
      unfold hostClearSet; dsimp only [A]; split_ifs <;> rfl
    by_cases h : D ω ∈ hostClearSet m f r θ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
  have hhl_fac : ∀ j : ℕ, ∃ fE : ((p : S_hl) → p.1.Val) → ℝ≥0∞, Measurable fE ∧
      ∀ ω, (hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)).indicator
          (fun _ => (1 : ℝ≥0∞)) (D ω)
        = fE (fun p => (D ω).part o p.1) := fun j => by
    let θ := (j : ℝ) * ℓ
    obtain ⟨fH, hfHm, hfH⟩ := hhc_fac j
    let B : Set ((p : S_hl) → p.1.Val) :=
      {v | GenerativeWorld.backlogM
            (v ⟨.linkPaused m.sender (m.host r), Or.inr (Or.inl rfl)⟩ : Time → ℝ) θ = 0
        ∧ GenerativeWorld.backlogM
            (v ⟨.outage m.sender (m.host r), Or.inr (Or.inr rfl)⟩ : Time → ℝ) θ = 0}
    have hBm : MeasurableSet B := by
      have hmP : Measurable fun v : (p : S_hl) → p.1.Val =>
          (v ⟨.linkPaused m.sender (m.host r), Or.inr (Or.inl rfl)⟩ : Time → ℝ) :=
        measurable_pi_apply _
      have hmO : Measurable fun v : (p : S_hl) → p.1.Val =>
          (v ⟨.outage m.sender (m.host r), Or.inr (Or.inr rfl)⟩ : Time → ℝ) :=
        measurable_pi_apply _
      exact ((measurableSet_singleton 0).preimage
          (GenerativeWorld.measurable_backlogM_comp hmP measurable_const)).inter
        ((measurableSet_singleton 0).preimage
          (GenerativeWorld.measurable_backlogM_comp hmO measurable_const))
    refine ⟨fun v => fH v * B.indicator (fun _ => (1 : ℝ≥0∞)) v,
      hfHm.mul (measurable_const.indicator hBm), fun ω => ?_⟩
    dsimp only
    rw [← hfH ω]
    have hiff : D ω ∈ linkIdleSet m r θ ↔ (fun p : S_hl => (D ω).part o p.1) ∈ B := Iff.rfl
    by_cases h1 : D ω ∈ hostClearSet m f r θ <;> by_cases h2 : D ω ∈ linkIdleSet m r θ
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_inter h1 h2),
        Set.indicator_of_mem (hiff.mp h2), mul_one]
    · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (mt hiff.mpr h2),
        Set.indicator_of_notMem (fun h : D ω ∈ hostClearSet m f r θ ∩ linkIdleSet m r θ => h2 h.2),
        mul_zero]
    · rw [Set.indicator_of_notMem h1,
        Set.indicator_of_notMem (fun h : D ω ∈ hostClearSet m f r θ ∩ linkIdleSet m r θ => h1 h.1),
        zero_mul]
    · rw [Set.indicator_of_notMem h1,
        Set.indicator_of_notMem (fun h : D ω ∈ hostClearSet m f r θ ∩ linkIdleSet m r θ => h1 h.1),
        zero_mul]
  -- Evaluate `∫⁻ ω, tiltedCellObs ... (D ω) ∂P`:
  have hT1m : AEMeasurable (fun ω =>
      ∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1 (D ω).edgeSplits) P :=
    Finset.aemeasurable_fun_sum _ fun _ _ => (measurable_const.mul hv1m).comp_aemeasurable hXsm
  have hT2m : AEMeasurable (fun ω => ∑ j ∈ Finset.Ico J₀ J₁,
      if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
        ENNReal.ofReal ℓ * (v2 (D ω).edgeSplits - v1 (D ω).edgeSplits) else 0) P :=
    Finset.aemeasurable_fun_sum _ fun j _ =>
      (Measurable.ite (measurableSet_hostClearSet m f r ((j : ℝ) * ℓ))
        (measurable_const.mul ((hv2m.sub hv1m).comp (measurable_edgeSplits (R := R))))
        measurable_const).comp_aemeasurable hm
  have hT12m : AEMeasurable (fun ω =>
      (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1 (D ω).edgeSplits)
        + (∑ j ∈ Finset.Ico J₀ J₁,
            if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v2 (D ω).edgeSplits - v1 (D ω).edgeSplits) else 0)) P :=
    hT1m.add hT2m
  have hL1 : ∫⁻ ω, ∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1 (D ω).edgeSplits ∂P
      = ∑ _ ∈ Finset.Ico J₀ J₁, ∫⁻ ω, ENNReal.ofReal ℓ * v1 (D ω).edgeSplits ∂P :=
    lintegral_finsetSum' _ fun _ _ => (measurable_const.mul hv1m).comp_aemeasurable hXsm
  have hL2 : ∫⁻ ω, ∑ j ∈ Finset.Ico J₀ J₁,
        (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
          ENNReal.ofReal ℓ * (v2 (D ω).edgeSplits - v1 (D ω).edgeSplits) else 0) ∂P
      = ∑ j ∈ Finset.Ico J₀ J₁, ∫⁻ ω,
          (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v2 (D ω).edgeSplits - v1 (D ω).edgeSplits) else 0) ∂P :=
    lintegral_finsetSum' _ fun j _ =>
      (Measurable.ite (measurableSet_hostClearSet m f r ((j : ℝ) * ℓ))
        (measurable_const.mul ((hv2m.sub hv1m).comp (measurable_edgeSplits (R := R))))
        measurable_const).comp_aemeasurable hm
  have hL3 : ∫⁻ ω, ∑ j ∈ Finset.Ico J₀ J₁,
        (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
          ENNReal.ofReal ℓ * (v3 (D ω).edgeSplits - v2 (D ω).edgeSplits) else 0) ∂P
      = ∑ j ∈ Finset.Ico J₀ J₁, ∫⁻ ω,
          (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v3 (D ω).edgeSplits - v2 (D ω).edgeSplits) else 0) ∂P :=
    lintegral_finsetSum' _ fun j _ =>
      (Measurable.ite ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
          (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ)))
        (measurable_const.mul ((hv3m.sub hv2m).comp (measurable_edgeSplits (R := R))))
        measurable_const).comp_aemeasurable hm
  change _ ≤ ∫⁻ ω, ((∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1 (D ω).edgeSplits)
      + (∑ j ∈ Finset.Ico J₀ J₁,
          if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v2 (D ω).edgeSplits - v1 (D ω).edgeSplits) else 0))
      + (∑ j ∈ Finset.Ico J₀ J₁,
          if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v3 (D ω).edgeSplits - v2 (D ω).edgeSplits) else 0) ∂P
  rw [lintegral_add_left' hT12m, lintegral_add_left' hT1m, hL1, hL2, hL3]
  have hI1 : ∀ j ∈ Finset.Ico J₀ J₁,
      ∫⁻ ω, ENNReal.ofReal ℓ * v1 (D ω).edgeSplits ∂P
        = ENNReal.ofReal ℓ * ∫⁻ s, v1 s ∂(splitPrior m) := fun _ _ => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_map' hv1m.aemeasurable hXsm,
      hlaw_s]
  have hI2 : ∀ j ∈ Finset.Ico J₀ J₁,
      ENNReal.ofReal ℓ * (ENNReal.ofReal (hostClearProb m f r) * ∫⁻ s, (v2 s
          - v1 s) ∂(splitPrior m))
        ≤ ∫⁻ ω, (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v2 (D ω).edgeSplits - v1 (D ω).edgeSplits) else 0) ∂P :=
              fun j _ => by
    obtain ⟨fH, hfHm, hfH⟩ := hhc_fac j
    rw [hcell_ind _ fH hfHm hfH (fun s => ENNReal.ofReal ℓ * (v2 s - v1 s))
        (measurable_const.mul (hv2m.sub hv1m)),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, mul_comm (ENNReal.ofReal ℓ),
      mul_assoc]
    have hP_ge : ENNReal.ofReal (hostClearProb m f r)
        ≤ ∫⁻ ω, (hostClearSet m f r ((j : ℝ) * ℓ)).indicator (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P := by
      have hpre_m := hm.nullMeasurable (measurableSet_hostClearSet m f r ((j : ℝ) * ℓ))
      have hrew : (fun ω => (hostClearSet m f r ((j : ℝ) * ℓ)).indicator (fun _ =>
          (1 : ℝ≥0∞)) (D ω))
          = (D ⁻¹' hostClearSet m f r ((j : ℝ) * ℓ)).indicator (1 : Ω → ℝ≥0∞) := by
        funext ω; by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) <;> simp [hc]
      rw [hrew, lintegral_indicator_one₀ hpre_m]
      exact hD.measure_hostClear_ge r (mul_nonneg (Nat.cast_nonneg j) hℓ)
    exact mul_le_mul_left hP_ge _
  have hI3 : ∀ j ∈ Finset.Ico J₀ J₁,
      ENNReal.ofReal ℓ * (ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
            * ∫⁻ s, (v3 s - v2 s) ∂(splitPrior m))
        ≤ ∫⁻ ω, (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v3 (D ω).edgeSplits - v2 (D ω).edgeSplits) else 0) ∂P :=
              fun j _ => by
    obtain ⟨fHL, hfHLm, hfHL⟩ := hhl_fac j
    have hci := hcell_ind _ fHL hfHLm hfHL (fun s => ENNReal.ofReal ℓ * (v3 s - v2 s))
      (measurable_const.mul (hv3m.sub hv2m))
    have hci' : ∫⁻ ω, (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ)
        * ℓ) then
          ENNReal.ofReal ℓ * (v3 (D ω).edgeSplits - v2 (D ω).edgeSplits) else 0) ∂P
        = (∫⁻ ω, (hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)).indicator
            (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P)
          * ∫⁻ s, ENNReal.ofReal ℓ * (v3 s - v2 s) ∂(splitPrior m) :=
      (lintegral_congr fun ω => by
        by_cases h : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) <;>
          simp [h]).trans hci
    rw [hci', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      mul_comm (ENNReal.ofReal ℓ), mul_assoc]
    have hP_ge : ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
        ≤ ∫⁻ ω, (hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)).indicator
            (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P := by
      have hpre_m := hm.nullMeasurable ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
        (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ)))
      have hrew : (fun ω => (hostClearSet m f r ((j : ℝ) * ℓ)
            ∩ linkIdleSet m r ((j : ℝ) * ℓ)).indicator (fun _ => (1 : ℝ≥0∞)) (D ω))
          = (D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ))).indicator
              (1 : Ω → ℝ≥0∞) := by
        funext ω
        simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_inter_iff]
        by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ)
            ∧ D ω ∈ linkIdleSet m r ((j : ℝ) * ℓ) <;> simp [hc]
      rw [hrew, lintegral_indicator_one₀ hpre_m]
      exact hD.measure_hostClear_inter_linkIdle_ge r (mul_nonneg (Nat.cast_nonneg j) hℓ)
    exact mul_le_mul_left hP_ge _
  have htel_int : tiltedRemoteLevelFloorDisc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
      = (∫⁻ s, v1 s ∂(splitPrior m))
        + ENNReal.ofReal (hostClearProb m f r) * (∫⁻ s, (v2 s - v1 s) ∂(splitPrior m))
        + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
            * (∫⁻ s, (v3 s - v2 s) ∂(splitPrior m)) := by
    unfold tiltedRemoteLevelFloorDisc
    rw [ite_eq_right hr]; dsimp only
    have h12m : Measurable fun s =>
        v1 s + ENNReal.ofReal (hostClearProb m f r) * (v2 s - v1 s) :=
      hv1m.add (measurable_const.mul (hv2m.sub hv1m))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left hv1m, ← lintegral_add_left h12m]
    refine lintegral_congr fun s =>
      convex_comb_eq_telescoping (hostClearProb_pos m f r).le (hostClearProb_le_one m f r)
        (linkIdleProb_pos m f r).le (linkIdleProb_le_one m f r)
        (tiltedV1Disc_le_tiltedV2Disc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        (tiltedV2Disc_le_tiltedV3Disc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  rw [htel_int, Finset.sum_congr rfl hI1]
  have hsum_const : ∀ a : ℝ≥0∞, ∑ _ ∈ Finset.Ico J₀ J₁, (ENNReal.ofReal ℓ * a)
      = ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ) * a := fun a => by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  calc ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ) * _
      = (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * ∫⁻ s, v1 s ∂(splitPrior m))
        + (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ
            * (ENNReal.ofReal (hostClearProb m f r) * ∫⁻ s, (v2 s - v1 s) ∂(splitPrior m)))
        + (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ
            * (ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
                * ∫⁻ s, (v3 s - v2 s) ∂(splitPrior m))) := by
          rw [mul_add, mul_add, hsum_const, hsum_const, hsum_const]
    _ ≤ _ := add_le_add (add_le_add le_rfl (Finset.sum_le_sum hI2)) (Finset.sum_le_sum hI3)

/-- **Exact finite-`n` gauge-fiber expectation lower bound on `tiltedCellObs` (Branch 2):**
NO ergodic theorem needed! By sender-anchored gauge invariance of `hostClearSet`/`linkIdleSet`,
three-way independence of `(edgeSplits, offset, rest)`, and `lintegral_splitPrior_fiberMeasure_eq`,
the `P`-expectation of the fiber-averaged `tiltedCellObs` on `interiorOffsets m f` is bounded
below by `interiorProb m f * (J₁ - J₀) * ℓ * tiltedRemoteLevelFloorDisc` at EVERY finite `n`! -/
theorem lintegral_fiber_tiltedCellObs_ge [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_cap C_lvl ℓ α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1) (hℓ : 0 ≤ ℓ)
    (M k₀ : ℕ) {r : Fin R} (hr : m.host r ≠ m.sender) (J₀ J₁ : ℕ) :
    interiorProb m f * (ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ)
        * tiltedRemoteLevelFloorDisc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r)
      ≤ ∫⁻ ω, (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, tiltedCellObs m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
              J₀ J₁ (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits))
          (D ω) ∂P := by
  classical
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  set v1 : (Edge H → ℝ) → ℝ≥0∞ :=
    tiltedV1Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
  set v2 : (Edge H → ℝ) → ℝ≥0∞ :=
    tiltedV2Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
  set v3 : (Edge H → ℝ) → ℝ≥0∞ :=
    tiltedV3Disc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
  have hv1m : Measurable v1 :=
    measurable_tiltedV1Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r
  have hv2m : Measurable v2 :=
    measurable_tiltedV2Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r
  have hv3m : Measurable v3 :=
    measurable_tiltedV3Disc m f c_r target_r hwM hwD hu1 C_cap C_lvl ℓ α_b w_b M k₀ r
  -- Fiber-averaged functions of `s : Edge H → ℝ`:
  let g_fib (g : (Edge H → ℝ) → ℝ≥0∞) (s : Edge H → ℝ) : ℝ≥0∞ :=
    ∫⁻ δ, g (shiftEdgeSplits m f s δ) ∂(fiberMeasure m f s)
  have hg_fib_m : ∀ {g : (Edge H → ℝ) → ℝ≥0∞}, Measurable g → Measurable (g_fib g) :=
    fun {g} hg => by
    have heq : g_fib g = fun s => (fiberZ m f s)⁻¹
        * ∫⁻ δ, fiberWeight m f s δ * g (shiftEdgeSplits m f s δ) ∂volume := funext fun s => by
      unfold g_fib fiberMeasure
      rw [lintegral_smul_measure, smul_eq_mul]
      congr 1
      exact lintegral_withDensity_eq_lintegral_mul volume
        ((measurable_fiberWeight m f).comp (measurable_const.prodMk measurable_id))
        (hg.comp ((measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id)))
    rw [heq]
    exact (measurable_fiberZ m f).inv.mul
      (((measurable_fiberWeight m f).mul (hg.comp
          (measurable_shiftEdgeSplits m f))).lintegral_prod_right')
  -- Pull `hostClearSet` and `linkIdleSet` OUT of `∫⁻ δ ∂(fiberMeasure)` using 6A!
  have hfib_pull : ∀ ω,
      (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, tiltedCellObs m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
            J₀ J₁ (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits))
        (D ω)
      = (interiorOffsets m f).indicator (fun _ => (1 : ℝ≥0∞)) (D ω)
        * ((∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * g_fib v1 (D ω).edgeSplits)
          + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * g_fib (fun s => v2 s - v1 s) (D ω).edgeSplits else 0)
          + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * g_fib (fun s => v3 s - v2 s) (D ω).edgeSplits else 0)) := by
    intro ω
    have hs := hD.shaped ω
    by_cases hmem : D ω ∈ interiorOffsets m f
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, one_mul]
      have hsh_s : ∀ δ, ((D ω).gaugeShift m f (extendDelta m δ)).edgeSplits
          = shiftEdgeSplits m f (D ω).edgeSplits δ := fun _ => rfl
      have hterm_eq : ∀ δ, tiltedCellObs m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
            J₀ J₁ ((D ω).gaugeShift m f (extendDelta m δ))
          = (∑ _ ∈ Finset.Ico J₀ J₁,
              ENNReal.ofReal ℓ * v1 (shiftEdgeSplits m f (D ω).edgeSplits δ))
            + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * (v2 (shiftEdgeSplits m f (D ω).edgeSplits δ)
                  - v1 (shiftEdgeSplits m f (D ω).edgeSplits δ)) else 0)
            + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * (v3 (shiftEdgeSplits m f (D ω).edgeSplits δ)
                  - v2 (shiftEdgeSplits m f (D ω).edgeSplits δ)) else 0) := fun δ => by
        unfold tiltedCellObs; dsimp only
        simp_rw [hsh_s δ, Set.mem_inter_iff, gaugeShift_mem_hostClearSet_iff hs δ,
          gaugeShift_mem_linkIdleSet_iff hs δ]
        rfl
      simp_rw [hterm_eq]
      have hsh_m : Measurable fun δ : NonSender m → ℝ => shiftEdgeSplits m f (D ω).edgeSplits δ :=
        (measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id)
      have h1m : Measurable fun δ => ∑ _ ∈ Finset.Ico J₀ J₁,
          ENNReal.ofReal ℓ * v1 (shiftEdgeSplits m f (D ω).edgeSplits δ) :=
        Finset.measurable_sum _ fun _ _ => measurable_const.mul (hv1m.comp hsh_m)
      have h2m : Measurable fun δ => ∑ j ∈ Finset.Ico J₀ J₁,
          if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v2 (shiftEdgeSplits m f (D ω).edgeSplits δ)
              - v1 (shiftEdgeSplits m f (D ω).edgeSplits δ)) else 0 :=
        Finset.measurable_sum _ fun j _ => by
          by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ)
          · simp_rw [ite_eq_left hc]; exact measurable_const.mul ((hv2m.sub hv1m).comp hsh_m)
          · simp_rw [ite_eq_right hc]; exact measurable_const
      have h12m : Measurable fun δ =>
          (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1 (shiftEdgeSplits m f (D ω).edgeSplits δ))
            + (∑ j ∈ Finset.Ico J₀ J₁,
                if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
                  ENNReal.ofReal ℓ * (v2 (shiftEdgeSplits m f (D ω).edgeSplits δ)
                    - v1 (shiftEdgeSplits m f (D ω).edgeSplits δ)) else 0) :=
        h1m.add h2m
      have hL1 : ∫⁻ δ, ∑ _ ∈ Finset.Ico J₀ J₁,
            ENNReal.ofReal ℓ * v1 (shiftEdgeSplits m f (D ω).edgeSplits δ)
              ∂fiberMeasure m f (D ω).edgeSplits
          = ∑ _ ∈ Finset.Ico J₀ J₁, ∫⁻ δ,
              ENNReal.ofReal ℓ * v1 (shiftEdgeSplits m f (D ω).edgeSplits δ)
                ∂fiberMeasure m f (D ω).edgeSplits :=
        lintegral_finsetSum _ fun _ _ => measurable_const.mul (hv1m.comp hsh_m)
      have hL2 : ∫⁻ δ, ∑ j ∈ Finset.Ico J₀ J₁,
            (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v2 (shiftEdgeSplits m f (D ω).edgeSplits δ)
                - v1 (shiftEdgeSplits m f (D ω).edgeSplits δ)) else 0)
              ∂fiberMeasure m f (D ω).edgeSplits
          = ∑ j ∈ Finset.Ico J₀ J₁, ∫⁻ δ,
              (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * (v2 (shiftEdgeSplits m f (D ω).edgeSplits δ)
                  - v1 (shiftEdgeSplits m f (D ω).edgeSplits δ)) else 0)
                ∂fiberMeasure m f (D ω).edgeSplits :=
        lintegral_finsetSum _ fun j _ => by
          by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ)
          · simp_rw [ite_eq_left hc]; exact measurable_const.mul ((hv2m.sub hv1m).comp hsh_m)
          · simp_rw [ite_eq_right hc]; exact measurable_const
      have hL3 : ∫⁻ δ, ∑ j ∈ Finset.Ico J₀ J₁,
            (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v3 (shiftEdgeSplits m f (D ω).edgeSplits δ)
                - v2 (shiftEdgeSplits m f (D ω).edgeSplits δ)) else 0)
              ∂fiberMeasure m f (D ω).edgeSplits
          = ∑ j ∈ Finset.Ico J₀ J₁, ∫⁻ δ,
              (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * (v3 (shiftEdgeSplits m f (D ω).edgeSplits δ)
                  - v2 (shiftEdgeSplits m f (D ω).edgeSplits δ)) else 0)
                ∂fiberMeasure m f (D ω).edgeSplits :=
        lintegral_finsetSum _ fun j _ => by
          by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          · simp_rw [ite_eq_left hc]; exact measurable_const.mul ((hv3m.sub hv2m).comp hsh_m)
          · simp_rw [ite_eq_right hc]; exact measurable_const
      rw [lintegral_add_left h12m, lintegral_add_left h1m, hL1, hL2, hL3]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun _ _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ)
          · simp_rw [ite_eq_left hc]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          · simp_rw [ite_eq_right hc]; exact lintegral_zero
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
        · simp_rw [ite_eq_left hc]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        · simp_rw [ite_eq_right hc]; exact lintegral_zero
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]
  -- Factor `interiorOffsets` (group 1: offsets) out by independence from `split` +
  -- `hostPaused`/`linkPaused`/`outage`!
  let S_off : Set (Part H R) := {p | match p with | .offset _ => true | _ => false}
  let S_rest : Set (Part H R) := S_offᶜ
  have hind_off := iIndepFun.indepFun_set₀ (disjoint_compl_right (a := S_off)) (hD.independent o)
    fun p => (measurable_part o p).comp_aemeasurable hm
  let X_off : Ω → (p : S_off) → p.1.Val := fun ω p => (D ω).part o p.1
  let X_rest : Ω → (p : S_rest) → p.1.Val := fun ω p => (D ω).part o p.1
  have hXoff_m : AEMeasurable X_off P :=
    (measurable_pi_iff.mpr fun p : S_off => measurable_part o p.1).comp_aemeasurable hm
  have hXrest_m : AEMeasurable X_rest P :=
    (measurable_pi_iff.mpr fun p : S_rest => measurable_part o p.1).comp_aemeasurable hm
  let I_off : Set ((p : S_off) → p.1.Val) :=
    {v | ∀ h : NonSender m,
      |(v ⟨.offset h.1, rfl⟩ : ℝ)|
        ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
  have hIoff_m : MeasurableSet I_off := by
    have : I_off = ⋂ h : NonSender m, {v : (p : S_off) → p.1.Val |
        |(v ⟨.offset h.1, rfl⟩ : ℝ)|
          ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
      ext v; simp [I_off]
    rw [this]
    exact MeasurableSet.iInter fun h =>
      measurableSet_le (measurable_pi_apply (⟨.offset h.1, rfl⟩ : S_off)).abs measurable_const
  let fromRest : ((p : S_rest) → p.1.Val) → Draw H R := fun v =>
    Draw.ofParts fun p =>
      match p with
      | .offset _ => 0
      | .split z => v ⟨.split z, by simp [S_rest, S_off]⟩
      | .logRate h => v ⟨.logRate h, by simp [S_rest, S_off]⟩
      | .wander h k => v ⟨.wander h k, by simp [S_rest, S_off]⟩
      | .deviceLogRate x => v ⟨.deviceLogRate x, by simp [S_rest, S_off]⟩
      | .deviceWander x k => v ⟨.deviceWander x k, by simp [S_rest, S_off]⟩
      | .reportError x => v ⟨.reportError x, by simp [S_rest, S_off]⟩
      | .deviceJitter x => v ⟨.deviceJitter x, by simp [S_rest, S_off]⟩
      | .jitterCount i j => v ⟨.jitterCount i j, by simp [S_rest, S_off]⟩
      | .jitterLevel i j => v ⟨.jitterLevel i j, by simp [S_rest, S_off]⟩
      | .linkPaused i j => v ⟨.linkPaused i j, by simp [S_rest, S_off]⟩
      | .outage i j => v ⟨.outage i j, by simp [S_rest, S_off]⟩
      | .dropped i j q => v ⟨.dropped i j q, by simp [S_rest, S_off]⟩
      | .hostPaused h => v ⟨.hostPaused h, by simp [S_rest, S_off]⟩
      | .reportQuant x => v ⟨.reportQuant x, by simp [S_rest, S_off]⟩
      | .reportOutlier x => v ⟨.reportOutlier x, by simp [S_rest, S_off]⟩
      | .txJitterCount i => v ⟨.txJitterCount i, by simp [S_rest, S_off]⟩
      | .txJitterLevel i => v ⟨.txJitterLevel i, by simp [S_rest, S_off]⟩
      | .rxJitterCount j => v ⟨.rxJitterCount j, by simp [S_rest, S_off]⟩
      | .rxJitterLevel j => v ⟨.rxJitterLevel j, by simp [S_rest, S_off]⟩
      | .pktJitter i j => v ⟨.pktJitter i j, by simp [S_rest, S_off]⟩
      | .mediumStorm h => v ⟨.mediumStorm h, by simp [S_rest, S_off]⟩
      | .stormLoss i j => v ⟨.stormLoss i j, by simp [S_rest, S_off]⟩
      | .channelStorm => v ⟨.channelStorm, by simp [S_rest, S_off]⟩
  have hfromRest_m : Measurable fromRest := by
    refine measurable_ofParts.comp (measurable_pi_iff.mpr fun p => ?_)
    cases p with
    | offset _ => exact measurable_const
    | _ => exact measurable_pi_apply _
  have hv21m : Measurable fun s => v2 s - v1 s := hv2m.sub hv1m
  have hv32m : Measurable fun s => v3 s - v2 s := hv3m.sub hv2m
  let bodyDraw : Draw H R → ℝ≥0∞ := fun d =>
    (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * g_fib v1 d.edgeSplits)
      + (∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * g_fib (fun s => v2 s - v1 s) d.edgeSplits else 0)
      + (∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * g_fib (fun s => v3 s - v2 s) d.edgeSplits else 0)
  have hbodyDraw_m : Measurable bodyDraw := by
    have hb1 : Measurable fun d : Draw H R =>
        ∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * g_fib v1 d.edgeSplits :=
      Finset.measurable_sum _ fun _ _ =>
        measurable_const.mul ((hg_fib_m hv1m).comp (measurable_edgeSplits (R := R)))
    have hb2 : Measurable fun d : Draw H R =>
        ∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * g_fib (fun s => v2 s - v1 s) d.edgeSplits else 0 :=
      Finset.measurable_sum _ fun j _ => Measurable.ite
        (measurableSet_hostClearSet m f r ((j : ℝ) * ℓ))
        (measurable_const.mul ((hg_fib_m hv21m).comp (measurable_edgeSplits (R := R))))
        measurable_const
    have hb3 : Measurable fun d : Draw H R =>
        ∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * g_fib (fun s => v3 s - v2 s) d.edgeSplits else 0 :=
      Finset.measurable_sum _ fun j _ => Measurable.ite
        ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
          (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ)))
        (measurable_const.mul ((hg_fib_m hv32m).comp (measurable_edgeSplits (R := R))))
        measurable_const
    exact (hb1.add hb2).add hb3
  have hbody_eq : ∀ ω, bodyDraw (fromRest (X_rest ω)) = bodyDraw (D ω) := fun ω => by
    set d₁ := fromRest (X_rest ω); set d₂ := D ω
    have hsp : d₁.edgeSplits = d₂.edgeSplits := by
      have hs_eq : d₁.split = (Draw.ofParts ((D ω).part o)).split := rfl
      rw [Draw.ofParts_eq (D ω) (hD.split_swap ω)] at hs_eq
      funext z; exact congrFun (congrFun hs_eq _) _
    have hhp : d₁.hostPaused m.sender = d₂.hostPaused m.sender := rfl
    have hlp : d₁.linkPaused m.sender (m.host r) = d₂.linkPaused m.sender (m.host r) := rfl
    have hout : d₁.outage m.sender (m.host r) = d₂.outage m.sender (m.host r) := rfl
    have hhc : ∀ θ, d₁ ∈ hostClearSet m f r θ ↔ d₂ ∈ hostClearSet m f r θ := fun θ => by
      unfold hostClearSet; split_ifs <;> simp [hhp]
    have hli : ∀ θ, d₁ ∈ linkIdleSet m r θ ↔ d₂ ∈ linkIdleSet m r θ := fun θ => by
      simp [linkIdleSet, hlp, hout]
    unfold bodyDraw; simp_rw [hsp, Set.mem_inter_iff, hhc, hli]
  have hF1_m : Measurable (I_off.indicator (fun _ : (p : S_off) → p.1.Val => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hIoff_m
  have hF2_m : Measurable (bodyDraw ∘ fromRest) := hbodyDraw_m.comp hfromRest_m
  have hfactor : ∫⁻ ω, (interiorOffsets m f).indicator (fun _ =>
      (1 : ℝ≥0∞)) (D ω) * bodyDraw (D ω) ∂P
      = interiorProb m f * ∫⁻ ω, bodyDraw (D ω) ∂P := by
    have hrew : ∀ ω, (interiorOffsets m f).indicator (fun _ => (1 : ℝ≥0∞)) (D ω) * bodyDraw (D ω)
        = I_off.indicator (fun _ => (1 : ℝ≥0∞)) (X_off ω) * (bodyDraw ∘ fromRest) (X_rest ω) :=
          fun ω => by
      simp only [Function.comp_apply, hbody_eq ω]
      have hiff : D ω ∈ interiorOffsets m f ↔ X_off ω ∈ I_off := Iff.rfl
      by_cases h : D ω ∈ interiorOffsets m f
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
    simp_rw [hrew]
    have hind_f : IndepFun (fun ω => I_off.indicator (fun _ => (1 : ℝ≥0∞)) (X_off ω))
        (fun ω => (bodyDraw ∘ fromRest) (X_rest ω)) P := hind_off.comp hF1_m hF2_m
    rw [indepFun_lintegral_mul (X := fun ω => I_off.indicator (fun _ => (1 : ℝ≥0∞)) (X_off ω))
      (Y := fun ω => (bodyDraw ∘ fromRest) (X_rest ω))
      (hF1_m.comp_aemeasurable hXoff_m) (hF2_m.comp_aemeasurable hXrest_m) hind_f]
    have h1 : ∫⁻ ω, I_off.indicator (fun _ => (1 : ℝ≥0∞)) (X_off ω) ∂P = interiorProb m f := by
      rw [← lintegral_map' hF1_m.aemeasurable hXoff_m]
      change ∫⁻ v, I_off.indicator (1 : ((p : S_off) → p.1.Val) → ℝ≥0∞) v ∂(P.map X_off) = _
      rw [lintegral_indicator_one hIoff_m, Measure.map_apply_of_aemeasurable hXoff_m hIoff_m]
      have hpre : X_off ⁻¹' I_off = D ⁻¹' interiorOffsets m f := rfl
      rw [hpre, hD.measure_interiorOffsets]
    rw [h1]; congr 1; exact lintegral_congr hbody_eq
  -- Now evaluate `∫⁻ ω, bodyDraw (D ω) ∂P` using independence of `edgeSplits` from `S_hl` + 6A!
  have hlaw_s : P.map (fun ω => (D ω).edgeSplits) = splitPrior m := by
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    have hind_s : iIndepFun (fun (z : Edge H) ω => (D ω).part o (.split z)) P :=
      (hD.independent o).precomp fun _ _ h => by injection h
    have hmap := hind_s.map_fun_eq_infinitePi_map₀ hXsm
    have _ : ∀ z : Edge H, IsProbabilityMeasure (P.map fun ω => (D ω).edgeSplits z) :=
      fun z => (Measure.isProbabilityMeasure_map_iff (hXsm.eval z)).mpr hprob
    rw [hmap, Measure.infinitePi_eq_pi]
    congr 1; funext z
    have hne : (o z).1.1 ≠ (o z).1.2 := fun he =>
      z.2 (by rw [← (o z).2, he]; exact Sym2.mk_isDiag_iff.mpr rfl)
    rw [m.edgeShape_orient o z]; exact (hD.split_law _ _ hne).map_eq
  have hbody_ge : ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ)
        * tiltedRemoteLevelFloorDisc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
      ≤ ∫⁻ ω, bodyDraw (D ω) ∂P := by
    let S_sp : Set (Part H R) := {p | match p with | .split _ => true | _ => false}
    let S_hl : Set (Part H R) :=
      {.hostPaused m.sender, .linkPaused m.sender (m.host r), .outage m.sender (m.host r)}
    have hdisj : Disjoint S_sp S_hl := Set.disjoint_left.mpr fun p h1 h2 => by
      rcases h2 with rfl | rfl | rfl <;> simp [S_sp] at h1
    have hind_sh := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      fun p => (measurable_part o p).comp_aemeasurable hm
    have hφ_sp : Measurable fun (v : (p : S_sp) → p.1.Val) (z : Edge H) =>
        (v ⟨.split z, rfl⟩ : ℝ) :=
      measurable_pi_iff.mpr fun z => measurable_pi_apply (⟨.split z, rfl⟩ : S_sp)
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    have hXhl_m : AEMeasurable (fun ω (p : S_hl) => (D ω).part o p.1) P :=
      (measurable_pi_iff.mpr fun p : S_hl => measurable_part o p.1).comp_aemeasurable hm
    have hswap_g : ∀ (E : Set (Draw H R)) (fE : ((p : S_hl) → p.1.Val) → ℝ≥0∞)
        (hfE : Measurable fE)
        (hE_eq : ∀ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) (D ω) = fE (fun p => (D ω).part o p.1))
        (g : (Edge H → ℝ) → ℝ≥0∞) (hg : Measurable g),
        ∫⁻ ω, (if D ω ∈ E then ENNReal.ofReal ℓ * g_fib g (D ω).edgeSplits else 0) ∂P
          = ∫⁻ ω, (if D ω ∈ E then ENNReal.ofReal ℓ * g (D ω).edgeSplits else 0) ∂P := by
      intro E fE hfE hE_eq g hg
      have heval : ∀ (h : (Edge H → ℝ) → ℝ≥0∞), Measurable h →
          ∫⁻ ω, (if D ω ∈ E then ENNReal.ofReal ℓ * h (D ω).edgeSplits else 0) ∂P
            = (ENNReal.ofReal ℓ * ∫⁻ s, h s ∂(splitPrior m))
              * ∫⁻ ω, fE (fun p => (D ω).part o p.1) ∂P := fun h hh => by
        have hrew : ∀ ω, (if D ω ∈ E then ENNReal.ofReal ℓ * h (D ω).edgeSplits else 0)
            = (ENNReal.ofReal ℓ * h (D ω).edgeSplits) * fE (fun p => (D ω).part o p.1) :=
              fun ω => by
          rw [← hE_eq ω]; by_cases hc : D ω ∈ E <;> simp [hc]
        simp_rw [hrew]
        have hind_h : IndepFun (fun ω => ENNReal.ofReal ℓ * h (D ω).edgeSplits)
            (fun ω => fE (fun p => (D ω).part o p.1)) P :=
          hind_sh.comp ((measurable_const.mul hh).comp hφ_sp) hfE
        rw [indepFun_lintegral_mul (X := fun ω => ENNReal.ofReal ℓ * h (D ω).edgeSplits)
            (Y := fun ω => fE (fun p => (D ω).part o p.1))
            ((measurable_const.mul hh).comp_aemeasurable hXsm)
            (hfE.comp_aemeasurable hXhl_m) hind_h,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_map' hh.aemeasurable hXsm, hlaw_s]
      rw [heval (g_fib g) (hg_fib_m hg), heval g hg, lintegral_splitPrior_fiberMeasure_eq m f hg]
    have hbody_eq_cell : ∫⁻ ω, bodyDraw (D ω) ∂P
        = ∫⁻ ω, tiltedCellObs m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r
            J₀ J₁ (D ω) ∂P := by
      have hhc_fac : ∀ j : ℕ, ∃ fE : ((p : S_hl) → p.1.Val) → ℝ≥0∞, Measurable fE ∧
          ∀ ω, (hostClearSet m f r ((j : ℝ) * ℓ)).indicator (fun _ => (1 : ℝ≥0∞)) (D ω)
            = fE (fun p => (D ω).part o p.1) := fun j => by
        let θ := (j : ℝ) * ℓ
        let A : Set ((p : S_hl) → p.1.Val) :=
          if f.hostPauseRate m.sender = 0 then Set.univ
          else {v | GenerativeWorld.backlogM (v ⟨.hostPaused m.sender, Or.inl rfl⟩ : Time → ℝ) θ = 0
            ∧ (v ⟨.hostPaused m.sender, Or.inl rfl⟩ : Time
                → ℝ) (θ + f.roundTrip m.sender (m.host r))
              - (v ⟨.hostPaused m.sender, Or.inl rfl⟩ : Time → ℝ) θ = 0}
        have hAm : MeasurableSet A := by
          dsimp only [A]; split_ifs
          · exact MeasurableSet.univ
          · have hmH : Measurable fun v : (p : S_hl) → p.1.Val =>
                (v ⟨.hostPaused m.sender, Or.inl rfl⟩ : Time → ℝ) := measurable_pi_apply _
            exact ((measurableSet_singleton 0).preimage
                (GenerativeWorld.measurable_backlogM_comp hmH measurable_const)).inter
              ((measurableSet_singleton 0).preimage
                (((measurable_pi_apply _).comp hmH).sub ((measurable_pi_apply _).comp hmH)))
        refine ⟨A.indicator (fun _ => (1 : ℝ≥0∞)), measurable_const.indicator hAm, fun ω => ?_⟩
        have hiff : D ω ∈ hostClearSet m f r θ ↔ (fun p : S_hl => (D ω).part o p.1) ∈ A := by
          unfold hostClearSet; dsimp only [A]; split_ifs <;> rfl
        by_cases h : D ω ∈ hostClearSet m f r θ
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
      have hhl_fac : ∀ j : ℕ, ∃ fE : ((p : S_hl) → p.1.Val) → ℝ≥0∞, Measurable fE ∧
          ∀ ω, (hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)).indicator
              (fun _ => (1 : ℝ≥0∞)) (D ω)
            = fE (fun p => (D ω).part o p.1) := fun j => by
        let θ := (j : ℝ) * ℓ
        obtain ⟨fH, hfHm, hfH⟩ := hhc_fac j
        let B : Set ((p : S_hl) → p.1.Val) :=
          {v | GenerativeWorld.backlogM
                (v ⟨.linkPaused m.sender (m.host r), Or.inr (Or.inl rfl)⟩ : Time → ℝ) θ = 0
            ∧ GenerativeWorld.backlogM
                (v ⟨.outage m.sender (m.host r), Or.inr (Or.inr rfl)⟩ : Time → ℝ) θ = 0}
        have hBm : MeasurableSet B := by
          have hmP : Measurable fun v : (p : S_hl) → p.1.Val =>
              (v ⟨.linkPaused m.sender (m.host r), Or.inr (Or.inl rfl)⟩ : Time → ℝ) :=
            measurable_pi_apply _
          have hmO : Measurable fun v : (p : S_hl) → p.1.Val =>
              (v ⟨.outage m.sender (m.host r), Or.inr (Or.inr rfl)⟩ : Time → ℝ) :=
            measurable_pi_apply _
          exact ((measurableSet_singleton 0).preimage
              (GenerativeWorld.measurable_backlogM_comp hmP measurable_const)).inter
            ((measurableSet_singleton 0).preimage
              (GenerativeWorld.measurable_backlogM_comp hmO measurable_const))
        refine ⟨fun v => fH v * B.indicator (fun _ => (1 : ℝ≥0∞)) v,
          hfHm.mul (measurable_const.indicator hBm), fun ω => ?_⟩
        dsimp only
        rw [← hfH ω]
        have hiff : D ω ∈ linkIdleSet m r θ ↔ (fun p : S_hl => (D ω).part o p.1) ∈ B := Iff.rfl
        by_cases h1 : D ω ∈ hostClearSet m f r θ <;> by_cases h2 : D ω ∈ linkIdleSet m r θ
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_inter h1 h2),
            Set.indicator_of_mem (hiff.mp h2), mul_one]
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (mt hiff.mpr h2),
            Set.indicator_of_notMem (fun h : D ω ∈ hostClearSet m f r θ ∩ linkIdleSet m r θ =>
                h2 h.2),
            mul_zero]
        · rw [Set.indicator_of_notMem h1,
            Set.indicator_of_notMem (fun h : D ω ∈ hostClearSet m f r θ ∩ linkIdleSet m r θ =>
                h1 h.1),
            zero_mul]
        · rw [Set.indicator_of_notMem h1,
            Set.indicator_of_notMem (fun h : D ω ∈ hostClearSet m f r θ ∩ linkIdleSet m r θ =>
                h1 h.1),
            zero_mul]
      have hA1 : AEMeasurable (fun ω => ∑ _ ∈ Finset.Ico J₀ J₁,
          ENNReal.ofReal ℓ * g_fib v1 (D ω).edgeSplits) P :=
        Finset.aemeasurable_fun_sum _ fun _ _ =>
          (measurable_const.mul (hg_fib_m hv1m)).comp_aemeasurable hXsm
      have hA2 : AEMeasurable (fun ω => ∑ j ∈ Finset.Ico J₀ J₁,
          if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * g_fib (fun s => v2 s - v1 s) (D ω).edgeSplits else 0) P :=
        Finset.aemeasurable_fun_sum _ fun j _ =>
          (Measurable.ite (measurableSet_hostClearSet m f r ((j : ℝ) * ℓ))
            (measurable_const.mul ((hg_fib_m hv21m).comp (measurable_edgeSplits (R := R))))
            measurable_const).comp_aemeasurable hm
      have hA12 : AEMeasurable (fun ω =>
          (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * g_fib v1 (D ω).edgeSplits)
            + (∑ j ∈ Finset.Ico J₀ J₁,
                if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
                  ENNReal.ofReal ℓ * g_fib (fun s => v2 s - v1 s) (D ω).edgeSplits else 0)) P :=
        hA1.add hA2
      have hB1 : AEMeasurable (fun ω => ∑ _ ∈ Finset.Ico J₀ J₁,
          ENNReal.ofReal ℓ * v1 (D ω).edgeSplits) P :=
        Finset.aemeasurable_fun_sum _ fun _ _ => (measurable_const.mul hv1m).comp_aemeasurable hXsm
      have hB2 : AEMeasurable (fun ω => ∑ j ∈ Finset.Ico J₀ J₁,
          if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v2 (D ω).edgeSplits - v1 (D ω).edgeSplits) else 0) P :=
        Finset.aemeasurable_fun_sum _ fun j _ =>
          (Measurable.ite (measurableSet_hostClearSet m f r ((j : ℝ) * ℓ))
            (measurable_const.mul (hv21m.comp (measurable_edgeSplits (R := R))))
            measurable_const).comp_aemeasurable hm
      have hB12 : AEMeasurable (fun ω =>
          (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1 (D ω).edgeSplits)
            + (∑ j ∈ Finset.Ico J₀ J₁,
                if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
                  ENNReal.ofReal ℓ * (v2 (D ω).edgeSplits - v1 (D ω).edgeSplits) else 0)) P :=
        hB1.add hB2
      have hLA1 : ∫⁻ ω, ∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * g_fib v1 (D ω).edgeSplits ∂P
          = ∑ _ ∈ Finset.Ico J₀ J₁, ∫⁻ ω, ENNReal.ofReal ℓ * g_fib v1 (D ω).edgeSplits ∂P :=
        lintegral_finsetSum' _ fun _ _ =>
            (measurable_const.mul (hg_fib_m hv1m)).comp_aemeasurable hXsm
      have hLA2 : ∫⁻ ω, ∑ j ∈ Finset.Ico J₀ J₁,
            (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * g_fib (fun s => v2 s - v1 s) (D ω).edgeSplits else 0) ∂P
          = ∑ j ∈ Finset.Ico J₀ J₁, ∫⁻ ω,
              (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * g_fib (fun s => v2 s - v1 s) (D ω).edgeSplits else 0) ∂P :=
        lintegral_finsetSum' _ fun j _ =>
          (Measurable.ite (measurableSet_hostClearSet m f r ((j : ℝ) * ℓ))
            (measurable_const.mul ((hg_fib_m hv21m).comp (measurable_edgeSplits (R := R))))
            measurable_const).comp_aemeasurable hm
      have hLA3 : ∫⁻ ω, ∑ j ∈ Finset.Ico J₀ J₁,
            (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * g_fib (fun s => v3 s - v2 s) (D ω).edgeSplits else 0) ∂P
          = ∑ j ∈ Finset.Ico J₀ J₁, ∫⁻ ω,
              (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * g_fib (fun s => v3 s - v2 s) (D ω).edgeSplits else 0) ∂P :=
        lintegral_finsetSum' _ fun j _ =>
          (Measurable.ite ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
              (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ)))
            (measurable_const.mul ((hg_fib_m hv32m).comp (measurable_edgeSplits (R := R))))
            measurable_const).comp_aemeasurable hm
      have hLB1 : ∫⁻ ω, ∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1 (D ω).edgeSplits ∂P
          = ∑ _ ∈ Finset.Ico J₀ J₁, ∫⁻ ω, ENNReal.ofReal ℓ * v1 (D ω).edgeSplits ∂P :=
        lintegral_finsetSum' _ fun _ _ => (measurable_const.mul hv1m).comp_aemeasurable hXsm
      have hLB2 : ∫⁻ ω, ∑ j ∈ Finset.Ico J₀ J₁,
            (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v2 (D ω).edgeSplits - v1 (D ω).edgeSplits) else 0) ∂P
          = ∑ j ∈ Finset.Ico J₀ J₁, ∫⁻ ω,
              (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * (v2 (D ω).edgeSplits - v1 (D ω).edgeSplits) else 0) ∂P :=
        lintegral_finsetSum' _ fun j _ =>
          (Measurable.ite (measurableSet_hostClearSet m f r ((j : ℝ) * ℓ))
            (measurable_const.mul (hv21m.comp (measurable_edgeSplits (R := R))))
            measurable_const).comp_aemeasurable hm
      have hLB3 : ∫⁻ ω, ∑ j ∈ Finset.Ico J₀ J₁,
            (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v3 (D ω).edgeSplits - v2 (D ω).edgeSplits) else 0) ∂P
          = ∑ j ∈ Finset.Ico J₀ J₁, ∫⁻ ω,
              (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * (v3 (D ω).edgeSplits - v2 (D ω).edgeSplits) else 0) ∂P :=
        lintegral_finsetSum' _ fun j _ =>
          (Measurable.ite ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
              (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ)))
            (measurable_const.mul (hv32m.comp (measurable_edgeSplits (R := R))))
            measurable_const).comp_aemeasurable hm
      change ∫⁻ ω, ((∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * g_fib v1 (D ω).edgeSplits)
          + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * g_fib (fun s => v2 s - v1 s) (D ω).edgeSplits else 0))
          + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * g_fib (fun s => v3 s - v2 s) (D ω).edgeSplits else 0) ∂P
        = ∫⁻ ω, ((∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1 (D ω).edgeSplits)
          + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * (v2 (D ω).edgeSplits - v1 (D ω).edgeSplits) else 0))
          + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
                ENNReal.ofReal ℓ * (v3 (D ω).edgeSplits - v2 (D ω).edgeSplits) else 0) ∂P
      rw [lintegral_add_left' hA12, lintegral_add_left' hA1,
        lintegral_add_left' hB12, lintegral_add_left' hB1, hLA1, hLA2, hLA3, hLB1, hLB2, hLB3]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun _ _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_map' (hg_fib_m hv1m).aemeasurable hXsm,
            ← lintegral_map' hv1m.aemeasurable hXsm, hlaw_s,
            lintegral_splitPrior_fiberMeasure_eq m f hv1m]
        · refine Finset.sum_congr rfl fun j _ => ?_
          obtain ⟨fH, hfHm, hfH⟩ := hhc_fac j
          exact hswap_g _ fH hfHm hfH (fun s => v2 s - v1 s) hv21m
      · refine Finset.sum_congr rfl fun j _ => ?_
        obtain ⟨fHL, hfHLm, hfHL⟩ := hhl_fac j
        have hsw := hswap_g _ fHL hfHLm hfHL (fun s => v3 s - v2 s) hv32m
        exact (lintegral_congr fun ω => by
          by_cases h : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) <;>
            simp [h]).trans (hsw.trans (lintegral_congr fun ω => by
          by_cases h : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) <;>
            simp [h]))
    rw [hbody_eq_cell]
    exact lintegral_tiltedCellObs_ge hD c_r target_r hwM hwD hu1 hℓ M k₀ hr J₀ J₁
  simp_rw [hfib_pull]
  rw [hfactor]
  exact mul_le_mul_right hbody_ge _

/-! ### 6C. Universal frame-level unplayed-duration tail bound (all speakers, local or remote) -/

private theorem measurable_playTimeSG {m : Told H R} (f : Member m)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (r : Fin R) (n : ℕ) :
    MeasurableSet {d : Draw H R | (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome}
    ∧ Measurable fun d : Draw H R => (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 := by
  classical
  have hcont : ∀ k, MeasurableSet {d : Draw H R | PlaysContinuously (playsSG S G d r) k} :=
    fun k => by
    have heq : {d : Draw H R | PlaysContinuously (playsSG S G d r) k}
        = S r k ∩ S r (k + 1) ∩ {d | G r k d < G r (k + 1) d}
          ∩ {d | G r (k + 1) d < G r k d + 2} := by
      ext d; simp only [PlaysContinuously, playsSG, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, y, hx, hy, h1, h2⟩
        by_cases hSk : d ∈ S r k <;> by_cases hSk1 : d ∈ S r (k + 1) <;> simp_all
      · rintro ⟨⟨⟨hSk, hSk1⟩, h1⟩, h2⟩
        exact ⟨G r k d, G r (k + 1) d, by simp [hSk], by simp [hSk1], h1, h2⟩
    rw [heq]
    exact (((hSm r k).inter (hSm r (k + 1))).inter (measurableSet_lt (hGm r k) (hGm r (k
        + 1)))).inter
      (measurableSet_lt (hGm r (k + 1)) ((hGm r k).add measurable_const))
  let cov : ℕ → Set (Draw H R) := fun k => {d | Covers (playsSG S G d r) k n}
  have hcov : ∀ k, MeasurableSet (cov k) := fun k => by
    have heq : cov k = {d | PlaysContinuously (playsSG S G d r) k}
        ∩ {d | G r k d ≤ (n : ℝ)} ∩ {d | (n : ℝ) ≤ G r (k + 1) d} := by
      ext d; simp only [cov, Covers, PlaysContinuously, playsSG, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, y, hx, hy, h1, h2, h3, h4⟩
        by_cases hSk : d ∈ S r k <;> by_cases hSk1 : d ∈ S r (k + 1) <;> simp_all
      · rintro ⟨⟨⟨x, y, hx, hy, h1, h2⟩, h3⟩, h4⟩
        by_cases hSk : d ∈ S r k <;> by_cases hSk1 : d ∈ S r (k + 1) <;> simp_all
    rw [heq]
    exact ((hcont k).inter (measurableSet_le (hGm r k) measurable_const)).inter
      (measurableSet_le measurable_const (hGm r (k + 1)))
  let firstSet : ℕ → Set (Draw H R) := fun k => cov k ∩ ⋂ j < k, (cov j)ᶜ
  have hfirst : ∀ k, MeasurableSet (firstSet k) := fun k =>
    (hcov k).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hcov j).compl)
  let valAt : ℕ → Draw H R → ℝ := fun k d =>
    d.outAtM f r k + ((n : ℝ) - G r k d) / (G r (k + 1) d - G r k d)
      * (d.outAtM f r (k + 1) - d.outAtM f r k)
  have hval : ∀ k, Measurable (valAt k) := fun k =>
    (measurable_outAtM f r k).add
      (((measurable_const.sub (hGm r k)).div ((hGm r (k + 1)).sub (hGm r k))).mul
        ((measurable_outAtM f r (k + 1)).sub (measurable_outAtM f r k)))
  have hpt_eq : ∀ d,
      ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome ↔ ∃ k, d ∈ firstSet k)
      ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0
          = limsup (fun N : ℕ => ∑ k ∈ Finset.range N, if d ∈ firstSet k then valAt k d else 0)
              atTop := by
    intro d
    by_cases hex : ∃ k, Covers (playsSG S G d r) k n
    · set k₀ := Nat.find hex
      have hk₀ : Covers (playsSG S G d r) k₀ n := Nat.find_spec hex
      have hmin : ∀ j < k₀, ¬ Covers (playsSG S G d r) j n := fun j hj => Nat.find_min hex hj
      obtain ⟨x, y, hx, hy, h1, h2, h3, h4⟩ := hk₀
      have hmem₀ : d ∈ firstSet k₀ := ⟨⟨x, y, hx, hy, h1, h2, h3, h4⟩, by simpa [cov] using hmin⟩
      have huniq : ∀ k, d ∈ firstSet k ↔ k = k₀ := fun k => by
        constructor
        · rintro ⟨hk, hkmin⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hmin k hlt hk
          · exact (Set.mem_iInter₂.mp hkmin k₀ hgt) hmem₀.1
        · rintro rfl; exact hmem₀
      have hSk₀ : d ∈ S r k₀ := by by_contra h; simp [playsSG, h] at hx
      have hSk₁ : d ∈ S r (k₀ + 1) := by by_contra h; simp [playsSG, h] at hy
      have hxG : G r k₀ d = x := by simpa [playsSG, hSk₀] using hx
      have hyG : G r (k₀ + 1) d = y := by simpa [playsSG, hSk₁] using hy
      have hpt : Spec.playTime (d.outAtM f r) (playsSG S G d r) n = some (valAt k₀ d) := by
        unfold Spec.playTime
        rw [dite_eq_left hex]
        change (match playsSG S G d r k₀, playsSG S G d r (k₀ + 1) with
          | some x, some y => some (d.outAtM f r k₀ + (n - x) / (y - x)
              * (d.outAtM f r (k₀ + 1) - d.outAtM f r k₀))
          | _, _ => none) = some (valAt k₀ d)
        rw [hx, hy, ← hxG, ← hyG]
      refine ⟨by simp [hpt]; exact ⟨k₀, hmem₀⟩, ?_⟩
      rw [hpt, Option.getD_some]
      have hev : ∀ᶠ N : ℕ in atTop,
          (∑ k ∈ Finset.range N, if d ∈ firstSet k then valAt k d else 0) = valAt k₀ d := by
        filter_upwards [eventually_ge_atTop (k₀ + 1)] with N hN
        rw [Finset.sum_eq_single k₀]
        · rw [ite_eq_left hmem₀]
        · intro k _ hne; rw [ite_eq_right (mt (huniq k).mp hne)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limsup_eq.symm
    · have hpt : Spec.playTime (d.outAtM f r) (playsSG S G d r) n = none := by
        unfold Spec.playTime; rw [dite_eq_right hex]
      have hno : ∀ k, d ∉ firstSet k := fun k ⟨hk, _⟩ => hex ⟨k, hk⟩
      refine ⟨by simp [hpt]; exact hno, ?_⟩
      rw [hpt, Option.getD_none]
      have hzero : (fun N : ℕ => ∑ k ∈ Finset.range N, if d ∈ firstSet k then valAt k d else 0)
          = fun _ => 0 := funext fun N => Finset.sum_eq_zero fun k _ => ite_eq_right (hno k)
      rw [hzero]; exact tendsto_const_nhds.limsup_eq.symm
  refine ⟨?_, ?_⟩
  · have hset : {d : Draw H R | (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome}
        = ⋃ k, firstSet k := by
      ext d; exact (hpt_eq d).1.trans Set.mem_iUnion.symm
    rw [hset]; exact MeasurableSet.iUnion hfirst
  · have hfun : (fun d => (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0)
        = fun d => limsup (fun N : ℕ =>
            ∑ k ∈ Finset.range N, if d ∈ firstSet k then valAt k d else 0)
            atTop := funext fun d => (hpt_eq d).2
    rw [hfun]
    exact Measurable.limsup fun N => Finset.measurable_sum (Finset.range N) fun k _ =>
      Measurable.ite (hfirst k) (hval k) measurable_const

/-- Measurable capped frame-level cost `frameLevelVal c m.targetLatency K_main` summed over
frames captured before `T` played by speaker `r`. -/
def frameCapLvlSG (m : Told H R) (f : Member m) (c : Weights) (K_main : ℝ)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (T : ℝ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑' n : ℕ,
    if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
      ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
          ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
        * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
    else 0

theorem measurable_frameCapLvlSG (m : Told H R) (f : Member m) (c : Weights) (K_main : ℝ)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (r : Fin R) (T : ℝ) : Measurable (frameCapLvlSG m f c K_main S G r T) := by
  classical
  have hterm : ∀ n : ℕ, Measurable fun d : Draw H R =>
      if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
        ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
            ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
          * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
      else 0 := fun n => by
    have hcond : MeasurableSet {d : Draw H R | d.captureAtM f n < T
        ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome} :=
      (measurableSet_lt (measurable_captureAtM f n) measurable_const).inter
        (measurable_playTimeSG f hSm hGm r n).1
    have hlat : Measurable fun d : Draw H R =>
        (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n :=
      (measurable_playTimeSG f hSm hGm r n).2.sub (measurable_captureAtM f n)
    have hfv : Measurable fun d : Draw H R =>
        frameLevelVal c m.targetLatency K_main
          ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n) := by
      unfold frameLevelVal
      exact ((measurable_const.mul (hlat.max measurable_const)).add
        (measurable_const.mul ((hlat.sub measurable_const).pow_const 2))).min measurable_const
    have hdt : Measurable fun d : Draw H R =>
        ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) :=
      ENNReal.measurable_ofReal.comp ((measurable_captureAtM f (n
          + 1)).sub (measurable_captureAtM f n))
    exact Measurable.ite hcond ((ENNReal.measurable_ofReal.comp hfv).mul hdt) measurable_const
  have heq : frameCapLvlSG m f c K_main S G r T
      = fun d => ⨆ N : ℕ, ∑ n ∈ Finset.range N,
          if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
            ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
                ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
              * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
          else 0 := funext fun d => by unfold frameCapLvlSG; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun n _ => hterm n

/-- Measurable frame-level excess cost in `(K_main, K_main + C_exc]` summed over frames captured
before `T` played by speaker `r` (completely disjoint from `frameCapLvlSG ... K_main`!). -/
def frameExcessLvlSG (m : Told H R) (f : Member m) (c : Weights) (K_main C_exc : ℝ)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (T : ℝ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑' n : ℕ,
    if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
      ENNReal.ofReal (max (frameLevelVal c m.targetLatency (K_main + C_exc)
          ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)
        - K_main) 0)
        * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
    else 0

theorem measurable_frameExcessLvlSG (m : Told H R) (f : Member m) (c : Weights) (K_main C_exc : ℝ)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (r : Fin R) (T : ℝ) : Measurable (frameExcessLvlSG m f c K_main C_exc S G r T) := by
  classical
  have hterm : ∀ n : ℕ, Measurable fun d : Draw H R =>
      if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
        ENNReal.ofReal (max (frameLevelVal c m.targetLatency (K_main + C_exc)
            ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)
          - K_main) 0)
          * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
      else 0 := fun n => by
    have hcond : MeasurableSet {d : Draw H R | d.captureAtM f n < T
        ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome} :=
      (measurableSet_lt (measurable_captureAtM f n) measurable_const).inter
        (measurable_playTimeSG f hSm hGm r n).1
    have hlat : Measurable fun d : Draw H R =>
        (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n :=
      (measurable_playTimeSG f hSm hGm r n).2.sub (measurable_captureAtM f n)
    have hfv : Measurable fun d : Draw H R =>
        max (frameLevelVal c m.targetLatency (K_main + C_exc)
          ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)
          - K_main) 0 := by
      unfold frameLevelVal
      exact ((((measurable_const.mul (hlat.max measurable_const)).add
        (measurable_const.mul ((hlat.sub measurable_const).pow_const 2))).min measurable_const).sub
        measurable_const).max measurable_const
    have hdt : Measurable fun d : Draw H R =>
        ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) :=
      ENNReal.measurable_ofReal.comp ((measurable_captureAtM f (n
          + 1)).sub (measurable_captureAtM f n))
    exact Measurable.ite hcond ((ENNReal.measurable_ofReal.comp hfv).mul hdt) measurable_const
  have heq : frameExcessLvlSG m f c K_main C_exc S G r T
      = fun d => ⨆ N : ℕ, ∑ n ∈ Finset.range N,
          if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
            ENNReal.ofReal (max (frameLevelVal c m.targetLatency (K_main + C_exc)
                ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)
              - K_main) 0)
              * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
          else 0 := funext fun d => by unfold frameExcessLvlSG; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun n _ => hterm n

/-- Exact zero-double-counting split: `frameCapLvlSG(K_main) + frameExcessLvlSG(K_main, C_exc)`
is bounded by the true frame `latency + tracking` cost of speaker `r` before horizon `T`. -/
theorem frameCapLvlSG_add_frameExcessLvlSG_le_accrued [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {K_main C_exc T : ℝ} (hK : 0 ≤ K_main) (hC : 0 ≤ C_exc)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    {r : Fin R}
    (hplays : ∀ k, σ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k) :
    let w := drawWorld m f hex d hd
    let plays := σ.plays w lookahead
    frameCapLvlSG m f c K_main S G r T d + frameExcessLvlSG m f c K_main C_exc S G r T d
      ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0)
        + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0) := by
  classical
  dsimp only
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead
  have hplays_fun : plays r = playsSG S G d r := funext hplays
  unfold frameCapLvlSG frameExcessLvlSG
  rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  refine tsum_le_tsum fun n => ?_
  have hcapM : d.captureAtM f n = w.source.capture n := Draw.captureAtM_eq hd n
  have hcapM1 : d.captureAtM f (n + 1) = w.source.capture (n + 1) := Draw.captureAtM_eq hd (n + 1)
  by_cases hcond : d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome
  · rw [ite_eq_left hcond, ite_eq_left hcond, hcapM, hcapM1]
    have hcT : w.source.capture n < T := by rw [← hcapM]; exact hcond.1
    rw [ite_eq_left hcT, ite_eq_left hcT]
    have houtM : d.outAtM f r = (w.speaker r).out := funext fun k => Draw.outAtM_eq hd r k
    have hpt_eq : w.playTime plays r n = Spec.playTime (d.outAtM f r) (playsSG S G d r) n := by
      unfold World.playTime; rw [houtM, hplays_fun]
    obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp hcond.2
    have hlat_eq : w.latency plays r n = some (t₀ - w.source.capture n) := by
      unfold World.latency; rw [hpt_eq, ht₀]; rfl
    have hlatAt : w.latencyAt plays r n = ENNReal.ofReal (t₀ - w.source.capture n) := by
      unfold World.latencyAt; rw [hlat_eq]
    have htrkAt : w.trackingAt plays r n
        = ENNReal.ofReal ((t₀ - w.source.capture n - m.targetLatency) ^ 2) := by
      unfold World.trackingAt; rw [hlat_eq]; rfl
    rw [ht₀, Option.getD_some, hlatAt, htrkAt]
    set l := t₀ - w.source.capture n
    have hsplit_real : frameLevelVal c m.targetLatency K_main l
          + max (frameLevelVal c m.targetLatency (K_main + C_exc) l - K_main) 0
        = frameLevelVal c m.targetLatency (K_main + C_exc) l := by
      unfold frameLevelVal
      set B := (c.latency : ℝ) * max l 0 + (c.tracking : ℝ) * (l - m.targetLatency) ^ 2
      rcases le_total B K_main with h1 | h1
      · rw [min_eq_left h1, min_eq_left (by linarith), max_eq_right (by linarith), add_zero]
      · rw [min_eq_right h1]
        rcases le_total B (K_main + C_exc) with h2 | h2
        · rw [min_eq_left h2, max_eq_left (by linarith)]; ring
        · rw [min_eq_right h2, max_eq_left (by linarith)]; ring
    have hfv_le : ENNReal.ofReal (frameLevelVal c m.targetLatency (K_main + C_exc) l)
        ≤ (c.latency : ℝ≥0∞) * ENNReal.ofReal l
          + (c.tracking : ℝ≥0∞) * ENNReal.ofReal ((l - m.targetLatency) ^ 2) := by
      refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (ENNReal.ofReal_add_le.trans
        (add_le_add ?_ ?_))
      · rw [ENNReal.ofReal_mul c.latency.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        refine mul_le_mul_right ?_ _
        rcases le_total l 0 with hl0 | hl0
        · rw [max_eq_right hl0, ENNReal.ofReal_zero]; exact zero_le
        · rw [max_eq_left hl0]
      · rw [ENNReal.ofReal_mul c.tracking.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [← add_mul, ← ENNReal.ofReal_add (frameLevelVal_nonneg c _ hK l) (le_max_right _ _),
      hsplit_real]
    calc _ ≤ ((c.latency : ℝ≥0∞) * ENNReal.ofReal l
              + (c.tracking : ℝ≥0∞) * ENNReal.ofReal ((l - m.targetLatency) ^ 2))
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) :=
          mul_le_mul_left hfv_le _
      _ = _ := by ring
  · rw [ite_eq_right hcond, ite_eq_right hcond, add_zero]; exact zero_le

/-- **Universal frame-level unplayed-duration accounting (every speaker `r`, local OR remote):**
for any `C_unpl ≥ 0` and `K_main ≥ 0`, the `C_unpl`-weighted capture duration of frames
`n < F_cap(T)` NOT played by speaker `r` is paid at the exact same horizon `T` by
`(1/R) * frameExcessLvlSG(K_main, C_unpl_cap)` + `syncMissCoeff u * C_unpl * Δ₀ * missedBefore
K_min`
+ an `O(1)` startup/lag constant independent of `T` and `δ`. -/
theorem speaker_unplayed_duration_frame_le [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u K_main C_unpl ℓ T : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (_hK : 0 ≤ K_main) (hCu : 0 ≤ C_unpl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    {δ₀ δ : NonSender m → ℝ} (hδ₀_box : δ₀ ∈ shiftBox m f) (hδ_box : δ ∈ shiftBox m f)
    (hδ₀_sp : ∀ i j, d.split i j + (extendDelta m δ₀ j - extendDelta m δ₀ i) / f.roundTrip i j
      ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_sp : ∀ i j, d.split i j + (extendDelta m δ j - extendDelta m δ i) / f.roundTrip i j
      ∈ Set.Ioo (0 : ℝ) 1)
    (hint : ∀ i j t, ∃ k : ℤ, d.jitterCount i j t = (k : ℝ))
    (htxint : ∀ i t, ∃ k : ℤ, d.txJitterCount i t = (k : ℝ))
    (hrxint : ∀ j t, ∃ k : ℤ, d.rxJitterCount j t = (k : ℝ))
    {r : Fin R} {J M : ℕ}
    (hT_eq : T = ((J + M : ℕ) : ℝ) * ℓ + maxHostRtt m f + Real.exp m.clockTolerance / m.rate + 1)
    (hℓ : 0 < ℓ)
    (hJ_lo : |d.outAt f r 0| + 2 * maxHostRtt m f < (J : ℝ) * ℓ)
    (hT_cap : |d.captureAt f 0| + Real.exp m.clockTolerance / m.rate < T)
    (hplays_δ₀ : ∀ k, σ.plays (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ₀))
        (hd.gaugeShift _ hδ₀_sp)) lookahead r k
      = playsSG S G (d.gaugeShift m f (extendDelta m δ₀)) r k)
    (hstep_δ₀ : σ.WithinStep (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ₀))
        (hd.gaugeShift _ hδ₀_sp)) lookahead u)
    (hp_eq : playsSG S G (d.gaugeShift m f (extendDelta m δ)) r
      = playsSG S G (d.gaugeShift m f (extendDelta m δ₀)) r) :
    let d' := d.gaugeShift m f (extendDelta m δ)
    let p := playsSG S G (d.gaugeShift m f (extendDelta m δ₀)) r
    let F_cap := Nat.find (hd.capture_unbounded T)
    let K_min := outSampleFromM m f d r ((J : ℝ) * ℓ - maxHostRtt m f)
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let C_exc := (R : ℝ) * C_unpl * Real.exp (2 * m.clockTolerance) / (1 - u)
    let L_thr := levelThreshold c m.targetLatency (K_main + C_exc) + 2 * Δ₀
    ENNReal.ofReal (C_unpl * ∑ n ∈ Finset.range F_cap,
        (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n))
      ≤ (R : ℝ≥0∞)⁻¹ * frameExcessLvlSG m f c K_main C_exc S G r T d'
        + ENNReal.ofReal (syncMissCoeff u * C_unpl * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
        + ENNReal.ofReal (C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * maxHostRtt m f
            + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀
            + |d.outAt f r 0| + |d.captureAt f 0|)) := by
  classical
  dsimp only
  set d₀ := d.gaugeShift m f (extendDelta m δ₀)
  set d' := d.gaugeShift m f (extendDelta m δ)
  have hd₀ : d₀.Regular f := hd.gaugeShift _ hδ₀_sp
  have hd' : d'.Regular f := hd.gaugeShift _ hδ_sp
  set w₀ := drawWorld m f hex d₀ hd₀
  set p := playsSG S G d₀ r
  set F_cap := Nat.find (hd.capture_unbounded T)
  set Rtt_max := maxHostRtt m f
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set K_min := outSampleFromM m f d r ((J : ℝ) * ℓ - Rtt_max)
  set C_exc := (R : ℝ) * C_unpl * Real.exp (2 * m.clockTolerance) / (1 - u)
  set L_thr := levelThreshold c m.targetLatency (K_main + C_exc) + 2 * Δ₀
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hCexc_nn : 0 ≤ C_exc :=
    div_nonneg (mul_nonneg (mul_nonneg hRpos.le hCu) (Real.exp_pos _).le) h1u.le
  have hLthr_nn : 0 ≤ L_thr := by
    have := levelThreshold_nonneg c m.targetLatency (K_main + C_exc); linarith
  have hcap_d' : ∀ n, d'.captureAt f n = d.captureAt f n := fun n => by
    have hw' := drawWorld_gaugeShift hex hd (extendDelta m δ) (extendDelta_sender m δ) hδ_sp
      (fun i j => hint i j _) (fun i => htxint i _) (fun j => hrxint j _)
    change (drawWorld m f hex d' hd').source.capture n = d.captureAt f n; rw [hw']; rfl
  have hout_d' : ∀ k, d'.outAt f r k = d.outAt f r k + extendDelta m δ (m.host r) := fun k => by
    have hw' := drawWorld_gaugeShift hex hd (extendDelta m δ) (extendDelta_sender m δ) hδ_sp
      (fun i j => hint i j _) (fun i => htxint i _) (fun j => hrxint j _)
    change ((drawWorld m f hex d' hd').speaker r).out k = _; rw [hw']; rfl
  have hout_d₀ : ∀ k, d₀.outAt f r k = d.outAt f r k + extendDelta m δ₀ (m.host r) := fun k => by
    have hw0 := drawWorld_gaugeShift hex hd (extendDelta m δ₀) (extendDelta_sender m δ₀) hδ₀_sp
      (fun i j => hint i j _) (fun i => htxint i _) (fun j => hrxint j _)
    change ((drawWorld m f hex d₀ hd₀).speaker r).out k = _; rw [hw0]; rfl
  have hcap_d₀ : ∀ n, d₀.captureAt f n = d.captureAt f n := fun n => by
    have hw0 := drawWorld_gaugeShift hex hd (extendDelta m δ₀) (extendDelta_sender m δ₀) hδ₀_sp
      (fun i j => hint i j _) (fun i => htxint i _) (fun j => hrxint j _)
    change (drawWorld m f hex d₀ hd₀).source.capture n = d.captureAt f n; rw [hw0]; rfl
  have hδ_abs : |extendDelta m δ (m.host r)| ≤ Rtt_max :=
    abs_extendDelta_le_maxHostRtt hδ_box (m.host r)
  have hδ₀_abs : |extendDelta m δ₀ (m.host r)| ≤ Rtt_max :=
    abs_extendDelta_le_maxHostRtt hδ₀_box (m.host r)
  have hKmin_ge : (J : ℝ) * ℓ - Rtt_max ≤ d.outAt f r K_min := le_outAt_outSampleFromM hd r _
  have hp_pos : ∀ k x, p k = some x → 0 ≤ x := fun k x hx => by
    rw [← hplays_δ₀ k] at hx; exact σ.nonneg_of_plays w₀ lookahead hx
  have hp_slow : ∀ k x y, p k = some x → p (k + 1) = some y → x < y → y < x + 2 → x + (1 - u) ≤ y :=
    fun k x y hx hy h1 h2 => by
      rw [← hplays_δ₀ k] at hx; rw [← hplays_δ₀ (k + 1)] at hy
      have := (abs_le.mp (hstep_δ₀ r k x y hx hy h1 h2)).1; linarith
  have hΔcap_nn : ∀ n, 0 ≤ d.captureAt f (n + 1) - d.captureAt f n := fun n => by
    linarith [(hd.captureAt_succ_sub_bounds n).1,
        div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
  have hΔcap_ub : ∀ n, d.captureAt f (n + 1) - d.captureAt f n ≤ Δ₀ := fun n =>
    (hd.captureAt_succ_sub_bounds n).2
  have hΔout_ub : ∀ k, d.outAt f r (k + 1) - d.outAt f r k ≤ Δ₀ := fun k =>
    (hd.outAt_succ_sub_bounds r k).2
  have hFcap_lt : d.captureAt f F_cap < T + Δ₀ := by
    have hF0_ne : F_cap ≠ 0 := fun h0 => by
      have hspec : T ≤ d.captureAt f 0 := by
        simpa [F_cap, h0] using Nat.find_spec (hd.capture_unbounded T)
      linarith [le_abs_self (d.captureAt f 0)]
    have hprev : d.captureAt f (F_cap - 1) < T :=
      not_le.mp (Nat.find_min (hd.capture_unbounded T) (by omega))
    have hst := hΔcap_ub (F_cap - 1)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hF0_ne)] at hst
    linarith
  -- Tail bound on `[a, K_min)` where every played sample has `outAt - captureAt > L_thr + Rtt_max`!
  have htail_bound : ∀ (a : ℕ), a ≤ K_min →
      (∀ k, a ≤ k → k < K_min → ∀ x, p k = some x →
        L_thr + Rtt_max < d.outAt f r k - d.captureAt f ⌊x⌋₊) →
      ENNReal.ofReal (C_unpl * (d.outAt f r K_min - d.outAt f r a))
        ≤ (R : ℝ≥0∞)⁻¹ * frameExcessLvlSG m f c K_main C_exc S G r T d'
          + ENNReal.ofReal ((syncMissCoeff u - 3) * C_unpl * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
          + ENNReal.ofReal (C_unpl * ((3 / (1 - u)) * Δ₀)) := by
    intro a haK hhigh
    rcases eq_or_lt_of_le haK with rfl | ha_lt
    · simp
    set b := K_min - 1
    have hab : a ≤ b := by omega
    have hb1 : b + 1 = K_min := by omega
    have hstr := stretch_le_newFrames_add_missed hu0 hu1 hp_pos hp_slow hab
    rw [hb1] at hstr
    have hout_step : d.outAt f r K_min - d.outAt f r a ≤ ((K_min : ℝ) - a) * Δ₀ := by
      have htele : d.outAt f r K_min - d.outAt f r a
          = ∑ k ∈ Finset.Ico a K_min, (d.outAt f r (k + 1) - d.outAt f r k) := by
        have h1 := Finset.sum_Ico_consecutive (f := fun k => d.outAt f r (k + 1) - d.outAt f r k)
          (Nat.zero_le a) haK
        rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico,
          Finset.sum_range_sub (d.outAt f r), Finset.sum_range_sub (d.outAt f r)] at h1
        linarith
      rw [htele]
      calc _ ≤ ∑ _ ∈ Finset.Ico a K_min, Δ₀ := Finset.sum_le_sum fun k _ => hΔout_ub k
        _ = ((K_min - a : ℕ) : ℝ) * Δ₀ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = ((K_min : ℝ) - a) * Δ₀ := by rw [Nat.cast_sub haK]
    have hnf_le : ENNReal.ofReal (C_exc * (Real.exp (-m.clockTolerance) / m.rate)
          * ((newFrames p a b).card : ℝ))
        ≤ frameExcessLvlSG m f c K_main C_exc S G r T d' := by
      unfold frameExcessLvlSG
      have hterm : ∀ n ∈ newFrames p a b,
          ENNReal.ofReal (C_exc * (Real.exp (-m.clockTolerance) / m.rate))
            ≤ if d'.captureAtM f n < T
                ∧ (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) n).isSome then
                ENNReal.ofReal (max (frameLevelVal c m.targetLatency (K_main + C_exc)
                    ((Spec.playTime (d'.outAtM f r) (playsSG S G d' r) n).getD 0
                      - d'.captureAtM f n) - K_main) 0)
                  * ENNReal.ofReal (d'.captureAtM f (n + 1) - d'.captureAtM f n)
              else 0 := by
        intro n hn
        have hout_mono : Monotone (d'.outAt f r) := fun i j hij =>
          (hd'.deviceTime_strict (some (m.device r)) _).monotone
            (div_le_div_of_nonneg_right (by exact_mod_cast hij) m.rate_pos.le)
        obtain ⟨k, x, y, hak, hkb, hpk, hpk1, _, _, hny, hnx2, t_n, hpt_n, hout_le_t⟩ :=
          playTime_of_mem_newFrames hout_mono hn
        have hkK : k < K_min := by omega
        have hpt_eq : Spec.playTime (d'.outAtM f r) (playsSG S G d' r) n = some t_n := by
          have houtM : d'.outAtM f r = d'.outAt f r := funext fun j => Draw.outAtM_eq hd' r j
          rw [houtM, hp_eq]; exact hpt_n
        have hy0 : 0 ≤ y := hp_pos (k + 1) y hpk1
        have hny_fl : n ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0).mpr hny
        have hcap_lt_T : d'.captureAtM f n < T := by
          rw [Draw.captureAtM_eq hd', hcap_d']
          have h1 : d.captureAt f n ≤ d.captureAt f ⌊y⌋₊ :=
            (hd.deviceTime_strict none _).monotone
              (div_le_div_of_nonneg_right (by exact_mod_cast hny_fl) m.rate_pos.le)
          have h2 : d₀.captureAt f ⌊y⌋₊ < d₀.outAt f r (k + 1) := by
            rw [← hplays_δ₀ (k + 1)] at hpk1
            exact captureAt_lt_outAt_any hex hd₀ σ lookahead hframes hpk1
          rw [hcap_d₀, hout_d₀] at h2
          have h3 : d.outAt f r (k + 1) ≤ d.outAt f r K_min :=
            (hd.deviceTime_strict (some (m.device r)) _).monotone
              (div_le_div_of_nonneg_right (by exact_mod_cast (show k + 1
                  ≤ K_min by omega)) m.rate_pos.le)
          have hKmin_lt : d.outAt f r K_min < (J : ℝ) * ℓ - Rtt_max + Δ₀ := by
            have h0lt : d.outAt f r 0 < (J : ℝ) * ℓ - Rtt_max :=
              by linarith [le_abs_self (d.outAt f r 0)]
            exact (outSampleFromM_bounds hd r h0lt).2.2.2
          have hJM : (J : ℝ) * ℓ ≤ ((J + M : ℕ) : ℝ) * ℓ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M) hℓ.le
          have hδ₀_hi : extendDelta m δ₀ (m.host r) ≤ Rtt_max := (le_abs_self _).trans hδ₀_abs
          linarith
        have his : (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) n).isSome :=
          by rw [hpt_eq]; rfl
        rw [ite_eq_left ⟨hcap_lt_T, his⟩, hpt_eq, Option.getD_some, Draw.captureAtM_eq hd',
          Draw.captureAtM_eq hd', hcap_d', hcap_d']
        have hcap_diff : d.captureAt f n - d.captureAt f ⌊x⌋₊ ≤ 2 * Δ₀ := by
          rcases le_total n ⌊x⌋₊ with hle | hle
          · have h1 : d.captureAt f n ≤ d.captureAt f ⌊x⌋₊ :=
              (hd.deviceTime_strict none _).monotone
                (div_le_div_of_nonneg_right (by exact_mod_cast hle) m.rate_pos.le)
            linarith
          · have h1 : d.captureAt f n ≤ d.captureAt f (⌊x⌋₊ + 2) :=
              (hd.deviceTime_strict none _).monotone
                (div_le_div_of_nonneg_right (by exact_mod_cast hnx2) m.rate_pos.le)
            linarith [hΔcap_ub ⌊x⌋₊, hΔcap_ub (⌊x⌋₊ + 1)]
        have hhi_k := hhigh k hak hkK x hpk
        rw [hout_d'] at hout_le_t
        have hδ_lo : -Rtt_max ≤ extendDelta m δ (m.host r) := (abs_le.mp hδ_abs).1
        have hL_ge : levelThreshold c m.targetLatency (K_main + C_exc) ≤ t_n - d.captureAt f n := by
          dsimp only [L_thr] at hhi_k; linarith
        have hlnn : 0 ≤ t_n - d.captureAt f n :=
          (levelThreshold_nonneg c m.targetLatency (K_main + C_exc)).trans hL_ge
        have hpen_ge : K_main + C_exc ≤ levelPenalty c m.targetLatency 0 (t_n - d.captureAt f n) :=
          levelPenalty_ge_of_ge_threshold c m.targetLatency (K_main + C_exc) hpos hL_ge
        have hfv_eq : frameLevelVal c m.targetLatency (K_main + C_exc) (t_n - d.captureAt f n)
            = K_main + C_exc := by
          unfold frameLevelVal; rw [max_eq_left hlnn]
          exact min_eq_right (by simpa only [levelPenalty, zero_add] using hpen_ge)
        rw [hfv_eq, show K_main + C_exc - K_main = C_exc by ring, max_eq_left hCexc_nn,
          ENNReal.ofReal_mul hCexc_nn]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hd.captureAt_succ_sub_bounds n).1) _
      calc ENNReal.ofReal (C_exc * (Real.exp (-m.clockTolerance) / m.rate)
              * ((newFrames p a b).card : ℝ))
          = ∑ _ ∈ newFrames p a b, ENNReal.ofReal (C_exc * (Real.exp (-m.clockTolerance)
              / m.rate)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
        _ ≤ ∑ n ∈ newFrames p a b, _ := Finset.sum_le_sum hterm
        _ ≤ _ := sum_le_tsum _
    have hcoeff_eq : (1 / (R : ℝ)) * (C_exc * (Real.exp (-m.clockTolerance) / m.rate))
        = C_unpl * ((1 / (1 - u)) * Δ₀) := by
      dsimp only [C_exc, Δ₀]
      have hexp : Real.exp (2 * m.clockTolerance) * Real.exp (-m.clockTolerance)
          = Real.exp m.clockTolerance := by rw [← Real.exp_add]; congr 1; ring
      have hrate : m.rate ≠ 0 := m.rate_pos.ne'
      calc (1 / (R : ℝ)) * (((R : ℝ) * C_unpl * Real.exp (2 * m.clockTolerance) / (1 - u))
            * (Real.exp (-m.clockTolerance) / m.rate))
          = C_unpl * (1 / (1 - u))
              * ((Real.exp (2 * m.clockTolerance) * Real.exp (-m.clockTolerance)) / m.rate) := by
            field_simp [hRpos.ne', h1u.ne', hrate]
        _ = C_unpl * ((1 / (1 - u)) * (Real.exp m.clockTolerance / m.rate)) := by rw [hexp]; ring
    have hcoeff_miss : ((1 + 2 * (1 - u)) / (1 - u)) * (2 + 1 / (1 - u)) ≤ syncMissCoeff u - 3 := by
      have h1 : 4 + ((1 + 2 * (1 - u)) / (1 - u)) * (2 + 1 / (1 - u)) ≤ syncMissCoeff u :=
        le_max_right _ _
      linarith
    have hconst_le : (1 + (1 - u)) / (1 - u) + 1 ≤ 3 / (1 - u) := by
      have hrew : (1 + (1 - u)) / (1 - u) + 1 = (1 + 2 * (1 - u)) / (1 - u) := by
        field_simp [h1u.ne']; ring
      rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) h1u.le
    have hK_b : (K_min : ℝ) = (b : ℝ) + 1 := by exact_mod_cast hb1.symm
    have hreal : C_unpl * (d.outAt f r K_min - d.outAt f r a)
        ≤ (1 / (R : ℝ)) * (C_exc * (Real.exp (-m.clockTolerance) / m.rate)
            * ((newFrames p a b).card : ℝ))
          + ((syncMissCoeff u - 3) * C_unpl * Δ₀) * (missedBefore p K_min : ℝ)
          + C_unpl * ((3 / (1 - u)) * Δ₀) := by
      have hm0 : (0 : ℝ) ≤ (missedBefore p K_min : ℝ) := Nat.cast_nonneg _
      have h1 : d.outAt f r K_min - d.outAt f r a
          ≤ ((1 / (1 - u)) * ((newFrames p a b).card : ℝ)
            + (syncMissCoeff u - 3) * (missedBefore p K_min : ℝ)
            + 3 / (1 - u)) * Δ₀ := by
        refine hout_step.trans (mul_le_mul_of_nonneg_right ?_ hΔ₀.le)
        have h2 := mul_le_mul_of_nonneg_right hcoeff_miss hm0
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hCu
      refine hmul.trans_eq ?_
      calc C_unpl * ((1 / (1 - u) * ((newFrames p a b).card : ℝ)
              + (syncMissCoeff u - 3) * (missedBefore p K_min : ℝ) + 3 / (1 - u)) * Δ₀)
          = (C_unpl * (1 / (1 - u) * Δ₀)) * ((newFrames p a b).card : ℝ)
            + (syncMissCoeff u - 3) * C_unpl * Δ₀ * (missedBefore p K_min : ℝ)
            + C_unpl * (3 / (1 - u) * Δ₀) := by ring
        _ = (1 / (R : ℝ)) * (C_exc * (Real.exp (-m.clockTolerance) / m.rate)
              * ((newFrames p a b).card : ℝ))
            + ((syncMissCoeff u - 3) * C_unpl * Δ₀) * (missedBefore p K_min : ℝ)
            + C_unpl * ((3 / (1 - u)) * Δ₀) := by rw [← hcoeff_eq]; ring
    have hRinv_eq : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
    have hcoeff_nn : 0 ≤ (syncMissCoeff u - 3) * C_unpl * Δ₀ := by
      have : 0 ≤ syncMissCoeff u - 3 := by linarith [syncMissCoeff_ge_12 u]
      positivity
    calc ENNReal.ofReal (C_unpl * (d.outAt f r K_min - d.outAt f r a))
        ≤ ENNReal.ofReal ((1 / (R : ℝ)) * (C_exc * (Real.exp (-m.clockTolerance) / m.rate)
              * ((newFrames p a b).card : ℝ))
            + ((syncMissCoeff u - 3) * C_unpl * Δ₀) * (missedBefore p K_min : ℝ)
            + C_unpl * ((3 / (1 - u)) * Δ₀)) := ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal ((1 / (R : ℝ)) * (C_exc * (Real.exp (-m.clockTolerance) / m.rate)
              * ((newFrames p a b).card : ℝ)))
            + ENNReal.ofReal (((syncMissCoeff u - 3) * C_unpl * Δ₀) * (missedBefore p K_min : ℝ))
            + ENNReal.ofReal (C_unpl * ((3 / (1 - u)) * Δ₀)) :=
          ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)
      _ = (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (C_exc * (Real.exp (-m.clockTolerance) / m.rate)
              * ((newFrames p a b).card : ℝ))
            + ENNReal.ofReal ((syncMissCoeff u - 3) * C_unpl * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
            + ENNReal.ofReal (C_unpl * ((3 / (1 - u)) * Δ₀)) := by
          rw [ENNReal.ofReal_mul (by positivity), ← hRinv_eq,
            ENNReal.ofReal_mul hcoeff_nn, ENNReal.ofReal_natCast]
      _ ≤ _ := by gcongr
  -- Split on whether any sample `k < K_min` has low latency `≤ L_thr + Rtt_max`:
  let GoodK : Finset ℕ := (Finset.range K_min).filter fun k =>
    ∃ x, p k = some x ∧ d.outAt f r k - d.captureAt f ⌊x⌋₊ ≤ L_thr + Rtt_max
  by_cases hne : GoodK.Nonempty
  · set k_star := GoodK.max' hne
    have hk_mem := Finset.max'_mem GoodK hne
    rw [Finset.mem_filter, Finset.mem_range] at hk_mem
    obtain ⟨hk_lt, x_star, hpk_star, hlat_star⟩ := hk_mem
    have htail_hi : ∀ k, k_star + 1 ≤ k → k < K_min → ∀ x, p k = some x →
        L_thr + Rtt_max < d.outAt f r k - d.captureAt f ⌊x⌋₊ := fun k hk1 hkK x hpk => by
      by_contra hle; push Not at hle
      have hle_max := Finset.le_max' GoodK k
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkK, x, hpk, hle⟩)
      omega
    have htail := htail_bound (k_star + 1) (by omega) htail_hi
    set N_cut := min F_cap (⌊x_star⌋₊ + 1)
    have hsplit_sum : ∑ n ∈ Finset.range F_cap,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        = (∑ n ∈ Finset.range N_cut,
            (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n))
          + (∑ n ∈ Finset.Ico N_cut F_cap,
            (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le N_cut) (min_le_left _ _)]
    have hlow_part : ∑ n ∈ Finset.range N_cut,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ Δ₀ * (firstFrames p : ℝ) + 3 * Δ₀ * (missedBefore p K_min : ℝ) := by
      have hsub : ((Finset.range N_cut).filter fun n => ¬ PlaysFrame p n)
          ⊆ unpassed p (k_star + 1) x_star := fun n hn => by
        rw [Finset.mem_filter, Finset.mem_range] at hn; rw [mem_unpassed]
        have hn_le : n ≤ ⌊x_star⌋₊ := by have := min_le_right F_cap (⌊x_star⌋₊ + 1); omega
        exact ⟨hn_le, fun ⟨k, _, hc⟩ => hn.2 ⟨k, hc⟩⟩
      have hcard_le : neverPlayed p N_cut ≤ firstFrames p + 3 * missedBefore p K_min := by
        unfold neverPlayed
        have h1 := Finset.card_le_card hsub
        have h2 := card_unpassed_le hp_pos (k_star + 1) x_star (lastPlayed_succ_some hpk_star)
        have h3 := missedBefore_mono p (show k_star + 1 ≤ K_min by omega)
        omega
      calc _ ≤ ∑ n ∈ Finset.range N_cut, (unplayedAt p n : ℝ) * Δ₀ :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hΔcap_ub n) (Nat.cast_nonneg _)
        _ = (neverPlayed p N_cut : ℝ) * Δ₀ := by
            rw [← Finset.sum_mul, neverPlayed_eq_sum, Nat.cast_sum]
        _ ≤ ((firstFrames p + 3 * missedBefore p K_min : ℕ) : ℝ) * Δ₀ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hΔ₀.le
        _ = Δ₀ * (firstFrames p : ℝ) + 3 * Δ₀ * (missedBefore p K_min : ℝ) := by push_cast; ring
    have hhigh_part : ∑ n ∈ Finset.Ico N_cut F_cap,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ (d.outAt f r K_min - d.outAt f r (k_star + 1))
          + (L_thr + 4 * Rtt_max + ((M : ℝ) * ℓ + 4 * Δ₀ + 1)
            + |d.outAt f r 0| + |d.captureAt f 0|) := by
      have hout_nn : 0 ≤ d.outAt f r K_min - d.outAt f r (k_star + 1) := sub_nonneg.mpr
        ((hd.deviceTime_strict (some (m.device r)) _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast (show k_star + 1 ≤ K_min by omega))
            m.rate_pos.le))
      have hunp_le1 : ∀ n, (unplayedAt p n : ℝ) ≤ 1 := fun n => by
        unfold unplayedAt; split_ifs <;> norm_num
      have hsum_le : ∑ n ∈ Finset.Ico N_cut F_cap,
            (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
          ≤ d.captureAt f F_cap - d.captureAt f N_cut := by
        calc _ ≤ ∑ n ∈ Finset.Ico N_cut F_cap, (d.captureAt f (n + 1) - d.captureAt f n) :=
              Finset.sum_le_sum fun n _ => by nlinarith [hunp_le1 n, hΔcap_nn n]
          _ = d.captureAt f F_cap - d.captureAt f N_cut := by
              have h1 := Finset.sum_Ico_consecutive
                (f := fun n => d.captureAt f (n + 1) - d.captureAt f n)
                (Nat.zero_le N_cut) (min_le_left _ _)
              rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico,
                Finset.sum_range_sub (d.captureAt f), Finset.sum_range_sub (d.captureAt f)] at h1
              linarith
      rcases le_or_gt F_cap (⌊x_star⌋₊ + 1) with hle | hgt
      · have hN_eq : N_cut = F_cap := min_eq_left hle
        rw [hN_eq, sub_self] at hsum_le; rw [hN_eq]
        have hM_nn : 0 ≤ (M : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg M) hℓ.le
        linarith [abs_nonneg (d.outAt f r 0), abs_nonneg (d.captureAt f 0)]
      · have hN_eq : N_cut = ⌊x_star⌋₊ + 1 := min_eq_right hgt.le
        rw [hN_eq] at hsum_le ⊢
        have hcap_mono : d.captureAt f ⌊x_star⌋₊ ≤ d.captureAt f (⌊x_star⌋₊ + 1) :=
          (hd.deviceTime_strict none _).monotone
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) m.rate_pos.le)
        have hout_step_k := hΔout_ub k_star
        have hJM : ((J + M : ℕ) : ℝ) * ℓ = (J : ℝ) * ℓ + (M : ℝ) * ℓ := by push_cast; ring
        linarith [abs_nonneg (d.outAt f r 0), abs_nonneg (d.captureAt f 0)]
    have hcomb_real : C_unpl * ∑ n ∈ Finset.range F_cap,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ C_unpl * (d.outAt f r K_min - d.outAt f r (k_star + 1))
          + (3 * C_unpl * Δ₀) * (missedBefore p K_min : ℝ)
          + C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|) := by
      rw [hsplit_sum]
      have h2 := mul_le_mul_of_nonneg_left (add_le_add hlow_part hhigh_part) hCu
      linarith
    have hmiss_add : ENNReal.ofReal ((syncMissCoeff u - 3) * C_unpl * Δ₀)
          + ENNReal.ofReal (3 * C_unpl * Δ₀)
        = ENNReal.ofReal (syncMissCoeff u * C_unpl * Δ₀) := by
      have h1 : 0 ≤ (syncMissCoeff u - 3) * C_unpl * Δ₀ := by
        have : 0 ≤ syncMissCoeff u - 3 := by linarith [syncMissCoeff_ge_12 u]
        positivity
      rw [← ENNReal.ofReal_add h1 (by positivity)]; congr 1; ring
    have hconst_add : ENNReal.ofReal (C_unpl * ((3 / (1 - u)) * Δ₀))
          + ENNReal.ofReal (C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|))
        = ENNReal.ofReal (C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀
              + |d.outAt f r 0| + |d.captureAt f 0|)) := by
      have hM_nn : 0 ≤ (M : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg M) hℓ.le
      have hff_nn : (0 : ℝ) ≤ (firstFrames p : ℝ) := Nat.cast_nonneg _
      have hinner : 0 ≤ Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
          + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0| := by
        linarith [mul_nonneg hΔ₀.le hff_nn, abs_nonneg (d.outAt f r 0),
            abs_nonneg (d.captureAt f 0)]
      rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hCu hinner)]; congr 1; ring
    calc ENNReal.ofReal (C_unpl * ∑ n ∈ Finset.range F_cap, _)
        ≤ ENNReal.ofReal (C_unpl * (d.outAt f r K_min - d.outAt f r (k_star + 1)))
            + ENNReal.ofReal (3 * C_unpl * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
            + ENNReal.ofReal (C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|)) := by
          refine (ENNReal.ofReal_le_ofReal hcomb_real).trans ?_
          refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans ?_) le_rfl)
          exact add_le_add le_rfl (by rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast])
      _ ≤ ((R : ℝ≥0∞)⁻¹ * frameExcessLvlSG m f c K_main C_exc S G r T d'
              + ENNReal.ofReal ((syncMissCoeff u - 3) * C_unpl * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
              + ENNReal.ofReal (C_unpl * ((3 / (1 - u)) * Δ₀)))
            + ENNReal.ofReal (3 * C_unpl * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
            + ENNReal.ofReal (C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|)) := by gcongr
      _ = (R : ℝ≥0∞)⁻¹ * frameExcessLvlSG m f c K_main C_exc S G r T d'
            + (ENNReal.ofReal ((syncMissCoeff u - 3) * C_unpl * Δ₀)
                + ENNReal.ofReal (3 * C_unpl * Δ₀)) * (missedBefore p K_min : ℝ≥0∞)
            + (ENNReal.ofReal (C_unpl * ((3 / (1 - u)) * Δ₀))
                + ENNReal.ofReal (C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                    + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|))) := by ring
      _ = _ := by rw [hmiss_add, hconst_add]
  · -- Empty `GoodK`: every played sample `k < K_min` has high latency!
    have htail_hi : ∀ k, 0 ≤ k → k < K_min → ∀ x, p k = some x →
        L_thr + Rtt_max < d.outAt f r k - d.captureAt f ⌊x⌋₊ := fun k _ hkK x hpk => by
      by_contra hle; push Not at hle
      exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkK, x, hpk, hle⟩⟩
    have htail := htail_bound 0 (Nat.zero_le K_min) htail_hi
    have hunp_le1 : ∀ n, (unplayedAt p n : ℝ) ≤ 1 := fun n => by
      unfold unplayedAt; split_ifs <;> norm_num
    have hsum_le : ∑ n ∈ Finset.range F_cap,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ (d.outAt f r K_min - d.outAt f r 0)
          + (L_thr + 4 * Rtt_max + ((M : ℝ) * ℓ + 4 * Δ₀ + 1)
            + |d.outAt f r 0| + |d.captureAt f 0|) := by
      have h1 : ∑ n ∈ Finset.range F_cap,
            (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
          ≤ d.captureAt f F_cap - d.captureAt f 0 := by
        calc _ ≤ ∑ n ∈ Finset.range F_cap, (d.captureAt f (n + 1) - d.captureAt f n) :=
              Finset.sum_le_sum fun n _ => by nlinarith [hunp_le1 n, hΔcap_nn n]
          _ = d.captureAt f F_cap - d.captureAt f 0 := Finset.sum_range_sub (d.captureAt f) F_cap
      have hJM : ((J + M : ℕ) : ℝ) * ℓ = (J : ℝ) * ℓ + (M : ℝ) * ℓ := by push_cast; ring
      linarith [neg_le_abs (d.captureAt f 0), le_abs_self (d.outAt f r 0)]
    have hcomb_real : C_unpl * ∑ n ∈ Finset.range F_cap,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ C_unpl * (d.outAt f r K_min - d.outAt f r 0)
          + C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|) := by
      have hff_nn : 0 ≤ Δ₀ * (firstFrames p : ℝ) := mul_nonneg hΔ₀.le (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left (show ∑ n ∈ Finset.range F_cap, _
        ≤ (d.outAt f r K_min - d.outAt f r 0)
          + (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|) by linarith) hCu
      linarith
    have hmiss_le : ENNReal.ofReal ((syncMissCoeff u - 3) * C_unpl * Δ₀)
        ≤ ENNReal.ofReal (syncMissCoeff u * C_unpl * Δ₀) :=
      ENNReal.ofReal_le_ofReal (by nlinarith)
    have hconst_add : ENNReal.ofReal (C_unpl * ((3 / (1 - u)) * Δ₀))
          + ENNReal.ofReal (C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|))
        = ENNReal.ofReal (C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀
              + |d.outAt f r 0| + |d.captureAt f 0|)) := by
      have hM_nn : 0 ≤ (M : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg M) hℓ.le
      have hff_nn : (0 : ℝ) ≤ (firstFrames p : ℝ) := Nat.cast_nonneg _
      have hinner : 0 ≤ Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
          + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0| := by
        linarith [mul_nonneg hΔ₀.le hff_nn, abs_nonneg (d.outAt f r 0),
            abs_nonneg (d.captureAt f 0)]
      rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hCu hinner)]; congr 1; ring
    calc ENNReal.ofReal (C_unpl * ∑ n ∈ Finset.range F_cap, _)
        ≤ ENNReal.ofReal (C_unpl * (d.outAt f r K_min - d.outAt f r 0))
            + ENNReal.ofReal (C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|)) :=
          (ENNReal.ofReal_le_ofReal hcomb_real).trans ENNReal.ofReal_add_le
      _ ≤ ((R : ℝ≥0∞)⁻¹ * frameExcessLvlSG m f c K_main C_exc S G r T d'
              + ENNReal.ofReal ((syncMissCoeff u - 3) * C_unpl * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
              + ENNReal.ofReal (C_unpl * ((3 / (1 - u)) * Δ₀)))
            + ENNReal.ofReal (C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|)) :=
          add_le_add htail le_rfl
      _ = (R : ℝ≥0∞)⁻¹ * frameExcessLvlSG m f c K_main C_exc S G r T d'
            + ENNReal.ofReal ((syncMissCoeff u - 3) * C_unpl * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
            + (ENNReal.ofReal (C_unpl * ((3 / (1 - u)) * Δ₀))
                + ENNReal.ofReal (C_unpl * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                    + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|))) := by ring
      _ ≤ _ := by rw [hconst_add]; gcongr

/-! ### 6D. Single-frame coupled gauge-fiber inequality (zero double-counting) -/

/-- **Single-frame coupled gauge-fiber lower bound:** combines `pointwise_frame_coupled_le_at`
(at shift radius `R_b = 2 * maxHostRtt m f`, `b = -η δ`) with `fiber_frame_capped_sync_with_var_ge`
on any measurable `Q ⊆ shiftBox m f` with complement mass `α = (μ (shiftBox \ Q)).toReal`. -/
theorem fiber_frame_coupled_le [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hposZ : 0 < fiberZ m f s) (hfinZ : fiberZ m f s < ⊤)
    (c : Weights) {u C_lvl : ℝ} {lam : Fin R → ℝ}
    (hR : 0 < R) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hlam : AdmissibleDual c lam)
    (ℓ : Fin R → ℝ)
    {Q : Set (NonSender m → ℝ)} (hQm : MeasurableSet Q) (hQsub : Q ⊆ shiftBox m f)
    (hl_ge : ∀ δ ∈ Q, ∀ r : Fin R,
      -(Real.exp m.clockTolerance / m.rate) ≤ ℓ r + extendDelta m δ (m.host r)) :
    let μ := fiberMeasure m f s
    let R_b := 2 * maxHostRtt m f
    let C_sync := maxSyncFrameCost m f c
    let C_var := coupledVarCapAt m c u C_lvl R_b lam
    let B_lam := coupledShiftBudgetAt R_b lam
    let C_eff := excessMult m.clockTolerance u * C_lvl
    let K_cap := 4 * C_var + 10 * C_sync
    let K_main := (R : ℝ) * (C_eff + B_lam)
    let Q_tilt := (∑ r : Fin R, tiltQuadShift c (lam r)) / (R : ℝ)
    let α := (μ (shiftBox m f \ Q)).toReal
    ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s)
      + ∫⁻ δ in Q,
          ENNReal.ofReal ((∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) C_eff (ℓ r + extendDelta m δ (m.host r)))
            / (R : ℝ)) ∂μ
      ≤ (∫⁻ δ in Q,
          (min (ENNReal.ofReal K_cap)
              (ENNReal.ofReal ((c.sync : ℝ)
                * varFin (fun r => ℓ r + extendDelta m δ (m.host r))))
            + ENNReal.ofReal ((∑ r : Fin R, frameLevelVal c m.targetLatency K_main
                (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ))) ∂μ)
        + ENNReal.ofReal (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam)
        + ENNReal.ofReal (2 * α * (C_sync + C_var + B_lam)) := by
  dsimp only
  have _ := isProbabilityMeasure_fiberMeasure hposZ hfinZ
  let μ := fiberMeasure m f s
  set R_b := 2 * maxHostRtt m f
  set C_sync := maxSyncFrameCost m f c
  set C_var := coupledVarCapAt m c u C_lvl R_b lam
  set B_lam := coupledShiftBudgetAt R_b lam
  set C_eff := excessMult m.clockTolerance u * C_lvl
  set K_cap := 4 * C_var + 10 * C_sync
  set K_main := (R : ℝ) * (C_eff + B_lam)
  set Q_tilt := (∑ r : Fin R, tiltQuadShift c (lam r)) / (R : ℝ)
  set α := (μ (shiftBox m f \ Q)).toReal
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hRb_nn : 0 ≤ R_b := by linarith [maxHostRtt_pos m f]
  have hCs_nn : 0 ≤ C_sync := maxSyncFrameCost_nonneg m f c
  have hCvar_nn : 0 ≤ C_var := coupledVarCapAt_nonneg m c hu1 hC hRb_nn lam
  have hBlam_nn : 0 ≤ B_lam := coupledShiftBudgetAt_nonneg hRb_nn lam
  have hCeff_nn : 0 ≤ C_eff :=
    mul_nonneg (zero_lt_one.trans (one_lt_excessMult m.clockTolerance hu1)).le hC
  have hKmain_nn : 0 ≤ K_main := mul_nonneg hRpos.le (add_nonneg hCeff_nn hBlam_nn)
  have hQt_nn : 0 ≤ Q_tilt :=
    div_nonneg (Finset.sum_nonneg fun _ _ => tiltQuadShift_nonneg c _) hRpos.le
  have hpen_nn : 0 ≤ dualQuadPen c lam + Q_tilt + coupledNegErr m c lam :=
    add_nonneg (add_nonneg (dualQuadPen_nonneg c lam) hQt_nn) (coupledNegErr_nonneg m c lam)
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hbox_meas : μ (shiftBox m f) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (measurableSet_shiftBox m f)
    rwa [fiberMeasure_compl_shiftBox hs, add_zero, measure_univ] at h1
  have hμQ_add : μ Q + μ (shiftBox m f \ Q) = 1 := by
    rw [← measure_union disjoint_sdiff_self_right ((measurableSet_shiftBox m f).diff hQm),
      Set.union_sdiff_cancel hQsub, hbox_meas]
  have hμQ_real : (μ Q).toReal = 1 - α := by
    have h1 := congrArg ENNReal.toReal hμQ_add
    rw [ENNReal.toReal_add (measure_ne_top μ Q) (measure_ne_top μ _), ENNReal.toReal_one] at h1
    linarith
  have hμQ_eq : μ Q = ENNReal.ofReal (1 - α) := by
    rw [← hμQ_real, ENNReal.ofReal_toReal (measure_ne_top μ Q)]
  have hα_le1 : α ≤ 1 := by have : 0 ≤ (μ Q).toReal := ENNReal.toReal_nonneg; linarith
  let a : Fin R → ℝ := fun r => ℓ r + bayesShift m f s (m.host r)
  let η : (NonSender m → ℝ) → Fin R → ℝ := fun δ r =>
    extendDelta m δ (m.host r) - bayesShift m f s (m.host r)
  -- Bound `|η δ r| ≤ 2 * maxHostRtt m f` on `shiftBox m f`:
  have hbs_abs : ∀ h : H, |bayesShift m f s h| ≤ maxHostRtt m f := fun h => by
    unfold bayesShift
    have hbd : ∀ᵐ δ ∂μ, ‖extendDelta m δ h‖ ≤ maxHostRtt m f := by
      have hbox : ∀ᵐ δ ∂μ, δ ∈ shiftBox m f := by rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
      exact hbox.mono fun δ hδ => by
        rw [Real.norm_eq_abs]; exact abs_extendDelta_le_maxHostRtt hδ h
    have h1 := norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at h1
    exact h1
  have hη_abs : ∀ δ ∈ shiftBox m f, ∀ r : Fin R, |-η δ r| ≤ R_b := fun δ hδ r => by
    rw [abs_neg]; dsimp only [η, R_b]
    calc |extendDelta m δ (m.host r) - bayesShift m f s (m.host r)|
        ≤ |extendDelta m δ (m.host r)| + |bayesShift m f s (m.host r)| := abs_sub _ _
      _ ≤ maxHostRtt m f + maxHostRtt m f :=
          add_le_add (abs_extendDelta_le_maxHostRtt hδ (m.host r)) (hbs_abs (m.host r))
      _ = 2 * maxHostRtt m f := by ring
  -- Integral of `B_lam + (∑ r, lam r * η δ r) / R` over `Q` is `≤ B_lam`!
  have hshift_nn : ∀ δ ∈ shiftBox m f, 0 ≤ B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ) := by
    intro δ hδ
    have hle : |(∑ r : Fin R, lam r * η δ r) / (R : ℝ)| ≤ B_lam := by
      rw [abs_div, abs_of_pos hRpos]
      unfold B_lam coupledShiftBudgetAt
      rw [← mul_div_right_comm, Finset.sum_mul]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r _ => ?_)) hRpos.le
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa [abs_neg] using hη_abs δ hδ r)
          (abs_nonneg _)
    linarith [(abs_le.mp hle).1]
  have hη_int_zero : ∀ r : Fin R, ∫ δ, η δ r ∂μ = 0 := fun r => by
    have hint_ext : Integrable (fun δ => extendDelta m δ (m.host r)) μ := by
      refine Integrable.of_bound (measurable_extendDelta m (m.host r)).aestronglyMeasurable
        (maxHostRtt m f) ?_
      have hbox : ∀ᵐ δ ∂μ, δ ∈ shiftBox m f := by rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
      exact hbox.mono fun δ hδ => by
        rw [Real.norm_eq_abs]; exact abs_extendDelta_le_maxHostRtt hδ (m.host r)
    change ∫ δ, (extendDelta m δ (m.host r) - bayesShift m f s (m.host r)) ∂μ = 0
    rw [integral_sub hint_ext (integrable_const _), integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul]
    exact sub_self _
  have hshift_int : ∫⁻ δ in Q,
        ENNReal.ofReal (B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ)) ∂μ
      ≤ ENNReal.ofReal B_lam := by
    have hm_s : Measurable fun δ : NonSender m → ℝ =>
        B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ) :=
      measurable_const.add ((Finset.measurable_sum Finset.univ fun r _ =>
        measurable_const.mul ((measurable_extendDelta m
            (m.host r)).sub measurable_const)).div_const _)
    have hint_s : Integrable (fun δ => B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ)) μ := by
      refine Integrable.of_bound hm_s.aestronglyMeasurable (2 * B_lam) ?_
      have hbox : ∀ᵐ δ ∂μ, δ ∈ shiftBox m f := by rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
      exact hbox.mono fun δ hδ => by
        have hnn := hshift_nn δ hδ
        have hub : (∑ r : Fin R, lam r * η δ r) / (R : ℝ) ≤ B_lam := by
          unfold B_lam coupledShiftBudgetAt
          rw [← mul_div_right_comm, Finset.sum_mul]
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) hRpos.le
          calc lam r * η δ r ≤ |lam r * η δ r| := le_abs_self _
            _ = |lam r| * |η δ r| := abs_mul _ _
            _ ≤ |lam r| * R_b := mul_le_mul_of_nonneg_left
                (by simpa [abs_neg] using hη_abs δ hδ r) (abs_nonneg _)
        rw [Real.norm_of_nonneg hnn]; linarith
    have hint_eq : ∫ δ, (B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ)) ∂μ = B_lam := by
      have hint_term : ∀ r : Fin R, Integrable (fun δ => lam r * η δ r) μ := fun r => by
        have h1 : Integrable (fun δ => extendDelta m δ (m.host r)) μ := by
          refine Integrable.of_bound (measurable_extendDelta m (m.host r)).aestronglyMeasurable
            (maxHostRtt m f) ?_
          have hbox : ∀ᵐ δ ∂μ, δ ∈ shiftBox m f :=
            by rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
          exact hbox.mono fun δ hδ => by
            rw [Real.norm_eq_abs]; exact abs_extendDelta_le_maxHostRtt hδ (m.host r)
        exact (h1.sub (integrable_const _)).const_mul (lam r)
      have hsum_int : ∀ S : Finset (Fin R),
          Integrable (fun δ => ∑ r ∈ S, lam r * η δ r) μ
            ∧ ∫ δ, (∑ r ∈ S, lam r * η δ r) ∂μ = 0 := fun S => by
        classical
        induction S using Finset.induction_on with
        | empty =>
          simp [integral_zero]
        | @insert r S hr ih =>
          have hfn : (fun δ => ∑ x ∈ insert r S, lam x * η δ x)
              = fun δ => lam r * η δ r + ∑ x ∈ S, lam x * η δ x :=
            funext fun δ => Finset.sum_insert hr
          rw [hfn]
          refine ⟨(hint_term r).add ih.1, ?_⟩
          rw [integral_add (hint_term r) ih.1, integral_const_mul, hη_int_zero r, mul_zero,
            ih.2, add_zero]
      have hsum_zero : ∫ δ, (∑ r : Fin R, lam r * η δ r) / (R : ℝ) ∂μ = 0 := by
        rw [integral_div, (hsum_int Finset.univ).2, zero_div]
      rw [integral_add (integrable_const B_lam) ((hsum_int Finset.univ).1.div_const _),
        hsum_zero, add_zero, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
            one_smul]
    calc ∫⁻ δ in Q, ENNReal.ofReal (B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ)) ∂μ
        ≤ ∫⁻ δ, ENNReal.ofReal (B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ)) ∂μ :=
          setLIntegral_le_lintegral Q _
      _ = ENNReal.ofReal (∫ δ, (B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ)) ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_s]
          have hbox : ∀ᵐ δ ∂μ, δ ∈ shiftBox m f :=
            by rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
          exact hbox.mono fun δ hδ => hshift_nn δ hδ
      _ = ENNReal.ofReal B_lam := by rw [hint_eq]
  -- Apply `pointwise_frame_coupled_le_at` pointwise on `Q` and integrate!
  have hpt_Q : ∀ δ ∈ Q,
      ENNReal.ofReal ((∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) C_eff (ℓ r + extendDelta m δ (m.host r)))
              / (R : ℝ))
        + ENNReal.ofReal B_lam
      ≤ ENNReal.ofReal (min ((c.sync : ℝ) * varFin a) C_var)
        + ENNReal.ofReal ((∑ r : Fin R, frameLevelVal c m.targetLatency K_main
            (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ))
        + ENNReal.ofReal (B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ))
        + ENNReal.ofReal (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) := fun δ hδ => by
    have hpw := pointwise_frame_coupled_le_at m c hR hu1 hC hRb_nn hpos hlam
      (l := fun r => ℓ r + extendDelta m δ (m.host r)) (b := fun r => -η δ r)
      (hl_ge δ hδ) (hη_abs δ (hQsub hδ))
    dsimp only at hpw
    have hl_add_b : (fun r => ℓ r + extendDelta m δ (m.host r) + -η δ r) = a :=
      funext fun r => by dsimp only [a, η]; ring
    have hneg_sum : (∑ r : Fin R, lam r * -η δ r) = -(∑ r : Fin R, lam r * η δ r) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hl_add_b] at hpw
    have hlhs_nn : 0 ≤ (∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
        (tiltedTarget c m.targetLatency (lam r)) C_eff (ℓ r + extendDelta m δ (m.host r)))
            / (R : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun r _ => frameLevelVal_nonneg _ _ hCeff_nn _) hRpos.le
    rw [← ENNReal.ofReal_add hlhs_nn hBlam_nn]
    have hreal : (∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) C_eff (ℓ r + extendDelta m δ (m.host r)))
              / (R : ℝ)
          + B_lam
        ≤ min ((c.sync : ℝ) * varFin a) C_var
          + (∑ r : Fin R, frameLevelVal c m.targetLatency K_main
              (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ)
          + (B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ))
          + (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) := by
      have hsub_eq : B_lam - (∑ r : Fin R, lam r * -η δ r) / (R : ℝ)
          = B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ) := by
        rw [hneg_sum, neg_div, sub_neg_eq_add]
      linarith
    exact (ENNReal.ofReal_le_ofReal hreal).trans (ENNReal.ofReal_add_le.trans
      (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)) le_rfl))
  have hQ_int : (∫⁻ δ in Q,
        ENNReal.ofReal ((∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) C_eff (ℓ r + extendDelta m δ (m.host r)))
          / (R : ℝ)) ∂μ)
        + ENNReal.ofReal ((1 - α) * B_lam)
      ≤ ENNReal.ofReal (min ((c.sync : ℝ) * varFin a) C_var)
        + (∫⁻ δ in Q, ENNReal.ofReal ((∑ r : Fin R, frameLevelVal c m.targetLatency K_main
            (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ)) ∂μ)
        + ENNReal.ofReal B_lam
        + ENNReal.ofReal (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) := by
    have hm1 : Measurable fun δ : NonSender m → ℝ =>
        ENNReal.ofReal ((∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) C_eff (ℓ r + extendDelta m δ (m.host r)))
              / (R : ℝ)) := by
      refine ENNReal.measurable_ofReal.comp ((Finset.measurable_sum Finset.univ fun r _ =>
          ?_).div_const _)
      unfold frameLevelVal
      have hcoord : Measurable fun δ : NonSender m → ℝ => ℓ r + extendDelta m δ (m.host r) :=
        measurable_const.add (measurable_extendDelta m (m.host r))
      exact ((measurable_const.mul (hcoord.max measurable_const)).add
        (measurable_const.mul ((hcoord.sub measurable_const).pow_const 2))).min measurable_const
    have hm2 : Measurable fun δ : NonSender m → ℝ =>
        ENNReal.ofReal ((∑ r : Fin R, frameLevelVal c m.targetLatency K_main
          (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ)) := by
      refine ENNReal.measurable_ofReal.comp ((Finset.measurable_sum Finset.univ fun r _ =>
          ?_).div_const _)
      unfold frameLevelVal
      have hcoord : Measurable fun δ : NonSender m → ℝ => ℓ r + extendDelta m δ (m.host r) :=
        measurable_const.add (measurable_extendDelta m (m.host r))
      exact ((measurable_const.mul (hcoord.max measurable_const)).add
        (measurable_const.mul ((hcoord.sub measurable_const).pow_const 2))).min measurable_const
    have hm3 : Measurable fun δ : NonSender m → ℝ =>
        ENNReal.ofReal (B_lam + (∑ r : Fin R, lam r * η δ r) / (R : ℝ)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.add
        ((Finset.measurable_sum Finset.univ fun r _ =>
          measurable_const.mul ((measurable_extendDelta m
              (m.host r)).sub measurable_const)).div_const _))
    have hμQ_le1 : μ Q ≤ 1 := by rw [← hbox_meas]; exact measure_mono hQsub
    have hint := setLIntegral_mono_ae' (μ := μ) hQm (Eventually.of_forall hpt_Q)
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, hμQ_eq,
      ← ENNReal.ofReal_mul hBlam_nn, mul_comm B_lam (1 - α)] at hint
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hm3,
      lintegral_add_left measurable_const, setLIntegral_const, setLIntegral_const] at hint
    refine hint.trans (add_le_add (add_le_add (add_le_add ?_ le_rfl) hshift_int) ?_)
    · exact (mul_le_mul_right hμQ_le1 _).trans_eq (mul_one _)
    · exact (mul_le_mul_right hμQ_le1 _).trans_eq (mul_one _)
  -- Cancel `ENNReal.ofReal ((1 - α) * B_lam)` from `ENNReal.ofReal B_lam` (leaving `α * B_lam`)!
  have hQ_canc : ∫⁻ δ in Q,
        ENNReal.ofReal ((∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) C_eff (ℓ r + extendDelta m δ (m.host r)))
          / (R : ℝ)) ∂μ
      ≤ ENNReal.ofReal (min ((c.sync : ℝ) * varFin a) C_var)
        + (∫⁻ δ in Q, ENNReal.ofReal ((∑ r : Fin R, frameLevelVal c m.targetLatency K_main
            (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ)) ∂μ)
        + ENNReal.ofReal (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam)
        + ENNReal.ofReal (α * B_lam) := by
    have hB_split : ENNReal.ofReal B_lam
        = ENNReal.ofReal (α * B_lam) + ENNReal.ofReal ((1 - α) * B_lam) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hα0 hBlam_nn) (mul_nonneg (by linarith) hBlam_nn)]
      congr 1; ring
    have h1 : (∫⁻ δ in Q, ENNReal.ofReal ((∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) C_eff (ℓ r + extendDelta m δ (m.host r)))
          / (R : ℝ)) ∂μ) + ENNReal.ofReal ((1 - α) * B_lam)
        ≤ (ENNReal.ofReal (min ((c.sync : ℝ) * varFin a) C_var)
            + (∫⁻ δ in Q, ENNReal.ofReal ((∑ r : Fin R, frameLevelVal c m.targetLatency K_main
                (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ)) ∂μ)
            + ENNReal.ofReal (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam)
            + ENNReal.ofReal (α * B_lam)) + ENNReal.ofReal ((1 - α) * B_lam) :=
      hQ_int.trans_eq (by rw [hB_split]; ac_rfl)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1
  -- Combine with `fiber_frame_capped_sync_with_var_ge`!
  have hfib := fiber_frame_capped_sync_with_var_ge hs hposZ hfinZ c hR ℓ hQm hQsub hCvar_nn
  dsimp only at hfib
  have hbar_nn : 0 ≤ bayesAsymRiskAt m f (syncWeights c) s := by
    unfold bayesAsymRiskAt; exact integral_nonneg fun _ => shiftCost_nonneg _ _
  have hmin_nn : 0 ≤ min ((c.sync : ℝ) * varFin a) C_var :=
    le_min (mul_nonneg c.sync.coe_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hRpos.le)) hCvar_nn
  have hfib' : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s)
        + ENNReal.ofReal (min ((c.sync : ℝ) * varFin a) C_var)
      ≤ (∫⁻ δ in Q, min (ENNReal.ofReal K_cap)
            (ENNReal.ofReal ((c.sync : ℝ)
              * varFin (fun r => ℓ r + extendDelta m δ (m.host r)))) ∂μ)
        + ENNReal.ofReal (2 * α * (C_sync + C_var)) := by
    rw [← ENNReal.ofReal_add hbar_nn hmin_nn]
    have hsplit : bayesAsymRiskAt m f (syncWeights c) s + min ((c.sync : ℝ) * varFin a) C_var
        ≤ max (bayesAsymRiskAt m f (syncWeights c) s + min ((c.sync : ℝ) * varFin a) C_var
            - 2 * α * (C_sync + C_var)) 0 + 2 * α * (C_sync + C_var) := by
      linarith [le_max_left (bayesAsymRiskAt m f (syncWeights c) s
        + min ((c.sync : ℝ) * varFin a) C_var - 2 * α * (C_sync + C_var)) 0]
    calc ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s + min ((c.sync : ℝ)
        * varFin a) C_var)
        ≤ ENNReal.ofReal (max (bayesAsymRiskAt m f (syncWeights c) s
              + min ((c.sync : ℝ) * varFin a) C_var - 2 * α * (C_sync + C_var)) 0)
            + ENNReal.ofReal (2 * α * (C_sync + C_var)) :=
          (ENNReal.ofReal_le_ofReal hsplit).trans ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s
              + min ((c.sync : ℝ) * varFin a) C_var - 2 * α * (C_sync + C_var))
            + ENNReal.ofReal (2 * α * (C_sync + C_var)) := by
          have hmax : ∀ x : ℝ, ENNReal.ofReal (max x 0) = ENNReal.ofReal x := fun x => by
            rcases le_total x 0 with h | h
            · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
            · rw [max_eq_left h]
          rw [hmax]
      _ ≤ _ := add_le_add hfib le_rfl
  have hm_sync : Measurable fun δ : NonSender m → ℝ =>
      min (ENNReal.ofReal K_cap)
        (ENNReal.ofReal ((c.sync : ℝ) * varFin (fun r => ℓ r + extendDelta m δ (m.host r)))) := by
    refine measurable_const.min (ENNReal.measurable_ofReal.comp (measurable_const.mul ?_))
    unfold varFin meanFin
    have hcoord : ∀ r : Fin R, Measurable fun δ : NonSender m → ℝ =>
        ℓ r + extendDelta m δ (m.host r) := fun r =>
      measurable_const.add (measurable_extendDelta m (m.host r))
    have hmean : Measurable fun δ : NonSender m → ℝ =>
        (∑ r : Fin R, (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ) :=
      (Finset.measurable_sum Finset.univ fun r _ => hcoord r).div_const _
    exact (Finset.measurable_sum Finset.univ fun r _ =>
        ((hcoord r).sub hmean).pow_const 2).div_const _
  have hα_comb : ENNReal.ofReal (2 * α * (C_sync + C_var)) + ENNReal.ofReal (α * B_lam)
      ≤ ENNReal.ofReal (2 * α * (C_sync + C_var + B_lam)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  calc ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s)
          + ∫⁻ δ in Q, ENNReal.ofReal ((∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
              (tiltedTarget c m.targetLatency (lam r)) C_eff
                (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ)) ∂μ
      ≤ ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s)
          + (ENNReal.ofReal (min ((c.sync : ℝ) * varFin a) C_var)
            + (∫⁻ δ in Q, ENNReal.ofReal ((∑ r : Fin R, frameLevelVal c m.targetLatency K_main
                (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ)) ∂μ)
            + ENNReal.ofReal (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam)
            + ENNReal.ofReal (α * B_lam)) := add_le_add le_rfl hQ_canc
    _ = (ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s)
            + ENNReal.ofReal (min ((c.sync : ℝ) * varFin a) C_var))
          + (∫⁻ δ in Q, ENNReal.ofReal ((∑ r : Fin R, frameLevelVal c m.targetLatency K_main
              (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ)) ∂μ)
          + ENNReal.ofReal (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam)
          + ENNReal.ofReal (α * B_lam) := by ac_rfl
    _ ≤ ((∫⁻ δ in Q, min (ENNReal.ofReal K_cap)
              (ENNReal.ofReal ((c.sync : ℝ)
                * varFin (fun r => ℓ r + extendDelta m δ (m.host r)))) ∂μ)
            + ENNReal.ofReal (2 * α * (C_sync + C_var)))
          + (∫⁻ δ in Q, ENNReal.ofReal ((∑ r : Fin R, frameLevelVal c m.targetLatency K_main
              (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ)) ∂μ)
          + ENNReal.ofReal (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam)
          + ENNReal.ofReal (α * B_lam) :=
            add_le_add (add_le_add (add_le_add hfib' le_rfl) le_rfl) le_rfl
    _ = ((∫⁻ δ in Q, min (ENNReal.ofReal K_cap)
              (ENNReal.ofReal ((c.sync : ℝ)
                * varFin (fun r => ℓ r + extendDelta m δ (m.host r)))) ∂μ)
            + (∫⁻ δ in Q, ENNReal.ofReal ((∑ r : Fin R, frameLevelVal c m.targetLatency K_main
                (ℓ r + extendDelta m δ (m.host r))) / (R : ℝ)) ∂μ))
          + ENNReal.ofReal (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam)
          + (ENNReal.ofReal (2 * α * (C_sync + C_var)) + ENNReal.ofReal (α * B_lam)) := by ac_rfl
    _ ≤ _ := by
        rw [← lintegral_add_left hm_sync]
        exact add_le_add le_rfl hα_comb

/-! ### 6E. Shared coupled observables and Branch 3 lower bound -/

theorem cpl_add_liminf_le (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n => u n + v n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat,
    Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add]
  refine iSup_le fun n₁ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun n₂ => ?_
  exact le_iSup_of_le (max n₁ n₂) (le_iInf fun m => le_iInf fun hm =>
    add_le_add (iInf₂_le m (le_trans (le_max_left _ _) hm))
      (iInf₂_le m (le_trans (le_max_right _ _) hm)))

theorem cpl_limsup_add_le (u v : ℕ → ℝ≥0∞) :
    limsup (fun n => u n + v n) atTop ≤ limsup u atTop + limsup v atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
    Filter.limsup_eq_iInf_iSup_of_nat, ENNReal.iInf_add]
  refine le_iInf fun n₁ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun n₂ => ?_
  exact iInf_le_of_le (max n₁ n₂) (iSup₂_le fun m hm =>
    add_le_add (le_iSup₂_of_le m (le_trans (le_max_left _ _) hm) le_rfl)
      (le_iSup₂_of_le m (le_trans (le_max_right _ _) hm) le_rfl))

theorem cpl_limsup_add_liminf_le (u v : ℕ → ℝ≥0∞) :
    limsup u atTop + liminf v atTop ≤ limsup (fun n => u n + v n) atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.liminf_eq_iSup_iInf_of_nat,
    Filter.limsup_eq_iInf_iSup_of_nat, ENNReal.add_iSup]
  refine iSup_le fun n₁ => le_iInf fun n₂ => ?_
  set N := max n₁ n₂
  have hsup_eq : (⨆ m, ⨆ (_ : N ≤ m), u m) = ⨆ k : ℕ, u (N + k) :=
    le_antisymm
      (iSup₂_le fun m hm => le_iSup_of_le (m - N) (by rw [Nat.add_sub_cancel' hm]))
      (iSup_le fun k => le_iSup₂_of_le (N + k) (Nat.le_add_right N k) le_rfl)
  calc (⨅ k, ⨆ m, ⨆ (_ : k ≤ m), u m) + (⨅ m, ⨅ (_ : n₁ ≤ m), v m)
      ≤ (⨆ m, ⨆ (_ : N ≤ m), u m) + (⨅ m, ⨅ (_ : N ≤ m), v m) :=
        add_le_add (iInf_le _ N) (le_iInf fun m => le_iInf fun hm =>
          iInf₂_le m (le_trans (le_max_left n₁ n₂) hm))
    _ = (⨆ k : ℕ, u (N + k)) + (⨅ m, ⨅ (_ : N ≤ m), v m) := by rw [hsup_eq]
    _ = ⨆ k : ℕ, (u (N + k) + ⨅ m, ⨅ (_ : N ≤ m), v m) := ENNReal.iSup_add _
    _ ≤ ⨆ m, ⨆ (_ : n₂ ≤ m), (u m + v m) := iSup_le fun k =>
        le_iSup₂_of_le (N + k) (le_trans (le_max_right n₁ n₂) (Nat.le_add_right N k))
          (add_le_add le_rfl (iInf₂_le (N + k) (Nat.le_add_right N k)))

theorem cpl_le_add_min_of_le {a b c cap : ℝ≥0∞} (h1 : a ≤ b + c) (h2 : a ≤ cap) :
    a ≤ b + min c cap := by
  rcases le_total c cap with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]; exact h2.trans le_add_self

theorem cpl_splitPrior_map [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) :
    P.map (fun ω => (D ω).edgeSplits) = splitPrior m := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
    (measurable_edgeSplits (R := R)).comp_aemeasurable hm
  have hind_s : iIndepFun (fun (z : Edge H) ω => (D ω).part o (.split z)) P :=
    (hD.independent o).precomp fun _ _ h => by injection h
  have hmap := hind_s.map_fun_eq_infinitePi_map₀ hXsm
  have _ : ∀ z : Edge H, IsProbabilityMeasure (P.map fun ω => (D ω).edgeSplits z) :=
    fun z => (Measure.isProbabilityMeasure_map_iff (hXsm.eval z)).mpr hprob
  rw [hmap, Measure.infinitePi_eq_pi]
  congr 1; funext z
  have hne : (o z).1.1 ≠ (o z).1.2 := fun he =>
    z.2 (by rw [← (o z).2, he]; exact Sym2.mk_isDiag_iff.mpr rfl)
  rw [m.edgeShape_orient o z]; exact (hD.split_law _ _ hne).map_eq

theorem blindBudgetRate_ne_top [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    {u α_b w_b : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hα1 : α_b < 1) (hwb : 0 ≤ w_b)
    (k₀ : ℕ) (r : Fin R) :
    blindBudgetRate m f u α_b w_b k₀ r ≠ ⊤ := by
  unfold blindBudgetRate
  have _ : IsProbabilityMeasure (splitPrior m) := splitPrior_prob m
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (w_b * (m.frames : ℝ))) ENNReal.ofReal_ne_top ?_
  calc ∫⁻ s, ENNReal.ofReal (blindBudgetRateAt m f u α_b w_b k₀ r s) ∂(splitPrior m)
      ≤ ∫⁻ _, ENNReal.ofReal (w_b * (m.frames : ℝ)) ∂(splitPrior m) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨hs, _, _⟩
        refine ENNReal.ofReal_le_ofReal ?_
        unfold blindBudgetRateAt
        by_cases hr : m.host r = m.sender
        · rw [ite_eq_left hr]; positivity
        · rw [ite_eq_right hr]; dsimp only
          have hp0 : 0 ≤ f.lossProbability m.sender (m.host r) := f.lossProbability_nonneg _ _
          have hp1 : f.lossProbability m.sender (m.host r) ≤ 1 :=
            (f.lossProbability_lt_one _ _).le
          have hRpos : 0 < minCycleRttOfSplits m f s m.sender (m.host r) := by
            unfold minCycleRttOfSplits minPathDelay
            have h1 : 0 < fwdDelayOf m f (splitFromEdge s) m.sender (m.host r) :=
              fwdDelayOf_splitFromEdge_pos hs m.sender (m.host r)
            have h2 : 0 ≤ minHopDist (fwdDelayOf m f (splitFromEdge s)) (Fintype.card H)
                (m.host r) m.sender :=
              minHopDist_nonneg (fun i j => (fwdDelayOf_splitFromEdge_pos hs i j).le) _ _ _
            linarith
          have hceff : blindEffCoeff m u α_b (minCycleRttOfSplits m f s m.sender (m.host r)) ≤ 1 :=
            (blindEffCoeff_le_dropToMiss m hu1 hα1 hRpos).trans
              ((blindDropToMissCoeff_le_inv13 m hu0 hu1 hα1 hRpos).trans (by norm_num))
          have hceff0 : 0 ≤ blindEffCoeff m u α_b (minCycleRttOfSplits m f s m.sender (m.host r)) :=
            (blindEffCoeff_pos m hu1 hα1 hRpos).le
          have hpk : f.lossProbability m.sender (m.host r) ^ k₀
              * (1 - f.lossProbability m.sender (m.host r)) ≤ 1 := by
            have h1 : f.lossProbability m.sender (m.host r) ^ k₀ ≤ 1 := pow_le_one₀ hp0 hp1
            have h2 : 1 - f.lossProbability m.sender (m.host r) ≤ 1 := by linarith
            nlinarith [pow_nonneg hp0 k₀]
          have hpk0 : 0 ≤ f.lossProbability m.sender (m.host r) ^ k₀
              * (1 - f.lossProbability m.sender (m.host r)) :=
            mul_nonneg (pow_nonneg hp0 k₀) (sub_nonneg.mpr hp1)
          have hm0 : (0 : ℝ) ≤ (m.frames : ℝ) := Nat.cast_nonneg _
          have hprod : blindEffCoeff m u α_b (minCycleRttOfSplits m f s m.sender (m.host r))
              * (f.lossProbability m.sender (m.host r) ^ k₀
                * (1 - f.lossProbability m.sender (m.host r))) ≤ 1 := by nlinarith
          calc w_b * blindEffCoeff m u α_b (minCycleRttOfSplits m f s m.sender (m.host r))
                * (f.lossProbability m.sender (m.host r) ^ k₀
                  * (1 - f.lossProbability m.sender (m.host r))) * (m.frames : ℝ)
              = (w_b * (m.frames : ℝ)) * (blindEffCoeff m u α_b
                  (minCycleRttOfSplits m f s m.sender (m.host r))
                  * (f.lossProbability m.sender (m.host r) ^ k₀
                    * (1 - f.lossProbability m.sender (m.host r)))) := by ring
            _ ≤ (w_b * (m.frames : ℝ)) * 1 := mul_le_mul_of_nonneg_left hprod (mul_nonneg hwb hm0)
            _ = w_b * (m.frames : ℝ) := mul_one _
    _ = ENNReal.ofReal (w_b * (m.frames : ℝ)) := by rw [lintegral_const, measure_univ, mul_one]

theorem lintegral_blindBudget_eq [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {u α_b w_b : ℝ} {k₀ B_ceil : ℕ} {r : Fin R} (hr : m.host r ≠ m.sender) :
    let s := m.sender
    let h := m.host r
    let p_l := f.lossProbability s h
    ∫⁻ ω, ENNReal.ofReal (w_b * blindEffCoeff m u α_b (minCycleRtt m f (D ω) s h)
          * (p_l ^ k₀ * (1 - p_l)) * (B_ceil : ℝ) * (m.frames : ℝ)) ∂P
      = ENNReal.ofReal (B_ceil : ℝ) * blindBudgetRate m f u α_b w_b k₀ r := by
  dsimp only
  have hm := hD.aemeasurable
  have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
    (measurable_edgeSplits (R := R)).comp_aemeasurable hm
  have hlaw := cpl_splitPrior_map hD
  have hae : ∀ᵐ ω ∂P,
      ENNReal.ofReal (w_b * blindEffCoeff m u α_b (minCycleRtt m f (D ω) m.sender (m.host r))
          * (f.lossProbability m.sender (m.host r) ^ k₀ * (1
              - f.lossProbability m.sender (m.host r)))
          * (B_ceil : ℝ) * (m.frames : ℝ))
        = ENNReal.ofReal (B_ceil : ℝ)
          * ENNReal.ofReal (blindBudgetRateAt m f u α_b w_b k₀ r (D ω).edgeSplits) := by
    filter_upwards [hD.ae_regular] with ω hd
    rw [minCycleRtt_eq_ofSplits hd (hD.split_swap ω) hr.symm,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg B_ceil)]
    unfold blindBudgetRateAt; rw [ite_eq_right hr]; congr 1; ring
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmap := lintegral_map' (μ := P) (g := fun ω => (D ω).edgeSplits)
    (f := fun s => ENNReal.ofReal (blindBudgetRateAt m f u α_b w_b k₀ r s))
    (ENNReal.measurable_ofReal.comp
      (measurable_blindBudgetRateAt m f u α_b w_b k₀ r)).aemeasurable hXsm
  rw [hlaw] at hmap
  exact hmap.symm

/-- Parameterized capped frame-sync observable `min (K_cap) (c.sync * varFin)` integrated over
frames captured before `T` played by all speakers. -/
def cplFrameCapSyncSG [Fintype H] (m : Told H R) (f : Member m) (c : Weights)
    (K_cap : ℝ) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (T : ℝ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑' n : ℕ,
    if d.captureAtM f n < T
        ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
      min (ENNReal.ofReal K_cap)
        (ENNReal.ofReal ((c.sync : ℝ) * varFin fun r : Fin R =>
          (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
        * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
    else 0

theorem measurable_cplFrameCapSyncSG [Fintype H] (m : Told H R) (f : Member m)
    (c : Weights) (K_cap : ℝ) {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k)) (T : ℝ) :
    Measurable (cplFrameCapSyncSG m f c K_cap S G T) := by
  classical
  have hterm : ∀ n : ℕ, Measurable fun d : Draw H R =>
      if d.captureAtM f n < T
          ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
        min (ENNReal.ofReal K_cap)
          (ENNReal.ofReal ((c.sync : ℝ) * varFin fun r : Fin R =>
            (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
          * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
      else 0 := fun n => by
    have hcond : MeasurableSet {d : Draw H R | d.captureAtM f n < T
        ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome} := by
      have heq : {d : Draw H R | d.captureAtM f n < T
          ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome}
          = {d : Draw H R | d.captureAtM f n < T}
            ∩ ⋂ r : Fin R,
                {d : Draw H R | (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome} := by
        ext d; simp
      rw [heq]
      exact (measurableSet_lt (measurable_captureAtM f n) measurable_const).inter
        (MeasurableSet.iInter fun r => (measurable_playTimeSG f hSm hGm r n).1)
    have hlat : ∀ r : Fin R, Measurable fun d : Draw H R =>
        (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n := fun r =>
      (measurable_playTimeSG f hSm hGm r n).2.sub (measurable_captureAtM f n)
    have hvar : Measurable fun d : Draw H R => varFin fun r : Fin R =>
        (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n := by
      unfold varFin meanFin
      have hmean : Measurable fun d : Draw H R =>
          (∑ r : Fin R, ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0
            - d.captureAtM f n)) / (R : ℝ) :=
        (Finset.measurable_sum Finset.univ fun r _ => hlat r).div_const _
      exact (Finset.measurable_sum Finset.univ fun r _ =>
          ((hlat r).sub hmean).pow_const 2).div_const _
    have hdt : Measurable fun d : Draw H R =>
        ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) :=
      ENNReal.measurable_ofReal.comp ((measurable_captureAtM f (n
          + 1)).sub (measurable_captureAtM f n))
    exact Measurable.ite hcond
      ((measurable_const.min (ENNReal.measurable_ofReal.comp (measurable_const.mul hvar))).mul hdt)
      measurable_const
  have heq : cplFrameCapSyncSG m f c K_cap S G T
      = fun d => ⨆ N : ℕ, ∑ n ∈ Finset.range N,
          if d.captureAtM f n < T
              ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
            min (ENNReal.ofReal K_cap)
              (ENNReal.ofReal ((c.sync : ℝ) * varFin fun r : Fin R =>
                (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
              * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
          else 0 := funext fun d => by unfold cplFrameCapSyncSG; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun n _ => hterm n

theorem cplFrameCapSyncSG_le_accrued [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f) {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (c : Weights) (K_cap T : ℝ)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hplays : ∀ r k, σ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k) :
    let w := drawWorld m f hex d hd
    cplFrameCapSyncSG m f c K_cap S G T d
      ≤ (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost (σ.plays w lookahead)) T := by
  classical
  dsimp only
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead
  have hplays_fun : ∀ r, plays r = playsSG S G d r := fun r => funext (hplays r)
  unfold cplFrameCapSyncSG World.accruedFrames
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have hcapM : d.captureAtM f n = w.source.capture n := Draw.captureAtM_eq hd n
  have hcapM1 : d.captureAtM f (n + 1) = w.source.capture (n + 1) := Draw.captureAtM_eq hd (n + 1)
  by_cases hcond : d.captureAtM f n < T
      ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome
  · rw [ite_eq_left hcond, hcapM, hcapM1, ite_eq_left (by rw [← hcapM]; exact hcond.1), ← mul_assoc]
    refine mul_le_mul_left ((min_le_right _ _).trans ?_) _
    have hT_eq : ∀ r : Fin R, w.playTime plays r n
        = some ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0) := fun r => by
      have houtM : d.outAtM f r = (w.speaker r).out := funext fun k => Draw.outAtM_eq hd r k
      have hpt_eq : w.playTime plays r n = Spec.playTime (d.outAtM f r) (playsSG S G d r) n := by
        unfold World.playTime; rw [houtM, hplays_fun r]
      rw [hpt_eq]
      obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp (hcond.2 r)
      rw [ht₀, Option.getD_some]
    have hmod := w.weighted_frame_modal_split plays (syncWeights c) hR n hT_eq
    have hsync_eq : (syncWeights c).sync = c.sync ∧ (syncWeights c).tracking = 0 := ⟨rfl, rfl⟩
    rw [hsync_eq.1, hsync_eq.2, ENNReal.coe_zero, zero_mul, add_zero] at hmod
    rw [hmod]
    simp only [NNReal.coe_zero, add_zero, zero_mul]
    exact le_rfl
  · rw [ite_eq_right hcond]; exact zero_le

theorem cplFrameCapSyncSG_le_cap [Fintype H] {m : Told H R} {f : Member m}
    {d : Draw H R} (hd : d.Regular f) (c : Weights) {K_cap T : ℝ}
    (hK : 0 ≤ K_cap) (hT : d.captureAt f 0 < T)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ) :
    cplFrameCapSyncSG m f c K_cap S G T d
      ≤ ENNReal.ofReal (K_cap * (T - d.captureAt f 0 + Real.exp m.clockTolerance / m.rate)) := by
  classical
  set F_cap := Nat.find (hd.capture_unbounded T)
  have hF_ge : T ≤ d.captureAt f F_cap := Nat.find_spec (hd.capture_unbounded T)
  have hF_lt : d.captureAt f F_cap < T + Real.exp m.clockTolerance / m.rate := by
    by_cases h0 : F_cap = 0
    · rw [h0] at hF_ge; linarith
    · have hprev : d.captureAt f (F_cap - 1) < T :=
        not_le.mp (Nat.find_min (hd.capture_unbounded T) (by omega))
      have hst := (hd.captureAt_succ_sub_bounds (F_cap - 1)).2
      rw [Nat.sub_add_cancel (by omega)] at hst
      linarith
  have hcap_ge : ∀ n, F_cap ≤ n → T ≤ d.captureAt f n := fun n hn =>
    hF_ge.trans ((hd.deviceTime_strict none _).monotone
      (div_le_div_of_nonneg_right (by exact_mod_cast hn) m.rate_pos.le))
  unfold cplFrameCapSyncSG
  rw [tsum_eq_sum (s := Finset.range F_cap) fun n hn => by
    rw [ite_eq_right]; intro h
    have hlt := h.1; rw [Draw.captureAtM_eq hd] at hlt
    exact not_lt.mpr (hcap_ge n (not_lt.mp (by simpa [Finset.mem_range] using hn))) hlt]
  calc ∑ n ∈ Finset.range F_cap, _
      ≤ ∑ n ∈ Finset.range F_cap,
          ENNReal.ofReal K_cap * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        split_ifs
        · rw [Draw.captureAtM_eq hd, Draw.captureAtM_eq hd]
          exact mul_le_mul_left (min_le_left _ _) _
        · exact zero_le
    _ = ENNReal.ofReal K_cap * ∑ n ∈ Finset.range F_cap,
          ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal K_cap * ENNReal.ofReal (d.captureAt f F_cap - d.captureAt f 0) := by
        congr 1
        rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by
            have := (hd.captureAt_succ_sub_bounds n).1
            have : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
            linarith,
          Finset.sum_range_sub (d.captureAt f) F_cap]
    _ = ENNReal.ofReal (K_cap * (d.captureAt f F_cap - d.captureAt f 0)) :=
        (ENNReal.ofReal_mul hK).symm
    _ ≤ ENNReal.ofReal (K_cap * (T - d.captureAt f 0 + Real.exp m.clockTolerance / m.rate)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hK)

theorem cpl_frameLvl_le_cap {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (c : Weights) {K_main C_exc T : ℝ} (hK : 0 ≤ K_main) (hC : 0 ≤ C_exc)
    (hT : d.captureAt f 0 < T)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ) (r : Fin R) :
    frameCapLvlSG m f c K_main S G r T d + frameExcessLvlSG m f c K_main C_exc S G r T d
      ≤ ENNReal.ofReal ((K_main + C_exc) * (T - d.captureAt f 0 + Real.exp m.clockTolerance
          / m.rate)) := by
  classical
  set F_cap := Nat.find (hd.capture_unbounded T)
  have hF_ge : T ≤ d.captureAt f F_cap := Nat.find_spec (hd.capture_unbounded T)
  have hF_lt : d.captureAt f F_cap < T + Real.exp m.clockTolerance / m.rate := by
    by_cases h0 : F_cap = 0
    · rw [h0] at hF_ge; linarith
    · have hprev : d.captureAt f (F_cap - 1) < T :=
        not_le.mp (Nat.find_min (hd.capture_unbounded T) (by omega))
      have hst := (hd.captureAt_succ_sub_bounds (F_cap - 1)).2
      rw [Nat.sub_add_cancel (by omega)] at hst
      linarith
  have hcap_ge : ∀ n, F_cap ≤ n → T ≤ d.captureAt f n := fun n hn =>
    hF_ge.trans ((hd.deviceTime_strict none _).monotone
      (div_le_div_of_nonneg_right (by exact_mod_cast hn) m.rate_pos.le))
  unfold frameCapLvlSG frameExcessLvlSG
  rw [tsum_eq_sum (s := Finset.range F_cap) fun n hn => by
      rw [ite_eq_right]; intro h; rw [Draw.captureAtM_eq hd] at h
      exact not_lt.mpr (hcap_ge n (not_lt.mp (by simpa [Finset.mem_range] using hn))) h.1,
    tsum_eq_sum (s := Finset.range F_cap) fun n hn => by
      rw [ite_eq_right]; intro h; rw [Draw.captureAtM_eq hd] at h
      exact not_lt.mpr (hcap_ge n (not_lt.mp (by simpa [Finset.mem_range] using hn))) h.1,
    ← Finset.sum_add_distrib]
  calc ∑ n ∈ Finset.range F_cap, _
      ≤ ∑ n ∈ Finset.range F_cap,
          ENNReal.ofReal (K_main + C_exc) * ENNReal.ofReal (d.captureAt f (n + 1)
              - d.captureAt f n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hc : d.captureAtM f n < T
            ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome
        · rw [ite_eq_left hc, ite_eq_left hc, Draw.captureAtM_eq hd, Draw.captureAtM_eq hd,
              ← add_mul]
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_add (frameLevelVal_nonneg _ _ hK _) (le_max_right _ _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : frameLevelVal c m.targetLatency K_main
              ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAt f n)
              ≤ K_main := min_le_right _ _
          have h2 : frameLevelVal c m.targetLatency (K_main + C_exc)
              ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAt f n)
              ≤ K_main + C_exc := min_le_right _ _
          rcases le_total
            (frameLevelVal c m.targetLatency (K_main + C_exc)
              ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAt f n)
                  - K_main) 0
            with hle | hge
          · rw [max_eq_right hle]; linarith
          · rw [max_eq_left hge]; linarith
        · rw [ite_eq_right hc, ite_eq_right hc, add_zero]; exact zero_le
    _ = ENNReal.ofReal (K_main + C_exc) * ∑ n ∈ Finset.range F_cap,
          ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal (K_main + C_exc) * ENNReal.ofReal (d.captureAt f F_cap
          - d.captureAt f 0) := by
        congr 1
        rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by
            have := (hd.captureAt_succ_sub_bounds n).1
            have : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
            linarith,
          Finset.sum_range_sub (d.captureAt f) F_cap]
    _ = ENNReal.ofReal ((K_main + C_exc) * (d.captureAt f F_cap - d.captureAt f 0)) :=
        (ENNReal.ofReal_mul (add_nonneg hK hC)).symm
    _ ≤ ENNReal.ofReal ((K_main + C_exc) * (T - d.captureAt f 0 + Real.exp m.clockTolerance
          / m.rate)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hK hC))

open Classical in
/-- Summed per-cell spliced curve expectation bound over `Finset.range J`. -/
theorem cpl_curvesSum_expectation_le [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {u wM wD C_cap ℓ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hℓ : 0 < ℓ) (hℓ_rtt : ℓ ≤ f.roundTrip m.sender (m.host r)) (J : ℕ)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u) :
    ∫⁻ ω, ((∑ j ∈ Finset.range J,
          if D ω ∈ readyHostSet S m f ℓ r j then
            ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω))
          else 0)
        + (∑ j ∈ Finset.range J,
          if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ
                * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω))
          else 0)
        + (∑ j ∈ Finset.range J,
          if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
              ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω))
          else 0)) ∂P
      ≤ ∫⁻ ω, fireCapSumSG m f ℓ C_cap M r wM wD S G J (D ω) ∂P := by
  have hm := hD.aemeasurable
  have hmH : ∀ j : ℕ, Measurable fun d : Draw H R =>
      if d ∈ readyHostSet S m f ℓ r j then
        ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j d)
      else 0 := fun j =>
    Measurable.ite (measurableSet_readyHostSet hSm m f ℓ r j)
      (measurable_const.mul ((hostCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable.comp
        (measurable_bufHostAt hGm m f ℓ r j))) measurable_const
  have hmL : ∀ j : ℕ, Measurable fun d : Draw H R =>
      if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
        ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
      else 0 := fun j =>
    Measurable.ite ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
        (measurableSet_readyLinkSet hSm m f ℓ r j))
      (measurable_const.mul
          ((linkSlowCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable.comp
        (measurable_bufLinkAt hGm m f ℓ r j))) measurable_const
  have hmJ : ∀ j : ℕ, Measurable fun d : Draw H R =>
      if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          ∩ readyLinkSet S m f ℓ r j then
        ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
      else 0 := fun j =>
    Measurable.ite (((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
        (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ))).inter
        (measurableSet_readyLinkSet hSm m f ℓ r j))
      (measurable_const.mul ((jitterCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable.comp
        (measurable_bufLinkAt hGm m f ℓ r j))) measurable_const
  have hS1m : AEMeasurable (fun ω => ∑ j ∈ Finset.range J,
      if D ω ∈ readyHostSet S m f ℓ r j then
        ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω))
      else 0) P := Finset.aemeasurable_fun_sum _ fun j _ => (hmH j).comp_aemeasurable hm
  have hS2m : AEMeasurable (fun ω => ∑ j ∈ Finset.range J,
      if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
        ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω))
      else 0) P := Finset.aemeasurable_fun_sum _ fun j _ => (hmL j).comp_aemeasurable hm
  have hS12m : AEMeasurable (fun ω =>
      (∑ j ∈ Finset.range J, if D ω ∈ readyHostSet S m f ℓ r j then
          ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω))
        else 0)
        + (∑ j ∈ Finset.range J,
          if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ
                * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω))
          else 0)) P := hS1m.add hS2m
  have hL1 : ∫⁻ ω, ∑ j ∈ Finset.range J,
        (if D ω ∈ readyHostSet S m f ℓ r j then
          ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω))
        else 0) ∂P
      = ∑ j ∈ Finset.range J, ∫⁻ ω,
          (if D ω ∈ readyHostSet S m f ℓ r j then
            ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω))
          else 0) ∂P :=
    lintegral_finsetSum' _ fun j _ => (hmH j).comp_aemeasurable hm
  have hL2 : ∫⁻ ω, ∑ j ∈ Finset.range J,
        (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω))
        else 0) ∂P
      = ∑ j ∈ Finset.range J, ∫⁻ ω,
          (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ
                * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω))
          else 0) ∂P :=
    lintegral_finsetSum' _ fun j _ => (hmL j).comp_aemeasurable hm
  have hL3 : ∫⁻ ω, ∑ j ∈ Finset.range J,
        (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω))
        else 0) ∂P
      = ∑ j ∈ Finset.range J, ∫⁻ ω,
          (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
              ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω))
          else 0) ∂P :=
    lintegral_finsetSum' _ fun j _ => (hmJ j).comp_aemeasurable hm
  have hRF : ∫⁻ ω, fireCapSumSG m f ℓ C_cap M r wM wD S G J (D ω) ∂P
      = ∑ j ∈ Finset.range J, ∫⁻ ω,
          min (ENNReal.ofReal C_cap) (fireWindowCostSG m f ℓ M r wM wD S G (D ω) j) ∂P := by
    unfold fireCapSumSG
    exact lintegral_finsetSum' _ fun j _ =>
      (measurable_const.min
          (measurable_fireWindowCostSG m f ℓ M r wM wD hSm hGm j)).comp_aemeasurable hm
  rw [lintegral_add_left' hS12m, lintegral_add_left' hS1m, hL1, hL2, hL3, hRF,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcell := cell_spliced_all_lower (C_cap := C_cap) hex hD σ lookahead hu0 hu1 hwM hwD hM hr
    hℓ hℓ_rtt j hframes hSm hGm hNm hN0 hNok
  have hrew : ∀ (E : Set (Draw H R)) (hEm : MeasurableSet E) (g : Draw H R → ℝ≥0∞),
      ∫⁻ ω, (if D ω ∈ E then g (D ω) else 0) ∂P = ∫⁻ ω in D ⁻¹' E, g (D ω) ∂P := fun E hEm g => by
    rw [← lintegral_indicator₀ (hm.nullMeasurable hEm)]
    exact lintegral_congr fun ω => by by_cases hc : D ω ∈ E <;> simp [hc]
  have h1 : ∫⁻ ω, (if D ω ∈ readyHostSet S m f ℓ r j then
        ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω))
        else 0) ∂P
      = ∫⁻ ω in D ⁻¹' readyHostSet S m f ℓ r j,
        ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω)) ∂P :=
    hrew (readyHostSet S m f ℓ r j) (measurableSet_readyHostSet hSm m f ℓ r j)
      (fun d => ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j d))
  have h2 : ∫⁻ ω, (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
        ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω))
        else 0) ∂P
      = ∫⁻ ω in D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j),
        ENNReal.ofReal ℓ
            * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) ∂P :=
    (lintegral_congr fun ω => by
      by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ)
          * ℓ) ∩ readyLinkSet S m f ℓ r j <;> simp [hc]).trans
      (hrew (hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j)
        ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
          (measurableSet_readyLinkSet hSm m f ℓ r j))
        (fun d => ENNReal.ofReal ℓ
            * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)))
  have h3 : ∫⁻ ω, (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          ∩ readyLinkSet S m f ℓ r j then
        ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω))
        else 0) ∂P
      = ∫⁻ ω in D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          ∩ readyLinkSet S m f ℓ r j),
        ENNReal.ofReal ℓ
            * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) ∂P :=
    (lintegral_congr fun ω => by
      by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          ∩ readyLinkSet S m f ℓ r j <;> simp [hc]).trans
      (hrew (hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          ∩ readyLinkSet S m f ℓ r j)
        (((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
          (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ))).inter
          (measurableSet_readyLinkSet hSm m f ℓ r j))
        (fun d => ENNReal.ofReal ℓ
            * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)))
  exact (add_le_add (add_le_add h1.le h2.le) h3.le).trans hcell

/-- Shared deterministic schedule limits (covering disturbance windows, causal 1-RTT blind-loss
horizon margins, local xrun block counts, and grid discretization error simultaneously). -/
theorem cpl_grid_schedule_limits {ℓ ρ_lo B_sz t0 Rtt_max Rtt_r totRtt_r Δ₀ rate_hi C_lvl : ℝ}
    (hℓ : 0 < ℓ) (hρlo : 0 < ρ_lo) (hBpos : 0 < B_sz)
    (J₀ padJ M_eff : ℕ) (hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ)
    (ht0_nn : 0 ≤ t0) (hRtt_pos : 0 < Rtt_max) (hΔ₀ : 0 < Δ₀)
    (hRtt_r : 0 ≤ Rtt_r) (htotRtt_r : 0 ≤ totRtt_r) :
    let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
    let J : ℕ → ℕ := fun n => J₁ n + padJ
    let T : ℕ → ℝ := fun n => ((J n + M_eff : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
    let nBlk : ℕ → ℕ := fun n => ⌊(T n - t0) * ρ_lo / B_sz⌋₊
    let B_ceil : ℕ → ℕ := fun n => ⌈(J n : ℝ) * ℓ + Rtt_r + totRtt_r + 2 * Δ₀ + t0⌉₊
    let K_ub : ℕ → ℝ := fun n => 1 + rate_hi * ((J n : ℝ) * ℓ + Rtt_max + t0)
    Tendsto T atTop atTop
      ∧ Tendsto (fun n => (J n : ℝ)) atTop atTop
      ∧ Tendsto (fun n => (J n : ℝ) * ℓ / T n) atTop (𝓝 1)
      ∧ Tendsto (fun n => ((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n) atTop (𝓝 1)
      ∧ Tendsto (fun n => (nBlk n : ℝ) / T n) atTop (𝓝 (ρ_lo / B_sz))
      ∧ Tendsto (fun n => (B_ceil n : ℝ) / T n) atTop (𝓝 1)
      ∧ Tendsto (fun n => ENNReal.ofReal (6 * K_ub n * ℓ * C_lvl / T n)) atTop
          (𝓝 (ENNReal.ofReal (6 * rate_hi * ℓ * C_lvl))) := by
  intro J₁ J T nBlk B_ceil K_ub
  have hT_gt_t0 : ∀ n, t0 + 1 < T n := fun n => by
    have hJ0_le : (J₀ : ℝ) * ℓ ≤ ((J n + M_eff : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show J₀ ≤ J n + M_eff by dsimp only [J, J₁]; omega)) hℓ.le
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by linarith [hT_gt_t0 n]
  have hJ_tendsto : Tendsto (fun n : ℕ => (J n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast (show n ≤ J n by dsimp only [J, J₁]; omega))
      tendsto_natCast_atTop_atTop
  have hT_tendsto : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ)
    have h1 : (n : ℝ) ≤ ((J n + M_eff : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ J n + M_eff by dsimp only [J, J₁]; omega)
    dsimp only [T]; nlinarith [hRtt_pos, hΔ₀]
  have hJ_ratio : Tendsto (fun n : ℕ => (J n : ℝ) * ℓ / T n) atTop (𝓝 1) := by
    have hrew : ∀ n, (J n : ℝ) * ℓ / T n = 1 - ((M_eff : ℝ) * ℓ + Rtt_max + Δ₀ + 1) / T n :=
      fun n => by
      have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      have hTn_eq : T n = (J n : ℝ) * ℓ + ((M_eff : ℝ) * ℓ + Rtt_max + Δ₀ + 1) := by
        dsimp only [T]; rw [Nat.cast_add]; ring
      rw [hTn_eq] at hTn_ne ⊢; field_simp [hTn_ne]; ring
    simp_rw [hrew]
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hT_tendsto)
  have hlim_ratio : Tendsto (fun n : ℕ => ((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n) atTop (𝓝 1) := by
    have hrew : ∀ n, ((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n
        = (J n : ℝ) * ℓ / T n - ((J₀ + padJ : ℕ) : ℝ) * ℓ / T n := fun n => by
      have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      have hsub : J₁ n - J₀ = n + 1 := by dsimp only [J₁]; omega
      have hJeq : J n = (n + 1) + (J₀ + padJ) := by dsimp only [J, J₁]; omega
      rw [hsub, hJeq]; push_cast; field_simp [hTn_ne]; ring
    simp_rw [hrew]
    simpa only [sub_zero] using hJ_ratio.sub (tendsto_const_nhds.div_atTop hT_tendsto)
  have hlim_blk : Tendsto (fun n : ℕ => (nBlk n : ℝ) / T n) atTop (𝓝 (ρ_lo / B_sz)) := by
    have hlo : ∀ n, ((T n - t0) * ρ_lo / B_sz - 1) / T n ≤ (nBlk n : ℝ) / T n := fun n =>
      div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one ((T n - t0) * ρ_lo / B_sz)])
        (zero_lt_one.trans (hT_pos n)).le
    have hhi : ∀ n, (nBlk n : ℝ) / T n ≤ ((T n - t0) * ρ_lo / B_sz) / T n := fun n =>
      div_le_div_of_nonneg_right
        (Nat.floor_le (div_nonneg (mul_nonneg (by linarith [hT_gt_t0 n]) hρlo.le) hBpos.le))
        (zero_lt_one.trans (hT_pos n)).le
    have hlim_hi : Tendsto (fun n : ℕ => ((T n - t0) * ρ_lo / B_sz) / T n)
        atTop (𝓝 (ρ_lo / B_sz)) := by
      have hrew : ∀ n, ((T n - t0) * ρ_lo / B_sz) / T n
          = ρ_lo / B_sz - (t0 * ρ_lo / B_sz) / T n := fun n => by
        have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
        field_simp [hTn_ne, hBpos.ne']
      simp_rw [hrew]
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hT_tendsto)
    have hlim_lo : Tendsto (fun n : ℕ => ((T n - t0) * ρ_lo / B_sz - 1) / T n)
        atTop (𝓝 (ρ_lo / B_sz)) := by
      simp_rw [sub_div]
      simpa only [sub_zero] using hlim_hi.sub (tendsto_const_nhds.div_atTop hT_tendsto)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi hlo hhi
  have hlim_Bceil : Tendsto (fun n : ℕ => (B_ceil n : ℝ) / T n) atTop (𝓝 1) := by
    let c₀ : ℝ := Rtt_r + totRtt_r + 2 * Δ₀ + t0
    have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀]; linarith
    have harg : ∀ n, (J n : ℝ) * ℓ + c₀ = (J n : ℝ) * ℓ + Rtt_r + totRtt_r + 2 * Δ₀ + t0 :=
      fun n => by dsimp only [c₀]; ring
    have hlo : ∀ n, ((J n : ℝ) * ℓ + c₀) / T n ≤ (B_ceil n : ℝ) / T n := fun n =>
      div_le_div_of_nonneg_right (by rw [harg n]; exact Nat.le_ceil _)
        (zero_lt_one.trans (hT_pos n)).le
    have hhi : ∀ n, (B_ceil n : ℝ) / T n ≤ ((J n : ℝ) * ℓ + c₀ + 1) / T n := fun n => by
      have hceil : (B_ceil n : ℝ) ≤ (J n : ℝ) * ℓ + c₀ + 1 := by
        dsimp only [B_ceil]
        rw [harg n]
        have hnn : 0 ≤ (J n : ℝ) * ℓ + Rtt_r + totRtt_r + 2 * Δ₀ + t0 := by
          rw [← harg n]; exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hℓ.le) hc₀_nn
        exact (Nat.ceil_lt_add_one hnn).le
      exact div_le_div_of_nonneg_right hceil (zero_lt_one.trans (hT_pos n)).le
    have hlim_lo : Tendsto (fun n => ((J n : ℝ) * ℓ + c₀) / T n) atTop (𝓝 1) := by
      simp_rw [add_div]
      simpa only [add_zero] using hJ_ratio.add (tendsto_const_nhds.div_atTop hT_tendsto)
    have hlim_hi : Tendsto (fun n => ((J n : ℝ) * ℓ + c₀ + 1) / T n) atTop (𝓝 1) := by
      have hrew : (fun n : ℕ => ((J n : ℝ) * ℓ + c₀ + 1) / T n)
          = fun n => ((J n : ℝ) * ℓ + c₀) / T n + 1 / T n := funext fun n => add_div _ _ _
      rw [hrew]
      simpa only [add_zero] using hlim_lo.add (tendsto_const_nhds.div_atTop hT_tendsto)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi hlo hhi
  have hlim_K : Tendsto (fun n : ℕ => ENNReal.ofReal (6 * K_ub n * ℓ * C_lvl / T n)) atTop
      (𝓝 (ENNReal.ofReal (6 * rate_hi * ℓ * C_lvl))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hrew : ∀ n, 6 * K_ub n * ℓ * C_lvl / T n
        = (6 * rate_hi * ℓ * C_lvl) * ((J n : ℝ) * ℓ / T n)
          + (6 * (1 + rate_hi * (Rtt_max + t0)) * ℓ * C_lvl) / T n := fun n => by
      have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      dsimp only [K_ub]; field_simp [hTn_ne]; ring
    simp_rw [hrew]
    simpa only [mul_one, add_zero] using
      (tendsto_const_nhds.mul hJ_ratio).add (tendsto_const_nhds.div_atTop hT_tendsto)
  exact ⟨hT_tendsto, hJ_tendsto, hJ_ratio, hlim_ratio, hlim_blk, hlim_Bceil, hlim_K⟩

/-- Shared grid-refinement limit `(ℓ n, M n, C n) → (0, ∞, ∞)` lifting any per-grid bound with
additive `6 * rate_hi * ℓ * C_lvl` error to the continuous `tiltedRemoteLevelFloor` bound. -/
theorem cpl_remote_grid_limit [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl wM_loc_eff : ℝ}
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    {p : CoupledParam R} (hlam : AdmissibleDual c p.lam)
    (hwD : ∀ r, 0 ≤ p.wDist r) {scale extra rhs : ℝ≥0∞}
    (hgrid : ∀ {ℓ C_cap : ℝ} {M : ℕ}, 0 < ℓ → 0 ≤ C_cap → 1 ≤ M →
      (∀ r : Fin R, m.host r ≠ m.sender → ℓ ≤ f.roundTrip m.sender (m.host r)) →
      extra + scale * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if m.host r = m.sender then ENNReal.ofReal wM_loc_eff * rxXrunRateLower m f r
        else tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
          u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)
        ≤ rhs + ENNReal.ofReal (6 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl)) :
    extra + scale * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then ENNReal.ofReal wM_loc_eff * rxXrunRateLower m f r
      else tiltedRemoteLevelFloor m f (tiltedWeights c (p.lam r))
        (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
        u C_lvl p.αBlind (p.wBlind r) p.kBlind r)
      ≤ rhs := by
  set minRtt : ℝ :=
    Finset.univ.inf' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (fun r => f.roundTrip m.sender (m.host r))
  have hminRtt_pos : 0 < minRtt := by
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf'
      (⟨⟨0, hR⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin R)).Nonempty)
      (fun r => f.roundTrip m.sender (m.host r))
    change minRtt = f.roundTrip m.sender (m.host r) at hr
    rw [hr]; exact f.roundTrip_pos _ _
  have hminRtt_le : ∀ r : Fin R, minRtt ≤ f.roundTrip m.sender (m.host r) := fun r =>
    Finset.inf'_le (fun r' => f.roundTrip m.sender (m.host r')) (Finset.mem_univ r)
  let ℓ : ℕ → ℝ := fun n => minRtt / ((n : ℝ) + 1)
  let M : ℕ → ℕ := fun n => (n + 1) * (n + 1) + 1
  let C : ℕ → ℝ := fun n => (n : ℝ)
  have hℓ_pos : ∀ n, 0 < ℓ n := fun n => div_pos hminRtt_pos (by positivity)
  have hℓ_lim : Tendsto ℓ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat minRtt |>.comp (tendsto_add_atTop_nat 1)).congr
      fun n => by simp only [Function.comp_apply, ℓ, Nat.cast_add, Nat.cast_one]
  have hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop := by
    have hrew : ∀ n : ℕ, ((M n - 1 : ℕ) : ℝ) * ℓ n = ((n : ℝ) + 1) * minRtt := fun n => by
      have h1 : M n - 1 = (n + 1) * (n + 1) := by dsimp only [M]; omega
      rw [h1]; dsimp only [ℓ]; push_cast
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    simp_rw [hrew]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hminRtt_pos
  have hC_lim : Tendsto C atTop atTop := tendsto_natCast_atTop_atTop
  have hper_r : ∀ r : Fin R,
      (if m.host r = m.sender then ENNReal.ofReal wM_loc_eff * rxXrunRateLower m f r
       else tiltedRemoteLevelFloor m f (tiltedWeights c (p.lam r))
         (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
         u C_lvl p.αBlind (p.wBlind r) p.kBlind r)
      ≤ liminf (fun n =>
        if m.host r = m.sender then ENNReal.ofReal wM_loc_eff * rxXrunRateLower m f r
        else tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
          u (C n) C_lvl (ℓ n) p.αBlind (p.wBlind r) (M n) p.kBlind r) atTop := fun r => by
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr, Filter.liminf_const]; exact le_rfl
    · simp_rw [ite_eq_right hr]
      exact liminf_tiltedRemoteLevelFloorDisc_ge m f (tiltedWeights c (p.lam r))
        (tiltedTarget c m.targetLatency (p.lam r)) (hwD r) c.discontinuities.coe_nonneg
        hu0 hu1 hC (tiltedWeights_pos hpos hlam r) (fun n => (hℓ_pos n).le) hℓ_lim hRM_lim
        hC_lim p.kBlind r
  have hconst_mul : ∀ (a : ℝ≥0∞) (u : ℕ → ℝ≥0∞), a * liminf u atTop ≤ liminf (fun n =>
      a * u n) atTop :=
    fun a u => by
      rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
      exact iSup_mono fun n => le_iInf fun k => le_iInf fun hk => mul_le_mul_right (iInf₂_le k hk) a
  have hsum_liminf : ∀ (S : Finset (Fin R)) (g : Fin R → ℕ → ℝ≥0∞),
      (∑ r ∈ S, liminf (g r) atTop) ≤ liminf (fun n => ∑ r ∈ S, g r n) atTop := by
    classical
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | @insert r S hr ih =>
      simp_rw [Finset.sum_insert hr]
      exact (add_le_add le_rfl ih).trans (cpl_add_liminf_le _ _)
  have herr_lim : Tendsto (fun n => rhs + ENNReal.ofReal (6 * m.rate * Real.exp m.clockTolerance
        * ℓ n * C_lvl)) atTop (𝓝 rhs) := by
    have h0 : Tendsto (fun n =>
        ENNReal.ofReal (6 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have := (tendsto_const_nhds (x := 6 * m.rate
          * Real.exp m.clockTolerance).mul hℓ_lim).mul_const C_lvl
      simpa using this
    simpa only [add_zero] using tendsto_const_nhds.add h0
  calc extra + scale * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _)
      ≤ liminf (fun _ : ℕ => extra) atTop
          + scale * ((R : ℝ≥0∞)⁻¹ * liminf (fun n => ∑ r : Fin R, _) atTop) := by
        rw [Filter.liminf_const]
        exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right
          ((Finset.sum_le_sum fun r _ => hper_r r).trans (hsum_liminf Finset.univ _)) _) _)
    _ ≤ liminf (fun n => extra + scale * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _)) atTop := by
        refine (add_le_add le_rfl ((mul_le_mul_right (hconst_mul _ _) _).trans
          (hconst_mul _ _))).trans (cpl_add_liminf_le _ _)
    _ ≤ liminf (fun n => rhs + ENNReal.ofReal (6 * m.rate * Real.exp m.clockTolerance
          * ℓ n * C_lvl)) atTop := by
        refine Filter.liminf_le_liminf (Eventually.of_forall fun n => hgrid (hℓ_pos n)
          (Nat.cast_nonneg n) (by dsimp only [M]; omega) fun r _ =>
          (div_le_self hminRtt_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
              (hminRtt_le r))
          (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
          (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
    _ = rhs := herr_lim.liminf_eq

theorem cpl_rx_sum_fin (m : Told H R) (f : Member m) (wM_loc : ℝ) (r : Fin R) :
    ENNReal.ofReal wM_loc * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
      rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ)
          / m.rate)) ≠ ⊤ := by
  have hprob1 : ∀ j : ℕ, rxSampleMissProb m f r
      (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) ≤ 1 := fun j => by
    have _ := f.deviceJitterLaw_prob (some (m.device r))
    have _ := f.hostPauseLength_prob (m.host r)
    have _ : IsProbabilityMeasure (GenerativeWorld.cellsLaw
        (Real.toNNReal (f.hostPauseRate (m.host r))) (f.hostPauseLength (m.host r))) := by
      unfold GenerativeWorld.cellsLaw; infer_instance
    calc _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(f.deviceJitterLaw (some (m.device r))) :=
      lintegral_mono fun _ => prob_le_one
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top (m.devBlockSize (some (m.device r))))
      ((Finset.sum_le_sum fun j _ => hprob1 j).trans_eq (by simp)))

theorem cpl_tiltedRemote_fin [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c_r : Weights) (target_r : ℝ) {wM wD u C_cap C_lvl ℓ α_b w_b : ℝ}
    (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hC : 0 ≤ C_lvl) (hℓ : 0 ≤ ℓ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (M k₀ : ℕ) (r : Fin R) :
    tiltedRemoteLevelFloorDisc m f c_r target_r wM wD u C_cap C_lvl ℓ α_b w_b M k₀ r ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (tiltedRemoteLevelFloorDisc_le_cap m f c_r target_r hwM hwD hC hℓ hu0 hu1 M k₀ r)

theorem cpl_gaugeShift_zero [DecidableEq H] {m : Told H R} {f : Member m}
    {d : Draw H R} (hs : d.Shaped f) :
    d.gaugeShift m f (extendDelta m (fun _ => 0)) = d := by
  have hzero : extendDelta m (fun _ : NonSender m => (0 : ℝ)) = fun _ => 0 :=
    funext fun h => extendDelta_zero m h
  rw [hzero]
  have hjc := hs.jitterCount_zero
  have hlp := hs.linkPaused_zero
  have hout := hs.outage_zero
  have hhp := hs.hostPaused_zero
  have htx := hs.txJitterCount_zero
  have hrx := hs.rxJitterCount_zero
  have hms := hs.mediumStorm_zero
  have hsl := hs.stormLoss_zero
  have hcs := hs.channelStorm_zero
  unfold Draw.gaugeShift Draw.shiftBy Draw.shiftIndep Draw.shiftJitterLevels
  cases d
  dsimp only at hjc hlp hout hhp htx hrx hms hsl hcs
  simp only [neg_zero, sub_self, zero_div, add_zero, Draw.offsetShift_zero,
    hjc, hlp, hout, hhp, htx, hrx, hms, hsl, hcs, Int.floor_zero, sub_zero]

theorem cpl_zero_mem_shiftBox [DecidableEq H] (m : Told H R) (f : Member m) :
    (fun _ : NonSender m => (0 : ℝ)) ∈ shiftBox m f := fun h => by
  simp [f.roundTrip_pos m.sender h.1]

/-- Reusable blind-loss integral hypothesis (satisfied by `Compared` via
`lintegral_lowBufTimeSG_le`, and trivially by `CodedCompared` when `p.wBlind = 0`). -/
def CplBlindBound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] (m : Told H R) (f : Member m) (hR : 0 < R)
    (P : Measure Ω) (D : Ω → Draw H R) (u : ℝ) (p : CoupledParam R)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ) : Prop :=
  ∀ (r : Fin R), m.host r ≠ m.sender → ∀ (ℓ T : ℝ) (J : ℕ),
    0 < ℓ → allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J : ℝ) * ℓ →
    (J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
      + 2 * f.totalRoundTrip m.sender (m.host r)
      + 4 * (Real.exp m.clockTolerance / m.rate) < T →
    let s := m.sender; let h := m.host r
    let p_l := f.lossProbability s h
    let ρ_lo := m.rate * Real.exp (-m.clockTolerance)
    let A := p_l ^ p.kBlind * (1 + (p.kBlind : ℝ) * (1 - p_l))
    let t0 := allStartMax m f hR; let Δ₀ := Real.exp m.clockTolerance / m.rate
    let B_ceil : ℕ := ⌈(J : ℝ) * ℓ + f.roundTrip s h + f.totalRoundTrip s h + 2 * Δ₀ + t0⌉₊
    let K_r : Draw H R → ℕ := fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip s h)
    ∫⁻ ω, ENNReal.ofReal (p.wBlind r * blindEffCoeff m u p.αBlind
            (minCycleRtt m f (D ω) s h) * ρ_lo * A)
          * lowBufTimeSG m f u p.αBlind S G r K_r (D ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (p.wBlind r)
            * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) (D ω))
                (ENNReal.ofReal (blindMissedCap m T t0)) ∂P
        + ENNReal.ofReal (B_ceil : ℝ) * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
        + ∫⁻ ω, ENNReal.ofReal (p.wBlind r) * blindSlackSG m f ℓ S G r J T t0 (D ω) ∂P

theorem cplBlindBound_of_compared [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, τ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u
        ∧ τ.WithinBudget (drawWorld m f hex d hd) lookahead m.messages m.frames
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h' : H, |d.offset h'| ≤ f.offsetRange))
    (hu0 : 0 ≤ u) (hu1 : u < 1) {p : CoupledParam R}
    (hα1 : p.αBlind < 1) (hwb0 : ∀ r, 0 ≤ p.wBlind r) :
    CplBlindBound m f hR P D u p S G := by
  intro r hr ℓ T J hℓ hJ_lo hJT
  have h1 := lintegral_lowBufTimeSG_le hD hex hR hτ hSm hGm hNm hN0 hNok hr hu0 hu1 hα1 hℓ
    (w_b := fun _ => p.wBlind r) measurable_const (fun _ => hwb0 r) (k₀ := p.kBlind) hJ_lo hJT
  dsimp only at h1 ⊢
  rwa [lintegral_blindBudget_eq hD hr] at h1

theorem cplBlindBound_of_zero [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] (m : Told H R) (f : Member m) (hR : 0 < R)
    (P : Measure Ω) (D : Ω → Draw H R) (u : ℝ) {p : CoupledParam R} (hp0 : p.wBlind = 0)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ) :
    CplBlindBound m f hR P D u p S G := by
  intro r _ ℓ T J _ _ _
  have hr0 : p.wBlind r = 0 := congrFun hp0 r
  simp [hr0]

/-- Monotonicity of `outSampleFromM` in time threshold on regular draws. -/
theorem outSampleFromM_mono {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (r : Fin R) {t₁ t₂ : Time} (h12 : t₁ ≤ t₂) :
    outSampleFromM m f d r t₁ ≤ outSampleFromM m f d r t₂ := by
  by_contra hgt
  have hlt := outAt_lt_of_lt_outSampleFromM hd r t₁ (not_le.mp hgt)
  have hge := le_outAt_outSampleFromM hd r t₂
  linarith

theorem cpl_abs_captureAt_zero_le {m : Told H R} {f : Member m} (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f) (hoff : |d.offset m.sender| ≤ f.offsetRange) :
    |d.captureAt f 0| ≤ allStartMax m f hR := by
  have h0 : d.captureAt f 0 = d.timeOf f m.sender f.captureStart := by
    unfold Draw.captureAt; rw [Nat.cast_zero, zero_div, hd.deviceTime_zero]
  have h1 : |d.captureAt f 0| ≤ Real.exp m.clockTolerance * (|f.captureStart| + f.offsetRange) := by
    rw [h0]; exact hd.abs_timeOf_le hoff _
  have h2 : Real.exp m.clockTolerance * (|f.captureStart| + f.offsetRange) ≤ capBlock0Max m f := by
    unfold capBlock0Max
    have hnn : 0 ≤ Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
    linarith
  exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem cpl_outSample_le_Kub [Fintype H] {m : Told H R} {f : Member m} (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f) (r : Fin R) {J : ℕ} {ℓ : ℝ}
    (hout0_abs : |d.outAt f r 0| ≤ allStartMax m f hR)
    (hJ_lo : allStartMax m f hR < (J : ℝ) * ℓ) :
    ((outSampleFromM m f d r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)) : ℕ) : ℝ)
      ≤ 1 + m.rate * Real.exp m.clockTolerance
        * ((J : ℝ) * ℓ + maxHostRtt m f + allStartMax m f hR) := by
  set t0 := allStartMax m f hR
  set Rtt := f.roundTrip m.sender (m.host r)
  set K := outSampleFromM m f d r ((J : ℝ) * ℓ + Rtt)
  have hout0_lt : d.outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
    linarith [le_abs_self (d.outAt f r 0), f.roundTrip_pos m.sender (m.host r)]
  have hb := outSampleFromM_bounds hd r hout0_lt
  have htele : d.outAt f r (K - 1) - d.outAt f r 0
      = ∑ k ∈ Finset.range (K - 1), (d.outAt f r (k + 1) - d.outAt f r k) :=
    (Finset.sum_range_sub (d.outAt f r) (K - 1)).symm
  have hlo : ((K - 1 : ℕ) : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)
      ≤ d.outAt f r (K - 1) - d.outAt f r 0 := by
    rw [htele]
    calc _ = ∑ _ ∈ Finset.range (K - 1), (Real.exp (-m.clockTolerance) / m.rate) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => (hd.outAt_succ_sub_bounds r k).1
  rw [Nat.cast_sub hb.1, Nat.cast_one] at hlo
  have hlt : ((K : ℝ) - 1) * (Real.exp (-m.clockTolerance) / m.rate)
      < (J : ℝ) * ℓ + Rtt - d.outAt f r 0 := by linarith [hb.2.1]
  have hmul := mul_lt_mul_of_pos_left hlt (mul_pos m.rate_pos (Real.exp_pos m.clockTolerance))
  have hinv : m.rate * Real.exp m.clockTolerance * (Real.exp (-m.clockTolerance) / m.rate) = 1 := by
    have h1 : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [m.rate_pos.ne']; linarith
  have hrew : m.rate * Real.exp m.clockTolerance
        * (((K : ℝ) - 1) * (Real.exp (-m.clockTolerance) / m.rate)) = (K : ℝ) - 1 := by
    calc _ = ((K : ℝ) - 1) * (m.rate * Real.exp m.clockTolerance
          * (Real.exp (-m.clockTolerance) / m.rate)) := by ring
      _ = (K : ℝ) - 1 := by rw [hinv, mul_one]
  rw [hrew] at hmul
  have hRle : Rtt ≤ maxHostRtt m f := le_maxHostRtt m f (m.host r)
  have hneg : -d.outAt f r 0 ≤ t0 := by linarith [neg_le_abs (d.outAt f r 0)]
  have hrpos : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  nlinarith

/-- Pointwise frame-level coupling bound for Branch 3 (full-space, `R_b = 0`): bounds the
speaker-averaged remote tilted `bufLevelSumSGTarget` by capped frame-sync + capped/excess
frame-level + capped bridge/unplayed missed-sample terms + dual/bridge rate error + `O(1)`
measurable startup remainder. -/
private theorem coupled_branch3_frame_bound [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    (hint : ∀ i j t, ∃ k : ℤ, d.jitterCount i j t = (k : ℝ))
    (htxint : ∀ i t, ∃ k : ℤ, d.txJitterCount i t = (k : ℝ))
    (hrxint : ∀ j t, ∃ k : ℤ, d.rxJitterCount j t = (k : ℝ))
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u C_lvl ℓ T : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hplays : ∀ r k, σ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
    (hstep : σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    (hoff : ∀ h : H, |d.offset h| ≤ f.offsetRange)
    {lam : Fin R → ℝ} (hlam : AdmissibleDual c lam)
    {J M_eff : ℕ}
    (hT_eq : T = ((J + M_eff : ℕ) : ℝ) * ℓ + maxHostRtt m f + Real.exp m.clockTolerance / m.rate
        + 1)
    (hJ_lo : allStartMax m f hR + 2 * maxHostRtt m f + Real.exp m.clockTolerance / m.rate
        < (J : ℝ) * ℓ) :
    let t0 := allStartMax m f hR
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let C_var0 := coupledVarCapAt m c u C_lvl 0 lam
    let C_eff := excessMult m.clockTolerance u * C_lvl
    let K_main := (R : ℝ) * C_eff
    let C_exc := (R : ℝ) * C_var0 * Real.exp (2 * m.clockTolerance) / (1 - u)
    let ded := coupledUnplMissWeight m c u C_lvl lam
    let Q_tilt := (∑ r : Fin R, tiltQuadShift c (lam r)) / (R : ℝ)
    let L_thr := levelThreshold c m.targetLatency (K_main + C_exc) + 2 * Δ₀
    let K_r : Fin R → Draw H R → ℕ := fun r d' =>
      outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
    let Const3 : ℝ≥0∞ :=
      ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) C_lvl u) / (R : ℝ))
        + ∑ r : Fin R, ENNReal.ofReal C_var0 * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d
            + ENNReal.ofReal (L_thr + 4 * maxHostRtt m f
              + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + 2 * t0))
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then 0
         else bufLevelSumSGTarget m f (tiltedWeights c (lam r))
           (tiltedTarget c m.targetLatency (lam r)) C_lvl S G r (K_r r) d)
      ≤ cplFrameCapSyncSG m f c C_var0 S G T d
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (frameCapLvlSG m f c K_main S G r T d
              + frameExcessLvlSG m f c K_main C_exc S G r T d)
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
               * missedSumSG S G r (fun d' => K_r r d' + 1) d)
               (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀))))
        + min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
            (ENNReal.ofReal ((R : ℝ) * C_var0 * (T + t0 + Δ₀)))
        + ENNReal.ofReal ((dualQuadPen c lam + Q_tilt + bridgeRateErr m c C_lvl u) * (T + t0 + Δ₀))
        + Const3 := by
  classical
  dsimp only
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set Rtt_max := maxHostRtt m f
  set C_var0 := coupledVarCapAt m c u C_lvl 0 lam
  set C_eff := excessMult m.clockTolerance u * C_lvl
  set K_main := (R : ℝ) * C_eff
  set C_exc := (R : ℝ) * C_var0 * Real.exp (2 * m.clockTolerance) / (1 - u)
  set ded := coupledUnplMissWeight m c u C_lvl lam
  set Q_tilt := (∑ r : Fin R, tiltQuadShift c (lam r)) / (R : ℝ)
  set L_thr := levelThreshold c m.targetLatency (K_main + C_exc) + 2 * Δ₀
  let K_r : Fin R → Draw H R → ℕ := fun r d' =>
    outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hCvar_nn : 0 ≤ C_var0 := coupledVarCapAt_nonneg m c hu1 hC le_rfl lam
  have hCeff_nn : 0 ≤ C_eff :=
    mul_nonneg (zero_lt_one.trans (one_lt_excessMult m.clockTolerance hu1)).le hC
  have hKmain_nn : 0 ≤ K_main := mul_nonneg hRpos.le hCeff_nn
  have hQt_nn : 0 ≤ Q_tilt :=
    div_nonneg (Finset.sum_nonneg fun r _ => tiltQuadShift_nonneg c _) hRpos.le
  have hcap0_abs : |d.captureAt f 0| ≤ t0 := cpl_abs_captureAt_zero_le hR hd (hoff m.sender)
  have hout0_abs : ∀ r : Fin R, |d.outAt f r 0| ≤ t0 := fun r =>
    (hd.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
      ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
  have hT_gt_t0 : t0 + Δ₀ < T := by
    have hJM : (J : ℝ) * ℓ ≤ ((J + M_eff : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M_eff) hℓ.le
    linarith
  have hT_pos : 0 < T := by linarith
  have hT_cap : |d.captureAt f 0| + Δ₀ < T := by linarith
  have hplays_fun : ∀ r, plays r = playsSG S G d r := fun r => funext (hplays r)
  -- Step 1: Apply `sum_buf_level_le_accrued_target` to each remote speaker `r`.
  let frameTilt : Fin R → ℝ≥0∞ := fun r =>
    ∑' n : ℕ, if d.captureAtM f n < T
        ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
      ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) C_eff
          ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
        * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
    else 0
  have hbuf_r : ∀ r : Fin R, m.host r ≠ m.sender →
      bufLevelSumSGTarget m f (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) C_lvl S G r (K_r r) d
        ≤ frameTilt r
          + min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
              * missedSumSG S G r (fun d' => K_r r d' + 1) d)
            (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
          + ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u * (T + t0 + Δ₀))
          + ENNReal.ofReal (bridgeConstTarget m (tiltedWeights c (lam r))
              (tiltedTarget c m.targetLatency (lam r)) C_lvl u) := by
    intro r hr
    set Rtt := f.roundTrip m.sender (m.host r)
    set K := K_r r d
    have hout0_lt : d.outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
      have := hout0_abs r; linarith [le_abs_self (d.outAt f r 0),
          f.roundTrip_pos m.sender (m.host r)]
    have hK_lt_T : d.outAt f r K < T := by
      have hkb := (outSampleFromM_bounds hd r hout0_lt).2.2.2
      have hJM : (J : ℝ) * ℓ ≤ ((J + M_eff : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M_eff) hℓ.le
      have hRle : Rtt ≤ Rtt_max := le_maxHostRtt m f (m.host r)
      linarith
    have hbr := sum_buf_level_le_accrued_target hex hd σ lookahead hu0 hu1 hC hframes hstep hr
      (tiltedWeights c (lam r)) (tiltedTarget c m.targetLatency (lam r))
      (tiltedWeights_pos hpos hlam r) hK_lt_T.le
    dsimp only at hbr
    rw [bufLevelSumSGTarget_eq_finset hd]
    have hcongr : (∑ k ∈ Finset.range K,
          if d ∈ S r k then
            ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
              * min (levelPenalty (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r))
                  (d.split m.sender (m.host r) * Rtt) (bufAtM m f d r k (G r k d))) C_lvl)
          else 0)
        = ∑ k ∈ Finset.range K,
          if (plays r k).isSome then
            ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
              * min (levelPenalty (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r))
                  (d.split m.sender (m.host r) * Rtt)
                  (bufAtM m f d r k ((plays r k).getD 0))) C_lvl)
          else 0 := Finset.sum_congr rfl fun k _ => by
      rw [hplays r k]; by_cases hS : d ∈ S r k <;> simp [playsSG, hS]
    have hbuf_ub : (∑ k ∈ Finset.range K,
          if (plays r k).isSome then
            ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
              * min (levelPenalty (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r))
                  (d.split m.sender (m.host r) * Rtt)
                  (bufAtM m f d r k ((plays r k).getD 0))) C_lvl)
          else 0) ≤ ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)) := by
      calc _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
          * C_lvl) :=
            Finset.sum_le_sum fun k _ => by
              split_ifs
              · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) ?_)
                have := (hd.outAt_succ_sub_bounds r k).1
                have : 0 < Real.exp (-m.clockTolerance) / m.rate :=
                  div_pos (Real.exp_pos _) m.rate_pos
                linarith
              · exact zero_le
        _ = ENNReal.ofReal ((d.outAt f r K - d.outAt f r 0) * C_lvl) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by
                have := (hd.outAt_succ_sub_bounds r k).1
                have : 0 < Real.exp (-m.clockTolerance) / m.rate :=
                  div_pos (Real.exp_pos _) m.rate_pos
                exact mul_nonneg (by linarith) hC,
              ← Finset.sum_mul, Finset.sum_range_sub (d.outAt f r) K]
        _ ≤ ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := hout0_abs r; nlinarith [neg_le_abs (d.outAt f r 0)]
    have hft_eq : (∑' n : ℕ, if w.source.capture n < T ∧ (w.playTime plays r n).isSome then
          ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) C_eff
            ((w.playTime plays r n).getD 0 - w.source.capture n))
          * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
              = frameTilt r := by
      refine tsum_congr fun n => ?_
      have hcapM : d.captureAtM f n = w.source.capture n := Draw.captureAtM_eq hd n
      have hcapM1 : d.captureAtM f (n + 1) = w.source.capture (n + 1) :=
        Draw.captureAtM_eq hd (n + 1)
      have houtM : d.outAtM f r = (w.speaker r).out := funext fun k => Draw.outAtM_eq hd r k
      have hpt_eq : w.playTime plays r n = Spec.playTime (d.outAtM f r) (playsSG S G d r) n := by
        unfold World.playTime; rw [houtM, hplays_fun r]
      simp only [hcapM, hcapM1, hpt_eq]
    have hms_eq : ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate
          * (missedBefore (plays r) (K + 1) : ℝ))
        = ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
          * missedSumSG S G r (fun d' => K_r r d' + 1) d := by
      rw [ENNReal.ofReal_mul (div_nonneg (mul_nonneg
            (bridgeMissCoeff_nonneg _ hu1) hC) m.rate_pos.le),
        ENNReal.ofReal_natCast, missedSumSG_eq_missedBefore, hplays_fun r]
    have hrate_le : ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u
          * max (T - d.outAt f r 0) 0)
        ≤ ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u * (T + t0 + Δ₀)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (max_le (by linarith [neg_le_abs (d.outAt f r 0), hout0_abs r]) (by linarith))
        (tightBridgeRateErr_nonneg m _ hC))
    rw [hcongr]
    have hbr' : (∑ k ∈ Finset.range K,
          if (plays r k).isSome then
            ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
              * min (levelPenalty (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r))
                  (d.split m.sender (m.host r) * Rtt)
                  (bufAtM m f d r k ((plays r k).getD 0))) C_lvl)
          else 0)
        ≤ (frameTilt r
            + ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u * (T + t0
                + Δ₀))
            + ENNReal.ofReal (bridgeConstTarget m (tiltedWeights c (lam r))
                (tiltedTarget c m.targetLatency (lam r)) C_lvl u))
          + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
              * missedSumSG S G r (fun d' => K_r r d' + 1) d := by
      calc _ ≤ frameTilt r
              + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                  * missedSumSG S G r (fun d' => K_r r d' + 1) d
              + ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u * (T + t0
                  + Δ₀))
              + ENNReal.ofReal (bridgeConstTarget m (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r)) C_lvl u) := by
            rw [← hft_eq,
                ← hms_eq]; exact hbr.trans (add_le_add (add_le_add le_rfl hrate_le) le_rfl)
        _ = _ := by ac_rfl
    exact (cpl_le_add_min_of_le hbr' hbuf_ub).trans_eq (by ac_rfl)
  -- Step 2: Frame-by-frame coupling of `(1/R) ∑_r frameTilt r` via `pointwise_frame_coupled_le_at`
  -- (when all speakers play `n`) and `frameLevelVal_tilted_le_base` +
  -- `speaker_unplayed_duration_frame_le`!
  set F_cap := Nat.find (hd.capture_unbounded T)
  have hF_ge : T ≤ d.captureAt f F_cap := Nat.find_spec (hd.capture_unbounded T)
  have hF_lt : d.captureAt f F_cap < T + Δ₀ := by
    by_cases h0 : F_cap = 0
    · rw [h0] at hF_ge; linarith [le_abs_self (d.captureAt f 0)]
    · have hprev : d.captureAt f (F_cap - 1) < T :=
        not_le.mp (Nat.find_min (hd.capture_unbounded T) (by omega))
      have hst := (hd.captureAt_succ_sub_bounds (F_cap - 1)).2
      rw [Nat.sub_add_cancel (by omega)] at hst; linarith
  have hcap_ge : ∀ n, F_cap ≤ n → T ≤ d.captureAt f n := fun n hn =>
    hF_ge.trans ((hd.deviceTime_strict none _).monotone
      (div_le_div_of_nonneg_right (by exact_mod_cast hn) m.rate_pos.le))
  have hΔcap_nn : ∀ n, 0 ≤ d.captureAt f (n + 1) - d.captureAt f n := fun n => by
    have := (hd.captureAt_succ_sub_bounds n).1
    have : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
    linarith
  have hdur_le : ∑ n ∈ Finset.range F_cap, (d.captureAt f (n + 1) - d.captureAt f n)
      ≤ T + t0 + Δ₀ := by
    rw [Finset.sum_range_sub (d.captureAt f) F_cap]; linarith [neg_le_abs (d.captureAt f 0)]
  have hRinv_eq : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
  have hframe_step : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameTilt r
      ≤ cplFrameCapSyncSG m f c C_var0 S G T d
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameCapLvlSG m f c K_main S G r T d
        + ∑ r : Fin R, ENNReal.ofReal (C_var0 * ∑ n ∈ Finset.range F_cap,
            (unplayedAt (playsSG S G d r) n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n))
        + ENNReal.ofReal ((dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) * (T + t0
            + Δ₀)) := by
    have hft_fin : ∀ r : Fin R, frameTilt r = ∑ n ∈ Finset.range F_cap,
        if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
          ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
              (tiltedTarget c m.targetLatency (lam r)) C_eff
              ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
            * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0 := fun r =>
      tsum_eq_sum fun n hn => by
        rw [ite_eq_right]; intro h; rw [Draw.captureAtM_eq hd] at h
        exact not_lt.mpr (hcap_ge n (not_lt.mp (by simpa [Finset.mem_range] using hn))) h.1
    have hfc_fin : ∀ r : Fin R, frameCapLvlSG m f c K_main S G r T d = ∑ n ∈ Finset.range F_cap,
        if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
          ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
              ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
            * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0 := fun r =>
      tsum_eq_sum fun n hn => by
        rw [ite_eq_right]; intro h; rw [Draw.captureAtM_eq hd] at h
        exact not_lt.mpr (hcap_ge n (not_lt.mp (by simpa [Finset.mem_range] using hn))) h.1
    have hsync_fin : cplFrameCapSyncSG m f c C_var0 S G T d = ∑ n ∈ Finset.range F_cap,
        if d.captureAtM f n < T
            ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
          min (ENNReal.ofReal C_var0)
            (ENNReal.ofReal ((c.sync : ℝ) * varFin fun r : Fin R =>
              (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
            * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0 :=
      tsum_eq_sum fun n hn => by
        rw [ite_eq_right]; intro h; rw [Draw.captureAtM_eq hd] at h
        exact not_lt.mpr (hcap_ge n (not_lt.mp (by simpa [Finset.mem_range] using hn))) h.1
    have hper_n : ∀ n ∈ Finset.range F_cap,
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
            ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
                (tiltedTarget c m.targetLatency (lam r)) C_eff
                ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
              * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0)
        ≤ (if d.captureAtM f n < T
              ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
            min (ENNReal.ofReal C_var0)
              (ENNReal.ofReal ((c.sync : ℝ) * varFin fun r : Fin R =>
                (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
              * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if d.captureAtM f n < T
                  ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
                ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
                    ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
                  * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0)
          + (∑ r : Fin R, ENNReal.ofReal (C_var0 * ((unplayedAt (playsSG S G d r) n : ℝ)
              * (d.captureAt f (n + 1) - d.captureAt f n))))
          + ENNReal.ofReal ((dualQuadPen c lam + Q_tilt + coupledNegErr m c lam)
              * (d.captureAt f (n + 1) - d.captureAt f n)) := by
      intro n hn
      have hcapM : d.captureAtM f n = d.captureAt f n := Draw.captureAtM_eq hd n
      have hcapM1 : d.captureAtM f (n + 1) = d.captureAt f (n + 1) := Draw.captureAtM_eq hd (n + 1)
      have hn_lt : d.captureAtM f n < T := by
        rw [hcapM]; exact not_le.mp (Nat.find_min (hd.capture_unbounded T) (Finset.mem_range.mp hn))
      set Δc := d.captureAt f (n + 1) - d.captureAt f n
      have hΔc0 : 0 ≤ Δc := hΔcap_nn n
      by_cases hall : ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome
      · -- All speakers play frame `n`: apply `pointwise_frame_coupled_le_at` at `R_b = 0, b = 0`!
        let l : Fin R → ℝ := fun r =>
          (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAt f n
        have hl_ge : ∀ r : Fin R, -Δ₀ ≤ l r := fun r => by
          have houtM : d.outAtM f r = (w.speaker r).out := funext fun k => Draw.outAtM_eq hd r k
          have hpt_eq : w.playTime plays r n
              = Spec.playTime (d.outAtM f r) (playsSG S G d r) n := by
            unfold World.playTime; rw [houtM, hplays_fun r]
          obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp (hall r)
          have hpt : w.playTime plays r n = some t₀ := by rw [hpt_eq, ht₀]
          have hge := playTime_sub_capture_ge_neg_step hex hd σ lookahead hframes hpt
          simpa only [l, ht₀, Option.getD_some] using hge
        have hpw := pointwise_frame_coupled_le_at m c hR hu1 hC le_rfl hpos hlam
          (l := l) (b := fun _ => 0) hl_ge (fun _ => by simp)
        dsimp only at hpw
        have hcsb0 : coupledShiftBudgetAt 0 lam = 0 := by unfold coupledShiftBudgetAt; simp
        simp only [hcsb0, mul_zero, Finset.sum_const_zero, zero_div, sub_zero, add_zero,
            zero_add] at hpw
        have h1 : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
                (tiltedTarget c m.targetLatency (lam r)) C_eff (l r))
            ≤ min (ENNReal.ofReal C_var0) (ENNReal.ofReal ((c.sync : ℝ) * varFin l))
              + (R : ℝ≥0∞)⁻¹
                  * ∑ r : Fin R, ENNReal.ofReal (frameLevelVal c m.targetLatency K_main (l r))
              + ENNReal.ofReal (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) := by
          have hmin_eq : min (ENNReal.ofReal C_var0) (ENNReal.ofReal ((c.sync : ℝ) * varFin l))
              = ENNReal.ofReal (min ((c.sync : ℝ) * varFin l) C_var0) := by
            rcases le_total ((c.sync : ℝ) * varFin l) C_var0 with h | h
            · rw [min_eq_left h, min_eq_right (ENNReal.ofReal_le_ofReal h)]
            · rw [min_eq_right h, min_eq_left (ENNReal.ofReal_le_ofReal h)]
          rw [hRinv_eq,
              ← ENNReal.ofReal_sum_of_nonneg fun r _ => frameLevelVal_nonneg _ _ hCeff_nn _,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_sum_of_nonneg fun r _ => frameLevelVal_nonneg _ _ hKmain_nn _,
            ← ENNReal.ofReal_mul (by positivity), hmin_eq]
          have hreal : (1 / (R : ℝ)) * ∑ r : Fin R, frameLevelVal (tiltedWeights c (lam r))
                (tiltedTarget c m.targetLatency (lam r)) C_eff (l r)
              ≤ min ((c.sync : ℝ) * varFin l) C_var0
                + (1 / (R : ℝ)) * ∑ r : Fin R, frameLevelVal c m.targetLatency K_main (l r)
                + (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) := by
            simp only [one_div_mul_eq_div]
            change _ ≤ min ((c.sync : ℝ) * varFin l) C_var0
              + (∑ r : Fin R, frameLevelVal c m.targetLatency K_main (l r)) / (R : ℝ)
              + (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam)
            linarith
          exact (ENNReal.ofReal_le_ofReal hreal).trans
            (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
        have hmul := mul_le_mul_left h1 (ENNReal.ofReal Δc)
        have hcond_all : d.captureAtM f n < T
            ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome :=
              ⟨hn_lt, hall⟩
        rw [ite_eq_left hcond_all]
        simp only [hcapM, hcapM1]
        have hL : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if d.captureAt f n < T
                  ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
                ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r)) C_eff (l r)) * ENNReal.ofReal Δc else 0)
            = ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r)) C_eff (l r))) * ENNReal.ofReal Δc := by
          have hif : ∀ r : Fin R,
              (if d.captureAt f n < T
                  ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
                ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r)) C_eff (l r)) * ENNReal.ofReal Δc else 0)
              = ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r)) C_eff (l r)) * ENNReal.ofReal Δc :=
            fun r => ite_eq_left ⟨by rwa [← hcapM], hall r⟩
          simp_rw [hif]; rw [← Finset.sum_mul, mul_assoc]
        have hR2 : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if d.captureAt f n < T
                  ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
                ENNReal.ofReal (frameLevelVal c m.targetLatency K_main (l r))
                    * ENNReal.ofReal Δc else 0)
            = ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                ENNReal.ofReal (frameLevelVal c m.targetLatency K_main (l r)))
                    * ENNReal.ofReal Δc := by
          have hif : ∀ r : Fin R,
              (if d.captureAt f n < T
                  ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
                ENNReal.ofReal (frameLevelVal c m.targetLatency K_main (l r))
                    * ENNReal.ofReal Δc else 0)
              = ENNReal.ofReal (frameLevelVal c m.targetLatency K_main (l r)) * ENNReal.ofReal Δc :=
            fun r => ite_eq_left ⟨by rwa [← hcapM], hall r⟩
          simp_rw [hif]; rw [← Finset.sum_mul, mul_assoc]
        rw [hL, hR2]
        have hpen_nn : 0 ≤ dualQuadPen c lam + Q_tilt + coupledNegErr m c lam :=
          add_nonneg (add_nonneg (dualQuadPen_nonneg c lam) hQt_nn)
            (coupledNegErr_nonneg m c lam)
        calc _ ≤ _ := hmul
          _ = min (ENNReal.ofReal C_var0) (ENNReal.ofReal ((c.sync : ℝ) * varFin l))
                * ENNReal.ofReal Δc
              + ((R : ℝ≥0∞)⁻¹
                  * ∑ r : Fin R, ENNReal.ofReal (frameLevelVal c m.targetLatency K_main (l r)))
                  * ENNReal.ofReal Δc
              + ENNReal.ofReal ((dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) * Δc) := by
            rw [add_mul, add_mul, ← ENNReal.ofReal_mul hpen_nn]
          _ ≤ _ := add_le_add le_self_add le_rfl
      · -- Some speaker `r₀` does NOT play frame `n`: pay `C_var0 * Δc` via `unplayedAt r₀ n = 1`!
        push Not at hall
        obtain ⟨r₀, hr₀⟩ := hall
        have hunp₀ : unplayedAt (playsSG S G d r₀) n = 1 := by
          have hno : ¬ ∃ k, Covers (playsSG S G d r₀) k n := fun hex' => by
            have : (Spec.playTime (d.outAtM f r₀) (playsSG S G d r₀) n).isSome := by
              unfold Spec.playTime; rw [dite_eq_left hex']
              obtain ⟨x, y, hx, hy, _, _, _, _⟩ := Nat.find_spec hex'
              simp [hx, hy]
            exact hr₀ this
          unfold unplayedAt PlaysFrame; rw [ite_eq_right hno]
        have hKge : C_eff ≤ K_main := by
          have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          dsimp only [K_main]; nlinarith
        have hterm_le : ∀ r : Fin R,
            (if d.captureAtM f n < T
                ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
              ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
                (tiltedTarget c m.targetLatency (lam r)) C_eff
                ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
              * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0)
            ≤ (if d.captureAtM f n < T
                ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
                ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
                  ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
                * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0)
              + ENNReal.ofReal ((|lam r| * levelScaleCap m c u C_lvl + tiltQuadShift c (lam r))
                  * Δc) := by
          intro r
          by_cases hc : d.captureAtM f n < T
              ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome
          · rw [ite_eq_left hc, ite_eq_left hc, hcapM, hcapM1]
            have hfl := frameLevelVal_tilted_le_base m c hu1 hC hpos hlam hKge r
              ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAt f n)
            have h1 : ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r)) C_eff
                  ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAt f n))
                ≤ ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
                    ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAt f n))
                  + ENNReal.ofReal (|lam r| * levelScaleCap m c u C_lvl
                      + tiltQuadShift c (lam r)) :=
              (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
            have hnn : 0 ≤ |lam r| * levelScaleCap m c u C_lvl + tiltQuadShift c (lam r) :=
              add_nonneg (mul_nonneg (abs_nonneg _) (levelScaleCap_nonneg m c hu1 hC))
                (tiltQuadShift_nonneg c _)
            calc _ ≤ _ := mul_le_mul_left h1 (ENNReal.ofReal Δc)
              _ = _ := by rw [add_mul, ← ENNReal.ofReal_mul hnn]
          · rw [ite_eq_right hc, ite_eq_right hc]; exact zero_le
        have hCvar_sum : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ENNReal.ofReal ((|lam r| * levelScaleCap m c u C_lvl + tiltQuadShift c (lam r)) * Δc)
            = ENNReal.ofReal (C_var0 * Δc) := by
          rw [hRinv_eq, ← ENNReal.ofReal_sum_of_nonneg fun r _ =>
              mul_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (levelScaleCap_nonneg m c hu1 hC))
                (tiltQuadShift_nonneg c _)) hΔc0,
            ← Finset.sum_mul, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; unfold C_var0 coupledVarCapAt; simp only [add_zero]; ring
        have hsingle_unp : ENNReal.ofReal (C_var0 * Δc)
            ≤ ∑ r : Fin R, ENNReal.ofReal (C_var0 * ((unplayedAt (playsSG S G d r) n : ℝ)
                * Δc)) := by
          have := Finset.single_le_sum (f := fun r : Fin R =>
              ENNReal.ofReal (C_var0 * ((unplayedAt (playsSG S G d r) n : ℝ) * Δc)))
            (fun _ _ => zero_le) (Finset.mem_univ r₀)
          simpa only [hunp₀, Nat.cast_one, one_mul] using this
        have hsum_le : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if d.captureAtM f n < T
                  ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
                ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r)) C_eff
                  ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
                * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0)
            ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if d.captureAtM f n < T
                    ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
                  ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
                    ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
                  * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0)
              + ENNReal.ofReal (C_var0 * Δc) := by
          have h1 := mul_le_mul_right (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
              hterm_le r) (R : ℝ≥0∞)⁻¹
          rwa [Finset.sum_add_distrib, mul_add, hCvar_sum] at h1
        refine hsum_le.trans ?_
        have hstep1 : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if d.captureAtM f n < T
                  ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
                ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
                  ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
                * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0)
              + ENNReal.ofReal (C_var0 * Δc)
            ≤ (0 + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if d.captureAtM f n < T
                    ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
                  ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
                    ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
                  * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0))
              + (∑ r : Fin R, ENNReal.ofReal (C_var0 * ((unplayedAt (playsSG S G d r) n : ℝ) * Δc)))
              + 0 := by
          rw [zero_add, add_zero]; exact add_le_add le_rfl hsingle_unp
        exact hstep1.trans (add_le_add (add_le_add (add_le_add zero_le le_rfl) le_rfl) zero_le)
    -- Sum `hper_n` over `n ∈ Finset.range F_cap`!
    have hL_swap : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameTilt r
        = ∑ n ∈ Finset.range F_cap, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
              ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r)) C_eff
                  ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
                * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0 := by
      simp_rw [hft_fin]; rw [Finset.sum_comm, Finset.mul_sum]
    have hR2_swap : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameCapLvlSG m f c K_main S G r T d
        = ∑ n ∈ Finset.range F_cap, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
              ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
                  ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n))
                * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0 := by
      simp_rw [hfc_fin]; rw [Finset.sum_comm, Finset.mul_sum]
    have hR3_swap : ∑ n ∈ Finset.range F_cap, ∑ r : Fin R,
          ENNReal.ofReal (C_var0 * ((unplayedAt (playsSG S G d r) n : ℝ)
            * (d.captureAt f (n + 1) - d.captureAt f n)))
        = ∑ r : Fin R, ENNReal.ofReal (C_var0 * ∑ n ∈ Finset.range F_cap,
            (unplayedAt (playsSG S G d r) n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ =>
            mul_nonneg hCvar_nn (mul_nonneg (Nat.cast_nonneg _) (hΔcap_nn n)),
        ← Finset.mul_sum]
    have hR4_le : ∑ n ∈ Finset.range F_cap,
          ENNReal.ofReal ((dualQuadPen c lam + Q_tilt + coupledNegErr m c lam)
            * (d.captureAt f (n + 1) - d.captureAt f n))
        ≤ ENNReal.ofReal ((dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) * (T + t0
            + Δ₀)) := by
      have hpen_nn : 0 ≤ dualQuadPen c lam + Q_tilt + coupledNegErr m c lam :=
        add_nonneg (add_nonneg (dualQuadPen_nonneg c lam) hQt_nn) (coupledNegErr_nonneg m c lam)
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg hpen_nn (hΔcap_nn n),
        ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdur_le hpen_nn)
    rw [hL_swap, hsync_fin, hR2_swap]
    calc _ ≤ ∑ n ∈ Finset.range F_cap, _ := Finset.sum_le_sum hper_n
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            hR3_swap]
      _ ≤ _ := add_le_add le_rfl hR4_le
  -- Step 3: Pay unplayed duration via `speaker_unplayed_duration_frame_le` at `δ₀ = δ = 0`!
  have hunp_pay : ∑ r : Fin R, ENNReal.ofReal (C_var0 * ∑ n ∈ Finset.range F_cap,
          (unplayedAt (playsSG S G d r) n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n))
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameExcessLvlSG m f c K_main C_exc S G r T d
        + min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
            (ENNReal.ofReal ((R : ℝ) * C_var0 * (T + t0 + Δ₀)))
        + ∑ r : Fin R, ENNReal.ofReal C_var0 * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d
            + ENNReal.ofReal (L_thr + 4 * Rtt_max
              + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + 2 * t0)) := by
    have hsp0 : ∀ i j, d.split i j + (extendDelta m (fun _ => 0) j - extendDelta m (fun _ => 0) i)
        / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1 := fun i j => by
      have h0 : ∀ h, extendDelta m (fun _ : NonSender m => (0 : ℝ)) h = 0 := extendDelta_zero m
      rw [h0 j, h0 i, sub_self, zero_div, add_zero]; exact hd.split_mem i j
    have hg0 : d.gaugeShift m f (extendDelta m (fun _ => 0)) = d := cpl_gaugeShift_zero hs
    have hper_u : ∀ r : Fin R,
        ENNReal.ofReal (C_var0 * ∑ n ∈ Finset.range F_cap,
            (unplayedAt (playsSG S G d r) n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n))
        ≤ (R : ℝ≥0∞)⁻¹ * frameExcessLvlSG m f c K_main C_exc S G r T d
          + ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * missedSumSG S G r (K_r r) d)
          + ENNReal.ofReal C_var0 * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d
              + ENNReal.ofReal (L_thr + 4 * Rtt_max
                + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + 2 * t0)) := by
      intro r
      have hsp := speaker_unplayed_duration_frame_le hex hR hd σ lookahead c hu0 hu1 hKmain_nn
        hCvar_nn hpos hframes (S := S) (G := G) (cpl_zero_mem_shiftBox m f)
            (cpl_zero_mem_shiftBox m f)
        hsp0 hsp0 hint htxint hrxint (r := r) (J := J) (M := M_eff) hT_eq hℓ
        (by linarith [hout0_abs r]) hT_cap
        (fun k => by simp only [hg0]; exact hplays r k)
        (by simp only [hg0]; exact hstep) rfl
      dsimp only at hsp
      simp only [hg0] at hsp
      have hded_eq : ENNReal.ofReal (syncMissCoeff u * C_var0 * Δ₀)
          = ENNReal.ofReal ded * (R : ℝ≥0∞)⁻¹ := by
        rw [hRinv_eq, ← ENNReal.ofReal_mul (coupledUnplMissWeight_nonneg m c hu1 hC lam)]
        congr 1; unfold coupledUnplMissWeight; dsimp only [Δ₀, C_var0]
        field_simp [hRpos.ne']
      have hK_mono : outSampleFromM m f d r ((J : ℝ) * ℓ - Rtt_max) ≤ K_r r d :=
        outSampleFromM_mono hd r (by linarith [f.roundTrip_pos m.sender (m.host r)])
      have hmiss_mono : (missedBefore (playsSG S G d r)
            (outSampleFromM m f d r ((J : ℝ) * ℓ - Rtt_max)) : ℝ≥0∞)
          ≤ missedSumSG S G r (K_r r) d := by
        rw [missedSumSG_eq_missedBefore]
        exact_mod_cast missedBefore_mono (playsSG S G d r) hK_mono
      have hL_nn : 0 ≤ L_thr := add_nonneg (levelThreshold_nonneg _ _ _) (by positivity)
      have hrest_nn : 0 ≤ L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
          + (3 / (1 - u)) * Δ₀ + 2 * t0 := by positivity
      have hconst_le : ENNReal.ofReal (C_var0 * (Δ₀ * (firstFrames (playsSG S G d r) : ℝ) + L_thr
            + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀
            + |d.outAt f r 0| + |d.captureAt f 0|))
          ≤ ENNReal.ofReal C_var0 * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d
              + ENNReal.ofReal (L_thr + 4 * Rtt_max
                + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + 2 * t0)) := by
        have hle_real : C_var0 * (Δ₀ * (firstFrames (playsSG S G d r) : ℝ) + L_thr + 4 * Rtt_max
              + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀
              + |d.outAt f r 0| + |d.captureAt f 0|)
            ≤ C_var0 * (Δ₀ * (firstFrames (playsSG S G d r) : ℝ)
              + (L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
                + (3 / (1 - u)) * Δ₀ + 2 * t0)) :=
          mul_le_mul_of_nonneg_left (by linarith [hout0_abs r, hcap0_abs]) hCvar_nn
        refine (ENNReal.ofReal_le_ofReal hle_real).trans_eq ?_
        rw [ENNReal.ofReal_mul hCvar_nn, ENNReal.ofReal_add (by positivity) hrest_nn,
          ENNReal.ofReal_mul hΔ₀.le, ENNReal.ofReal_natCast, firstFramesSG_eq]
      refine hsp.trans (add_le_add (add_le_add le_rfl ?_) hconst_le)
      rw [hded_eq, mul_assoc]; exact mul_le_mul_right (mul_le_mul_right hmiss_mono _) _
    have hunp_ub : ∑ r : Fin R, ENNReal.ofReal (C_var0 * ∑ n ∈ Finset.range F_cap,
          (unplayedAt (playsSG S G d r) n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n))
        ≤ ENNReal.ofReal ((R : ℝ) * C_var0 * (T + t0 + Δ₀)) := by
      calc _ ≤ ∑ _r : Fin R, ENNReal.ofReal (C_var0 * (T + t0 + Δ₀)) := by
            refine Finset.sum_le_sum fun r _ =>
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCvar_nn)
            refine (Finset.sum_le_sum fun n _ => ?_).trans hdur_le
            have hu1' : (unplayedAt (playsSG S G d r) n : ℝ) ≤ 1 := by
              unfold unplayedAt; split_ifs <;> norm_num
            nlinarith [hΔcap_nn n]
        _ = ENNReal.ofReal ((R : ℝ) * C_var0 * (T + t0 + Δ₀)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg R)]
            congr 1; ring
    have hsum_u : ∑ r : Fin R, ENNReal.ofReal (C_var0 * ∑ n ∈ Finset.range F_cap,
          (unplayedAt (playsSG S G d r) n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n))
        ≤ ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameExcessLvlSG m f c K_main C_exc S G r T d
            + ∑ r : Fin R, ENNReal.ofReal C_var0 * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d
                + ENNReal.ofReal (L_thr + 4 * Rtt_max
                  + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + 2 * t0)))
          + ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d) := by
      have h1 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper_u r
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum] at h1
      exact h1.trans_eq (by ac_rfl)
    exact (cpl_le_add_min_of_le hsum_u hunp_ub).trans_eq (by ac_rfl)
  -- Step 4: Combine Steps 1, 2, 3 and apply `avg_tightBridgeRateErr_add_negErr_le`!
  have h1_sum : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then 0
         else bufLevelSumSGTarget m f (tiltedWeights c (lam r))
           (tiltedTarget c m.targetLatency (lam r)) C_lvl S G r (K_r r) d)
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameTilt r
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
               * missedSumSG S G r (fun d' => K_r r d' + 1) d)
               (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀))))
        + ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u)
            / (R : ℝ)) * (T + t0 + Δ₀))
        + ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) C_lvl u) / (R : ℝ)) := by
    have hper : ∀ r : Fin R,
        (if m.host r = m.sender then 0
         else bufLevelSumSGTarget m f (tiltedWeights c (lam r))
           (tiltedTarget c m.targetLatency (lam r)) C_lvl S G r (K_r r) d)
        ≤ frameTilt r
          + (if m.host r = m.sender then 0
             else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
               * missedSumSG S G r (fun d' => K_r r d' + 1) d)
               (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀))))
          + ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u * (T + t0 + Δ₀))
          + ENNReal.ofReal (bridgeConstTarget m (tiltedWeights c (lam r))
              (tiltedTarget c m.targetLatency (lam r)) C_lvl u) := fun r => by
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr]; exact zero_le
      · rw [ite_eq_right hr, ite_eq_right hr]; exact hbuf_r r hr
    have hs := mul_le_mul_right (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
        hper r) (R : ℝ≥0∞)⁻¹
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      mul_add, mul_add, mul_add] at hs
    refine hs.trans_eq ?_
    have heq1 : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u * (T + t0 + Δ₀))
        = ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u)
            / (R : ℝ)) * (T + t0 + Δ₀)) := by
      rw [hRinv_eq, ← ENNReal.ofReal_sum_of_nonneg fun r _ =>
          mul_nonneg (tightBridgeRateErr_nonneg m _ hC) (by linarith),
        ← Finset.sum_mul, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have heq2 : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ENNReal.ofReal (bridgeConstTarget m (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) C_lvl u)
        = ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) C_lvl u) / (R : ℝ)) := by
      rw [hRinv_eq, ← ENNReal.ofReal_sum_of_nonneg fun r _ => bridgeConstTarget_nonneg m _ _ hC hu1,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [heq1, heq2]
  have havg_err : ENNReal.ofReal ((dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) * (T + t0
      + Δ₀))
        + ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u)
            / (R : ℝ)) * (T + t0 + Δ₀))
      ≤ ENNReal.ofReal ((dualQuadPen c lam + Q_tilt + bridgeRateErr m c C_lvl u) * (T + t0
          + Δ₀)) := by
    have hnn1 : 0 ≤ (dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) * (T + t0 + Δ₀) :=
      mul_nonneg (add_nonneg (add_nonneg (dualQuadPen_nonneg c lam) hQt_nn)
        (coupledNegErr_nonneg m c lam)) (by linarith)
    have hnn2 : 0
        ≤ ((∑ r : Fin R, tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u) / (R : ℝ))
        * (T + t0 + Δ₀) :=
      mul_nonneg (div_nonneg (Finset.sum_nonneg fun r _ =>
          tightBridgeRateErr_nonneg m _ hC) hRpos.le)
        (by linarith)
    rw [← ENNReal.ofReal_add hnn1 hnn2]
    refine ENNReal.ofReal_le_ofReal ?_
    have havg := avg_tightBridgeRateErr_add_negErr_le m c (u := u) hR hC hlam
    nlinarith
  have hframe_comb : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameCapLvlSG m f c K_main S G r T d
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameExcessLvlSG m f c K_main C_exc S G r T d
      = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (frameCapLvlSG m f c K_main S G r T d
              + frameExcessLvlSG m f c K_main C_exc S G r T d) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
  calc _ ≤ _ := h1_sum
    _ ≤ (cplFrameCapSyncSG m f c C_var0 S G T d
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameCapLvlSG m f c K_main S G r T d
          + ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameExcessLvlSG m f c K_main C_exc S G r T d
            + min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
                (ENNReal.ofReal ((R : ℝ) * C_var0 * (T + t0 + Δ₀)))
            + ∑ r : Fin R, ENNReal.ofReal C_var0 * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d
                + ENNReal.ofReal (L_thr + 4 * Rtt_max
                  + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + 2 * t0)))
          + ENNReal.ofReal ((dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) * (T + t0 + Δ₀)))
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
               * missedSumSG S G r (fun d' => K_r r d' + 1) d)
               (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀))))
        + ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u)
            / (R : ℝ)) * (T + t0 + Δ₀))
        + ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) C_lvl u) / (R : ℝ)) :=
          add_le_add (add_le_add (add_le_add (hframe_step.trans
            (add_le_add (add_le_add le_rfl hunp_pay) le_rfl)) le_rfl) le_rfl) le_rfl
    _ = cplFrameCapSyncSG m f c C_var0 S G T d
        + ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameCapLvlSG m f c K_main S G r T d
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameExcessLvlSG m f c K_main C_exc S G r T d)
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
               * missedSumSG S G r (fun d' => K_r r d' + 1) d)
               (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀))))
        + min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
            (ENNReal.ofReal ((R : ℝ) * C_var0 * (T + t0 + Δ₀)))
        + (ENNReal.ofReal ((dualQuadPen c lam + Q_tilt + coupledNegErr m c lam) * (T + t0 + Δ₀))
          + ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u)
              / (R : ℝ)) * (T + t0 + Δ₀)))
        + (ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m (tiltedWeights c (lam r))
              (tiltedTarget c m.targetLatency (lam r)) C_lvl u) / (R : ℝ))
          + ∑ r : Fin R, ENNReal.ofReal C_var0 * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d
              + ENNReal.ofReal (L_thr + 4 * Rtt_max
                + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + 2 * t0))) := by
          ac_rfl
    _ ≤ _ := by
          rw [hframe_comb]
          exact add_le_add (add_le_add le_rfl havg_err) le_rfl

/-- Shared pointwise accrued-cost bound for the combined Branch 2 / Branch 3 observable
(parametrized by sync cap `K_sync`, level cap `K_main`, excess cap `C_exc`, and unplayed-miss
weight `ded` satisfying `p.wDist r + p.wBlind r + ded ≤ effMissedWeight` and `ded ≤ c.missed`). -/
theorem coupled_obs_le_accrued [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u C_cap C_lvl ℓ T K_sync K_main C_exc ded M_unpl : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ)
    (hK : 0 ≤ K_main) (hCe : 0 ≤ C_exc) (hded : 0 ≤ ded)
    {M : ℕ} (hM : 1 ≤ M)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hplays : ∀ r k, σ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
    (htame : ∀ r : Fin R, Tame (d.outage m.sender (m.host r)))
    (hoff : ∀ h : H, |d.offset h| ≤ f.offsetRange)
    {p : CoupledParam R}
    (hwd0 : ∀ r, 0 ≤ p.wDist r) (hwb0 : ∀ r, 0 ≤ p.wBlind r)
    (hwM_rem : ∀ r, p.wDist r + p.wBlind r + ded ≤ effMissedWeight m c C_lvl u)
    (hwM_loc : ded ≤ (c.missed : ℝ))
    {J₀ J₁ J : ℕ} {nBlk : Fin R → ℕ}
    (hJ₀J₁ : J₀ ≤ J₁) (hJ₁J : J₁ ≤ J)
    (hJ₀_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J₀ : ℝ) * ℓ)
    (hJT_cell : ∀ r : Fin R, ((J + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + Real.exp m.clockTolerance / m.rate < T)
    (hJT_blind : ∀ r : Fin R, (J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + 2 * f.totalRoundTrip m.sender (m.host r)
        + 4 * (Real.exp m.clockTolerance / m.rate) < T)
    (hnT : ∀ r : Fin R, allStartMax m f hR
        + ((nBlk r * m.devBlockSize (some (m.device r)) : ℕ) : ℝ)
            / (m.rate * Real.exp (-m.clockTolerance)) ≤ T) :
    let w := drawWorld m f hex d hd
    let plays := σ.plays w lookahead
    let t0 := allStartMax m f hR
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let K_r : Fin R → Draw H R → ℕ := fun r d' =>
      outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
    let K_ub : ℝ := 1 + m.rate * Real.exp m.clockTolerance * ((J : ℝ) * ℓ + maxHostRtt m f + t0)
    cplFrameCapSyncSG m f c K_sync S G T d
      + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (frameCapLvlSG m f c K_main S G r T d
            + frameExcessLvlSG m f c K_main C_exc S G r T d)
      + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r) d
           else
             min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
               * missedSumSG S G r (fun d' => K_r r d' + 1) d)
               (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
             + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
             + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d
             + ENNReal.ofReal (p.wBlind r)
                 * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                     (ENNReal.ofReal (blindMissedCap m T t0)))
      + min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
          (ENNReal.ofReal M_unpl)
      ≤ (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
        + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
        + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
        + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        + (c.discontinuities : ℝ≥0∞)
            * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
        + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
  classical
  dsimp only
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  let K_r : Fin R → Draw H R → ℕ := fun r d' =>
    outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  set K_ub : ℝ := 1 + m.rate * Real.exp m.clockTolerance * ((J : ℝ) * ℓ + maxHostRtt m f + t0)
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hplays_fun : ∀ r, plays r = playsSG S G d r := fun r => funext (hplays r)
  have hsync := cplFrameCapSyncSG_le_accrued hex hR hd σ lookahead c K_sync T hplays
  have hlvl : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (frameCapLvlSG m f c K_main S G r T d + frameExcessLvlSG m f c K_main C_exc S G r T d)
      ≤ (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
        + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T := by
    have hper : ∀ r : Fin R,
        frameCapLvlSG m f c K_main S G r T d + frameExcessLvlSG m f c K_main C_exc S G r T d
        ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
              w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1)
                  - w.source.capture n) else 0)
          + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
              w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1)
                  - w.source.capture n) else 0) :=
      fun r => frameCapLvlSG_add_frameExcessLvlSG_le_accrued hex hd σ lookahead c hK hCe (T := T)
        (hplays r)
    have hs := mul_le_mul_right (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
        hper r) (R : ℝ≥0∞)⁻¹
    refine hs.trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    congr 1
    · unfold World.accruedFrames World.latencyCost
      rw [← mul_assoc, mul_comm (R : ℝ≥0∞)⁻¹, mul_assoc]; congr 1
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : w.source.capture n < T
      · simp only [ite_eq_left hn, ← Finset.sum_mul, mul_assoc]
      · simp only [ite_eq_right hn, Finset.sum_const_zero, mul_zero]
    · unfold World.accruedFrames World.trackingCost
      rw [← mul_assoc, mul_comm (R : ℝ≥0∞)⁻¹, mul_assoc]; congr 1
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : w.source.capture n < T
      · simp only [ite_eq_left hn, ← Finset.sum_mul, mul_assoc]
      · simp only [ite_eq_right hn, Finset.sum_const_zero, mul_zero]
  have hout0_abs : ∀ r : Fin R, |d.outAt f r 0| ≤ t0 := fun r =>
    (hd.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
      ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
  have hcap_blk : d.captureAt f (m.devBlockSize none - 1) ≤ t0 :=
    (hd.captureAt_block0_le (hoff m.sender)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hper_out : ∀ r : Fin R,
      (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r) d
       else
         min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
           * missedSumSG S G r (fun d' => K_r r d' + 1) d)
           (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
         + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
         + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
             (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
             u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d
         + ENNReal.ofReal (p.wBlind r)
             * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                 (ENNReal.ofReal (blindMissedCap m T t0)))
      + ENNReal.ofReal ded * missedSumSG S G r (K_r r) d
      ≤ (c.missed : ℝ≥0∞) * (∑' k, if (w.speaker r).out k
          < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        + (c.discontinuities : ℝ≥0∞)
            * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
    intro r
    set Rtt := f.roundTrip m.sender (m.host r)
    set K := K_r r d
    have hmiss_sum_le : ∀ N : ℕ, (∀ k < N, d.outAt f r k < T) →
        (missedBefore (plays r) N : ℝ≥0∞)
          ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
      intro N hN
      have hmb : ∀ j, ∑ k ∈ Finset.range j, (missedAt (plays r) k : ℝ≥0∞)
          = (missedBefore (plays r) j : ℝ≥0∞) := by
        intro j; induction j with
        | zero => simp [missedBefore]
        | succ j ih => rw [Finset.sum_range_succ, missedBefore_succ, Nat.cast_add, ih]
      rw [← hmb N]
      calc _ = ∑ k ∈ Finset.range N,
              (if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
            Finset.sum_congr rfl fun k hk => (ite_eq_left (hN k (Finset.mem_range.mp hk))).symm
        _ ≤ _ := sum_le_tsum _
    have hout0_lt : d.outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
      have hJ₀J : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
      linarith [le_abs_self (d.outAt f r 0), hout0_abs r, f.roundTrip_pos m.sender (m.host r)]
    have hK_lt_T : d.outAt f r K < T := by
      have hkb := (outSampleFromM_bounds hd r hout0_lt).2.2.2
      have hJM : (J : ℝ) * ℓ ≤ ((J + M : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M) hℓ.le
      linarith [hJT_cell r]
    have hK1_lt : ∀ k < K + 1, d.outAt f r k < T := fun k hk => by
      have hle : d.outAt f r k ≤ d.outAt f r K :=
        (hd.deviceTime_strict (some (m.device r)) _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp hk) m.rate_pos.le)
      linarith
    have hM_K1 := hmiss_sum_le (K + 1) hK1_lt
    have hM_K := hmiss_sum_le K fun k hk => hK1_lt k (Nat.lt_succ_of_lt hk)
    have hms_K : missedSumSG S G r (K_r r) d
        ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
      rw [missedSumSG_eq_missedBefore, ← hplays_fun r]; exact hM_K
    by_cases hloc : m.host r = m.sender
    · rw [ite_eq_left hloc]
      have hloc_obs := localHorizonObs_le_accrued (wM_loc := (c.missed : ℝ) - ded) hex hR hd hs
        σ lookahead (hoff (m.host r)) (hnT r)
      have hcomb : ENNReal.ofReal ((c.missed : ℝ) - ded) + ENNReal.ofReal ded
          = (c.missed : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hwM_loc) hded, sub_add_cancel,
          ENNReal.ofReal_coe_nnreal]
      calc _ ≤ ENNReal.ofReal ((c.missed : ℝ) - ded)
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
              + ENNReal.ofReal ded
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
            add_le_add hloc_obs (mul_le_mul_right hms_K _)
        _ = (c.missed : ℝ≥0∞)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
            rw [← add_mul, hcomb]
        _ ≤ _ := le_add_right le_self_add
    · rw [ite_eq_right hloc]
      have hM_T : (∑ k ∈ Finset.range (outSampleFromM m f d r T), (missedAt (plays r) k : ℝ≥0∞))
          ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
        calc _ = ∑ k ∈ Finset.range (outSampleFromM m f d r T),
                (if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
              Finset.sum_congr rfl fun k hk =>
                (ite_eq_left (outAt_lt_of_lt_outSampleFromM hd r T (Finset.mem_range.mp hk))).symm
          _ ≤ _ := sum_le_tsum _
      have hD_T : (∑ k ∈ Finset.range (outSampleFromM m f d r T),
          (discontinuityAt (plays r) k : ℝ≥0∞))
          ≤ ∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0 := by
        calc _ = ∑ k ∈ Finset.range (outSampleFromM m f d r T),
                (if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) :=
              Finset.sum_congr rfl fun k hk =>
                (ite_eq_left (outAt_lt_of_lt_outSampleFromM hd r T (Finset.mem_range.mp hk))).symm
          _ ≤ _ := sum_le_tsum _
      -- 1) bridge missed term
      have h1 : min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
            * missedSumSG S G r (fun d' => K_r r d' + 1) d) (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
          ≤ ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
            * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
        refine (min_le_left _ _).trans ?_
        rw [missedSumSG_eq_missedBefore, ← hplays_fun r]
        exact mul_le_mul_right hM_K1 _
      -- 2) `fireCapSumSG` via `sum_fireWindowCost_le`
      have h2 : fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
          ≤ ENNReal.ofReal (p.wDist r)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + (c.discontinuities : ℝ≥0∞)
              * (∑' k, if (w.speaker r).out k
                  < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) := by
        have hdrop : fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
            ≤ ∑ j ∈ Finset.Ico 0 J,
              @cellWindowCost (p.wDist r) (c.discontinuities : ℝ) (plays r)
                (fireStartSample m f ℓ r d j) (fireEndSample m f ℓ M r d j)
                (fireNonempty m f ℓ M r d j) (Classical.propDecidable _) := by
          unfold fireCapSumSG; rw [Nat.Ico_zero_eq_range]
          refine Finset.sum_le_sum fun j _ => (min_le_right _ _).trans_eq ?_
          unfold fireWindowCostSG; rw [hplays_fun]
        have hfw := sum_fireWindowCost_le hℓ hM hd hs (htame r) (plays r) (p.wDist r)
          (c.discontinuities : ℝ) (j₀ := 0) (j₁ := J) (T := T) (by linarith [hJT_cell r])
        rw [ENNReal.ofReal_coe_nnreal] at hfw
        exact hdrop.trans (hfw.trans (add_le_add (mul_le_mul_right hM_T _)
            (mul_le_mul_right hD_T _)))
      -- 3) `tiltedUnreadyDeficitSG` via `tiltedUnreadyDeficitSG_le_missed_add_grid`
      have hK_le_Kub : (K : ℝ) ≤ K_ub :=
        cpl_outSample_le_Kub hR hd r (hout0_abs r) (by
          have hJ₀J : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
          linarith)
      have h3 : tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
            (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
            u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d
          ≤ ENNReal.ofReal (Δ₀ * C_lvl)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
        have hJ₁_K : (J₁ : ℝ) * ℓ + Rtt ≤ d.outAt f r K := by
          have h1' : (J₁ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₁J) hℓ.le
          linarith [le_outAt_outSampleFromM hd r ((J : ℝ) * ℓ + Rtt)]
        have hunr := tiltedUnreadyDeficitSG_le_missed_add_grid hd (S := S) (G := G)
          (tiltedWeights c (p.lam r)) (tiltedTarget c m.targetLatency (p.lam r))
          (wM := p.wDist r) (wD := (c.discontinuities : ℝ)) (C_cap := C_cap) (α_b := p.αBlind)
          (w_b := p.wBlind r) (M := M) (k₀ := p.kBlind) (r := r) (J₀ := J₀) (J₁ := J₁) (K := K)
          (hwd0 r) c.discontinuities.coe_nonneg hC hℓ hu0 hu1
          (by linarith) (by linarith [le_abs_self (d.outAt f r 0), hout0_abs r]) hJ₁_K
        rw [← hplays_fun r] at hunr
        exact hunr.trans (add_le_add (mul_le_mul_right hM_K _)
          (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hℓ.le hC])))
      -- 4) blind missed term (since `blindMissCutoff + 1` has `outAt < T`!)
      have h4 : ENNReal.ofReal (p.wBlind r)
            * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                (ENNReal.ofReal (blindMissedCap m T t0))
          ≤ ENNReal.ofReal (p.wBlind r)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
        refine mul_le_mul_right ((min_le_left _ _).trans ?_) _
        rw [missedSumSG_eq_missedBefore, ← hplays_fun r]
        refine hmiss_sum_le (blindMissCutoff m f ℓ r J d + 1) fun k hk => ?_
        set θ_b : ℝ := (J : ℝ) * ℓ + Rtt + 2 * f.totalRoundTrip m.sender (m.host r) + Δ₀
        have hθ_gt : d.outAt f r 0 < θ_b := by
          dsimp only [θ_b]; linarith [f.totalRoundTrip_pos m.sender (m.host r)]
        set k_b := outSampleFromM m f d r θ_b
        have hkb_lt : d.outAt f r k_b < θ_b + Δ₀ := (outSampleFromM_bounds hd r hθ_gt).2.2.2
        have hstep1 := (hd.outAt_succ_sub_bounds r k_b).2
        have hkle : k ≤ k_b + 1 := by
          have hk' : k < k_b + 1 + 1 := hk
          omega
        have hmono : d.outAt f r k ≤ d.outAt f r (k_b + 1) :=
          (hd.deviceTime_strict (some (m.device r)) _).monotone
            (div_le_div_of_nonneg_right (by exact_mod_cast hkle) m.rate_pos.le)
        have hjt := hJT_blind r
        dsimp only [θ_b] at hkb_lt
        linarith
      -- Combine missed weights: `bridgeMissCoeff * C_lvl / rate + p.wDist r + Δ₀ * C_lvl + p.wBlind
      -- r + ded ≤ c.missed`
      have hcomb_M : ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
            + ENNReal.ofReal (p.wDist r) + ENNReal.ofReal (Δ₀ * C_lvl)
            + ENNReal.ofReal (p.wBlind r) + ENNReal.ofReal ded
          ≤ (c.missed : ℝ≥0∞) := by
        have hnn1 : 0 ≤ bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate :=
          div_nonneg (mul_nonneg (bridgeMissCoeff_nonneg _ hu1) hC) m.rate_pos.le
        have hnn2 : 0 ≤ p.wDist r := hwd0 r
        have hnn3 : 0 ≤ Δ₀ * C_lvl := mul_nonneg hΔ₀.le hC
        have hnn4 : 0 ≤ p.wBlind r := hwb0 r
        rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4) hded,
          ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hrem := hwM_rem r
        unfold effMissedWeight at hrem
        have hsplit : (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance) * C_lvl
            / m.rate
            = bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate + Δ₀ * C_lvl := by
          dsimp only [Δ₀]; ring
        linarith
      calc _ ≤ (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
              + (ENNReal.ofReal (p.wDist r)
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
                + (c.discontinuities : ℝ≥0∞)
                * (∑' k, if (w.speaker r).out k
                    < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0))
              + (ENNReal.ofReal (Δ₀ * C_lvl)
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
                + ENNReal.ofReal (K_ub * ℓ * C_lvl))
              + ENNReal.ofReal (p.wBlind r)
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0))
            + ENNReal.ofReal ded
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
            add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) (mul_le_mul_right hms_K _)
        _ = (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
              + ENNReal.ofReal (p.wDist r) + ENNReal.ofReal (Δ₀ * C_lvl)
              + ENNReal.ofReal (p.wBlind r) + ENNReal.ofReal ded)
            * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + (c.discontinuities : ℝ≥0∞)
              * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by ring
        _ ≤ _ := add_le_add (add_le_add (mul_le_mul_left hcomb_M _) le_rfl) le_rfl
  -- Average `hper_out` over `r : Fin R` and add `hsync` and `hlvl`!
  have hout_avg : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r) d
         else
           min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
             * missedSumSG S G r (fun d' => K_r r d' + 1) d)
             (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
           + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
           + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d
           + ENNReal.ofReal (p.wBlind r)
               * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                   (ENNReal.ofReal (blindMissedCap m T t0)))
      + min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
          (ENNReal.ofReal M_unpl)
      ≤ (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        + (c.discontinuities : ℝ≥0∞)
            * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
        + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
    have hdrop : min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹
        * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
          (ENNReal.ofReal M_unpl)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (ENNReal.ofReal ded * missedSumSG S G r (K_r r) d) := by
      refine (min_le_left _ _).trans_eq ?_
      rw [← Finset.mul_sum]; ring
    have hs := mul_le_mul_right
      (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper_out r) (R : ℝ≥0∞)⁻¹
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_add (R : ℝ≥0∞)⁻¹, mul_add (R : ℝ≥0∞)⁻¹, mul_add (R : ℝ≥0∞)⁻¹,
      ← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞), ENNReal.inv_mul_cancel hRne hRtop, one_mul] at hs
    calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _ + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _ :=
          add_le_add le_rfl hdrop
      _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _ + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _ := rfl
      _ ≤ _ := by
          refine hs.trans_eq ?_
          congr 1; congr 1
          · unfold World.accruedOutputs; rw [← Finset.mul_sum]; ring
          · unfold World.accruedOutputs; rw [← Finset.mul_sum]; ring
  calc _ ≤ (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
          + ((c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
            + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T)
          + ((c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
            + (c.discontinuities : ℝ≥0∞)
                * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
            + ENNReal.ofReal (K_ub * ℓ * C_lvl)) := by
        have hrew : ∀ a b c d : ℝ≥0∞, a + b + c + d = a + b + (c + d) := fun _ _ _ _ => by ac_rfl
        rw [hrew]; exact add_le_add (add_le_add hsync hlvl) hout_avg
    _ = _ := by ac_rfl


/-- Summed per-cell spliced curve observable on `Finset.range J` for remote speaker `r`. -/
def cplCurvesSumSG [DecidableEq H] (m : Told H R) (f : Member m) (wM wD u C_cap ℓ : ℝ)
    (M : ℕ) (r : Fin R) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (J : ℕ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact
    (∑ j ∈ Finset.range J,
      if d ∈ readyHostSet S m f ℓ r j then
        ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j d)
      else 0)
    + (∑ j ∈ Finset.range J,
      if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
        ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
      else 0)
    + (∑ j ∈ Finset.range J,
      if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          ∩ readyLinkSet S m f ℓ r j then
        ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
      else 0)

theorem measurable_cplCurvesSumSG [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1)
    (C_cap ℓ : ℝ) (M : ℕ) (r : Fin R)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k)) (J : ℕ) :
    Measurable (cplCurvesSumSG m f wM wD u C_cap ℓ M r S G J) := by
  classical
  unfold cplCurvesSumSG
  have h1 : Measurable fun d : Draw H R => ∑ j ∈ Finset.range J,
      if d ∈ readyHostSet S m f ℓ r j then
        ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j d)
      else 0 :=
    Finset.measurable_sum _ fun j _ => Measurable.ite (measurableSet_readyHostSet hSm m f ℓ r j)
      (measurable_const.mul ((hostCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable.comp
        (measurable_bufHostAt hGm m f ℓ r j))) measurable_const
  have h2 : Measurable fun d : Draw H R => ∑ j ∈ Finset.range J,
      if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
        ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
      else 0 :=
    Finset.measurable_sum _ fun j _ => Measurable.ite
      ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
        (measurableSet_readyLinkSet hSm m f ℓ r j))
      (measurable_const.mul
        ((linkSlowCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable.comp
          (measurable_bufLinkAt hGm m f ℓ r j))) measurable_const
  have h3 : Measurable fun d : Draw H R => ∑ j ∈ Finset.range J,
      if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          ∩ readyLinkSet S m f ℓ r j then
        ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
      else 0 :=
    Finset.measurable_sum _ fun j _ => Measurable.ite
      (((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
        (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ))).inter
        (measurableSet_readyLinkSet hSm m f ℓ r j))
      (measurable_const.mul
        ((jitterCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable.comp
          (measurable_bufLinkAt hGm m f ℓ r j))) measurable_const
  exact (h1.add h2).add h3

/-- Weighted causal 1-RTT low-buffer observable for remote speaker `r`. -/
def cplLowBufSG [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (u α_b w_b : ℝ)
    (k₀ : ℕ) (r : Fin R) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (ℓ : ℝ) (J : ℕ) (d : Draw H R) : ℝ≥0∞ :=
  let s := m.sender
  let h := m.host r
  let p_l := f.lossProbability s h
  let ρ_lo := m.rate * Real.exp (-m.clockTolerance)
  let K_r : Draw H R → ℕ := fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip s h)
  ENNReal.ofReal (w_b * blindEffCoeff m u α_b (minCycleRtt m f d s h) * ρ_lo
      * (p_l ^ k₀ * (1 + (k₀ : ℝ) * (1 - p_l))))
    * lowBufTimeSG m f u α_b S G r K_r d

theorem measurable_cplLowBufSG [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (u α_b w_b : ℝ) (k₀ : ℕ) (r : Fin R)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (ℓ : ℝ) (J : ℕ) :
    Measurable (cplLowBufSG m f u α_b w_b k₀ r S G ℓ J) := by
  unfold cplLowBufSG
  exact (ENNReal.measurable_ofReal.comp
    (((measurable_const.mul ((measurable_blindEffCoeff m u α_b).comp
      (measurable_minCycleRtt m f m.sender (m.host r)))).mul measurable_const).mul
      measurable_const)).mul
    (measurable_lowBufTimeSG m f u α_b hSm hGm r (measurable_outSampleFromM f r measurable_const))

/-- Shared gauge-averageable observable for Branch 2 and Branch 3 (measurable on `Draw H R`,
containing capped frame-sync, capped+excess frame-level, remote bridge/spliced-curve/low-buffer/
unready-deficit terms, and capped unplayed-miss terms). -/
def cplGaugeObs [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (hR : 0 < R)
    (c : Weights) (u C_cap C_lvl ℓ : ℝ) (M : ℕ) (p : CoupledParam R)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (K_sync K_main C_exc ded M_unpl_rate : ℝ) (J₀ J₁ J : ℕ) (T : ℝ) (d : Draw H R) : ℝ≥0∞ :=
  let t0 := allStartMax m f hR
  let Δ₀ := Real.exp m.clockTolerance / m.rate
  let K_r : Fin R → Draw H R → ℕ := fun r d' =>
    outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  min (cplFrameCapSyncSG m f c K_sync S G T d) (ENNReal.ofReal (K_sync * (T + t0 + Δ₀)))
    + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        min (frameCapLvlSG m f c K_main S G r T d
              + frameExcessLvlSG m f c K_main C_exc S G r T d)
            (ENNReal.ofReal ((K_main + C_exc) * (T + t0 + Δ₀)))
    + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then 0
         else
           min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
             * missedSumSG S G r (fun d' => K_r r d' + 1) d)
             (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
           + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J d
           + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J d
           + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d)
    + min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
        (ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀)))

theorem measurable_cplGaugeObs [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (hR : 0 < R) (c : Weights) {u C_cap C_lvl ℓ : ℝ} (hu1 : u < 1) (M : ℕ)
    {p : CoupledParam R} (hwd0 : ∀ r, 0 ≤ p.wDist r)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (K_sync K_main C_exc ded M_unpl_rate : ℝ) (J₀ J₁ J : ℕ) (T : ℝ) :
    Measurable (cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
      M_unpl_rate J₀ J₁ J T) := by
  unfold cplGaugeObs
  have h1 : Measurable fun d : Draw H R =>
      min (cplFrameCapSyncSG m f c K_sync S G T d)
        (ENNReal.ofReal (K_sync * (T + allStartMax m f hR + Real.exp m.clockTolerance / m.rate))) :=
    (measurable_cplFrameCapSyncSG m f c K_sync hSm hGm T).min measurable_const
  have h2 : Measurable fun d : Draw H R => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      min (frameCapLvlSG m f c K_main S G r T d + frameExcessLvlSG m f c K_main C_exc S G r T d)
        (ENNReal.ofReal ((K_main + C_exc)
          * (T + allStartMax m f hR + Real.exp m.clockTolerance / m.rate))) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
      ((measurable_frameCapLvlSG m f c K_main hSm hGm r T).add
        (measurable_frameExcessLvlSG m f c K_main C_exc hSm hGm r T)).min measurable_const)
  have h3 : Measurable fun d : Draw H R => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then 0
      else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
            * missedSumSG S G r
                (fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
                    + 1) d)
            (ENNReal.ofReal (C_lvl * (T + allStartMax m f hR + Real.exp m.clockTolerance / m.rate)))
          + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J d
          + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J d
          + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
              u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]; exact measurable_const
    · simp_rw [ite_eq_right hr]
      have ha : Measurable fun d : Draw H R =>
          min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
            * missedSumSG S G r
                (fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
                    + 1) d)
            (ENNReal.ofReal (C_lvl * (T + allStartMax m f hR + Real.exp m.clockTolerance
                / m.rate))) :=
        (measurable_const.mul (measurable_missedSumSG hSm hGm r
          ((measurable_outSampleFromM f r measurable_const).add measurable_const))).min
              measurable_const
      have hb := measurable_cplCurvesSumSG m f (hwd0 r) c.discontinuities.coe_nonneg hu1
        C_cap ℓ M r hSm hGm J
      have hc := measurable_cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r hSm hGm ℓ J
      have hd := measurable_tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
        (tiltedTarget c m.targetLatency (p.lam r)) (hwd0 r) c.discontinuities.coe_nonneg
        hu1 C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r hSm J₀ J₁
      exact ((ha.add hb).add hc).add hd
  have h4 : Measurable fun d : Draw H R =>
      min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          missedSumSG S G r
            (fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d))
        (ENNReal.ofReal (M_unpl_rate
          * (T + allStartMax m f hR + Real.exp m.clockTolerance / m.rate))) :=
    (measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
      measurable_missedSumSG hSm hGm r (measurable_outSampleFromM f r measurable_const)))).min
      measurable_const
  exact ((h1.add h2).add h3).add h4

/-- Speaker-averaged local receiver-xrun horizon observable (shared by Branch 2 and Branch 3). -/
def cplLocalObs [DecidableEq H] (m : Told H R) (f : Member m) (wM_loc : ℝ)
    (nBlk : Fin R → ℕ) (d : Draw H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
    if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r) d else 0

theorem measurable_cplLocalObs [DecidableEq H] (m : Told H R) (f : Member m) (wM_loc : ℝ)
    (nBlk : Fin R → ℕ) : Measurable (cplLocalObs m f wM_loc nBlk) := by
  unfold cplLocalObs
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
  by_cases hr : m.host r = m.sender
  · simp_rw [ite_eq_left hr]; exact measurable_localHorizonObs m f wM_loc r (nBlk r)
  · simp_rw [ite_eq_right hr]; exact measurable_const

/-- Full accrued-cost-dominated coupled observable (after replacing `cplCurvesSumSG` by
`fireCapSumSG` and `cplLowBufSG` by causal 1-RTT blind missed samples, plus local speakers). -/
def cplAccruedObs [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (hR : 0 < R)
    (c : Weights) (u C_cap C_lvl ℓ : ℝ) (M : ℕ) (p : CoupledParam R)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (K_sync K_main C_exc ded M_unpl_rate : ℝ) (J₀ J₁ J : ℕ) (T : ℝ)
    (nBlk : Fin R → ℕ) (d : Draw H R) : ℝ≥0∞ :=
  let t0 := allStartMax m f hR
  let Δ₀ := Real.exp m.clockTolerance / m.rate
  let K_r : Fin R → Draw H R → ℕ := fun r d' =>
    outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  min (cplFrameCapSyncSG m f c K_sync S G T d) (ENNReal.ofReal (K_sync * (T + t0 + Δ₀)))
    + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        min (frameCapLvlSG m f c K_main S G r T d
              + frameExcessLvlSG m f c K_main C_exc S G r T d)
            (ENNReal.ofReal ((K_main + C_exc) * (T + t0 + Δ₀)))
    + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r) d
         else
           min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
             * missedSumSG S G r (fun d' => K_r r d' + 1) d)
             (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
           + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
           + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d
           + ENNReal.ofReal (p.wBlind r)
               * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                   (ENNReal.ofReal (blindMissedCap m T t0)))
    + min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
        (ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀)))

/-- Fixed-horizon replacement of `cplCurvesSumSG` and `cplLowBufSG` inside
`∫⁻ cplGaugeObs + ∫⁻ cplLocalObs`, shared by Branch 2 and Branch 3! -/
theorem cplGaugeObs_add_local_lintegral_le [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u C_cap C_lvl ℓ T : ℝ} {M : ℕ}
    {Msg : Type} {σ : Solution H R Msg}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hℓ : 0 < ℓ) (hM : 1 ≤ M)
    (hℓ_rtt : ∀ r : Fin R, m.host r ≠ m.sender → ℓ ≤ f.roundTrip m.sender (m.host r))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    {p : CoupledParam R} (hwd0 : ∀ r, 0 ≤ p.wDist r)
    (hblind : CplBlindBound m f hR P D u p S G)
    (K_sync K_main C_exc ded M_unpl_rate : ℝ) (J₀ J₁ J : ℕ) (nBlk : Fin R → ℕ)
    (hJ_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J : ℝ) * ℓ)
    (hJT_blind : ∀ r : Fin R, (J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + 2 * f.totalRoundTrip m.sender (m.host r)
        + 4 * (Real.exp m.clockTolerance / m.rate) < T) :
    let t0 := allStartMax m f hR
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let B_ceil : Fin R → ℕ := fun r =>
      ⌈(J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + f.totalRoundTrip m.sender (m.host r) + 2 * Δ₀ + t0⌉₊
    (∫⁻ ω, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
        J₀ J₁ J T (D ω) ∂P)
      + (∫⁻ ω, cplLocalObs m f ((c.missed : ℝ) - ded) nBlk (D ω) ∂P)
      ≤ (∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
          J₀ J₁ J T nBlk (D ω) ∂P)
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else ENNReal.ofReal (B_ceil r : ℝ)
               * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else ∫⁻ ω, ENNReal.ofReal (p.wBlind r)
               * blindSlackSG m f ℓ S G r J T t0 (D ω) ∂P) := by
  classical
  dsimp only
  have hm := hD.aemeasurable
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  let K_r : Fin R → Draw H R → ℕ := fun r d' =>
    outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  -- Define the common invariant part `base d` (sync + frameLvl + local + bridgeMiss + unready +
  -- ded):
  let base : Draw H R → ℝ≥0∞ := fun d =>
    min (cplFrameCapSyncSG m f c K_sync S G T d) (ENNReal.ofReal (K_sync * (T + t0 + Δ₀)))
    + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        min (frameCapLvlSG m f c K_main S G r T d
              + frameExcessLvlSG m f c K_main C_exc S G r T d)
            (ENNReal.ofReal ((K_main + C_exc) * (T + t0 + Δ₀)))
    + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r) d
         else
           min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
             * missedSumSG S G r (fun d' => K_r r d' + 1) d)
             (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
           + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d)
    + min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
        (ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀)))
  let curvAvg : Draw H R → ℝ≥0∞ := fun d =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then 0
      else cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J d
  let lowAvg : Draw H R → ℝ≥0∞ := fun d =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then 0
      else cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J d
  let fireAvg : Draw H R → ℝ≥0∞ := fun d =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then 0
      else fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
  let blmAvg : Draw H R → ℝ≥0∞ := fun d =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then 0
      else ENNReal.ofReal (p.wBlind r)
        * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
            (ENNReal.ofReal (blindMissedCap m T t0))
  have hm_base : Measurable base := by
    have h1 : Measurable fun d : Draw H R =>
        min (cplFrameCapSyncSG m f c K_sync S G T d) (ENNReal.ofReal (K_sync * (T + t0 + Δ₀))) :=
      (measurable_cplFrameCapSyncSG m f c K_sync hSm hGm T).min measurable_const
    have h2 : Measurable fun d : Draw H R => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        min (frameCapLvlSG m f c K_main S G r T d + frameExcessLvlSG m f c K_main C_exc S G r T d)
          (ENNReal.ofReal ((K_main + C_exc) * (T + t0 + Δ₀))) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
        ((measurable_frameCapLvlSG m f c K_main hSm hGm r T).add
          (measurable_frameExcessLvlSG m f c K_main C_exc hSm hGm r T)).min measurable_const)
    have h3 : Measurable fun d : Draw H R => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r) d
         else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
             * missedSumSG S G r (fun d' => K_r r d' + 1) d)
             (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
           + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d) := by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
      by_cases hr : m.host r = m.sender
      · simp_rw [ite_eq_left hr]; exact measurable_localHorizonObs m f _ r (nBlk r)
      · simp_rw [ite_eq_right hr]
        have ha : Measurable fun d : Draw H R =>
            min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
              * missedSumSG S G r (fun d' => K_r r d' + 1) d)
              (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀))) :=
          (measurable_const.mul (measurable_missedSumSG hSm hGm r
            ((measurable_outSampleFromM f r measurable_const).add measurable_const))).min
            measurable_const
        have hb := measurable_tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r)) (hwd0 r)
          c.discontinuities.coe_nonneg hu1 C_cap C_lvl ℓ p.αBlind
              (p.wBlind r) M p.kBlind r hSm J₀ J₁
        exact ha.add hb
    have h4 : Measurable fun d : Draw H R =>
        min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
          (ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀))) :=
      (measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
        measurable_missedSumSG hSm hGm r (measurable_outSampleFromM f r measurable_const)))).min
        measurable_const
    exact ((h1.add h2).add h3).add h4
  have hm_curv : Measurable curvAvg :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => by
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]; exact measurable_const
    · simp_rw [ite_eq_right hr]
      exact measurable_cplCurvesSumSG m f
          (hwd0 r) c.discontinuities.coe_nonneg hu1 C_cap ℓ M r hSm hGm J)
  have hm_low : Measurable lowAvg :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => by
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]; exact measurable_const
    · simp_rw [ite_eq_right hr]
      exact measurable_cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r hSm hGm ℓ J)
  have hm_fire : Measurable fireAvg :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => by
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]; exact measurable_const
    · simp_rw [ite_eq_right hr]
      exact measurable_fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) hSm hGm J)
  have hsplit_lhs : ∀ d, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
        M_unpl_rate J₀ J₁ J T d + cplLocalObs m f ((c.missed : ℝ) - ded) nBlk d
      = base d + curvAvg d + lowAvg d := fun d => by
    have hsum : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                * missedSumSG S G r (fun d' => K_r r d' + 1) d)
                (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
              + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J d
              + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J d
              + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                  u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r) d
               else 0)
        = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r) d
             else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                 * missedSumSG S G r (fun d' => K_r r d' + 1) d)
                 (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
               + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                   (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                   u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d)
          + curvAvg d + lowAvg d := by
      dsimp only [curvAvg, lowAvg]
      rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun r _ => by
        by_cases hr : m.host r = m.sender
        · simp [hr]
        · simp only [ite_eq_right hr, add_zero]; ac_rfl
    unfold cplGaugeObs cplLocalObs
    change _ = base d + curvAvg d + lowAvg d
    dsimp only [base]
    have hrew : ∀ a b c1 c2 e : ℝ≥0∞, a + b + c1 + e + c2 = a + b + (c1 + c2) + e :=
      fun _ _ _ _ _ => by ac_rfl
    have hrew2 : ∀ a b x y z e : ℝ≥0∞, a + b + (x + y + z) + e = a + b + x + e + y + z :=
      fun _ _ _ _ _ _ => by ac_rfl
    rw [hrew]
    dsimp only [K_r, t0, Δ₀] at hsum ⊢
    rw [hsum]
    exact hrew2 _ _ _ _ _ _
  have hsplit_rhs : ∀ d, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
        M_unpl_rate J₀ J₁ J T nBlk d = base d + fireAvg d + blmAvg d := fun d => by
    have hsum : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r) d
           else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
               * missedSumSG S G r (fun d' => K_r r d' + 1) d)
               (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
             + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
             + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d
             + ENNReal.ofReal (p.wBlind r)
                 * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                     (ENNReal.ofReal (blindMissedCap m T t0)))
        = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r) d
             else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                 * missedSumSG S G r (fun d' => K_r r d' + 1) d)
                 (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
               + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                   (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                   u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d)
          + fireAvg d + blmAvg d := by
      dsimp only [fireAvg, blmAvg]
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun r _ => by
        by_cases hr : m.host r = m.sender
        · simp [hr]
        · simp only [ite_eq_right hr]; ac_rfl
    unfold cplAccruedObs
    change _ = base d + fireAvg d + blmAvg d
    dsimp only [base]
    have hrew2 : ∀ a b x y z e : ℝ≥0∞, a + b + (x + y + z) + e = a + b + x + e + y + z :=
      fun _ _ _ _ _ _ => by ac_rfl
    dsimp only [K_r, t0, Δ₀] at hsum ⊢
    rw [hsum]
    exact hrew2 _ _ _ _ _ _
  have hcurv_le : ∫⁻ ω, curvAvg (D ω) ∂P ≤ ∫⁻ ω, fireAvg (D ω) ∂P := by
    dsimp only [curvAvg, fireAvg]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne),
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne),
      lintegral_finsetSum' _ fun r _ => by
        by_cases hr : m.host r = m.sender
        · simp_rw [ite_eq_left hr]; exact aemeasurable_const
        · simp_rw [ite_eq_right hr]
          exact (measurable_cplCurvesSumSG m f (hwd0 r) c.discontinuities.coe_nonneg hu1
            C_cap ℓ M r hSm hGm J).comp_aemeasurable hm,
      lintegral_finsetSum' _ fun r _ => by
        by_cases hr : m.host r = m.sender
        · simp_rw [ite_eq_left hr]; exact aemeasurable_const
        · simp_rw [ite_eq_right hr]
          exact (measurable_fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ)
            hSm hGm J).comp_aemeasurable hm]
    refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
    by_cases hr : m.host r = m.sender
    · simp [hr]
    · simp_rw [ite_eq_right hr]
      exact cpl_curvesSum_expectation_le hex hD σ lookahead hu0 hu1 (hwd0 r)
        c.discontinuities.coe_nonneg hM hr hℓ (hℓ_rtt r hr) J hframes hSm hGm hNm hN0 hNok
  have hlow_le : ∫⁻ ω, lowAvg (D ω) ∂P
      ≤ (∫⁻ ω, blmAvg (D ω) ∂P)
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else ENNReal.ofReal ((⌈(J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
                + f.totalRoundTrip m.sender (m.host r) + 2 * Δ₀ + t0⌉₊ : ℕ) : ℝ)
              * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else ∫⁻ ω, ENNReal.ofReal (p.wBlind r) * blindSlackSG m f ℓ S G r J T t0 (D ω) ∂P) := by
    dsimp only [lowAvg, blmAvg]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne),
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne),
      lintegral_finsetSum' _ fun r _ => by
        by_cases hr : m.host r = m.sender
        · simp_rw [ite_eq_left hr]; exact aemeasurable_const
        · simp_rw [ite_eq_right hr]
          exact (measurable_cplLowBufSG m f u p.αBlind
              (p.wBlind r) p.kBlind r hSm hGm ℓ J).comp_aemeasurable hm,
      lintegral_finsetSum' _ fun r _ => by
        by_cases hr : m.host r = m.sender
        · simp_rw [ite_eq_left hr]; exact aemeasurable_const
        · simp_rw [ite_eq_right hr]
          exact (measurable_const.mul ((measurable_missedSumSG hSm hGm r
            ((measurable_blindMissCutoff m f ℓ r J).add measurable_const)).min
            measurable_const)).comp_aemeasurable hm,
      ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
    by_cases hr : m.host r = m.sender
    · simp [hr]
    · simp_rw [ite_eq_right hr]
      exact hblind r hr ℓ T J hℓ hJ_lo (hJT_blind r)
  have hmg : AEMeasurable (fun ω => cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main
      C_exc ded M_unpl_rate J₀ J₁ J T (D ω)) P :=
    (measurable_cplGaugeObs m f hR c hu1 M hwd0 hSm hGm K_sync K_main C_exc ded M_unpl_rate
      J₀ J₁ J T).comp_aemeasurable hm
  have hmb : AEMeasurable (fun ω => base (D ω)) P := hm_base.comp_aemeasurable hm
  have hmbc : AEMeasurable (fun ω => base (D ω) + curvAvg (D ω)) P :=
    (hm_base.add hm_curv).comp_aemeasurable hm
  have hmbf : AEMeasurable (fun ω => base (D ω) + fireAvg (D ω)) P :=
    (hm_base.add hm_fire).comp_aemeasurable hm
  have hlhs_eq : (∫⁻ ω, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
        M_unpl_rate J₀ J₁ J T (D ω) ∂P)
      + (∫⁻ ω, cplLocalObs m f ((c.missed : ℝ) - ded) nBlk (D ω) ∂P)
      = (∫⁻ ω, base (D ω) ∂P) + (∫⁻ ω, curvAvg (D ω) ∂P) + (∫⁻ ω, lowAvg (D ω) ∂P) := by
    rw [← lintegral_add_left' hmg]
    simp_rw [hsplit_lhs]
    rw [lintegral_add_left' hmbc, lintegral_add_left' hmb]
  have hrhs_eq : ∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
        M_unpl_rate J₀ J₁ J T nBlk (D ω) ∂P
      = (∫⁻ ω, base (D ω) ∂P) + (∫⁻ ω, fireAvg (D ω) ∂P) + (∫⁻ ω, blmAvg (D ω) ∂P) := by
    simp_rw [hsplit_rhs]
    rw [lintegral_add_left' hmbf, lintegral_add_left' hmb]
  rw [hlhs_eq, hrhs_eq]
  exact (add_le_add (add_le_add le_rfl hcurv_le) hlow_le).trans_eq (by ac_rfl)

/-- Shared Reverse-Fatou upper bound for `cplAccruedObs n / T n` (used by BOTH Branch 2
and Branch 3!). -/
theorem cplAccruedObs_limsup_le [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u C_cap C_lvl ℓ : ℝ} {M : ℕ}
    {Msg : Type} {σ : Solution H R Msg}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hCcap : 0 ≤ C_cap) (hℓ : 0 < ℓ) (hM : 1 ≤ M)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h' : H, |d.offset h'| ≤ f.offsetRange))
    {p : CoupledParam R}
    {K_sync K_main C_exc ded M_unpl_rate : ℝ}
    (hKs : 0 ≤ K_sync) (hKm : 0 ≤ K_main) (hCe : 0 ≤ C_exc) (hded : 0 ≤ ded)
    (hMun : 0 ≤ M_unpl_rate)
    (hwd0 : ∀ r, 0 ≤ p.wDist r) (hwb0 : ∀ r, 0 ≤ p.wBlind r)
    (hwM_rem : ∀ r, p.wDist r + p.wBlind r + ded ≤ effMissedWeight m c C_lvl u)
    (hwM_loc : ded ≤ (c.missed : ℝ))
    {J₀ padJ M_eff : ℕ} (hMle : M ≤ M_eff)
    (hJ₀_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J₀ : ℝ) * ℓ)
    (hJT_blind : ∀ n (r : Fin R),
      ((J₀ + n + 1 + padJ : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + 2 * f.totalRoundTrip m.sender (m.host r)
        + 4 * (Real.exp m.clockTolerance / m.rate)
      < (((J₀ + n + 1 + padJ) + M_eff : ℕ) : ℝ) * ℓ + maxHostRtt m f
          + Real.exp m.clockTolerance / m.rate + 1) :
    let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
    let J : ℕ → ℕ := fun n => J₁ n + padJ
    let T : ℕ → ℝ := fun n => ((J n + M_eff : ℕ) : ℝ) * ℓ + maxHostRtt m f
      + Real.exp m.clockTolerance / m.rate + 1
    let nBlk : Fin R → ℕ → ℕ := fun r n =>
      ⌊(T n - allStartMax m f hR) * (m.rate * Real.exp (-m.clockTolerance))
        / (m.devBlockSize (some (m.device r)) : ℝ)⌋₊
    limsup (fun n => ∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
        M_unpl_rate J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω) / ENNReal.ofReal (T n) ∂P) atTop
      ≤ σ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
  classical
  dsimp only
  have hprob := hD.prob
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set ρ_lo := m.rate * Real.exp (-m.clockTolerance)
  set Rtt_max := maxHostRtt m f
  let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
  let J : ℕ → ℕ := fun n => J₁ n + padJ
  let T : ℕ → ℝ := fun n => ((J n + M_eff : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
  let nBlk : Fin R → ℕ → ℕ := fun r n =>
    ⌊(T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ)⌋₊
  let K_ub : ℕ → ℝ := fun n =>
    1 + m.rate * Real.exp m.clockTolerance * ((J n : ℝ) * ℓ + Rtt_max + t0)
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have hrhi_nn : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hBposR : ∀ r : Fin R, (0 : ℝ) < (m.devBlockSize (some (m.device r)) : ℝ) := fun r => by
    exact_mod_cast m.devBlockSize_pos (some (m.device r))
  obtain ⟨hT_tendsto, _, hJ_ratio, _, _, _, _⟩ :=
    cpl_grid_schedule_limits (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR ⟨0, hR⟩) J₀ padJ M_eff hJ₀_lo ht0_nn hRtt_pos hΔ₀
      (f.roundTrip_pos m.sender (m.host ⟨0, hR⟩)).le
      (f.totalRoundTrip_pos m.sender (m.host ⟨0, hR⟩)).le
  have hT_gt_t0 : ∀ n, t0 + 1 < T n := fun n => by
    have h1 : (J₀ : ℝ) * ℓ ≤ ((J n + M_eff : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show J₀ ≤ J n + M_eff by dsimp only [J, J₁]; omega)) hℓ.le
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by linarith [hT_gt_t0 n]
  have hJT_cell : ∀ n r, ((J n + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + Δ₀ < T n := by
    intro n r
    have h1 : ((J n + M : ℕ) : ℝ) * ℓ ≤ ((J n + M_eff : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hMle (J n)) hℓ.le
    have h2 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    dsimp only [T]; linarith
  have hnBlk_le : ∀ n r, t0 + ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo
      ≤ T n := fun n r => by
    have hfl : (nBlk r n : ℝ) ≤ (T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ) :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith [hT_gt_t0 n]) hρlo.le) (hBposR r).le)
    have hmul : (nBlk r n : ℝ) * (m.devBlockSize (some (m.device r)) : ℝ) ≤ (T n - t0) * ρ_lo :=
      (le_div_iff₀ (hBposR r)).mp hfl
    have hdiv : ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo ≤ T n - t0 := by
      rw [Nat.cast_mul]; exact (div_le_iff₀ hρlo).mpr hmul
    linarith
  set maxWb : ℝ := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ p.wBlind
  have hmaxWb_nn : 0 ≤ maxWb := (hwb0 ⟨0, hR⟩).trans (Finset.le_sup' p.wBlind (Finset.mem_univ _))
  set B_fac : ℝ := m.rate * Real.exp m.clockTolerance * (1 + t0) + 1
  have hBfac_nn : 0 ≤ B_fac := add_nonneg (mul_nonneg hrhi_nn (by linarith)) zero_le_one
  set M_r : ℝ := C_lvl * (1 + t0 + Δ₀) + C_cap / ℓ + C_lvl + maxWb * B_fac
    + ((c.missed : ℝ) - ded) * ρ_lo
  have hMr_nn : 0 ≤ M_r :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC (by linarith))
      (div_nonneg hCcap hℓ.le)) hC) (mul_nonneg hmaxWb_nn hBfac_nn))
      (mul_nonneg (sub_nonneg.mpr hwM_loc) hρlo.le)
  set M_bd : ℝ := (K_sync + (K_main + C_exc) + M_unpl_rate) * (1 + t0 + Δ₀) + M_r + 1
  have hMbd_nn : 0 ≤ M_bd :=
    add_nonneg (add_nonneg (mul_nonneg (add_nonneg (add_nonneg hKs (add_nonneg hKm hCe)) hMun)
      (by linarith)) hMr_nn) zero_le_one
  have hM_bound : ∀ n ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
        M_unpl_rate J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω) / ENNReal.ofReal (T n)
      ≤ ENNReal.ofReal M_bd := by
    intro n ω
    have hTn : 1 < T n := hT_pos n
    have hTn0 : 0 < T n := zero_lt_one.trans hTn
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hTn0).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hMbd_nn]
    have hT1 : T n + t0 + Δ₀ ≤ (1 + t0 + Δ₀) * T n := by nlinarith
    have hJ_le_T : (J n : ℝ) * ℓ ≤ T n := by
      have h1 : (J n : ℝ) * ℓ ≤ ((J n + M_eff : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M_eff) hℓ.le
      dsimp only [T]; linarith
    have hJ_div : (J n : ℝ) ≤ T n / ℓ := (le_div_iff₀ hℓ).mpr hJ_le_T
    have hJ1_le : ((J₁ n - J₀ : ℕ) : ℝ) * ℓ ≤ T n := by
      have h1 : ((J₁ n - J₀ : ℕ) : ℝ) ≤ (J n : ℝ) := by
        exact_mod_cast (show J₁ n - J₀ ≤ J n by dsimp only [J, J₁]; omega)
      nlinarith
    unfold cplAccruedObs
    dsimp only
    have h1 : min (cplFrameCapSyncSG m f c K_sync S G (T n) (D ω))
          (ENNReal.ofReal (K_sync * (T n + t0 + Δ₀)))
        ≤ ENNReal.ofReal (K_sync * (1 + t0 + Δ₀) * T n) :=
      (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hT1 hKs).trans_eq (by ring)))
    have h2 : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, min (frameCapLvlSG m f c K_main S G r (T n) (D ω)
            + frameExcessLvlSG m f c K_main C_exc S G r (T n) (D ω))
            (ENNReal.ofReal ((K_main + C_exc) * (T n + t0 + Δ₀)))
        ≤ ENNReal.ofReal ((K_main + C_exc) * (1 + t0 + Δ₀) * T n) := by
      calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal ((K_main + C_exc) * (1 + t0 + Δ₀)
          * T n) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal
                ((mul_le_mul_of_nonneg_left hT1 (add_nonneg hKm hCe)).trans_eq (by ring)))) _
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
    have h3 : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r n) (D ω)
           else
             min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
               * missedSumSG S G r (fun d' => outSampleFromM m f d' r
                   ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)) + 1) (D ω))
               (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
             + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n) (D ω)
             + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)
             + ENNReal.ofReal (p.wBlind r)
                 * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d' + 1) (D ω))
                     (ENNReal.ofReal (blindMissedCap m (T n) t0)))
        ≤ ENNReal.ofReal (M_r * T n) := by
      calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (M_r * T n) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
            by_cases hr : m.host r = m.sender
            · rw [ite_eq_left hr]
              refine (localHorizonObs_le_cap m f ((c.missed : ℝ) - ded) r (nBlk r n) (D ω)).trans ?_
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ← ENNReal.ofReal_mul (sub_nonneg.mpr hwM_loc)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1' : ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ)
                  ≤ ρ_lo * T n := by
                have hdiv : ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo
                    ≤ T n := by
                  linarith [hnBlk_le n r]
                exact ((div_le_iff₀ hρlo).mp hdiv).trans_eq (by ring)
              rw [Nat.cast_mul] at h1'
              have hloc1 : ((c.missed : ℝ) - ded) * ((nBlk r n : ℝ)
                  * (m.devBlockSize (some (m.device r)) : ℝ))
                  ≤ ((c.missed : ℝ) - ded) * ρ_lo * T n :=
                (mul_le_mul_of_nonneg_left h1' (sub_nonneg.mpr hwM_loc)).trans_eq (by ring)
              have hrest : 0 ≤ (C_lvl * (1 + t0 + Δ₀) + C_cap / ℓ + C_lvl + maxWb * B_fac) * T n :=
                mul_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC (by linarith))
                  (div_nonneg hCcap hℓ.le)) hC) (mul_nonneg hmaxWb_nn hBfac_nn)) hTn0.le
              dsimp only [M_r]; linarith
            · rw [ite_eq_right hr]
              have ha : min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                    * missedSumSG S G r (fun d' => outSampleFromM m f d' r
                        ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)) + 1) (D ω))
                    (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
                  ≤ ENNReal.ofReal (C_lvl * (1 + t0 + Δ₀) * T n) :=
                (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal
                  ((mul_le_mul_of_nonneg_left hT1 hC).trans_eq (by ring)))
              have hb : fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n)
                  (D ω)
                  ≤ ENNReal.ofReal ((C_cap / ℓ) * T n) := by
                unfold fireCapSumSG
                calc _ ≤ ∑ _ ∈ Finset.range (J n), ENNReal.ofReal C_cap :=
                      Finset.sum_le_sum fun _ _ => min_le_left _ _
                  _ = ENNReal.ofReal ((J n : ℝ) * C_cap) := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                  _ ≤ _ := ENNReal.ofReal_le_ofReal (by
                      have := mul_le_mul_of_nonneg_right hJ_div hCcap
                      linarith [show T n / ℓ * C_cap = (C_cap / ℓ) * T n by ring])
              have hc : tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                    (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                    u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)
                  ≤ ENNReal.ofReal (C_lvl * T n) :=
                (tiltedUnreadyDeficitSG_le_cap m f _ _ (hwd0 r) c.discontinuities.coe_nonneg
                  hC hℓ.le hu0 hu1 M p.kBlind r S J₀ (J₁ n) (D ω)).trans
                  (ENNReal.ofReal_le_ofReal (by nlinarith))
              have hd' : ENNReal.ofReal (p.wBlind r)
                    * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d' + 1) (D ω))
                        (ENNReal.ofReal (blindMissedCap m (T n) t0))
                  ≤ ENNReal.ofReal (maxWb * B_fac * T n) := by
                refine (mul_le_mul_right (min_le_right _ _) _).trans ?_
                rw [← ENNReal.ofReal_mul (hwb0 r)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hwb_le : p.wBlind r ≤ maxWb := Finset.le_sup' p.wBlind (Finset.mem_univ r)
                have hbmc : blindMissedCap m (T n) t0 ≤ B_fac * T n := by
                  unfold blindMissedCap; dsimp only [B_fac]
                  have h1 : T n + t0 ≤ (1 + t0) * T n := by nlinarith
                  have h2 := mul_le_mul_of_nonneg_left h1 hrhi_nn
                  linarith
                have hbmc_nn : 0 ≤ blindMissedCap m (T n) t0 :=
                  blindMissedCap_nonneg m (by linarith)
                calc p.wBlind r * blindMissedCap m (T n) t0
                    ≤ maxWb * (B_fac * T n) := mul_le_mul hwb_le hbmc hbmc_nn hmaxWb_nn
                  _ = maxWb * B_fac * T n := by ring
              have hnn_a : 0 ≤ C_lvl * (1 + t0 + Δ₀) * T n :=
                mul_nonneg (mul_nonneg hC (by linarith)) hTn0.le
              have hnn_b : 0 ≤ (C_cap / ℓ) * T n := mul_nonneg (div_nonneg hCcap hℓ.le) hTn0.le
              have hnn_c : 0 ≤ C_lvl * T n := mul_nonneg hC hTn0.le
              have hnn_d : 0 ≤ maxWb * B_fac * T n :=
                mul_nonneg (mul_nonneg hmaxWb_nn hBfac_nn) hTn0.le
              calc _ ≤ ENNReal.ofReal (C_lvl * (1 + t0 + Δ₀) * T n)
                      + ENNReal.ofReal ((C_cap / ℓ) * T n) + ENNReal.ofReal (C_lvl * T n)
                      + ENNReal.ofReal (maxWb * B_fac * T n) :=
                    add_le_add (add_le_add (add_le_add ha hb) hc) hd'
                _ = ENNReal.ofReal ((C_lvl * (1 + t0 + Δ₀) + C_cap / ℓ + C_lvl
                      + maxWb * B_fac) * T n) := by
                    rw [← ENNReal.ofReal_add hnn_a hnn_b,
                      ← ENNReal.ofReal_add (add_nonneg hnn_a hnn_b) hnn_c,
                      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn_a hnn_b) hnn_c) hnn_d]
                    congr 1; ring
                _ ≤ ENNReal.ofReal (M_r * T n) := ENNReal.ofReal_le_ofReal (by
                    have : 0 ≤ ((c.missed : ℝ) - ded) * ρ_lo * T n :=
                      mul_nonneg (mul_nonneg (sub_nonneg.mpr hwM_loc) hρlo.le) hTn0.le
                    dsimp only [M_r]; linarith)
        _ = ENNReal.ofReal (M_r * T n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
    have h4 : min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r
            (fun d' => outSampleFromM m f d' r ((J n : ℝ) * ℓ
                + f.roundTrip m.sender (m.host r))) (D ω)))
          (ENNReal.ofReal (M_unpl_rate * (T n + t0 + Δ₀)))
        ≤ ENNReal.ofReal (M_unpl_rate * (1 + t0 + Δ₀) * T n) :=
      (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hT1 hMun).trans_eq (by ring)))
    have hnn1 : 0 ≤ K_sync * (1 + t0 + Δ₀) * T n :=
      mul_nonneg (mul_nonneg hKs (by linarith)) hTn0.le
    have hnn2 : 0 ≤ (K_main + C_exc) * (1 + t0 + Δ₀) * T n :=
      mul_nonneg (mul_nonneg (add_nonneg hKm hCe) (by linarith)) hTn0.le
    have hnn3 : 0 ≤ M_r * T n := mul_nonneg hMr_nn hTn0.le
    have hnn4 : 0 ≤ M_unpl_rate * (1 + t0 + Δ₀) * T n :=
      mul_nonneg (mul_nonneg hMun (by linarith)) hTn0.le
    calc _ ≤ ENNReal.ofReal (K_sync * (1 + t0 + Δ₀) * T n)
          + ENNReal.ofReal ((K_main + C_exc) * (1 + t0 + Δ₀) * T n)
          + ENNReal.ofReal (M_r * T n)
          + ENNReal.ofReal (M_unpl_rate * (1 + t0 + Δ₀) * T n) :=
          add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ = ENNReal.ofReal ((K_sync * (1 + t0 + Δ₀) + (K_main + C_exc) * (1 + t0 + Δ₀) + M_r
            + M_unpl_rate * (1 + t0 + Δ₀)) * T n) := by
          rw [← ENNReal.ofReal_add hnn1 hnn2,
            ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3,
            ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4]
          congr 1; ring
      _ ≤ ENNReal.ofReal (M_bd * T n) :=
          ENNReal.ofReal_le_ofReal (by dsimp only [M_bd]; linarith)
  have hN_ae : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]; have hset : {ω | ¬ D ω ∉ N} = D ⁻¹' N := by ext ω; simp
    rw [hset]; exact hN0
  have hcost_ae : ∀ᵐ ω ∂P, ∀ n,
      cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
          M_unpl_rate J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω) / ENNReal.ofReal (T n)
        ≤ (world ω).accruedCost (σ.plays (world ω) lookahead) c (T n) / ENNReal.ofReal (T n)
          + ENNReal.ofReal (K_ub n * ℓ * C_lvl / T n) := by
    filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
    have hs := hD.shaped ω
    have hw_eq : world ω = drawWorld m f hex (D ω) hd := (hB ω).eq_drawWorld hex hd
    have hok := hNok (D ω) hd hs hNotN
    let costNum : ℝ → ℝ≥0∞ := fun t =>
      (c.sync : ℝ≥0∞) * (world ω).accruedFrames ((world ω).syncCost (σ.plays (world ω) lookahead)) t
        + (c.latency : ℝ≥0∞)
            * (world ω).accruedFrames ((world ω).latencyCost (σ.plays (world ω) lookahead)) t
        + (c.tracking : ℝ≥0∞)
            * (world ω).accruedFrames ((world ω).trackingCost (σ.plays (world ω) lookahead)) t
        + (c.missed : ℝ≥0∞) * (world ω).accruedOutputs (fun r k =>
            (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
        + (c.discontinuities : ℝ≥0∞) * (world ω).accruedOutputs (fun r k =>
            (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
    have hpt : ∀ n, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
          M_unpl_rate J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω) / ENNReal.ofReal (T n)
        ≤ costNum (T n) / ENNReal.ofReal (T n) + ENNReal.ofReal (K_ub n * ℓ * C_lvl / T n) := by
      intro n
      have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
      have hdrop : cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
            M_unpl_rate J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω)
          ≤ cplFrameCapSyncSG m f c K_sync S G (T n) (D ω)
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (frameCapLvlSG m f c K_main S G r (T n) (D ω)
                + frameExcessLvlSG m f c K_main C_exc S G r (T n) (D ω))
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if m.host r = m.sender then localHorizonObs m f ((c.missed : ℝ)
                    - ded) r (nBlk r n) (D ω)
                 else
                   min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                     * missedSumSG S G r (fun d' => outSampleFromM m f d' r
                         ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)) + 1) (D ω))
                     (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
                   + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n)
                       (D ω)
                   + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                       (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r)
                           (c.discontinuities : ℝ)
                       u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)
                   + ENNReal.ofReal (p.wBlind r)
                       * min (missedSumSG S G r (fun d' =>
                           blindMissCutoff m f ℓ r (J n) d' + 1) (D ω))
                           (ENNReal.ofReal (blindMissedCap m (T n) t0)))
            + min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r
                  (fun d' => outSampleFromM m f d' r ((J n : ℝ) * ℓ
                      + f.roundTrip m.sender (m.host r))) (D ω)))
                (ENNReal.ofReal (M_unpl_rate * (T n + t0 + Δ₀))) :=
        add_le_add (add_le_add (add_le_add (min_le_left _ _)
          (mul_le_mul_right (Finset.sum_le_sum fun r _ => min_le_left _ _) _)) le_rfl) le_rfl
      have hacc := coupled_obs_le_accrued (C_cap := C_cap) (K_sync := K_sync) (K_main := K_main)
        (C_exc := C_exc) (ded := ded) (M_unpl := M_unpl_rate * (T n + t0 + Δ₀)) hex hR hd hs σ
        lookahead c hu0 hu1 hC hℓ hKm hCe hded hM hok.1 hok.2.1 hok.2.2 hwd0 hwb0 hwM_rem
        hwM_loc (show J₀ ≤ J₁ n by dsimp only [J₁]; omega) (show J₁ n
            ≤ J n by dsimp only [J]; omega)
        hJ₀_lo (hJT_cell n) (hJT_blind n) (hnBlk_le n)
      dsimp only [costNum]
      rw [hw_eq]
      have hdiv := ENNReal.div_le_div_right (hdrop.trans hacc) (ENNReal.ofReal (T n))
      rwa [ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hTn0] at hdiv
    have hpart : ∀ t, costNum t
        ≤ (world ω).accruedCost (σ.plays (world ω) lookahead) c t := fun t => by
      dsimp only [costNum]
      unfold World.accruedCost
      exact add_le_add (add_le_add le_self_add le_rfl) le_rfl
    exact fun n => (hpt n).trans (add_le_add (ENNReal.div_le_div_right (hpart _) _) le_rfl)
  have herr_lim : Tendsto (fun n => ENNReal.ofReal (K_ub n * ℓ * C_lvl / T n))
      atTop (𝓝 (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hrew : ∀ n, K_ub n * ℓ * C_lvl / T n
        = (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) * ((J n : ℝ) * ℓ / T n)
          + ((1 + m.rate * Real.exp m.clockTolerance * (Rtt_max + t0)) * ℓ * C_lvl) / T n :=
            fun n => by
      have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      dsimp only [K_ub]; field_simp [hne]; ring
    simp_rw [hrew]
    simpa only [mul_one, add_zero] using
      (tendsto_const_nhds.mul hJ_ratio).add (tendsto_const_nhds.div_atTop hT_tendsto)
  have hrf := σ.limsup_lintegral_le_leastExpectedCost (c := c) hT_tendsto
    (M := ENNReal.ofReal M_bd) ENNReal.ofReal_ne_top hM_bound hcost_ae
  rwa [herr_lim.limsup_eq] at hrf

/-- Shared vanishing limit for the speaker-averaged causal 1-RTT blind-slack integral
(used by Branches 1, 2, and 3). -/
theorem cpl_blindSlack_avg_limsup_zero [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R)
    {ℓ : ℝ} {p : CoupledParam R} (hwb0 : ∀ r, 0 ≤ p.wBlind r)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    {J : ℕ → ℕ} {T : ℕ → ℝ}
    (hT_pos : ∀ n, 1 < T n)
    (hT_tendsto : Tendsto T atTop atTop)
    (hJ_ratio : Tendsto (fun n => (J n : ℝ) * ℓ / T n) atTop (𝓝 1)) :
    let t0 := allStartMax m f hR
    limsup (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then 0
         else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
           * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))) atTop
               ≤ 0 := by
  classical
  dsimp only
  have hprob := hD.prob
  set t0 := allStartMax m f hR
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hrf_r : ∀ r : Fin R, m.host r ≠ m.sender →
      limsup (fun n => (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
        * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n)) atTop ≤ 0 := by
    intro r _
    have hrew : ∀ n, (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
            * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n)
        = ∫⁻ ω, ENNReal.ofReal (p.wBlind r)
            * (blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) / ENNReal.ofReal (T n)) ∂P :=
              fun n => by
      have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
      rw [div_eq_mul_inv, ← lintegral_mul_const' _ _
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hTn0).ne')]
      exact lintegral_congr fun ω => by rw [div_eq_mul_inv, mul_assoc]
    simp_rw [hrew]
    set M_sl : ℝ := p.wBlind r * blindSlackRateCap m f r t0
    have hbd : ∀ n ω, ENNReal.ofReal (p.wBlind r)
          * (blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) / ENNReal.ofReal (T n))
        ≤ ENNReal.ofReal M_sl := fun n ω => by
      dsimp only [M_sl]
      rw [ENNReal.ofReal_mul (hwb0 r)]
      exact mul_le_mul_right (blindSlackSG_div_le m f ℓ S G r (J n) (hT_pos n) ht0_nn (D ω)) _
    have hae0 : ∀ᵐ ω ∂P, limsup (fun n => ENNReal.ofReal (p.wBlind r)
          * (blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) / ENNReal.ofReal (T n))) atTop ≤ 0 := by
      filter_upwards [hD.ae_regular] with ω hd
      have hlim0 := blindSlackSG_div_tendsto_zero (t0 := t0) S G r
        (fun n => zero_lt_one.trans (hT_pos n)) hT_tendsto hJ_ratio hd
      have hmul0 : Tendsto (fun n => ENNReal.ofReal (p.wBlind r)
            * (blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω)
                / ENNReal.ofReal (T n))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hlim0 (Or.inr ENNReal.ofReal_ne_top)
      rw [hmul0.limsup_eq]
    calc _ ≤ ∫⁻ _ω, (0 : ℝ≥0∞) ∂P :=
          limsup_lintegral_le_of_bounded (μ := P) (M := ENNReal.ofReal M_sl)
            ENNReal.ofReal_ne_top hbd hae0
      _ = 0 := lintegral_zero
  have hsum_ls : ∀ (S_f : Finset (Fin R)) (g : Fin R → ℕ → ℝ≥0∞),
      limsup (fun n => ∑ r ∈ S_f, g r n) atTop ≤ ∑ r ∈ S_f, limsup (g r) atTop := by
    intro S_f g; induction S_f using Finset.induction_on with
    | empty => simp
    | @insert r S_f hr ih =>
      simp_rw [Finset.sum_insert hr]
      exact (cpl_limsup_add_le _ _).trans (add_le_add le_rfl ih)
  have hmul_ls : ∀ (a : ℝ≥0∞) (u : ℕ → ℝ≥0∞), a ≠ ⊤ →
      limsup (fun n => a * u n) atTop ≤ a * limsup u atTop := fun a u ha => by
    rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
      ENNReal.mul_iInf (fun h => absurd h ha)]
    refine le_iInf fun k => iInf_le_of_le k ?_
    rw [ENNReal.mul_iSup]
    exact iSup_mono fun m => by rw [ENNReal.mul_iSup]
  calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, limsup (fun n =>
            if m.host r = m.sender then 0
            else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
              * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n)) atTop :=
          (hmul_ls _ _ (ENNReal.inv_ne_top.mpr hRne)).trans (mul_le_mul_right
              (hsum_ls Finset.univ _) _)
    _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, (0 : ℝ≥0∞) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
          by_cases hr : m.host r = m.sender
          · simp_rw [ite_eq_left hr]; simp
          · simp_rw [ite_eq_right hr]; exact hrf_r r hr
    _ = 0 := by simp

/-- Shared limit of the speaker-averaged causal 1-RTT blind-budget rate term. -/
theorem cpl_blindBudget_avg_tendsto [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (hR : 0 < R) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {p : CoupledParam R} (hα1 : p.αBlind < 1) (hwb0 : ∀ r, 0 ≤ p.wBlind r)
    {B_ceil : Fin R → ℕ → ℕ} {T : ℕ → ℝ}
    (hlim_Bceil : ∀ r : Fin R, Tendsto (fun n => (B_ceil r n : ℝ) / T n) atTop (𝓝 1)) :
    Tendsto (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then 0
      else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
        * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
      atTop (𝓝 ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)) := by
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.inv_ne_top.mpr hRne))
  refine tendsto_finsetSum Finset.univ fun r _ => ?_
  by_cases hr : m.host r = m.sender
  · simp_rw [ite_eq_left hr]
    have hb0 : blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r = 0 := by
      unfold blindBudgetRate blindBudgetRateAt; simp [hr]
    rw [hb0]; exact tendsto_const_nhds
  · simp_rw [ite_eq_right hr]
    have h1 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp (hlim_Bceil r))
      (Or.inr (blindBudgetRate_ne_top m f hu0 hu1 hα1 (hwb0 r) p.kBlind r))
    rw [ENNReal.ofReal_one, one_mul] at h1; exact h1.congr fun _ => rfl

/-- Fixed-grid Branch 3 lower bound (valid for any `σ`, `(S, G, N)`, and `CplBlindBound`,
covering BOTH `Compared` and `CodedCompared`!). -/
private theorem coupled_branch3_fixed_grid [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u C_lvl C_cap ℓ : ℝ} {M : ℕ}
    {Msg : Type} {σ : Solution H R Msg}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hCcap : 0 ≤ C_cap) (hℓ : 0 < ℓ) (hM : 1 ≤ M)
    (hℓ_rtt : ∀ r : Fin R, m.host r ≠ m.sender → ℓ ≤ f.roundTrip m.sender (m.host r))
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h' : H, |d.offset h'| ≤ f.offsetRange))
    {p : CoupledParam R}
    (hp : p.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
      (coupledUnplMissWeight m c u C_lvl))
    (hblind : CplBlindBound m f hR P D u p S G) :
    let ded := coupledUnplMissWeight m c u C_lvl p.lam
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      (if m.host r = m.sender then ENNReal.ofReal ((c.missed : ℝ) - ded) * rxXrunRateLower m f r
       else tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
         (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
         u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)
      ≤ σ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
        + (ENNReal.ofReal (dualQuadPen c p.lam + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
        + ENNReal.ofReal (6 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
  classical
  dsimp only
  have hprob := hD.prob
  have hm := hD.aemeasurable
  obtain ⟨hlam, hα1, hwd0, hwb0, hwM_rem, hwM_loc⟩ := hp
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set ρ_lo := m.rate * Real.exp (-m.clockTolerance)
  set Rtt_max := maxHostRtt m f
  set totRtt_max := maxTotalRtt m f
  set C_var0 := coupledVarCapAt m c u C_lvl 0 p.lam
  set C_eff := excessMult m.clockTolerance u * C_lvl
  set K_main := (R : ℝ) * C_eff
  set C_exc := (R : ℝ) * C_var0 * Real.exp (2 * m.clockTolerance) / (1 - u)
  set ded := coupledUnplMissWeight m c u C_lvl p.lam
  set Q_tilt := (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ)
  set L_thr := levelThreshold c m.targetLatency (K_main + C_exc) + 2 * Δ₀
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hCvar_nn : 0 ≤ C_var0 := coupledVarCapAt_nonneg m c hu1 hC le_rfl p.lam
  have hCeff_nn : 0 ≤ C_eff :=
    mul_nonneg (zero_lt_one.trans (one_lt_excessMult m.clockTolerance hu1)).le hC
  have hKmain_nn : 0 ≤ K_main := mul_nonneg hRpos.le hCeff_nn
  have hCexc_nn : 0 ≤ C_exc :=
    div_nonneg (mul_nonneg (mul_nonneg hRpos.le hCvar_nn) (Real.exp_pos _).le) h1u.le
  have hded_nn : 0 ≤ ded := coupledUnplMissWeight_nonneg m c hu1 hC p.lam
  have hQt_nn : 0 ≤ Q_tilt :=
    div_nonneg (Finset.sum_nonneg fun r _ => tiltQuadShift_nonneg c _) hRpos.le
  have hBposR : ∀ r : Fin R, (0 : ℝ) < (m.devBlockSize (some (m.device r)) : ℝ) := fun r => by
    exact_mod_cast m.devBlockSize_pos (some (m.device r))
  set J₀ : ℕ := ⌊(t0 + 2 * Rtt_max + Δ₀) / ℓ⌋₊ + 2
  set padJ : ℕ := ⌊(Rtt_max + Δ₀) / ℓ⌋₊ + 2
  set M_eff : ℕ := max M (⌊(2 * totRtt_max + 3 * Δ₀) / ℓ⌋₊ + 1)
  let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
  let J : ℕ → ℕ := fun n => J₁ n + padJ
  let T : ℕ → ℝ := fun n => ((J n + M_eff : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
  let nBlk : Fin R → ℕ → ℕ := fun r n =>
    ⌊(T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ)⌋₊
  let B_ceil : Fin R → ℕ → ℕ := fun r n =>
    ⌈(J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
      + f.totalRoundTrip m.sender (m.host r) + 2 * Δ₀ + t0⌉₊
  let K_ub : ℕ → ℝ := fun n =>
    1 + m.rate * Real.exp m.clockTolerance * ((J n : ℝ) * ℓ + Rtt_max + t0)
  have hJ₀_lo2 : t0 + 2 * Rtt_max + Δ₀ < (J₀ : ℝ) * ℓ := by
    have h1 : (t0 + 2 * Rtt_max + Δ₀) / ℓ < (J₀ : ℝ) := by
      dsimp only [J₀]; push_cast; linarith [Nat.lt_floor_add_one ((t0 + 2 * Rtt_max + Δ₀) / ℓ)]
    exact (div_lt_iff₀ hℓ).mp h1
  have hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ := by linarith
  have hJ_lo2 : ∀ n, t0 + 2 * Rtt_max + Δ₀ < (J n : ℝ) * ℓ := fun n => by
    have h1 : (J₀ : ℝ) * ℓ ≤ (J n : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show J₀
          ≤ J n by dsimp only [J, J₁]; omega)) hℓ.le
    linarith
  have hJ_lo : ∀ n, t0 + Δ₀ < (J n : ℝ) * ℓ := fun n => by linarith [hJ_lo2 n]
  obtain ⟨hT_tendsto, _, hJ_ratio, hlim_ratio, _, _, _⟩ :=
    cpl_grid_schedule_limits (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR ⟨0, hR⟩) J₀ padJ M_eff hJ₀_lo ht0_nn hRtt_pos hΔ₀
      (f.roundTrip_pos m.sender (m.host ⟨0, hR⟩)).le
      (f.totalRoundTrip_pos m.sender (m.host ⟨0, hR⟩)).le
  have hlim_blk : ∀ r : Fin R, Tendsto (fun n : ℕ => (nBlk r n : ℝ) / T n) atTop
      (𝓝 (ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ))) := fun r =>
    (cpl_grid_schedule_limits (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR r) J₀ padJ M_eff hJ₀_lo ht0_nn hRtt_pos hΔ₀
      (f.roundTrip_pos m.sender (m.host r)).le
      (f.totalRoundTrip_pos m.sender (m.host r)).le).2.2.2.2.1
  have hlim_Bceil : ∀ r : Fin R, Tendsto (fun n : ℕ => (B_ceil r n : ℝ) / T n) atTop (𝓝 1) :=
    fun r =>
    (cpl_grid_schedule_limits (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR r) J₀ padJ M_eff hJ₀_lo ht0_nn hRtt_pos hΔ₀
      (f.roundTrip_pos m.sender (m.host r)).le
      (f.totalRoundTrip_pos m.sender (m.host r)).le).2.2.2.2.2.1
  have hJ₁_J : ∀ n r, (J₁ n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + Δ₀ < (J n : ℝ) * ℓ := by
    intro n r
    have h1 : (Rtt_max + Δ₀) / ℓ < (padJ : ℝ) := by
      dsimp only [padJ]; push_cast; linarith [Nat.lt_floor_add_one ((Rtt_max + Δ₀) / ℓ)]
    have h2 : Rtt_max + Δ₀ < (padJ : ℝ) * ℓ := (div_lt_iff₀ hℓ).mp h1
    have h3 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    dsimp only [J]; push_cast; nlinarith
  have hJT_blind : ∀ n r, (J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
      + 2 * f.totalRoundTrip m.sender (m.host r) + 4 * Δ₀ < T n := by
    intro n r
    have hM1 : (2 * totRtt_max + 3 * Δ₀) / ℓ < (M_eff : ℝ) := by
      have hle : (⌊(2 * totRtt_max + 3 * Δ₀) / ℓ⌋₊ + 1 : ℕ) ≤ M_eff := le_max_right _ _
      have hcast : ((⌊(2 * totRtt_max + 3 * Δ₀) / ℓ⌋₊ + 1 : ℕ) : ℝ) ≤ (M_eff : ℝ) :=
        by exact_mod_cast hle
      push_cast at hcast; linarith [Nat.lt_floor_add_one ((2 * totRtt_max + 3 * Δ₀) / ℓ)]
    have hM2 : 2 * totRtt_max + 3 * Δ₀ < (M_eff : ℝ) * ℓ := (div_lt_iff₀ hℓ).mp hM1
    have h1 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    have h2 : f.totalRoundTrip m.sender (m.host r) ≤ totRtt_max := le_maxTotalRtt m f (m.host r)
    dsimp only [T]; push_cast; nlinarith
  have hT_gt_t0 : ∀ n, t0 + 1 < T n := fun n => by
    have h1 : (J₀ : ℝ) * ℓ ≤ ((J n + M_eff : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show J₀ ≤ J n + M_eff by dsimp only [J, J₁]; omega)) hℓ.le
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by linarith [hT_gt_t0 n]
  have hN_ae : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]; have hset : {ω | ¬ D ω ∉ N} = D ⁻¹' N := by ext ω; simp
    rw [hset]; exact hN0
  -- Startup remainder `Const3_fn : Draw H R → ℝ≥0∞` (finite everywhere, measurable):
  let Const3_fn : Draw H R → ℝ≥0∞ := fun d =>
    ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m (tiltedWeights c (p.lam r))
        (tiltedTarget c m.targetLatency (p.lam r)) C_lvl u) / (R : ℝ))
      + ∑ r : Fin R, ENNReal.ofReal C_var0 * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d
          + ENNReal.ofReal (L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
            + (3 / (1 - u)) * Δ₀ + 2 * t0))
  have hConst3_m : Measurable Const3_fn :=
    measurable_const.add (Finset.measurable_sum Finset.univ fun r _ =>
      measurable_const.mul ((measurable_const.mul (measurable_firstFramesSG hSm hGm r)).add
        measurable_const))
  let rem3 : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    min (Const3_fn (D ω) / ENNReal.ofReal (T n)) (ENNReal.ofReal C_lvl)
  have hrf_rem : limsup (fun n => ∫⁻ ω, rem3 n ω ∂P) atTop ≤ 0 := by
    have hrem_zero : ∀ᵐ ω ∂P, limsup (fun n => rem3 n ω) atTop ≤ 0 := by
      refine Eventually.of_forall fun ω => ?_
      have hfin : Const3_fn (D ω) ≠ ⊤ := by
        dsimp only [Const3_fn]
        refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.mpr fun r _ => ?_⟩
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨?_,
            ENNReal.ofReal_ne_top⟩)
        rw [firstFramesSG_eq]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
      have hlim : Tendsto (fun n => Const3_fn (D ω) / ENNReal.ofReal (T n)) atTop (𝓝 0) := by
        have hrew : ∀ n, Const3_fn (D ω) / ENNReal.ofReal (T n)
            = ENNReal.ofReal ((Const3_fn (D ω)).toReal / T n) := fun n => by
          rw [ENNReal.ofReal_div_of_pos (zero_lt_one.trans (hT_pos n)), ENNReal.ofReal_toReal hfin]
        simp_rw [hrew]; rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div_atTop hT_tendsto)
      rw [← hlim.limsup_eq]
      exact Filter.limsup_le_limsup (Eventually.of_forall fun n => min_le_left _ _)
        (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
        (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    calc limsup (fun n => ∫⁻ ω, rem3 n ω ∂P) atTop
        ≤ ∫⁻ _ω, (0 : ℝ≥0∞) ∂P :=
          limsup_lintegral_le_of_bounded (μ := P) (M := ENNReal.ofReal C_lvl)
            ENNReal.ofReal_ne_top (fun _ _ => min_le_right _ _) hrem_zero
      _ = 0 := lintegral_zero
  -- Shared Reverse-Fatou bounds on `cplAccruedObs` and `blindSlackSG`:
  have hrf_obs := cplAccruedObs_limsup_le (K_sync := C_var0) (K_main := K_main) (C_exc := C_exc)
    (ded := ded) (M_unpl_rate := (R : ℝ) * C_var0) hD hB hex hR hu0 hu1 hC hCcap hℓ hM hN0
    (fun d hd hs hnot =>
        ⟨(hNok d hd hs hnot).1, (hNok d hd hs hnot).2.2.1, (hNok d hd hs hnot).2.2.2⟩)
    hCvar_nn hKmain_nn hCexc_nn hded_nn (mul_nonneg hRpos.le hCvar_nn) hwd0 hwb0 hwM_rem hwM_loc
    (le_max_left M _) hJ₀_lo hJT_blind
  have hslack_lim := cpl_blindSlack_avg_limsup_zero hD hR hwb0 S G hT_pos hT_tendsto hJ_ratio
  -- Fixed-`n` integrated bound!
  let lhs3 : ℕ → ℝ≥0∞ := fun n =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then
        ENNReal.ofReal ((nBlk r n : ℝ) / T n)
          * (ENNReal.ofReal ((c.missed : ℝ) - ded)
              * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                  rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ)
                      / m.rate)))
      else
        ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
          * tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
              u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r
  have hlhs3_le : ∀ n, lhs3 n
      ≤ (∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main C_exc ded
            ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω)
            / ENNReal.ofReal (T n) ∂P)
        + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
            * ((T n + t0 + Δ₀) / T n))
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
               * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
               * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))
        + (∫⁻ ω, rem3 n ω ∂P)
        + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) := by
    intro n
    have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
    have hTn_ne : ENNReal.ofReal (T n) ≠ 0 := (ENNReal.ofReal_pos.mpr hTn0).ne'
    let K_r : Fin R → Draw H R → ℕ := fun r d' =>
      outSampleFromM m f d' r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
    -- Bound `lhs3 n * T n` by `∫⁻ cplLocalObs + ∫⁻ (1/R) ∑ remote tiltedCellObs`:
    have hlhs_int : lhs3 n * ENNReal.ofReal (T n)
        ≤ (∫⁻ ω, cplLocalObs m f ((c.missed : ℝ) - ded) (fun r => nBlk r n) (D ω) ∂P)
          + ∫⁻ ω, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else tiltedCellObs m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n) (D ω)) ∂P := by
      have hloc_eq : ∫⁻ ω, cplLocalObs m f ((c.missed : ℝ) - ded) (fun r => nBlk r n) (D ω) ∂P
          = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if m.host r = m.sender then
                ∫⁻ ω, localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r n) (D ω) ∂P else 0 := by
        unfold cplLocalObs
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne),
          lintegral_finsetSum' _ fun r _ => by
            by_cases hr : m.host r = m.sender
            · simp_rw [ite_eq_left hr]
              exact (measurable_localHorizonObs m f _ r (nBlk r n)).comp_aemeasurable hm
            · simp_rw [ite_eq_right hr]; exact aemeasurable_const]
        congr 1; refine Finset.sum_congr rfl fun r _ =>
            by by_cases hr : m.host r = m.sender <;> simp [hr]
      have hrem_eq : ∫⁻ ω, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else tiltedCellObs m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n) (D ω)) ∂P
          = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if m.host r = m.sender then 0
              else ∫⁻ ω, tiltedCellObs m f (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n) (D ω) ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne),
          lintegral_finsetSum' _ fun r _ => by
            by_cases hr : m.host r = m.sender
            · simp_rw [ite_eq_left hr]; exact aemeasurable_const
            · simp_rw [ite_eq_right hr]
              exact (measurable_tiltedCellObs m f _ _ (hwd0 r) c.discontinuities.coe_nonneg
                hu1 C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀
                    (J₁ n)).comp_aemeasurable hm]
        congr 1; refine Finset.sum_congr rfl fun r _ =>
            by by_cases hr : m.host r = m.sender <;> simp [hr]
      rw [hloc_eq, hrem_eq, ← mul_add, ← Finset.sum_add_distrib]
      dsimp only [lhs3]; rw [mul_assoc, Finset.sum_mul]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left hr, add_zero, local_horizon_expectation hD,
          ENNReal.ofReal_div_of_pos hTn0, ENNReal.ofReal_natCast, div_eq_mul_inv]
        set termL := ENNReal.ofReal ((c.missed : ℝ) - ded)
          * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
              rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ)
                  / m.rate))
        calc (nBlk r n : ℝ≥0∞) * (ENNReal.ofReal (T n))⁻¹ * termL * ENNReal.ofReal (T n)
            = (nBlk r n : ℝ≥0∞) * termL * ((ENNReal.ofReal (T n))⁻¹ * ENNReal.ofReal (T n)) :=
              by ring
          _ = (nBlk r n : ℝ≥0∞) * termL :=
              by rw [ENNReal.inv_mul_cancel hTn_ne ENNReal.ofReal_ne_top, mul_one]
          _ ≤ _ := le_of_eq (by dsimp only [termL]; ring)
      · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hr, zero_add,
          ENNReal.ofReal_div_of_pos hTn0, div_eq_mul_inv]
        set termR := tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
          u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r
        calc ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ) * (ENNReal.ofReal (T n))⁻¹ * termR
                * ENNReal.ofReal (T n)
            = ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ) * termR
                * ((ENNReal.ofReal (T n))⁻¹ * ENNReal.ofReal (T n)) := by ring
          _ = ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ) * termR := by
              rw [ENNReal.inv_mul_cancel hTn_ne ENNReal.ofReal_ne_top, mul_one]
          _ ≤ _ := lintegral_tiltedCellObs_ge hD _ _ (hwd0 r) c.discontinuities.coe_nonneg
              hu1 hℓ.le M p.kBlind hr J₀ (J₁ n)
    -- Pointwise a.e. packing into `cplGaugeObs`:
    have hpt_pack : ∀ᵐ ω ∂P,
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then 0
           else tiltedCellObs m f (tiltedWeights c (p.lam r))
             (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
             u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n) (D ω))
        ≤ cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main C_exc ded
            ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (D ω)
          + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
              * (T n + t0 + Δ₀))
          + rem3 n ω * ENNReal.ofReal (T n)
          + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := by
      filter_upwards [hD.ae_regular, hD.ae_jitterCount_int_all, hD.ae_txJitterCount_int_all,
          hD.ae_rxJitterCount_int_all, hN_ae] with ω hd hint htxint hrxint hNotN
      have hs := hD.shaped ω
      have hok := hNok (D ω) hd hs hNotN
      have hcap0_abs : |(D ω).captureAt f 0| ≤ t0 :=
        cpl_abs_captureAt_zero_le hR hd (hok.2.2.2 m.sender)
      have hout0_abs : ∀ r : Fin R, |(D ω).outAt f r 0| ≤ t0 := fun r =>
        (hd.abs_outAt_zero_le_speakerStartMax r (hok.2.2.2 (m.host r))).trans
          ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
            ((le_max_right _ _).trans (le_max_left _ _)))
      have hcap_blk : (D ω).captureAt f (m.devBlockSize none - 1) ≤ t0 :=
        (hd.captureAt_block0_le (hok.2.2.2 m.sender)).trans ((le_max_left _ _).trans
            (le_max_left _ _))
      have hpack_r : ∀ r : Fin R, m.host r ≠ m.sender →
          tiltedCellObs m f (tiltedWeights c (p.lam r)) (tiltedTarget c m.targetLatency (p.lam r))
              (p.wDist r) (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind
              r J₀ (J₁ n) (D ω)
          ≤ bufLevelSumSGTarget m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) C_lvl S G r (K_r r) (D ω)
            + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ (J n) (D ω)
            + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G (J n) (D ω)
            + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)
            + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := fun r hr => by
        have hp_r := tilted_sum_cells_packed_le hd (hD.split_swap ω) (S := S) (G := G)
          (tiltedWeights c (p.lam r)) (tiltedTarget c m.targetLatency (p.lam r))
          (wM := p.wDist r) (wD := (c.discontinuities : ℝ)) (C_cap := C_cap) (α_b := p.αBlind)
          (w_b := p.wBlind r) (M := M) (k₀ := p.kBlind) (r := r) (J₀ := J₀) (J₁ := J₁ n) (J := J n)
          (hwd0 r) c.discontinuities.coe_nonneg hC hℓ hu0 hu1 hr (K_r r)
          (show J₀ ≤ J₁ n by dsimp only [J₁]; omega) (show J₁ n ≤ J n by dsimp only [J]; omega)
          (by change _ + Δ₀ < _; linarith)
          (by change _ + Δ₀ < _; linarith [le_abs_self ((D ω).outAt f r 0), hout0_abs r])
          (by change Δ₀ < _; linarith) (hJ₁_J n r) (le_outAt_outSampleFromM hd r _)
        dsimp only at hp_r
        have hK_le : ((K_r r (D ω) : ℕ) : ℝ) ≤ K_ub n :=
          cpl_outSample_le_Kub hR hd r (hout0_abs r) (by linarith [hJ_lo n])
        have h5le : ENNReal.ofReal (5 * (K_r r (D ω) : ℝ) * ℓ * C_lvl)
            ≤ ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hℓ.le hC])
        unfold cplLowBufSG cplCurvesSumSG; dsimp only
        refine hp_r.trans ?_
        have hrew : ∀ a b c1 c2 c3 d e : ℝ≥0∞,
            a + b + c1 + c2 + c3 + d + e = a + b + (c1 + c2 + c3) + d + e :=
              fun _ _ _ _ _ _ _ => by ac_rfl
        rw [hrew]; exact add_le_add le_rfl h5le
      have hsync_min : cplFrameCapSyncSG m f c C_var0 S G (T n) (D ω)
          = min (cplFrameCapSyncSG m f c C_var0 S G (T n) (D ω))
              (ENNReal.ofReal (C_var0 * (T n + t0 + Δ₀))) :=
        (min_eq_left ((cplFrameCapSyncSG_le_cap hd c hCvar_nn
          (by linarith [le_abs_self ((D ω).captureAt f 0), hT_gt_t0 n]) S G).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (by linarith [neg_le_abs ((D ω).captureAt f 0)]) hCvar_nn)))).symm
      have hlvl_min : ∀ r : Fin R,
          frameCapLvlSG m f c K_main S G r (T n) (D ω)
            + frameExcessLvlSG m f c K_main C_exc S G r (T n) (D ω)
          = min (frameCapLvlSG m f c K_main S G r (T n) (D ω)
                + frameExcessLvlSG m f c K_main C_exc S G r (T n) (D ω))
              (ENNReal.ofReal ((K_main + C_exc) * (T n + t0 + Δ₀))) := fun r =>
        (min_eq_left ((cpl_frameLvl_le_cap hd c hKmain_nn hCexc_nn
          (by linarith [le_abs_self ((D ω).captureAt f 0), hT_gt_t0 n]) S G r).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (by linarith [neg_le_abs ((D ω).captureAt f 0)])
                (add_nonneg hKmain_nn hCexc_nn))))).symm
      have hfr := coupled_branch3_frame_bound hex hR hd hs hint htxint hrxint σ lookahead c
        hu0 hu1 hC hℓ hpos hframes hok.1 hok.2.1 hok.2.2.2 hlam (T := T n) (J := J n)
        (M_eff := M_eff) rfl (hJ_lo2 n)
      dsimp only at hfr
      have hsum_lvl : ∑ r : Fin R, (frameCapLvlSG m f c K_main S G r (T n) (D ω)
            + frameExcessLvlSG m f c K_main C_exc S G r (T n) (D ω))
          = ∑ r : Fin R, min (frameCapLvlSG m f c K_main S G r (T n) (D ω)
              + frameExcessLvlSG m f c K_main C_exc S G r (T n) (D ω))
              (ENNReal.ofReal ((K_main + C_exc) * (T n + t0 + Δ₀))) :=
        Finset.sum_congr rfl fun r _ => hlvl_min r
      dsimp only [K_main, C_exc, C_eff, C_var0, t0, Δ₀] at hsync_min hsum_lvl
      rw [hsync_min, hsum_lvl] at hfr
      have hlhs_cap : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else tiltedCellObs m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n) (D ω))
          ≤ ENNReal.ofReal C_lvl * ENNReal.ofReal (T n) := by
        have hJ1_le : ((J₁ n - J₀ : ℕ) : ℝ) * ℓ ≤ T n := by
          have h1 : ((J₁ n - J₀ : ℕ) : ℝ) ≤ ((J n + M_eff : ℕ) : ℝ) := by
            exact_mod_cast (show J₁ n - J₀ ≤ J n + M_eff by dsimp only [J, J₁]; omega)
          dsimp only [T]; nlinarith
        calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, (ENNReal.ofReal C_lvl * ENNReal.ofReal (T n)) := by
              refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
              by_cases hr : m.host r = m.sender
              · rw [ite_eq_left hr]; exact zero_le
              · rw [ite_eq_right hr]
                refine (tiltedCellObs_le_cap m f _ _ (hwd0 r) c.discontinuities.coe_nonneg
                  hC hℓ.le hu0 hu1 M p.kBlind r J₀ (J₁ n) (D ω)).trans ?_
                rw [← ENNReal.ofReal_mul hC]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
          _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
      have hrem_eq : min (Const3_fn (D ω)) (ENNReal.ofReal C_lvl * ENNReal.ofReal (T n))
          = rem3 n ω * ENNReal.ofReal (T n) := by
        dsimp only [rem3]
        rcases le_total (Const3_fn (D ω)) (ENNReal.ofReal C_lvl * ENNReal.ofReal (T n)) with h | h
        · have hdiv : Const3_fn (D ω) / ENNReal.ofReal (T n) ≤ ENNReal.ofReal C_lvl :=
            (ENNReal.div_le_iff hTn_ne ENNReal.ofReal_ne_top).mpr h
          rw [min_eq_left h, min_eq_left hdiv, ENNReal.div_mul_cancel hTn_ne ENNReal.ofReal_ne_top]
        · have hdiv : ENNReal.ofReal C_lvl ≤ Const3_fn (D ω) / ENNReal.ofReal (T n) :=
            (ENNReal.le_div_iff_mul_le (Or.inl hTn_ne) (Or.inl ENNReal.ofReal_ne_top)).mpr h
          rw [min_eq_right h, min_eq_right hdiv]
      have hpack_avg : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else tiltedCellObs m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n) (D ω))
          ≤ ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else bufLevelSumSGTarget m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) C_lvl S G r (K_r r) (D ω)))
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
                else cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ (J n) (D ω))
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
                else cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G (J n)
                    (D ω))
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
                else tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                  u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω))
            + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := by
        have hper : ∀ r : Fin R,
            (if m.host r = m.sender then 0
             else tiltedCellObs m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n) (D ω))
            ≤ (if m.host r = m.sender then 0
               else bufLevelSumSGTarget m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) C_lvl S G r (K_r r) (D ω))
              + (if m.host r = m.sender then 0
                 else cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ (J n) (D ω))
              + (if m.host r = m.sender then 0
                 else cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G
                     (J n) (D ω))
              + (if m.host r = m.sender then 0
                 else tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                   (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                   u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω))
              + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := fun r => by
          by_cases hr : m.host r = m.sender
          · simp [hr]
          · simp only [ite_eq_right hr]; exact hpack_r r hr
        have hs' := mul_le_mul_right
          (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper r) (R : ℝ≥0∞)⁻¹
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add, mul_add, mul_add, mul_add, ← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞),
          ENNReal.inv_mul_cancel hRne hRtop, one_mul] at hs'
        exact hs'
      have hcomb_rearr : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else tiltedCellObs m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n) (D ω))
          ≤ (cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main C_exc ded
                ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (D ω)
              + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
                  * (T n + t0 + Δ₀))
              + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl))
            + Const3_fn (D ω) := by
        have h1 := hpack_avg.trans (add_le_add (add_le_add (add_le_add (add_le_add hfr le_rfl)
          le_rfl) le_rfl) le_rfl)
        refine h1.trans_eq ?_
        have hsum_rem : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                * missedSumSG S G r (fun d' => K_r r d' + 1) (D ω))
                (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀))))
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ (J n) (D ω))
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G (J n)
                  (D ω))
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω))
            = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                  * missedSumSG S G r (fun d' => K_r r d' + 1) (D ω))
                  (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
                + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G (J n)
                    (D ω)
                + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ (J n) (D ω)
                + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                    (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                    u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)) := by
          rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun r _ => by
            by_cases hr : m.host r = m.sender
            · simp [hr]
            · simp only [ite_eq_right hr]; ac_rfl
        unfold cplGaugeObs
        dsimp only [Const3_fn, T, K_r, t0, Δ₀, Rtt_max, C_var0, C_eff, K_main, C_exc, ded,
          Q_tilt, L_thr] at hsum_rem ⊢
        rw [← hsum_rem]; ac_rfl
      exact (cpl_le_add_min_of_le hcomb_rearr hlhs_cap).trans_eq (by rw [hrem_eq]; ac_rfl)
    -- Integrate `hpt_pack`, apply `cplGaugeObs_add_local_lintegral_le`, and divide by `T n`!
    have hm_g : AEMeasurable (fun ω => cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main
        C_exc ded ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (D ω)) P :=
      (measurable_cplGaugeObs m f hR c (C_cap := C_cap) (C_lvl := C_lvl) (ℓ := ℓ) hu1 M hwd0 hSm
        hGm C_var0 K_main C_exc ded ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n)).comp_aemeasurable hm
    have hm_g1 : AEMeasurable (fun ω => cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main
        C_exc ded ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (D ω)
        + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
            * (T n + t0 + Δ₀))) P := hm_g.add aemeasurable_const
    have hm_rem3 : AEMeasurable (fun ω => rem3 n ω * ENNReal.ofReal (T n)) P :=
      (((hConst3_m.div_const _).min measurable_const).mul measurable_const).comp_aemeasurable hm
    have hm_g2 : AEMeasurable (fun ω => cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main
        C_exc ded ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (D ω)
        + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
            * (T n + t0 + Δ₀))
        + rem3 n ω * ENNReal.ofReal (T n)) P := hm_g1.add hm_rem3
    have hint_pack := lintegral_mono_ae hpt_pack
    rw [lintegral_add_left' hm_g2, lintegral_add_left' hm_g1, lintegral_add_left' hm_g,
      lintegral_const, lintegral_const, measure_univ, mul_one, mul_one] at hint_pack
    have hrepl := cplGaugeObs_add_local_lintegral_le (c := c) (C_cap := C_cap) (C_lvl := C_lvl)
      hD hex hR hu0 hu1 hℓ hM hℓ_rtt hframes hSm hGm hNm hN0
      (fun d hd hs hnot => ⟨(hNok d hd hs hnot).1, (hNok d hd hs hnot).2.1⟩)
      hwd0 hblind C_var0 K_main C_exc ded ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (fun r => nBlk r n)
      (hJ_lo n) (hJT_blind n)
    dsimp only at hrepl
    have hmul_T : lhs3 n * ENNReal.ofReal (T n)
        ≤ (∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main C_exc ded
              ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω) ∂P)
          + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
              * (T n + t0 + Δ₀))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else ENNReal.ofReal (B_ceil r n : ℝ)
                * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else ∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P)
          + (∫⁻ ω, rem3 n ω * ENNReal.ofReal (T n) ∂P)
          + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := by
      have h1 := hlhs_int.trans (add_le_add le_rfl hint_pack)
      calc lhs3 n * ENNReal.ofReal (T n)
          ≤ ((∫⁻ ω, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main C_exc ded
                ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (D ω) ∂P)
              + (∫⁻ ω, cplLocalObs m f ((c.missed : ℝ) - ded) (fun r => nBlk r n) (D ω) ∂P))
            + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
                * (T n + t0 + Δ₀))
            + (∫⁻ ω, rem3 n ω * ENNReal.ofReal (T n) ∂P)
            + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := h1.trans_eq (by ac_rfl)
        _ ≤ _ := (add_le_add (add_le_add (add_le_add hrepl le_rfl) le_rfl) le_rfl).trans_eq
              (by dsimp only [B_ceil, t0, Δ₀]; ac_rfl)
    have hdiv := ENNReal.div_le_div_right hmul_T (ENNReal.ofReal (T n))
    rw [ENNReal.mul_div_cancel_right hTn_ne ENNReal.ofReal_ne_top] at hdiv
    refine hdiv.trans_eq ?_
    simp only [ENNReal.add_div]
    have hd1 : (∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main C_exc ded
          ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (fun r =>
              nBlk r n) (D ω) ∂P) / ENNReal.ofReal (T n)
        = ∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main C_exc ded
          ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (fun r =>
              nBlk r n) (D ω) / ENNReal.ofReal (T n) ∂P := by
      simp_rw [div_eq_mul_inv]
      exact (lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hTn_ne)).symm
    have hd2 : ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
            * (T n + t0 + Δ₀)) / ENNReal.ofReal (T n)
        = ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
            * ((T n + t0 + Δ₀) / T n)) := by
      rw [← ENNReal.ofReal_div_of_pos hTn0, mul_div_assoc]
    have hd3 : ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else ENNReal.ofReal (B_ceil r n : ℝ)
              * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)) / ENNReal.ofReal (T n)
        = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
              * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r) := by
      rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun r _ => by
        by_cases hr : m.host r = m.sender
        · simp [hr]
        · rw [ite_eq_right hr, ite_eq_right hr, ENNReal.ofReal_div_of_pos hTn0, div_eq_mul_inv]
          ring
    have hd4 : ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else ∫⁻ ω, ENNReal.ofReal (p.wBlind r)
              * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P)) / ENNReal.ofReal (T n)
        = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
              * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n)) := by
      simp_rw [div_eq_mul_inv]; rw [mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun r _ => by by_cases hr : m.host r = m.sender <;> simp [hr]
    have hd5 : (∫⁻ ω, rem3 n ω * ENNReal.ofReal (T n) ∂P) / ENNReal.ofReal (T n)
        = ∫⁻ ω, rem3 n ω ∂P := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ENNReal.mul_div_cancel_right hTn_ne ENNReal.ofReal_ne_top]
    have hd6 : ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) / ENNReal.ofReal (T n)
        = ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) :=
      (ENNReal.ofReal_div_of_pos hTn0).symm
    rw [hd1, hd2, hd3, hd4, hd5, hd6]
  -- Pass `n → ∞`!
  have hlhs3_lim : Tendsto lhs3 atTop
      (𝓝 ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if m.host r = m.sender then ENNReal.ofReal ((c.missed : ℝ) - ded) * rxXrunRateLower m f r
        else tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
          u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.inv_ne_top.mpr hRne))
    refine tendsto_finsetSum Finset.univ fun r _ => ?_
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]
      have h1 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp (hlim_blk r))
        (Or.inr (cpl_rx_sum_fin m f ((c.missed : ℝ) - ded) r))
      have hlim_eq : ENNReal.ofReal (ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ))
          * (ENNReal.ofReal ((c.missed : ℝ) - ded)
              * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                  rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ)
                      / m.rate)))
          = ENNReal.ofReal ((c.missed : ℝ) - ded) * rxXrunRateLower m f r := by
        unfold rxXrunRateLower; dsimp only [ρ_lo]; ring
      rw [← hlim_eq]; exact h1.congr fun _ => rfl
    · simp_rw [ite_eq_right hr]
      have h1 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp hlim_ratio)
        (Or.inr (cpl_tiltedRemote_fin m f (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r)) (C_cap := C_cap) (α_b := p.αBlind)
          (w_b := p.wBlind r) (hwd0 r) c.discontinuities.coe_nonneg hC hℓ.le hu0 hu1
          M p.kBlind r))
      rw [ENNReal.ofReal_one, one_mul] at h1; exact h1.congr fun _ => rfl
  have hrate_lim : Tendsto (fun n => ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt
        + bridgeRateErr m c C_lvl u) * ((T n + t0 + Δ₀) / T n))) atTop
      (𝓝 (ENNReal.ofReal (dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hrew : ∀ n, (T n + t0 + Δ₀) / T n = 1 + (t0 + Δ₀) / T n := fun n => by
      have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      field_simp [hne]; ring
    simp_rw [hrew]
    have h1 : Tendsto (fun n => (1 : ℝ) + (t0 + Δ₀) / T n) atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := t0
            + Δ₀)).div_atTop hT_tendsto)
    simpa only [mul_one] using
      (tendsto_const_nhds (x := dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)).mul h1
  have hbb_lim := cpl_blindBudget_avg_tendsto m f hR hu0 hu1 hα1 hwb0 hlim_Bceil
  have hK5_lim : Tendsto (fun n => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop
      (𝓝 (ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hrew : ∀ n, 5 * K_ub n * ℓ * C_lvl / T n
        = (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) * ((J n : ℝ) * ℓ / T n)
          + (5 * (1 + m.rate * Real.exp m.clockTolerance * (Rtt_max + t0)) * ℓ * C_lvl) / T n :=
            fun n => by
      have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      dsimp only [K_ub]; field_simp [hne]; ring
    simp_rw [hrew]
    simpa only [mul_one, add_zero] using
      (tendsto_const_nhds.mul hJ_ratio).add (tendsto_const_nhds.div_atTop hT_tendsto)
  have h6_eq : ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl)
        + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl)
      = ENNReal.ofReal (6 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
    have h1 : 0 ≤ m.rate * Real.exp m.clockTolerance * ℓ * C_lvl :=
      mul_nonneg (mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hℓ.le) hC
    rw [← ENNReal.ofReal_add h1 (by linarith)]; congr 1; ring
  have hpen_split : ENNReal.ofReal (dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
      = ENNReal.ofReal (dualQuadPen c p.lam + Q_tilt)
          + ENNReal.ofReal (bridgeRateErr m c C_lvl u) :=
    ENNReal.ofReal_add (add_nonneg (dualQuadPen_nonneg c p.lam) hQt_nn)
        (bridgeRateErr_nonneg m c hC)
  calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _
      = limsup lhs3 atTop := hlhs3_lim.limsup_eq.symm
    _ ≤ limsup (fun n => (∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main
            C_exc ded ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω)
            / ENNReal.ofReal (T n) ∂P)
          + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
              * ((T n + t0 + Δ₀) / T n))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
                * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))
          + (∫⁻ ω, rem3 n ω ∂P)
          + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hlhs3_le)
          (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
          (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    _ ≤ (limsup (fun n => ∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G C_var0 K_main
            C_exc ded ((R : ℝ) * C_var0) J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω)
            / ENNReal.ofReal (T n) ∂P) atTop)
          + (limsup (fun n => ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt
              + bridgeRateErr m c C_lvl u) * ((T n + t0 + Δ₀) / T n))) atTop)
          + (limsup (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
                * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)) atTop)
          + (limsup (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))) atTop)
          + (limsup (fun n => ∫⁻ ω, rem3 n ω ∂P) atTop)
          + (limsup (fun n => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop) :=
        (cpl_limsup_add_le _ _).trans (add_le_add ((cpl_limsup_add_le _ _).trans (add_le_add
          ((cpl_limsup_add_le _ _).trans (add_le_add ((cpl_limsup_add_le _ _).trans (add_le_add
            (cpl_limsup_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    _ ≤ (σ.leastExpectedCost P world lookahead c
            + ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl))
          + ENNReal.ofReal (dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
          + 0 + 0
          + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
        rw [hrate_lim.limsup_eq, hbb_lim.limsup_eq, hK5_lim.limsup_eq]
        exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hrf_obs le_rfl) le_rfl)
          hslack_lim) hrf_rem) le_rfl
    _ = _ := by rw [hpen_split, add_zero, add_zero, ← h6_eq]; dsimp only [Q_tilt]; ac_rfl

/-- **Branch 3 per-parameter lower bound** (works for BOTH `Compared` and `CodedCompared`). -/
theorem coupled_branch3_param_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type} {σ : Solution H R Msg}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h' : H, |d.offset h'| ≤ f.offsetRange))
    {p : CoupledParam R}
    (hp : p.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
      (coupledUnplMissWeight m c u C_lvl))
    (hblind : CplBlindBound m f hR P D u p S G) :
    coupledStage23ForParam m f c ((c.missed : ℝ)
        - coupledUnplMissWeight m c u C_lvl p.lam) u C_lvl p
      ≤ σ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
  unfold coupledStage23ForParam
  dsimp only
  rw [tsub_le_iff_right]
  have hgl := cpl_remote_grid_limit m f c hR hu0 hu1 hC hpos hp.1 hp.2.2.1
    (wM_loc_eff := (c.missed : ℝ) - coupledUnplMissWeight m c u C_lvl p.lam)
    (scale := 1) (extra := 0)
    (rhs := σ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
      + (ENNReal.ofReal (dualQuadPen c p.lam + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ))
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r))
    (fun {ℓ C_cap M} hℓ hCcap hM hℓ_rtt => by
      simp only [zero_add, one_mul]
      exact coupled_branch3_fixed_grid hD hB hex hR hu0 hu1 hC hCcap hℓ hM hℓ_rtt hpos hframes
        hSm hGm hNm hN0 hNok hp hblind)
  simpa only [zero_add, one_mul] using hgl

end Unisono.Spec.StreamingWorld
