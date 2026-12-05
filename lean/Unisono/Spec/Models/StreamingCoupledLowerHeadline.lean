/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingCoupledLowerFinal

/-!
# Headline coupled multi-speaker end-to-end lower bounds

Completes the coupled lower-bound stack on top of `StreamingCoupledLowerFinal`:

* **Section 6E.3:** Branch 1 per-parameter lower bound (`coupled_branch1_param_lower_bound`),
  combining Stage-1 gauge-fiber Bayes asymmetry (`asymHorizonObs`) with causal 1-RTT blind loss
  and spliced disturbances at `lam = 0` with zero double-counting.
* **Section 6E.4:** Branch 2 gauge-fiber coupled lower bound (`coupled_branch2_param_lower_bound`
  and `coupled_coded_branch2_param_lower_bound`), simultaneously combining peer-graph Bayes
  asymmetry, cross-speaker `c.sync * varFin` Fenchel duality, spliced disturbances, and causal
  1-RTT blind loss for both uncoded (`Compared`) and erasure-coded (`CodedCompared`) solutions.
* **Section 6F:** Headline end-to-end coupled lower bounds
  (`Compared.coupled_end_to_end_lower_bound`, `Compared.coupled_end_to_end_combined_lower_bound`,
  `CodedCompared.coupled_end_to_end_lower_bound`,
  `CodedCompared.coupled_end_to_end_combined_lower_bound`) and direct-comparison `OptimalWithin` /
  `CodedOptimalWithin` corollaries (`coupledE2ECombinedFloor`, `coupledCodedE2ECombinedFloor`,
  `optimalWithin_of_upper_coupled_e2e`, `codedOptimalWithin_of_upper_coupled_e2e`).
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology CodedTransport
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf Tame)

variable {H : Type} {R : ℕ}

/-! ### Shared helpers for Sections 6E.3–6F -/

private theorem cpl_add_tsub_le {A B P R_rhs : ℝ≥0∞}
    (hA : A ≤ R_rhs) (hAB : A + B ≤ R_rhs + P) (hP : P ≠ ⊤) :
    A + (B - P) ≤ R_rhs := by
  rcases le_total B P with hBP | hPB
  · rw [tsub_eq_zero_of_le hBP, add_zero]; exact hA
  · have h1 : (A + (B - P)) + P ≤ R_rhs + P := by
      rw [add_assoc, tsub_add_cancel_of_le hPB]; exact hAB
    exact (ENNReal.add_le_add_iff_right hP).mp h1

private theorem measurable_cplGaugeShiftM_ext [DecidableEq H] (m : Told H R) (f : Member m) :
    Measurable fun q : Draw H R × (NonSender m → ℝ) =>
      q.1.gaugeShiftM m f (extendDelta m q.2) := by
  have hext : Measurable fun q : Draw H R × (NonSender m → ℝ) => extendDelta m q.2 :=
    measurable_pi_iff.mpr fun h => (measurable_extendDelta m h).comp measurable_snd
  exact (measurable_gaugeShiftM m f).comp (measurable_fst.prodMk hext)

private theorem measurable_cplGaugeShiftM_ext_at [DecidableEq H] (m : Told H R) (f : Member m)
    (d : Draw H R) :
    Measurable fun δ : NonSender m → ℝ => d.gaugeShiftM m f (extendDelta m δ) :=
  (measurable_cplGaugeShiftM_ext m f).comp ((measurable_const (a := d)).prodMk measurable_id)

private theorem interiorProb_le_one [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) :
    interiorProb m f ≤ 1 := by
  unfold interiorProb
  calc _
      ≤ ∏ _h : NonSender m, (1 : ℝ≥0∞) := by
        refine Finset.prod_le_prod fun h _ => ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos : 0 ≤ Real.exp m.clockTolerance * f.roundTrip m.sender h.1 / f.offsetRange :=
          div_nonneg (mul_nonneg (Real.exp_pos _).le (f.roundTrip_pos _ _).le) f.offsetRange_pos.le
        exact max_le zero_le_one (by linarith)
    _ = 1 := Finset.prod_const_one

private theorem interiorProb_ne_top [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) :
    interiorProb m f ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (interiorProb_le_one m f)

private theorem effMissedWeightE2E_le_effMissedWeight [Fintype H]
    (m : Told H R) (f : Member m) (c : Weights) {C_lvl u : ℝ} (hu1 : u < 1) :
    effMissedWeightE2E m f c C_lvl u ≤ effMissedWeight m c C_lvl u := by
  unfold effMissedWeightE2E effMissedWeight
  have hge : C_lvl ≤ e2eLevelCap m f c C_lvl := e2eLevelCap_ge m f c C_lvl
  have hsw : 0 ≤ syncMissWeight m f c u := syncMissWeight_nonneg m f c u
  have hbm : 0 ≤ bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance :=
    add_nonneg (bridgeMissCoeff_nonneg _ hu1) (Real.exp_pos _).le
  have hdiv : (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance) * C_lvl / m.rate
      ≤ (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
          * e2eLevelCap m f c C_lvl / m.rate :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hge hbm) m.rate_pos.le
  linarith

private theorem bayesAsymRisk_eq_zero_of_maxSyncFrameCost_zero [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) (hR : 0 < R)
    (hCs0 : maxSyncFrameCost m f c = 0) :
    bayesAsymRisk m f (syncWeights c) = 0 := by
  unfold bayesAsymRisk
  refine (lintegral_congr_ae (g := 0) ?_).trans lintegral_zero
  filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨hs, hp, hf⟩
  have hle := bayesAsymRiskAt_le_maxAsymFrameCost hs hp hf (syncWeights c) hR
  have hge := bayesAsymRiskAt_nonneg m f (syncWeights c) s
  change bayesAsymRiskAt m f (syncWeights c) s ≤ maxSyncFrameCost m f c at hle
  rw [hCs0] at hle
  rw [le_antisymm hle hge, ENNReal.ofReal_zero]; rfl

private theorem lintegral_interior_bayesAsymRiskAt_eq [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (c : Weights) (hR : 0 < R) :
    ∫⁻ ω, (interiorOffsets m f).indicator
        (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)) (D ω) ∂P
      = interiorProb m f * bayesAsymRisk m f (syncWeights c) := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  have hlaw_s : P.map (fun ω => (D ω).edgeSplits) = splitPrior m := cpl_splitPrior_map hD
  let S₀ : Set (Part H R) := {p | match p with | .split _ => true | _ => false}
  let S₁ : Set (Part H R) := {p | match p with | .offset _ => true | _ => false}
  have hdisj : Disjoint S₀ S₁ :=
    Set.disjoint_left.mpr fun p h0 h1 => by cases p <;> simp_all [S₀, S₁]
  have hind : IndepFun (fun ω => (D ω).edgeSplits) (fun ω => (D ω).offset) P := by
    have h1 := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      fun p => (measurable_part o p).comp_aemeasurable hm
    have hφ : Measurable fun (v : (p : S₀) → p.1.Val) (z : Edge H) => (v ⟨.split z, rfl⟩ : ℝ) :=
      measurable_pi_iff.mpr fun z => measurable_pi_apply (⟨.split z, rfl⟩ : S₀)
    have hψ : Measurable fun (v : (p : S₁) → p.1.Val) (h : H) => (v ⟨.offset h, rfl⟩ : ℝ) :=
      measurable_pi_iff.mpr fun h => measurable_pi_apply (⟨.offset h, rfl⟩ : S₁)
    exact h1.comp hφ hψ
  let Iθ : Set (H → ℝ) := {θ | ∀ h : NonSender m,
    |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
  have hIθ : MeasurableSet Iθ := by
    have : Iθ = ⋂ h : NonSender m, {θ : H → ℝ | |θ h.1|
        ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
      ext θ; simp [Iθ]
    rw [this]
    exact MeasurableSet.iInter fun h =>
      measurableSet_le (measurable_pi_apply h.1).abs measurable_const
  have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
    measurable_edgeSplits.comp_aemeasurable hm
  have hXθm : AEMeasurable (fun ω => (D ω).offset) P :=
    measurable_draw_offset.comp_aemeasurable hm
  have hprod : P.map (fun ω => ((D ω).edgeSplits, (D ω).offset))
      = (splitPrior m).prod (P.map fun ω => (D ω).offset) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXsm hXθm).mp hind, hlaw_s]
  have hrew : ∀ ω, (interiorOffsets m f).indicator
        (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)) (D ω)
      = (fun q : (Edge H → ℝ) × (H → ℝ) =>
          ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) q.1)
            * Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞) q.2)
        ((D ω).edgeSplits, (D ω).offset) := fun ω => by
    by_cases hmem : D ω ∈ interiorOffsets m f
    · have hmem' : (D ω).offset ∈ Iθ := hmem
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    · have hmem' : (D ω).offset ∉ Iθ := hmem
      simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  have haem1 := aemeasurable_bayesAsymRiskAt m f (syncWeights c) hR
  have haem2 : AEMeasurable (Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞)) (P.map fun ω => (D ω).offset) :=
    (measurable_const.indicator hIθ).aemeasurable
  have _ : IsProbabilityMeasure (P.map fun ω => (D ω).offset) :=
    (Measure.isProbabilityMeasure_map_iff hXθm).mpr hprob
  have hpair_aem : AEMeasurable
      (fun q : (Edge H → ℝ) × (H → ℝ) =>
        ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) q.1)
          * Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞) q.2)
      (P.map fun ω => ((D ω).edgeSplits, (D ω).offset)) := by
    rw [hprod]
    exact (haem1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (haem2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  simp_rw [hrew]
  rw [← lintegral_map' hpair_aem (hXsm.prodMk hXθm), hprod,
    lintegral_prod_mul haem1 haem2, lintegral_indicator_one hIθ,
    Measure.map_apply_of_aemeasurable hXθm hIθ]
  have hpre_eq : (fun ω => (D ω).offset) ⁻¹' Iθ = D ⁻¹' interiorOffsets m f := rfl
  rw [hpre_eq, hD.measure_interiorOffsets, mul_comm]; rfl

private theorem cpl_ae_null_on_fiber [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {N : Set (Draw H R)} (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0) :
    ∀ᵐ ω ∂P, D ω ∈ interiorOffsets m f →
      ∀ᵐ δ ∂(fiberMeasure m f (D ω).edgeSplits),
        (D ω).gaugeShift m f (extendDelta m δ) ∉ N := by
  have hm := hD.aemeasurable
  let Φ (g : Draw H R → ℝ≥0∞) (d : Draw H R) : ℝ≥0∞ :=
    (interiorOffsets m f).indicator
      (fun d => (fiberZ m f d.edgeSplits)⁻¹ * ∫⁻ δ,
        fiberWeight m f d.edgeSplits δ * g (d.gaugeShiftM m f (extendDelta m δ)) ∂volume) d
  have hΦ_meas : ∀ {g : Draw H R → ℝ≥0∞}, Measurable g → Measurable (Φ g) := fun hg => by
    have harg_w : Measurable fun q : Draw H R × (NonSender m → ℝ) => (q.1.edgeSplits, q.2) :=
      (measurable_edgeSplits.comp measurable_fst).prodMk measurable_snd
    have hbody_m := ((measurable_fiberWeight m f).comp harg_w).mul
      (hg.comp (measurable_cplGaugeShiftM_ext m f))
    have hZinv_m : Measurable fun d : Draw H R => (fiberZ m f d.edgeSplits)⁻¹ :=
      ((measurable_fiberZ m f).comp measurable_edgeSplits).inv
    exact (hZinv_m.mul hbody_m.lintegral_prod_right').indicator (measurableSet_interiorOffsets m f)
  have hΦ_eq : ∀ {g : Draw H R → ℝ≥0∞}, Measurable g → ∀ ω,
      Φ g (D ω) = (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, g (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits))
        (D ω) := fun {g} hg ω => by
    by_cases hmem : D ω ∈ interiorOffsets m f
    · simp only [Φ, Set.indicator_of_mem hmem, fiberMeasure, lintegral_smul_measure, smul_eq_mul]
      congr 1
      have harg_w : Measurable fun δ : NonSender m → ℝ => ((D ω).edgeSplits, δ) :=
        (measurable_const (a := (D ω).edgeSplits)).prodMk measurable_id
      have hfw_m := (measurable_fiberWeight m f).comp harg_w
      have hsh_m := hg.comp (measurable_cplGaugeShiftM_ext_at m f (D ω))
      have hrew : (fun δ => g ((D ω).gaugeShift m f (extendDelta m δ)))
          = fun δ => g ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
        funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
      rw [hrew]
      exact (lintegral_withDensity_eq_lintegral_mul volume hfw_m hsh_m).symm
    · simp only [Φ, Set.indicator_of_notMem hmem]
  have hind_m : Measurable (N.indicator (fun _ : Draw H R => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hNm
  have hN_fiber_zero : ∫⁻ ω, Φ (N.indicator (fun _ => (1 : ℝ≥0∞))) (D ω) ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    simp_rw [hΦ_eq hind_m]
    calc _ ≤ ∫⁻ ω, N.indicator (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P :=
          lintegral_gaugeFiber_le hD hind_m
      _ = P (D ⁻¹' N) := by
          rw [← lintegral_map' hind_m.aemeasurable hm]
          change ∫⁻ d, N.indicator (1 : Draw H R → ℝ≥0∞) d ∂(P.map D) = _
          rw [lintegral_indicator_one hNm, Measure.map_apply_of_aemeasurable hm hNm]
      _ = 0 := hN0
  have hzero := (lintegral_eq_zero_iff' ((hΦ_meas hind_m).comp_aemeasurable hm)).mp hN_fiber_zero
  filter_upwards [hzero] with ω hω hmem
  simp only [Function.comp_apply, Pi.zero_apply] at hω
  rw [hΦ_eq hind_m, Set.indicator_of_mem hmem] at hω
  have hmeas_ind : Measurable fun δ : NonSender m → ℝ =>
      N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).gaugeShift m f (extendDelta m δ)) := by
    have heq : (fun δ => N.indicator (fun _ => (1 : ℝ≥0∞))
          ((D ω).gaugeShift m f (extendDelta m δ)))
        = fun δ => N.indicator (fun _ => (1 : ℝ≥0∞))
          ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
      funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
    rw [heq]; exact hind_m.comp (measurable_cplGaugeShiftM_ext_at m f (D ω))
  filter_upwards [(lintegral_eq_zero_iff hmeas_ind).mp hω] with δ hδ hmemN
  rw [Set.indicator_of_mem hmemN] at hδ; exact one_ne_zero hδ

/-! ### 6E.3. Branch 1 per-parameter lower bound (`lam = 0` + causal 1-RTT blind loss) -/

/-- Branch-1 Stage-2/3 horizon observable (at `lam = 0`) combining `localHorizonObs` on local
speakers with `bufLevelSumSG + fireCapSumSG + tiltedUnreadyDeficitSG + wBlind * capped missed`
on remote speakers. -/
private def b1Stage23Obs [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (hR : 0 < R)
    (c : Weights) (u C_cap C_lvl ℓ : ℝ) (M : ℕ) (p : CoupledParam R)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (J₀ J₁ J : ℕ) (T : ℝ) (nBlk : Fin R → ℕ) (d : Draw H R) : ℝ≥0∞ :=
  let t0 := allStartMax m f hR
  let Δ₀ := Real.exp m.clockTolerance / m.rate
  let wM_loc := localMissedWeightE2E m f c u
  let K_r : Fin R → Draw H R → ℕ := fun r d' =>
    outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
    if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r) d
    else
      min (bufLevelSumSG m f c C_lvl S G r (K_r r) d) (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
        + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
        + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
            u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d
        + ENNReal.ofReal (p.wBlind r)
            * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                (ENNReal.ofReal (blindMissedCap m T t0))

private theorem measurable_b1Stage23Obs [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (hR : 0 < R) (c : Weights) {u C_cap C_lvl ℓ : ℝ} (hu1 : u < 1) (M : ℕ)
    {p : CoupledParam R} (hwd0 : ∀ r, 0 ≤ p.wDist r)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (J₀ J₁ J : ℕ) (T : ℝ) (nBlk : Fin R → ℕ) :
    Measurable (b1Stage23Obs m f hR c u C_cap C_lvl ℓ M p S G J₀ J₁ J T nBlk) := by
  unfold b1Stage23Obs; dsimp only
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
  by_cases hr : m.host r = m.sender
  · simp_rw [ite_eq_left hr]
    exact measurable_localHorizonObs m f _ r (nBlk r)
  · simp_rw [ite_eq_right hr]
    have hK : Measurable fun d' : Draw H R =>
        outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r)) :=
      measurable_outSampleFromM f r measurable_const
    exact ((((measurable_bufLevelSumSG m f c C_lvl hSm hGm r hK).min measurable_const).add
      (measurable_fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ)
        hSm hGm J)).add
      (measurable_tiltedUnreadyDeficitSG m f c m.targetLatency (hwd0 r)
        c.discontinuities.coe_nonneg hu1 C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r
        hSm J₀ J₁)).add
      (measurable_const.mul ((measurable_missedSumSG hSm hGm r
        ((measurable_blindMissCutoff m f ℓ r J).add measurable_const)).min measurable_const))

/-- Pointwise zero-double-counting bound for Branch 1: combines `asymHorizonObs` and
`b1Stage23Obs` against `w`'s true accrued cost at horizon `T`, with `O(K_ub * ℓ * C_lvl)`
additive grid error and zero missed-sample budget loss! -/
private theorem b1_asym_add_stage23_le_accrued [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u C_cap C_lvl ℓ T : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hplays : ∀ r k, σ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
    (hstep : σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    (htame : ∀ r : Fin R, Tame (d.outage m.sender (m.host r)))
    (hoff : ∀ h : H, |d.offset h| ≤ f.offsetRange)
    {p : CoupledParam R} (hwd0 : ∀ r, 0 ≤ p.wDist r) (hwb0 : ∀ r, 0 ≤ p.wBlind r)
    (hwM_rem : ∀ r, p.wDist r + p.wBlind r ≤ effMissedWeightE2E m f c C_lvl u)
    (hwM_loc0 : 0 ≤ localMissedWeightE2E m f c u)
    {J₀ J₁ J : ℕ} {nBlk : Fin R → ℕ} (hJ₀J₁ : J₀ ≤ J₁) (hJ₁J : J₁ ≤ J)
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
    let C_tot := e2eLevelCap m f c C_lvl
    let K_ub : ℝ := 1 + m.rate * Real.exp m.clockTolerance
      * ((J : ℝ) * ℓ + maxHostRtt m f + allStartMax m f hR)
    asymHorizonObs m f c u C_lvl ℓ S G J T d
      + b1Stage23Obs m f hR c u C_cap C_lvl ℓ M p S G J₀ J₁ J T nBlk d
      ≤ (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
        + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
        + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
        + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        + (c.discontinuities : ℝ≥0∞)
            * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
        + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + allStartMax m f hR)
            + bridgeConst m c C_tot u)
        + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
  classical
  dsimp only
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead
  set C_tot := e2eLevelCap m f c C_lvl
  set C_loc := localExcessCap m f c u
  set wM_s := syncMissWeight m f c u
  set wM_loc := localMissedWeightE2E m f c u
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set t0 := allStartMax m f hR
  let K_r : Fin R → Draw H R → ℕ := fun r d' =>
    outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  set K_ub : ℝ := 1 + m.rate * Real.exp m.clockTolerance * ((J : ℝ) * ℓ + maxHostRtt m f + t0)
  have hCtot_ge : C_lvl ≤ C_tot := e2eLevelCap_ge m f c C_lvl
  have hCtot_nn : 0 ≤ C_tot := hC.trans hCtot_ge
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have hT_pos : 0 < T := by
    have h0 := hJT_cell ⟨0, hR⟩
    have h1 : 0 ≤ ((J + M : ℕ) : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg _) hℓ.le
    linarith [f.roundTrip_pos m.sender (m.host ⟨0, hR⟩)]
  have hplays_fun : ∀ r, plays r = playsSG S G d r := fun r => funext (hplays r)
  have hsync_le : frameCapSyncSG m f c S G T d
      ≤ (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T := by
    unfold frameCapSyncSG World.accruedFrames
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => ?_
    have hcapM : d.captureAtM f n = w.source.capture n := Draw.captureAtM_eq hd n
    have hcapM1 : d.captureAtM f (n + 1) = w.source.capture (n + 1) := Draw.captureAtM_eq hd (n + 1)
    by_cases hcond : d.captureAtM f n < T
        ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome
    · rw [ite_eq_left hcond, hcapM, hcapM1, ite_eq_left (by rw [← hcapM]; exact hcond.1),
        ← mul_assoc]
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
      have htgt : w.target n = m.targetLatency := rfl
      rw [htgt] at hmod
      have hsync_eq : (syncWeights c).sync = c.sync ∧ (syncWeights c).tracking = 0 := ⟨rfl, rfl⟩
      rw [hsync_eq.1, hsync_eq.2, ENNReal.coe_zero, zero_mul, add_zero] at hmod
      exact hmod.symm.le
    · rw [ite_eq_right hcond]; exact zero_le
  have hper_r : ∀ r : Fin R,
      (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d
       else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
      + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d
      + (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r) d
         else
           min (bufLevelSumSG m f c C_lvl S G r (K_r r) d) (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
             + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
             + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d
             + ENNReal.ofReal (p.wBlind r)
                 * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                     (ENNReal.ofReal (blindMissedCap m T t0)))
      ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.latencyAt plays r n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.trackingAt plays r n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.missed : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T then
            (missedAt (plays r) k : ℝ≥0∞) else 0)
        + (c.discontinuities : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T then
            (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0) + bridgeConst m c C_tot u)
        + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
    intro r
    set Rtt := f.roundTrip m.sender (m.host r)
    set K := K_r r d
    have hout_abs : |d.outAt f r 0| ≤ t0 :=
      (hd.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
        ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
    have hout0_lt : d.outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
      have hJ₀J : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
      linarith [le_abs_self (d.outAt f r 0), f.roundTrip_pos m.sender (m.host r)]
    have hK_lt_T : d.outAt f r K < T := by
      have hkb := (outSampleFromM_bounds hd r hout0_lt).2.2.2
      have hJM : (J : ℝ) * ℓ ≤ ((J + M : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M) hℓ.le
      linarith [hJT_cell r]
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
    have hK1_lt : ∀ k < K + 1, d.outAt f r k < T := fun k hk => by
      have hle : d.outAt f r k ≤ d.outAt f r K :=
        (hd.deviceTime_strict (some (m.device r)) _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp hk) m.rate_pos.le)
      linarith
    have hM_tsum_K1 := hmiss_sum_le (K + 1) hK1_lt
    have hM_tsum_K := hmiss_sum_le K fun k hk => hK1_lt k (Nat.lt_succ_of_lt hk)
    have hms_le : missedSumSG S G r (K_r r) d
        ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
      rw [missedSumSG_eq_missedBefore, ← hplays_fun r]; exact hM_tsum_K
    by_cases hloc : m.host r = m.sender
    · rw [ite_eq_left hloc, ite_eq_left hloc]
      have hlvl_le : localFrameLvlSG m f c C_loc S G r T d
          ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.latencyAt plays r n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.trackingAt plays r n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
        unfold localFrameLvlSG
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
          ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        refine tsum_le_tsum fun n => ?_
        have hcapM : d.captureAtM f n = w.source.capture n := Draw.captureAtM_eq hd n
        have hcapM1 : d.captureAtM f (n + 1) = w.source.capture (n + 1) :=
          Draw.captureAtM_eq hd (n + 1)
        by_cases hcond : d.captureAtM f n < T
            ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome
        · rw [ite_eq_left hcond, hcapM, hcapM1]
          have hcT : w.source.capture n < T := by rw [← hcapM]; exact hcond.1
          rw [ite_eq_left hcT, ite_eq_left hcT]
          have houtM : d.outAtM f r = (w.speaker r).out := funext fun k => Draw.outAtM_eq hd r k
          have hpt_eq : w.playTime plays r n
              = Spec.playTime (d.outAtM f r) (playsSG S G d r) n := by
            unfold World.playTime; rw [houtM, hplays_fun r]
          obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp hcond.2
          have hlat_eq : w.latency plays r n = some (t₀ - w.source.capture n) := by
            unfold World.latency; rw [hpt_eq, ht₀]; rfl
          have hlatAt : w.latencyAt plays r n = ENNReal.ofReal (t₀ - w.source.capture n) := by
            unfold World.latencyAt; rw [hlat_eq]
          have htrkAt : w.trackingAt plays r n
              = ENNReal.ofReal ((t₀ - w.source.capture n - m.targetLatency) ^ 2) := by
            unfold World.trackingAt; rw [hlat_eq]; rfl
          rw [ht₀, Option.getD_some, hlatAt, htrkAt]
          have hlp_le : ENNReal.ofReal (min (levelPenalty c m.targetLatency 0
                (t₀ - w.source.capture n)) C_loc)
              ≤ (c.latency : ℝ≥0∞) * ENNReal.ofReal (t₀ - w.source.capture n)
                + (c.tracking : ℝ≥0∞)
                    * ENNReal.ofReal ((t₀ - w.source.capture n - m.targetLatency) ^ 2) := by
            refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
            unfold levelPenalty; rw [zero_add]
            refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
            · rw [ENNReal.ofReal_mul c.latency.coe_nonneg, ENNReal.ofReal_coe_nnreal]
            · rw [ENNReal.ofReal_mul c.tracking.coe_nonneg, ENNReal.ofReal_coe_nnreal]
          calc _ ≤ ((c.latency : ℝ≥0∞) * ENNReal.ofReal (t₀ - w.source.capture n)
                    + (c.tracking : ℝ≥0∞)
                        * ENNReal.ofReal ((t₀ - w.source.capture n - m.targetLatency) ^ 2))
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) :=
                mul_le_mul_left hlp_le _
            _ = _ := by ring
        · rw [ite_eq_right hcond]; exact zero_le
      have hloc_obs := localHorizonObs_le_accrued (wM_loc := wM_loc) hex hR hd hs σ lookahead
        (hoff (m.host r)) (hnT r)
      have hmiss_comb : ENNReal.ofReal wM_s + ENNReal.ofReal wM_loc = (c.missed : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add (syncMissWeight_nonneg m f c u) hwM_loc0,
          show wM_s + wM_loc = (c.missed : ℝ) by
            dsimp only [wM_s, wM_loc, localMissedWeightE2E]; ring,
          ENNReal.ofReal_coe_nnreal]
      calc _ ≤ ((c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                  w.latencyAt plays r n
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                  w.trackingAt plays r n
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
              + ENNReal.ofReal wM_s
                  * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
              + ENNReal.ofReal wM_loc
                  * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
            add_le_add (add_le_add hlvl_le (mul_le_mul_right hms_le _)) hloc_obs
        _ = (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.latencyAt plays r n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.trackingAt plays r n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (ENNReal.ofReal wM_s + ENNReal.ofReal wM_loc)
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
              ring
        _ = (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.latencyAt plays r n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.trackingAt plays r n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.missed : ℝ≥0∞)
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
              rw [hmiss_comb]
        _ ≤ _ := le_add_right (le_add_right le_self_add)
    · rw [ite_eq_right hloc, ite_eq_right hloc]
      have hM_tsum_T : (∑ k ∈ Finset.range (outSampleFromM m f d r T),
            (missedAt (plays r) k : ℝ≥0∞))
          ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
        calc _ = ∑ k ∈ Finset.range (outSampleFromM m f d r T),
                (if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
              Finset.sum_congr rfl fun k hk =>
                (ite_eq_left (outAt_lt_of_lt_outSampleFromM hd r T (Finset.mem_range.mp hk))).symm
          _ ≤ _ := sum_le_tsum _
      have hD_tsum_T : (∑ k ∈ Finset.range (outSampleFromM m f d r T),
            (discontinuityAt (plays r) k : ℝ≥0∞))
          ≤ ∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0 := by
        calc _ = ∑ k ∈ Finset.range (outSampleFromM m f d r T),
                (if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) :=
              Finset.sum_congr rfl fun k hk =>
                (ite_eq_left (outAt_lt_of_lt_outSampleFromM hd r T (Finset.mem_range.mp hk))).symm
          _ ≤ _ := sum_le_tsum _
      have h1 : bufLevelSumSG m f c C_tot S G r (K_r r) d
          ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.latencyAt plays r n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.trackingAt plays r n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate)
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0) + bridgeConst m c C_tot u) := by
        have hbr := sum_buf_level_le_accrued hex hd σ lookahead hu0 hu1 hCtot_nn hframes hstep
          hloc c hpos hK_lt_T.le
        rw [bufLevelSumSG_eq_finset hd c C_tot S G r]
        have hcongr : (∑ k ∈ Finset.range K,
              if d ∈ S r k then
                ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
                  * min (levelPenalty c m.targetLatency
                      (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                      (bufAtM m f d r k (G r k d))) C_tot) else 0)
            = ∑ k ∈ Finset.range K,
              if (plays r k).isSome then
                ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
                  * min (levelPenalty c m.targetLatency
                      (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                      (bufAtM m f d r k ((plays r k).getD 0))) C_tot) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hplays r k]; by_cases hS : d ∈ S r k <;> simp [playsSG, hS]
        rw [hcongr]
        refine hbr.trans ?_
        have hrate_le : ENNReal.ofReal (bridgeRateErr m c C_tot u * max (T - d.outAt f r 0) 0)
            ≤ ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (max_le (by linarith [neg_le_abs (d.outAt f r 0)]) (by linarith))
            (bridgeRateErr_nonneg m c hCtot_nn))
        have hmiss_le : ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate
              * (missedBefore (plays r) (K + 1) : ℝ))
            ≤ ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
          rw [ENNReal.ofReal_mul (div_nonneg
                (mul_nonneg (bridgeMissCoeff_nonneg _ hu1) hCtot_nn) m.rate_pos.le),
            ENNReal.ofReal_natCast]
          exact mul_le_mul_right hM_tsum_K1 _
        rw [ENNReal.ofReal_add (mul_nonneg (bridgeRateErr_nonneg m c hCtot_nn) (by linarith))
          (bridgeConst_nonneg m c hCtot_nn hu1), ← add_assoc]
        gcongr
      have h2 : fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
          ≤ ENNReal.ofReal (p.wDist r)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + (c.discontinuities : ℝ≥0∞)
              * (∑' k, if (w.speaker r).out k < T then
                  (discontinuityAt (plays r) k : ℝ≥0∞) else 0) := by
        have hdrop : fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
            ≤ ∑ j ∈ Finset.Ico 0 J,
              @cellWindowCost (p.wDist r) (c.discontinuities : ℝ) (plays r)
                (fireStartSample m f ℓ r d j) (fireEndSample m f ℓ M r d j)
                (fireNonempty m f ℓ M r d j) (Classical.propDecidable _) := by
          unfold fireCapSumSG; rw [Nat.Ico_zero_eq_range]
          refine Finset.sum_le_sum fun j _ => (min_le_right _ _).trans_eq ?_
          unfold fireWindowCostSG; rw [hplays_fun r]
        have hfw := sum_fireWindowCost_le hℓ hM hd hs (htame r) (plays r) (p.wDist r)
          (c.discontinuities : ℝ) (j₀ := 0) (j₁ := J) (T := T) (by linarith [hJT_cell r])
        rw [ENNReal.ofReal_coe_nnreal] at hfw
        exact hdrop.trans (hfw.trans
          (add_le_add (mul_le_mul_right hM_tsum_T _) (mul_le_mul_right hD_tsum_T _)))
      have h3 : tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
            u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d
          ≤ ENNReal.ofReal (Δ₀ * C_tot)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
        have hcap_le : d.captureAt f (m.devBlockSize none - 1) ≤ t0 :=
          (hd.captureAt_block0_le (hoff m.sender)).trans ((le_max_left _ _).trans (le_max_left _ _))
        have hJ₁_K : (J₁ : ℝ) * ℓ + Rtt ≤ d.outAt f r K := by
          have h1' : (J₁ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₁J) hℓ.le
          linarith [le_outAt_outSampleFromM hd r ((J : ℝ) * ℓ + Rtt)]
        have hunr := tiltedUnreadyDeficitSG_le_missed_add_grid hd c m.targetLatency
          (wM := p.wDist r) (wD := (c.discontinuities : ℝ)) (C_cap := C_cap) (α_b := p.αBlind)
          (w_b := p.wBlind r) (M := M) (k₀ := p.kBlind) (r := r) (S := S) (G := G)
          (J₀ := J₀) (J₁ := J₁) (K := K) (hwd0 r) c.discontinuities.coe_nonneg hC hℓ hu0 hu1
          (by dsimp only [Δ₀] at hJ₀_lo; linarith)
          (by dsimp only [Δ₀] at hJ₀_lo; linarith [le_abs_self (d.outAt f r 0)]) hJ₁_K
        rw [← hplays_fun r] at hunr
        have hK_le : (K : ℝ) ≤ K_ub :=
          cpl_outSample_le_Kub hR hd r hout_abs (by
            have hJ₀J : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
            linarith)
        have hgrid_le : ENNReal.ofReal ((K : ℝ) * ℓ * C_lvl)
            ≤ ENNReal.ofReal (K_ub * ℓ * C_lvl) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hℓ.le hC])
        have hmiss_le : ENNReal.ofReal (Δ₀ * C_lvl) * (missedBefore (plays r) K : ℝ≥0∞)
            ≤ ENNReal.ofReal (Δ₀ * C_tot)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hCtot_ge hΔ₀.le))
            hM_tsum_K
        exact hunr.trans (add_le_add hmiss_le hgrid_le)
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
        dsimp only [θ_b, Rtt, Δ₀] at hkb_lt ⊢
        linarith
      have hcomb_M : ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate)
            + ENNReal.ofReal (p.wDist r) + ENNReal.ofReal (Δ₀ * C_tot)
            + ENNReal.ofReal (p.wBlind r) + ENNReal.ofReal wM_s
          ≤ (c.missed : ℝ≥0∞) := by
        have hnn1 : 0 ≤ bridgeMissCoeff m.clockTolerance u * C_tot / m.rate :=
          div_nonneg (mul_nonneg (bridgeMissCoeff_nonneg _ hu1) hCtot_nn) m.rate_pos.le
        have hnn2 := hwd0 r
        have hnn3 : 0 ≤ Δ₀ * C_tot := mul_nonneg hΔ₀.le hCtot_nn
        have hnn4 := hwb0 r
        have hnn5 := syncMissWeight_nonneg m f c u
        rw [← ENNReal.ofReal_add hnn1 hnn2,
          ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4) hnn5,
          ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hwr := hwM_rem r
        unfold effMissedWeightE2E effMissedWeight at hwr
        dsimp only [C_tot, wM_s, Δ₀] at hwr ⊢
        have hrew : bridgeMissCoeff m.clockTolerance u * e2eLevelCap m f c C_lvl / m.rate
              + p.wDist r + Real.exp m.clockTolerance / m.rate * e2eLevelCap m f c C_lvl
              + p.wBlind r + syncMissWeight m f c u
            = (p.wDist r + p.wBlind r)
              + (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
                  * e2eLevelCap m f c C_lvl / m.rate
              + syncMissWeight m f c u := by ring
        linarith
      have hsplit_lvl := bufLevelSumSG_add_excessLvlSumSG hd c hC hCtot_ge S G r (K_r r)
      calc _ ≤ excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d
              + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d
              + (bufLevelSumSG m f c C_lvl S G r (K_r r) d
                  + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
                  + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r)
                      (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind
                      r S J₀ J₁ d
                  + ENNReal.ofReal (p.wBlind r)
                      * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                          (ENNReal.ofReal (blindMissedCap m T t0))) :=
            add_le_add le_rfl (add_le_add (add_le_add (add_le_add (min_le_left _ _) le_rfl) le_rfl)
              le_rfl)
        _ = (bufLevelSumSG m f c C_lvl S G r (K_r r) d
                + excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
              + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
              + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
                  u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d
              + ENNReal.ofReal (p.wBlind r)
                  * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                      (ENNReal.ofReal (blindMissedCap m T t0))
              + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d := by ring
        _ = bufLevelSumSG m f c C_tot S G r (K_r r) d
              + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
              + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
                  u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d
              + ENNReal.ofReal (p.wBlind r)
                  * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                      (ENNReal.ofReal (blindMissedCap m T t0))
              + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d := by rw [hsplit_lvl]
        _ ≤ _ := by
            have hsum5 := add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
              (mul_le_mul_right hms_le (ENNReal.ofReal wM_s))
            refine hsum5.trans ?_
            set M_t := ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0
            set D_t := ∑' k, if (w.speaker r).out k < T then
              (discontinuityAt (plays r) k : ℝ≥0∞) else 0
            set L_t := ∑' n, if w.source.capture n < T then
              w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
              else 0
            set Tr_t := ∑' n, if w.source.capture n < T then
              w.trackingAt plays r n
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0
            have hrearr : ((c.latency : ℝ≥0∞) * L_t + (c.tracking : ℝ≥0∞) * Tr_t
                    + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate) * M_t
                    + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0)
                        + bridgeConst m c C_tot u))
                  + (ENNReal.ofReal (p.wDist r) * M_t + (c.discontinuities : ℝ≥0∞) * D_t)
                  + (ENNReal.ofReal (Δ₀ * C_tot) * M_t + ENNReal.ofReal (K_ub * ℓ * C_lvl))
                  + ENNReal.ofReal (p.wBlind r) * M_t
                  + ENNReal.ofReal wM_s * M_t
                = (c.latency : ℝ≥0∞) * L_t + (c.tracking : ℝ≥0∞) * Tr_t
                  + (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate)
                      + ENNReal.ofReal (p.wDist r) + ENNReal.ofReal (Δ₀ * C_tot)
                      + ENNReal.ofReal (p.wBlind r) + ENNReal.ofReal wM_s) * M_t
                  + (c.discontinuities : ℝ≥0∞) * D_t
                  + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0)
                      + bridgeConst m c C_tot u)
                  + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by ring
            rw [hrearr]
            exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
              (mul_le_mul' hcomb_M le_rfl)) le_rfl) le_rfl) le_rfl
  have havg : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d
         else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
      + ENNReal.ofReal wM_s * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d)
      + b1Stage23Obs m f hR c u C_cap C_lvl ℓ M p S G J₀ J₁ J T nBlk d
      ≤ (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
        + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
        + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        + (c.discontinuities : ℝ≥0∞)
            * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
        + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0) + bridgeConst m c C_tot u)
        + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
    have hsum_lhs : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d
           else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
        + ENNReal.ofReal wM_s * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d)
        + b1Stage23Obs m f hR c u C_cap C_lvl ℓ M p S G J₀ J₁ J T nBlk d
        = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ((if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d
              else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
             + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d
             + (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r) d
                else
                  min (bufLevelSumSG m f c C_lvl S G r (K_r r) d)
                      (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
                    + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G J d
                    + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r)
                        (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind
                        r S J₀ J₁ d
                    + ENNReal.ofReal (p.wBlind r)
                        * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r J d' + 1) d)
                            (ENNReal.ofReal (blindMissedCap m T t0)))) := by
      unfold b1Stage23Obs; dsimp only
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        mul_add (R : ℝ≥0∞)⁻¹, mul_add (R : ℝ≥0∞)⁻¹]
      have hcomm : (R : ℝ≥0∞)⁻¹ * (ENNReal.ofReal wM_s * ∑ r : Fin R, missedSumSG S G r (K_r r) d)
          = ENNReal.ofReal wM_s * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d) := by
        ring
      rw [hcomm]
    rw [hsum_lhs]
    have hs' := mul_le_mul_right
      (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper_r r) (R : ℝ≥0∞)⁻¹
    refine hs'.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul,
      mul_add (R : ℝ≥0∞)⁻¹, mul_add (R : ℝ≥0∞)⁻¹, mul_add (R : ℝ≥0∞)⁻¹,
      mul_add (R : ℝ≥0∞)⁻¹, mul_add (R : ℝ≥0∞)⁻¹,
      ← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞), ← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞),
      ENNReal.inv_mul_cancel hRne hRtop, one_mul, one_mul]
    congr 1; congr 1; congr 1; congr 1; congr 1
    · unfold World.accruedFrames World.latencyCost
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (R : ℝ≥0∞)⁻¹, mul_assoc]; congr 1
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : w.source.capture n < T
      · simp only [ite_eq_left hn, ← Finset.sum_mul, mul_assoc]
      · simp only [ite_eq_right hn, Finset.sum_const_zero, mul_zero]
    · unfold World.accruedFrames World.trackingCost
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (R : ℝ≥0∞)⁻¹, mul_assoc]; congr 1
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : w.source.capture n < T
      · simp only [ite_eq_left hn, ← Finset.sum_mul, mul_assoc]
      · simp only [ite_eq_right hn, Finset.sum_const_zero, mul_zero]
    · unfold World.accruedOutputs; rw [← Finset.mul_sum]; ring
    · unfold World.accruedOutputs; rw [← Finset.mul_sum]; ring
  calc asymHorizonObs m f c u C_lvl ℓ S G J T d
          + b1Stage23Obs m f hR c u C_cap C_lvl ℓ M p S G J₀ J₁ J T nBlk d
      ≤ (frameCapSyncSG m f c S G T d
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d
                 else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
            + ENNReal.ofReal wM_s * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
          + b1Stage23Obs m f hR c u C_cap C_lvl ℓ M p S G J₀ J₁ J T nBlk d :=
        add_le_add (min_le_left _ _) le_rfl
    _ = frameCapSyncSG m f c S G T d
          + ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d
               else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
            + ENNReal.ofReal wM_s * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d)
            + b1Stage23Obs m f hR c u C_cap C_lvl ℓ M p S G J₀ J₁ J T nBlk d) := by ac_rfl
    _ ≤ _ := (add_le_add hsync_le havg).trans_eq (by ac_rfl)

/-- Fixed-grid Branch 1 lower bound at `p.lam = 0` (combining Stage-1 gauge-fiber Bayes
asymmetry with spliced disturbances, local receiver xruns, and causal 1-RTT blind loss). -/
private theorem coupled_branch1_fixed_grid [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u C_lvl C_cap ℓ : ℝ} {M : ℕ}
    {Msg : Type} {τ : Solution H R Msg} (hτ : Compared m f lookahead c u Msg τ)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hCcap : 0 ≤ C_cap) (hℓ : 0 < ℓ) (hM : 1 ≤ M)
    (hℓ_rtt : ∀ r : Fin R, m.host r ≠ m.sender → ℓ ≤ f.roundTrip m.sender (m.host r))
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hC_sync : 0 < maxSyncFrameCost m f c)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, τ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h' : H, |d.offset h'| ≤ f.offsetRange))
    {p : CoupledParam R} (hlam0 : p.lam = 0)
    (hp : p.Admissible c (effMissedWeightE2E m f c C_lvl u)
      (localMissedWeightE2E m f c u) (fun _ => 0))
    (hblind : CplBlindBound m f hR P D u p S G) :
    interiorProb m f * bayesAsymRisk m f (syncWeights c)
      + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then
             ENNReal.ofReal (localMissedWeightE2E m f c u) * rxXrunRateLower m f r
           else tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
             (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
             u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
        + ENNReal.ofReal (6 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
  classical
  have hprob := hD.prob
  have hm := hD.aemeasurable
  obtain ⟨_hlam, hα1, hwd0, hwb0, hwM_rem', hwM_loc0⟩ := hp
  have hwM_rem : ∀ r, p.wDist r + p.wBlind r ≤ effMissedWeightE2E m f c C_lvl u := fun r => by
    simpa only [add_zero] using hwM_rem' r
  have hlam_r : ∀ r : Fin R, p.lam r = 0 := fun r => congrFun hlam0 r
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set ρ_lo := m.rate * Real.exp (-m.clockTolerance)
  set Rtt_max := maxHostRtt m f
  set totRtt_max := maxTotalRtt m f
  set C_tot := e2eLevelCap m f c C_lvl
  set wM_loc := localMissedWeightE2E m f c u
  have hCtot_ge : C_lvl ≤ C_tot := e2eLevelCap_ge m f c C_lvl
  have hCtot_nn : 0 ≤ C_tot := hC.trans hCtot_ge
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have hBposR : ∀ r : Fin R, (0 : ℝ) < (m.devBlockSize (some (m.device r)) : ℝ) := fun r => by
    exact_mod_cast m.devBlockSize_pos (some (m.device r))
  set J₀ : ℕ := ⌊(t0 + Δ₀) / ℓ⌋₊ + 2
  set padJ : ℕ := ⌊(Rtt_max + Δ₀) / ℓ⌋₊ + 2
  set M_eff : ℕ := max M (⌊(2 * totRtt_max + 3 * Δ₀) / ℓ⌋₊ + 1)
  let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
  let J : ℕ → ℕ := fun n => J₁ n + padJ
  let T : ℕ → ℝ := fun n => ((J n + M_eff : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
  let nBlk : Fin R → ℕ → ℕ := fun r n =>
    ⌊(T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ)⌋₊
  let B_ceil : Fin R → ℕ → ℕ := fun r n =>
    ⌈(J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + f.totalRoundTrip m.sender (m.host r)
      + 2 * Δ₀ + t0⌉₊
  let K_ub : ℕ → ℝ := fun n =>
    1 + m.rate * Real.exp m.clockTolerance * ((J n : ℝ) * ℓ + Rtt_max + t0)
  have hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ := by
    have h1 : (t0 + Δ₀) / ℓ < (J₀ : ℝ) := by
      dsimp only [J₀]; push_cast; linarith [Nat.lt_floor_add_one ((t0 + Δ₀) / ℓ)]
    exact (div_lt_iff₀ hℓ).mp h1
  have hJ_lo : ∀ n, t0 + Δ₀ < (J n : ℝ) * ℓ := fun n => by
    have h1 : (J₀ : ℝ) * ℓ ≤ (J n : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show J₀ ≤ J n by dsimp only [J, J₁]; omega))
        hℓ.le
    linarith
  obtain ⟨hT_tendsto, hJ_tendsto, hJ_ratio, hlim_ratio, _, _, _⟩ :=
    cpl_grid_schedule_limits (Rtt_r := f.roundTrip m.sender (m.host ⟨0, hR⟩))
      (totRtt_r := f.totalRoundTrip m.sender (m.host ⟨0, hR⟩))
      (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR ⟨0, hR⟩) J₀ padJ M_eff hJ₀_lo ht0_nn hRtt_pos hΔ₀
      (f.roundTrip_pos _ _).le (f.totalRoundTrip_pos _ _).le
  have hlim_blk : ∀ r : Fin R, Tendsto (fun n => (nBlk r n : ℝ) / T n) atTop
      (𝓝 (ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ))) := fun r =>
    (cpl_grid_schedule_limits (Rtt_r := f.roundTrip m.sender (m.host r))
      (totRtt_r := f.totalRoundTrip m.sender (m.host r))
      (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR r) J₀ padJ M_eff hJ₀_lo ht0_nn hRtt_pos hΔ₀
      (f.roundTrip_pos _ _).le (f.totalRoundTrip_pos _ _).le).2.2.2.2.1
  have hlim_Bceil : ∀ r : Fin R, Tendsto (fun n => (B_ceil r n : ℝ) / T n) atTop (𝓝 1) := fun r =>
    (cpl_grid_schedule_limits (Rtt_r := f.roundTrip m.sender (m.host r))
      (totRtt_r := f.totalRoundTrip m.sender (m.host r))
      (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR r) J₀ padJ M_eff hJ₀_lo ht0_nn hRtt_pos hΔ₀
      (f.roundTrip_pos _ _).le (f.totalRoundTrip_pos _ _).le).2.2.2.2.2.1
  have hJ₁_J : ∀ n r, (J₁ n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + Δ₀ < (J n : ℝ) * ℓ := by
    intro n r
    have h1 : (Rtt_max + Δ₀) / ℓ < (padJ : ℝ) := by
      dsimp only [padJ]; push_cast; linarith [Nat.lt_floor_add_one ((Rtt_max + Δ₀) / ℓ)]
    have h2 : Rtt_max + Δ₀ < (padJ : ℝ) * ℓ := (div_lt_iff₀ hℓ).mp h1
    have h3 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    dsimp only [J]; push_cast; nlinarith
  have hJT_cell : ∀ n r, ((J n + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + Δ₀ < T n := by
    intro n r
    have h1 : ((J n + M : ℕ) : ℝ) * ℓ ≤ ((J n + M_eff : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.add_le_add_left (le_max_left M _) (J n))) hℓ.le
    have h3 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    dsimp only [T]; linarith
  have hJT_blind : ∀ n r, (J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
      + 2 * f.totalRoundTrip m.sender (m.host r) + 4 * Δ₀ < T n := by
    intro n r
    have h1 : (2 * totRtt_max + 3 * Δ₀) / ℓ < (M_eff : ℝ) := by
      have hle : (⌊(2 * totRtt_max + 3 * Δ₀) / ℓ⌋₊ + 1 : ℕ) ≤ M_eff := le_max_right _ _
      have hcast : ((⌊(2 * totRtt_max + 3 * Δ₀) / ℓ⌋₊ + 1 : ℕ) : ℝ) ≤ (M_eff : ℝ) := by
        exact_mod_cast hle
      push_cast at hcast; linarith [Nat.lt_floor_add_one ((2 * totRtt_max + 3 * Δ₀) / ℓ)]
    have h2 : 2 * totRtt_max + 3 * Δ₀ < (M_eff : ℝ) * ℓ := (div_lt_iff₀ hℓ).mp h1
    have h3 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    have h4 : f.totalRoundTrip m.sender (m.host r) ≤ totRtt_max := le_maxTotalRtt m f (m.host r)
    dsimp only [T]
    have hadd : ((J n + M_eff : ℕ) : ℝ) * ℓ = (J n : ℝ) * ℓ + (M_eff : ℝ) * ℓ := by
      push_cast; ring
    linarith [hadd, h2, h3, h4, hΔ₀]
  have hT_gt_t0 : ∀ n, t0 + 1 < T n := fun n => by
    have h1 : (J₀ : ℝ) * ℓ ≤ ((J n + M_eff : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show J₀ ≤ J n + M_eff by dsimp only [J, J₁]; omega)) hℓ.le
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by linarith [hT_gt_t0 n]
  have hnBlk_le : ∀ n r,
      t0 + ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo ≤ T n := fun n r => by
    have hfl : (nBlk r n : ℝ) ≤ (T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ) :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith [hT_gt_t0 n]) hρlo.le) (hBposR r).le)
    have hmul : (nBlk r n : ℝ) * (m.devBlockSize (some (m.device r)) : ℝ) ≤ (T n - t0) * ρ_lo :=
      (le_div_iff₀ (hBposR r)).mp hfl
    have hdiv : ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo ≤ T n - t0 := by
      rw [Nat.cast_mul]; exact (div_le_iff₀ hρlo).mpr hmul
    linarith
  have hN_ae : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]; have hset : {ω | ¬ D ω ∉ N} = D ⁻¹' N := by ext ω; simp
    rw [hset]; exact hN0
  -- Combined observable `obs n ω = asymObs n ω + s23Obs n ω`:
  let asymObs : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (D ω) / ENNReal.ofReal (T n)
  let s23Obs : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    b1Stage23Obs m f hR c u C_cap C_lvl ℓ M p S G J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω)
      / ENNReal.ofReal (T n)
  let obs : ℕ → Ω → ℝ≥0∞ := fun n ω => asymObs n ω + s23Obs n ω
  set maxWb : ℝ := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (fun r => p.wBlind r)
  have hmaxWb_nn : 0 ≤ maxWb := (hwb0 ⟨0, hR⟩).trans (Finset.le_sup' _ (Finset.mem_univ _))
  set B_fac : ℝ := (1 + t0) * m.rate * Real.exp m.clockTolerance + 1
  have hBfac_nn : 0 ≤ B_fac := by have := m.rate_pos.le; positivity
  set M_23 : ℝ := wM_loc * ρ_lo + C_lvl * (1 + t0 + Δ₀) + C_cap / ℓ + C_lvl + maxWb * B_fac + 1
  set M_bd : ℝ := asymObsRateCap m f c u + M_23
  have hM23_nn : 0 ≤ M_23 := by positivity
  have hM_bound : ∀ n ω, obs n ω ≤ ENNReal.ofReal M_bd := fun n ω => by
    have hTn : 1 < T n := hT_pos n
    have hTn0 : 0 < T n := zero_lt_one.trans hTn
    have hasym_le : asymObs n ω ≤ ENNReal.ofReal (asymObsRateCap m f c u) := by
      dsimp only [asymObs]
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hTn0).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (asymObsRateCap_nonneg m f c hu1)]
      exact min_le_right _ _
    have hJ_le_T : (J n : ℝ) * ℓ ≤ T n := by
      have h1 : (J n : ℝ) * ℓ ≤ ((J n + M_eff : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M_eff) hℓ.le
      dsimp only [T]; linarith
    have hJ1_le : ((J₁ n - J₀ : ℕ) : ℝ) * ℓ ≤ T n := by
      have h1 : ((J₁ n - J₀ : ℕ) : ℝ) ≤ (J n : ℝ) := by
        exact_mod_cast (show J₁ n - J₀ ≤ J n by dsimp only [J, J₁]; omega)
      nlinarith
    have hs23_le : s23Obs n ω ≤ ENNReal.ofReal M_23 := by
      dsimp only [s23Obs, b1Stage23Obs]
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hTn0).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hM23_nn]
      calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (M_23 * T n) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
            by_cases hr : m.host r = m.sender
            · rw [ite_eq_left hr]
              refine (localHorizonObs_le_cap m f wM_loc r (nBlk r n) (D ω)).trans ?_
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hwM_loc0]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 : ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) ≤ ρ_lo * T n := by
                have hdiv : ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo
                    ≤ T n := by linarith [hnBlk_le n r]
                exact ((div_le_iff₀ hρlo).mp hdiv).trans_eq (by ring)
              rw [Nat.cast_mul] at h1
              have h2 : wM_loc * ((nBlk r n : ℝ) * (m.devBlockSize (some (m.device r)) : ℝ))
                  ≤ wM_loc * ρ_lo * T n := by nlinarith [hwM_loc0]
              have h3 : 0 ≤ (C_lvl * (1 + t0 + Δ₀) + C_cap / ℓ + C_lvl + maxWb * B_fac + 1)
                  * T n := by positivity
              dsimp only [M_23]; linarith
            · rw [ite_eq_right hr]
              have hb1 : min (bufLevelSumSG m f c C_lvl S G r
                      (fun d' => outSampleFromM m f d' r
                        ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)))
                      (D ω))
                    (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
                  ≤ ENNReal.ofReal (C_lvl * (1 + t0 + Δ₀) * T n) :=
                (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal (by
                  have hlin : T n + t0 + Δ₀ ≤ (1 + t0 + Δ₀) * T n := by nlinarith
                  calc C_lvl * (T n + t0 + Δ₀) ≤ C_lvl * ((1 + t0 + Δ₀) * T n) :=
                        mul_le_mul_of_nonneg_left hlin hC
                    _ = C_lvl * (1 + t0 + Δ₀) * T n := by ring))
              have hb2 : fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G
                    (J n) (D ω) ≤ ENNReal.ofReal ((C_cap / ℓ) * T n) := by
                unfold fireCapSumSG
                calc _ ≤ ∑ _ ∈ Finset.range (J n), ENNReal.ofReal C_cap :=
                      Finset.sum_le_sum fun _ _ => min_le_left _ _
                  _ = ENNReal.ofReal ((J n : ℝ) * C_cap) := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                  _ ≤ _ := ENNReal.ofReal_le_ofReal (by
                      have hJd : (J n : ℝ) ≤ T n / ℓ := (le_div_iff₀ hℓ).mpr hJ_le_T
                      have := mul_le_mul_of_nonneg_right hJd hCcap
                      linarith [show T n / ℓ * C_cap = C_cap / ℓ * T n by ring])
              have hb3 : tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r)
                    (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S
                    J₀ (J₁ n) (D ω) ≤ ENNReal.ofReal (C_lvl * T n) :=
                (tiltedUnreadyDeficitSG_le_cap m f c m.targetLatency (hwd0 r)
                  c.discontinuities.coe_nonneg hC hℓ.le hu0 hu1 M p.kBlind r S J₀ (J₁ n)
                  (D ω)).trans
                  (ENNReal.ofReal_le_ofReal
                    ((mul_le_mul_of_nonneg_right hJ1_le hC).trans_eq (mul_comm _ _)))
              have hb4 : ENNReal.ofReal (p.wBlind r)
                    * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d' + 1) (D ω))
                        (ENNReal.ofReal (blindMissedCap m (T n) t0))
                  ≤ ENNReal.ofReal (maxWb * B_fac * T n) := by
                refine (mul_le_mul_right (min_le_right _ _) _).trans ?_
                rw [← ENNReal.ofReal_mul (hwb0 r)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hwr : p.wBlind r ≤ maxWb := Finset.le_sup' _ (Finset.mem_univ r)
                have hcap : blindMissedCap m (T n) t0 ≤ B_fac * T n := by
                  unfold blindMissedCap
                  have hrhi : 0 ≤ m.rate * Real.exp m.clockTolerance :=
                    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
                  have h1 : T n + t0 ≤ (1 + t0) * T n := by nlinarith
                  have h2 := mul_le_mul_of_nonneg_left h1 hrhi
                  dsimp only [B_fac]; linarith
                have hcap_nn : 0 ≤ blindMissedCap m (T n) t0 :=
                  blindMissedCap_nonneg m (by linarith)
                exact (mul_le_mul hwr hcap hcap_nn hmaxWb_nn).trans_eq (by ring)
              calc _ ≤ ENNReal.ofReal (C_lvl * (1 + t0 + Δ₀) * T n)
                      + ENNReal.ofReal ((C_cap / ℓ) * T n) + ENNReal.ofReal (C_lvl * T n)
                      + ENNReal.ofReal (maxWb * B_fac * T n) :=
                    add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4
                _ ≤ ENNReal.ofReal (M_23 * T n) := by
                    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                      ← ENNReal.ofReal_add (by positivity) (by positivity),
                      ← ENNReal.ofReal_add (by positivity) (by positivity)]
                    refine ENNReal.ofReal_le_ofReal ?_
                    have : 0 ≤ (wM_loc * ρ_lo + 1) * T n := by positivity
                    dsimp only [M_23]; linarith
        _ = ENNReal.ofReal (M_23 * T n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
    exact (add_le_add hasym_le hs23_le).trans_eq
      (ENNReal.ofReal_add (asymObsRateCap_nonneg m f c hu1) hM23_nn).symm
  -- Reverse Fatou on `obs n ω`:
  have hcost_ae : ∀ᵐ ω ∂P, ∀ n, obs n ω
      ≤ (world ω).accruedCost (τ.plays (world ω) lookahead) c (T n) / ENNReal.ofReal (T n)
        + (ENNReal.ofReal ((bridgeRateErr m c C_tot u * (T n + t0)
              + bridgeConst m c C_tot u) / T n)
          + ENNReal.ofReal (K_ub n * ℓ * C_lvl / T n)) := by
    filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
    have hs := hD.shaped ω
    have hw_eq : world ω = drawWorld m f hex (D ω) hd := (hB ω).eq_drawWorld hex hd
    have hok := hNok (D ω) hd hs hNotN
    let costNum : ℝ → ℝ≥0∞ := fun t =>
      (c.sync : ℝ≥0∞) * (world ω).accruedFrames ((world ω).syncCost (τ.plays (world ω) lookahead)) t
        + (c.latency : ℝ≥0∞)
            * (world ω).accruedFrames ((world ω).latencyCost (τ.plays (world ω) lookahead)) t
        + (c.tracking : ℝ≥0∞)
            * (world ω).accruedFrames ((world ω).trackingCost (τ.plays (world ω) lookahead)) t
        + (c.missed : ℝ≥0∞) * (world ω).accruedOutputs
            (fun r k => (missedAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
        + (c.discontinuities : ℝ≥0∞) * (world ω).accruedOutputs
            (fun r k => (discontinuityAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
    have hpt : ∀ n, obs n ω
        ≤ costNum (T n) / ENNReal.ofReal (T n)
          + ENNReal.ofReal ((bridgeRateErr m c C_tot u * (T n + t0)
              + bridgeConst m c C_tot u) / T n)
          + ENNReal.ofReal (K_ub n * ℓ * C_lvl / T n) := fun n => by
      have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
      have hacc := b1_asym_add_stage23_le_accrued (C_cap := C_cap) hex hR hd hs τ lookahead c
        hu0 hu1 hC hℓ hM hpos hτ.carriesFrames hok.1 hok.2.1 hok.2.2.1 hok.2.2.2 hwd0 hwb0
        hwM_rem hwM_loc0 (show J₀ ≤ J₁ n by dsimp only [J₁]; omega)
        (show J₁ n ≤ J n by dsimp only [J]; omega) hJ₀_lo (hJT_cell n) (hJT_blind n) (hnBlk_le n)
      dsimp only [obs, asymObs, s23Obs, costNum]
      rw [hw_eq]
      have hdiv := ENNReal.div_le_div_right hacc (ENNReal.ofReal (T n))
      rwa [ENNReal.add_div, ENNReal.add_div, ENNReal.add_div,
        ← ENNReal.ofReal_div_of_pos hTn0, ← ENNReal.ofReal_div_of_pos hTn0] at hdiv
    have hpart : ∀ t, costNum t
        ≤ (world ω).accruedCost (τ.plays (world ω) lookahead) c t := fun t => by
      dsimp only [costNum]
      unfold World.accruedCost
      exact add_le_add (add_le_add le_self_add le_rfl) le_rfl
    exact fun n => (hpt n).trans (by
      rw [add_assoc]
      exact add_le_add (ENNReal.div_le_div_right (hpart _) _) le_rfl)
  have herr1 : Tendsto (fun n => ENNReal.ofReal ((bridgeRateErr m c C_tot u * (T n + t0)
        + bridgeConst m c C_tot u) / T n)) atTop
      (𝓝 (ENNReal.ofReal (bridgeRateErr m c C_tot u))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hrew : ∀ n, (bridgeRateErr m c C_tot u * (T n + t0) + bridgeConst m c C_tot u) / T n
        = bridgeRateErr m c C_tot u
          + (bridgeRateErr m c C_tot u * t0 + bridgeConst m c C_tot u) / T n := fun n => by
      have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      field_simp [hne]; ring
    simp_rw [hrew]
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hT_tendsto)
  have herr2 : Tendsto (fun n => ENNReal.ofReal (K_ub n * ℓ * C_lvl / T n)) atTop
      (𝓝 (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl))) := by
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
  have hrf_obs : limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
      ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u)
        + ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
    have hrf := τ.limsup_lintegral_le_leastExpectedCost (c := c) hT_tendsto
      (M := ENNReal.ofReal M_bd) ENNReal.ofReal_ne_top hM_bound hcost_ae
    rwa [(herr1.add herr2).limsup_eq, ← add_assoc] at hrf
  -- Stage 1 `liminf` lower bound from `asym_horizon_liminf_ge`:
  have hasym_liminf : interiorProb m f * bayesAsymRisk m f (syncWeights c)
      ≤ liminf (fun n => ∫⁻ ω, asymObs n ω ∂P) atTop :=
    asym_horizon_liminf_ge hD hex hR hτ hu0 hu1 hℓ hpos hC_sync hSm hGm hNm hN0
      (fun d hd hs hnot => ⟨(hNok d hd hs hnot).1, (hNok d hd hs hnot).2.1⟩)
      (M := M_eff) (fun _ => rfl) (fun n => zero_lt_one.trans (hT_pos n))
      hT_tendsto hJ_tendsto hJ_ratio
  -- Stage 2 + Stage 3 expectation bound at each `n`:
  let lhs23 : ℕ → ℝ≥0∞ := fun n =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then
        ENNReal.ofReal ((nBlk r n : ℝ) / T n)
          * (ENNReal.ofReal wM_loc * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
              rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r
                + (j : ℝ) / m.rate)))
      else
        ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
          * tiltedRemoteLevelFloorDisc m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
              u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r
  have hs23_int_ge : ∀ n, lhs23 n
      ≤ (∫⁻ ω, s23Obs n ω ∂P)
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
              * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
              * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))
        + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) := fun n => by
    have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
    have hTn_ne : ENNReal.ofReal (T n) ≠ 0 := (ENNReal.ofReal_pos.mpr hTn0).ne'
    let K_r : Fin R → Draw H R → ℕ := fun r d' =>
      outSampleFromM m f d' r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
    have hper_r : ∀ r : Fin R,
        (if m.host r = m.sender then
          ENNReal.ofReal ((nBlk r n : ℝ) / T n)
            * (ENNReal.ofReal wM_loc * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r
                  + (j : ℝ) / m.rate)))
         else
          ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
            * tiltedRemoteLevelFloorDisc m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
                u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)
        ≤ (∫⁻ ω, (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r n) (D ω)
            else
              min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                  (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
                + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n) (D ω)
                + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
                    u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)
                + ENNReal.ofReal (p.wBlind r)
                    * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d' + 1) (D ω))
                        (ENNReal.ofReal (blindMissedCap m (T n) t0))) ∂P) / ENNReal.ofReal (T n)
          + (if m.host r = m.sender then 0
             else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
               * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
          + (if m.host r = m.sender then 0
             else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
               * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))
          + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) := fun r => by
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left hr, add_zero, add_zero]
        simp_rw [ite_eq_left hr]
        rw [local_horizon_expectation hD wM_loc r (nBlk r n),
          ENNReal.ofReal_div_of_pos hTn0, ENNReal.ofReal_natCast]
        refine le_trans ?_ le_self_add
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact le_of_eq (by ring)
      · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hr]
        simp_rw [ite_eq_right hr]
        have hpack : ∀ᵐ ω ∂P,
            tiltedCellObs m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
              u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n) (D ω)
            ≤ min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                  (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
              + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ (J n) (D ω)
              + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G (J n) (D ω)
              + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
                  u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)
              + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := by
          filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
          have hs := hD.shaped ω
          have hok := hNok (D ω) hd hs hNotN
          have hout0_abs : |(D ω).outAt f r 0| ≤ t0 :=
            (hd.abs_outAt_zero_le_speakerStartMax r (hok.2.2.2 (m.host r))).trans
              ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
                ((le_max_right _ _).trans (le_max_left _ _)))
          have hcap_blk : (D ω).captureAt f (m.devBlockSize none - 1) ≤ t0 :=
            (hd.captureAt_block0_le (hok.2.2.2 m.sender)).trans
              ((le_max_left _ _).trans (le_max_left _ _))
          have hp_r := tilted_sum_cells_packed_le hd (hD.split_swap ω) (S := S) (G := G)
            c m.targetLatency (wM := p.wDist r) (wD := (c.discontinuities : ℝ))
            (C_cap := C_cap) (α_b := p.αBlind) (w_b := p.wBlind r) (M := M) (k₀ := p.kBlind)
            (r := r) (J₀ := J₀) (J₁ := J₁ n) (J := J n)
            (hwd0 r) c.discontinuities.coe_nonneg hC hℓ hu0 hu1 hr (K_r r)
            (show J₀ ≤ J₁ n by dsimp only [J₁]; omega) (show J₁ n ≤ J n by dsimp only [J]; omega)
            (by change _ + Δ₀ < _; linarith)
            (by change _ + Δ₀ < _; linarith [le_abs_self ((D ω).outAt f r 0), hout0_abs])
            (by change Δ₀ < _; linarith) (hJ₁_J n r) (le_outAt_outSampleFromM hd r _)
          dsimp only at hp_r
          have hK_le : ((K_r r (D ω) : ℕ) : ℝ) ≤ K_ub n :=
            cpl_outSample_le_Kub hR hd r hout0_abs (by linarith [hJ_lo n])
          have h5le : ENNReal.ofReal (5 * (K_r r (D ω) : ℝ) * ℓ * C_lvl)
              ≤ ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) :=
            ENNReal.ofReal_le_ofReal (by nlinarith only [hK_le, mul_nonneg hℓ.le hC])
          have hbuf_eq : bufLevelSumSGTarget m f c m.targetLatency C_lvl S G r (K_r r) (D ω)
              = min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                  (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀))) := by
            change bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω) = _
            refine (min_eq_left ?_).symm
            rw [bufLevelSumSG_eq_finset hd c C_lvl S G r]
            have hK_lt_T : (D ω).outAt f r (K_r r (D ω)) < T n := by
              have hout0_lt : (D ω).outAt f r 0
                  < (J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) := by
                linarith [le_abs_self ((D ω).outAt f r 0), hJ_lo n,
                  f.roundTrip_pos m.sender (m.host r)]
              have hkb := (outSampleFromM_bounds hd r hout0_lt).2.2.2
              have hJM : (J n : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M) hℓ.le
              linarith [hJT_cell n r]
            calc ∑ k ∈ Finset.range (K_r r (D ω)), _
                ≤ ∑ k ∈ Finset.range (K_r r (D ω)),
                    ENNReal.ofReal (((D ω).outAt f r (k + 1) - (D ω).outAt f r k) * C_lvl) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  split_ifs
                  · refine ENNReal.ofReal_le_ofReal
                      (mul_le_mul_of_nonneg_left (min_le_right _ _) ?_)
                    have := (hd.outAt_succ_sub_bounds r k).1
                    have : 0 < Real.exp (-m.clockTolerance) / m.rate :=
                      div_pos (Real.exp_pos _) m.rate_pos
                    linarith
                  · exact zero_le
              _ = ENNReal.ofReal (∑ k ∈ Finset.range (K_r r (D ω)),
                    ((D ω).outAt f r (k + 1) - (D ω).outAt f r k) * C_lvl) := by
                  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by
                    have := (hd.outAt_succ_sub_bounds r k).1
                    have : 0 < Real.exp (-m.clockTolerance) / m.rate :=
                      div_pos (Real.exp_pos _) m.rate_pos
                    exact mul_nonneg (by linarith) hC]
              _ ≤ ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)) := by
                  rw [← Finset.sum_mul, Finset.sum_range_sub ((D ω).outAt f r)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hdur : (D ω).outAt f r (K_r r (D ω)) - (D ω).outAt f r 0
                      ≤ T n + t0 + Δ₀ := by linarith [neg_le_abs ((D ω).outAt f r 0)]
                  nlinarith
          unfold cplLowBufSG cplCurvesSumSG; dsimp only
          refine hp_r.trans ?_
          rw [hbuf_eq]
          have hrew : ∀ a b c1 c2 c3 d e : ℝ≥0∞,
              a + b + c1 + c2 + c3 + d + e = a + b + (c1 + c2 + c3) + d + e :=
            fun _ _ _ _ _ _ _ => by ac_rfl
          rw [hrew]; exact add_le_add le_rfl h5le
        have hKm : Measurable (K_r r) := measurable_outSampleFromM f r measurable_const
        have hm1 : AEMeasurable (fun ω =>
            min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
              (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))) P :=
          ((measurable_bufLevelSumSG m f c C_lvl hSm hGm r hKm).min
            measurable_const).comp_aemeasurable hm
        have hm2 : AEMeasurable (fun ω =>
            cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ (J n) (D ω)) P :=
          (measurable_cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r hSm hGm ℓ
            (J n)).comp_aemeasurable hm
        have hm3 : AEMeasurable (fun ω =>
            cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G (J n)
              (D ω)) P :=
          (measurable_cplCurvesSumSG m f (hwd0 r) c.discontinuities.coe_nonneg hu1 C_cap ℓ M r
            hSm hGm (J n)).comp_aemeasurable hm
        have hm4 : AEMeasurable (fun ω =>
            tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
              u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)) P :=
          (measurable_tiltedUnreadyDeficitSG m f c m.targetLatency (hwd0 r)
            c.discontinuities.coe_nonneg hu1 C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r
            hSm J₀ (J₁ n)).comp_aemeasurable hm
        have hmf : AEMeasurable (fun ω =>
            fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n) (D ω)) P :=
          (measurable_fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ)
            hSm hGm (J n)).comp_aemeasurable hm
        have hmb : AEMeasurable (fun ω => ENNReal.ofReal (p.wBlind r)
            * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d' + 1) (D ω))
                (ENNReal.ofReal (blindMissedCap m (T n) t0))) P :=
          (measurable_const.mul ((measurable_missedSumSG hSm hGm r
            ((measurable_blindMissCutoff m f ℓ r (J n)).add measurable_const)).min
            measurable_const)).comp_aemeasurable hm
        have hm12 : AEMeasurable (fun ω =>
            min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
              + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ (J n) (D ω)) P :=
          hm1.add hm2
        have hm123 : AEMeasurable (fun ω =>
            min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
              + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ (J n) (D ω)
              + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G (J n)
                  (D ω)) P := hm12.add hm3
        have hm1234 : AEMeasurable (fun ω =>
            min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
              + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ (J n) (D ω)
              + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G (J n)
                  (D ω)
              + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
                  u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)) P :=
          hm123.add hm4
        have hint_pack := lintegral_mono_ae hpack
        rw [lintegral_add_left' hm1234, lintegral_add_left' hm123, lintegral_add_left' hm12,
          lintegral_add_left' hm1, lintegral_const, measure_univ, mul_one] at hint_pack
        have hcurv : ∫⁻ ω, cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r
              S G (J n) (D ω) ∂P
            ≤ ∫⁻ ω, fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n)
                (D ω) ∂P :=
          cpl_curvesSum_expectation_le hex hD τ lookahead hu0 hu1 (hwd0 r)
            c.discontinuities.coe_nonneg hM hr hℓ (hℓ_rtt r hr) (J n)
            hτ.carriesFrames hSm hGm hNm hN0
            (fun d hd hs hnot => ⟨(hNok d hd hs hnot).1, (hNok d hd hs hnot).2.1⟩)
        have hlow := hblind r hr ℓ (T n) (J n) hℓ (hJ_lo n) (hJT_blind n r)
        dsimp only at hlow
        have hcell := lintegral_tiltedCellObs_ge hD c m.targetLatency
          (C_cap := C_cap) (C_lvl := C_lvl) (α_b := p.αBlind) (w_b := p.wBlind r)
          (hwd0 r) c.discontinuities.coe_nonneg hu1 hℓ.le M p.kBlind hr J₀ (J₁ n)
        have hrhs_comb :
            (∫⁻ ω, min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀))) ∂P)
            + (∫⁻ ω, fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n)
                (D ω) ∂P)
            + (∫⁻ ω, tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r)
                (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S
                J₀ (J₁ n) (D ω) ∂P)
            + (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d' + 1) (D ω))
                    (ENNReal.ofReal (blindMissedCap m (T n) t0)) ∂P)
            = ∫⁻ ω, (min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                  (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
                + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n) (D ω)
                + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
                    u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)
                + ENNReal.ofReal (p.wBlind r)
                    * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d' + 1) (D ω))
                        (ENNReal.ofReal (blindMissedCap m (T n) t0))) ∂P := by
          have hm1f : AEMeasurable (fun ω =>
              min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                  (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
                + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n)
                    (D ω)) P := hm1.add hmf
          have hm1f4 : AEMeasurable (fun ω =>
              min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                  (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
                + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n) (D ω)
                + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
                    u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)) P :=
            hm1f.add hm4
          rw [lintegral_add_left' hm1f4, lintegral_add_left' hm1f, lintegral_add_left' hm1]
        have hmul_T : ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ)
              * tiltedRemoteLevelFloorDisc m f c m.targetLatency (p.wDist r)
                  (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r
            ≤ (∫⁻ ω, (min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                    (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
                  + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n) (D ω)
                  + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
                      u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)
                  + ENNReal.ofReal (p.wBlind r)
                      * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d' + 1)
                          (D ω)) (ENNReal.ofReal (blindMissedCap m (T n) t0))) ∂P)
              + ENNReal.ofReal (B_ceil r n : ℝ)
                  * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
              + (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                  * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P)
              + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := by
          have hcomb := (hcell.trans hint_pack).trans
            (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hlow) hcurv) le_rfl) le_rfl)
          refine hcomb.trans_eq ?_
          rw [← hrhs_comb]; dsimp only [B_ceil, t0, Δ₀]; ac_rfl
        have hdiv := ENNReal.div_le_div_right hmul_T (ENNReal.ofReal (T n))
        rw [ENNReal.add_div, ENNReal.add_div, ENNReal.add_div,
          ← ENNReal.ofReal_div_of_pos hTn0] at hdiv
        refine le_trans ?_ (hdiv.trans_eq ?_)
        · rw [ENNReal.ofReal_div_of_pos hTn0, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
        · congr 1; congr 1; congr 1
          rw [div_eq_mul_inv, ENNReal.ofReal_div_of_pos hTn0, div_eq_mul_inv]; ring
    have hdiv_eq : ∫⁻ ω, s23Obs n ω ∂P
        = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (∫⁻ ω, (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r n) (D ω)
              else
                min (bufLevelSumSG m f c C_lvl S G r (K_r r) (D ω))
                    (ENNReal.ofReal (C_lvl * (T n + t0 + Δ₀)))
                  + fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ) S G (J n) (D ω)
                  + tiltedUnreadyDeficitSG m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
                      u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ (J₁ n) (D ω)
                  + ENNReal.ofReal (p.wBlind r)
                      * min (missedSumSG S G r (fun d' => blindMissCutoff m f ℓ r (J n) d' + 1)
                          (D ω)) (ENNReal.ofReal (blindMissedCap m (T n) t0))) ∂P)
            / ENNReal.ofReal (T n) := by
      have h1 : (fun ω => s23Obs n ω) = fun ω =>
          b1Stage23Obs m f hR c u C_cap C_lvl ℓ M p S G J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n)
            (D ω) * (ENNReal.ofReal (T n))⁻¹ := funext fun _ => div_eq_mul_inv _ _
      rw [h1]
      dsimp only [b1Stage23Obs]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hTn_ne),
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne),
        lintegral_finsetSum' _ fun r _ => by
          by_cases hr : m.host r = m.sender
          · simp_rw [ite_eq_left hr]
            exact (measurable_localHorizonObs m f wM_loc r (nBlk r n)).comp_aemeasurable hm
          · simp_rw [ite_eq_right hr]
            have hK : Measurable (K_r r) := measurable_outSampleFromM f r measurable_const
            exact ((((measurable_bufLevelSumSG m f c C_lvl hSm hGm r hK).min measurable_const).add
              (measurable_fireCapSumSG m f ℓ C_cap M r (p.wDist r) (c.discontinuities : ℝ)
                hSm hGm (J n))).add
              (measurable_tiltedUnreadyDeficitSG m f c m.targetLatency (hwd0 r)
                c.discontinuities.coe_nonneg hu1 C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r
                hSm J₀ (J₁ n))).add
              (measurable_const.mul ((measurable_missedSumSG hSm hGm r
                ((measurable_blindMissCutoff m f ℓ r (J n)).add measurable_const)).min
                measurable_const)) |>.comp_aemeasurable hm]
      rw [mul_assoc, Finset.sum_mul]; rfl
    rw [hdiv_eq]
    have hs := mul_le_mul_right
      (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper_r r) (R : ℝ≥0∞)⁻¹
    refine hs.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_add (R : ℝ≥0∞)⁻¹, mul_add (R : ℝ≥0∞)⁻¹, mul_add (R : ℝ≥0∞)⁻¹,
      ← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞), ENNReal.inv_mul_cancel hRne hRtop, one_mul]
  -- Limits of `lhs23`, blind budget, blind slack, and `5 * K_ub * ℓ * C_lvl / T n`:
  have hlhs23_lim : Tendsto lhs23 atTop
      (𝓝 ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
        else tiltedRemoteLevelFloorDisc m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
          u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.inv_ne_top.mpr hRne))
    refine tendsto_finsetSum Finset.univ fun r _ => ?_
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]
      have h1 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp (hlim_blk r))
        (Or.inr (cpl_rx_sum_fin m f wM_loc r))
      have hlim_eq : ENNReal.ofReal (ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ))
          * (ENNReal.ofReal wM_loc * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
              rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r
                + (j : ℝ) / m.rate)))
          = ENNReal.ofReal wM_loc * rxXrunRateLower m f r := by
        unfold rxXrunRateLower; dsimp only [ρ_lo]; ring
      rw [← hlim_eq]; exact h1.congr fun _ => rfl
    · simp_rw [ite_eq_right hr]
      have h1 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp hlim_ratio)
        (Or.inr (cpl_tiltedRemote_fin m f c m.targetLatency (C_cap := C_cap) (α_b := p.αBlind)
          (w_b := p.wBlind r) (hwd0 r) c.discontinuities.coe_nonneg hC hℓ.le hu0 hu1 M p.kBlind r))
      rw [ENNReal.ofReal_one, one_mul] at h1; exact h1.congr fun _ => rfl
  have hslack_lim := cpl_blindSlack_avg_limsup_zero hD hR hwb0 S G hT_pos hT_tendsto hJ_ratio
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
  have hasym_am : ∀ n, AEMeasurable (asymObs n) P := fun n =>
    ((measurable_asymHorizonObs m f c u C_lvl ℓ hSm hGm (J n) (T n)).div_const
      _).comp_aemeasurable hm
  have hobs_int_eq : ∀ n, ∫⁻ ω, obs n ω ∂P = (∫⁻ ω, asymObs n ω ∂P) + (∫⁻ ω, s23Obs n ω ∂P) :=
    fun n => lintegral_add_left' (hasym_am n) (s23Obs n)
  have hlhs_rew : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
         else tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
           (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
           u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)
      = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
         else tiltedRemoteLevelFloorDisc m f c m.targetLatency (p.wDist r) (c.discontinuities : ℝ)
           u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r) := by
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    rw [hlam_r r, tiltedWeights_zero, tiltedTarget_zero]
  rw [hlhs_rew]
  calc interiorProb m f * bayesAsymRisk m f (syncWeights c)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _
      = interiorProb m f * bayesAsymRisk m f (syncWeights c) + liminf lhs23 atTop := by
        rw [hlhs23_lim.liminf_eq]
    _ ≤ liminf (fun n => ∫⁻ ω, asymObs n ω ∂P) atTop
          + liminf (fun n => (∫⁻ ω, s23Obs n ω ∂P)
              + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
                  else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
                    * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
              + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
                  else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                    * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))
              + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        add_le_add hasym_liminf (Filter.liminf_le_liminf (Eventually.of_forall hs23_int_ge)
          (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
          (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top)))
    _ ≤ liminf (fun n => (∫⁻ ω, obs n ω ∂P)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
                * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))
          + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        (cpl_add_liminf_le _ _).trans_eq (by
          congr 1; funext n; rw [hobs_int_eq n]; ac_rfl)
    _ ≤ limsup (fun n => (∫⁻ ω, obs n ω ∂P)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
                * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))
          + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        Filter.liminf_le_limsup (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
          (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
    _ ≤ limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
          + limsup (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
                * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)) atTop
          + limsup (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))) atTop
          + limsup (fun n => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        (cpl_limsup_add_le _ _).trans (add_le_add
          ((cpl_limsup_add_le _ _).trans (add_le_add (cpl_limsup_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u)
            + ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
          + 0
          + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
        rw [hbb_lim.limsup_eq, hK5_lim.limsup_eq]
        exact add_le_add (add_le_add (add_le_add hrf_obs le_rfl) hslack_lim) le_rfl
    _ = _ := by rw [add_zero, ← h6_eq]; ac_rfl

/-- **Branch 1 per-parameter lower bound (`lam = 0` + causal 1-RTT blind loss + Stage-1 Bayes):**
for every uncoded `Compared` solution `τ` and every admissible parameter bundle `p` with
`p.lam = 0`, `interiorProb * bayesAsymRisk + coupledStage23ForParam` is bounded above by
`τ.leastExpectedCost + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)`. -/
theorem coupled_branch1_param_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, τ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h' : H, |d.offset h'| ≤ f.offsetRange))
    {p : CoupledParam R} (hlam0 : p.lam = 0)
    (hp : p.Admissible c (effMissedWeightE2E m f c C_lvl u)
      (localMissedWeightE2E m f c u) (fun _ => 0))
    (hblind : CplBlindBound m f hR P D u p S G) :
    interiorProb m f * bayesAsymRisk m f (syncWeights c)
      + coupledStage23ForParam m f c (localMissedWeightE2E m f c u) u C_lvl p
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  have hlam_r : ∀ r : Fin R, p.lam r = 0 := fun r => congrFun hlam0 r
  rcases eq_or_lt_of_le (maxSyncFrameCost_nonneg m f c) with hCs0 | hCs_pos
  · have hCs0' : maxSyncFrameCost m f c = 0 := hCs0.symm
    have hsyncW0 : syncMissWeight m f c u = 0 := by unfold syncMissWeight; rw [hCs0']; simp
    have he2eC : e2eLevelCap m f c C_lvl = C_lvl := by unfold e2eLevelCap; rw [hCs0']; ring
    have heff_eq : effMissedWeightE2E m f c C_lvl u = effMissedWeight m c C_lvl u := by
      unfold effMissedWeightE2E; rw [he2eC, hsyncW0, sub_zero]
    have hloc_eq : localMissedWeightE2E m f c u = (c.missed : ℝ) := by
      unfold localMissedWeightE2E; rw [hsyncW0, sub_zero]
    have hbar0 := bayesAsymRisk_eq_zero_of_maxSyncFrameCost_zero m f c hR hCs0'
    have hded0 : coupledUnplMissWeight m c u C_lvl p.lam = 0 := by
      rw [hlam0]; exact coupledUnplMissWeight_zero m c u C_lvl
    have hp3 : p.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
        (coupledUnplMissWeight m c u C_lvl) := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
      refine ⟨h1, h2, h3, h4, fun r => ?_, ?_⟩
      · rw [hded0, add_zero, ← heff_eq]; simpa only [add_zero] using h5 r
      · rw [hded0, ← hloc_eq]; exact h6
    rw [hbar0, mul_zero, zero_add, hloc_eq, he2eC]
    simpa only [hded0, sub_zero] using
      coupled_branch3_param_lower_bound hD hB hex hR hu0 hu1 hC hpos hτ.carriesFrames
        hSm hGm hNm hN0 hNok hp3 hblind
  · set bPen : ℝ≥0∞ :=
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
    have hq0 : dualQuadPen c p.lam + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ) = 0 := by
      have hlam0' : p.lam = fun _ => 0 := funext fun r => by rw [hlam0]; rfl
      rw [hlam0', dualQuadPen_zero]
      simp only [tiltQuadShift_zero, Finset.sum_const_zero, zero_div, add_zero]
    have hbPen_ne : bPen ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
      (ENNReal.sum_ne_top.mpr fun r _ =>
        blindBudgetRate_ne_top m f hu0 hu1 hp.2.1 (hp.2.2.2.1 r) p.kBlind r)
    have hraw : interiorProb m f * bayesAsymRisk m f (syncWeights c)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then
                 ENNReal.ofReal (localMissedWeightE2E m f c u) * rxXrunRateLower m f r
               else tiltedRemoteLevelFloor m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_lvl p.αBlind (p.wBlind r) p.kBlind r)
        ≤ τ.leastExpectedCost P world lookahead c
          + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) + bPen := by
      have hgl := cpl_remote_grid_limit m f c hR hu0 hu1 hC hpos hp.1 hp.2.2.1
        (wM_loc_eff := localMissedWeightE2E m f c u)
        (scale := 1) (extra := interiorProb m f * bayesAsymRisk m f (syncWeights c))
        (rhs := τ.leastExpectedCost P world lookahead c
          + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) + bPen)
        (fun {ℓ C_cap M} hℓ hCcap hM hℓ_rtt => by
          simp only [one_mul]
          exact coupled_branch1_fixed_grid hD hB hex hR hτ hu0 hu1 hC hCcap hℓ hM hℓ_rtt hpos
            hCs_pos hSm hGm hNm hN0 hNok hlam0 hp hblind)
      simpa only [one_mul] using hgl
    -- Also get `interiorProb * bayesAsymRisk ≤ RHS` from `p₀` with all zeros:
    have hstage1 : interiorProb m f * bayesAsymRisk m f (syncWeights c)
        ≤ τ.leastExpectedCost P world lookahead c
          + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
      let p₀ : CoupledParam R :=
        { lam := 0, wDist := 0, wBlind := 0, αBlind := 0, kBlind := 0 }
      have hp₀ : p₀.Admissible c (effMissedWeightE2E m f c C_lvl u)
          (localMissedWeightE2E m f c u) (fun _ => 0) :=
        ⟨admissibleDual_zero c hpos, zero_lt_one, fun _ => le_rfl, fun _ => le_rfl,
          fun r => by
            have h0 := hp.2.2.2.2.1 r
            have h1 := hp.2.2.1 r
            have h2 := hp.2.2.2.1 r
            dsimp only [p₀, Pi.zero_apply]; linarith,
          hp.2.2.2.2.2⟩
      have hgl0 := cpl_remote_grid_limit m f c hR hu0 hu1 hC hpos hp₀.1 hp₀.2.2.1
        (wM_loc_eff := localMissedWeightE2E m f c u)
        (scale := 1) (extra := interiorProb m f * bayesAsymRisk m f (syncWeights c))
        (rhs := τ.leastExpectedCost P world lookahead c
          + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u))
        (fun {ℓ C_cap M} hℓ hCcap hM hℓ_rtt => by
          have hb0 : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              blindBudgetRate m f u p₀.αBlind (p₀.wBlind r) p₀.kBlind r = 0 := by
            simp [p₀, blindBudgetRate_zero_weight]
          simpa only [one_mul, hb0, add_zero] using
            coupled_branch1_fixed_grid hD hB hex hR hτ hu0 hu1 hC hCcap hℓ hM hℓ_rtt hpos
              hCs_pos hSm hGm hNm hN0 hNok rfl hp₀ (cplBlindBound_of_zero m f hR P D u rfl S G))
      exact le_self_add.trans hgl0
    unfold coupledStage23ForParam; dsimp only
    rw [hq0, ENNReal.ofReal_zero, zero_add]
    exact cpl_add_tsub_le hstage1 hraw hbPen_ne

/-! ### 6E.4 Branch 2: Gauge-fiber coupled Bayes asymmetry + sync + disturbance + blind loss -/

/-- Globally measurable stall-deficit excess `eH` for Branch 2: bounded uniformly by
`3 * (C_sync + C_var + B_lam + C_lvl) * (1 + t0 + Δ₀)` and vanishes eventually on every regular
draw `d'`, so its `P`-integral (and hence its gauge-fiber average) vanishes as `n → ∞`. -/
private def cplBranch2StallExcess [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (hR : 0 < R) (c : Weights) (u C_cap C_lvl ℓ : ℝ) (M : ℕ) (p : CoupledParam R)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (K_sync K_main C_exc ded M_unpl_rate stallRate : ℝ)
    (J₀ J₁ J : ℕ) (T : ℝ) (d' : Draw H R) : ℝ≥0∞ :=
  let t0 := allStartMax m f hR
  let Δ₀ := Real.exp m.clockTolerance / m.rate
  (StallSet S).indicator
    (fun d₁ =>
      ENNReal.ofReal (stallRate * ((T + t0 + Δ₀) / T))
        - cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
            J₀ J₁ J T d₁ / ENNReal.ofReal T)
    d'

private theorem measurable_cplBranch2StallExcess [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (hR : 0 < R) (c : Weights) {u C_cap C_lvl ℓ : ℝ}
    (hu1 : u < 1) (M : ℕ) {p : CoupledParam R} (hwd0 : ∀ r, 0 ≤ p.wDist r)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (K_sync K_main C_exc ded M_unpl_rate stallRate : ℝ) (J₀ J₁ J : ℕ) (T : ℝ) :
    Measurable (cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
      M_unpl_rate stallRate J₀ J₁ J T) := by
  unfold cplBranch2StallExcess
  exact (measurable_const.sub ((measurable_cplGaugeObs m f hR c hu1 M hwd0 hSm hGm K_sync K_main
    C_exc ded M_unpl_rate J₀ J₁ J T).div_const _)).indicator (measurableSet_stallSet hSm)

/-- Reverse-Fatou vanishing limit for `cplBranch2StallExcess` under `P` (hence also for its
gauge-fiber average via `lintegral_gaugeFiber_le`). -/
private theorem cpl_branch2_stall_excess_limsup_zero [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (hR : 0 < R)
    (c : Weights) {u C_cap C_lvl ℓ : ℝ} (hu1 : u < 1) (hC : 0 ≤ C_lvl) (_hℓ : 0 < ℓ) (M : ℕ)
    {p : CoupledParam R} {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (K_sync K_main C_exc : ℝ) {J₀ : ℕ} {J₁ J : ℕ → ℕ} {T : ℕ → ℝ}
    (hT_pos : ∀ n, 1 < T n) (hT_tendsto : Tendsto T atTop atTop)
    (hJ_ratio : Tendsto (fun n => (J n : ℝ) * ℓ / T n) atTop (𝓝 1))
    (hJ_le_T : ∀ n, (J n : ℝ) * ℓ ≤ T n) :
    let R_b := 2 * maxHostRtt m f
    let C_sync := maxSyncFrameCost m f c
    let C_var := coupledVarCapAt m c u C_lvl R_b p.lam
    let B_lam := coupledShiftBudgetAt R_b p.lam
    let W_unp := 2 * (C_sync + C_var + B_lam + C_lvl)
    let ded := coupledFiberMissWeight m f c u C_lvl p.lam
    let M_unpl_rate := 12 * (R : ℝ) * W_unp
    let stallRate := 3 * (C_sync + C_var + B_lam + C_lvl)
    limsup (fun n => ∫⁻ ω, cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main
        C_exc ded M_unpl_rate stallRate J₀ (J₁ n) (J n) (T n) (D ω) ∂P) atTop ≤ 0 := by
  dsimp only
  have _ := hD.prob
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set R_b := 2 * maxHostRtt m f
  set C_sync := maxSyncFrameCost m f c
  set C_var := coupledVarCapAt m c u C_lvl R_b p.lam
  set B_lam := coupledShiftBudgetAt R_b p.lam
  set W_unp := 2 * (C_sync + C_var + B_lam + C_lvl)
  set ded := coupledFiberMissWeight m f c u C_lvl p.lam
  set M_unpl_rate := 12 * (R : ℝ) * W_unp
  set stallRate := 3 * (C_sync + C_var + B_lam + C_lvl)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hRb_nn : 0 ≤ R_b := by linarith [maxHostRtt_pos m f]
  have hCs_nn : 0 ≤ C_sync := maxSyncFrameCost_nonneg m f c
  have hCv_nn : 0 ≤ C_var := coupledVarCapAt_nonneg m c hu1 hC hRb_nn p.lam
  have hBl_nn : 0 ≤ B_lam := coupledShiftBudgetAt_nonneg hRb_nn p.lam
  have hW_nn : 0 ≤ W_unp := by dsimp only [W_unp]; linarith
  have hsr_nn : 0 ≤ stallRate := by dsimp only [stallRate]; linarith
  have hded_nn : 0 ≤ ded := coupledFiberMissWeight_nonneg m f c hu1 hC p.lam
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hded_div : ded / (R : ℝ) = syncMissCoeff u * W_unp * Δ₀ := by
    unfold ded coupledFiberMissWeight
    dsimp only [W_unp, C_sync, C_var, B_lam, R_b, Δ₀]
    field_simp [hRpos.ne', m.rate_pos.ne']
  have hded_ge12 : 12 * W_unp * Δ₀ ≤ ded / (R : ℝ) := by
    rw [hded_div]
    have h12 := syncMissCoeff_ge_12 u
    have : 0 ≤ W_unp * Δ₀ := mul_nonneg hW_nn hΔ₀.le
    nlinarith
  have hM_bound : ∀ n ω, cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main
        C_exc ded M_unpl_rate stallRate J₀ (J₁ n) (J n) (T n) (D ω)
      ≤ ENNReal.ofReal (stallRate * (1 + t0 + Δ₀)) := fun n ω => by
    unfold cplBranch2StallExcess
    by_cases hst : D ω ∈ StallSet S
    · rw [Set.indicator_of_mem hst]
      refine tsub_le_self.trans (ENNReal.ofReal_le_ofReal ?_)
      have hTn : 1 < T n := hT_pos n
      have hTn0 : 0 < T n := zero_lt_one.trans hTn
      have hfrac : (T n + t0 + Δ₀) / T n ≤ 1 + t0 + Δ₀ := by
        rw [div_le_iff₀ hTn0]; nlinarith
      exact mul_le_mul_of_nonneg_left hfrac hsr_nn
    · rw [Set.indicator_of_notMem hst]; exact zero_le
  have hae_zero : ∀ᵐ ω ∂P, limsup (fun n => cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G
        K_sync K_main C_exc ded M_unpl_rate stallRate J₀ (J₁ n) (J n) (T n) (D ω)) atTop ≤ 0 := by
    filter_upwards [hD.ae_regular] with ω hd
    set d' := D ω
    by_cases hst : d' ∈ StallSet S
    · by_cases hW0 : W_unp = 0
      · have hsr0 : stallRate = 0 := by dsimp only [stallRate, W_unp] at hW0 ⊢; linarith
        have hall0 : ∀ n, cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main
              C_exc ded M_unpl_rate stallRate J₀ (J₁ n) (J n) (T n) d' = 0 := fun n => by
          unfold cplBranch2StallExcess
          rw [Set.indicator_of_mem hst, hsr0, zero_mul, ENNReal.ofReal_zero, zero_tsub]
        simp_rw [hall0]; simp
      · have hWpos : 0 < W_unp := lt_of_le_of_ne hW_nn (Ne.symm hW0)
        have hst_mem : d' ∈ StallSet S := hst
        obtain ⟨r₀, K₀, hK₀⟩ := hst
        set C_off : ℝ := |d'.outAt f r₀ 0| + (K₀ : ℝ) * Δ₀
        have hCoff_nn : 0 ≤ C_off :=
          add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg K₀) hΔ₀.le)
        have hpt_ge : ∀ n, ENNReal.ofReal (12 * W_unp * ((J n : ℝ) * ℓ - C_off) / T n)
            ≤ cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
                J₀ (J₁ n) (J n) (T n) d' / ENNReal.ofReal (T n) := fun n => by
          have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
          rw [ENNReal.ofReal_div_of_pos hTn0]
          refine ENNReal.div_le_div_right ?_ _
          set K_r := outSampleFromM m f d' r₀ ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r₀))
          have hK_ge : (J n : ℝ) * ℓ - |d'.outAt f r₀ 0| ≤ (K_r : ℝ) * Δ₀ := by
            have h1 : (J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r₀) ≤ d'.outAt f r₀ K_r :=
              le_outAt_outSampleFromM hd r₀ _
            have h2 : d'.outAt f r₀ K_r - d'.outAt f r₀ 0 ≤ (K_r : ℝ) * Δ₀ := by
              rw [← Finset.sum_range_sub (d'.outAt f r₀) K_r]
              calc _ ≤ ∑ _k ∈ Finset.range K_r, Δ₀ :=
                    Finset.sum_le_sum fun k _ => (hd.outAt_succ_sub_bounds r₀ k).2
                _ = (K_r : ℝ) * Δ₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            linarith [le_abs_self (d'.outAt f r₀ 0), f.roundTrip_pos m.sender (m.host r₀)]
          have hmiss_ge : ((K_r : ℝ) - (K₀ : ℝ)) ≤ (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by
            rcases le_or_gt K_r K₀ with hle | hgt
            · have : (K_r : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hle
              linarith [Nat.cast_nonneg (α := ℝ) (missedBefore (playsSG S G d' r₀) K_r)]
            · have hnat : K_r - K₀ ≤ missedBefore (playsSG S G d' r₀) K_r := by
                unfold missedBefore
                have hsub : Finset.Ico K₀ K_r ⊆ Finset.range K_r := fun k hk =>
                  Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
                calc K_r - K₀ = ∑ _k ∈ Finset.Ico K₀ K_r, 1 := by simp [Nat.card_Ico]
                  _ ≤ ∑ k ∈ Finset.Ico K₀ K_r, missedAt (playsSG S G d' r₀) k :=
                      Finset.sum_le_sum fun k hk => by
                        have hnone : playsSG S G d' r₀ k = none := by
                          simp [playsSG, hK₀ k (Finset.mem_Ico.mp hk).1]
                        rw [missedAt_of_none hnone]
                  _ ≤ _ := Finset.sum_le_sum_of_subset hsub
              have hcast : ((K_r - K₀ : ℕ) : ℝ)
                  ≤ (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by exact_mod_cast hnat
              rwa [Nat.cast_sub hgt.le] at hcast
          have h1 : 12 * W_unp * ((J n : ℝ) * ℓ - C_off)
              ≤ (ded / (R : ℝ)) * (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by
            have h2 : (J n : ℝ) * ℓ - C_off ≤ ((K_r : ℝ) - (K₀ : ℝ)) * Δ₀ := by
              dsimp only [C_off]; linarith
            have h3 := mul_le_mul_of_nonneg_right hmiss_ge hΔ₀.le
            calc 12 * W_unp * ((J n : ℝ) * ℓ - C_off)
                ≤ 12 * W_unp * ((missedBefore (playsSG S G d' r₀) K_r : ℝ) * Δ₀) :=
                  mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
              _ = (12 * W_unp * Δ₀) * (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by ring
              _ ≤ (ded / (R : ℝ)) * (missedBefore (playsSG S G d' r₀) K_r : ℝ) :=
                  mul_le_mul_of_nonneg_right hded_ge12 (Nat.cast_nonneg _)
          have hRinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
          have hsingle : (missedBefore (playsSG S G d' r₀) K_r : ℝ≥0∞)
              ≤ ∑ r : Fin R, missedSumSG S G r
                  (fun d₁ => outSampleFromM m f d₁ r
                    ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d' := by
            rw [← missedSumSG_eq_missedBefore S G r₀
              (fun d₁ => outSampleFromM m f d₁ r₀
                ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r₀))) d']
            exact Finset.single_le_sum (f := fun r : Fin R => missedSumSG S G r
              (fun d₁ => outSampleFromM m f d₁ r
                ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d')
              (fun _ _ => zero_le) (Finset.mem_univ r₀)
          have hmiss_bd : ENNReal.ofReal (12 * W_unp * ((J n : ℝ) * ℓ - C_off))
              ≤ ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r
                  (fun d₁ => outSampleFromM m f d₁ r
                    ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d') := by
            calc _ ≤ ENNReal.ofReal
                  ((ded / (R : ℝ)) * (missedBefore (playsSG S G d' r₀) K_r : ℝ)) :=
                  ENNReal.ofReal_le_ofReal h1
              _ = ENNReal.ofReal (ded * (1 / (R : ℝ)))
                    * (missedBefore (playsSG S G d' r₀) K_r : ℝ≥0∞) := by
                  rw [ENNReal.ofReal_mul (div_nonneg hded_nn hRpos.le), ENNReal.ofReal_natCast,
                    div_eq_mul_one_div]
              _ = ENNReal.ofReal ded
                    * ((R : ℝ≥0∞)⁻¹ * (missedBefore (playsSG S G d' r₀) K_r : ℝ≥0∞)) := by
                  rw [ENNReal.ofReal_mul hded_nn, ← hRinv, mul_assoc]
              _ ≤ _ := mul_le_mul_right (mul_le_mul_right hsingle _) _
          have hcap_bd : ENNReal.ofReal (12 * W_unp * ((J n : ℝ) * ℓ - C_off))
              ≤ ENNReal.ofReal (M_unpl_rate * (T n + t0 + Δ₀)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
            have hle1 : 12 * W_unp ≤ M_unpl_rate := by dsimp only [M_unpl_rate]; nlinarith
            have hle2 : (J n : ℝ) * ℓ - C_off ≤ T n + t0 + Δ₀ := by linarith [hJ_le_T n]
            calc 12 * W_unp * ((J n : ℝ) * ℓ - C_off)
                ≤ 12 * W_unp * (T n + t0 + Δ₀) := mul_le_mul_of_nonneg_left hle2 (by positivity)
              _ ≤ M_unpl_rate * (T n + t0 + Δ₀) := mul_le_mul_of_nonneg_right hle1 (by linarith)
          unfold cplGaugeObs
          exact (le_min hmiss_bd hcap_bd).trans le_add_self
        have hlim1 : Tendsto (fun n => ((J n : ℝ) * ℓ - C_off) / T n) atTop (𝓝 1) := by
          have hrew : ∀ n, ((J n : ℝ) * ℓ - C_off) / T n = (J n : ℝ) * ℓ / T n - C_off / T n :=
            fun _ => sub_div _ _ _
          simp_rw [hrew]
          simpa only [sub_zero] using hJ_ratio.sub (tendsto_const_nhds.div_atTop hT_tendsto)
        have hlim2 : Tendsto (fun n => (T n + t0 + Δ₀) / T n) atTop (𝓝 1) := by
          have hrew : ∀ n, (T n + t0 + Δ₀) / T n = 1 + (t0 + Δ₀) / T n := fun n => by
            have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
            field_simp [hne]; ring
          simp_rw [hrew]
          simpa only [add_zero] using
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hT_tendsto)
        have hev1 : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ((J n : ℝ) * ℓ - C_off) / T n :=
          hlim1.eventually (Ioi_mem_nhds (by norm_num))
        have hev2 : ∀ᶠ n in atTop, (T n + t0 + Δ₀) / T n < 2 :=
          hlim2.eventually (Iio_mem_nhds (by norm_num))
        have hev0 : ∀ᶠ n in atTop, cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G K_sync
              K_main C_exc ded M_unpl_rate stallRate J₀ (J₁ n) (J n) (T n) d' = 0 := by
          filter_upwards [hev1, hev2] with n h1 h2
          unfold cplBranch2StallExcess
          rw [Set.indicator_of_mem hst_mem, tsub_eq_zero_iff_le]
          have hsr_eq : stallRate = 3 / 2 * W_unp := by dsimp only [stallRate, W_unp]; ring
          have hcmp : stallRate * ((T n + t0 + Δ₀) / T n)
              ≤ 12 * W_unp * ((J n : ℝ) * ℓ - C_off) / T n := by
            rw [hsr_eq, mul_div_assoc]; nlinarith
          exact (ENNReal.ofReal_le_ofReal hcmp).trans (hpt_ge n)
        have htend : Tendsto (fun n => cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G
              K_sync K_main C_exc ded M_unpl_rate stallRate J₀ (J₁ n) (J n) (T n) d')
            atTop (𝓝 0) :=
          tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)
        rw [htend.limsup_eq]
    · have hall0 : ∀ n, cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main
            C_exc ded M_unpl_rate stallRate J₀ (J₁ n) (J n) (T n) d' = 0 := fun n => by
        unfold cplBranch2StallExcess; rw [Set.indicator_of_notMem hst]
      simp_rw [hall0]; simp
  calc limsup (fun n => ∫⁻ ω, cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main
          C_exc ded M_unpl_rate stallRate J₀ (J₁ n) (J n) (T n) (D ω) ∂P) atTop
      ≤ ∫⁻ _ω, (0 : ℝ≥0∞) ∂P :=
        limsup_lintegral_le_of_bounded (μ := P) (M := ENNReal.ofReal (stallRate * (1 + t0 + Δ₀)))
          ENNReal.ofReal_ne_top hM_bound hae_zero
    _ = 0 := lintegral_zero

/-- Single-speaker tilted buffer-to-frame bridge at horizon `T`, used per-point on the Branch 2
gauge fiber `Q_good`. -/
private theorem cpl_buf_to_frameTilt_le [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d' : Draw H R} (hd' : d'.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u C_lvl ℓ T : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hplays : ∀ r k, σ.plays (drawWorld m f hex d' hd') lookahead r k = playsSG S G d' r k)
    (hstep : σ.WithinStep (drawWorld m f hex d' hd') lookahead u)
    (hoff : ∀ h : H, |d'.offset h| ≤ f.offsetRange)
    {lam : Fin R → ℝ} (hlam : AdmissibleDual c lam)
    {J M_eff : ℕ}
    (hT_eq : T = ((J + M_eff : ℕ) : ℝ) * ℓ + maxHostRtt m f + Real.exp m.clockTolerance / m.rate
      + 1)
    (hJ_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J : ℝ) * ℓ)
    {r : Fin R} (hr : m.host r ≠ m.sender) :
    let t0 := allStartMax m f hR
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let C_eff := excessMult m.clockTolerance u * C_lvl
    let K_r : Draw H R → ℕ := fun d₁ =>
      outSampleFromM m f d₁ r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
    bufLevelSumSGTarget m f (tiltedWeights c (lam r)) (tiltedTarget c m.targetLatency (lam r))
        C_lvl S G r K_r d'
      ≤ (∑' i : ℕ,
          if d'.captureAtM f i < T
              ∧ (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).isSome then
            ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
              (tiltedTarget c m.targetLatency (lam r)) C_eff
              ((Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).getD 0 - d'.captureAtM f i))
            * ENNReal.ofReal (d'.captureAtM f (i + 1) - d'.captureAtM f i) else 0)
        + min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
            * missedSumSG S G r (fun d₁ => K_r d₁ + 1) d')
            (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
        + ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u * (T + t0 + Δ₀))
        + ENNReal.ofReal (bridgeConstTarget m (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) C_lvl u) := by
  classical
  dsimp only
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set Rtt_max := maxHostRtt m f
  set Rtt := f.roundTrip m.sender (m.host r)
  set C_eff := excessMult m.clockTolerance u * C_lvl
  let w := drawWorld m f hex d' hd'
  let plays := σ.plays w lookahead
  have hplays_fun : ∀ r', plays r' = playsSG S G d' r' := fun r' => funext (hplays r')
  let K_r : Draw H R → ℕ := fun d₁ => outSampleFromM m f d₁ r ((J : ℝ) * ℓ + Rtt)
  set K := K_r d'
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hout0_abs : |d'.outAt f r 0| ≤ t0 :=
    (hd'.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
      ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
  have hout0_lt : d'.outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
    linarith [le_abs_self (d'.outAt f r 0), f.roundTrip_pos m.sender (m.host r)]
  have hK_lt_T : d'.outAt f r K < T := by
    have hkb := (outSampleFromM_bounds hd' r hout0_lt).2.2.2
    have hJM : (J : ℝ) * ℓ ≤ ((J + M_eff : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M_eff) hℓ.le
    have hRle : Rtt ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    linarith
  have hT_pos : 0 < T := by
    have h1 : (J : ℝ) * ℓ ≤ ((J + M_eff : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M_eff) hℓ.le
    linarith [maxHostRtt_pos m f]
  have hbr := sum_buf_level_le_accrued_target hex hd' σ lookahead hu0 hu1 hC hframes hstep hr
    (tiltedWeights c (lam r)) (tiltedTarget c m.targetLatency (lam r))
    (tiltedWeights_pos hpos hlam r) hK_lt_T.le
  dsimp only at hbr
  rw [bufLevelSumSGTarget_eq_finset hd']
  have hcongr : (∑ k ∈ Finset.range K,
        if d' ∈ S r k then
          ENNReal.ofReal ((d'.outAt f r (k + 1) - d'.outAt f r k)
            * min (levelPenalty (tiltedWeights c (lam r))
                (tiltedTarget c m.targetLatency (lam r))
                (d'.split m.sender (m.host r) * Rtt) (bufAtM m f d' r k (G r k d'))) C_lvl)
        else 0)
      = ∑ k ∈ Finset.range K,
        if (plays r k).isSome then
          ENNReal.ofReal ((d'.outAt f r (k + 1) - d'.outAt f r k)
            * min (levelPenalty (tiltedWeights c (lam r))
                (tiltedTarget c m.targetLatency (lam r))
                (d'.split m.sender (m.host r) * Rtt)
                (bufAtM m f d' r k ((plays r k).getD 0))) C_lvl)
        else 0 := Finset.sum_congr rfl fun k _ => by
    rw [hplays_fun r]; by_cases hS : d' ∈ S r k <;> simp [playsSG, hS]
  have hbuf_ub : (∑ k ∈ Finset.range K,
        if (plays r k).isSome then
          ENNReal.ofReal ((d'.outAt f r (k + 1) - d'.outAt f r k)
            * min (levelPenalty (tiltedWeights c (lam r))
                (tiltedTarget c m.targetLatency (lam r))
                (d'.split m.sender (m.host r) * Rtt)
                (bufAtM m f d' r k ((plays r k).getD 0))) C_lvl)
        else 0) ≤ ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)) := by
    calc _ ≤ ∑ k ∈ Finset.range K,
          ENNReal.ofReal ((d'.outAt f r (k + 1) - d'.outAt f r k) * C_lvl) :=
          Finset.sum_le_sum fun k _ => by
            split_ifs
            · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) ?_)
              have := (hd'.outAt_succ_sub_bounds r k).1
              have : 0 < Real.exp (-m.clockTolerance) / m.rate :=
                div_pos (Real.exp_pos _) m.rate_pos
              linarith
            · exact zero_le
      _ = ENNReal.ofReal ((d'.outAt f r K - d'.outAt f r 0) * C_lvl) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by
              have := (hd'.outAt_succ_sub_bounds r k).1
              have : 0 < Real.exp (-m.clockTolerance) / m.rate :=
                div_pos (Real.exp_pos _) m.rate_pos
              exact mul_nonneg (by linarith) hC,
            ← Finset.sum_mul, Finset.sum_range_sub (d'.outAt f r) K]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [neg_le_abs (d'.outAt f r 0)])
  have hft_eq : (∑' i : ℕ, if w.source.capture i < T ∧ (w.playTime plays r i).isSome then
        ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
          (tiltedTarget c m.targetLatency (lam r)) C_eff
          ((w.playTime plays r i).getD 0 - w.source.capture i))
        * ENNReal.ofReal (w.source.capture (i + 1) - w.source.capture i) else 0)
      = ∑' i : ℕ, if d'.captureAtM f i < T
            ∧ (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).isSome then
          ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
            (tiltedTarget c m.targetLatency (lam r)) C_eff
            ((Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).getD 0 - d'.captureAtM f i))
          * ENNReal.ofReal (d'.captureAtM f (i + 1) - d'.captureAtM f i) else 0 := by
    refine tsum_congr fun i => ?_
    have hcapM : d'.captureAtM f i = w.source.capture i := Draw.captureAtM_eq hd' i
    have hcapM1 : d'.captureAtM f (i + 1) = w.source.capture (i + 1) :=
      Draw.captureAtM_eq hd' (i + 1)
    have houtM : d'.outAtM f r = (w.speaker r).out := funext fun k => Draw.outAtM_eq hd' r k
    have hpt_eq : w.playTime plays r i = Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i := by
      unfold World.playTime; rw [houtM, hplays_fun r]
    simp only [hcapM, hcapM1, hpt_eq]
  have hms_eq : ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate
        * (missedBefore (plays r) (K + 1) : ℝ))
      = ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
        * missedSumSG S G r (fun d₁ => K_r d₁ + 1) d' := by
    rw [ENNReal.ofReal_mul (div_nonneg (mul_nonneg (bridgeMissCoeff_nonneg _ hu1) hC)
          m.rate_pos.le),
      ENNReal.ofReal_natCast, missedSumSG_eq_missedBefore, hplays_fun r]
  have hrate_le : ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u
        * max (T - d'.outAt f r 0) 0)
      ≤ ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u * (T + t0 + Δ₀)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (max_le (by linarith [neg_le_abs (d'.outAt f r 0)]) (by linarith))
      (tightBridgeRateErr_nonneg m _ hC))
  rw [hcongr]
  have hbr' : (∑ k ∈ Finset.range K,
        if (plays r k).isSome then
          ENNReal.ofReal ((d'.outAt f r (k + 1) - d'.outAt f r k)
            * min (levelPenalty (tiltedWeights c (lam r))
                (tiltedTarget c m.targetLatency (lam r))
                (d'.split m.sender (m.host r) * Rtt)
                (bufAtM m f d' r k ((plays r k).getD 0))) C_lvl)
        else 0)
      ≤ ((∑' i : ℕ, if d'.captureAtM f i < T
              ∧ (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).isSome then
            ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
              (tiltedTarget c m.targetLatency (lam r)) C_eff
              ((Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).getD 0 - d'.captureAtM f i))
            * ENNReal.ofReal (d'.captureAtM f (i + 1) - d'.captureAtM f i) else 0)
          + ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u
              * (T + t0 + Δ₀))
          + ENNReal.ofReal (bridgeConstTarget m (tiltedWeights c (lam r))
              (tiltedTarget c m.targetLatency (lam r)) C_lvl u))
        + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
            * missedSumSG S G r (fun d₁ => K_r d₁ + 1) d' := by
    calc _ ≤ (∑' i : ℕ, if d'.captureAtM f i < T
                ∧ (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).isSome then
              ENNReal.ofReal (frameLevelVal (tiltedWeights c (lam r))
                (tiltedTarget c m.targetLatency (lam r)) C_eff
                ((Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).getD 0 - d'.captureAtM f i))
              * ENNReal.ofReal (d'.captureAtM f (i + 1) - d'.captureAtM f i) else 0)
              + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                  * missedSumSG S G r (fun d₁ => K_r d₁ + 1) d'
              + ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (lam r)) C_lvl u
                  * (T + t0 + Δ₀))
              + ENNReal.ofReal (bridgeConstTarget m (tiltedWeights c (lam r))
                  (tiltedTarget c m.targetLatency (lam r)) C_lvl u) := by
          rw [← hft_eq, ← hms_eq]
          exact hbr.trans (add_le_add (add_le_add le_rfl hrate_le) le_rfl)
      _ = _ := by ac_rfl
  exact (cpl_le_add_min_of_le hbr' hbuf_ub).trans_eq (by ring)

/-- **Finite-horizon gauge-fiber coupled inequality (Branch 2 core):** for a single good interior
base draw `d` and a single finite horizon `T`, simultaneously lower-bounds `bayesAsymRiskAt` +
fiber-averaged remote `tiltedCellObs` by the fiber average of `cplGaugeObs`, the capped vanishing
startup remainder `rem2_pt`, the vanishing stall-excess `eH`, and the dual/bridge/grid rates. -/
private theorem cpl_branch2_fiber_bound [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hr : d.Regular f) (hs : d.Shaped f)
    (hoff : ∀ h : H, |d.offset h| ≤ f.offsetRange)
    (hint : ∀ i j t, ∃ k : ℤ, d.jitterCount i j t = (k : ℝ))
    (htxint : ∀ i t, ∃ k : ℤ, d.txJitterCount i t = (k : ℝ))
    (hrxint : ∀ j t, ∃ k : ℤ, d.rxJitterCount j t = (k : ℝ))
    (hZpos : 0 < fiberZ m f d.edgeSplits) (hZfin : fiberZ m f d.edgeSplits < ⊤)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u C_cap C_lvl ℓ T : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ)
    {M : ℕ} (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N)
    (hae_good : ∀ᵐ δ ∂(fiberMeasure m f d.edgeSplits), d.gaugeShift m f (extendDelta m δ) ∉ N)
    (hNok : ∀ (d' : Draw H R) (hd' : d'.Regular f), d'.Shaped f → d' ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d' hd') lookahead r' k = playsSG S G d' r' k)
        ∧ σ.WithinStep (drawWorld m f hex d' hd') lookahead u
        ∧ (∀ r' : Fin R, Tame (d'.outage m.sender (m.host r')))
        ∧ (∀ h' : H, |d'.offset h'| ≤ f.offsetRange))
    {p : CoupledParam R} (hlam : AdmissibleDual c p.lam) (hwd0 : ∀ r, 0 ≤ p.wDist r)
    {J₀ J₁ J M_eff : ℕ} (hJ₀J₁ : J₀ ≤ J₁) (hJ₁J : J₁ ≤ J)
    (hJ₀_lo : allStartMax m f hR + 2 * maxHostRtt m f + Real.exp m.clockTolerance / m.rate
      < (J₀ : ℝ) * ℓ)
    (hJ₁_J : ∀ r : Fin R, (J₁ : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
      + Real.exp m.clockTolerance / m.rate < (J : ℝ) * ℓ)
    (hT_eq : T = ((J + M_eff : ℕ) : ℝ) * ℓ + maxHostRtt m f + Real.exp m.clockTolerance / m.rate
      + 1) :
    let t0 := allStartMax m f hR
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let Rtt_max := maxHostRtt m f
    let R_b := 2 * Rtt_max
    let C_sync := maxSyncFrameCost m f c
    let C_var := coupledVarCapAt m c u C_lvl R_b p.lam
    let B_lam := coupledShiftBudgetAt R_b p.lam
    let C_eff := excessMult m.clockTolerance u * C_lvl
    let K_sync := 4 * C_var + 10 * C_sync
    let K_main := (R : ℝ) * (C_eff + B_lam)
    let W_unp := 2 * (C_sync + C_var + B_lam + C_lvl)
    let C_exc := (R : ℝ) * W_unp * Real.exp (2 * m.clockTolerance) / (1 - u)
    let ded := coupledFiberMissWeight m f c u C_lvl p.lam
    let M_unpl_rate := 12 * (R : ℝ) * W_unp
    let stallRate := 3 * (C_sync + C_var + B_lam + C_lvl)
    let Q_tilt := (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ)
    let L_thr := levelThreshold c m.targetLatency (K_main + C_exc) + 2 * Δ₀
    let K_ub := 1 + m.rate * Real.exp m.clockTolerance * ((J : ℝ) * ℓ + Rtt_max + t0)
    let Const2_fn : Draw H R → ℝ≥0∞ := fun d' =>
      ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m (tiltedWeights c (p.lam r))
          (tiltedTarget c m.targetLatency (p.lam r)) C_lvl u) / (R : ℝ))
        + ∑ r : Fin R, ENNReal.ofReal W_unp * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d'
            + ENNReal.ofReal (L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
              + (3 / (1 - u)) * Δ₀ + 2 * t0))
    let rem2_pt : Draw H R → ℝ≥0∞ := fun d' =>
      min (Const2_fn d' / ENNReal.ofReal T) (ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀)))
    let eH : Draw H R → ℝ≥0∞ := cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G K_sync
      K_main C_exc ded M_unpl_rate stallRate J₀ J₁ J T
    ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits * (T - t0))
      + ∫⁻ δ, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then 0
           else tiltedCellObs m f (tiltedWeights c (p.lam r))
             (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
             u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
             (d.gaugeShift m f (extendDelta m δ))) ∂(fiberMeasure m f d.edgeSplits)
      ≤ (∫⁻ δ, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
            J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits))
        + (∫⁻ δ, rem2_pt (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T
            ∂(fiberMeasure m f d.edgeSplits))
        + (∫⁻ δ, eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T
            ∂(fiberMeasure m f d.edgeSplits))
        + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
            * (T + t0 + Δ₀))
        + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) := by
  classical
  dsimp only
  have _ := isProbabilityMeasure_fiberMeasure hZpos hZfin
  let s := d.edgeSplits
  let μ := fiberMeasure m f s
  have hs_ioo : ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1 := fun z => hr.split_mem _ _
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set Rtt_max := maxHostRtt m f
  set R_b := 2 * Rtt_max
  set C_sync := maxSyncFrameCost m f c
  set C_var := coupledVarCapAt m c u C_lvl R_b p.lam
  set B_lam := coupledShiftBudgetAt R_b p.lam
  set C_eff := excessMult m.clockTolerance u * C_lvl
  set K_sync := 4 * C_var + 10 * C_sync
  set K_main := (R : ℝ) * (C_eff + B_lam)
  set W_unp := 2 * (C_sync + C_var + B_lam + C_lvl)
  set C_exc := (R : ℝ) * W_unp * Real.exp (2 * m.clockTolerance) / (1 - u)
  set ded := coupledFiberMissWeight m f c u C_lvl p.lam
  set M_unpl_rate := 12 * (R : ℝ) * W_unp
  set stallRate := 3 * (C_sync + C_var + B_lam + C_lvl)
  set Q_tilt := (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ)
  set L_thr := levelThreshold c m.targetLatency (K_main + C_exc) + 2 * Δ₀
  set K_ub := 1 + m.rate * Real.exp m.clockTolerance * ((J : ℝ) * ℓ + Rtt_max + t0)
  let Const2_fn : Draw H R → ℝ≥0∞ := fun d' =>
    ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m (tiltedWeights c (p.lam r))
        (tiltedTarget c m.targetLatency (p.lam r)) C_lvl u) / (R : ℝ))
      + ∑ r : Fin R, ENNReal.ofReal W_unp * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d'
          + ENNReal.ofReal (L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
            + (3 / (1 - u)) * Δ₀ + 2 * t0))
  let rem2_pt : Draw H R → ℝ≥0∞ := fun d' =>
    min (Const2_fn d' / ENNReal.ofReal T) (ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀)))
  let eH : Draw H R → ℝ≥0∞ := cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G K_sync
    K_main C_exc ded M_unpl_rate stallRate J₀ J₁ J T
  let K_r : Fin R → Draw H R → ℕ := fun r d₁ =>
    outSampleFromM m f d₁ r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have hRb_nn : 0 ≤ R_b := by linarith
  have hCs_nn : 0 ≤ C_sync := maxSyncFrameCost_nonneg m f c
  have hCv_nn : 0 ≤ C_var := coupledVarCapAt_nonneg m c hu1 hC hRb_nn p.lam
  have hBl_nn : 0 ≤ B_lam := coupledShiftBudgetAt_nonneg hRb_nn p.lam
  have hCeff_nn : 0 ≤ C_eff :=
    mul_nonneg (by unfold excessMult; have := sub_pos.mpr hu1; positivity) hC
  have hKsync_nn : 0 ≤ K_sync := by dsimp only [K_sync]; linarith
  have hKmain_nn : 0 ≤ K_main := mul_nonneg hRpos.le (add_nonneg hCeff_nn hBl_nn)
  have hW_nn : 0 ≤ W_unp := by dsimp only [W_unp]; linarith
  have hCexc_nn : 0 ≤ C_exc := by
    dsimp only [C_exc]; have := sub_pos.mpr hu1; positivity
  have hded_nn : 0 ≤ ded := coupledFiberMissWeight_nonneg m f c hu1 hC p.lam
  have hsr_nn : 0 ≤ stallRate := by dsimp only [stallRate]; linarith
  have hQt_nn : 0 ≤ Q_tilt :=
    div_nonneg (Finset.sum_nonneg fun r _ => tiltQuadShift_nonneg c (p.lam r)) hRpos.le
  have hJ₀_le_J : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
  have hJ_le_JM : (J : ℝ) * ℓ ≤ ((J + M_eff : ℕ) : ℝ) * ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M_eff) hℓ.le
  have hJ1_le_T : ((J₁ - J₀ : ℕ) : ℝ) * ℓ ≤ T := by
    have h1 : ((J₁ - J₀ : ℕ) : ℝ) ≤ ((J + M_eff : ℕ) : ℝ) := by
      exact_mod_cast (show J₁ - J₀ ≤ J + M_eff by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 hℓ.le
    linarith only [h2, hT_eq, hRtt_pos, hΔ₀]
  have hT_gt_t0 : t0 + 1 < T := by linarith only [hT_eq, hJ_le_JM, hJ₀_le_J, hJ₀_lo, hRtt_pos, hΔ₀]
  have hT_pos : 1 < T := by linarith only [hT_gt_t0, ht0_nn]
  have hT0 : 0 < T := zero_lt_one.trans hT_pos
  have hT_ne : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT0).ne'
  have hbar_le : bayesAsymRiskAt m f (syncWeights c) s ≤ C_sync :=
    bayesAsymRiskAt_le_maxAsymFrameCost hs_ioo hZpos hZfin (syncWeights c) hR
  have hbar_nn : 0 ≤ bayesAsymRiskAt m f (syncWeights c) s :=
    bayesAsymRiskAt_nonneg m f (syncWeights c) s
  have hshiftM_eq : ∀ δ, d.gaugeShiftM m f (extendDelta m δ) = d.gaugeShift m f (extendDelta m δ) :=
    fun δ => Draw.gaugeShiftM_eq_gaugeShift hs _
  have hcap0_abs : |d.captureAt f 0| ≤ t0 := cpl_abs_captureAt_zero_le hR hr (hoff m.sender)
  have hout0_abs_d : ∀ r : Fin R, |d.outAt f r 0| ≤ t0 := fun r =>
    (hr.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
      ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
  -- Partition `shiftBox m f` into `H_stall` and `Q`, with full-measure good subset `Q_good ⊆ Q`.
  let H_stall : Set (NonSender m → ℝ) :=
    shiftBox m f ∩ (fun δ => d.gaugeShiftM m f (extendDelta m δ)) ⁻¹' StallSet S
  let Q : Set (NonSender m → ℝ) := shiftBox m f \ H_stall
  let U_feas : Set (NonSender m → ℝ) :=
    {δ | ∀ z : Edge H, shiftEdgeSplits m f s δ z ∈ Set.Ioo (0 : ℝ) 1}
  have hHm : MeasurableSet H_stall :=
    (measurableSet_shiftBox m f).inter
      ((measurableSet_stallSet hSm).preimage (measurable_cplGaugeShiftM_ext_at m f d))
  have hQm : MeasurableSet Q := (measurableSet_shiftBox m f).diff hHm
  have hU_meas : MeasurableSet U_feas := by
    have : U_feas = ⋂ z : Edge H,
        (fun δ => shiftEdgeSplits m f s δ z) ⁻¹' Set.Ioo (0 : ℝ) 1 := by ext δ; simp [U_feas]
    rw [this]
    exact MeasurableSet.iInter fun z => measurableSet_Ioo.preimage
      (measurable_const.add
        (((measurable_extendDelta m _).sub (measurable_extendDelta m _)).div_const _))
  have hU_ae : ∀ᵐ δ ∂μ, δ ∈ U_feas := by
    rw [ae_iff]
    change (fiberZ m f s)⁻¹ * (volume.withDensity (fiberWeight m f s)) U_feasᶜ = 0
    rw [withDensity_apply _ hU_meas.compl]
    have h0 : ∫⁻ δ in U_feasᶜ, fiberWeight m f s δ ∂volume = 0 :=
      setLIntegral_eq_zero hU_meas.compl fun δ hδ => by
        simp only [Set.mem_compl_iff, U_feas, Set.mem_ofPred_eq, not_forall] at hδ
        obtain ⟨z, hz⟩ := hδ
        exact fiberWeight_eq_zero_of_notMem_Ioo hz
    rw [h0, mul_zero]
  let Q_good : Set (NonSender m → ℝ) :=
    Q ∩ U_feas ∩ (fun δ => d.gaugeShiftM m f (extendDelta m δ)) ⁻¹' Nᶜ
  have hQgm : MeasurableSet Q_good :=
    (hQm.inter hU_meas).inter (hNm.compl.preimage (measurable_cplGaugeShiftM_ext_at m f d))
  have hQg_sub_Q : Q_good ⊆ Q := Set.inter_subset_left.trans Set.inter_subset_left
  have hQg_sub_box : Q_good ⊆ shiftBox m f := hQg_sub_Q.trans Set.sdiff_subset
  have hQg_H_disj : Disjoint Q_good H_stall :=
    Set.disjoint_of_subset_left hQg_sub_Q disjoint_sdiff_self_left
  have hbox_meas : μ (shiftBox m f) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (measurableSet_shiftBox m f)
    rw [fiberMeasure_compl_shiftBox hs_ioo, add_zero, measure_univ] at h1; exact h1
  have hQ_sdiff_zero : μ (Q \ Q_good) = 0 := by
    have hsub : Q \ Q_good ⊆ U_feasᶜ ∪ (fun δ => d.gaugeShiftM m f (extendDelta m δ)) ⁻¹' N := by
      intro δ ⟨hδQ, hnot⟩
      by_cases hU : δ ∈ U_feas
      · right; by_contra hN; exact hnot ⟨⟨hδQ, hU⟩, hN⟩
      · left; exact hU
    have hN_zero : μ ((fun δ => d.gaugeShiftM m f (extendDelta m δ)) ⁻¹' N) = 0 := by
      have heq : (fun δ => d.gaugeShiftM m f (extendDelta m δ)) ⁻¹' N
          = {δ | ¬ d.gaugeShift m f (extendDelta m δ) ∉ N} := by
        ext δ; simp [hshiftM_eq δ]
      rw [heq]; exact ae_iff.mp hae_good
    exact measure_mono_null hsub (measure_union_null (ae_iff.mp hU_ae) hN_zero)
  have hμQg_eq : μ Q_good = μ Q := by
    have h1 : Q_good ∪ (Q \ Q_good) = Q := Set.union_sdiff_cancel hQg_sub_Q
    rw [← h1, measure_union disjoint_sdiff_self_right (hQm.diff hQgm), hQ_sdiff_zero, add_zero]
  have hμQg_add : μ Q_good + μ H_stall = 1 := by
    rw [hμQg_eq, ← measure_union disjoint_sdiff_self_left hHm,
      Set.sdiff_union_of_subset Set.inter_subset_left, hbox_meas]
  have hbox_sdiff_Qg : μ (shiftBox m f \ Q_good) = μ H_stall := by
    have h1 : shiftBox m f \ Q_good = H_stall ∪ (Q \ Q_good) := by
      ext δ; constructor
      · rintro ⟨h1, h2⟩
        by_cases hH : δ ∈ H_stall
        · exact Or.inl hH
        · exact Or.inr ⟨⟨h1, hH⟩, h2⟩
      · rintro (hH | ⟨⟨h1, _⟩, h2⟩)
        · exact ⟨hH.1, fun hQ => hQ.1.1.2 hH⟩
        · exact ⟨h1, h2⟩
    rw [h1, measure_union (Set.disjoint_of_subset_right Set.sdiff_subset disjoint_sdiff_self_right)
      (hQm.diff hQgm), hQ_sdiff_zero, add_zero]
  set α := (μ H_stall).toReal
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hμQg_real : (μ Q_good).toReal = 1 - α := by
    have h1 := congrArg ENNReal.toReal hμQg_add
    rw [ENNReal.toReal_add (measure_ne_top μ Q_good) (measure_ne_top μ H_stall),
      ENNReal.toReal_one] at h1
    linarith
  have hsplit_all : ∀ δ ∈ U_feas,
      ∀ i j, d.split i j + (extendDelta m δ j - extendDelta m δ i) / f.roundTrip i j
        ∈ Set.Ioo (0 : ℝ) 1 := fun δ hδ =>
    (shiftEdgeSplits_mem_Ioo_iff hs.split_swap (fun i => hr.split_mem i i) δ).mp hδ
  have hhr_δ : ∀ δ ∈ U_feas, (d.gaugeShift m f (extendDelta m δ)).Regular f :=
    fun δ hδ => hr.gaugeShift (extendDelta m δ) (hsplit_all δ hδ)
  have hhs_δ : ∀ δ ∈ U_feas, (d.gaugeShift m f (extendDelta m δ)).Shaped f :=
    fun δ hδ => hs.gaugeShift (extendDelta m δ) (hsplit_all δ hδ)
  set w := drawWorld m f hex d hr
  have hworld_eq : ∀ δ (hδ : δ ∈ U_feas),
      drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδ)
        = w.shiftHosts (extendDelta m δ)
            (hnet_of_gaugeShift hex hr (extendDelta m δ) fun i j => (hsplit_all δ hδ i j).1) :=
    fun δ hδ => drawWorld_gaugeShift hex hr (extendDelta m δ) (extendDelta_sender m δ)
      (hsplit_all δ hδ) (fun i j => hint i j _) (fun i => htxint i _) (fun j => hrxint j _)
  -- Measurability on the fiber for `cplGaugeObs`, `eH`, and `tiltedCellObs`:
  have hgObs_m : Measurable fun δ : NonSender m → ℝ =>
      cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
        J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) := by
    have hrew : (fun δ => cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
          M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)))
        = fun δ => cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
          M_unpl_rate J₀ J₁ J T (d.gaugeShiftM m f (extendDelta m δ)) :=
      funext fun δ => by rw [hshiftM_eq δ]
    rw [hrew]
    exact (measurable_cplGaugeObs m f hR c hu1 M hwd0 hSm hGm K_sync K_main C_exc ded M_unpl_rate
      J₀ J₁ J T).comp (measurable_cplGaugeShiftM_ext_at m f d)
  have heH_m : Measurable fun δ : NonSender m → ℝ =>
      eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T := by
    have hrew : (fun δ => eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T)
        = fun δ => eH (d.gaugeShiftM m f (extendDelta m δ)) * ENNReal.ofReal T :=
      funext fun δ => by rw [hshiftM_eq δ]
    rw [hrew]
    exact ((measurable_cplBranch2StallExcess m f hR c hu1 M hwd0 hSm hGm K_sync K_main C_exc ded
      M_unpl_rate stallRate J₀ J₁ J T).comp (measurable_cplGaugeShiftM_ext_at m f d)).mul_const _
  -- Universal stall-set coverage bound: `α * stallRate * (T + t0 + Δ₀)` is paid on `H_stall`!
  have hH_cover : ENNReal.ofReal (α * stallRate * (T + t0 + Δ₀))
      ≤ (∫⁻ δ in H_stall, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
            M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
        + (∫⁻ δ in H_stall, eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ) := by
    have hpt : ∀ δ ∈ H_stall, ENNReal.ofReal (stallRate * (T + t0 + Δ₀))
        ≤ cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
            J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ))
          + eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T := fun δ hδH => by
      have hst : d.gaugeShift m f (extendDelta m δ) ∈ StallSet S := by
        rw [← hshiftM_eq δ]; exact hδH.2
      have hdiv_le : ENNReal.ofReal (stallRate * ((T + t0 + Δ₀) / T))
          ≤ cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
              J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal T
            + eH (d.gaugeShift m f (extendDelta m δ)) := by
        dsimp only [eH, cplBranch2StallExcess]
        rw [Set.indicator_of_mem hst]
        exact le_add_tsub
      have hmul := mul_le_mul_left hdiv_le (ENNReal.ofReal T)
      rw [add_mul, ENNReal.div_mul_cancel hT_ne ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (mul_nonneg hsr_nn (div_nonneg (by linarith) hT0.le)),
        mul_assoc, div_mul_cancel₀ _ hT0.ne'] at hmul
      exact hmul
    calc ENNReal.ofReal (α * stallRate * (T + t0 + Δ₀))
        = ENNReal.ofReal (stallRate * (T + t0 + Δ₀)) * μ H_stall := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ H_stall),
            ← ENNReal.ofReal_mul (mul_nonneg hsr_nn (by linarith))]
          congr 1; dsimp only [α]; ring
      _ = ∫⁻ _ in H_stall, ENNReal.ofReal (stallRate * (T + t0 + Δ₀)) ∂μ :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ δ in H_stall, (cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
            M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ))
            + eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T) ∂μ :=
          setLIntegral_mono' hHm hpt
      _ = _ := lintegral_add_left hgObs_m _
  -- Upper bound on `avg_r (if remote then tiltedCellObs else 0)` for EVERY `d'`:
  have htcell_ub : ∀ d' : Draw H R, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then 0
         else tiltedCellObs m f (tiltedWeights c (p.lam r))
           (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
           u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁ d')
      ≤ ENNReal.ofReal (C_lvl * T) := fun d' => by
    calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (C_lvl * T) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
          by_cases hrl : m.host r = m.sender
          · rw [ite_eq_left hrl]; exact zero_le
          · rw [ite_eq_right hrl]
            exact (tiltedCellObs_le_cap m f _ _ (hwd0 r) c.discontinuities.coe_nonneg
              hC hℓ.le hu0 hu1 M p.kBlind r J₀ J₁ d').trans
              (ENNReal.ofReal_le_ofReal
                ((mul_le_mul_of_nonneg_right hJ1_le_T hC).trans_eq (mul_comm _ _)))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
  -- Case split on `1 / 2 ≤ α` vs `α < 1 / 2`!
  by_cases hα_big : 1 / 2 ≤ α
  · -- Case 1: `α ≥ 1 / 2` → `H_stall` alone dominates `bayesAsymRiskAt + avg_r tiltedCellObs`!
    have hlhs_le : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * (T - t0))
          + ∫⁻ δ, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else tiltedCellObs m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
                 (d.gaugeShift m f (extendDelta m δ))) ∂μ
        ≤ ENNReal.ofReal (α * stallRate * (T + t0 + Δ₀)) := by
      have h1 : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * (T - t0))
          ≤ ENNReal.ofReal (C_sync * (T + t0 + Δ₀)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul hbar_le (by linarith) (by linarith) hCs_nn)
      have h2 : ∫⁻ δ, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else tiltedCellObs m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
               (d.gaugeShift m f (extendDelta m δ))) ∂μ
          ≤ ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)) := by
        calc _ ≤ ∫⁻ _δ, ENNReal.ofReal (C_lvl * T) ∂μ := lintegral_mono fun δ => htcell_ub _
          _ = ENNReal.ofReal (C_lvl * T) := by rw [lintegral_const, measure_univ, mul_one]
          _ ≤ ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hC)
      calc _ ≤ ENNReal.ofReal (C_sync * (T + t0 + Δ₀)) + ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)) :=
            add_le_add h1 h2
        _ = ENNReal.ofReal ((C_sync + C_lvl) * (T + t0 + Δ₀)) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hCs_nn (by linarith))
              (mul_nonneg hC (by linarith))]; congr 1; ring
        _ ≤ ENNReal.ofReal (α * stallRate * (T + t0 + Δ₀)) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by linarith))
            dsimp only [stallRate]; nlinarith only [hα_big, hCs_nn, hCv_nn, hBl_nn, hC]
    have hsub1 : (∫⁻ δ in H_stall, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main
          C_exc ded M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
        ≤ ∫⁻ δ, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
          J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ := setLIntegral_le_lintegral H_stall _
    have hsub2 : (∫⁻ δ in H_stall, eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ)
        ≤ ∫⁻ δ, eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ :=
      setLIntegral_le_lintegral H_stall _
    have hcomb := (hlhs_le.trans hH_cover).trans (add_le_add hsub1 hsub2)
    calc _ ≤ (∫⁻ δ, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
              M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
            + (∫⁻ δ, eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ) := hcomb
      _ ≤ (∫⁻ δ, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
              M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
            + ((∫⁻ δ, rem2_pt (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ)
              + (∫⁻ δ, eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ)) :=
          add_le_add le_rfl le_add_self
      _ = (∫⁻ δ, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
              M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
            + (∫⁻ δ, rem2_pt (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ)
            + (∫⁻ δ, eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ) :=
          (add_assoc _ _ _).symm
      _ ≤ _ := le_self_add.trans le_self_add
  · -- Case 2: `α < 1 / 2`, so `μ Q_good = 1 - α > 1 / 2 > 0`!
    have hα_lt : α < 1 / 2 := not_le.mp hα_big
    have h1α_ge : 1 / 2 ≤ 1 - α := by linarith
    have hμQg_pos : 0 < μ Q_good := by
      by_contra h0
      have hQ0 : μ Q_good = 0 := le_antisymm (not_lt.mp h0) zero_le
      rw [hQ0, ENNReal.toReal_zero] at hμQg_real; linarith
    have hQg_nonempty : Q_good.Nonempty := by
      by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, measure_empty] at hμQg_pos; exact lt_irrefl 0 hμQg_pos
    obtain ⟨δ₀, hδ₀Qg⟩ := hQg_nonempty
    have hδ₀_parts : δ₀ ∈ Q ∧ δ₀ ∈ U_feas ∧ d.gaugeShift m f (extendDelta m δ₀) ∉ N :=
      ⟨hδ₀Qg.1.1, hδ₀Qg.1.2, by rw [← hshiftM_eq δ₀]; exact hδ₀Qg.2⟩
    -- Non-Zeno progress and common playback `p_play := playsSG S G d₀` on ALL of `Q_good`!
    have hprog_of_Qg : ∀ δ (hδ : δ ∈ Q_good), ∀ T_ev : Time, ∃ step,
        T_ev < σ.eventTime (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ))
          (hhr_δ δ hδ.1.2)) lookahead step := by
      intro δ hδ
      by_contra hno; push Not at hno; obtain ⟨T₀, hT₀⟩ := hno
      set d' := d.gaugeShift m f (extendDelta m δ)
      have hd' := hhr_δ δ hδ.1.2
      have hδN : d' ∉ N := by dsimp only [d']; rw [← hshiftM_eq δ]; exact hδ.2
      set wδ := drawWorld m f hex d' hd'
      let r₀ : Fin R := ⟨0, hR⟩
      obtain ⟨b₀, hb₀⟩ := hd'.asked_unbounded hex r₀ T₀
      have hstall : d' ∈ StallSet S := by
        refine ⟨r₀, (wδ.speaker r₀).first b₀, fun k hk => ?_⟩
        have hnone : σ.plays wδ lookahead r₀ k = none :=
          σ.plays_eq_none_of_stalled wδ lookahead hT₀ r₀ hb₀ hk
        have hsg := (hNok d' hd' (hhs_δ δ hδ.1.2) hδN).1 r₀ k
        rw [hnone] at hsg; intro hSk; simp [playsSG, hSk] at hsg
      exact hδ.1.1.2 ⟨hδ.1.1.1, by simp only [Set.mem_preimage, hshiftM_eq δ]; exact hstall⟩
    set d₀ := d.gaugeShift m f (extendDelta m δ₀)
    have hd₀ := hhr_δ δ₀ hδ₀_parts.2.1
    set w₀ := drawWorld m f hex d₀ hd₀
    set p_play := playsSG S G d₀
    have hplays_δ₀ : ∀ r k, σ.plays w₀ lookahead r k = p_play r k :=
      (hNok d₀ hd₀ (hhs_δ δ₀ hδ₀_parts.2.1) hδ₀_parts.2.2).1
    have hstep_δ₀ : σ.WithinStep w₀ lookahead u :=
      (hNok d₀ hd₀ (hhs_δ δ₀ hδ₀_parts.2.1) hδ₀_parts.2.2).2.1
    have hprog₀ := hprog_of_Qg δ₀ hδ₀Qg
    have hplays_eq : ∀ δ ∈ Q_good, playsSG S G (d.gaugeShift m f (extendDelta m δ)) = p_play := by
      intro δ hδ
      set d' := d.gaugeShift m f (extendDelta m δ)
      have hd' := hhr_δ δ hδ.1.2
      have hδN : d' ∉ N := by dsimp only [d']; rw [← hshiftM_eq δ]; exact hδ.2
      set wδ := drawWorld m f hex d' hd'
      have hprog_δ := hprog_of_Qg δ hδ
      have hw0_eq := hworld_eq δ₀ hδ₀_parts.2.1
      have hwδ_eq := hworld_eq δ hδ.1.2
      have hcomp := World.shiftHosts_shiftHosts w (extendDelta m δ₀) (extendDelta m δ)
        (hnet_of_gaugeShift hex hr (extendDelta m δ₀)
          fun i j => (hsplit_all δ₀ hδ₀_parts.2.1 i j).1)
        (hnet_of_gaugeShift hex hr (extendDelta m δ) fun i j => (hsplit_all δ hδ.1.2 i j).1)
      have hnet_rel : ∀ i j t q a, w₀.network.deliver i j t q = some a →
          t + (extendDelta m δ i - extendDelta m δ₀ i)
            < w₀.network.reach i j t q + (extendDelta m δ j - extendDelta m δ₀ j) := by
        intro i j t q a ha
        dsimp only [w₀] at ha ⊢; rw [hw0_eq] at ha ⊢
        simp only [World.shiftHosts, Option.map_eq_some_iff] at ha ⊢
        obtain ⟨a₀, ha₀, rfl⟩ := ha
        have h1 := hnet_of_gaugeShift hex hr (extendDelta m δ)
          (fun i j => (hsplit_all δ hδ.1.2 i j).1) i j (t - extendDelta m δ₀ i) q a₀ ha₀
        linarith
      have hrel : wδ = w₀.shiftHosts
          (fun h => extendDelta m δ h - extendDelta m δ₀ h) hnet_rel := by
        have hsh_congr : ∀ {w₁ w₂ : World H R} (hw : w₁ = w₂) (Δ' : H → ℝ) h1 h2,
            w₁.shiftHosts Δ' h1 = w₂.shiftHosts Δ' h2 := by rintro _ _ rfl _ _ _; rfl
        exact (hwδ_eq.trans hcomp.symm).trans (hsh_congr hw0_eq.symm _ _ _)
      have hΔs : extendDelta m δ w₀.sender - extendDelta m δ₀ w₀.sender = 0 := by
        have hsnd : w₀.sender = m.sender := rfl
        rw [hsnd, extendDelta_sender, extendDelta_sender, sub_self]
      have hprog' : ∀ T_ev : Time, ∃ step,
          T_ev < σ.eventTime (w₀.shiftHosts (fun h => extendDelta m δ h - extendDelta m δ₀ h)
            hnet_rel) lookahead step := by rw [← hrel]; exact hprog_δ
      have hsh := σ.plays_shiftHosts w₀ lookahead
        (fun h => extendDelta m δ h - extendDelta m δ₀ h) hΔs hnet_rel hprog₀ hprog'
      rw [← hrel] at hsh
      funext r k
      rw [← (hNok d' hd' (hhs_δ δ hδ.1.2) hδN).1 r k, hsh, hplays_δ₀ r k]
    -- Basic capture-grid facts for `F_cap := Nat.find (hr.capture_unbounded T)`:
    set F_cap := Nat.find (hr.capture_unbounded T)
    have hF_ge : T ≤ d.captureAt f F_cap := Nat.find_spec (hr.capture_unbounded T)
    have hF_lt : d.captureAt f F_cap < T + Δ₀ := by
      by_cases h0 : F_cap = 0
      · rw [h0] at hF_ge; linarith [le_abs_self (d.captureAt f 0)]
      · have hprev : d.captureAt f (F_cap - 1) < T :=
          not_le.mp (Nat.find_min (hr.capture_unbounded T) (by omega))
        have hst := (hr.captureAt_succ_sub_bounds (F_cap - 1)).2
        rw [Nat.sub_add_cancel (by omega)] at hst; linarith
    have hcap_ge : ∀ i, F_cap ≤ i → T ≤ d.captureAt f i := fun i hi =>
      hF_ge.trans ((hr.deviceTime_strict none _).monotone
        (div_le_div_of_nonneg_right (by exact_mod_cast hi) m.rate_pos.le))
    have hΔcap_nn : ∀ i, 0 ≤ d.captureAt f (i + 1) - d.captureAt f i := fun i => by
      have := (hr.captureAt_succ_sub_bounds i).1
      have : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
      linarith
    have hdur_le : ∑ i ∈ Finset.range F_cap, (d.captureAt f (i + 1) - d.captureAt f i)
        ≤ T + t0 + Δ₀ := by
      rw [Finset.sum_range_sub (d.captureAt f) F_cap]; linarith [neg_le_abs (d.captureAt f 0)]
    have hdur_ge : T - t0
        ≤ ∑ i ∈ Finset.range F_cap, (d.captureAt f (i + 1) - d.captureAt f i) := by
      rw [Finset.sum_range_sub (d.captureAt f) F_cap]; linarith [le_abs_self (d.captureAt f 0)]
    have hRinv_eq : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
    -- For every `δ ∈ Q_good`, `d_δ.captureAt = d.captureAt`, `d_δ.outAt = d.outAt + δ`, and
    -- `playTime` shifts by `+ δ`:
    have hcap_d' : ∀ δ (hδ : δ ∈ Q_good) i,
        (d.gaugeShift m f (extendDelta m δ)).captureAt f i = d.captureAt f i := fun δ hδ i => by
      change (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ))
        (hhr_δ δ hδ.1.2)).source.capture i = _
      rw [hworld_eq δ hδ.1.2]; rfl
    have hout_d' : ∀ δ (hδ : δ ∈ Q_good) r k,
        (d.gaugeShift m f (extendDelta m δ)).outAt f r k
          = d.outAt f r k + extendDelta m δ (m.host r) := fun δ hδ r k => by
      change ((drawWorld m f hex (d.gaugeShift m f (extendDelta m δ))
        (hhr_δ δ hδ.1.2)).speaker r).out k = _
      rw [hworld_eq δ hδ.1.2]; rfl
    have hpt_d' : ∀ δ (hδ : δ ∈ Q_good) r i,
        Spec.playTime ((d.gaugeShift m f (extendDelta m δ)).outAtM f r)
            (playsSG S G (d.gaugeShift m f (extendDelta m δ)) r) i
          = (w.playTime p_play r i).map (· + extendDelta m δ (m.host r)) := fun δ hδ r i => by
      set d' := d.gaugeShift m f (extendDelta m δ)
      have hd' := hhr_δ δ hδ.1.2
      have houtM : d'.outAtM f r = ((drawWorld m f hex d' hd').speaker r).out :=
        funext fun k => Draw.outAtM_eq hd' r k
      rw [houtM, hplays_eq δ hδ]
      change (drawWorld m f hex d' hd').playTime p_play r i = _
      rw [hworld_eq δ hδ.1.2, World.playTime_shiftHosts]; rfl
    -- Define the finite-sum tilted frame observable `frameTiltSum δ` and base frame observable
    -- `syncBaseSum δ` (both manifestly measurable in `δ`):
    let tiltTerm (i : ℕ) (δ : NonSender m → ℝ) : ℝ≥0∞ :=
      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if PlaysFrame (p_play r) i then
          ENNReal.ofReal (frameLevelVal (tiltedWeights c (p.lam r))
            (tiltedTarget c m.targetLatency (p.lam r)) C_eff
            ((w.playTime p_play r i).getD 0 - d.captureAt f i + extendDelta m δ (m.host r)))
        else 0) * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i)
    let syncTerm (i : ℕ) (δ : NonSender m → ℝ) : ℝ≥0∞ :=
      (if ∀ r : Fin R, PlaysFrame (p_play r) i then
        min (ENNReal.ofReal K_sync)
          (ENNReal.ofReal ((c.sync : ℝ) * varFin fun r : Fin R =>
            (w.playTime p_play r i).getD 0 - d.captureAt f i + extendDelta m δ (m.host r)))
       else 0) * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i)
    let lvlTerm (i : ℕ) (δ : NonSender m → ℝ) : ℝ≥0∞ :=
      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if PlaysFrame (p_play r) i then
          ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
            ((w.playTime p_play r i).getD 0 - d.captureAt f i + extendDelta m δ (m.host r)))
        else 0) * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i)
    have hfv_meas : ∀ (c' : Weights) (targ cap : ℝ) (r : Fin R) (a : ℝ),
        Measurable fun δ : NonSender m → ℝ =>
          ENNReal.ofReal (frameLevelVal c' targ cap (a + extendDelta m δ (m.host r))) :=
      fun c' targ cap r a => by
        unfold frameLevelVal
        have hlin : Measurable fun δ : NonSender m → ℝ => a + extendDelta m δ (m.host r) :=
          measurable_const.add (measurable_extendDelta m (m.host r))
        exact ENNReal.measurable_ofReal.comp
          (((measurable_const.mul (hlin.max measurable_const)).add
            (measurable_const.mul ((hlin.sub measurable_const).pow_const 2))).min measurable_const)
    have htilt_m : ∀ i, Measurable (tiltTerm i) := fun i =>
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => by
        by_cases hp : PlaysFrame (p_play r) i
        · simp_rw [ite_eq_left hp]; exact hfv_meas _ _ _ r _
        · simp_rw [ite_eq_right hp]; exact measurable_const)).mul_const _
    have hsync_m : ∀ i, Measurable (syncTerm i) := fun i => by
      dsimp only [syncTerm]
      refine Measurable.mul_const ?_ _
      by_cases hall : ∀ r, PlaysFrame (p_play r) i
      · simp_rw [ite_eq_left hall]
        refine measurable_const.min (ENNReal.measurable_ofReal.comp (measurable_const.mul ?_))
        unfold varFin
        have hl : ∀ r : Fin R, Measurable fun δ : NonSender m → ℝ =>
            (w.playTime p_play r i).getD 0 - d.captureAt f i + extendDelta m δ (m.host r) :=
          fun r => measurable_const.add (measurable_extendDelta m (m.host r))
        have hmean : Measurable fun δ : NonSender m → ℝ =>
            (∑ r : Fin R, ((w.playTime p_play r i).getD 0 - d.captureAt f i
              + extendDelta m δ (m.host r))) / (R : ℝ) :=
          (Finset.measurable_sum Finset.univ fun r _ => hl r).div_const _
        exact (Finset.measurable_sum Finset.univ fun r _ =>
          ((hl r).sub hmean).pow_const 2).div_const _
      · simp_rw [ite_eq_right hall]; exact measurable_const
    have hlvl_m : ∀ i, Measurable (lvlTerm i) := fun i =>
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => by
        by_cases hp : PlaysFrame (p_play r) i
        · simp_rw [ite_eq_left hp]; exact hfv_meas _ _ _ r _
        · simp_rw [ite_eq_right hp]; exact measurable_const)).mul_const _
    -- Step A: Per-frame coupled fiber inequality on `Q_good` for each `i < F_cap`!
    have hper_i : ∀ i ∈ Finset.range F_cap,
        ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s
            * (d.captureAt f (i + 1) - d.captureAt f i))
          + ∫⁻ δ in Q_good, tiltTerm i δ ∂μ
        ≤ (∫⁻ δ in Q_good, syncTerm i δ ∂μ)
          + (∫⁻ δ in Q_good, lvlTerm i δ ∂μ)
          + (μ Q_good * ∑ r : Fin R, ENNReal.ofReal (W_unp
              * ((unplayedAt (p_play r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))))
          + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + coupledNegErr m c p.lam)
              * (d.captureAt f (i + 1) - d.captureAt f i))
          + ENNReal.ofReal (2 * α * (C_sync + C_var + B_lam)
              * (d.captureAt f (i + 1) - d.captureAt f i)) := by
      intro i hi
      set Δc := d.captureAt f (i + 1) - d.captureAt f i
      have hΔc0 : 0 ≤ Δc := hΔcap_nn i
      by_cases hall : ∀ r : Fin R, PlaysFrame (p_play r) i
      · -- Case A: all speakers play frame `i` → apply `fiber_frame_coupled_le` on `Q_good`!
        let ℓ_i : Fin R → ℝ := fun r => (w.playTime p_play r i).getD 0 - d.captureAt f i
        have hl_ge : ∀ δ ∈ Q_good, ∀ r : Fin R, -Δ₀ ≤ ℓ_i r + extendDelta m δ (m.host r) := by
          intro δ hδ r
          set d' := d.gaugeShift m f (extendDelta m δ)
          have hd' := hhr_δ δ hδ.1.2
          have hδN : d' ∉ N := by dsimp only [d']; rw [← hshiftM_eq δ]; exact hδ.2
          set wδ := drawWorld m f hex d' hd'
          have his : (w.playTime p_play r i).isSome :=
            (playTime_isSome_iff (w.speaker r).out (p_play r) i).mpr (hall r)
          obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp his
          have hpt_wδ : wδ.playTime (σ.plays wδ lookahead) r i
              = some (t₀ + extendDelta m δ (m.host r)) := by
            have hp_eq : σ.plays wδ lookahead = p_play := by
              funext r' k; rw [(hNok d' hd' (hhs_δ δ hδ.1.2) hδN).1 r' k, hplays_eq δ hδ]
            rw [hp_eq]
            dsimp only [wδ]; rw [hworld_eq δ hδ.1.2, World.playTime_shiftHosts, ht₀]; rfl
          have hge := playTime_sub_capture_ge_neg_step hex hd' σ lookahead hframes hpt_wδ
          have hcap_eq' : d'.captureAt f i = d.captureAt f i := hcap_d' δ hδ i
          rw [hcap_eq'] at hge
          simpa only [ℓ_i, ht₀, Option.getD_some, sub_add_eq_add_sub, Δ₀] using hge
        have hfc := fiber_frame_coupled_le hs_ioo hZpos hZfin c hR hu1 hC hpos hlam ℓ_i
          hQgm hQg_sub_box hl_ge
        dsimp only at hfc
        rw [hbox_sdiff_Qg] at hfc
        have hmul := mul_le_mul_left hfc (ENNReal.ofReal Δc)
        have htilt_eq : ∫⁻ δ in Q_good, tiltTerm i δ ∂μ
            = (∫⁻ δ in Q_good, ENNReal.ofReal ((∑ r : Fin R, frameLevelVal
                  (tiltedWeights c (p.lam r)) (tiltedTarget c m.targetLatency (p.lam r)) C_eff
                  (ℓ_i r + extendDelta m δ (m.host r))) / (R : ℝ)) ∂μ) * ENNReal.ofReal Δc := by
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun δ => ?_
          dsimp only [tiltTerm, ℓ_i]; congr 1
          simp_rw [ite_eq_left (hall _)]
          rw [hRinv_eq,
            ← ENNReal.ofReal_sum_of_nonneg fun r _ => frameLevelVal_nonneg _ _ hCeff_nn _,
            ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
        have hsync_lvl_eq : (∫⁻ δ in Q_good, (min (ENNReal.ofReal K_sync)
                (ENNReal.ofReal ((c.sync : ℝ) * varFin fun r => ℓ_i r + extendDelta m δ (m.host r)))
              + ENNReal.ofReal ((∑ r : Fin R, frameLevelVal c m.targetLatency K_main
                  (ℓ_i r + extendDelta m δ (m.host r))) / (R : ℝ))) ∂μ) * ENNReal.ofReal Δc
            = (∫⁻ δ in Q_good, syncTerm i δ ∂μ) + (∫⁻ δ in Q_good, lvlTerm i δ ∂μ) := by
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (hsync_m i)]
          refine lintegral_congr fun δ => ?_
          dsimp only [syncTerm, lvlTerm, ℓ_i]
          rw [ite_eq_left hall, add_mul]; congr 1; congr 1
          simp_rw [ite_eq_left (hall _)]
          rw [hRinv_eq,
            ← ENNReal.ofReal_sum_of_nonneg fun r _ => frameLevelVal_nonneg _ _ hKmain_nn _,
            ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
        rw [add_mul, add_mul, add_mul, ← ENNReal.ofReal_mul hbar_nn,
          ← ENNReal.ofReal_mul (add_nonneg (add_nonneg (dualQuadPen_nonneg c p.lam) hQt_nn)
            (coupledNegErr_nonneg m c p.lam)),
          ← ENNReal.ofReal_mul (by positivity)] at hmul
        rw [htilt_eq]; rw [hsync_lvl_eq] at hmul
        refine hmul.trans ?_
        have hzero_add : ∀ a b c1 c2 e : ℝ≥0∞, a + b + c1 + c2 ≤ a + b + e + c1 + c2 :=
          fun a b c1 c2 e => by
            calc a + b + c1 + c2 ≤ (a + b + e) + c1 + c2 :=
                  add_le_add (add_le_add le_self_add le_rfl) le_rfl
              _ = _ := by ac_rfl
        exact hzero_add _ _ _ _ _
      · -- Case B: some speaker `r₀` does NOT play frame `i` → paid by `μ Q_good * W_unp * Δc`!
        push Not at hall; obtain ⟨r₀, hr₀⟩ := hall
        have hK_ge : C_eff ≤ K_main := by
          dsimp only [K_main]; nlinarith only [hR1, hBl_nn, hCeff_nn]
        have hper_δ : ∀ δ, tiltTerm i δ
            ≤ lvlTerm i δ + ENNReal.ofReal (C_var * Δc) := fun δ => by
          dsimp only [tiltTerm, lvlTerm]
          rw [ENNReal.ofReal_mul hCv_nn, ← add_mul]
          refine mul_le_mul_left ?_ _
          have hsum_le : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if PlaysFrame (p_play r) i then
                  ENNReal.ofReal (frameLevelVal (tiltedWeights c (p.lam r))
                    (tiltedTarget c m.targetLatency (p.lam r)) C_eff
                    ((w.playTime p_play r i).getD 0 - d.captureAt f i + extendDelta m δ (m.host r)))
                 else 0)
              ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                ((if PlaysFrame (p_play r) i then
                    ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
                      ((w.playTime p_play r i).getD 0 - d.captureAt f i
                        + extendDelta m δ (m.host r)))
                  else 0)
                 + ENNReal.ofReal (|p.lam r| * levelScaleCap m c u C_lvl
                    + tiltQuadShift c (p.lam r))) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
            by_cases hp : PlaysFrame (p_play r) i
            · rw [ite_eq_left hp, ite_eq_left hp]
              have hfb := frameLevelVal_tilted_le_base m c hu1 hC hpos hlam hK_ge r
                ((w.playTime p_play r i).getD 0 - d.captureAt f i + extendDelta m δ (m.host r))
              exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
            · rw [ite_eq_right hp, ite_eq_right hp]; exact zero_le
          refine hsum_le.trans ?_
          rw [Finset.sum_add_distrib, mul_add]
          refine add_le_add le_rfl ?_
          rw [hRinv_eq, ← ENNReal.ofReal_sum_of_nonneg fun r _ =>
              add_nonneg (mul_nonneg (abs_nonneg _) (levelScaleCap_nonneg m c hu1 hC))
                (tiltQuadShift_nonneg c _),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [one_div_mul_eq_div]
          unfold C_var coupledVarCapAt
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => add_le_add ?_ le_rfl)
            hRpos.le
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        have htilt_int : ∫⁻ δ in Q_good, tiltTerm i δ ∂μ
            ≤ (∫⁻ δ in Q_good, lvlTerm i δ ∂μ) + μ Q_good * ENNReal.ofReal (C_var * Δc) := by
          calc _ ≤ ∫⁻ δ in Q_good, (lvlTerm i δ + ENNReal.ofReal (C_var * Δc)) ∂μ :=
                setLIntegral_mono' hQgm fun δ _ => hper_δ δ
            _ = (∫⁻ δ in Q_good, lvlTerm i δ ∂μ) + ENNReal.ofReal (C_var * Δc) * μ Q_good := by
                rw [lintegral_add_right _ measurable_const, setLIntegral_const]
            _ = _ := by rw [mul_comm]
        have hdom_unp : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * Δc)
              + μ Q_good * ENNReal.ofReal (C_var * Δc)
            ≤ μ Q_good * ∑ r : Fin R, ENNReal.ofReal (W_unp
                * ((unplayedAt (p_play r) i : ℝ) * Δc)) := by
          have hr₀_unp : (unplayedAt (p_play r₀) i : ℝ) = 1 := by
            rw [unplayedAt_of_not hr₀, Nat.cast_one]
          have hsingle : ENNReal.ofReal (W_unp * Δc)
              ≤ ∑ r : Fin R, ENNReal.ofReal (W_unp * ((unplayedAt (p_play r) i : ℝ) * Δc)) := by
            have : ENNReal.ofReal (W_unp * Δc)
                = ENNReal.ofReal (W_unp * ((unplayedAt (p_play r₀) i : ℝ) * Δc)) := by
              rw [hr₀_unp, one_mul]
            rw [this]
            exact Finset.single_le_sum (f := fun r : Fin R => ENNReal.ofReal (W_unp
              * ((unplayedAt (p_play r) i : ℝ) * Δc))) (fun _ _ => zero_le) (Finset.mem_univ r₀)
          have hreal : bayesAsymRiskAt m f (syncWeights c) s * Δc + (1 - α) * (C_var * Δc)
              ≤ (1 - α) * (W_unp * Δc) := by
            have h1 : bayesAsymRiskAt m f (syncWeights c) s + (1 - α) * C_var
                ≤ (1 - α) * W_unp := by
              dsimp only [W_unp]; nlinarith only [h1α_ge, hbar_le, hCs_nn, hCv_nn, hBl_nn, hC]
            have := mul_le_mul_of_nonneg_right h1 hΔc0
            linarith
          calc _ ≤ ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * Δc
                  + (1 - α) * (C_var * Δc)) := by
                rw [← ENNReal.ofReal_toReal (measure_ne_top μ Q_good), hμQg_real,
                  ← ENNReal.ofReal_mul (by linarith),
                  ← ENNReal.ofReal_add (mul_nonneg hbar_nn hΔc0)
                    (mul_nonneg (by linarith) (mul_nonneg hCv_nn hΔc0))]
            _ ≤ ENNReal.ofReal ((1 - α) * (W_unp * Δc)) := ENNReal.ofReal_le_ofReal hreal
            _ = μ Q_good * ENNReal.ofReal (W_unp * Δc) := by
                rw [← ENNReal.ofReal_toReal (measure_ne_top μ Q_good), hμQg_real,
                  ENNReal.ofReal_mul (by linarith)]
            _ ≤ _ := mul_le_mul_right hsingle _
        calc ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * Δc)
              + ∫⁻ δ in Q_good, tiltTerm i δ ∂μ
            ≤ (∫⁻ δ in Q_good, lvlTerm i δ ∂μ)
              + (ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * Δc)
                  + μ Q_good * ENNReal.ofReal (C_var * Δc)) :=
              (add_le_add le_rfl htilt_int).trans_eq (by ac_rfl)
          _ ≤ (∫⁻ δ in Q_good, lvlTerm i δ ∂μ)
              + μ Q_good * ∑ r : Fin R, ENNReal.ofReal (W_unp
                  * ((unplayedAt (p_play r) i : ℝ) * Δc)) := add_le_add le_rfl hdom_unp
          _ ≤ (∫⁻ δ in Q_good, syncTerm i δ ∂μ)
              + (∫⁻ δ in Q_good, lvlTerm i δ ∂μ)
              + μ Q_good * ∑ r : Fin R, ENNReal.ofReal (W_unp
                  * ((unplayedAt (p_play r) i : ℝ) * Δc)) :=
              add_le_add le_add_self le_rfl
          _ ≤ _ := le_self_add.trans le_self_add
    -- Sum `hper_i` over `i ∈ Finset.range F_cap`!
    have hframe_Q : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * (T - t0))
          + (∫⁻ δ in Q_good, ∑ i ∈ Finset.range F_cap, tiltTerm i δ ∂μ)
        ≤ (∫⁻ δ in Q_good, min (cplFrameCapSyncSG m f c K_sync S G T
              (d.gaugeShift m f (extendDelta m δ)))
            (ENNReal.ofReal (K_sync * (T + t0 + Δ₀))) ∂μ)
          + (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              frameCapLvlSG m f c K_main S G r T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
          + (∫⁻ δ in Q_good, ∑ r : Fin R, ENNReal.ofReal (W_unp * ∑ i ∈ Finset.range F_cap,
              (unplayedAt (p_play r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)) ∂μ)
          + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + coupledNegErr m c p.lam)
              * (T + t0 + Δ₀))
          + ENNReal.ofReal (2 * α * (C_sync + C_var + B_lam) * (T + t0 + Δ₀)) := by
      have hsum := Finset.sum_le_sum hper_i
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← lintegral_finsetSum _ fun i _ => htilt_m i,
        ← lintegral_finsetSum _ fun i _ => hsync_m i,
        ← lintegral_finsetSum _ fun i _ => hlvl_m i] at hsum
      have hL1 : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * (T - t0))
          ≤ ∑ i ∈ Finset.range F_cap, ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s
              * (d.captureAt f (i + 1) - d.captureAt f i)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hbar_nn (hΔcap_nn i),
          ← Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdur_ge hbar_nn)
      have hR1 : ∫⁻ δ in Q_good, ∑ i ∈ Finset.range F_cap, syncTerm i δ ∂μ
          ≤ ∫⁻ δ in Q_good, min (cplFrameCapSyncSG m f c K_sync S G T
              (d.gaugeShift m f (extendDelta m δ)))
            (ENNReal.ofReal (K_sync * (T + t0 + Δ₀))) ∂μ := by
        refine setLIntegral_mono' hQgm fun δ hδ => ?_
        set d' := d.gaugeShift m f (extendDelta m δ)
        have hd' := hhr_δ δ hδ.1.2
        have hsync_le_cap : cplFrameCapSyncSG m f c K_sync S G T d'
            ≤ ENNReal.ofReal (K_sync * (T + t0 + Δ₀)) :=
          (cplFrameCapSyncSG_le_cap hd' c hKsync_nn (by
              rw [hcap_d' δ hδ 0]; linarith [le_abs_self (d.captureAt f 0)]) S G).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
              rw [hcap_d' δ hδ 0]; linarith [neg_le_abs (d.captureAt f 0)]) hKsync_nn))
        rw [min_eq_left hsync_le_cap]
        unfold cplFrameCapSyncSG
        refine (Finset.sum_le_sum fun i hi => ?_).trans (sum_le_tsum (Finset.range F_cap))
        dsimp only [syncTerm]
        by_cases hall : ∀ r, PlaysFrame (p_play r) i
        · rw [ite_eq_left hall]
          have hi_lt : d'.captureAtM f i < T := by
            rw [Draw.captureAtM_eq hd', hcap_d' δ hδ]
            exact not_le.mp (Nat.find_min (hr.capture_unbounded T) (Finset.mem_range.mp hi))
          have his_all : ∀ r, (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).isSome := by
            intro r; rw [hpt_d' δ hδ r i]
            have his : (w.playTime p_play r i).isSome :=
              (playTime_isSome_iff (w.speaker r).out (p_play r) i).mpr (hall r)
            obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp his; rw [ht₀]; rfl
          rw [ite_eq_left ⟨hi_lt, his_all⟩, Draw.captureAtM_eq hd', Draw.captureAtM_eq hd',
            hcap_d' δ hδ, hcap_d' δ hδ]
          have hv : (fun r => (w.playTime p_play r i).getD 0 - d.captureAt f i
                + extendDelta m δ (m.host r))
              = fun r => (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).getD 0
                  - d.captureAt f i := by
            funext r
            rw [hpt_d' δ hδ r i]
            have his : (w.playTime p_play r i).isSome :=
              (playTime_isSome_iff (w.speaker r).out (p_play r) i).mpr (hall r)
            obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp his
            rw [ht₀]; simp; ring
          rw [hv]
        · rw [ite_eq_right hall, zero_mul]; exact zero_le
      have hR2 : ∫⁻ δ in Q_good, ∑ i ∈ Finset.range F_cap, lvlTerm i δ ∂μ
          ≤ ∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              frameCapLvlSG m f c K_main S G r T (d.gaugeShift m f (extendDelta m δ)) ∂μ := by
        refine setLIntegral_mono' hQgm fun δ hδ => ?_
        set d' := d.gaugeShift m f (extendDelta m δ)
        have hd' := hhr_δ δ hδ.1.2
        have hswap : ∑ i ∈ Finset.range F_cap, lvlTerm i δ
            = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑ i ∈ Finset.range F_cap,
                (if PlaysFrame (p_play r) i then
                  ENNReal.ofReal (frameLevelVal c m.targetLatency K_main
                    ((w.playTime p_play r i).getD 0 - d.captureAt f i + extendDelta m δ (m.host r)))
                  * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i) else 0) := by
          simp_rw [lvlTerm, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
          by_cases hp : PlaysFrame (p_play r) i <;> simp [hp]
        rw [hswap]
        refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
        unfold frameCapLvlSG
        refine (Finset.sum_le_sum fun i hi => ?_).trans (sum_le_tsum (Finset.range F_cap))
        by_cases hp : PlaysFrame (p_play r) i
        · rw [ite_eq_left hp]
          have hi_lt : d'.captureAtM f i < T := by
            rw [Draw.captureAtM_eq hd', hcap_d' δ hδ]
            exact not_le.mp (Nat.find_min (hr.capture_unbounded T) (Finset.mem_range.mp hi))
          have his : (w.playTime p_play r i).isSome :=
            (playTime_isSome_iff (w.speaker r).out (p_play r) i).mpr hp
          obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp his
          have his' : (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).isSome := by
            rw [hpt_d' δ hδ r i, ht₀]; rfl
          rw [ite_eq_left ⟨hi_lt, his'⟩, Draw.captureAtM_eq hd', Draw.captureAtM_eq hd',
            hcap_d' δ hδ, hcap_d' δ hδ, hpt_d' δ hδ r i, ht₀]
          refine le_of_eq ?_; simp [sub_add_eq_add_sub]
        · rw [ite_eq_right hp]; exact zero_le
      have hR3 : (∑ i ∈ Finset.range F_cap, μ Q_good * ∑ r : Fin R, ENNReal.ofReal (W_unp
            * ((unplayedAt (p_play r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))))
          = ∫⁻ δ in Q_good, ∑ r : Fin R, ENNReal.ofReal (W_unp * ∑ i ∈ Finset.range F_cap,
              (unplayedAt (p_play r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)) ∂μ := by
        rw [setLIntegral_const, mul_comm, ← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun r _ => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
            mul_nonneg hW_nn (mul_nonneg (Nat.cast_nonneg _) (hΔcap_nn i)), ← Finset.mul_sum]
      have hR4 : (∑ i ∈ Finset.range F_cap,
            ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + coupledNegErr m c p.lam)
              * (d.captureAt f (i + 1) - d.captureAt f i)))
          ≤ ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + coupledNegErr m c p.lam)
              * (T + t0 + Δ₀)) := by
        have hnn := add_nonneg (add_nonneg (dualQuadPen_nonneg c p.lam) hQt_nn)
          (coupledNegErr_nonneg m c p.lam)
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hnn (hΔcap_nn i),
          ← Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdur_le hnn)
      have hR5 : (∑ i ∈ Finset.range F_cap, ENNReal.ofReal (2 * α * (C_sync + C_var + B_lam)
            * (d.captureAt f (i + 1) - d.captureAt f i)))
          ≤ ENNReal.ofReal (2 * α * (C_sync + C_var + B_lam) * (T + t0 + Δ₀)) := by
        have hnn : 0 ≤ 2 * α * (C_sync + C_var + B_lam) := by positivity
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hnn (hΔcap_nn i),
          ← Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdur_le hnn)
      calc _ ≤ (∑ i ∈ Finset.range F_cap, ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s
                * (d.captureAt f (i + 1) - d.captureAt f i)))
              + ∫⁻ δ in Q_good, ∑ i ∈ Finset.range F_cap, tiltTerm i δ ∂μ :=
            add_le_add hL1 le_rfl
        _ ≤ _ := hsum.trans (by
            rw [hR3]
            exact add_le_add (add_le_add (add_le_add (add_le_add hR1 hR2) le_rfl) hR4) hR5)
    -- Step B: For EVERY `δ ∈ Q_good`, bound unplayed durations via
    -- `speaker_unplayed_duration_frame_le` + `cpl_le_add_min_of_le`, AND pack `tiltedCellObs`
    -- into `tiltTerm` + `cplGaugeObs` terms!
    have hunp_per_δ : ∀ δ ∈ Q_good,
        (∑ r : Fin R, ENNReal.ofReal (W_unp * ∑ i ∈ Finset.range F_cap,
            (unplayedAt (p_play r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)))
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              frameExcessLvlSG m f c K_main C_exc S G r T (d.gaugeShift m f (extendDelta m δ))
            + min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                missedSumSG S G r (K_r r) (d.gaugeShift m f (extendDelta m δ))))
              (ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀)))
            + ∑ r : Fin R, ENNReal.ofReal W_unp * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d₀
                + ENNReal.ofReal (L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
                  + (3 / (1 - u)) * Δ₀ + 2 * t0)) := by
      intro δ hδ
      set d' := d.gaugeShift m f (extendDelta m δ)
      have hd' := hhr_δ δ hδ.1.2
      have hp_d' := hplays_eq δ hδ
      have hper_r : ∀ r : Fin R,
          ENNReal.ofReal (W_unp * ∑ i ∈ Finset.range F_cap,
              (unplayedAt (p_play r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))
            ≤ (R : ℝ≥0∞)⁻¹ * frameExcessLvlSG m f c K_main C_exc S G r T d'
              + ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * missedSumSG S G r (K_r r) d')
              + ENNReal.ofReal W_unp * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d₀
                  + ENNReal.ofReal (L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
                    + (3 / (1 - u)) * Δ₀ + 2 * t0)) := fun r => by
        have hsp := speaker_unplayed_duration_frame_le hex hR hr σ lookahead c
          hu0 hu1 hKmain_nn hW_nn hpos hframes
          (S := S) (G := G) (δ₀ := δ₀) (δ := δ) hδ₀_parts.1.1 hδ.1.1.1
          (hsplit_all δ₀ hδ₀_parts.2.1) (hsplit_all δ hδ.1.2) hint htxint hrxint
          (r := r) (J := J) (M := M_eff) hT_eq hℓ
          (by linarith [hout0_abs_d r]) (by linarith [hcap0_abs])
          (hplays_δ₀ r) hstep_δ₀ (congrFun hp_d' r)
        dsimp only at hsp
        -- `K_min ≤ K_r r d'`
        set K_min := outSampleFromM m f d r ((J : ℝ) * ℓ - Rtt_max)
        have hKmin_le : K_min ≤ K_r r d' := by
          by_contra hgt
          have hlt := not_le.mp hgt
          have h1 := outAt_lt_of_lt_outSampleFromM hr r _ hlt
          have h2 := le_outAt_outSampleFromM hd' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
          rw [hout_d' δ hδ r] at h2
          have h3 : extendDelta m δ (m.host r) ≤ Rtt_max :=
            (le_abs_self _).trans (abs_extendDelta_le_maxHostRtt hδ.1.1.1 (m.host r))
          linarith [f.roundTrip_pos m.sender (m.host r)]
        have hmiss_le : ENNReal.ofReal (syncMissCoeff u * W_unp * Δ₀)
              * (missedBefore (p_play r) K_min : ℝ≥0∞)
            ≤ ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * missedSumSG S G r (K_r r) d') := by
          have hded_eq : syncMissCoeff u * W_unp * Δ₀ = ded * (1 / (R : ℝ)) := by
            unfold ded coupledFiberMissWeight
            dsimp only [W_unp, C_sync, C_var, B_lam, R_b, Rtt_max, Δ₀]
            field_simp [hRpos.ne', m.rate_pos.ne']
          rw [hded_eq, ENNReal.ofReal_mul hded_nn, ← hRinv_eq, mul_assoc,
            missedSumSG_eq_missedBefore, hp_d']
          exact mul_le_mul_right
            (mul_le_mul_right (by exact_mod_cast missedBefore_mono _ hKmin_le) _) _
        have hconst_le : ENNReal.ofReal (W_unp * (Δ₀ * (firstFrames (p_play r) : ℝ) + L_thr
              + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀
              + |d.outAt f r 0| + |d.captureAt f 0|))
            ≤ ENNReal.ofReal W_unp * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d₀
                + ENNReal.ofReal (L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
                  + (3 / (1 - u)) * Δ₀ + 2 * t0)) := by
          have hLthr_nn : 0 ≤ L_thr := by
            dsimp only [L_thr]; linarith [levelThreshold_nonneg c m.targetLatency (K_main + C_exc)]
          have h1u : 0 < 1 - u := sub_pos.mpr hu1
          have htail_nn : 0 ≤ L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
              + (3 / (1 - u)) * Δ₀ + 2 * t0 := by positivity
          have hle_r : Δ₀ * (firstFrames (p_play r) : ℝ) + L_thr + 4 * Rtt_max
                + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀
                + |d.outAt f r 0| + |d.captureAt f 0|
              ≤ Δ₀ * (firstFrames (p_play r) : ℝ) + (L_thr + 4 * Rtt_max
                + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + 2 * t0) := by
            linarith [hout0_abs_d r, hcap0_abs]
          refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle_r hW_nn)).trans_eq ?_
          rw [ENNReal.ofReal_mul hW_nn,
            ENNReal.ofReal_add (mul_nonneg hΔ₀.le (Nat.cast_nonneg _)) htail_nn,
            ENNReal.ofReal_mul hΔ₀.le, ENNReal.ofReal_natCast, firstFramesSG_eq]
        exact hsp.trans (add_le_add (add_le_add le_rfl hmiss_le) hconst_le)
      have hsum_unp : (∑ r : Fin R, ENNReal.ofReal (W_unp * ∑ i ∈ Finset.range F_cap,
            (unplayedAt (p_play r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)))
          ≤ ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameExcessLvlSG m f c K_main C_exc S G r T d'
              + ∑ r : Fin R, ENNReal.ofReal W_unp * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d₀
                  + ENNReal.ofReal (L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
                    + (3 / (1 - u)) * Δ₀ + 2 * t0)))
            + ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d') := by
        have hs := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper_r r
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum] at hs
        exact hs.trans_eq (by ac_rfl)
      have hcap_unp : (∑ r : Fin R, ENNReal.ofReal (W_unp * ∑ i ∈ Finset.range F_cap,
            (unplayedAt (p_play r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)))
          ≤ ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀)) := by
        calc _ ≤ ∑ _r : Fin R, ENNReal.ofReal (W_unp * (T + t0 + Δ₀)) :=
              Finset.sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                ((Finset.sum_le_sum fun i _ => by
                    have hu1' : (unplayedAt (p_play r) i : ℝ) ≤ 1 := by
                      unfold unplayedAt; split_ifs <;> norm_num
                    nlinarith only [hu1', hΔcap_nn i]).trans hdur_le) hW_nn)
          _ = ENNReal.ofReal ((R : ℝ) * (W_unp * (T + t0 + Δ₀))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg R)]
          _ ≤ ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have : 0 ≤ (R : ℝ) * W_unp * (T + t0 + Δ₀) := by positivity
              dsimp only [M_unpl_rate]; linarith
      exact (cpl_le_add_min_of_le hsum_unp hcap_unp).trans_eq (by ac_rfl)
    -- Step C: For EVERY `δ ∈ Q_good`, pack remote `tiltedCellObs` into `∑ tiltTerm + cplGaugeObs`!
    have hpack_per_δ : ∀ δ ∈ Q_good,
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then 0
           else tiltedCellObs m f (tiltedWeights c (p.lam r))
             (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
             u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
             (d.gaugeShift m f (extendDelta m δ)))
        ≤ (∑ i ∈ Finset.range F_cap, tiltTerm i δ)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else
                 min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                   * missedSumSG S G r (fun d₁ => K_r r d₁ + 1)
                       (d.gaugeShift m f (extendDelta m δ)))
                   (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
                 + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J
                     (d.gaugeShift m f (extendDelta m δ))
                 + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J
                     (d.gaugeShift m f (extendDelta m δ))
                 + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                     (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                     u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁
                     (d.gaugeShift m f (extendDelta m δ)))
          + ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m (tiltedWeights c (p.lam r))
              C_lvl u) / (R : ℝ)) * (T + t0 + Δ₀))
          + ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) C_lvl u) / (R : ℝ))
          + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) := by
      intro δ hδ
      set d' := d.gaugeShift m f (extendDelta m δ)
      have hd' := hhr_δ δ hδ.1.2
      have hs' := hhs_δ δ hδ.1.2
      have hδN : d' ∉ N := by dsimp only [d']; rw [← hshiftM_eq δ]; exact hδ.2
      have hok' := hNok d' hd' hs' hδN
      have hout0_abs' : ∀ r : Fin R, |d'.outAt f r 0| ≤ t0 := fun r =>
        (hd'.abs_outAt_zero_le_speakerStartMax r (hok'.2.2.2 (m.host r))).trans
          ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
            ((le_max_right _ _).trans (le_max_left _ _)))
      have hcap_blk' : d'.captureAt f (m.devBlockSize none - 1) ≤ t0 :=
        (hd'.captureAt_block0_le (hok'.2.2.2 m.sender)).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      have hper_r : ∀ r : Fin R,
          (if m.host r = m.sender then 0
           else tiltedCellObs m f (tiltedWeights c (p.lam r))
             (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
             u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁ d')
          ≤ (∑ i ∈ Finset.range F_cap,
              if PlaysFrame (p_play r) i then
                ENNReal.ofReal (frameLevelVal (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) C_eff
                  ((w.playTime p_play r i).getD 0 - d.captureAt f i + extendDelta m δ (m.host r)))
                * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i) else 0)
            + (if m.host r = m.sender then 0
               else
                 min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                   * missedSumSG S G r (fun d₁ => K_r r d₁ + 1) d')
                   (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
                 + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J d'
                 + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J d'
                 + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                     (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                     u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁ d')
            + ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (p.lam r)) C_lvl u
                * (T + t0 + Δ₀))
            + ENNReal.ofReal (bridgeConstTarget m (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) C_lvl u)
            + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) := fun r => by
        by_cases hrl : m.host r = m.sender
        · simp [hrl]
        · rw [ite_eq_right hrl, ite_eq_right hrl]
          have hp_r := tilted_sum_cells_packed_le hd' hs'.split_swap (S := S) (G := G)
            (tiltedWeights c (p.lam r)) (tiltedTarget c m.targetLatency (p.lam r))
            (wM := p.wDist r) (wD := (c.discontinuities : ℝ)) (C_cap := C_cap) (α_b := p.αBlind)
            (w_b := p.wBlind r) (M := M) (k₀ := p.kBlind) (r := r) (J₀ := J₀) (J₁ := J₁) (J := J)
            (hwd0 r) c.discontinuities.coe_nonneg hC hℓ hu0 hu1 hrl (K_r r)
            hJ₀J₁ hJ₁J (by change _ + Δ₀ < _; linarith)
            (by change _ + Δ₀ < _; linarith [le_abs_self (d'.outAt f r 0), hout0_abs' r])
            (by change Δ₀ < _; linarith) (hJ₁_J r) (le_outAt_outSampleFromM hd' r _)
          dsimp only at hp_r
          have hK_le : ((K_r r d' : ℕ) : ℝ) ≤ K_ub :=
            cpl_outSample_le_Kub hR hd' r (hout0_abs' r) (by linarith)
          have h5le : ENNReal.ofReal (5 * (K_r r d' : ℝ) * ℓ * C_lvl)
              ≤ ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) :=
            ENNReal.ofReal_le_ofReal (by nlinarith only [hK_le, mul_nonneg hℓ.le hC])
          have hbr := cpl_buf_to_frameTilt_le hex hR hd' σ lookahead c hu0 hu1 hC hℓ hpos hframes
            hok'.1 hok'.2.1 hok'.2.2.2 hlam hT_eq (by linarith) hrl
          dsimp only at hbr
          have htsum_eq : (∑' i : ℕ, if d'.captureAtM f i < T
                ∧ (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).isSome then
              ENNReal.ofReal (frameLevelVal (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) C_eff
                ((Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).getD 0 - d'.captureAtM f i))
              * ENNReal.ofReal (d'.captureAtM f (i + 1) - d'.captureAtM f i) else 0)
            = ∑ i ∈ Finset.range F_cap, if PlaysFrame (p_play r) i then
                ENNReal.ofReal (frameLevelVal (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) C_eff
                  ((w.playTime p_play r i).getD 0 - d.captureAt f i + extendDelta m δ (m.host r)))
                * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i) else 0 := by
            rw [tsum_eq_sum (s := Finset.range F_cap) fun i hi => by
              rw [ite_eq_right]; intro h; rw [Draw.captureAtM_eq hd', hcap_d' δ hδ] at h
              exact not_lt.mpr (hcap_ge i (not_lt.mp (by simpa [Finset.mem_range] using hi))) h.1]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi_lt : d'.captureAtM f i < T := by
              rw [Draw.captureAtM_eq hd', hcap_d' δ hδ]
              exact not_le.mp (Nat.find_min (hr.capture_unbounded T) (Finset.mem_range.mp hi))
            by_cases hp : PlaysFrame (p_play r) i
            · have his : (w.playTime p_play r i).isSome :=
                (playTime_isSome_iff (w.speaker r).out (p_play r) i).mpr hp
              obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp his
              have his' : (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).isSome := by
                rw [hpt_d' δ hδ r i, ht₀]; rfl
              rw [ite_eq_left ⟨hi_lt, his'⟩, ite_eq_left hp, Draw.captureAtM_eq hd',
                Draw.captureAtM_eq hd', hcap_d' δ hδ, hcap_d' δ hδ, hpt_d' δ hδ r i, ht₀]
              simp [sub_add_eq_add_sub]
            · have hnone : w.playTime p_play r i = none := by
                by_contra hne
                exact hp ((playTime_isSome_iff (w.speaker r).out (p_play r) i).mp
                  (Option.isSome_iff_ne_none.mpr hne))
              have hnot' : ¬ (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).isSome := by
                rw [hpt_d' δ hδ r i, hnone]; simp
              rw [ite_eq_right (fun h => hnot' h.2), ite_eq_right hp]
          rw [htsum_eq] at hbr
          unfold cplLowBufSG cplCurvesSumSG; dsimp only
          have h1 := hp_r.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (add_le_add hbr le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) h5le)
          exact h1.trans_eq (by dsimp only [K_r, t0, Δ₀]; ac_rfl)
      have hs' := mul_le_mul_right (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper_r r)
        (R : ℝ≥0∞)⁻¹
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_add, mul_add, mul_add, mul_add, ← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞),
        ENNReal.inv_mul_cancel hRne hRtop, one_mul] at hs'
      refine hs'.trans_eq ?_
      have hswap_t : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑ i ∈ Finset.range F_cap,
            (if PlaysFrame (p_play r) i then
              ENNReal.ofReal (frameLevelVal (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) C_eff
                ((w.playTime p_play r i).getD 0 - d.captureAt f i + extendDelta m δ (m.host r)))
              * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i) else 0)
          = ∑ i ∈ Finset.range F_cap, tiltTerm i δ := by
        simp_rw [tiltTerm, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
        by_cases hp : PlaysFrame (p_play r) i <;> simp [hp]
      have htr_avg : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ENNReal.ofReal (tightBridgeRateErr m (tiltedWeights c (p.lam r)) C_lvl u
              * (T + t0 + Δ₀))
          = ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m (tiltedWeights c (p.lam r))
              C_lvl u) / (R : ℝ)) * (T + t0 + Δ₀)) := by
        rw [hRinv_eq, ← ENNReal.ofReal_sum_of_nonneg fun r _ =>
            mul_nonneg (tightBridgeRateErr_nonneg m _ hC) (by linarith),
          ← Finset.sum_mul, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have hbc_avg : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ENNReal.ofReal (bridgeConstTarget m (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) C_lvl u)
          = ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) C_lvl u) / (R : ℝ)) := by
        rw [hRinv_eq, ← ENNReal.ofReal_sum_of_nonneg fun r _ =>
            bridgeConstTarget_nonneg m _ _ hC hu1,
          ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
      rw [hswap_t, htr_avg, hbc_avg]
    -- Step D: Integrate `hpack_per_δ` and `hunp_per_δ` over `Q_good` and combine with `hframe_Q`!
    have hlvl_cap_Q : ∀ δ ∈ Q_good, ∀ r : Fin R,
        frameCapLvlSG m f c K_main S G r T (d.gaugeShift m f (extendDelta m δ))
          + frameExcessLvlSG m f c K_main C_exc S G r T (d.gaugeShift m f (extendDelta m δ))
        = min (frameCapLvlSG m f c K_main S G r T (d.gaugeShift m f (extendDelta m δ))
              + frameExcessLvlSG m f c K_main C_exc S G r T (d.gaugeShift m f (extendDelta m δ)))
            (ENNReal.ofReal ((K_main + C_exc) * (T + t0 + Δ₀))) := fun δ hδ r =>
      (min_eq_left ((cpl_frameLvl_le_cap (hhr_δ δ hδ.1.2) c hKmain_nn hCexc_nn (by
          rw [hcap_d' δ hδ 0]; linarith [le_abs_self (d.captureAt f 0)]) S G r).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
          rw [hcap_d' δ hδ 0]; linarith [neg_le_abs (d.captureAt f 0)])
          (add_nonneg hKmain_nn hCexc_nn))))).symm
    have hrem2_Q_eq : min (μ Q_good * Const2_fn d₀)
          (μ Q_good * ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀)) * ENNReal.ofReal T)
        = ∫⁻ δ in Q_good, rem2_pt (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ := by
      have hff_const : ∀ δ ∈ Q_good,
          Const2_fn (d.gaugeShift m f (extendDelta m δ)) = Const2_fn d₀ :=
        fun δ hδ => by
          dsimp only [Const2_fn]; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
          rw [firstFramesSG_eq, firstFramesSG_eq, hplays_eq δ hδ]
      have hrem_const : ∀ δ ∈ Q_good,
          rem2_pt (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T
            = min (Const2_fn d₀)
                (ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀)) * ENNReal.ofReal T) := by
        intro δ hδ
        dsimp only [rem2_pt]; rw [hff_const δ hδ]
        rcases le_total (Const2_fn d₀)
            (ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀)) * ENNReal.ofReal T) with h | h
        · have hdiv : Const2_fn d₀ / ENNReal.ofReal T
              ≤ ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀)) :=
            (ENNReal.div_le_iff hT_ne ENNReal.ofReal_ne_top).mpr h
          rw [min_eq_left h, min_eq_left hdiv, ENNReal.div_mul_cancel hT_ne ENNReal.ofReal_ne_top]
        · have hdiv : ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀))
              ≤ Const2_fn d₀ / ENNReal.ofReal T :=
            (ENNReal.le_div_iff_mul_le (Or.inl hT_ne) (Or.inl ENNReal.ofReal_ne_top)).mpr h
          rw [min_eq_right h, min_eq_right hdiv]
      rw [setLIntegral_congr_fun hQgm hrem_const, setLIntegral_const, mul_assoc (μ Q_good),
        mul_comm (min _ _) (μ Q_good)]
      rcases le_total (Const2_fn d₀)
          (ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀)) * ENNReal.ofReal T) with h | h
      · rw [min_eq_left h, min_eq_left (mul_le_mul_right h (μ Q_good))]
      · rw [min_eq_right h, min_eq_right (mul_le_mul_right h (μ Q_good))]
    -- Combine on `Q_good`:
    have hQ_raw : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * (T - t0))
          + ∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else tiltedCellObs m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
                 (d.gaugeShift m f (extendDelta m δ))) ∂μ
        ≤ ((∫⁻ δ in Q_good, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
              M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
            + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
                * (T + t0 + Δ₀))
            + ENNReal.ofReal (2 * α * (C_sync + C_var + B_lam) * (T + t0 + Δ₀))
            + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl))
          + μ Q_good * Const2_fn d₀ := by
      have hm_fc : Measurable fun δ : NonSender m → ℝ =>
          (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameCapLvlSG m f c K_main S G r T
            (d.gaugeShift m f (extendDelta m δ)) := by
        have hrew : (fun δ => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameCapLvlSG m f c K_main S G r T
              (d.gaugeShift m f (extendDelta m δ)))
            = fun δ => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameCapLvlSG m f c K_main S G r T
              (d.gaugeShiftM m f (extendDelta m δ)) := funext fun δ => by simp_rw [hshiftM_eq δ]
        rw [hrew]
        exact measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
          (measurable_frameCapLvlSG m f c K_main hSm hGm r T).comp
            (measurable_cplGaugeShiftM_ext_at m f d))
      have hm_fe : Measurable fun δ : NonSender m → ℝ =>
          (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameExcessLvlSG m f c K_main C_exc S G r T
            (d.gaugeShift m f (extendDelta m δ)) := by
        have hrew : (fun δ => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameExcessLvlSG m f c K_main C_exc S G
              r T (d.gaugeShift m f (extendDelta m δ)))
            = fun δ => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameExcessLvlSG m f c K_main C_exc S G r T
              (d.gaugeShiftM m f (extendDelta m δ)) := funext fun δ => by simp_rw [hshiftM_eq δ]
        rw [hrew]
        exact measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
          (measurable_frameExcessLvlSG m f c K_main C_exc hSm hGm r T).comp
            (measurable_cplGaugeShiftM_ext_at m f d))
      have hm_sync : Measurable fun δ : NonSender m → ℝ =>
          min (cplFrameCapSyncSG m f c K_sync S G T (d.gaugeShift m f (extendDelta m δ)))
            (ENNReal.ofReal (K_sync * (T + t0 + Δ₀))) := by
        have hrew : (fun δ => min (cplFrameCapSyncSG m f c K_sync S G T
              (d.gaugeShift m f (extendDelta m δ))) (ENNReal.ofReal (K_sync * (T + t0 + Δ₀))))
            = fun δ => min (cplFrameCapSyncSG m f c K_sync S G T
              (d.gaugeShiftM m f (extendDelta m δ))) (ENNReal.ofReal (K_sync * (T + t0 + Δ₀))) :=
          funext fun δ => by rw [hshiftM_eq δ]
        rw [hrew]
        exact ((measurable_cplFrameCapSyncSG m f c K_sync hSm hGm T).comp
          (measurable_cplGaugeShiftM_ext_at m f d)).min measurable_const
      have hm_rem : Measurable fun δ : NonSender m → ℝ =>
          (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else
               min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                 * missedSumSG S G r (fun d₁ => K_r r d₁ + 1)
                     (d.gaugeShift m f (extendDelta m δ)))
                 (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
               + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J
                   (d.gaugeShift m f (extendDelta m δ))
               + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J
                   (d.gaugeShift m f (extendDelta m δ))
               + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                   (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                   u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁
                   (d.gaugeShift m f (extendDelta m δ))) := by
        have hrew : (fun δ => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else
                 min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                   * missedSumSG S G r (fun d₁ => K_r r d₁ + 1)
                       (d.gaugeShift m f (extendDelta m δ)))
                   (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
                 + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J
                     (d.gaugeShift m f (extendDelta m δ))
                 + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J
                     (d.gaugeShift m f (extendDelta m δ))
                 + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                     (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                     u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁
                     (d.gaugeShift m f (extendDelta m δ))))
            = fun δ => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else
                 min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                   * missedSumSG S G r (fun d₁ => K_r r d₁ + 1)
                       (d.gaugeShiftM m f (extendDelta m δ)))
                   (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
                 + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J
                     (d.gaugeShiftM m f (extendDelta m δ))
                 + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J
                     (d.gaugeShiftM m f (extendDelta m δ))
                 + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                     (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                     u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S J₀ J₁
                     (d.gaugeShiftM m f (extendDelta m δ))) :=
          funext fun δ => by simp_rw [hshiftM_eq δ]
        rw [hrew]
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
        by_cases hrl : m.host r = m.sender
        · simp_rw [ite_eq_left hrl]; exact measurable_const
        · simp_rw [ite_eq_right hrl]
          exact (((((measurable_const.mul (measurable_missedSumSG hSm hGm r
              ((measurable_outSampleFromM f r measurable_const).add measurable_const))).min
              measurable_const).add
            (measurable_cplCurvesSumSG m f (hwd0 r) c.discontinuities.coe_nonneg hu1 C_cap ℓ M r
              hSm hGm J)).add
            (measurable_cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r hSm hGm ℓ J)).add
            (measurable_tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) (hwd0 r) c.discontinuities.coe_nonneg
              hu1 C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r hSm J₀ J₁)).comp
            (measurable_cplGaugeShiftM_ext_at m f d)
      have hm_um : Measurable fun δ : NonSender m → ℝ =>
          min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              missedSumSG S G r (K_r r) (d.gaugeShift m f (extendDelta m δ))))
            (ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀))) := by
        have hrew : (fun δ => min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              missedSumSG S G r (K_r r) (d.gaugeShift m f (extendDelta m δ))))
              (ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀))))
            = fun δ => min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              missedSumSG S G r (K_r r) (d.gaugeShiftM m f (extendDelta m δ))))
              (ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀))) :=
          funext fun δ => by simp_rw [hshiftM_eq δ]
        rw [hrew]
        exact ((measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ
          fun r _ => measurable_missedSumSG hSm hGm r (measurable_outSampleFromM f r
            measurable_const)))).min measurable_const).comp (measurable_cplGaugeShiftM_ext_at m f d)
      have hpack_int : ∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else tiltedCellObs m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
               (d.gaugeShift m f (extendDelta m δ))) ∂μ
          ≤ (∫⁻ δ in Q_good, ∑ i ∈ Finset.range F_cap, tiltTerm i δ ∂μ)
            + (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if m.host r = m.sender then 0
                 else
                   min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                     * missedSumSG S G r (fun d₁ => K_r r d₁ + 1)
                         (d.gaugeShift m f (extendDelta m δ)))
                     (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
                   + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J
                       (d.gaugeShift m f (extendDelta m δ))
                   + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J
                       (d.gaugeShift m f (extendDelta m δ))
                   + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                       (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r)
                       (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S
                       J₀ J₁ (d.gaugeShift m f (extendDelta m δ))) ∂μ)
            + μ Q_good * ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m
                (tiltedWeights c (p.lam r)) C_lvl u) / (R : ℝ)) * (T + t0 + Δ₀))
            + μ Q_good * ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m
                (tiltedWeights c (p.lam r)) (tiltedTarget c m.targetLatency (p.lam r)) C_lvl u)
                / (R : ℝ))
            + μ Q_good * ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) := by
        have hm_t := Finset.measurable_sum (Finset.range F_cap) fun i _ => htilt_m i
        refine (setLIntegral_mono' hQgm hpack_per_δ).trans_eq ?_
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
          lintegral_add_right _ measurable_const, lintegral_add_left hm_t,
          setLIntegral_const, setLIntegral_const, setLIntegral_const]
        simp only [mul_comm (μ Q_good)]
      have hunp_int : (∫⁻ δ in Q_good, ∑ r : Fin R, ENNReal.ofReal (W_unp
            * ∑ i ∈ Finset.range F_cap,
              (unplayedAt (p_play r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)) ∂μ)
          ≤ (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              frameExcessLvlSG m f c K_main C_exc S G r T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
            + (∫⁻ δ in Q_good, min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                missedSumSG S G r (K_r r) (d.gaugeShift m f (extendDelta m δ))))
              (ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀))) ∂μ)
            + μ Q_good * ∑ r : Fin R, ENNReal.ofReal W_unp * (ENNReal.ofReal Δ₀
                * firstFramesSG S G r d₀
                + ENNReal.ofReal (L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
                  + (3 / (1 - u)) * Δ₀ + 2 * t0)) := by
        refine (setLIntegral_mono' hQgm hunp_per_δ).trans_eq ?_
        rw [lintegral_add_right _ measurable_const, lintegral_add_left hm_fe, setLIntegral_const,
          mul_comm (μ Q_good)]
      have hμQg_le1 : μ Q_good ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have hrate_comb : ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + coupledNegErr m c p.lam)
              * (T + t0 + Δ₀))
            + μ Q_good * ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m
                (tiltedWeights c (p.lam r)) C_lvl u) / (R : ℝ)) * (T + t0 + Δ₀))
          ≤ ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
              * (T + t0 + Δ₀)) := by
        have h1 : μ Q_good * ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m
              (tiltedWeights c (p.lam r)) C_lvl u) / (R : ℝ)) * (T + t0 + Δ₀))
            ≤ ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m
              (tiltedWeights c (p.lam r)) C_lvl u) / (R : ℝ)) * (T + t0 + Δ₀)) :=
          (mul_le_mul_left hμQg_le1 _).trans_eq (one_mul _)
        refine (add_le_add le_rfl h1).trans ?_
        have hnn1 : 0 ≤ (dualQuadPen c p.lam + Q_tilt + coupledNegErr m c p.lam)
            * (T + t0 + Δ₀) :=
          mul_nonneg (add_nonneg (add_nonneg (dualQuadPen_nonneg c p.lam) hQt_nn)
            (coupledNegErr_nonneg m c p.lam)) (by linarith)
        have hnn2 : 0 ≤ ((∑ r : Fin R, tightBridgeRateErr m (tiltedWeights c (p.lam r)) C_lvl u)
            / (R : ℝ)) * (T + t0 + Δ₀) :=
          mul_nonneg (div_nonneg (Finset.sum_nonneg fun r _ =>
            tightBridgeRateErr_nonneg m _ hC) hRpos.le) (by linarith)
        rw [← ENNReal.ofReal_add hnn1 hnn2]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbr_c := avg_tightBridgeRateErr_add_negErr_le m c (u := u) hR hC hlam
        nlinarith only [hbr_c, hT0, ht0_nn, hΔ₀]
      have h5_le : μ Q_good * ENNReal.ofReal (5 * K_ub * ℓ * C_lvl)
          ≤ ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) :=
        (mul_le_mul_left hμQg_le1 _).trans_eq (one_mul _)
      have hg_comb : (∫⁻ δ in Q_good, min (cplFrameCapSyncSG m f c K_sync S G T
              (d.gaugeShift m f (extendDelta m δ)))
            (ENNReal.ofReal (K_sync * (T + t0 + Δ₀))) ∂μ)
          + (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              frameCapLvlSG m f c K_main S G r T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
          + (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              frameExcessLvlSG m f c K_main C_exc S G r T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
          + (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else
                 min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                   * missedSumSG S G r (fun d₁ => K_r r d₁ + 1)
                       (d.gaugeShift m f (extendDelta m δ)))
                   (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
                 + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J
                     (d.gaugeShift m f (extendDelta m δ))
                 + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J
                     (d.gaugeShift m f (extendDelta m δ))
                 + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                     (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r)
                     (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S
                     J₀ J₁ (d.gaugeShift m f (extendDelta m δ))) ∂μ)
          + (∫⁻ δ in Q_good, min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              missedSumSG S G r (K_r r) (d.gaugeShift m f (extendDelta m δ))))
            (ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀))) ∂μ)
          = ∫⁻ δ in Q_good, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
              M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ := by
        have hm_sf : Measurable fun δ : NonSender m → ℝ =>
            min (cplFrameCapSyncSG m f c K_sync S G T (d.gaugeShift m f (extendDelta m δ)))
                (ENNReal.ofReal (K_sync * (T + t0 + Δ₀)))
              + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameCapLvlSG m f c K_main S G r T
                  (d.gaugeShift m f (extendDelta m δ)) := hm_sync.add hm_fc
        have hm_sfe : Measurable fun δ : NonSender m → ℝ =>
            min (cplFrameCapSyncSG m f c K_sync S G T (d.gaugeShift m f (extendDelta m δ)))
                (ENNReal.ofReal (K_sync * (T + t0 + Δ₀)))
              + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameCapLvlSG m f c K_main S G r T
                  (d.gaugeShift m f (extendDelta m δ))
              + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameExcessLvlSG m f c K_main C_exc S G r T
                  (d.gaugeShift m f (extendDelta m δ)) := hm_sf.add hm_fe
        have hm_sfer : Measurable fun δ : NonSender m → ℝ =>
            min (cplFrameCapSyncSG m f c K_sync S G T (d.gaugeShift m f (extendDelta m δ)))
                (ENNReal.ofReal (K_sync * (T + t0 + Δ₀)))
              + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameCapLvlSG m f c K_main S G r T
                  (d.gaugeShift m f (extendDelta m δ))
              + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, frameExcessLvlSG m f c K_main C_exc S G r T
                  (d.gaugeShift m f (extendDelta m δ))
              + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                  (if m.host r = m.sender then 0
                   else
                     min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                       * missedSumSG S G r (fun d₁ => K_r r d₁ + 1)
                           (d.gaugeShift m f (extendDelta m δ)))
                       (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
                     + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J
                         (d.gaugeShift m f (extendDelta m δ))
                     + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J
                         (d.gaugeShift m f (extendDelta m δ))
                     + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                         (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r)
                         (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r
                         S J₀ J₁ (d.gaugeShift m f (extendDelta m δ))) := hm_sfe.add hm_rem
        rw [← lintegral_add_left hm_sync, ← lintegral_add_left hm_sf,
          ← lintegral_add_left hm_sfe, ← lintegral_add_left hm_sfer]
        refine setLIntegral_congr_fun hQgm fun δ hδ => ?_
        unfold cplGaugeObs; dsimp only [K_r, t0, Δ₀]
        have hlvl_add : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              frameCapLvlSG m f c K_main S G r T (d.gaugeShift m f (extendDelta m δ))
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              frameExcessLvlSG m f c K_main C_exc S G r T (d.gaugeShift m f (extendDelta m δ))
            = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                min (frameCapLvlSG m f c K_main S G r T (d.gaugeShift m f (extendDelta m δ))
                  + frameExcessLvlSG m f c K_main C_exc S G r T
                      (d.gaugeShift m f (extendDelta m δ)))
                  (ENNReal.ofReal ((K_main + C_exc) * (T + t0 + Δ₀))) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun r _ => hlvl_cap_Q δ hδ r
        rw [add_assoc (min _ _), hlvl_add]
      have h1 : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * (T - t0))
            + ∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if m.host r = m.sender then 0
                 else tiltedCellObs m f (tiltedWeights c (p.lam r))
                   (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                   u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
                   (d.gaugeShift m f (extendDelta m δ))) ∂μ
          ≤ (ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * (T - t0))
                + ∫⁻ δ in Q_good, ∑ i ∈ Finset.range F_cap, tiltTerm i δ ∂μ)
            + (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if m.host r = m.sender then 0
                 else
                   min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                     * missedSumSG S G r (fun d₁ => K_r r d₁ + 1)
                         (d.gaugeShift m f (extendDelta m δ)))
                     (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
                   + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J
                       (d.gaugeShift m f (extendDelta m δ))
                   + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J
                       (d.gaugeShift m f (extendDelta m δ))
                   + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                       (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r)
                       (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r S
                       J₀ J₁ (d.gaugeShift m f (extendDelta m δ))) ∂μ)
            + μ Q_good * ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m
                (tiltedWeights c (p.lam r)) C_lvl u) / (R : ℝ)) * (T + t0 + Δ₀))
            + μ Q_good * ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m
                (tiltedWeights c (p.lam r)) (tiltedTarget c m.targetLatency (p.lam r)) C_lvl u)
                / (R : ℝ))
            + μ Q_good * ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) :=
        (add_le_add le_rfl hpack_int).trans_eq (by ac_rfl)
      have h2 := hframe_Q.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl le_rfl)
        hunp_int) le_rfl) le_rfl)
      have h3 : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * (T - t0))
            + ∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if m.host r = m.sender then 0
                 else tiltedCellObs m f (tiltedWeights c (p.lam r))
                   (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                   u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
                   (d.gaugeShift m f (extendDelta m δ))) ∂μ
          ≤ ((∫⁻ δ in Q_good, min (cplFrameCapSyncSG m f c K_sync S G T
                  (d.gaugeShift m f (extendDelta m δ)))
                (ENNReal.ofReal (K_sync * (T + t0 + Δ₀))) ∂μ)
              + (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                  frameCapLvlSG m f c K_main S G r T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
              + (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                  frameExcessLvlSG m f c K_main C_exc S G r T
                    (d.gaugeShift m f (extendDelta m δ)) ∂μ)
              + (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                  (if m.host r = m.sender then 0
                   else
                     min (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
                       * missedSumSG S G r (fun d₁ => K_r r d₁ + 1)
                           (d.gaugeShift m f (extendDelta m δ)))
                       (ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)))
                     + cplCurvesSumSG m f (p.wDist r) (c.discontinuities : ℝ) u C_cap ℓ M r S G J
                         (d.gaugeShift m f (extendDelta m δ))
                     + cplLowBufSG m f u p.αBlind (p.wBlind r) p.kBlind r S G ℓ J
                         (d.gaugeShift m f (extendDelta m δ))
                     + tiltedUnreadyDeficitSG m f (tiltedWeights c (p.lam r))
                         (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r)
                         (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r
                         S J₀ J₁ (d.gaugeShift m f (extendDelta m δ))) ∂μ)
              + (∫⁻ δ in Q_good, min (ENNReal.ofReal ded * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                  missedSumSG S G r (K_r r) (d.gaugeShift m f (extendDelta m δ))))
                (ENNReal.ofReal (M_unpl_rate * (T + t0 + Δ₀))) ∂μ))
            + (ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + coupledNegErr m c p.lam)
                  * (T + t0 + Δ₀))
                + μ Q_good * ENNReal.ofReal (((∑ r : Fin R, tightBridgeRateErr m
                    (tiltedWeights c (p.lam r)) C_lvl u) / (R : ℝ)) * (T + t0 + Δ₀)))
            + ENNReal.ofReal (2 * α * (C_sync + C_var + B_lam) * (T + t0 + Δ₀))
            + μ Q_good * ENNReal.ofReal (5 * K_ub * ℓ * C_lvl)
            + μ Q_good * Const2_fn d₀ := by
        have hc := h1.trans (add_le_add (add_le_add (add_le_add (add_le_add h2 le_rfl) le_rfl)
          le_rfl) le_rfl)
        refine hc.trans_eq ?_
        dsimp only [Const2_fn]; rw [mul_add (μ Q_good)]; ac_rfl
      rw [hg_comb] at h3
      exact h3.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hrate_comb) le_rfl)
        h5_le) le_rfl)
    -- Apply `cpl_le_add_min_of_le` on `Q_good` to cap `μ Q_good * Const2_fn d₀`!
    have hQ_cap : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * (T - t0))
          + ∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else tiltedCellObs m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
                 (d.gaugeShift m f (extendDelta m δ))) ∂μ
        ≤ μ Q_good * ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀)) * ENNReal.ofReal T := by
      have h1 : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * (T - t0))
          ≤ ENNReal.ofReal (C_sync * (T + t0 + Δ₀)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul hbar_le (by linarith) (by linarith) hCs_nn)
      have h2 : ∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else tiltedCellObs m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
               (d.gaugeShift m f (extendDelta m δ))) ∂μ
          ≤ ENNReal.ofReal (C_lvl * (T + t0 + Δ₀)) := by
        calc _ ≤ ∫⁻ _ in Q_good, ENNReal.ofReal (C_lvl * T) ∂μ :=
              setLIntegral_mono' hQgm fun δ _ => htcell_ub _
          _ = ENNReal.ofReal (C_lvl * T) * μ Q_good := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (C_lvl * T) * 1 :=
              mul_le_mul_right ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) _
          _ = ENNReal.ofReal (C_lvl * T) := mul_one _
          _ ≤ _ := ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (by linarith only [ht0_nn, hΔ₀]) hC)
      calc _ ≤ ENNReal.ofReal ((C_sync + C_lvl) * (T + t0 + Δ₀)) := by
            refine (add_le_add h1 h2).trans_eq ?_
            rw [← ENNReal.ofReal_add (mul_nonneg hCs_nn (by linarith only [hT0, ht0_nn, hΔ₀]))
              (mul_nonneg hC (by linarith only [hT0, ht0_nn, hΔ₀]))]; congr 1; ring
        _ ≤ ENNReal.ofReal ((1 - α) * (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀)) * T) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hlin : T + t0 + Δ₀ ≤ (1 + t0 + Δ₀) * T := by nlinarith only [hT_pos, ht0_nn, hΔ₀]
            have h1' : (C_sync + C_lvl) * (T + t0 + Δ₀)
                ≤ (C_sync + C_lvl) * ((1 + t0 + Δ₀) * T) :=
              mul_le_mul_of_nonneg_left hlin (add_nonneg hCs_nn hC)
            have h2' : 0 ≤ (C_sync + C_lvl) * ((1 + t0 + Δ₀) * T) := by positivity
            nlinarith only [h1α_ge, h1', h2']
        _ = μ Q_good * ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀))
              * ENNReal.ofReal T := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ Q_good), hμQg_real,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by linarith)]
    have hQ_capped := cpl_le_add_min_of_le hQ_raw hQ_cap
    rw [hrem2_Q_eq] at hQ_capped
    -- Step E: Add the `H_stall` piece of `∫⁻ tiltedCellObs` and merge `Q_good ∪ H_stall`!
    have hfull_split : ∫⁻ δ, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then 0
           else tiltedCellObs m f (tiltedWeights c (p.lam r))
             (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
             u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
             (d.gaugeShift m f (extendDelta m δ))) ∂μ
        = (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else tiltedCellObs m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
               (d.gaugeShift m f (extendDelta m δ))) ∂μ)
          + (∫⁻ δ in H_stall, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else tiltedCellObs m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
                 (d.gaugeShift m f (extendDelta m δ))) ∂μ) := by
      rw [← lintegral_union hHm hQg_H_disj]
      have hcompl0 : μ (Q_good ∪ H_stall)ᶜ = 0 := by
        have h1 : μ (Q_good ∪ H_stall) = 1 := by
          rw [measure_union hQg_H_disj hHm, hμQg_add]
        have h2 := measure_add_measure_compl (μ := μ) (hQgm.union hHm)
        rw [h1, measure_univ] at h2
        exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by rw [h2, add_zero])
      exact (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl0)).symm ▸ rfl
    have hH_tcell : (∫⁻ δ in H_stall, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then 0
           else tiltedCellObs m f (tiltedWeights c (p.lam r))
             (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
             u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
             (d.gaugeShift m f (extendDelta m δ))) ∂μ)
        ≤ ENNReal.ofReal (α * C_lvl * (T + t0 + Δ₀)) := by
      calc _ ≤ ∫⁻ _ in H_stall, ENNReal.ofReal (C_lvl * T) ∂μ :=
            setLIntegral_mono' hHm fun δ _ => htcell_ub _
        _ = ENNReal.ofReal (C_lvl * T) * μ H_stall := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (α * C_lvl * (T + t0 + Δ₀)) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ H_stall),
              ← ENNReal.ofReal_mul (mul_nonneg hC hT0.le)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hCT : C_lvl * T ≤ C_lvl * (T + t0 + Δ₀) := by nlinarith only [hC, ht0_nn, hΔ₀]
            dsimp only [α]; rw [mul_comm (C_lvl * T), mul_assoc]
            exact mul_le_mul_of_nonneg_left hCT hα0
    have hstall_comb : ENNReal.ofReal (2 * α * (C_sync + C_var + B_lam) * (T + t0 + Δ₀))
          + ENNReal.ofReal (α * C_lvl * (T + t0 + Δ₀))
        ≤ ENNReal.ofReal (α * stallRate * (T + t0 + Δ₀)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 2 * α * (C_sync + C_var + B_lam) + α * C_lvl ≤ α * stallRate := by
        dsimp only [stallRate]; nlinarith only [hα0, hCs_nn, hCv_nn, hBl_nn, hC]
      nlinarith only [h1, hT0, ht0_nn, hΔ₀]
    have hg_union : (∫⁻ δ in Q_good, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main
            C_exc ded M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
          + (∫⁻ δ in H_stall, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc
              ded M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
        ≤ ∫⁻ δ, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
            J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ := by
      rw [← lintegral_union hHm hQg_H_disj]
      exact setLIntegral_le_lintegral _ _
    have hrem_sub : (∫⁻ δ in Q_good, rem2_pt (d.gaugeShift m f (extendDelta m δ))
          * ENNReal.ofReal T ∂μ)
        ≤ ∫⁻ δ, rem2_pt (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ :=
      setLIntegral_le_lintegral Q_good _
    have heH_sub : (∫⁻ δ in H_stall, eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ)
        ≤ ∫⁻ δ, eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ :=
      setLIntegral_le_lintegral H_stall _
    rw [hfull_split, ← add_assoc]
    have hstep1 := add_le_add hQ_capped hH_tcell
    have hstep2 : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s * (T - t0))
          + (∫⁻ δ in Q_good, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else tiltedCellObs m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
                 (d.gaugeShift m f (extendDelta m δ))) ∂μ)
          + (∫⁻ δ in H_stall, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else tiltedCellObs m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ J₁
                 (d.gaugeShift m f (extendDelta m δ))) ∂μ)
        ≤ (∫⁻ δ in Q_good, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
              M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
          + (ENNReal.ofReal (2 * α * (C_sync + C_var + B_lam) * (T + t0 + Δ₀))
              + ENNReal.ofReal (α * C_lvl * (T + t0 + Δ₀)))
          + (∫⁻ δ in Q_good, rem2_pt (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ)
          + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
              * (T + t0 + Δ₀))
          + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) := hstep1.trans_eq (by ac_rfl)
    refine (hstep2.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (hstall_comb.trans hH_cover)) hrem_sub) le_rfl) le_rfl)).trans ?_
    calc _ = ((∫⁻ δ in Q_good, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc
                ded M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ)
              + (∫⁻ δ in H_stall, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc
                ded M_unpl_rate J₀ J₁ J T (d.gaugeShift m f (extendDelta m δ)) ∂μ))
            + (∫⁻ δ, rem2_pt (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ)
            + (∫⁻ δ in H_stall, eH (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal T ∂μ)
            + ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
                * (T + t0 + Δ₀))
            + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) := by ac_rfl
      _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add hg_union le_rfl) heH_sub) le_rfl)
          le_rfl

/-- Fixed-grid Branch 2 lower bound for any `σ` with `CarriesFramesOn` and any `CplBlindBound`
(covers BOTH uncoded `Compared` and coded `CodedCompared`!). -/
private theorem coupled_branch2_fixed_grid [Fintype H] [DecidableEq H]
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
      (coupledFiberMissWeight m f c u C_lvl))
    (hblind : CplBlindBound m f hR P D u p S G) :
    interiorProb m f * bayesAsymRisk m f (syncWeights c)
      + interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if m.host r = m.sender then
            ENNReal.ofReal ((c.missed : ℝ) - coupledFiberMissWeight m f c u C_lvl p.lam)
              * rxXrunRateLower m f r
          else
            tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
              u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)
      ≤ σ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
        + (interiorProb m f
            * ENNReal.ofReal (dualQuadPen c p.lam
                + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
        + ENNReal.ofReal (6 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
  classical
  have hprob := hD.prob
  have hm := hD.aemeasurable
  obtain ⟨hlam, hα1, hwd0, hwb0, hwM_rem, hwM_loc⟩ := hp
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set ρ_lo := m.rate * Real.exp (-m.clockTolerance)
  set Rtt_max := maxHostRtt m f
  set totRtt_max := maxTotalRtt m f
  set R_b := 2 * Rtt_max
  set C_sync := maxSyncFrameCost m f c
  set C_var := coupledVarCapAt m c u C_lvl R_b p.lam
  set B_lam := coupledShiftBudgetAt R_b p.lam
  set C_eff := excessMult m.clockTolerance u * C_lvl
  set K_sync := 4 * C_var + 10 * C_sync
  set K_main := (R : ℝ) * (C_eff + B_lam)
  set W_unp := 2 * (C_sync + C_var + B_lam + C_lvl)
  set C_exc := (R : ℝ) * W_unp * Real.exp (2 * m.clockTolerance) / (1 - u)
  set ded := coupledFiberMissWeight m f c u C_lvl p.lam
  set M_unpl_rate := 12 * (R : ℝ) * W_unp
  set stallRate := 3 * (C_sync + C_var + B_lam + C_lvl)
  set Q_tilt := (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ)
  set L_thr := levelThreshold c m.targetLatency (K_main + C_exc) + 2 * Δ₀
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have hRb_nn : 0 ≤ R_b := by linarith
  have hCs_nn : 0 ≤ C_sync := maxSyncFrameCost_nonneg m f c
  have hCv_nn : 0 ≤ C_var := coupledVarCapAt_nonneg m c hu1 hC hRb_nn p.lam
  have hBl_nn : 0 ≤ B_lam := coupledShiftBudgetAt_nonneg hRb_nn p.lam
  have hCeff_nn : 0 ≤ C_eff :=
    mul_nonneg (by unfold excessMult; have := sub_pos.mpr hu1; positivity) hC
  have hKsync_nn : 0 ≤ K_sync := by dsimp only [K_sync]; linarith
  have hKmain_nn : 0 ≤ K_main := mul_nonneg hRpos.le (add_nonneg hCeff_nn hBl_nn)
  have hW_nn : 0 ≤ W_unp := by dsimp only [W_unp]; linarith
  have hCexc_nn : 0 ≤ C_exc := by
    dsimp only [C_exc]; have := sub_pos.mpr hu1; positivity
  have hded_nn : 0 ≤ ded := coupledFiberMissWeight_nonneg m f c hu1 hC p.lam
  have hMun_nn : 0 ≤ M_unpl_rate := by dsimp only [M_unpl_rate]; positivity
  have hQt_nn : 0 ≤ Q_tilt :=
    div_nonneg (Finset.sum_nonneg fun r _ => tiltQuadShift_nonneg c (p.lam r)) hRpos.le
  have hBposR : ∀ r : Fin R, (0 : ℝ) < (m.devBlockSize (some (m.device r)) : ℝ) := fun r =>
    by exact_mod_cast m.devBlockSize_pos (some (m.device r))
  -- Horizon schedule:
  let J₀ : ℕ := ⌊(t0 + 2 * Rtt_max + Δ₀) / ℓ⌋₊ + 2
  let padJ : ℕ := ⌊(Rtt_max + Δ₀) / ℓ⌋₊ + 2
  let M_eff : ℕ := max M (⌊(2 * totRtt_max + 3 * Δ₀) / ℓ⌋₊ + 1)
  let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
  let J : ℕ → ℕ := fun n => J₁ n + padJ
  let T : ℕ → ℝ := fun n => ((J n + M_eff : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
  let nBlk : Fin R → ℕ → ℕ := fun r n =>
    ⌊(T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ)⌋₊
  let B_ceil : Fin R → ℕ → ℕ := fun r n =>
    ⌈(J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + f.totalRoundTrip m.sender (m.host r)
      + 2 * Δ₀ + t0⌉₊
  let K_ub : ℕ → ℝ := fun n =>
    1 + m.rate * Real.exp m.clockTolerance * ((J n : ℝ) * ℓ + Rtt_max + t0)
  have hJ₀_lo2 : t0 + 2 * Rtt_max + Δ₀ < (J₀ : ℝ) * ℓ := by
    have h1 : (t0 + 2 * Rtt_max + Δ₀) / ℓ < (J₀ : ℝ) := by
      dsimp only [J₀]; push_cast
      linarith [Nat.lt_floor_add_one ((t0 + 2 * Rtt_max + Δ₀) / ℓ)]
    exact (div_lt_iff₀ hℓ).mp h1
  have hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ := by linarith
  have hJ_lo : ∀ n, t0 + Δ₀ < (J n : ℝ) * ℓ := fun n => by
    have h1 : (J₀ : ℝ) * ℓ ≤ (J n : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show J₀ ≤ J n by dsimp only [J, J₁]; omega)) hℓ.le
    linarith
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
      have hcast : ((⌊(2 * totRtt_max + 3 * Δ₀) / ℓ⌋₊ + 1 : ℕ) : ℝ) ≤ (M_eff : ℝ) := by
        exact_mod_cast hle
      push_cast at hcast; linarith [Nat.lt_floor_add_one ((2 * totRtt_max + 3 * Δ₀) / ℓ)]
    have hM2 : 2 * totRtt_max + 3 * Δ₀ < (M_eff : ℝ) * ℓ := (div_lt_iff₀ hℓ).mp hM1
    have h1 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    have h2 : f.totalRoundTrip m.sender (m.host r) ≤ totRtt_max := le_maxTotalRtt m f (m.host r)
    dsimp only [T]
    have hadd : ((J n + M_eff : ℕ) : ℝ) * ℓ = (J n : ℝ) * ℓ + (M_eff : ℝ) * ℓ := by
      push_cast; ring
    linarith [hadd, hM2, h1, h2, hΔ₀]
  have hJ_le_T : ∀ n, (J n : ℝ) * ℓ ≤ T n := fun n => by
    have h1 : (J n : ℝ) * ℓ ≤ ((J n + M_eff : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M_eff) hℓ.le
    dsimp only [T]; linarith
  have hT_gt_t0 : ∀ n, t0 + 1 < T n := fun n => by
    have h1 : (J₀ : ℝ) * ℓ ≤ ((J n + M_eff : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show J₀ ≤ J n + M_eff by dsimp only [J, J₁]; omega)) hℓ.le
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by linarith [hT_gt_t0 n]
  have hN_ae : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]; have hset : {ω | ¬ D ω ∉ N} = D ⁻¹' N := by ext ω; simp
    rw [hset]; exact hN0
  have hae_N_fiber := cpl_ae_null_on_fiber hD hNm hN0
  have hae_Z : ∀ᵐ ω ∂P,
      0 < fiberZ m f (D ω).edgeSplits ∧ fiberZ m f (D ω).edgeSplits < ⊤ := by
    let o := refOrientation H
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    have hlaw_s : P.map (fun ω => (D ω).edgeSplits) = splitPrior m := by
      have hind_s : iIndepFun (fun (z : Edge H) ω => (D ω).part o (.split z)) P :=
        (hD.independent o).precomp fun _ _ h => by injection h
      have hmap := hind_s.map_fun_eq_infinitePi_map₀ hXsm
      have _ : ∀ z : Edge H, IsProbabilityMeasure (P.map fun ω => (D ω).edgeSplits z) :=
        fun z => (Measure.isProbabilityMeasure_map_iff (hXsm.eval z)).mpr hprob
      rw [hmap, Measure.infinitePi_eq_pi]
      congr 1; funext z
      have hne : (o z).1.1 ≠ (o z).1.2 := fun he =>
        z.2 (by rw [← (o z).2, he]; exact Sym2.mk_isDiag_iff.mpr rfl)
      rw [m.edgeShape_orient o z]
      exact (hD.split_law _ _ hne).map_eq
    exact (QuasiMeasurePreserving.ae ⟨hXsm, by rw [hlaw_s]⟩
      (ae_fiberZ_pos_lt_top m f)).mono fun _ h => h.2
  -- Define vanishing measurable remainders `rem2_pt` and `eH`:
  let Const2_fn : Draw H R → ℝ≥0∞ := fun d' =>
    ENNReal.ofReal ((∑ r : Fin R, bridgeConstTarget m (tiltedWeights c (p.lam r))
        (tiltedTarget c m.targetLatency (p.lam r)) C_lvl u) / (R : ℝ))
      + ∑ r : Fin R, ENNReal.ofReal W_unp * (ENNReal.ofReal Δ₀ * firstFramesSG S G r d'
          + ENNReal.ofReal (L_thr + 4 * Rtt_max + ((M_eff : ℝ) * ℓ + 4 * Δ₀ + 1)
            + (3 / (1 - u)) * Δ₀ + 2 * t0))
  have hConst2_m : Measurable Const2_fn :=
    measurable_const.add (Finset.measurable_sum Finset.univ fun r _ =>
      measurable_const.mul ((measurable_const.mul (measurable_firstFramesSG hSm hGm r)).add
        measurable_const))
  let rem2_pt : ℕ → Draw H R → ℝ≥0∞ := fun n d' =>
    min (Const2_fn d' / ENNReal.ofReal (T n))
      (ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀)))
  have hrem2_m : ∀ n, Measurable (rem2_pt n) := fun n =>
    (hConst2_m.div_const _).min measurable_const
  let eH : ℕ → Draw H R → ℝ≥0∞ := fun n =>
    cplBranch2StallExcess m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
      stallRate J₀ (J₁ n) (J n) (T n)
  have heH_m : ∀ n, Measurable (eH n) := fun n =>
    measurable_cplBranch2StallExcess m f hR c hu1 M hwd0 hSm hGm K_sync K_main C_exc ded
      M_unpl_rate stallRate J₀ (J₁ n) (J n) (T n)
  have hrf_rem2 : limsup (fun n => ∫⁻ ω, rem2_pt n (D ω) ∂P) atTop ≤ 0 := by
    have hrem_zero : ∀ᵐ ω ∂P, limsup (fun n => rem2_pt n (D ω)) atTop ≤ 0 := by
      refine Eventually.of_forall fun ω => ?_
      have hfin : Const2_fn (D ω) ≠ ⊤ := by
        dsimp only [Const2_fn]
        refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.mpr fun r _ => ?_⟩
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.mpr ⟨?_, ENNReal.ofReal_ne_top⟩)
        rw [firstFramesSG_eq]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
      have hlim : Tendsto (fun n => Const2_fn (D ω) / ENNReal.ofReal (T n)) atTop (𝓝 0) := by
        have hrew : ∀ n, Const2_fn (D ω) / ENNReal.ofReal (T n)
            = ENNReal.ofReal ((Const2_fn (D ω)).toReal / T n) := fun n => by
          rw [ENNReal.ofReal_div_of_pos (zero_lt_one.trans (hT_pos n)), ENNReal.ofReal_toReal hfin]
        simp_rw [hrew]; rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div_atTop hT_tendsto)
      rw [← hlim.limsup_eq]
      exact Filter.limsup_le_limsup (Eventually.of_forall fun n => min_le_left _ _)
        (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
        (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    calc limsup (fun n => ∫⁻ ω, rem2_pt n (D ω) ∂P) atTop
        ≤ ∫⁻ _ω, (0 : ℝ≥0∞) ∂P :=
          limsup_lintegral_le_of_bounded (μ := P)
            (M := ENNReal.ofReal (2 * (C_sync + C_lvl) * (1 + t0 + Δ₀)))
            ENNReal.ofReal_ne_top (fun _ _ => min_le_right _ _) hrem_zero
      _ = 0 := lintegral_zero
  have hrf_eH : limsup (fun n => ∫⁻ ω, eH n (D ω) ∂P) atTop ≤ 0 :=
    cpl_branch2_stall_excess_limsup_zero hD hR c hu1 hC hℓ M K_sync K_main C_exc
      hT_pos hT_tendsto hJ_ratio hJ_le_T
  have hrf_obs := cplAccruedObs_limsup_le (K_sync := K_sync) (K_main := K_main) (C_exc := C_exc)
    (ded := ded) (M_unpl_rate := M_unpl_rate) hD hB hex hR hu0 hu1 hC hCcap hℓ hM hN0
    (fun d hd hs hnot =>
      ⟨(hNok d hd hs hnot).1, (hNok d hd hs hnot).2.2.1, (hNok d hd hs hnot).2.2.2⟩)
    hKsync_nn hKmain_nn hCexc_nn hded_nn hMun_nn hwd0 hwb0 hwM_rem hwM_loc
    (le_max_left M _) hJ₀_lo hJT_blind
  have hslack_lim := cpl_blindSlack_avg_limsup_zero hD hR hwb0 S G hT_pos hT_tendsto hJ_ratio
  -- Fixed-`n` integrated bound!
  let lhs2 : ℕ → ℝ≥0∞ := fun n =>
    interiorProb m f * ENNReal.ofReal ((T n - t0) / T n) * bayesAsymRisk m f (syncWeights c)
      + interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if m.host r = m.sender then
            ENNReal.ofReal ((nBlk r n : ℝ) / T n)
              * (ENNReal.ofReal ((c.missed : ℝ) - ded)
                  * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                      rxSampleMissProb m f r (Real.exp m.clockTolerance
                        * (m.speakerLead r + (j : ℝ) / m.rate)))
          else
            ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
              * tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                  u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)
  have hlhs2_le : ∀ n, lhs2 n
      ≤ (∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
            J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω) / ENNReal.ofReal (T n) ∂P)
        + interiorProb m f * ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt
            + bridgeRateErr m c C_lvl u) * ((T n + t0 + Δ₀) / T n))
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
              * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
              * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))
        + (∫⁻ ω, rem2_pt n (D ω) ∂P)
        + (∫⁻ ω, eH n (D ω) ∂P)
        + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) := by
    intro n
    have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
    have hTn_ne : ENNReal.ofReal (T n) ≠ 0 := (ENNReal.ofReal_pos.mpr hTn0).ne'
    -- Integrate the fiber bound over `ω ∈ interiorOffsets m f`:
    have hpt_int : ∀ᵐ ω ∂P,
        (interiorOffsets m f).indicator
            (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits
              * (T n - t0))) (D ω)
          + (interiorOffsets m f).indicator (fun d => ∫⁻ δ, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then 0
               else tiltedCellObs m f (tiltedWeights c (p.lam r))
                 (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                 u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n)
                 (d.gaugeShift m f (extendDelta m δ))) ∂(fiberMeasure m f d.edgeSplits)) (D ω)
        ≤ (interiorOffsets m f).indicator (fun d => ∫⁻ δ, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p
              S G K_sync K_main C_exc ded M_unpl_rate J₀ (J₁ n) (J n) (T n)
              (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits)) (D ω)
          + (interiorOffsets m f).indicator (fun d => ∫⁻ δ, rem2_pt n
              (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal (T n)
              ∂(fiberMeasure m f d.edgeSplits)) (D ω)
          + (interiorOffsets m f).indicator (fun d => ∫⁻ δ, eH n
              (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal (T n)
              ∂(fiberMeasure m f d.edgeSplits)) (D ω)
          + (interiorOffsets m f).indicator (fun _ =>
              ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
                * (T n + t0 + Δ₀))) (D ω)
          + (interiorOffsets m f).indicator (fun _ =>
              ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl)) (D ω) := by
      filter_upwards [hD.ae_regular, hD.ae_jitterCount_int_all, hD.ae_txJitterCount_int_all,
          hD.ae_rxJitterCount_int_all, hae_Z, hae_N_fiber, hN_ae]
        with ω hd hint htxint hrxint ⟨hZpos, hZfin⟩ hNfib hNotN
      by_cases hmem : D ω ∈ interiorOffsets m f
      · simp only [Set.indicator_of_mem hmem]
        have hok := hNok (D ω) hd (hD.shaped ω) hNotN
        exact cpl_branch2_fiber_bound hex hR hd (hD.shaped ω) hok.2.2.2 hint htxint hrxint
          hZpos hZfin σ lookahead c hu0 hu1 hC hℓ hpos hframes hSm hGm hNm (hNfib hmem) hNok
          hlam hwd0 (show J₀ ≤ J₁ n by dsimp only [J₁]; omega)
          (show J₁ n ≤ J n by dsimp only [J]; omega) hJ₀_lo2 (hJ₁_J n) rfl
      · simp only [Set.indicator_of_notMem hmem, add_zero]; exact zero_le
    -- Measurability of the fiber-averaged functions on `Draw H R` (via `Φ`):
    have hfib_aem : ∀ {g : Draw H R → ℝ≥0∞}, Measurable g →
        AEMeasurable (fun ω => (interiorOffsets m f).indicator (fun d => ∫⁻ δ,
          g (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits)) (D ω)) P :=
      fun {g} hg => by
        let Φg : Draw H R → ℝ≥0∞ := (interiorOffsets m f).indicator (fun d =>
          (fiberZ m f d.edgeSplits)⁻¹ * ∫⁻ δ,
            fiberWeight m f d.edgeSplits δ * g (d.gaugeShiftM m f (extendDelta m δ)) ∂volume)
        have hΦm : Measurable Φg := by
          have harg_w : Measurable fun q : Draw H R × (NonSender m → ℝ) => (q.1.edgeSplits, q.2) :=
            (measurable_edgeSplits.comp measurable_fst).prodMk measurable_snd
          exact (((measurable_fiberZ m f).comp measurable_edgeSplits).inv.mul
            ((((measurable_fiberWeight m f).comp harg_w).mul
              (hg.comp (measurable_cplGaugeShiftM_ext m f))).lintegral_prod_right')).indicator
            (measurableSet_interiorOffsets m f)
        have heq : (fun ω => (interiorOffsets m f).indicator (fun d => ∫⁻ δ,
              g (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits)) (D ω))
            = fun ω => Φg (D ω) := funext fun ω => by
          by_cases hmem : D ω ∈ interiorOffsets m f
          · simp only [Φg, Set.indicator_of_mem hmem, fiberMeasure, lintegral_smul_measure,
              smul_eq_mul]
            congr 1
            have harg_w : Measurable fun δ : NonSender m → ℝ => ((D ω).edgeSplits, δ) :=
              (measurable_const (a := (D ω).edgeSplits)).prodMk measurable_id
            have hrew : (fun δ => g ((D ω).gaugeShift m f (extendDelta m δ)))
                = fun δ => g ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
              funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
            rw [hrew]
            exact lintegral_withDensity_eq_lintegral_mul volume
              ((measurable_fiberWeight m f).comp harg_w)
              (hg.comp (measurable_cplGaugeShiftM_ext_at m f (D ω)))
          · simp only [Φg, Set.indicator_of_notMem hmem]
        rw [heq]; exact hΦm.comp_aemeasurable hm
    have hgm_g := measurable_cplGaugeObs m f hR c (C_cap := C_cap) (C_lvl := C_lvl) (ℓ := ℓ) hu1 M
      hwd0 hSm hGm K_sync K_main C_exc ded M_unpl_rate J₀ (J₁ n) (J n) (T n)
    have hgm_r : Measurable fun d => rem2_pt n d * ENNReal.ofReal (T n) :=
      (hrem2_m n).mul_const _
    have hgm_e : Measurable fun d => eH n d * ENNReal.ofReal (T n) := (heH_m n).mul_const _
    have hgm_tc : Measurable fun d => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then 0
         else tiltedCellObs m f (tiltedWeights c (p.lam r))
           (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
           u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n) d) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => by
        by_cases hrl : m.host r = m.sender
        · simp_rw [ite_eq_left hrl]; exact measurable_const
        · simp_rw [ite_eq_right hrl]
          exact measurable_tiltedCellObs m f _ _ (hwd0 r) c.discontinuities.coe_nonneg hu1
            C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n))
    have ha1 := hfib_aem hgm_g
    have ha2 := hfib_aem hgm_r
    have ha3 := hfib_aem hgm_e
    have ha4 : AEMeasurable (fun ω => (interiorOffsets m f).indicator (fun _ =>
        ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
          * (T n + t0 + Δ₀))) (D ω)) P :=
      (measurable_const.indicator (measurableSet_interiorOffsets m f)).comp_aemeasurable hm
    have ha12 : AEMeasurable (fun ω =>
        (interiorOffsets m f).indicator (fun d => ∫⁻ δ, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p
            S G K_sync K_main C_exc ded M_unpl_rate J₀ (J₁ n) (J n) (T n)
            (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits)) (D ω)
        + (interiorOffsets m f).indicator (fun d => ∫⁻ δ, rem2_pt n
            (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal (T n)
            ∂(fiberMeasure m f d.edgeSplits)) (D ω)) P := ha1.add ha2
    have ha123 : AEMeasurable (fun ω =>
        (interiorOffsets m f).indicator (fun d => ∫⁻ δ, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p
            S G K_sync K_main C_exc ded M_unpl_rate J₀ (J₁ n) (J n) (T n)
            (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits)) (D ω)
        + (interiorOffsets m f).indicator (fun d => ∫⁻ δ, rem2_pt n
            (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal (T n)
            ∂(fiberMeasure m f d.edgeSplits)) (D ω)
        + (interiorOffsets m f).indicator (fun d => ∫⁻ δ, eH n
            (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal (T n)
            ∂(fiberMeasure m f d.edgeSplits)) (D ω)) P := ha12.add ha3
    have ha1234 : AEMeasurable (fun ω =>
        (interiorOffsets m f).indicator (fun d => ∫⁻ δ, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p
            S G K_sync K_main C_exc ded M_unpl_rate J₀ (J₁ n) (J n) (T n)
            (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits)) (D ω)
        + (interiorOffsets m f).indicator (fun d => ∫⁻ δ, rem2_pt n
            (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal (T n)
            ∂(fiberMeasure m f d.edgeSplits)) (D ω)
        + (interiorOffsets m f).indicator (fun d => ∫⁻ δ, eH n
            (d.gaugeShift m f (extendDelta m δ)) * ENNReal.ofReal (T n)
            ∂(fiberMeasure m f d.edgeSplits)) (D ω)
        + (interiorOffsets m f).indicator (fun _ =>
            ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
              * (T n + t0 + Δ₀))) (D ω)) P := ha123.add ha4
    have ha_tc := hfib_aem hgm_tc
    have hint_all := lintegral_mono_ae hpt_int
    rw [lintegral_add_right' _ ha_tc, lintegral_add_left' ha1234, lintegral_add_left' ha123,
      lintegral_add_left' ha12, lintegral_add_left' ha1] at hint_all
    -- Evaluate the two indicator-constant integrals via `hD.measure_interiorOffsets`:
    have hind_const' : ∀ a : ℝ≥0∞,
        ∫⁻ ω, (interiorOffsets m f).indicator (fun _ => a) (D ω) ∂P = interiorProb m f * a :=
      fun a => by
        have hmeas : Measurable ((interiorOffsets m f).indicator (fun _ : Draw H R => a)) :=
          measurable_const.indicator (measurableSet_interiorOffsets m f)
        rw [← lintegral_map' hmeas.aemeasurable hm,
          lintegral_indicator_const (measurableSet_interiorOffsets m f),
          Measure.map_apply_of_aemeasurable hm (measurableSet_interiorOffsets m f),
          hD.measure_interiorOffsets, mul_comm]
    rw [hind_const', hind_const'] at hint_all
    -- Lower bound the LHS of `hint_all`:
    have hlhs_s1 : interiorProb m f * ENNReal.ofReal (T n - t0) * bayesAsymRisk m f (syncWeights c)
        = ∫⁻ ω, (interiorOffsets m f).indicator
            (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits
              * (T n - t0))) (D ω) ∂P := by
      have hrew : ∀ ω, (interiorOffsets m f).indicator
            (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits
              * (T n - t0))) (D ω)
          = ENNReal.ofReal (T n - t0) * (interiorOffsets m f).indicator
              (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)) (D ω) :=
        fun ω => by
          by_cases hmem : D ω ∈ interiorOffsets m f
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
              ENNReal.ofReal_mul (bayesAsymRiskAt_nonneg m f (syncWeights c) _), mul_comm]
          · simp [Set.indicator_of_notMem hmem]
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_interior_bayesAsymRiskAt_eq hD c hR]
      ring
    have hlhs_rem : interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if m.host r = m.sender then 0
          else ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ)
            * tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
                (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)
        ≤ ∫⁻ ω, (interiorOffsets m f).indicator (fun d => ∫⁻ δ, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else tiltedCellObs m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n)
               (d.gaugeShift m f (extendDelta m δ)))
                 ∂(fiberMeasure m f d.edgeSplits)) (D ω) ∂P := by
      have hpull : ∀ ω, (interiorOffsets m f).indicator (fun d => ∫⁻ δ, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then 0
             else tiltedCellObs m f (tiltedWeights c (p.lam r))
               (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
               u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n)
               (d.gaugeShift m f (extendDelta m δ))) ∂(fiberMeasure m f d.edgeSplits)) (D ω)
          = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if m.host r = m.sender then 0
              else (interiorOffsets m f).indicator (fun d => ∫⁻ δ,
                tiltedCellObs m f (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                  u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n)
                  (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits)) (D ω) := by
        intro ω
        by_cases hmem : D ω ∈ interiorOffsets m f
        · rw [Set.indicator_of_mem hmem]
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne),
            lintegral_finsetSum _ fun r _ => by
              by_cases hrl : m.host r = m.sender
              · simp_rw [ite_eq_left hrl]; exact measurable_const
              · simp_rw [ite_eq_right hrl]
                have hrew : (fun δ => tiltedCellObs m f (tiltedWeights c (p.lam r))
                      (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                      u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n)
                      ((D ω).gaugeShift m f (extendDelta m δ)))
                    = fun δ => tiltedCellObs m f (tiltedWeights c (p.lam r))
                      (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                      u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n)
                      ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
                  funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
                rw [hrew]
                exact (measurable_tiltedCellObs m f _ _ (hwd0 r) c.discontinuities.coe_nonneg hu1
                  C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n)).comp
                  (measurable_cplGaugeShiftM_ext_at m f (D ω))]
          congr 1; refine Finset.sum_congr rfl fun r _ => by
            by_cases hrl : m.host r = m.sender <;> simp [hrl, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          symm
          have h0 : ∀ r : Fin R, (if m.host r = m.sender then (0 : ℝ≥0∞)
              else (interiorOffsets m f).indicator (fun d => ∫⁻ δ,
                tiltedCellObs m f (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                  u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n)
                  (d.gaugeShift m f (extendDelta m δ))
                    ∂(fiberMeasure m f d.edgeSplits)) (D ω)) = 0 :=
            fun r => by
              by_cases hrl : m.host r = m.sender <;> simp [hrl, Set.indicator_of_notMem hmem]
          simp [h0]
      simp_rw [hpull]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne),
        lintegral_finsetSum' _ fun r _ => by
          by_cases hrl : m.host r = m.sender
          · simp_rw [ite_eq_left hrl]; exact aemeasurable_const
          · simp_rw [ite_eq_right hrl]
            exact hfib_aem (measurable_tiltedCellObs m f _ _ (hwd0 r) c.discontinuities.coe_nonneg
              hu1 C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r J₀ (J₁ n))]
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      by_cases hrl : m.host r = m.sender
      · simp [hrl]
      · simp only [ite_eq_right hrl]
        exact lintegral_fiber_tiltedCellObs_ge hD _ _ (C_cap := C_cap) (C_lvl := C_lvl)
          (α_b := p.αBlind) (w_b := p.wBlind r) (hwd0 r) c.discontinuities.coe_nonneg hu1 hℓ.le
          M p.kBlind hrl J₀ (J₁ n)
    -- Apply `lintegral_gaugeFiber_le` on the three fiber integrals on RHS of `hint_all`!
    have hgf1 := lintegral_gaugeFiber_le hD hgm_g
    have hgf2 := lintegral_gaugeFiber_le hD hgm_r
    have hgf3 := lintegral_gaugeFiber_le hD hgm_e
    have h5_int : interiorProb m f * ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl)
        ≤ ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) :=
      (mul_le_mul_left (interiorProb_le_one m f) _).trans_eq (one_mul _)
    -- Local speakers bound: `interiorProb * local_rate ≤ ∫⁻ cplLocalObs`:
    have hlhs_loc : interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if m.host r = m.sender then
            (nBlk r n : ℝ≥0∞) * (ENNReal.ofReal ((c.missed : ℝ) - ded)
              * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                  rxSampleMissProb m f r (Real.exp m.clockTolerance
                    * (m.speakerLead r + (j : ℝ) / m.rate)))
          else 0)
        ≤ ∫⁻ ω, cplLocalObs m f ((c.missed : ℝ) - ded) (fun r => nBlk r n) (D ω) ∂P := by
      have hloc_eq : ∫⁻ ω, cplLocalObs m f ((c.missed : ℝ) - ded) (fun r => nBlk r n) (D ω) ∂P
          = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if m.host r = m.sender then
                ∫⁻ ω, localHorizonObs m f ((c.missed : ℝ) - ded) r (nBlk r n) (D ω) ∂P else 0 := by
        unfold cplLocalObs
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne),
          lintegral_finsetSum' _ fun r _ => by
            by_cases hrl : m.host r = m.sender
            · simp_rw [ite_eq_left hrl]
              exact (measurable_localHorizonObs m f _ r (nBlk r n)).comp_aemeasurable hm
            · simp_rw [ite_eq_right hrl]; exact aemeasurable_const]
        congr 1; refine Finset.sum_congr rfl fun r _ =>
          by by_cases hrl : m.host r = m.sender <;> simp [hrl]
      refine (mul_le_mul_left (interiorProb_le_one m f) _).trans ?_
      rw [one_mul, hloc_eq]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      by_cases hrl : m.host r = m.sender
      · rw [ite_eq_left hrl, ite_eq_left hrl, local_horizon_expectation hD]
        exact le_of_eq (by ring)
      · simp [hrl]
    -- Combine `lhs2 n * T n`!
    have hlhs_T_eq : lhs2 n * ENNReal.ofReal (T n)
        = interiorProb m f * ENNReal.ofReal (T n - t0) * bayesAsymRisk m f (syncWeights c)
          + interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if m.host r = m.sender then
                (nBlk r n : ℝ≥0∞) * (ENNReal.ofReal ((c.missed : ℝ) - ded)
                  * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                      rxSampleMissProb m f r (Real.exp m.clockTolerance
                        * (m.speakerLead r + (j : ℝ) / m.rate)))
              else 0)
          + interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if m.host r = m.sender then 0
              else ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ)
                * tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
                    (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                    u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r) := by
      dsimp only [lhs2]
      rw [add_mul]
      have hpart1 : interiorProb m f * ENNReal.ofReal ((T n - t0) / T n)
            * bayesAsymRisk m f (syncWeights c) * ENNReal.ofReal (T n)
          = interiorProb m f * ENNReal.ofReal (T n - t0) * bayesAsymRisk m f (syncWeights c) := by
        rw [ENNReal.ofReal_div_of_pos hTn0, div_eq_mul_inv]
        calc _ = interiorProb m f * ENNReal.ofReal (T n - t0) * bayesAsymRisk m f (syncWeights c)
                * ((ENNReal.ofReal (T n))⁻¹ * ENNReal.ofReal (T n)) := by ring
          _ = _ := by rw [ENNReal.inv_mul_cancel hTn_ne ENNReal.ofReal_ne_top, mul_one]
      have hpart2 : interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if m.host r = m.sender then
                ENNReal.ofReal ((nBlk r n : ℝ) / T n)
                  * (ENNReal.ofReal ((c.missed : ℝ) - ded)
                      * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                          rxSampleMissProb m f r (Real.exp m.clockTolerance
                            * (m.speakerLead r + (j : ℝ) / m.rate)))
              else
                ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
                  * tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
                      (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r)
                      (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)
            * ENNReal.ofReal (T n)
          = interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if m.host r = m.sender then
                (nBlk r n : ℝ≥0∞) * (ENNReal.ofReal ((c.missed : ℝ) - ded)
                  * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                      rxSampleMissProb m f r (Real.exp m.clockTolerance
                        * (m.speakerLead r + (j : ℝ) / m.rate)))
              else 0)
            + interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                if m.host r = m.sender then 0
                else ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ)
                  * tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
                      (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r)
                      (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M
                      p.kBlind r) := by
        rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, mul_assoc, Finset.sum_mul]
        congr 1; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hrl : m.host r = m.sender
        · rw [ite_eq_left hrl, ite_eq_left hrl, ite_eq_left hrl, add_zero,
            ENNReal.ofReal_div_of_pos hTn0, ENNReal.ofReal_natCast, div_eq_mul_inv]
          calc _ = (nBlk r n : ℝ≥0∞) * (ENNReal.ofReal ((c.missed : ℝ) - ded)
                    * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                        rxSampleMissProb m f r (Real.exp m.clockTolerance
                          * (m.speakerLead r + (j : ℝ) / m.rate)))
                    * ((ENNReal.ofReal (T n))⁻¹ * ENNReal.ofReal (T n)) := by ring
            _ = _ := by rw [ENNReal.inv_mul_cancel hTn_ne ENNReal.ofReal_ne_top, mul_one]
        · rw [ite_eq_right hrl, ite_eq_right hrl, ite_eq_right hrl, zero_add,
            ENNReal.ofReal_div_of_pos hTn0, div_eq_mul_inv]
          calc _ = ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ)
                    * tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
                        (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r)
                        (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r
                    * ((ENNReal.ofReal (T n))⁻¹ * ENNReal.ofReal (T n)) := by ring
            _ = _ := by rw [ENNReal.inv_mul_cancel hTn_ne ENNReal.ofReal_ne_top, mul_one]
      rw [hpart1, hpart2, add_assoc]
    have hrepl := cplGaugeObs_add_local_lintegral_le (c := c) (C_cap := C_cap) (C_lvl := C_lvl)
      hD hex hR hu0 hu1 hℓ hM hℓ_rtt hframes hSm hGm hNm hN0
      (fun d hd hs hnot => ⟨(hNok d hd hs hnot).1, (hNok d hd hs hnot).2.1⟩)
      hwd0 hblind K_sync K_main C_exc ded M_unpl_rate J₀ (J₁ n) (J n) (fun r => nBlk r n)
      (hJ_lo n) (hJT_blind n)
    dsimp only at hrepl
    have hmul_T : lhs2 n * ENNReal.ofReal (T n)
        ≤ (∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
              J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω) ∂P)
          + interiorProb m f * ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt
              + bridgeRateErr m c C_lvl u) * (T n + t0 + Δ₀))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else ENNReal.ofReal (B_ceil r n : ℝ)
                * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else ∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P)
          + (∫⁻ ω, rem2_pt n (D ω) * ENNReal.ofReal (T n) ∂P)
          + (∫⁻ ω, eH n (D ω) * ENNReal.ofReal (T n) ∂P)
          + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := by
      have hfib_comb : interiorProb m f * ENNReal.ofReal (T n - t0)
            * bayesAsymRisk m f (syncWeights c)
            + interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                if m.host r = m.sender then 0
                else ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ)
                  * tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
                      (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r)
                      (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)
          ≤ (∫⁻ ω, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
                M_unpl_rate J₀ (J₁ n) (J n) (T n) (D ω) ∂P)
            + (∫⁻ ω, rem2_pt n (D ω) * ENNReal.ofReal (T n) ∂P)
            + (∫⁻ ω, eH n (D ω) * ENNReal.ofReal (T n) ∂P)
            + interiorProb m f * ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt
                + bridgeRateErr m c C_lvl u) * (T n + t0 + Δ₀))
            + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := by
        rw [hlhs_s1]
        exact (add_le_add le_rfl hlhs_rem).trans (hint_all.trans
          (add_le_add (add_le_add (add_le_add (add_le_add hgf1 hgf2) hgf3) le_rfl) h5_int))
      rw [hlhs_T_eq]
      calc _ = (interiorProb m f * ENNReal.ofReal (T n - t0) * bayesAsymRisk m f (syncWeights c)
                  + interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                      if m.host r = m.sender then 0
                      else ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ)
                        * tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
                            (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r)
                            (c.discontinuities : ℝ) u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M
                            p.kBlind r))
                + interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                    if m.host r = m.sender then
                      (nBlk r n : ℝ≥0∞) * (ENNReal.ofReal ((c.missed : ℝ) - ded)
                        * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                            rxSampleMissProb m f r (Real.exp m.clockTolerance
                              * (m.speakerLead r + (j : ℝ) / m.rate)))
                    else 0) := by ac_rfl
        _ ≤ ((∫⁻ ω, cplGaugeObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
                  M_unpl_rate J₀ (J₁ n) (J n) (T n) (D ω) ∂P)
                + (∫⁻ ω, cplLocalObs m f ((c.missed : ℝ) - ded) (fun r => nBlk r n) (D ω) ∂P))
              + interiorProb m f * ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt
                  + bridgeRateErr m c C_lvl u) * (T n + t0 + Δ₀))
              + (∫⁻ ω, rem2_pt n (D ω) * ENNReal.ofReal (T n) ∂P)
              + (∫⁻ ω, eH n (D ω) * ENNReal.ofReal (T n) ∂P)
              + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) :=
            (add_le_add hfib_comb hlhs_loc).trans_eq (by ac_rfl)
        _ ≤ _ := (add_le_add (add_le_add (add_le_add (add_le_add hrepl le_rfl) le_rfl) le_rfl)
            le_rfl).trans_eq (by dsimp only [B_ceil, t0, Δ₀]; ac_rfl)
    have hdiv := ENNReal.div_le_div_right hmul_T (ENNReal.ofReal (T n))
    rw [ENNReal.mul_div_cancel_right hTn_ne ENNReal.ofReal_ne_top] at hdiv
    refine hdiv.trans_eq ?_
    simp only [ENNReal.add_div]
    have hd1 : (∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
          M_unpl_rate J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω) ∂P) / ENNReal.ofReal (T n)
        = ∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
            J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω) / ENNReal.ofReal (T n) ∂P := by
      have h1 : ∀ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded
            M_unpl_rate J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω) / ENNReal.ofReal (T n)
          = cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main C_exc ded M_unpl_rate
            J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω) * (ENNReal.ofReal (T n))⁻¹ :=
        fun _ => div_eq_mul_inv _ _
      simp_rw [h1]; rw [div_eq_mul_inv]
      exact (lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hTn_ne)).symm
    have hd2 : (interiorProb m f * ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt
            + bridgeRateErr m c C_lvl u) * (T n + t0 + Δ₀))) / ENNReal.ofReal (T n)
        = interiorProb m f * ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt
            + bridgeRateErr m c C_lvl u) * ((T n + t0 + Δ₀) / T n)) := by
      rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hTn0,
        mul_div_assoc]
    have hd3 : ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else ENNReal.ofReal (B_ceil r n : ℝ)
              * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)) / ENNReal.ofReal (T n)
        = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
              * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r) := by
      rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun r _ => by
        by_cases hrl : m.host r = m.sender
        · simp [hrl]
        · rw [ite_eq_right hrl, ite_eq_right hrl, ENNReal.ofReal_div_of_pos hTn0, div_eq_mul_inv]
          ring
    have hd4 : ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else ∫⁻ ω, ENNReal.ofReal (p.wBlind r)
              * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P)) / ENNReal.ofReal (T n)
        = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
            else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
              * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n)) := by
      rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun r _ => by
        by_cases hrl : m.host r = m.sender
        · simp [hrl]
        · simp only [ite_eq_right hrl, div_eq_mul_inv]
    have hd5 : (∫⁻ ω, rem2_pt n (D ω) * ENNReal.ofReal (T n) ∂P) / ENNReal.ofReal (T n)
        = ∫⁻ ω, rem2_pt n (D ω) ∂P := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ENNReal.mul_div_cancel_right hTn_ne ENNReal.ofReal_ne_top]
    have hd6 : (∫⁻ ω, eH n (D ω) * ENNReal.ofReal (T n) ∂P) / ENNReal.ofReal (T n)
        = ∫⁻ ω, eH n (D ω) ∂P := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ENNReal.mul_div_cancel_right hTn_ne ENNReal.ofReal_ne_top]
    have hd7 : ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) / ENNReal.ofReal (T n)
        = ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) :=
      (ENNReal.ofReal_div_of_pos hTn0).symm
    rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7]
  -- Pass `n → ∞`!
  have hbar_fin : bayesAsymRisk m f (syncWeights c) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C_sync)) ?_
    unfold bayesAsymRisk
    calc ∫⁻ s, ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s) ∂(splitPrior m)
        ≤ ∫⁻ _s, ENNReal.ofReal C_sync ∂(splitPrior m) :=
          lintegral_mono_ae ((ae_fiberZ_pos_lt_top m f).mono fun s ⟨hs_ioo, hZp, hZf⟩ =>
            ENNReal.ofReal_le_ofReal (bayesAsymRiskAt_le_maxAsymFrameCost hs_ioo hZp hZf
              (syncWeights c) hR))
      _ = ENNReal.ofReal C_sync := by rw [lintegral_const, measure_univ, mul_one]
  have hlhs2_lim : Tendsto lhs2 atTop
      (𝓝 (interiorProb m f * bayesAsymRisk m f (syncWeights c)
        + interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            if m.host r = m.sender then
              ENNReal.ofReal ((c.missed : ℝ) - ded) * rxXrunRateLower m f r
            else tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
              u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r))) := by
    have ht1 : Tendsto (fun n => interiorProb m f * ENNReal.ofReal ((T n - t0) / T n)
          * bayesAsymRisk m f (syncWeights c)) atTop
        (𝓝 (interiorProb m f * bayesAsymRisk m f (syncWeights c))) := by
      have hfrac : Tendsto (fun n => (T n - t0) / T n) atTop (𝓝 1) := by
        have hrew : ∀ n, (T n - t0) / T n = 1 - t0 / T n := fun n => by
          have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
          field_simp [hne]
        simp_rw [hrew]
        simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hT_tendsto)
      have h1 := ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp hfrac)
        (Or.inr (interiorProb_ne_top m f))
      rw [ENNReal.ofReal_one, mul_one] at h1
      exact ENNReal.Tendsto.mul_const h1 (Or.inr hbar_fin)
    have ht2 : Tendsto (fun n => interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if m.host r = m.sender then
            ENNReal.ofReal ((nBlk r n : ℝ) / T n)
              * (ENNReal.ofReal ((c.missed : ℝ) - ded)
                  * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                      rxSampleMissProb m f r (Real.exp m.clockTolerance
                        * (m.speakerLead r + (j : ℝ) / m.rate)))
          else
            ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
              * tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
                  (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
                  u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r)) atTop
        (𝓝 (interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          if m.host r = m.sender then ENNReal.ofReal ((c.missed : ℝ) - ded) * rxXrunRateLower m f r
          else tiltedRemoteLevelFloorDisc m f (tiltedWeights c (p.lam r))
            (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
            u C_cap C_lvl ℓ p.αBlind (p.wBlind r) M p.kBlind r))) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr (interiorProb_ne_top m f))
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.inv_ne_top.mpr hRne))
      refine tendsto_finsetSum Finset.univ fun r _ => ?_
      by_cases hrl : m.host r = m.sender
      · simp_rw [ite_eq_left hrl]
        have h1 := ENNReal.Tendsto.mul_const
          ((ENNReal.continuous_ofReal.tendsto _).comp (hlim_blk r))
          (Or.inr (cpl_rx_sum_fin m f ((c.missed : ℝ) - ded) r))
        have hlim_eq : ENNReal.ofReal (ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ))
            * (ENNReal.ofReal ((c.missed : ℝ) - ded)
                * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                    rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ)
                        / m.rate)))
            = ENNReal.ofReal ((c.missed : ℝ) - ded) * rxXrunRateLower m f r := by
          unfold rxXrunRateLower; dsimp only [ρ_lo]; ring
        rw [← hlim_eq]; exact h1.congr fun _ => rfl
      · simp_rw [ite_eq_right hrl]
        have h1 := ENNReal.Tendsto.mul_const
          ((ENNReal.continuous_ofReal.tendsto _).comp hlim_ratio)
          (Or.inr (cpl_tiltedRemote_fin m f (tiltedWeights c (p.lam r))
            (tiltedTarget c m.targetLatency (p.lam r)) (C_cap := C_cap) (α_b := p.αBlind)
            (w_b := p.wBlind r) (hwd0 r) c.discontinuities.coe_nonneg hC hℓ.le hu0 hu1
            M p.kBlind r))
        rw [ENNReal.ofReal_one, one_mul] at h1; exact h1.congr fun _ => rfl
    exact ht1.add ht2
  have hrate_lim : Tendsto (fun n => interiorProb m f * ENNReal.ofReal ((dualQuadPen c p.lam
        + Q_tilt + bridgeRateErr m c C_lvl u) * ((T n + t0 + Δ₀) / T n))) atTop
      (𝓝 (interiorProb m f
        * ENNReal.ofReal (dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u))) := by
    refine ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp ?_)
      (Or.inr (interiorProb_ne_top m f))
    have hrew : ∀ n, (T n + t0 + Δ₀) / T n = 1 + (t0 + Δ₀) / T n := fun n => by
      have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      field_simp [hne]; ring
    simp_rw [hrew]
    have h1 : Tendsto (fun n => (1 : ℝ) + (t0 + Δ₀) / T n) atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := t0 + Δ₀)).div_atTop hT_tendsto)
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
  have hpen_le : interiorProb m f
        * ENNReal.ofReal (dualQuadPen c p.lam + Q_tilt + bridgeRateErr m c C_lvl u)
      ≤ interiorProb m f * ENNReal.ofReal (dualQuadPen c p.lam + Q_tilt)
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
    rw [ENNReal.ofReal_add (add_nonneg (dualQuadPen_nonneg c p.lam) hQt_nn)
        (bridgeRateErr_nonneg m c hC), mul_add]
    exact add_le_add le_rfl
      ((mul_le_mul_left (interiorProb_le_one m f) _).trans_eq (one_mul _))
  calc interiorProb m f * bayesAsymRisk m f (syncWeights c)
          + interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _)
      = limsup lhs2 atTop := hlhs2_lim.limsup_eq.symm
    _ ≤ limsup (fun n => (∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main
            C_exc ded M_unpl_rate J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω)
            / ENNReal.ofReal (T n) ∂P)
          + interiorProb m f * ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt
              + bridgeRateErr m c C_lvl u) * ((T n + t0 + Δ₀) / T n))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
                * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))
          + (∫⁻ ω, rem2_pt n (D ω) ∂P)
          + (∫⁻ ω, eH n (D ω) ∂P)
          + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hlhs2_le)
          (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
          (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    _ ≤ (limsup (fun n => ∫⁻ ω, cplAccruedObs m f hR c u C_cap C_lvl ℓ M p S G K_sync K_main
            C_exc ded M_unpl_rate J₀ (J₁ n) (J n) (T n) (fun r => nBlk r n) (D ω)
            / ENNReal.ofReal (T n) ∂P) atTop)
          + (limsup (fun n => interiorProb m f * ENNReal.ofReal ((dualQuadPen c p.lam + Q_tilt
              + bridgeRateErr m c C_lvl u) * ((T n + t0 + Δ₀) / T n))) atTop)
          + (limsup (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else ENNReal.ofReal ((B_ceil r n : ℝ) / T n)
                * blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r)) atTop)
          + (limsup (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (if m.host r = m.sender then 0
              else (∫⁻ ω, ENNReal.ofReal (p.wBlind r)
                * blindSlackSG m f ℓ S G r (J n) (T n) t0 (D ω) ∂P) / ENNReal.ofReal (T n))) atTop)
          + (limsup (fun n => ∫⁻ ω, rem2_pt n (D ω) ∂P) atTop)
          + (limsup (fun n => ∫⁻ ω, eH n (D ω) ∂P) atTop)
          + (limsup (fun n => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop) :=
        (cpl_limsup_add_le _ _).trans (add_le_add ((cpl_limsup_add_le _ _).trans (add_le_add
          ((cpl_limsup_add_le _ _).trans (add_le_add ((cpl_limsup_add_le _ _).trans (add_le_add
            ((cpl_limsup_add_le _ _).trans (add_le_add (cpl_limsup_add_le _ _) le_rfl))
            le_rfl)) le_rfl)) le_rfl)) le_rfl)
    _ ≤ (σ.leastExpectedCost P world lookahead c
            + ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl))
          + (interiorProb m f * ENNReal.ofReal (dualQuadPen c p.lam + Q_tilt)
              + ENNReal.ofReal (bridgeRateErr m c C_lvl u))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
          + 0 + 0 + 0
          + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
        rw [hrate_lim.limsup_eq, hbb_lim.limsup_eq, hK5_lim.limsup_eq]
        exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hrf_obs
          hpen_le) le_rfl) hslack_lim) hrf_rem2) hrf_eH) le_rfl
    _ = _ := by rw [add_zero, add_zero, add_zero, ← h6_eq]; dsimp only [Q_tilt]; ac_rfl

/-- **Branch 2 per-parameter lower bound** (simultaneous gauge-coupled Bayes asymmetry +
cross-speaker `c.sync * varFin` coupling + disturbance + causal 1-RTT blind loss; works for BOTH
`Compared` and `CodedCompared`). -/
theorem coupled_branch2_param_lower_bound [Fintype H] [DecidableEq H]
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
      (coupledFiberMissWeight m f c u C_lvl))
    (hblind : CplBlindBound m f hR P D u p S G) :
    interiorProb m f * bayesAsymRisk m f (syncWeights c)
      + coupledBranch2ExtraForParam m f c u C_lvl p
      ≤ σ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
  set ded := coupledFiberMissWeight m f c u C_lvl p.lam
  set quadPen : ℝ≥0∞ :=
    ENNReal.ofReal (dualQuadPen c p.lam + (∑ r : Fin R, tiltQuadShift c (p.lam r)) / (R : ℝ))
  set blindPen : ℝ≥0∞ :=
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
  have hpen_ne : interiorProb m f * quadPen + blindPen ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (interiorProb_ne_top m f) ENNReal.ofReal_ne_top,
       ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
         (ENNReal.sum_ne_top.mpr fun r _ =>
           blindBudgetRate_ne_top m f hu0 hu1 hp.2.1 (hp.2.2.2.1 r) p.kBlind r)⟩
  have hraw : interiorProb m f * bayesAsymRisk m f (syncWeights c)
        + interiorProb m f * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            if m.host r = m.sender then
              ENNReal.ofReal ((c.missed : ℝ) - ded) * rxXrunRateLower m f r
            else tiltedRemoteLevelFloor m f (tiltedWeights c (p.lam r))
              (tiltedTarget c m.targetLatency (p.lam r)) (p.wDist r) (c.discontinuities : ℝ)
              u C_lvl p.αBlind (p.wBlind r) p.kBlind r)
      ≤ σ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
        + (interiorProb m f * quadPen + blindPen) :=
    cpl_remote_grid_limit m f c hR hu0 hu1 hC hpos hp.1 hp.2.2.1
      (wM_loc_eff := (c.missed : ℝ) - ded)
      (scale := interiorProb m f) (extra := interiorProb m f * bayesAsymRisk m f (syncWeights c))
      (rhs := σ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
        + (interiorProb m f * quadPen + blindPen))
      (fun {ℓ C_cap M} hℓ hCcap hM hℓ_rtt =>
        coupled_branch2_fixed_grid hD hB hex hR hu0 hu1 hC hCcap hℓ hM hℓ_rtt hpos hframes
          hSm hGm hNm hN0 hNok hp hblind)
  -- Establish `interiorProb * bayesAsymRisk ≤ RHS` using the admissible zero bundle `p₀`!
  have hstage1 : interiorProb m f * bayesAsymRisk m f (syncWeights c)
      ≤ σ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
    let p₀ : CoupledParam R := { lam := 0, wDist := 0, wBlind := 0, αBlind := 0, kBlind := 0 }
    have hded0_le : coupledFiberMissWeight m f c u C_lvl p₀.lam ≤ ded := by
      unfold ded coupledFiberMissWeight
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by
          have := (syncMissCoeff_pos u).le; positivity)) (Real.exp_pos _).le) m.rate_pos.le
      have hlam0 : p₀.lam = fun _ => 0 := rfl
      have hRb_nn : 0 ≤ 2 * maxHostRtt m f := by linarith [maxHostRtt_pos m f]
      have h1 : coupledVarCapAt m c u C_lvl (2 * maxHostRtt m f) p₀.lam
          ≤ coupledVarCapAt m c u C_lvl (2 * maxHostRtt m f) p.lam := by
        rw [hlam0, coupledVarCapAt_zero]
        exact coupledVarCapAt_nonneg m c hu1 hC hRb_nn p.lam
      have h2 : coupledShiftBudgetAt (2 * maxHostRtt m f) p₀.lam
          ≤ coupledShiftBudgetAt (2 * maxHostRtt m f) p.lam := by
        have h0 : coupledShiftBudgetAt (2 * maxHostRtt m f) (fun _ : Fin R => 0) = 0 := by
          unfold coupledShiftBudgetAt; simp
        rw [hlam0, h0]
        exact coupledShiftBudgetAt_nonneg hRb_nn p.lam
      linarith
    have hp₀ : p₀.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
        (coupledFiberMissWeight m f c u C_lvl) :=
      ⟨admissibleDual_zero c hpos, zero_lt_one, fun _ => le_rfl, fun _ => le_rfl,
        fun r => by
          have h0 := hp.2.2.2.2.1 r; have h1 := hp.2.2.1 r; have h2 := hp.2.2.2.1 r
          dsimp only [p₀, Pi.zero_apply]; linarith,
        hded0_le.trans hp.2.2.2.2.2⟩
    have hgl0 := cpl_remote_grid_limit m f c hR hu0 hu1 hC hpos hp₀.1 hp₀.2.2.1
      (wM_loc_eff := (c.missed : ℝ) - coupledFiberMissWeight m f c u C_lvl p₀.lam)
      (scale := interiorProb m f) (extra := interiorProb m f * bayesAsymRisk m f (syncWeights c))
      (rhs := σ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u))
      (fun {ℓ C_cap M} hℓ hCcap hM hℓ_rtt => by
        have hq0 : dualQuadPen c p₀.lam
            + (∑ r : Fin R, tiltQuadShift c (p₀.lam r)) / (R : ℝ) = 0 := by
          have hlam0' : p₀.lam = fun _ => 0 := rfl
          rw [hlam0', dualQuadPen_zero]
          simp only [tiltQuadShift_zero, Finset.sum_const_zero, zero_div, add_zero]
        have hb0 : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            blindBudgetRate m f u p₀.αBlind (p₀.wBlind r) p₀.kBlind r = 0 := by
          simp [p₀, blindBudgetRate_zero_weight]
        have hfg := coupled_branch2_fixed_grid hD hB hex hR hu0 hu1 hC hCcap hℓ hM hℓ_rtt hpos
          hframes hSm hGm hNm hN0 hNok hp₀ (cplBlindBound_of_zero m f hR P D u rfl S G)
        rwa [hq0, ENNReal.ofReal_zero, mul_zero, hb0, add_zero, add_zero] at hfg)
    exact le_self_add.trans hgl0
  unfold coupledBranch2ExtraForParam; dsimp only
  exact cpl_add_tsub_le hstage1 hraw hpen_ne

/-- **Coded-transport Branch 2 per-parameter lower bound** (`p.wBlind = 0`, exact match with
`coupledCodedBranch2Floor`). -/
theorem coupled_coded_branch2_param_lower_bound [Fintype H] [DecidableEq H]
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
    {p : CoupledParam R} (hwb0 : p.wBlind = 0)
    (hp : p.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
      (coupledFiberMissWeight m f c u C_lvl)) :
    interiorProb m f * (bayesAsymRisk m f (syncWeights c)
        + coupledStage23ForParam m f c
            ((c.missed : ℝ) - coupledFiberMissWeight m f c u C_lvl p.lam) u C_lvl p)
      ≤ σ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
  have hblind : CplBlindBound m f hR P D u p S G := cplBlindBound_of_zero m f hR P D u hwb0 S G
  have hb2 := coupled_branch2_param_lower_bound hD hB hex hR hu0 hu1 hC hpos hframes
    hSm hGm hNm hN0 hNok hp hblind
  have hbp0 : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, blindBudgetRate m f u p.αBlind (p.wBlind r) p.kBlind r
      = 0 := by
    have hr0 : ∀ r : Fin R, p.wBlind r = 0 := fun r => by rw [hwb0]; rfl
    simp [hr0, blindBudgetRate_zero_weight]
  have heq : interiorProb m f * coupledStage23ForParam m f c
        ((c.missed : ℝ) - coupledFiberMissWeight m f c u C_lvl p.lam) u C_lvl p
      = coupledBranch2ExtraForParam m f c u C_lvl p := by
    unfold coupledStage23ForParam coupledBranch2ExtraForParam
    dsimp only
    rw [hbp0, add_zero, add_zero, ENNReal.mul_sub (fun _ _ => interiorProb_ne_top m f)]
  rw [mul_add, heq]
  exact hb2

/-! ### 6F. Headline End-to-End Coupled Lower Bounds & Direct-Comparison Corollaries -/

private theorem cpl_add_iSup_le {α : Type*} {P : α → Prop} {a b : ℝ≥0∞} {f : α → ℝ≥0∞}
    (ha : a ≤ b) (hf : ∀ x, P x → a + f x ≤ b) :
    a + (⨆ (x : α) (_ : P x), f x) ≤ b := by
  by_cases ha_top : a = ⊤
  · subst ha_top; rw [top_add]; exact ha
  · have hsup : (⨆ (x : α) (_ : P x), f x) ≤ b - a :=
      iSup₂_le fun x hx =>
        (ENNReal.add_le_add_iff_left ha_top).mp
          ((hf x hx).trans_eq (add_tsub_cancel_of_le ha).symm)
    exact (add_le_add le_rfl hsup).trans_eq (add_tsub_cancel_of_le ha)

private theorem cpl_mul_add_iSup_le {α : Type*} {P : α → Prop} {c a b : ℝ≥0∞} {f : α → ℝ≥0∞}
    (ha : c * a ≤ b) (hf : ∀ x, P x → c * (a + f x) ≤ b) :
    c * (a + (⨆ (x : α) (_ : P x), f x)) ≤ b := by
  rw [mul_add]
  have hmul : c * (⨆ (x : α) (_ : P x), f x) = ⨆ (x : α) (_ : P x), c * f x := by
    simp only [ENNReal.mul_iSup]
  rw [hmul]
  exact cpl_add_iSup_le ha fun x hx => by rw [← mul_add]; exact hf x hx

/-- **Branch 1 headline lower bound for `Compared`:** combines Stage-1 peer-graph Bayes
asymmetry (`syncWeights c`) with Stage-2/3 remote level/disturbance + causal 1-RTT blind
loss + local receiver xruns, dominating `endToEndLowerFloor` identically at every finite
`m.rate`. -/
theorem Compared.coupled_branch1_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM : 0 ≤ effMissedWeightE2E m f c C_lvl u) :
    coupledBranch1Floor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  obtain ⟨D, hD, hB⟩ := hW
  obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_budget_of_compared hτ hex
  have hN0P : P (D ⁻¹' N) = 0 := hN0 Ω P D hD
  have hNok' : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, τ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h' : H, |d.offset h'| ≤ f.offsetRange) :=
    fun d hd hs hnot =>
      let ⟨h1, h2, _, h4, h5⟩ := hNok d hd hs hnot
      ⟨h1, h2, h4, h5⟩
  have hloc0 : 0 ≤ localMissedWeightE2E m f c u :=
    hwM.trans (effMissedWeightE2E_le_local m f c hC hu1)
  let p₀ : CoupledParam R :=
    { lam := 0, wDist := 0, wBlind := 0, αBlind := 0, kBlind := 0 }
  have hp₀ : p₀.Admissible c (effMissedWeightE2E m f c C_lvl u)
      (localMissedWeightE2E m f c u) (fun _ => 0) :=
    ⟨admissibleDual_zero c hpos, zero_lt_one, fun _ => le_rfl, fun _ => le_rfl,
      fun _ => by dsimp only [p₀, Pi.zero_apply]; linarith,
      by dsimp only [p₀]; linarith⟩
  have hstage1 : interiorProb m f * bayesAsymRisk m f (syncWeights c)
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
    le_self_add.trans (coupled_branch1_param_lower_bound hD hB hex hR hτ hu0 hu1 hC hpos
      hSm hGm hNm hN0P hNok' rfl hp₀ (cplBlindBound_of_zero m f hR P D u rfl S G))
  unfold coupledBranch1Floor
  exact cpl_add_iSup_le hstage1 fun p ⟨hlam0, hp⟩ =>
    coupled_branch1_param_lower_bound hD hB hex hR hτ hu0 hu1 hC hpos
      hSm hGm hNm hN0P hNok' hlam0 hp
      (cplBlindBound_of_compared hD hex hR hτ hSm hGm hNm hN0P hNok hu0 hu1 hp.2.1 hp.2.2.2.1)

/-- **Branch 2 headline lower bound for `Compared`:** simultaneous gauge-fiber peer-graph
Bayes asymmetry + cross-speaker `c.sync * varFin` Fenchel coupling + disturbance + causal
1-RTT blind loss + local receiver xruns, with zero double-counting. -/
theorem Compared.coupled_branch2_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hfib0 : coupledFiberMissWeight m f c u C_lvl (fun _ => 0)
      ≤ effMissedWeight m c C_lvl u) :
    coupledBranch2Floor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
  obtain ⟨D, hD, hB⟩ := hW
  obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_budget_of_compared hτ hex
  have hN0P : P (D ⁻¹' N) = 0 := hN0 Ω P D hD
  have hNok' : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, τ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h' : H, |d.offset h'| ≤ f.offsetRange) :=
    fun d hd hs hnot =>
      let ⟨h1, h2, _, h4, h5⟩ := hNok d hd hs hnot
      ⟨h1, h2, h4, h5⟩
  have heff_le : effMissedWeight m c C_lvl u ≤ (c.missed : ℝ) := by
    unfold effMissedWeight
    have hbr : 0 ≤ (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
        * C_lvl / m.rate :=
      div_nonneg (mul_nonneg (add_nonneg (bridgeMissCoeff_nonneg _ hu1) (Real.exp_pos _).le) hC)
        m.rate_pos.le
    linarith
  let p₀ : CoupledParam R :=
    { lam := fun _ => 0, wDist := 0, wBlind := 0, αBlind := 0, kBlind := 0 }
  have hp₀ : p₀.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
      (coupledFiberMissWeight m f c u C_lvl) :=
    ⟨admissibleDual_zero c hpos, zero_lt_one, fun _ => le_rfl, fun _ => le_rfl,
      fun _ => by dsimp only [p₀, Pi.zero_apply]; linarith [hfib0],
      by dsimp only [p₀]; exact hfib0.trans heff_le⟩
  have hstage1 : interiorProb m f * bayesAsymRisk m f (syncWeights c)
      ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) :=
    le_self_add.trans (coupled_branch2_param_lower_bound hD hB hex hR hu0 hu1 hC hpos
      hτ.carriesFrames hSm hGm hNm hN0P hNok' hp₀
      (cplBlindBound_of_zero m f hR P D u rfl S G))
  unfold coupledBranch2Floor
  exact cpl_add_iSup_le hstage1 fun p hp =>
    coupled_branch2_param_lower_bound hD hB hex hR hu0 hu1 hC hpos
      hτ.carriesFrames hSm hGm hNm hN0P hNok' hp
      (cplBlindBound_of_compared hD hex hR hτ hSm hGm hNm hN0P hNok hu0 hu1 hp.2.1 hp.2.2.2.1)

/-- **Branch 3 headline lower bound for `Compared`:** full-space cross-speaker
`c.sync * varFin` Fenchel coupling + disturbance + causal 1-RTT blind loss + local receiver
xruns, with zero `interiorProb` attenuation. -/
theorem Compared.coupled_branch3_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) :
    coupledBranch3Floor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
  obtain ⟨D, hD, hB⟩ := hW
  obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_budget_of_compared hτ hex
  have hN0P : P (D ⁻¹' N) = 0 := hN0 Ω P D hD
  have hNok' : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, τ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h' : H, |d.offset h'| ≤ f.offsetRange) :=
    fun d hd hs hnot =>
      let ⟨h1, h2, _, h4, h5⟩ := hNok d hd hs hnot
      ⟨h1, h2, h4, h5⟩
  unfold coupledBranch3Floor coupledLevelAndRxFloor coupledFloorWithDeduct
  exact iSup₂_le fun p hp =>
    coupled_branch3_param_lower_bound hD hB hex hR hu0 hu1 hC hpos
      hτ.carriesFrames hSm hGm hNm hN0P hNok' hp
      (cplBlindBound_of_compared hD hex hR hτ hSm hGm hNm hN0P hNok hu0 hu1 hp.2.1 hp.2.2.2.1)

/-- **Headline coupled end-to-end lower bound for `Compared`:** combines all four
zero-double-counting branches (`coupledBranch1Floor`, `coupledBranch2Floor`,
`coupledBranch3Floor`, and `lossCapacityFloor`) with no extra assumptions beyond
`0 ≤ effMissedWeightE2E m f c C_lvl u`. -/
theorem Compared.coupled_end_to_end_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM : 0 ≤ effMissedWeightE2E m f c C_lvl u) :
    coupledEndToEndFloor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  have hbr_mono : ENNReal.ofReal (bridgeRateErr m c C_lvl u)
      ≤ ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
    ENNReal.ofReal_le_ofReal (bridgeRateErr_mono_cap m c hu1 (e2eLevelCap_ge m f c C_lvl))
  have hb1 : coupledBranch1Floor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
    hτ.coupled_branch1_lower_bound hW hex hR hu0 hu1 hC hpos hwM
  have hstage1 : interiorProb m f * bayesAsymRisk m f (syncWeights c)
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
    le_self_add.trans hb1
  have hb2 : coupledBranch2Floor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
    obtain ⟨D, hD, hB⟩ := hW
    obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_budget_of_compared hτ hex
    have hN0P : P (D ⁻¹' N) = 0 := hN0 Ω P D hD
    have hNok' : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
        (∀ r' k, τ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
          ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u
          ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
          ∧ (∀ h' : H, |d.offset h'| ≤ f.offsetRange) :=
      fun d hd hs hnot =>
        let ⟨h1, h2, _, h4, h5⟩ := hNok d hd hs hnot
        ⟨h1, h2, h4, h5⟩
    unfold coupledBranch2Floor
    exact cpl_add_iSup_le hstage1 fun p hp =>
      (coupled_branch2_param_lower_bound hD hB hex hR hu0 hu1 hC hpos
        hτ.carriesFrames hSm hGm hNm hN0P hNok' hp
        (cplBlindBound_of_compared hD hex hR hτ hSm hGm hNm hN0P hNok hu0 hu1 hp.2.1
          hp.2.2.2.1)).trans
        (add_le_add le_rfl hbr_mono)
  have hb3 : coupledBranch3Floor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
    (hτ.coupled_branch3_lower_bound hW hex hR hu0 hu1 hC hpos).trans (add_le_add le_rfl hbr_mono)
  have hb4 : lossCapacityFloor m f c u
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
    (hτ.loss_capacity_lower_bound hW hex hR hu0 hu1).trans le_self_add
  unfold coupledEndToEndFloor
  exact max_le (max_le hb1 hb2) (max_le hb3 hb4)

/-- **Combined coupled end-to-end lower bound for `Compared`:** drop-in upgrade of
`Compared.end_to_end_combined_lower_bound` simultaneously dominating `coupledEndToEndFloor`,
the standalone full-weight peer-graph Bayes asymmetry floor, and the receiver-xrun floor. -/
theorem Compared.coupled_end_to_end_combined_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM : 0 ≤ effMissedWeightE2E m f c C_lvl u)
    (hmissed_asym : 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    max (coupledEndToEndFloor m f c u C_lvl)
        (max (interiorProb m f * bayesAsymRisk m f c) (rxXrunFloor m f c))
      ≤ τ.expectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  refine max_le ((hτ.coupled_end_to_end_lower_bound hW hex hR hu0 hu1 hC hpos hwM).trans
    (add_le_add τ.leastExpectedCost_le_expectedCost le_rfl)) (max_le ?_ ?_)
  · exact (hτ.asymmetry_lower_bound hW hex hR hu0 hu1 hmissed_asym).trans le_self_add
  · exact ((rxXrunFloor_le_leastExpectedCost hW τ lookahead c).trans
      τ.leastExpectedCost_le_expectedCost).trans le_self_add

/-- **Branch 2 headline lower bound for `CodedCompared`** (`wBlind = 0`, budget-free):
simultaneous gauge-fiber peer-graph Bayes asymmetry + cross-speaker `c.sync * varFin`
Fenchel coupling + disturbance + local receiver xruns, with zero double-counting. -/
theorem CodedCompared.coupled_branch2_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hfib0 : coupledFiberMissWeight m f c u C_lvl (fun _ => 0)
      ≤ effMissedWeight m c C_lvl u) :
    coupledCodedBranch2Floor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
  obtain ⟨D, hD, hB⟩ := hW
  set σ := τ.toUncoded lookahead
  rw [← τ.toUncoded_leastExpectedCost_eq P world lookahead c]
  have hframes := τ.toUncoded_carriesFramesOn lookahead hτ.carriesFrames
  obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_of_coded hτ hex
  have hN0P : P (D ⁻¹' N) = 0 := hN0 Ω P D hD
  have heff_le : effMissedWeight m c C_lvl u ≤ (c.missed : ℝ) := by
    unfold effMissedWeight
    have hbr : 0 ≤ (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
        * C_lvl / m.rate :=
      div_nonneg (mul_nonneg (add_nonneg (bridgeMissCoeff_nonneg _ hu1) (Real.exp_pos _).le) hC)
        m.rate_pos.le
    linarith
  let p₀ : CoupledParam R :=
    { lam := fun _ => 0, wDist := 0, wBlind := 0, αBlind := 0, kBlind := 0 }
  have hp₀ : p₀.Admissible c (effMissedWeight m c C_lvl u) (c.missed : ℝ)
      (coupledFiberMissWeight m f c u C_lvl) :=
    ⟨admissibleDual_zero c hpos, zero_lt_one, fun _ => le_rfl, fun _ => le_rfl,
      fun _ => by dsimp only [p₀, Pi.zero_apply]; linarith [hfib0],
      by dsimp only [p₀]; exact hfib0.trans heff_le⟩
  have hstage1 : interiorProb m f * bayesAsymRisk m f (syncWeights c)
      ≤ σ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) :=
    (mul_le_mul_right le_self_add (interiorProb m f)).trans
      (coupled_coded_branch2_param_lower_bound hD hB hex hR hu0 hu1 hC hpos
        hframes hSm hGm hNm hN0P hNok rfl hp₀)
  unfold coupledCodedBranch2Floor
  exact cpl_mul_add_iSup_le hstage1 fun p ⟨hwb0, hp⟩ =>
    coupled_coded_branch2_param_lower_bound hD hB hex hR hu0 hu1 hC hpos
      hframes hSm hGm hNm hN0P hNok hwb0 hp

/-- **Branch 3 headline lower bound for `CodedCompared`** (`wBlind = 0`, budget-free):
full-space cross-speaker `c.sync * varFin` Fenchel coupling + disturbance + local receiver
xruns, with zero `interiorProb` attenuation. -/
theorem CodedCompared.coupled_branch3_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) :
    coupledCodedBranch3Floor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
  obtain ⟨D, hD, hB⟩ := hW
  set σ := τ.toUncoded lookahead
  rw [← τ.toUncoded_leastExpectedCost_eq P world lookahead c]
  have hframes := τ.toUncoded_carriesFramesOn lookahead hτ.carriesFrames
  obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_of_coded hτ hex
  have hN0P : P (D ⁻¹' N) = 0 := hN0 Ω P D hD
  unfold coupledCodedBranch3Floor
  exact iSup₂_le fun p ⟨hwb0, hp⟩ =>
    coupled_branch3_param_lower_bound hD hB hex hR hu0 hu1 hC hpos
      hframes hSm hGm hNm hN0P hNok hp (cplBlindBound_of_zero m f hR P D u hwb0 S G)

/-- **Headline coupled end-to-end lower bound for `CodedCompared`:** exact drop-in upgrade of
`CodedCompared.end_to_end_lower_bound` with identical hypotheses, combining
`endToEndLowerFloor` with the budget-free (`wBlind = 0`) coupled Branch 2 and Branch 3
cross-speaker Fenchel floors. -/
theorem CodedCompared.coupled_end_to_end_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u) :
    coupledCodedEndToEndFloor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  have hbr_mono : ENNReal.ofReal (bridgeRateErr m c C_lvl u)
      ≤ ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
    ENNReal.ofReal_le_ofReal (bridgeRateErr_mono_cap m c hu1 (e2eLevelCap_ge m f c C_lvl))
  have he2e : endToEndLowerFloor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
    hτ.end_to_end_lower_bound hW hex hR hu0 hu1 hC hpos hwM_pos
  have hstage1 : interiorProb m f * bayesAsymRisk m f (syncWeights c)
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
    le_self_add.trans he2e
  have hb2 : coupledCodedBranch2Floor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
    obtain ⟨D, hD, hB⟩ := hW
    set σ := τ.toUncoded lookahead
    have hcost_eq := τ.toUncoded_leastExpectedCost_eq P world lookahead c
    have hframes := τ.toUncoded_carriesFramesOn lookahead hτ.carriesFrames
    obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_of_coded hτ hex
    have hN0P : P (D ⁻¹' N) = 0 := hN0 Ω P D hD
    unfold coupledCodedBranch2Floor
    exact cpl_mul_add_iSup_le hstage1 fun p ⟨hwb0, hp⟩ => by
      rw [← hcost_eq]
      exact (coupled_coded_branch2_param_lower_bound hD hB hex hR hu0 hu1 hC hpos
        hframes hSm hGm hNm hN0P hNok hwb0 hp).trans (add_le_add le_rfl hbr_mono)
  have hb3 : coupledCodedBranch3Floor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) :=
    (hτ.coupled_branch3_lower_bound hW hex hR hu0 hu1 hC hpos).trans (add_le_add le_rfl hbr_mono)
  unfold coupledCodedEndToEndFloor
  exact max_le he2e (max_le hb2 hb3)

/-- **Combined coupled end-to-end lower bound for `CodedCompared`:** exact drop-in
replacement for `CodedCompared.end_to_end_combined_lower_bound` with identical hypotheses,
simultaneously dominating `coupledCodedEndToEndFloor`, the standalone full-weight
peer-graph Bayes asymmetry floor, and the receiver-xrun floor. -/
theorem CodedCompared.coupled_end_to_end_combined_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u)
    (hmissed_asym : 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    max (coupledCodedEndToEndFloor m f c u C_lvl)
        (max (interiorProb m f * bayesAsymRisk m f c) (rxXrunFloor m f c))
      ≤ τ.expectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  refine max_le ((hτ.coupled_end_to_end_lower_bound hW hex hR hu0 hu1 hC hpos hwM_pos).trans
    (add_le_add τ.leastExpectedCost_le_expectedCost le_rfl)) (max_le ?_ ?_)
  · exact (hτ.asymmetry_lower_bound hW hex hR hu0 hu1 hmissed_asym).trans le_self_add
  · exact ((hτ.rxXrunFloor_le_leastExpectedCost hW).trans
      τ.leastExpectedCost_le_expectedCost).trans le_self_add

/-! ### Direct-Comparison Combined Floors and `OptimalWithin` Corollaries -/

/-- Direct-comparison coupled combined end-to-end floor for uncoded `Compared` solutions
(subtracting the `O(1 / m.rate)` bridge discretization error). -/
def coupledE2ECombinedFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  max (coupledEndToEndFloor m f c u C_lvl)
      (max (interiorProb m f * bayesAsymRisk m f c) (rxXrunFloor m f c))
    - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)

/-- Direct-comparison coupled combined end-to-end floor for `CodedCompared` solutions
(subtracting the `O(1 / m.rate)` bridge discretization error). -/
def coupledCodedE2ECombinedFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  max (coupledCodedEndToEndFloor m f c u C_lvl)
      (max (interiorProb m f * bayesAsymRisk m f c) (rxXrunFloor m f c))
    - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)

/-- `coupledCodedE2ECombinedFloor` monotonically dominates the decoupled combined
end-to-end floor at every parameter point. -/
theorem decoupledE2ECombined_le_coupledCodedE2ECombinedFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) :
    max (endToEndLowerFloor m f c u C_lvl)
        (max (interiorProb m f * bayesAsymRisk m f c) (rxXrunFloor m f c))
      - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ coupledCodedE2ECombinedFloor m f c u C_lvl := by
  unfold coupledCodedE2ECombinedFloor
  exact tsub_le_tsub_right
    (max_le_max_right _ (endToEndLowerFloor_le_coupledCodedEndToEndFloor m f c u C_lvl)) _

/-- `coupledE2ECombinedFloor` monotonically dominates `coupledCodedE2ECombinedFloor`. -/
theorem coupledCodedE2ECombinedFloor_le_coupledE2ECombinedFloor [Fintype H] [DecidableEq H]
    (m : Told H R) (f : Member m) (c : Weights) {u C_lvl : ℝ}
    (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM : 0 ≤ effMissedWeightE2E m f c C_lvl u) :
    coupledCodedE2ECombinedFloor m f c u C_lvl ≤ coupledE2ECombinedFloor m f c u C_lvl := by
  unfold coupledCodedE2ECombinedFloor coupledE2ECombinedFloor
  exact tsub_le_tsub_right
    (max_le_max_right _
      (coupledCodedEndToEndFloor_le_coupledEndToEndFloor m f c hu1 hC hpos hwM)) _

/-- Every uncoded `Compared` solution pays at least `coupledE2ECombinedFloor m f c u C_lvl`. -/
theorem coupledE2ECombinedFloor_le_expectedCost [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ}
    {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM : 0 ≤ effMissedWeightE2E m f c C_lvl u)
    (hmissed_asym : 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    coupledE2ECombinedFloor m f c u C_lvl ≤ τ.expectedCost P world lookahead c := by
  unfold coupledE2ECombinedFloor
  exact tsub_le_iff_right.mpr
    (hτ.coupled_end_to_end_combined_lower_bound hW hex hR hu0 hu1 hC hpos hwM hmissed_asym)

/-- Every `CodedCompared` solution pays at least `coupledCodedE2ECombinedFloor m f c u C_lvl`. -/
theorem coupledCodedE2ECombinedFloor_le_coded_expectedCost [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ}
    {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u)
    (hmissed_asym : 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    coupledCodedE2ECombinedFloor m f c u C_lvl ≤ τ.expectedCost P world lookahead c := by
  unfold coupledCodedE2ECombinedFloor
  exact tsub_le_iff_right.mpr
    (hτ.coupled_end_to_end_combined_lower_bound hW hex hR hu0 hu1 hC hpos hwM_pos hmissed_asym)

/-- **Coupled `OptimalWithin` packaging for uncoded `Compared` solutions:** pairs an upper
bound `U` with `coupledE2ECombinedFloor` to obtain `OptimalWithin` with margin
`fun f => if P_ok f then U f - coupledE2ECombinedFloor m f c u (C_lvl f) else ⊤`. -/
theorem optimalWithin_of_upper_coupled_e2e [Fintype H] [DecidableEq H]
    {m : Told H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {Msg : Type} {σ : Solution H R Msg}
    (U : Member m → ℝ≥0∞) (C_lvl : Member m → ℝ)
    (P_ok : Member m → Prop) [DecidablePred P_ok]
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hC : ∀ f, P_ok f → 0 ≤ C_lvl f)
    (hwM : ∀ f, P_ok f → 0 ≤ effMissedWeightE2E m f c (C_lvl f) u)
    (hmissed_asym : ∀ f, P_ok f → 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance))
    (hσ_ok : ∀ f, P_ok f → Compared m f lookahead c u Msg σ)
    (hupper : ∀ f, P_ok f → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (world : Ω → World H R), Holds m f P world →
      σ.expectedCost P world lookahead c ≤ U f) :
    OptimalWithin m (fun f => Compared m f lookahead c u) lookahead c
      (fun f => if P_ok f then U f - coupledE2ECombinedFloor m f c u (C_lvl f) else ⊤) σ := by
  refine ⟨?_, ?_⟩
  · intro f hfin
    by_cases hp : P_ok f
    · exact hσ_ok f hp
    · exfalso; exact hfin (by dsimp only; rw [ite_eq_right hp])
  · intro f Ω _ P world hW Msg' τ hτ
    by_cases hp : P_ok f
    · dsimp only; rw [ite_eq_left hp]
      calc σ.expectedCost P world lookahead c
          ≤ U f := hupper f hp Ω P world hW
        _ ≤ coupledE2ECombinedFloor m f c u (C_lvl f)
              + (U f - coupledE2ECombinedFloor m f c u (C_lvl f)) := le_add_tsub
        _ ≤ τ.expectedCost P world lookahead c
              + (U f - coupledE2ECombinedFloor m f c u (C_lvl f)) :=
            add_le_add
              (coupledE2ECombinedFloor_le_expectedCost hτ hW hex hR hu0 hu1 (hC f hp) hpos
                (hwM f hp) (hmissed_asym f hp))
              le_rfl
    · dsimp only; rw [ite_eq_right hp, add_top]; exact le_top

/-- **Coupled `CodedOptimalWithin` packaging for `CodedCompared` solutions:** pairs an upper
bound `U` with `coupledCodedE2ECombinedFloor` to obtain `CodedOptimalWithin` with margin
`fun f => if P_ok f then U f - coupledCodedE2ECombinedFloor m f c u (C_lvl f) else ⊤`. -/
theorem codedOptimalWithin_of_upper_coupled_e2e [Fintype H] [DecidableEq H]
    {m : Told H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {Msg : Type} {σ : CodedSolution H R Msg}
    (U : Member m → ℝ≥0∞) (C_lvl : Member m → ℝ)
    (P_ok : Member m → Prop) [DecidablePred P_ok]
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hC : ∀ f, P_ok f → 0 ≤ C_lvl f)
    (hwM_pos : ∀ f, P_ok f → 0 < effMissedWeightE2E m f c (C_lvl f) u)
    (hmissed_asym : ∀ f, P_ok f → 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance))
    (hσ_ok : ∀ f, P_ok f → CodedCompared m f lookahead c u Msg σ)
    (hupper : ∀ f, P_ok f → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (world : Ω → World H R), Holds m f P world →
      σ.expectedCost P world lookahead c ≤ U f) :
    CodedOptimalWithin m (fun f => CodedCompared m f lookahead c u) lookahead c
      (fun f => if P_ok f then U f - coupledCodedE2ECombinedFloor m f c u (C_lvl f) else ⊤)
      σ := by
  refine ⟨?_, ?_⟩
  · intro f hfin
    by_cases hp : P_ok f
    · exact hσ_ok f hp
    · exfalso; exact hfin (by dsimp only; rw [ite_eq_right hp])
  · intro f Ω _ P world hW Msg' τ hτ
    by_cases hp : P_ok f
    · dsimp only; rw [ite_eq_left hp]
      calc σ.expectedCost P world lookahead c
          ≤ U f := hupper f hp Ω P world hW
        _ ≤ coupledCodedE2ECombinedFloor m f c u (C_lvl f)
              + (U f - coupledCodedE2ECombinedFloor m f c u (C_lvl f)) := le_add_tsub
        _ ≤ τ.expectedCost P world lookahead c
              + (U f - coupledCodedE2ECombinedFloor m f c u (C_lvl f)) :=
            add_le_add
              (coupledCodedE2ECombinedFloor_le_coded_expectedCost hτ hW hex hR hu0 hu1
                (hC f hp) hpos (hwM_pos f hp) (hmissed_asym f hp))
              le_rfl
    · dsimp only; rw [ite_eq_right hp, add_top]; exact le_top

/-- **Direct comparison of a coded solution against every uncoded `Compared` solution:**
leverages the stronger uncoded `coupledE2ECombinedFloor` (including causal 1-RTT blind loss
and `lossCapacityFloor`) to bound `σ.expectedCost` against every uncoded `τ : Compared`. -/
theorem codedSolution_vs_uncoded_of_upper_coupled_e2e [Fintype H] [DecidableEq H]
    {m : Told H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {Msg : Type} {σ : CodedSolution H R Msg}
    (U : Member m → ℝ≥0∞) (C_lvl : Member m → ℝ)
    (P_ok : Member m → Prop) [DecidablePred P_ok]
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hC : ∀ f, P_ok f → 0 ≤ C_lvl f)
    (hwM : ∀ f, P_ok f → 0 ≤ effMissedWeightE2E m f c (C_lvl f) u)
    (hmissed_asym : ∀ f, P_ok f → 12 * (R : ℝ) * maxAsymFrameCost m f c
      ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance))
    (hupper : ∀ f, P_ok f → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (world : Ω → World H R), Holds m f P world →
      σ.expectedCost P world lookahead c ≤ U f) :
    ∀ (f : Member m) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (world : Ω → World H R),
      Holds m f P world → ∀ (Msg' : Type) (τ : Solution H R Msg'),
        Compared m f lookahead c u Msg' τ →
          σ.expectedCost P world lookahead c
            ≤ τ.expectedCost P world lookahead c
              + (if P_ok f then U f - coupledE2ECombinedFloor m f c u (C_lvl f) else ⊤) := by
  intro f Ω _ P world hW Msg' τ hτ
  by_cases hp : P_ok f
  · rw [ite_eq_left hp]
    calc σ.expectedCost P world lookahead c
        ≤ U f := hupper f hp Ω P world hW
      _ ≤ coupledE2ECombinedFloor m f c u (C_lvl f)
            + (U f - coupledE2ECombinedFloor m f c u (C_lvl f)) := le_add_tsub
      _ ≤ τ.expectedCost P world lookahead c
            + (U f - coupledE2ECombinedFloor m f c u (C_lvl f)) :=
          add_le_add
            (coupledE2ECombinedFloor_le_expectedCost hτ hW hex hR hu0 hu1 (hC f hp) hpos
              (hwM f hp) (hmissed_asym f hp))
            le_rfl
  · rw [ite_eq_right hp, add_top]; exact le_top

end Unisono.Spec.StreamingWorld
