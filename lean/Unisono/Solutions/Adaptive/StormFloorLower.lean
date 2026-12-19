/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingLevelLower
public import Unisono.Spec.Models.StreamingCodedLower
public import Unisono.Solutions.Adaptive.FloorEval
public import Unisono.Solutions.Regimes

/-!
# Causal Medium-Storm Level Lower Bounds in `StreamingWorld`

Extends the causal stall-vs-latency lower-bound framework of `StreamingLevelLower` and
`StreamingCodedLower` to include host-shared medium storms (`Draw.mediumStorm m.sender` with
`stormCoupling m.sender (m.host r) ≥ 1`).

* **Section 1 — Unconditional medium-storm splicing (`Draw.spliceMediumStorm`):**
  Splicing `d.mediumStorm m.sender` at any `θ ≥ 0` preserves the exact prior law
  (`Prior.map_spliceMediumStorm`), preserves regularity and shapedness, leaves all clocks, devices,
  and pre-`θ` arrivals unchanged (with **zero** host/link-idle conditioning), and therefore leaves
  every causal solution's pre-`θ` playback identically invariant
  (`plays_eq_of_spliceMediumStorm`, `plays_eq_before_outSampleFromM_spliceMediumStorm`).
* **Section 2 — Quiet windows from medium-storm jumps (`quiet_of_mediumStorm`) and heavy-jump
  disjoint firing windows:**
  Whenever `f.stormCoupling m.sender (m.host r) ≥ 1`, any jump `X > 0` of `d.mediumStorm m.sender`
  in `(θ, θ + ℓ]` creates a causal quiet window of duration `X` starting at `θ + fwdDelay` with no
  idle-backlog conditioning. Filtering firing cells to heavy jumps `D₀ < cellInc` yields disjoint
  windows whose truncation rate drops from `λ` to `λ * μ(Ioi D₀)`.
* **Section 3 — Heavy-jump disjoint storm windows and per-cell spliced expectation bound:**
  `pauseLaw_Iic_ge_exp`, `lintegral_pauseLaw_Ioi_ge_one_above`, `surv_stormJumpOffset`,
  `disjoint_stormWindows`, `sum_stormWindowCostSG_le`, `stormRateCurveFixed`, `stormFloorVal`,
  `stormFloorVal_le_cap`, and `lintegral_stormCap_cell_ge`. Long-run packing and certified
  `clusteredWifi` storm floors live in `StormFloorTheorem.lean`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Regimes
open GenerativeWorld (Orientation refOrientation backlog backlogM handledAt Tame pauseLaw)

/-! ## Section 1 — Unconditional Medium-Storm Splicing -/

section MediumStormSplice

variable {H : Type} {R : ℕ}

/-- Splice host `h₀`'s medium-storm path from `θ` onward using an independent draw `d₂`. -/
def spliceMediumStorm [DecidableEq H] (h₀ : H) (θ : Time) (d₁ d₂ : Draw H R) : Draw H R :=
  { d₁ with mediumStorm := fun h =>
      if h = h₀ then splicePath θ (d₁.mediumStorm h) (d₂.mediumStorm h) else d₁.mediumStorm h }

/-- Regularity is preserved unchanged by `spliceMediumStorm`. -/
theorem regular_spliceMediumStorm [DecidableEq H] {m : Told H R} {f : Member m}
    {d₁ d₂ : Draw H R} (h₁ : d₁.Regular f) (h₀ : H) (θ : Time) :
    (spliceMediumStorm h₀ θ d₁ d₂).Regular f where
  split_mem := h₁.split_mem
  logRate_mem := h₁.logRate_mem
  wander_continuous := h₁.wander_continuous
  deviceLogRate_mem := h₁.deviceLogRate_mem
  deviceWander_continuous := h₁.deviceWander_continuous
  deviceJitter_nonneg := h₁.deviceJitter_nonneg
  txJitter_nonneg := h₁.txJitter_nonneg
  rxJitter_nonneg := h₁.rxJitter_nonneg
  pktJitter_nonneg := h₁.pktJitter_nonneg
  jitter_nonneg := h₁.jitter_nonneg
  linkPaused_monotone := h₁.linkPaused_monotone
  linkPaused_tame := h₁.linkPaused_tame
  hostPaused_monotone := h₁.hostPaused_monotone
  hostPaused_tame := h₁.hostPaused_tame

/-- Shapedness is preserved by `spliceMediumStorm` when `θ ≥ 0`. -/
theorem shaped_spliceMediumStorm [DecidableEq H] {m : Told H R} {f : Member m}
    {d₁ d₂ : Draw H R} (h₁ : d₁.Shaped f) (h₂ : d₂.Shaped f) (h₀ : H) {θ : Time} (hθ : 0 ≤ θ) :
    (spliceMediumStorm h₀ θ d₁ d₂).Shaped f where
  split_swap := h₁.split_swap
  split_mem := h₁.split_mem
  logRate_mem := h₁.logRate_mem
  wander_continuous := h₁.wander_continuous
  deviceLogRate_mem := h₁.deviceLogRate_mem
  deviceWander_continuous := h₁.deviceWander_continuous
  reportError_continuous := h₁.reportError_continuous
  reportQuant_mem := h₁.reportQuant_mem
  deviceJitter_nonneg := h₁.deviceJitter_nonneg
  txJitterLevel_nonneg := h₁.txJitterLevel_nonneg
  txJitterCount_zero := h₁.txJitterCount_zero
  txJitterCount_monotone := h₁.txJitterCount_monotone
  txJitterCount_right := h₁.txJitterCount_right
  rxJitterLevel_nonneg := h₁.rxJitterLevel_nonneg
  rxJitterCount_zero := h₁.rxJitterCount_zero
  rxJitterCount_monotone := h₁.rxJitterCount_monotone
  rxJitterCount_right := h₁.rxJitterCount_right
  pktJitter_nonneg := h₁.pktJitter_nonneg
  jitterCount_zero := h₁.jitterCount_zero
  jitterCount_monotone := h₁.jitterCount_monotone
  jitterCount_right := h₁.jitterCount_right
  jitterLevel_nonneg := h₁.jitterLevel_nonneg
  linkPaused_zero := h₁.linkPaused_zero
  linkPaused_monotone := h₁.linkPaused_monotone
  linkPaused_right := h₁.linkPaused_right
  outage_zero := h₁.outage_zero
  outage_monotone := h₁.outage_monotone
  outage_right := h₁.outage_right
  hostPaused_zero := h₁.hostPaused_zero
  hostPaused_monotone := h₁.hostPaused_monotone
  hostPaused_right := h₁.hostPaused_right
  mediumStorm_zero := fun h => by
    simp only [spliceMediumStorm]
    split_ifs
    · exact splicePath_zero hθ (h₁.mediumStorm_zero h)
    · exact h₁.mediumStorm_zero h
  mediumStorm_monotone := fun h => by
    simp only [spliceMediumStorm]
    split_ifs
    · exact splicePath_monotone (h₁.mediumStorm_monotone h) (h₂.mediumStorm_monotone h)
    · exact h₁.mediumStorm_monotone h
  mediumStorm_right := fun h => by
    simp only [spliceMediumStorm]
    split_ifs
    · exact splicePath_rightContinuous (h₁.mediumStorm_right h) (h₂.mediumStorm_right h)
    · exact h₁.mediumStorm_right h
  stormLoss_zero := h₁.stormLoss_zero
  stormLoss_monotone := h₁.stormLoss_monotone
  stormLoss_right := h₁.stormLoss_right
  channelStorm_zero := h₁.channelStorm_zero
  channelStorm_monotone := h₁.channelStorm_monotone
  channelStorm_right := h₁.channelStorm_right

/-- Measurability of `spliceMediumStorm`. -/
theorem measurable_spliceMediumStorm [DecidableEq H] (h₀ : H) (θ : Time) :
    Measurable fun p : Draw H R × Draw H R => spliceMediumStorm h₀ θ p.1 p.2 := by
  apply measurable_draw
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.split from
      measurable_draw_split.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.offset from
      measurable_draw_offset.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.logRate from
      measurable_draw_logRate.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.wander from
      measurable_draw_wander.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.deviceLogRate from
      measurable_draw_deviceLogRate.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.deviceWander from
      measurable_draw_deviceWander.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.reportError from
      measurable_draw_reportError.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.deviceJitter from
      measurable_draw_deviceJitter.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.jitterCount from
      measurable_draw_jitterCount.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.jitterLevel from
      measurable_draw_jitterLevel.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.linkPaused from
      measurable_draw_linkPaused.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.outage from
      measurable_draw_outage.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.dropped from
      measurable_draw_dropped.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.hostPaused from
      measurable_draw_hostPaused.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.reportQuant from
      measurable_draw_reportQuant.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.reportOutlier from
      measurable_draw_reportOutlier.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.txJitterCount from
      measurable_draw_txJitterCount.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.txJitterLevel from
      measurable_draw_txJitterLevel.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.rxJitterCount from
      measurable_draw_rxJitterCount.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.rxJitterLevel from
      measurable_draw_rxJitterLevel.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.pktJitter from
      measurable_draw_pktJitter.comp measurable_fst
  · refine measurable_pi_iff.mpr fun h => ?_
    by_cases hh : h = h₀
    · simp only [spliceMediumStorm, ite_eq_left hh]
      exact (measurable_splicePath θ).comp
        (((measurable_pi_apply h).comp (measurable_draw_mediumStorm.comp measurable_fst)).prodMk
          ((measurable_pi_apply h).comp (measurable_draw_mediumStorm.comp measurable_snd)))
    · simp only [spliceMediumStorm, ite_eq_right hh]
      exact (measurable_pi_apply h).comp (measurable_draw_mediumStorm.comp measurable_fst)
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.stormLoss from
      measurable_draw_stormLoss.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.channelStorm from
      measurable_draw_channelStorm.comp measurable_fst

private theorem map_prod_fst_snd_storm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : Ω → α} {g : Ω → β} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    (P.prod P).map (fun p : Ω × Ω => (f p.1, g p.2)) = (P.map f).prod (P.map g) := by
  have _ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg).mpr inferInstance
  have hfg : AEMeasurable (fun p : Ω × Ω => (f p.1, g p.2)) (P.prod P) :=
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply_of_aemeasurable hfg (hs.prod ht),
    show (fun p : Ω × Ω => (f p.1, g p.2)) ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) from rfl,
    Measure.prod_prod, Measure.map_apply_of_aemeasurable hf hs,
    Measure.map_apply_of_aemeasurable hg ht]

private theorem ofParts_split_swap_storm [DecidableEq H] (x : (p : Part H R) → p.Val) (i j : H) :
    (Draw.ofParts x).split i j + (Draw.ofParts x).split j i = 1 := by
  by_cases h : i = j
  · subst h; simp only [Draw.ofParts, dite_true]; norm_num
  · have h' : j ≠ i := Ne.symm h
    simp only [Draw.ofParts, dite_eq_right h, dite_eq_right h']
    have hpair : GenerativeWorld.pairOf j i h' = GenerativeWorld.pairOf i j h := by
      unfold GenerativeWorld.pairOf; congr 1; exact Sym2.eq_swap
    rw [hpair]
    rcases GenerativeWorld.refOrientation_pairOf i j h with hp | hp
    · have hne : (refOrientation H (GenerativeWorld.pairOf i j h)).1 ≠ (j, i) := by
        rw [hp]; intro heq; exact h (Prod.mk.inj heq).1
      rw [ite_eq_left hp, ite_eq_right hne]; ring
    · have hne : (refOrientation H (GenerativeWorld.pairOf i j h)).1 ≠ (i, j) := by
        rw [hp]; intro heq; exact h' (Prod.mk.inj heq).1
      rw [ite_eq_right hne, ite_eq_left hp]; ring

private theorem ofParts_part_storm [DecidableEq H] (x : (p : Part H R) → p.Val) (p : Part H R) :
    (Draw.ofParts x).part (refOrientation H) p = x p := by
  cases p with
  | split z =>
    set i := (refOrientation H z).1.1
    set j := (refOrientation H z).1.2
    have hne : i ≠ j := by
      intro heq
      have hz : s(i, j) = z.1 := (refOrientation H z).2
      exact z.2 (by rw [← hz, heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hpair : GenerativeWorld.pairOf i j hne = z := Subtype.ext (refOrientation H z).2
    show (Draw.ofParts x).split i j = x (.split z)
    simp only [Draw.ofParts, dite_eq_right hne]
    rw [hpair]
    exact ite_eq_left rfl
  | _ => rfl

private theorem map_replacePart_storm [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (p₀ : Part H R)
    (g : Draw H R → p₀.Val → Draw H R)
    (hg_m : Measurable fun q : Draw H R × p₀.Val => g q.1 q.2)
    (hg_swap : ∀ d v, (∀ i j, d.split i j + d.split j i = 1) →
      ∀ i j, (g d v).split i j + (g d v).split j i = 1)
    (hg_ne : ∀ d v (p : Part H R), p ≠ p₀ →
      (g d v).part (refOrientation H) p = d.part (refOrientation H) p)
    (ψ : p₀.Val → p₀.Val → p₀.Val)
    (hψ_m : Measurable fun q : p₀.Val × p₀.Val => ψ q.1 q.2)
    (hg_eq : ∀ d v, (g d v).part (refOrientation H) p₀ = ψ (d.part (refOrientation H) p₀) v)
    (hψ_law : let ν := P.map (fun ω => (D ω).part (refOrientation H) p₀)
      (ν.prod ν).map (fun xy => ψ xy.1 xy.2) = ν) :
    ((P.map D).prod (P.map (fun ω => (D ω).part (refOrientation H) p₀))).map
        (fun q => g q.1 q.2)
      = P.map D := by
  classical
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  let S := {p : Part H R // p ≠ p₀}
  let X₁ : Ω → p₀.Val := fun ω => (D ω).part o p₀
  let X₂ : Ω → (p : S) → p.1.Val := fun ω p => (D ω).part o p.1
  have hX₁m : AEMeasurable X₁ P := (measurable_part o p₀).comp_aemeasurable hm
  have hX₂m : AEMeasurable X₂ P :=
    (measurable_pi_iff.mpr fun p : S => measurable_part o p.1).comp_aemeasurable hm
  let ν : Measure p₀.Val := P.map X₁
  let μ₂ : Measure ((p : S) → p.1.Val) := P.map X₂
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX₁m).mpr hprob
  have hμ₂p : IsProbabilityMeasure μ₂ := (Measure.isProbabilityMeasure_map_iff hX₂m).mpr hprob
  have hDp : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hm).mpr hprob
  have hind : IndepFun X₂ X₁ P := by
    have hdisj : Disjoint ({p | p ≠ p₀} : Set (Part H R)) ({p₀} : Set (Part H R)) :=
      Set.disjoint_singleton_right.mpr fun h => h rfl
    have hi := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      (fun p => (measurable_part o p).comp_aemeasurable hm)
    exact hi.comp measurable_id (measurable_pi_apply ⟨p₀, Set.mem_singleton _⟩)
  have hpair : P.map (fun ω => (X₂ ω, X₁ ω)) = μ₂.prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₂m hX₁m).mp hind
  let comb : ((p : S) → p.1.Val) → p₀.Val → (p : Part H R) → p.Val :=
    fun x₂ x₁ p => if h : p = p₀ then h ▸ x₁ else x₂ ⟨p, h⟩
  let reconstruct : (((p : S) → p.1.Val) × p₀.Val) → Draw H R :=
    fun q => Draw.ofParts (comb q.1 q.2)
  have hrec_m : Measurable reconstruct := by
    refine measurable_ofParts.comp (measurable_pi_iff.mpr fun p => ?_)
    by_cases h : p = p₀
    · subst h; simp only [comb, dite_true]; exact measurable_snd
    · simp only [comb, dite_eq_right h]
      exact (measurable_pi_apply (⟨p, h⟩ : S)).comp measurable_fst
  have hrec_D : ∀ ω, reconstruct (X₂ ω, X₁ ω) = D ω := fun ω => by
    have hcomb : comb (X₂ ω) (X₁ ω) = (D ω).part o := by
      funext p
      by_cases h : p = p₀
      · subst h; simp only [comb, dite_true, X₁]
      · simp only [comb, dite_eq_right h, X₂]
    show Draw.ofParts (comb (X₂ ω) (X₁ ω)) = D ω
    rw [hcomb, Draw.ofParts_eq _ (hD.split_swap ω)]
  have hmap_D : (μ₂.prod ν).map reconstruct = P.map D := by
    rw [← hpair, AEMeasurable.map_map_of_aemeasurable hrec_m.aemeasurable (hX₂m.prodMk hX₁m)]
    congr 1; funext ω; exact hrec_D ω
  have hg_rec : ∀ x₂ x₁ v, g (reconstruct (x₂, x₁)) v = reconstruct (x₂, ψ x₁ v) :=
    fun x₂ x₁ v => by
      have hswap1 : ∀ i j,
          (reconstruct (x₂, x₁)).split i j + (reconstruct (x₂, x₁)).split j i = 1 :=
        ofParts_split_swap_storm _
      have hparts : (g (reconstruct (x₂, x₁)) v).part o = comb x₂ (ψ x₁ v) := by
        funext p
        by_cases h : p = p₀
        · subst h
          simp only [comb, dite_true]
          rw [hg_eq, ofParts_part_storm]; simp [comb]
        · simp only [comb, dite_eq_right h]
          rw [hg_ne _ _ p h, ofParts_part_storm]
          simp only [comb, dite_eq_right h]
      rw [← Draw.ofParts_eq (g (reconstruct (x₂, x₁)) v) (hg_swap _ v hswap1), hparts]
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply hg_m hE, Measure.prod_apply (hE.preimage hg_m), ← hmap_D]
  have hmeas_sec : Measurable fun d : Draw H R => ν (Prod.mk d ⁻¹' ((fun q => g q.1 q.2) ⁻¹' E)) :=
    measurable_measure_prodMk_left (hE.preimage hg_m)
  rw [lintegral_map hmeas_sec hrec_m]
  have hrew : (fun q : (((p : S) → p.1.Val) × p₀.Val) =>
        ν (Prod.mk (reconstruct q) ⁻¹' ((fun p => g p.1 p.2) ⁻¹' E)))
      = fun q => ν {v | reconstruct (q.1, ψ q.2 v) ∈ E} := by
    funext q; congr 1; ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hg_rec]
  rw [hrew]
  have hE_ψ : MeasurableSet {q : (((p : S) → p.1.Val) × (p₀.Val × p₀.Val)) |
      reconstruct (q.1, ψ q.2.1 q.2.2) ∈ E} :=
    hE.preimage (hrec_m.comp (measurable_fst.prodMk (hψ_m.comp measurable_snd)))
  have hmeas_inner : Measurable fun q : (((p : S) → p.1.Val) × p₀.Val) =>
      ν {v | reconstruct (q.1, ψ q.2 v) ∈ E} := by
    rw [← hrew]; exact hmeas_sec.comp hrec_m
  rw [lintegral_prod _ hmeas_inner.aemeasurable]
  have hstep : ∀ x₂ : (p : S) → p.1.Val,
      ∫⁻ x₁, ν {v | reconstruct (x₂, ψ x₁ v) ∈ E} ∂ν = ν {z | reconstruct (x₂, z) ∈ E} :=
    fun x₂ => by
      have hEx₂ : MeasurableSet {xy : p₀.Val × p₀.Val | reconstruct (x₂, ψ xy.1 xy.2) ∈ E} :=
        hE_ψ.preimage (measurable_const.prodMk measurable_id)
      have hprod_eq : ∫⁻ x₁, ν {v | reconstruct (x₂, ψ x₁ v) ∈ E} ∂ν
          = (ν.prod ν) {xy : p₀.Val × p₀.Val | reconstruct (x₂, ψ xy.1 xy.2) ∈ E} :=
        (Measure.prod_apply hEx₂).symm
      have hEz : MeasurableSet {z : p₀.Val | reconstruct (x₂, z) ∈ E} :=
        hE.preimage (hrec_m.comp (measurable_const.prodMk measurable_id))
      rw [hprod_eq, show {xy : p₀.Val × p₀.Val | reconstruct (x₂, ψ xy.1 xy.2) ∈ E}
          = (fun xy => ψ xy.1 xy.2) ⁻¹' {z | reconstruct (x₂, z) ∈ E} from rfl,
        ← Measure.map_apply hψ_m hEz, hψ_law]
  simp_rw [hstep]
  calc ∫⁻ x₂, ν {z | reconstruct (x₂, z) ∈ E} ∂μ₂
      = (μ₂.prod ν) (reconstruct ⁻¹' E) := (Measure.prod_apply (hE.preimage hrec_m)).symm
    _ = ((μ₂.prod ν).map reconstruct) E := (Measure.map_apply hrec_m hE).symm

/-- **Splicing host `h₀`'s medium-storm path from `θ ≥ 0` onward preserves the exact law of
`Draw H R`.** -/
theorem map_spliceMediumStorm [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (h₀ : H) {θ : Time} (hθ : 0 ≤ θ) :
    (P.prod P).map (fun p : Ω × Ω => spliceMediumStorm h₀ θ (D p.1) (D p.2)) = P.map D := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  let p₀ : Part H R := .mediumStorm h₀
  let g : Draw H R → (Time → ℝ) → Draw H R := fun d v =>
    { d with mediumStorm := fun h =>
        if h = h₀ then splicePath θ (d.mediumStorm h) v else d.mediumStorm h }
  have hg_m : Measurable fun q : Draw H R × (Time → ℝ) => g q.1 q.2 := by
    apply measurable_draw
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.split from
        measurable_draw_split.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.offset from
        measurable_draw_offset.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.logRate from
        measurable_draw_logRate.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.wander from
        measurable_draw_wander.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.deviceLogRate from
        measurable_draw_deviceLogRate.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.deviceWander from
        measurable_draw_deviceWander.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.reportError from
        measurable_draw_reportError.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.deviceJitter from
        measurable_draw_deviceJitter.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.jitterCount from
        measurable_draw_jitterCount.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.jitterLevel from
        measurable_draw_jitterLevel.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.linkPaused from
        measurable_draw_linkPaused.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.outage from
        measurable_draw_outage.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.dropped from
        measurable_draw_dropped.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.hostPaused from
        measurable_draw_hostPaused.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.reportQuant from
        measurable_draw_reportQuant.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.reportOutlier from
        measurable_draw_reportOutlier.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.txJitterCount from
        measurable_draw_txJitterCount.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.txJitterLevel from
        measurable_draw_txJitterLevel.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.rxJitterCount from
        measurable_draw_rxJitterCount.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.rxJitterLevel from
        measurable_draw_rxJitterLevel.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.pktJitter from
        measurable_draw_pktJitter.comp measurable_fst
    · refine measurable_pi_iff.mpr fun h => ?_
      by_cases hh : h = h₀
      · simp only [g, ite_eq_left hh]
        exact (measurable_splicePath θ).comp
          (((measurable_pi_apply h).comp (measurable_draw_mediumStorm.comp measurable_fst)).prodMk
            measurable_snd)
      · simp only [g, ite_eq_right hh]
        exact (measurable_pi_apply h).comp (measurable_draw_mediumStorm.comp measurable_fst)
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.stormLoss from
        measurable_draw_stormLoss.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.channelStorm from
        measurable_draw_channelStorm.comp measurable_fst
  have hX₁m : AEMeasurable (fun ω => (D ω).part o p₀) P :=
    (measurable_part o p₀).comp_aemeasurable hm
  have hspl_law : ((P.map (fun ω => (D ω).part o p₀)).prod
        (P.map (fun ω => (D ω).part o p₀))).map (fun xy => splicePath θ xy.1 xy.2)
      = P.map (fun ω => (D ω).part o p₀) := by
    have hpair_m : AEMeasurable (fun q : Ω × Ω => ((D q.1).part o p₀, (D q.2).part o p₀))
        (P.prod P) :=
      (hX₁m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        (hX₁m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    rw [← map_prod_fst_snd_storm hX₁m hX₁m,
      AEMeasurable.map_map_of_aemeasurable (measurable_splicePath θ).aemeasurable hpair_m]
    have hE := hD.mediumStorm_law h₀
    let L : ℝ → ℝ → Measure ℝ := fun s t =>
      pauseLaw (Real.toNNReal (f.stormRate h₀ * (t - s))) (f.stormLaw h₀)
    have hinc : HasIncrementLaws L (fun t ω => (D ω).mediumStorm h₀ t) P :=
      ⟨hE.zero, hE.increments, hE.law⟩
    exact HasIncrementLaws.map_splicePath hinc hE.rightContinuous hθ
  have hstep := map_replacePart_storm hD p₀ g hg_m (fun _ _ h => h)
    (fun d v p hp => by
      cases p with
      | mediumStorm h =>
        have hh : h ≠ h₀ := fun e => hp (by rw [e])
        simp only [g, Draw.part, ite_eq_right hh]
      | _ => rfl)
    (splicePath θ) (measurable_splicePath θ)
    (fun d v => by simp only [g, p₀, Draw.part, ite_true])
    hspl_law
  have hpair_m : AEMeasurable (fun q : Ω × Ω => (D q.1, (D q.2).part o p₀)) (P.prod P) :=
    (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (hX₁m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [← hstep, ← map_prod_fst_snd_storm hm hX₁m,
    AEMeasurable.map_map_of_aemeasurable hg_m.aemeasurable hpair_m]
  congr 1; funext p
  simp only [Function.comp_apply, g, p₀, Draw.part, spliceMediumStorm]
  congr 1; funext h; split_ifs with hh
  · subst hh; rfl
  · rfl

/-- Unconditional causal invariance of any solution's playback before `θ` under
`spliceMediumStorm`: every message arriving before `θ` leaves its sender before `θ`
regardless of host or link pauses, so its `mediumStorm` backlog is unchanged. -/
theorem plays_eq_of_spliceMediumStorm [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d₁ d₂ : Draw H R} (hd₁ : d₁.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (h₀ : H) (θ : Time) {r : Fin R} {b k : ℕ}
    (hb : ((drawWorld m f hex d₁ hd₁).speaker r).asked b < θ)
    (hk : k ∈ ((drawWorld m f hex d₁ hd₁).speaker r).block b) :
    σ.plays (drawWorld m f hex (spliceMediumStorm h₀ θ d₁ d₂)
        (regular_spliceMediumStorm hd₁ h₀ θ)) lookahead r k
      = σ.plays (drawWorld m f hex d₁ hd₁) lookahead r k := by
  set d' := spliceMediumStorm h₀ θ d₁ d₂
  set hd' := regular_spliceMediumStorm hd₁ h₀ θ
  have hsrc : World.SourceHandedSameBefore θ
      (drawWorld m f hex d₁ hd₁) (drawWorld m f hex d' hd') :=
    { capture := rfl, first := rfl,
      reported := fun _ => Or.inl rfl,
      handed := fun _ => Or.inl rfl,
      kept := fun _ => Or.inl rfl }
  have hspk : World.SpeakerAskedSameBefore θ
      (drawWorld m f hex d₁ hd₁) (drawWorld m f hex d' hd') :=
    { out := fun _ => rfl, first := fun _ => rfl,
      reported := fun _ _ => Or.inl rfl,
      asked := fun _ _ => Or.inl rfl }
  have hnet : World.NetworkSameBefore θ (drawWorld m f hex d₁ hd₁) (drawWorld m f hex d' hd') := by
    intro i j s q
    have hleaves : d'.leaves i s = d₁.leaves i s := rfl
    have hrel : d'.released i j s = d₁.released i j s := rfl
    have hch : d'.channelTime f i s = d₁.channelTime f i s := rfl
    by_cases hlv : d₁.leaves i s ≤ θ
    · have hbk : backlog (d'.mediumStorm i) (d'.leaves i s)
          = backlog (d₁.mediumStorm i) (d₁.leaves i s) := by
        rw [hleaves]
        by_cases hi : i = h₀
        · subst hi; simp only [d', spliceMediumStorm, ite_true]
          exact backlog_splicePath_of_le hlv
        · simp only [d', spliceMediumStorm, ite_eq_right hi]
      have hlost : d'.lost f i j s q ↔ d₁.lost f i j s q := by
        unfold Draw.lost; rw [hrel, hch, hbk]; rfl
      have hreach : d'.reaches f i j s q = d₁.reaches f i j s q := by
        unfold Draw.reaches Draw.arrivesAtRx; dsimp only; rw [hrel, hch, hbk]; rfl
      have hobs : d'.observed f i j s q = d₁.observed f i j s q := by
        unfold Draw.observed; rw [hreach]; rfl
      left
      refine ⟨?_, fun _ _ => hreach.symm⟩
      change d₁.delivery f i j s q = d'.delivery f i j s q
      classical
      unfold Draw.delivery
      by_cases hl : d₁.lost f i j s q
      · rw [ite_eq_left hl, ite_eq_left (hlost.mpr hl)]
      · rw [ite_eq_right hl, ite_eq_right (mt hlost.mp hl), hobs]
    · right
      have hlv_gt : θ ≤ d₁.leaves i s := (not_le.mp hlv).le
      have hlv_obs : ∀ (d : Draw H R) (hd : d.Regular f),
          d.leaves i s ≤ d.observed f i j s q := fun d hd => by
        have h1 : d.leaves i s ≤ d.released i j s := by
          unfold Draw.released
          linarith [(GenerativeWorld.isBacklog_backlog (hd.linkPaused_tame i j)
            (hd.linkPaused_monotone i j) (d.leaves i s)).nonneg]
        have h2 : d.released i j s ≤ d.arrivesAtRx f i j s q := by
          unfold Draw.arrivesAtRx; dsimp only
          have hsb : 0 ≤ f.stormCoupling i j * backlog (d.mediumStorm i) (d.leaves i s) :=
            mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
          have hchb : 0 ≤ f.channelCoupling i j * backlog d.channelStorm (d.channelTime f i s) :=
            mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
          have htx : 0 ≤ d.txJitter i (d.leaves i s) := hd.txJitter_nonneg i _
          have hsp := mul_nonneg (hd.split_mem i j).1.le (f.roundTrip_pos i j).le
          have hjit : 0 ≤ d.jitter i j (d.released i j s) := hd.jitter_nonneg i j _
          have hjs : 0 ≤ (1 + (if 0 < backlog (d.mediumStorm i) (d.leaves i s)
                  then f.stormJitterFactor i j else 0)
                + (if 0 < backlog d.channelStorm (d.channelTime f i s)
                  then f.channelJitterFactor i j else 0)) * d.jitter i j (d.released i j s) := by
            refine mul_nonneg ?_ hjit
            have hsf : 0 ≤ if 0 < backlog (d.mediumStorm i) (d.leaves i s)
                then f.stormJitterFactor i j else 0 := by
              split_ifs; exacts [f.stormJitterFactor_nonneg i j, le_rfl]
            have hcf : 0 ≤ if 0 < backlog d.channelStorm (d.channelTime f i s)
                then f.channelJitterFactor i j else 0 := by
              split_ifs; exacts [f.channelJitterFactor_nonneg i j, le_rfl]
            linarith
          have hpkt := hd.pktJitter_nonneg i j q
          linarith
        have h3 : d.arrivesAtRx f i j s q ≤ d.reaches f i j s q := by
          have hrx : 0 ≤ d.rxJitter j (d.arrivesAtRx f i j s q) := hd.rxJitter_nonneg j _
          unfold Draw.reaches; linarith
        exact h1.trans (h2.trans (h3.trans (hd.reaches_le_observed i j s q)))
      have hT1 : θ ≤ d₁.observed f i j s q := hlv_gt.trans (hlv_obs d₁ hd₁)
      have hT2 : θ ≤ d'.observed f i j s q := by
        rw [← hleaves] at hlv_gt; exact hlv_gt.trans (hlv_obs d' hd')
      refine ⟨fun a₁ ha₁ => ?_, fun a₂ ha₂ => ?_⟩
      · classical
        change d₁.delivery f i j s q = some a₁ at ha₁
        unfold Draw.delivery at ha₁; split_ifs at ha₁
        exact (Option.some.inj ha₁) ▸ hT1
      · classical
        change d'.delivery f i j s q = some a₂ at ha₂
        unfold Draw.delivery at ha₂; split_ifs at ha₂
        exact (Option.some.inj ha₂) ▸ hT2
  exact σ.plays_eq_of_agreesBefore_asked
    (w₁ := drawWorld m f hex d₁ hd₁) (w₂ := drawWorld m f hex d' hd')
    rfl rfl rfl hsrc hspk rfl hnet lookahead hb hk

/-- Causal invariance of every output sample `k < outSampleFromM m f d₁ r θ` under
`spliceMediumStorm h₀ θ d₁ d₂`. -/
theorem plays_eq_before_outSampleFromM_spliceMediumStorm [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d₁ d₂ : Draw H R} (hd₁ : d₁.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (h₀ : H) (θ : Time) {r : Fin R} {k : ℕ}
    (hk : k < outSampleFromM m f d₁ r θ) :
    σ.plays (drawWorld m f hex (spliceMediumStorm h₀ θ d₁ d₂)
        (regular_spliceMediumStorm hd₁ h₀ θ)) lookahead r k
      = σ.plays (drawWorld m f hex d₁ hd₁) lookahead r k := by
  set d' := spliceMediumStorm h₀ θ d₁ d₂
  set hd' := regular_spliceMediumStorm hd₁ h₀ θ
  set w₁ := drawWorld m f hex d₁ hd₁
  set w' := drawWorld m f hex d' hd'
  set B_r := m.devBlockSize (some (m.device r))
  set b := k / B_r
  have hkb₁ : k ∈ (w₁.speaker r).block b := by
    unfold PlaybackDevice.block
    rw [List.mem_range'_1]
    change b * B_r ≤ k ∧ k < b * B_r + ((b + 1) * B_r - b * B_r)
    have hdiv : b * B_r ≤ k := Nat.div_mul_le_self k B_r
    have hlt : k < (b + 1) * B_r := by
      have := Nat.lt_div_mul_add (a := k) (m.devBlockSize_pos (some (m.device r)))
      simpa [b, B_r, Nat.add_mul, one_mul] using this
    have hmul : b * B_r ≤ (b + 1) * B_r := Nat.mul_le_mul_right B_r (Nat.le_succ b)
    omega
  have hkb' : k ∈ (w'.speaker r).block b := hkb₁
  have hout_lt : d₁.outAt f r k < θ := outAt_lt_of_lt_outSampleFromM hd₁ r θ hk
  by_cases ha : (w₁.speaker r).asked b < θ
  · exact plays_eq_of_spliceMediumStorm hex hd₁ σ lookahead h₀ θ ha hkb₁
  · have ha_ge : θ ≤ (w₁.speaker r).asked b := not_lt.mp ha
    have hnone₁ : σ.plays w₁ lookahead r k = none := by
      by_contra hne
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      have hlt := σ.asked_lt_out_of_plays w₁ lookahead hkb₁ hx
      change (w₁.speaker r).asked b < d₁.outAt f r k at hlt
      linarith
    have hask_eq : (w'.speaker r).asked b = (w₁.speaker r).asked b := rfl
    have hnone' : σ.plays w' lookahead r k = none := by
      by_contra hne
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      have hlt := σ.asked_lt_out_of_plays w' lookahead hkb' hx
      change (w'.speaker r).asked b < d'.outAt f r k at hlt
      rw [hask_eq] at hlt
      have hout_eq : d'.outAt f r k = d₁.outAt f r k := rfl
      rw [hout_eq] at hlt
      linarith
    rw [hnone₁, hnone']

end MediumStormSplice

/-! ## Section 2 — Unconditional Medium-Storm Quiet Windows -/

section QuietMediumStorm

variable {H : Type} {R : ℕ}

/-- **Unconditional quiet window from a sender medium-storm jump (`quiet_of_mediumStorm`):**
if `f.stormCoupling m.sender (m.host r) ≥ 1`, `d.mediumStorm m.sender` is monotone and tame, and it
jumps by `X = cellInc ℓ (d.mediumStorm m.sender) j` in `(j * ℓ, (j + 1) * ℓ]`, then every message
sent from `m.sender` to `m.host r` at any time `u ≥ (j + 1) * ℓ` cannot be delivered before
`j * ℓ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) + X`. -/
theorem quiet_of_mediumStorm [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    (htame : Tame (d.mediumStorm m.sender))
    {r : Fin R} (hcoup : 1 ≤ f.stormCoupling m.sender (m.host r))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ)
    {u : Time} {q : ℕ} {a : Time}
    (hu : ((j + 1 : ℕ) : ℝ) * ℓ ≤ u)
    (hdel : (drawWorld m f hex d hd).network.deliver m.sender (m.host r) u q = some a) :
    (j : ℝ) * ℓ + cellInc ℓ (d.mediumStorm m.sender) j
      + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) ≤ a := by
  classical
  change d.delivery f m.sender (m.host r) u q = some a at hdel
  unfold Draw.delivery at hdel
  split_ifs at hdel
  have ha_eq : d.observed f m.sender (m.host r) u q = a := Option.some.inj hdel
  rw [← ha_eq]
  have hleaves : ((j + 1 : ℕ) : ℝ) * ℓ ≤ d.leaves m.sender u := by
    unfold Draw.leaves; linarith [hd.hostBacklog_nonneg m.sender u]
  have hge_j : (j : ℝ) * ℓ ≤ d.leaves m.sender u := by push_cast at hleaves; linarith
  have hbk_is := GenerativeWorld.isBacklog_backlog htame
    (hs.mediumStorm_monotone m.sender) (d.leaves m.sender u)
  have hbk_ge : d.mediumStorm m.sender (d.leaves m.sender u)
        - d.mediumStorm m.sender ((j : ℝ) * ℓ)
        - (d.leaves m.sender u - (j : ℝ) * ℓ)
      ≤ backlog (d.mediumStorm m.sender) (d.leaves m.sender u) :=
    hbk_is.1 ⟨(j : ℝ) * ℓ, hge_j, rfl⟩
  have hmono : d.mediumStorm m.sender (((j + 1 : ℕ) : ℝ) * ℓ)
      ≤ d.mediumStorm m.sender (d.leaves m.sender u) :=
    hs.mediumStorm_monotone m.sender hleaves
  have hsb_ge : backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
      ≤ f.stormCoupling m.sender (m.host r)
        * backlog (d.mediumStorm m.sender) (d.leaves m.sender u) := by
    nlinarith [backlog_nonneg (d.mediumStorm m.sender) (d.leaves m.sender u)]
  have hrel_ge : d.leaves m.sender u ≤ d.released m.sender (m.host r) u := by
    unfold Draw.released
    linarith [(GenerativeWorld.isBacklog_backlog (hd.linkPaused_tame m.sender (m.host r))
      (hd.linkPaused_monotone m.sender (m.host r)) (d.leaves m.sender u)).nonneg]
  have hrx : 0 ≤ d.rxJitter (m.host r) (d.arrivesAtRx f m.sender (m.host r) u q) :=
    hd.rxJitter_nonneg (m.host r) _
  have harr_le : d.arrivesAtRx f m.sender (m.host r) u q ≤ d.reaches f m.sender (m.host r) u q := by
    unfold Draw.reaches; linarith
  have hobs := harr_le.trans (hd.reaches_le_observed m.sender (m.host r) u q)
  have hjit : 0 ≤ d.jitter m.sender (m.host r) (d.released m.sender (m.host r) u) :=
    hd.jitter_nonneg m.sender (m.host r) _
  have hchb : 0 ≤ f.channelCoupling m.sender (m.host r)
      * backlog d.channelStorm (d.channelTime f m.sender u) :=
    mul_nonneg (f.channelCoupling_nonneg _ _) (backlog_nonneg _ _)
  have hjs : 0 ≤ (1 + (if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
          then f.stormJitterFactor m.sender (m.host r) else 0)
        + (if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
          then f.channelJitterFactor m.sender (m.host r) else 0))
      * d.jitter m.sender (m.host r) (d.released m.sender (m.host r) u) := by
    refine mul_nonneg ?_ hjit
    have hsf : 0 ≤ if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
        then f.stormJitterFactor m.sender (m.host r) else 0 := by
      split_ifs
      · exact f.stormJitterFactor_nonneg m.sender (m.host r)
      · exact le_rfl
    have hcf : 0 ≤ if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
        then f.channelJitterFactor m.sender (m.host r) else 0 := by
      split_ifs
      · exact f.channelJitterFactor_nonneg m.sender (m.host r)
      · exact le_rfl
    linarith
  have htx : 0 ≤ d.txJitter m.sender (d.leaves m.sender u) := hd.txJitter_nonneg m.sender _
  have hpkt := hd.pktJitter_nonneg m.sender (m.host r) q
  unfold Draw.arrivesAtRx at hobs
  unfold cellInc
  linarith

end QuietMediumStorm

/-! ## Section 3 — Heavy-Jump Disjoint Storm Windows & Long-Run Storm Floor -/

section StormLevelLower

variable {H : Type} {R : ℕ}

/-- Elementary 4-line survival lower bound for compound Poisson `pauseLaw` on `Iic D₀`:
`exp (-(c * p + c ^ 2)) ≤ pauseLaw c F (Iic D₀)` for all `c ≥ 0` and `D₀ ≥ 0`, where
`p = (F (Ioi D₀)).toReal`. -/
theorem pauseLaw_Iic_ge_exp {c : ℝ≥0} {F : Measure ℝ} [IsProbabilityMeasure F]
    {D₀ : ℝ} (hD₀ : 0 ≤ D₀) :
    ENNReal.ofReal (Real.exp (-((c : ℝ) * (F (Set.Ioi D₀)).toReal + (c : ℝ) ^ 2)))
      ≤ pauseLaw c F (Set.Iic D₀) := by
  set p : ℝ := (F (Set.Ioi D₀)).toReal with hp
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    rw [hp, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hc0 : 0 ≤ (c : ℝ) := c.coe_nonneg
  set x : ℝ := (c : ℝ) * (1 - p) with hx
  have hx0 : 0 ≤ x := mul_nonneg hc0 (sub_nonneg.mpr hp1)
  have hxc : x ≤ (c : ℝ) := mul_le_of_le_one_right hc0 (by linarith)
  have hsq : x ^ 2 ≤ (c : ℝ) ^ 2 := by nlinarith
  have h1 : 1 ≤ (1 + x) * Real.exp (-(x - x ^ 2)) := by
    have he := Real.add_one_le_exp (-(x - x ^ 2))
    have hpoly : 1 ≤ (1 + x) * (-(x - x ^ 2) + 1) := by nlinarith [pow_nonneg hx0 3]
    exact hpoly.trans (mul_le_mul_of_nonneg_left he (by linarith))
  have hexp_le : Real.exp (x - (c : ℝ) ^ 2) ≤ 1 + x := by
    have h2 : Real.exp (x - x ^ 2) ≤ 1 + x := by
      have hpos : 0 < Real.exp (-(x - x ^ 2)) := Real.exp_pos _
      calc Real.exp (x - x ^ 2)
          = 1 / Real.exp (-(x - x ^ 2)) := by rw [Real.exp_neg, one_div, inv_inv]
        _ ≤ ((1 + x) * Real.exp (-(x - x ^ 2))) / Real.exp (-(x - x ^ 2)) :=
            div_le_div_of_nonneg_right h1 hpos.le
        _ = 1 + x := mul_div_cancel_right₀ _ hpos.ne'
    exact (Real.exp_le_exp.mpr (by linarith)).trans h2
  have hreal : Real.exp (-((c : ℝ) * p + (c : ℝ) ^ 2))
      ≤ Real.exp (-(c : ℝ)) * (1 + (c : ℝ) * (1 - p)) := by
    have harg : -((c : ℝ) * p + (c : ℝ) ^ 2) = -(c : ℝ) + (x - (c : ℝ) ^ 2) := by
      rw [hx]; ring
    rw [harg, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
  have hIic : ENNReal.ofReal (1 - p) = F (Set.Iic D₀) := by
    have hcompl : (Set.Ioi D₀)ᶜ = Set.Iic D₀ := Set.compl_Ioi
    rw [← hcompl, measure_compl measurableSet_Ioi (measure_ne_top F _), measure_univ]
    have hfin : F (Set.Ioi D₀) ≠ ⊤ := measure_ne_top F _
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg]
  have h01 : poissonMeasure c {0} • GenerativeWorld.sumLaw F 0 (Set.Iic D₀)
        + poissonMeasure c {1} • GenerativeWorld.sumLaw F 1 (Set.Iic D₀)
      ≤ pauseLaw c F (Set.Iic D₀) := by
    unfold pauseLaw
    rw [Measure.sum_apply _ measurableSet_Iic]
    have hsub : ({0, 1} : Finset ℕ).sum (fun n =>
          (poissonMeasure c {n} • GenerativeWorld.sumLaw F n) (Set.Iic D₀))
        ≤ ∑' n, (poissonMeasure c {n} • GenerativeWorld.sumLaw F n) (Set.Iic D₀) :=
      sum_le_tsum _
    simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hsub
  have hsum0 : GenerativeWorld.sumLaw F 0 (Set.Iic D₀) = 1 := by
    change Measure.dirac (0 : ℝ) (Set.Iic D₀) = 1
    rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (Set.mem_Iic.mpr hD₀)]
    rfl
  have hsum1 : GenerativeWorld.sumLaw F 1 (Set.Iic D₀) = F (Set.Iic D₀) := by
    change (Measure.dirac 0 ∗ F) (Set.Iic D₀) = F (Set.Iic D₀)
    rw [Measure.dirac_conv]; simp only [zero_add, Measure.map_id']
  have hp0_eq : poissonMeasure c {0} = ENNReal.ofReal (Real.exp (-(c : ℝ))) := by
    simp [poissonMeasure_singleton]
  have hp1_eq : poissonMeasure c {1} = ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ)) := by
    simp [poissonMeasure_singleton, mul_comm]
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_trans ?_ h01)
  rw [smul_eq_mul, smul_eq_mul, hsum0, hsum1, mul_one, hp0_eq, hp1_eq, ← hIic,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add zero_le_one
      (mul_nonneg hc0 (sub_nonneg.mpr hp1)),
    ENNReal.ofReal_one, ENNReal.ofReal_mul hc0, mul_add, mul_one,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Single-jump lower bound for `pauseLaw` restricted to `Set.Ioi D₀`. -/
theorem lintegral_pauseLaw_Ioi_ge_one_above (c : ℝ≥0) {F : Measure ℝ} [IsProbabilityMeasure F]
    (D₀ : ℝ) (g : ℝ → ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ)) * ∫⁻ x in Set.Ioi D₀, g x ∂F
      ≤ ∫⁻ x in Set.Ioi D₀, g x ∂(pauseLaw c F) := by
  have hle : poissonMeasure c {1} • GenerativeWorld.sumLaw F 1 ≤ pauseLaw c F := by
    unfold pauseLaw
    exact Measure.le_sum (fun n => poissonMeasure c {n} • GenerativeWorld.sumLaw F n) 1
  have hsum1 : GenerativeWorld.sumLaw F 1 = F := by
    change Measure.dirac 0 ∗ F = F
    rw [Measure.dirac_conv]; simp only [zero_add, Measure.map_id']
  have hp1 : poissonMeasure c {1} = ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ)) := by
    simp [poissonMeasure_singleton, mul_comm]
  calc ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ)) * ∫⁻ x in Set.Ioi D₀, g x ∂F
      = ∫⁻ x in Set.Ioi D₀, g x ∂(poissonMeasure c {1} • GenerativeWorld.sumLaw F 1) := by
        rw [hsum1, hp1, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ x in Set.Ioi D₀, g x ∂(pauseLaw c F) :=
        lintegral_mono' (Measure.restrict_mono (Set.Subset.refl _) hle) (fun _ => le_rfl)

/-- First heavy-jump offset (`D₀ < cellInc ℓ (d.mediumStorm m.sender) (j + k)`) in `1 ≤ k < M`,
capped at `M`. -/
def stormJumpOffset (m : Told H R) (ℓ : ℝ) (M : ℕ) (D₀ : ℝ) (d : Draw H R) (j : ℕ) : ℕ :=
  firstJumpOffset M (fun k => D₀ < cellInc ℓ (d.mediumStorm m.sender) (j + k))

theorem measurable_stormJumpOffset (m : Told H R) (ℓ : ℝ) (M : ℕ) (D₀ : ℝ) (j : ℕ) :
    Measurable (fun d : Draw H R => stormJumpOffset m ℓ M D₀ d j) := by
  refine measurable_firstJumpOffset M fun k => ?_
  exact measurableSet_lt measurable_const
    ((measurable_cellInc_path ℓ (j + k)).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_mediumStorm))

/-- Effective truncation rate `lam_exact(ℓ)` with `P(k < stormJumpOffset) = exp(-lam_exact * k * ℓ)`
for every `1 ≤ k < M`. -/
def stormTruncRate (m : Told H R) (f : Member m) (ℓ D₀ : ℝ) : ℝ :=
  -Real.log ((pauseLaw (Real.toNNReal (f.stormRate m.sender * ℓ))
    (f.stormLaw m.sender) (Set.Iic D₀)).toReal) / ℓ

theorem stormTruncRate_nonneg (m : Told H R) (f : Member m) {ℓ D₀ : ℝ} (hℓ : 0 < ℓ)
    (hD₀ : 0 ≤ D₀) : 0 ≤ stormTruncRate m f ℓ D₀ := by
  have _ := f.stormLaw_prob m.sender
  set c := Real.toNNReal (f.stormRate m.sender * ℓ)
  set q := (pauseLaw c (f.stormLaw m.sender) (Set.Iic D₀)).toReal
  have hq1 : q ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hqpos : 0 < q := by
    have hge := pauseLaw_Iic_ge_exp (c := c) (F := f.stormLaw m.sender) hD₀
    have hto := ENNReal.toReal_mono (measure_ne_top _ _) hge
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    exact lt_of_lt_of_le (Real.exp_pos _) hto
  unfold stormTruncRate
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hqpos.le hq1)) hℓ.le

/-- Upper bound `stormTruncRate ≤ λ * P(jump > D₀) + λ ^ 2 * ℓ`. -/
theorem stormTruncRate_le (m : Told H R) (f : Member m) {ℓ D₀ : ℝ} (hℓ : 0 < ℓ) (hD₀ : 0 ≤ D₀) :
    stormTruncRate m f ℓ D₀
      ≤ f.stormRate m.sender * (f.stormLaw m.sender (Set.Ioi D₀)).toReal
        + (f.stormRate m.sender) ^ 2 * ℓ := by
  have _ := f.stormLaw_prob m.sender
  have hr0 := f.stormRate_nonneg m.sender
  set c := Real.toNNReal (f.stormRate m.sender * ℓ) with hc
  have hc_coe : (c : ℝ) = f.stormRate m.sender * ℓ :=
    Real.coe_toNNReal _ (mul_nonneg hr0 hℓ.le)
  have hge := pauseLaw_Iic_ge_exp (c := c) (F := f.stormLaw m.sender) hD₀
  have hto := ENNReal.toReal_mono (measure_ne_top _ _) hge
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
  have hlog := Real.log_le_log (Real.exp_pos _) hto
  rw [Real.log_exp] at hlog
  unfold stormTruncRate
  rw [div_le_iff₀ hℓ, neg_le]
  rw [hc_coe] at hlog
  linarith

/-- Exact geometric survival of `stormJumpOffset` under `Prior`. -/
theorem surv_stormJumpOffset [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ℓ D₀ : ℝ} (hℓ : 0 < ℓ) (hD₀ : 0 ≤ D₀) {M : ℕ} (j : ℕ)
    {k : ℕ} (hk : k ∈ Finset.Ico 1 M) :
    P {ω | k < stormJumpOffset m ℓ M D₀ (D ω) j}
      = ENNReal.ofReal (Real.exp (-stormTruncRate m f ℓ D₀ * (k : ℝ) * ℓ)) := by
  have _ := hD.prob
  have _ := f.stormLaw_prob m.sender
  have hr0 := f.stormRate_nonneg m.sender
  have hkM : k < M := (Finset.mem_Ico.mp hk).2
  have hE := hD.mediumStorm_law m.sender
  let t : Fin (k + 1) → Time := fun i => ((j + 1 + (i : ℕ) : ℕ) : ℝ) * ℓ
  have hmono_t : Monotone t := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hab (j + 1)) hℓ.le
  have hi := hE.increments k t hmono_t
  have hset : {ω | k < stormJumpOffset m ℓ M D₀ (D ω) j}
      = ⋂ i ∈ (Finset.univ : Finset (Fin k)),
          (fun ω => (D ω).mediumStorm m.sender (t i.succ)
            - (D ω).mediumStorm m.sender (t i.castSucc)) ⁻¹' Set.Iic D₀ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      Set.mem_preimage, Set.mem_Iic, stormJumpOffset]
    rw [show (k < firstJumpOffset M fun m' => D₀ < cellInc ℓ ((D ω).mediumStorm m.sender) (j + m'))
        ↔ ∀ m' ∈ Finset.Ico 1 (k + 1), ¬ D₀ < cellInc ℓ ((D ω).mediumStorm m.sender) (j + m') by
      constructor
      · intro hlt m' hm' hpos
        have hm1 : 1 ≤ m' := (Finset.mem_Ico.mp hm').1
        have hmk : m' ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm').2
        have hle := firstJumpOffset_le_of (M := M) (P := fun m' =>
          D₀ < cellInc ℓ ((D ω).mediumStorm m.sender) (j + m')) hm1 hpos
        omega
      · intro hall
        by_contra hle
        rw [not_lt] at hle
        have h1 : 1 ≤ firstJumpOffset M (fun m' =>
            D₀ < cellInc ℓ ((D ω).mediumStorm m.sender) (j + m')) :=
          firstJumpOffset_ge_one (by omega) _
        have hltM : firstJumpOffset M (fun m' =>
            D₀ < cellInc ℓ ((D ω).mediumStorm m.sender) (j + m')) < M := by omega
        -- Since offset < M, the predicate holds at offset.
        unfold firstJumpOffset at hltM hle h1
        split_ifs at hltM hle h1 with hex
        · have hspec := Nat.find_spec hex
          exact hall (Nat.find hex) (Finset.mem_Ico.mpr ⟨h1, by omega⟩) hspec.2
        · omega]
    constructor
    · intro hall i
      have h1 := hall ((i : ℕ) + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [not_lt] at h1
      have hsub : cellInc ℓ ((D ω).mediumStorm m.sender) (j + ((i : ℕ) + 1))
          = (D ω).mediumStorm m.sender (t i.succ)
            - (D ω).mediumStorm m.sender (t i.castSucc) := by
        unfold cellInc; dsimp only [t, Fin.val_succ, Fin.val_castSucc]
        have he1 : j + ((i : ℕ) + 1) + 1 = j + 1 + ((i : ℕ) + 1) := by omega
        have he2 : j + ((i : ℕ) + 1) = j + 1 + (i : ℕ) := by omega
        rw [he1, he2]
      rwa [← hsub]
    · intro hall m' hm'
      rw [not_lt]
      have hm1 : 1 ≤ m' := (Finset.mem_Ico.mp hm').1
      have hmk : m' - 1 < k := by have := (Finset.mem_Ico.mp hm').2; omega
      have h1 := hall ⟨m' - 1, hmk⟩
      have hsub : cellInc ℓ ((D ω).mediumStorm m.sender) (j + m')
          = (D ω).mediumStorm m.sender (t (⟨m' - 1, hmk⟩ : Fin k).succ)
            - (D ω).mediumStorm m.sender (t (⟨m' - 1, hmk⟩ : Fin k).castSucc) := by
        unfold cellInc; dsimp only [t, Fin.val_succ, Fin.val_castSucc]
        have he1 : j + m' + 1 = j + 1 + (m' - 1 + 1) := by omega
        have he2 : j + m' = j + 1 + (m' - 1) := by omega
        rw [he1, he2]
      rwa [hsub]
  rw [hset, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi) Finset.univ
    (sets := fun _ => Set.Iic D₀) (fun _ _ => measurableSet_Iic)]
  set c := Real.toNNReal (f.stormRate m.sender * ℓ) with hc
  have hterm : ∀ i : Fin k,
      P ((fun ω => (D ω).mediumStorm m.sender (t i.succ)
        - (D ω).mediumStorm m.sender (t i.castSucc)) ⁻¹' Set.Iic D₀)
      = pauseLaw c (f.stormLaw m.sender) (Set.Iic D₀) := fun i => by
    have hlaw := hE.law (t i.castSucc) (t i.succ) (hmono_t (Fin.castSucc_le_succ i))
    have hdt : t i.succ - t i.castSucc = ℓ := by
      dsimp only [t, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    rw [hdt] at hlaw
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic, hlaw.map_eq]
  rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  set q := (pauseLaw c (f.stormLaw m.sender) (Set.Iic D₀)).toReal with hq
  have hqpos : 0 < q := by
    have hge := pauseLaw_Iic_ge_exp (c := c) (F := f.stormLaw m.sender) hD₀
    have hto := ENNReal.toReal_mono (measure_ne_top _ _) hge
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    exact lt_of_lt_of_le (Real.exp_pos _) hto
  have hq_eq : pauseLaw c (f.stormLaw m.sender) (Set.Iic D₀) = ENNReal.ofReal q :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hq_eq, ← ENNReal.ofReal_pow hqpos.le]
  congr 1
  unfold stormTruncRate
  rw [show -(-Real.log q / ℓ) * (k : ℝ) * ℓ = (k : ℝ) * Real.log q by field_simp,
    Real.exp_natCast_mul, Real.exp_log hqpos]

/-- Available storm-quiet length in cell `j`, capped by the next heavy-jump offset minus `Rtt`. -/
def stormAvailLen (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (D₀ : ℝ) (r : Fin R)
    (d : Draw H R) (j : ℕ) : ℝ :=
  max 0 (min (cellInc ℓ (d.mediumStorm m.sender) j)
    (((stormJumpOffset m ℓ M D₀ d j : ℕ) : ℝ) * ℓ - f.roundTrip m.sender (m.host r)))

theorem measurable_stormAvailLen (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (D₀ : ℝ)
    (r : Fin R) (j : ℕ) : Measurable (fun d : Draw H R => stormAvailLen m f ℓ M D₀ r d j) := by
  unfold stormAvailLen
  have h1 : Measurable fun d : Draw H R => cellInc ℓ (d.mediumStorm m.sender) j :=
    (measurable_cellInc_path ℓ j).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_mediumStorm)
  have h2 : Measurable fun d : Draw H R =>
      ((stormJumpOffset m ℓ M D₀ d j : ℕ) : ℝ) * ℓ - f.roundTrip m.sender (m.host r) :=
    ((measurable_from_top.comp (measurable_stormJumpOffset m ℓ M D₀ j)).mul measurable_const).sub
      measurable_const
  exact measurable_const.max (h1.min h2)

/-- Truncated end time of cell `j`'s storm firing window. -/
def stormEndTime (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (D₀ : ℝ) (r : Fin R)
    (d : Draw H R) (j : ℕ) : Time :=
  (j : ℝ) * ℓ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
    + stormAvailLen m f ℓ M D₀ r d j - 2 * Real.exp m.clockTolerance / m.rate

theorem measurable_stormEndTime (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (D₀ : ℝ)
    (r : Fin R) (j : ℕ) : Measurable (fun d : Draw H R => stormEndTime m f ℓ M D₀ r d j) := by
  unfold stormEndTime
  have hsp : Measurable fun d : Draw H R =>
      d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
    ((measurable_pi_apply (m.host r)).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul measurable_const
  exact ((measurable_const.add hsp).add (measurable_stormAvailLen m f ℓ M D₀ r j)).sub
    measurable_const

private theorem measurable_eval_countable_storm {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [Countable β] [MeasurableSingletonClass β]
    {f : α → β → γ} (hf : ∀ b, Measurable fun a => f a b)
    {g : α → β} (hg : Measurable g) : Measurable fun a => f a (g a) :=
  (measurable_from_prod_countable_left (f := fun p : α × β => f p.1 p.2) hf).comp
    (measurable_id.prodMk hg)

/-- End sample `K` of cell `j`'s storm firing window. -/
def stormEndSample (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (D₀ : ℝ) (r : Fin R)
    (d : Draw H R) (j : ℕ) : ℕ :=
  outSampleAfterM m f d r (stormEndTime m f ℓ M D₀ r d j) - 1

theorem measurable_stormEndSample (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (D₀ : ℝ)
    (r : Fin R) (j : ℕ) : Measurable (fun d : Draw H R => stormEndSample m f ℓ M D₀ r d j) :=
  (measurable_from_top (f := fun n : ℕ => n - 1)).comp
    (measurable_outSampleAfterM f r (measurable_stormEndTime m f ℓ M D₀ r j))

/-- Predicate that cell `j`'s heavy-jump storm firing window is active and nonempty. -/
def stormNonempty (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (D₀ : ℝ) (r : Fin R)
    (d : Draw H R) (j : ℕ) : Prop :=
  D₀ < cellInc ℓ (d.mediumStorm m.sender) j
    ∧ 0 < stormAvailLen m f ℓ M D₀ r d j
    ∧ 1 ≤ hostCutSample m f ℓ r d j
    ∧ d.outAtM f r (hostCutSample m f ℓ r d j) ≤ stormEndTime m f ℓ M D₀ r d j

theorem measurableSet_stormNonempty (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (D₀ : ℝ)
    (r : Fin R) (j : ℕ) : MeasurableSet {d : Draw H R | stormNonempty m f ℓ M D₀ r d j} := by
  have h1 : MeasurableSet {d : Draw H R | D₀ < cellInc ℓ (d.mediumStorm m.sender) j} :=
    measurableSet_lt measurable_const
      ((measurable_cellInc_path ℓ j).comp
        ((measurable_pi_apply m.sender).comp measurable_draw_mediumStorm))
  have h2 : MeasurableSet {d : Draw H R | 0 < stormAvailLen m f ℓ M D₀ r d j} :=
    measurableSet_lt measurable_const (measurable_stormAvailLen m f ℓ M D₀ r j)
  have h3 : MeasurableSet {d : Draw H R | 1 ≤ hostCutSample m f ℓ r d j} :=
    measurableSet_le measurable_const (measurable_hostCutSample m f ℓ r j)
  have h4 : MeasurableSet {d : Draw H R |
      d.outAtM f r (hostCutSample m f ℓ r d j) ≤ stormEndTime m f ℓ M D₀ r d j} :=
    measurableSet_le
      (measurable_eval_countable_storm (f := fun (d : Draw H R) (k : ℕ) => d.outAtM f r k)
        (fun k => measurable_outAtM f r k) (measurable_hostCutSample m f ℓ r j))
      (measurable_stormEndTime m f ℓ M D₀ r j)
  exact h1.inter (h2.inter (h3.inter h4))

/-- Storm firing window cost for cell `j`: `cellWindowCost` over `[kStart - 1, K]`. -/
def stormWindowCostSG [DecidableEq H] (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (D₀ : ℝ)
    (r : Fin R) (wM wD : ℝ) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (d : Draw H R) (j : ℕ) : ℝ≥0∞ := by
  classical
  exact @cellWindowCost wM wD (playsSG S G d r)
    (hostCutSample m f ℓ r d j) (stormEndSample m f ℓ M D₀ r d j)
    (stormNonempty m f ℓ M D₀ r d j) (Classical.propDecidable _)

theorem measurable_stormWindowCostSG [DecidableEq H] (m : Told H R) (f : Member m) (ℓ : ℝ)
    (M : ℕ) (D₀ : ℝ) (r : Fin R) (wM wD : ℝ) {S : Fin R → ℕ → Set (Draw H R)}
    {G : Fin R → ℕ → Draw H R → ℝ} (hSm : ∀ r k, MeasurableSet (S r k))
    (hGm : ∀ r k, Measurable (G r k)) (j : ℕ) :
    Measurable (fun d : Draw H R => stormWindowCostSG m f ℓ M D₀ r wM wD S G d j) := by
  classical
  unfold stormWindowCostSG cellWindowCost
  have hsumM : Measurable fun d : Draw H R =>
      ∑ k ∈ Finset.Ico (hostCutSample m f ℓ r d j) (stormEndSample m f ℓ M D₀ r d j + 1),
        (missedAt (playsSG S G d r) k : ℝ≥0∞) :=
    measurable_eval_countable_storm
      (f := fun (d : Draw H R) (ab : ℕ × ℕ) =>
        ∑ k ∈ Finset.Ico ab.1 (ab.2 + 1), (missedAt (playsSG S G d r) k : ℝ≥0∞))
      (fun ⟨a, b⟩ => Finset.measurable_sum (Finset.Ico a (b + 1)) fun k _ =>
        measurable_missedAt_SG_pub hSm hGm r k)
      ((measurable_hostCutSample m f ℓ r j).prodMk (measurable_stormEndSample m f ℓ M D₀ r j))
  have hsumD : Measurable fun d : Draw H R =>
      ∑ k ∈ Finset.Ico (hostCutSample m f ℓ r d j - 1) (stormEndSample m f ℓ M D₀ r d j),
        (discontinuityAt (playsSG S G d r) k : ℝ≥0∞) :=
    measurable_eval_countable_storm
      (f := fun (d : Draw H R) (ab : ℕ × ℕ) =>
        ∑ k ∈ Finset.Ico (ab.1 - 1) ab.2, (discontinuityAt (playsSG S G d r) k : ℝ≥0∞))
      (fun ⟨a, b⟩ => Finset.measurable_sum (Finset.Ico (a - 1) b) fun k _ =>
        measurable_discontinuityAt_SG_pub hSm hGm r k)
      ((measurable_hostCutSample m f ℓ r j).prodMk (measurable_stormEndSample m f ℓ M D₀ r j))
  exact Measurable.ite (measurableSet_stormNonempty m f ℓ M D₀ r j)
    ((measurable_const.mul hsumM).add (measurable_const.mul hsumD)) measurable_const

/-- Capped sum of storm firing window costs over `j ∈ Finset.range J`. -/
def stormCapSumSG [DecidableEq H] (m : Told H R) (f : Member m) (ℓ C_cap : ℝ) (M : ℕ) (D₀ : ℝ)
    (r : Fin R) (wM wD : ℝ) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (J : ℕ) (d : Draw H R) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range J, min (ENNReal.ofReal C_cap) (stormWindowCostSG m f ℓ M D₀ r wM wD S G d j)

theorem measurable_stormCapSumSG [DecidableEq H] (m : Told H R) (f : Member m) (ℓ C_cap : ℝ)
    (M : ℕ) (D₀ : ℝ) (r : Fin R) (wM wD : ℝ) {S : Fin R → ℕ → Set (Draw H R)}
    {G : Fin R → ℕ → Draw H R → ℝ} (hSm : ∀ r k, MeasurableSet (S r k))
    (hGm : ∀ r k, Measurable (G r k)) (J : ℕ) :
    Measurable (stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J) :=
  Finset.measurable_sum _ fun j _ =>
    measurable_const.min (measurable_stormWindowCostSG m f ℓ M D₀ r wM wD hSm hGm j)

/-- Disjointness of storm firing windows: `stormEndSample j₁ + 1 ≤ hostCutSample j₂ - 1`. -/
theorem disjoint_stormWindows {m : Told H R} {f : Member m} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {M : ℕ} {D₀ : ℝ} {r : Fin R} {d : Draw H R} (hd : d.Regular f)
    {j₁ j₂ : ℕ} (hlt : j₁ < j₂)
    (h₁ : stormNonempty m f ℓ M D₀ r d j₁) (h₂ : stormNonempty m f ℓ M D₀ r d j₂) :
    stormEndSample m f ℓ M D₀ r d j₁ + 1 ≤ hostCutSample m f ℓ r d j₂ - 1 := by
  set s := m.sender
  set h := m.host r
  have hoff : stormJumpOffset m ℓ M D₀ d j₁ ≤ j₂ - j₁ :=
    firstJumpOffset_le_of (by omega) (by
      have he : j₁ + (j₂ - j₁) = j₂ := by omega
      simpa [he] using h₂.1)
  have hav_pos : 0 < stormAvailLen m f ℓ M D₀ r d j₁ := h₁.2.1
  have hav_le : stormAvailLen m f ℓ M D₀ r d j₁
      ≤ ((stormJumpOffset m ℓ M D₀ d j₁ : ℕ) : ℝ) * ℓ - f.roundTrip s h := by
    unfold stormAvailLen at hav_pos ⊢
    have hmin_pos : 0 < min (cellInc ℓ (d.mediumStorm m.sender) j₁)
        (((stormJumpOffset m ℓ M D₀ d j₁ : ℕ) : ℝ) * ℓ - f.roundTrip s h) := by
      by_contra hle; rw [not_lt] at hle; rw [max_eq_left hle] at hav_pos; exact lt_irrefl 0 hav_pos
    rw [max_eq_right hmin_pos.le]
    exact min_le_right _ _
  have hcast : ((stormJumpOffset m ℓ M D₀ d j₁ : ℕ) : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) := by
    have h1 : ((stormJumpOffset m ℓ M D₀ d j₁ : ℕ) : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
      exact_mod_cast hoff
    rwa [Nat.cast_sub hlt.le] at h1
  have hδ_le : d.split s h * f.roundTrip s h ≤ f.roundTrip s h := by
    have := (hd.split_mem s h).2; nlinarith [f.roundTrip_pos s h]
  have hend_le : stormEndTime m f ℓ M D₀ r d j₁
      ≤ (j₂ : ℝ) * ℓ - 2 * (Real.exp m.clockTolerance / m.rate) := by
    unfold stormEndTime
    have h2e : 2 * Real.exp m.clockTolerance / m.rate
        = 2 * (Real.exp m.clockTolerance / m.rate) := by ring
    nlinarith
  have h1_le : d.outAt f r (hostCutSample m f ℓ r d j₁) ≤ stormEndTime m f ℓ M D₀ r d j₁ := by
    have := h₁.2.2.2; rwa [Draw.outAtM_eq hd] at this
  have hK1_le : d.outAt f r (stormEndSample m f ℓ M D₀ r d j₁)
      ≤ stormEndTime m f ℓ M D₀ r d j₁ :=
    (outSampleAfterM_bounds hd r h1_le).2.1
  have hk2_1 : 1 ≤ hostCutSample m f ℓ r d j₂ := h₂.2.2.1
  have hk2_ge : (j₂ : ℝ) * ℓ ≤ d.outAt f r (hostCutSample m f ℓ r d j₂) :=
    le_outAt_outSampleFromM hd r _
  have hstep2 := (hd.outAt_succ_sub_bounds r (hostCutSample m f ℓ r d j₂ - 1)).2
  rw [Nat.sub_add_cancel hk2_1] at hstep2
  have hexp_pos : 0 < Real.exp m.clockTolerance / m.rate := div_pos (Real.exp_pos _) m.rate_pos
  have hout_lt : d.outAt f r (stormEndSample m f ℓ M D₀ r d j₁)
      < d.outAt f r (hostCutSample m f ℓ r d j₂ - 1) := by linarith
  have hstrict : StrictMono (d.outAt f r) := fun a b hab =>
    hd.deviceTime_strict (some (m.device r)) _
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) m.rate_pos)
  have hidx_lt : stormEndSample m f ℓ M D₀ r d j₁ < hostCutSample m f ℓ r d j₂ - 1 :=
    hstrict.lt_iff_lt.mp hout_lt
  omega

/-- Every active storm window of cell `j` with `(j + M) * ℓ + Rtt ≤ T` lies strictly inside
`Finset.range (outSampleFromM m f d r T)`. -/
theorem stormEndSample_lt_horizon {m : Told H R} {f : Member m} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {M : ℕ} {D₀ : ℝ} {r : Fin R} {d : Draw H R} (hd : d.Regular f) {j : ℕ} {T : Time}
    (hT : ((j + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) ≤ T)
    (hne : stormNonempty m f ℓ M D₀ r d j) :
    stormEndSample m f ℓ M D₀ r d j < outSampleFromM m f d r T := by
  set s := m.sender
  set h := m.host r
  have h1_le : d.outAt f r (hostCutSample m f ℓ r d j) ≤ stormEndTime m f ℓ M D₀ r d j := by
    have := hne.2.2.2; rwa [Draw.outAtM_eq hd] at this
  have hK_le : d.outAt f r (stormEndSample m f ℓ M D₀ r d j) ≤ stormEndTime m f ℓ M D₀ r d j :=
    (outSampleAfterM_bounds hd r h1_le).2.1
  have hav_le : stormAvailLen m f ℓ M D₀ r d j ≤ (M : ℝ) * ℓ := by
    unfold stormAvailLen
    refine max_le (mul_nonneg (Nat.cast_nonneg M) hℓ.le) ((min_le_right _ _).trans ?_)
    have hm : ((stormJumpOffset m ℓ M D₀ d j : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast firstJumpOffset_le M _
    nlinarith [f.roundTrip_pos s h]
  have hδ_lt : d.split s h * f.roundTrip s h < f.roundTrip s h := by
    have := (hd.split_mem s h).2; nlinarith [f.roundTrip_pos s h]
  have hexp_pos : 0 < 2 * Real.exp m.clockTolerance / m.rate :=
    div_pos (mul_pos zero_lt_two (Real.exp_pos _)) m.rate_pos
  have hend_lt : stormEndTime m f ℓ M D₀ r d j < T := by
    unfold stormEndTime; push_cast at hT; linarith
  have hout_T : T ≤ d.outAt f r (outSampleFromM m f d r T) := le_outAt_outSampleFromM hd r T
  have hstrict : StrictMono (d.outAt f r) := fun a b hab =>
    hd.deviceTime_strict (some (m.device r)) _
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) m.rate_pos)
  exact hstrict.lt_iff_lt.mp (lt_of_le_of_lt hK_le (lt_of_lt_of_le hend_lt hout_T))

/-- **Disjointness of heavy-jump storm firing windows (`sum_stormWindowCostSG_le`):**
summing `stormWindowCostSG` over `j ∈ range J` counts each sample `k < outSampleFromM T`
at most once. -/
theorem sum_stormWindowCostSG_le [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} (D₀ : ℝ) (r : Fin R)
    (wM wD : ℝ) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    {J : ℕ} {T : Time} (hT : ((J + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) ≤ T) :
    ∑ j ∈ Finset.range J, stormWindowCostSG m f ℓ M D₀ r wM wD S G d j
      ≤ ENNReal.ofReal wM
          * ∑ k ∈ Finset.range (outSampleFromM m f d r T), (missedAt (playsSG S G d r) k : ℝ≥0∞)
        + ENNReal.ofReal wD
          * ∑ k ∈ Finset.range (outSampleFromM m f d r T),
              (discontinuityAt (playsSG S G d r) k : ℝ≥0∞) := by
  classical
  let act : Finset ℕ := (Finset.range J).filter (fun j => stormNonempty m f ℓ M D₀ r d j)
  let IM : ℕ → Finset ℕ := fun j =>
    Finset.Ico (hostCutSample m f ℓ r d j) (stormEndSample m f ℓ M D₀ r d j + 1)
  let ID : ℕ → Finset ℕ := fun j =>
    Finset.Ico (hostCutSample m f ℓ r d j - 1) (stormEndSample m f ℓ M D₀ r d j)
  have hdisj_all : ∀ j₁ ∈ act, ∀ j₂ ∈ act, j₁ ≠ j₂ →
      Disjoint (Finset.Ico (hostCutSample m f ℓ r d j₁ - 1) (stormEndSample m f ℓ M D₀ r d j₁ + 1))
        (Finset.Ico (hostCutSample m f ℓ r d j₂ - 1) (stormEndSample m f ℓ M D₀ r d j₂ + 1)) := by
    intro a ha b hb hab
    have hna := (Finset.mem_filter.mp ha).2
    have hnb := (Finset.mem_filter.mp hb).2
    rw [Finset.disjoint_left]
    intro k hka hkb
    rw [Finset.mem_Ico] at hka hkb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have := disjoint_stormWindows hℓ hd hlt hna hnb; omega
    · have := disjoint_stormWindows hℓ hd hgt hnb hna; omega
  have hdisjM : (act : Set ℕ).PairwiseDisjoint IM := fun a ha b hb hab =>
    (hdisj_all a ha b hb hab).mono
      (Finset.Ico_subset_Ico (Nat.sub_le _ _) le_rfl)
      (Finset.Ico_subset_Ico (Nat.sub_le _ _) le_rfl)
  have hdisjD : (act : Set ℕ).PairwiseDisjoint ID := fun a ha b hb hab =>
    (hdisj_all a ha b hb hab).mono
      (Finset.Ico_subset_Ico le_rfl (Nat.le_succ _))
      (Finset.Ico_subset_Ico le_rfl (Nat.le_succ _))
  have hsubM : act.biUnion IM ⊆ Finset.range (outSampleFromM m f d r T) := by
    intro k hk
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    have hmem := Finset.mem_filter.mp hj
    have hjlt : j < J := Finset.mem_range.mp hmem.1
    have hTj : ((j + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) ≤ T := by
      have h1 : ((j + M : ℕ) : ℝ) ≤ ((J + M : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hjlt.le M
      nlinarith
    have hlt := stormEndSample_lt_horizon hℓ hd hTj hmem.2
    exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hkj).2; omega)
  have hsubD : act.biUnion ID ⊆ Finset.range (outSampleFromM m f d r T) := by
    intro k hk
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    have hmem := Finset.mem_filter.mp hj
    have hjlt : j < J := Finset.mem_range.mp hmem.1
    have hTj : ((j + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) ≤ T := by
      have h1 : ((j + M : ℕ) : ℝ) ≤ ((J + M : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hjlt.le M
      nlinarith
    have hlt := stormEndSample_lt_horizon hℓ hd hTj hmem.2
    exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hkj).2; omega)
  have hsplit : ∑ j ∈ Finset.range J, stormWindowCostSG m f ℓ M D₀ r wM wD S G d j
      = ENNReal.ofReal wM * (∑ j ∈ act, ∑ k ∈ IM j, (missedAt (playsSG S G d r) k : ℝ≥0∞))
        + ENNReal.ofReal wD
          * (∑ j ∈ act, ∑ k ∈ ID j, (discontinuityAt (playsSG S G d r) k : ℝ≥0∞)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← Finset.sum_filter_of_ne (p := fun j => stormNonempty m f ℓ M D₀ r d j)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hfj := (Finset.mem_filter.mp hj).2
      unfold stormWindowCostSG cellWindowCost
      exact ite_eq_left hfj
    · intro j _ hne
      by_contra hnf
      exact hne (by unfold stormWindowCostSG cellWindowCost; exact ite_eq_right hnf)
  rw [hsplit, ← Finset.sum_biUnion hdisjM, ← Finset.sum_biUnion hdisjD]
  exact add_le_add (mul_le_mul_right (Finset.sum_le_sum_of_subset hsubM) _)
    (mul_le_mul_right (Finset.sum_le_sum_of_subset hsubD) _)

/-- Effective timing offset for the medium-storm stall inequality at grid step `ℓ`. -/
def stormStallOff (m : Told H R) (f : Member m) (u ℓ : ℝ) (r : Fin R) : ℝ :=
  Real.exp m.clockTolerance * ℓ
    + (Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance))
      * f.roundTrip m.sender (m.host r)

theorem stormStallOff_nonneg (m : Told H R) (f : Member m) {u ℓ : ℝ} (hu0 : 0 ≤ u) (hℓ : 0 ≤ ℓ)
    (r : Fin R) : 0 ≤ stormStallOff m f u ℓ r := by
  unfold stormStallOff
  have h1 : (1 - u) * Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance := by
    have he1 : Real.exp (-m.clockTolerance) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [m.clockTolerance_nonneg])
    have he2 : 1 ≤ Real.exp m.clockTolerance := Real.one_le_exp m.clockTolerance_nonneg
    nlinarith [Real.exp_pos (-m.clockTolerance)]
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le hℓ)
    (mul_nonneg (sub_nonneg.mpr h1) (f.roundTrip_pos _ _).le)

/-- Single-event per-second medium-storm stall rate curve for fixed `(ℓ, M, D₀)`:
counts heavy storm jumps `X > D₀` in a cell that are followed by no other heavy jump
for `(M - 1) * ℓ` seconds (`stormJumpOffset = M`), truncating availability at `M * ℓ - Rtt`. -/
def stormRateCurveFixed [DecidableEq H] (m : Told H R) (f : Member m) (wM wD u C_cap ℓ : ℝ)
    (M : ℕ) (D₀ : ℝ) (r : Fin R) (B : ℝ) : ℝ≥0∞ :=
  if m.host r = m.sender ∨ f.stormCoupling m.sender (m.host r) < 1 then 0
  else
    let c := Real.toNNReal (f.stormRate m.sender * ℓ)
    let lam := stormTruncRate m f ℓ D₀
    let Rtt := f.roundTrip m.sender (m.host r)
    ENNReal.ofReal (f.stormRate m.sender * Real.exp (-(c : ℝ))
        * Real.exp (-lam * ((M - 1 : ℕ) : ℝ) * ℓ))
      * ∫⁻ X in Set.Ioi D₀,
          eventStallCap m wM wD u C_cap B (stormStallOff m f u ℓ r)
            (max 0 (min X ((M : ℝ) * ℓ - Rtt)))
        ∂(f.stormLaw m.sender)

theorem stormRateCurveFixed_antitone [DecidableEq H] (m : Told H R) (f : Member m)
    {wM wD u C_cap ℓ : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1) (M : ℕ) (D₀ : ℝ)
    (r : Fin R) : Antitone (stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r) := by
  intro B₁ B₂ hB
  unfold stormRateCurveFixed
  split_ifs
  · exact le_rfl
  · refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun X _ => ?_) _
    exact min_le_min le_rfl (eventStall_antitone_B m hwM hwD hu1 _ _ hB)

/-- Deterministic per-speaker medium-storm primal floor value (minimized over `δ ∈ [0, Rtt]`
and `B ≥ 0`). -/
def stormFloorVal [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (D₀ : ℝ) (r : Fin R) : ℝ≥0∞ :=
  ⨅ δ ∈ Set.Icc (0 : ℝ) (f.roundTrip m.sender (m.host r)),
    ⨅ B ∈ Set.Ici (0 : ℝ),
      (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
        + stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r B)

theorem stormFloorVal_le_cap [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_cap C_lvl ℓ : ℝ} (hu1 : u < 1) (hℓ : 0 ≤ ℓ) (hu0 : 0 ≤ u)
    (M : ℕ) (D₀ : ℝ) (r : Fin R) :
    stormFloorVal m f c wM wD u C_cap C_lvl ℓ M D₀ r ≤ ENNReal.ofReal C_lvl := by
  set B₀ : ℝ := max (((M : ℝ) * ℓ + 1) * Real.exp (-m.clockTolerance)) 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (f.roundTrip m.sender (m.host r)) :=
    ⟨le_rfl, (f.roundTrip_pos _ _).le⟩
  refine (iInf₂_le (0 : ℝ) h0_mem).trans ((iInf₂_le B₀ hB₀).trans ?_)
  have hzero : stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r B₀ = 0 := by
    unfold stormRateCurveFixed
    split_ifs
    · rfl
    · have hvan : ∀ X : ℝ, eventStallCap m wM wD u C_cap B₀ (stormStallOff m f u ℓ r)
          (max 0 (min X ((M : ℝ) * ℓ - f.roundTrip m.sender (m.host r)))) = 0 := fun X => by
        unfold eventStallCap eventStall stallSampleCost eventExcess
        have hL_le : max 0 (min X ((M : ℝ) * ℓ - f.roundTrip m.sender (m.host r)))
            ≤ (M : ℝ) * ℓ :=
          max_le (mul_nonneg (Nat.cast_nonneg M) hℓ)
            ((min_le_right _ _).trans (by linarith [f.roundTrip_pos m.sender (m.host r)]))
        have h1 : (1 - u) * Real.exp (-m.clockTolerance)
              * max 0 (min X ((M : ℝ) * ℓ - f.roundTrip m.sender (m.host r)))
            ≤ (M : ℝ) * ℓ := by
          have he : Real.exp (-m.clockTolerance) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [m.clockTolerance_nonneg])
          have h1u : 1 - u ≤ 1 := by linarith
          have hfac : (1 - u) * Real.exp (-m.clockTolerance) ≤ 1 := by
            nlinarith [Real.exp_pos (-m.clockTolerance)]
          have hL0 : 0 ≤ max 0 (min X ((M : ℝ) * ℓ - f.roundTrip m.sender (m.host r))) :=
            le_max_left _ _
          nlinarith
        have h2 : (M : ℝ) * ℓ + 1 ≤ Real.exp m.clockTolerance * B₀ := by
          have hB1 : ((M : ℝ) * ℓ + 1) * Real.exp (-m.clockTolerance) ≤ B₀ := le_max_left _ _
          have hmul := mul_le_mul_of_nonneg_left hB1 (Real.exp_pos m.clockTolerance).le
          have hcan : Real.exp m.clockTolerance * (((M : ℝ) * ℓ + 1) * Real.exp (-m.clockTolerance))
              = (M : ℝ) * ℓ + 1 := by
            calc _ = ((M : ℝ) * ℓ + 1)
                    * (Real.exp m.clockTolerance * Real.exp (-m.clockTolerance)) := by ring
              _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          linarith
        have hoff0 := stormStallOff_nonneg m f hu0 hℓ r
        have h3 : 0 < 3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance) := by
          have : 0 < 1 - u := sub_pos.mpr hu1; positivity
        have hex : m.rate * ((1 - u) * Real.exp (-m.clockTolerance)
              * max 0 (min X ((M : ℝ) * ℓ - f.roundTrip m.sender (m.host r)))
            - Real.exp m.clockTolerance * B₀ - stormStallOff m f u ℓ r)
            - (3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance)) ≤ 0 := by
          nlinarith [m.rate_pos]
        rw [ite_eq_right (not_lt.mpr hex), ENNReal.ofReal_zero, min_eq_right zero_le]
      simp_rw [hvan, lintegral_zero, mul_zero]
  rw [hzero, add_zero]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- Under `Prior`, `d.mediumStorm h` is almost surely `Tame` (and `{d | Tame (d.mediumStorm h)}`
is measurable). -/
theorem measurableSet_mediumStorm_tame (h : H) :
    MeasurableSet {d : Draw H R | Tame (d.mediumStorm h)} := by
  have hmS : ∀ t, Measurable fun d : Draw H R => d.mediumStorm h t := fun t =>
    (measurable_pi_apply t).comp ((measurable_pi_apply h).comp measurable_draw_mediumStorm)
  have heq : {d : Draw H R | Tame (d.mediumStorm h)}
      = ⋃ B : ℕ, ⋂ n : ℕ,
          {d : Draw H R | d.mediumStorm h 0 - d.mediumStorm h (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)} := by
    ext d; simp [Tame]
  rw [heq]
  exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
    measurableSet_le (((hmS 0).sub (hmS (-(n : ℝ)))).sub measurable_const) measurable_const

theorem ae_mediumStorm_tame [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (h : H) :
    P (D ⁻¹' {d : Draw H R | Tame (d.mediumStorm h)}ᶜ) = 0 := by
  have _ := hD.prob
  have hm := hD.aemeasurable
  have hSm := measurableSet_mediumStorm_tame (R := R) h
  rw [← Measure.map_apply_of_aemeasurable hm hSm.compl,
    hD.map_draw_eq (canonicalDraw_prior m f),
    Measure.map_apply_of_aemeasurable (canonicalDraw_prior m f).aemeasurable hSm.compl]
  have h_empty : canonicalDraw (H := H) (R := R) f ⁻¹'
      {d : Draw H R | Tame (d.mediumStorm h)}ᶜ = ∅ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact GenerativeWorld.tamePath_tame (y (.mediumStorm h))
  rw [h_empty, measure_empty]

/-- Helper 1: pointwise spliced storm window lower bound for fixed `(d₁, d₂)`. -/
private theorem stormCell_pointwise_le [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {u wM wD C_cap ℓ D₀ : ℝ} {M : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    (hℓ : 0 < ℓ) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hcoup : 1 ≤ f.stormCoupling m.sender (m.host r))
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hNok : ∀ d (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
      ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    (j : ℕ) {d₁ d₂ : Draw H R} (hr₁ : d₁.Regular f) (hs₁ : d₁.Shaped f) (hs₂ : d₂.Shaped f)
    (hN₁ : d₁ ∉ N) (hA₁ : d₁ ∈ readyHostSet S m f ℓ r j)
    (hNs : spliceMediumStorm m.sender ((j : ℝ) * ℓ) d₁ d₂ ∉ N)
    (htame' : Tame ((spliceMediumStorm m.sender ((j : ℝ) * ℓ) d₁ d₂).mediumStorm m.sender))
    (hD0 : D₀ < cellInc ℓ (d₂.mediumStorm m.sender) j)
    (hoffM : M - 1 < stormJumpOffset m ℓ M D₀ d₂ j) :
    eventStallCap m wM wD u C_cap (bufHostAt G m f ℓ r j d₁) (stormStallOff m f u ℓ r)
        (max 0 (min (cellInc ℓ (d₂.mediumStorm m.sender) j)
          ((M : ℝ) * ℓ - f.roundTrip m.sender (m.host r))))
      ≤ min (ENNReal.ofReal C_cap)
          (stormWindowCostSG m f ℓ M D₀ r wM wD S G
            (spliceMediumStorm m.sender ((j : ℝ) * ℓ) d₁ d₂) j) := by
  classical
  set θ : Time := (j : ℝ) * ℓ
  set s := m.sender
  set h := m.host r
  set Rtt := f.roundTrip s h
  set d' := spliceMediumStorm s θ d₁ d₂
  have hθ0 : 0 ≤ θ := mul_nonneg (Nat.cast_nonneg j) hℓ.le
  have hd' : d'.Regular f := regular_spliceMediumStorm hr₁ s θ
  have hs' : d'.Shaped f := shaped_spliceMediumStorm hs₁ hs₂ s hθ0
  have hinc_eq : ∀ k : ℕ, j ≤ k →
      cellInc ℓ (d'.mediumStorm s) k = cellInc ℓ (d₂.mediumStorm s) k := fun k hk => by
    unfold cellInc d' spliceMediumStorm splicePath
    have h1 : ¬ ((k + 1 : ℕ) : ℝ) * ℓ < θ := not_lt.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ k + 1)) hℓ.le)
    have h2 : ¬ (k : ℝ) * ℓ < θ := not_lt.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hℓ.le)
    simp only [↓reduceIte, h1, h2]
    ring
  have hoff_M : stormJumpOffset m ℓ M D₀ d' j = M := by
    have heq : stormJumpOffset m ℓ M D₀ d' j = stormJumpOffset m ℓ M D₀ d₂ j := by
      unfold stormJumpOffset
      congr 1; funext k; rw [hinc_eq (j + k) (Nat.le_add_right j k)]
    have hle : stormJumpOffset m ℓ M D₀ d' j ≤ M := firstJumpOffset_le M _
    omega
  have hav_eq : stormAvailLen m f ℓ M D₀ r d' j
      = max 0 (min (cellInc ℓ (d₂.mediumStorm s) j) ((M : ℝ) * ℓ - Rtt)) := by
    unfold stormAvailLen; rw [hinc_eq j le_rfl, hoff_M]
  rw [← hav_eq]
  by_cases hav0 : stormAvailLen m f ℓ M D₀ r d' j ≤ 0
  · unfold eventStallCap
    rw [eventStall_zero_of_L_nonpos m hu1 (bufHostAt_nonneg G m f ℓ r j d₁)
      (stormStallOff_nonneg m f hu0 hℓ.le r) hav0, min_eq_right zero_le]
    exact zero_le
  have hav_pos : 0 < stormAvailLen m f ℓ M D₀ r d' j := not_le.mp hav0
  have hcap0 : d'.captureAt f (m.devBlockSize none - 1) < θ + ℓ := by
    have h1 := hA₁.1; rw [Draw.captureAtM_eq hr₁] at h1
    change d₁.captureAt f (m.devBlockSize none - 1) < θ + ℓ; push_cast at h1; linarith
  have hout0 : d'.outAt f r 0 < θ := by
    have h1 := hA₁.2.1; rw [Draw.outAtM_eq hr₁] at h1; exact h1
  have hk1 : 1 ≤ hostCutSample m f ℓ r d₁ j := (outSampleFromM_bounds hr₁ r hout0).1
  have hprev : σ.plays (drawWorld m f hex d' hd') lookahead r (outSampleFromM m f d' r θ - 1)
      = some (G r (hostCutSample m f ℓ r d₁ j - 1) d₁) := by
    have hk_lt : hostCutSample m f ℓ r d₁ j - 1 < outSampleFromM m f d₁ r θ :=
      show hostCutSample m f ℓ r d₁ j - 1 < hostCutSample m f ℓ r d₁ j by omega
    have heq_spl := plays_eq_before_outSampleFromM_spliceMediumStorm (d₂ := d₂) hex hr₁ σ lookahead
      s θ hk_lt
    have heq1 := (hNok d₁ hr₁ hs₁ hN₁).1 r (hostCutSample m f ℓ r d₁ j - 1)
    change σ.plays (drawWorld m f hex d' hd') lookahead r (hostCutSample m f ℓ r d₁ j - 1) = _
    rw [heq_spl, heq1]; simp [playsSG, hA₁.2.2]
  have hquiet : ∀ u' q a, θ + ℓ ≤ u' →
      (drawWorld m f hex d' hd').network.deliver s h u' q = some a →
      θ + cellInc ℓ (d'.mediumStorm s) j + d'.split s h * Rtt ≤ a := fun u' q a hu' ha =>
    quiet_of_mediumStorm hex hd' hs' htame' hcoup hℓ j (by push_cast; linarith) ha
  have hδ_le : d'.split s h * Rtt ≤ Rtt := by
    have := (hd'.split_mem s h).2; nlinarith [f.roundTrip_pos s h]
  have hδ_nn : 0 ≤ d'.split s h * Rtt :=
    mul_nonneg (hd'.split_mem s h).1.le (f.roundTrip_pos s h).le
  have he_le : θ + d'.split s h * Rtt + stormAvailLen m f ℓ M D₀ r d' j
        - 2 * Real.exp m.clockTolerance / m.rate
      ≤ θ + cellInc ℓ (d'.mediumStorm s) j + d'.split s h * Rtt := by
    have h1 : stormAvailLen m f ℓ M D₀ r d' j ≤ cellInc ℓ (d'.mediumStorm s) j := by
      unfold stormAvailLen at hav_pos ⊢
      have hmp : 0 < min (cellInc ℓ (d'.mediumStorm s) j)
          (((stormJumpOffset m ℓ M D₀ d' j : ℕ) : ℝ) * ℓ - Rtt) := by
        by_contra hle; rw [not_lt] at hle; rw [max_eq_left hle] at hav_pos
        exact lt_irrefl 0 hav_pos
      rw [max_eq_right hmp.le]; exact min_le_left _ _
    have h2 : 0 < 2 * Real.exp m.clockTolerance / m.rate :=
      div_pos (mul_pos zero_lt_two (Real.exp_pos _)) m.rate_pos
    linarith
  have hoff_le : Real.exp m.clockTolerance * ℓ
        + (Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance))
          * (θ + d'.split s h * Rtt - θ) ≤ stormStallOff m f u ℓ r := by
    have hdiff_nn : 0 ≤ Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance) := by
      have he1 : Real.exp (-m.clockTolerance) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [m.clockTolerance_nonneg])
      have he2 : 1 ≤ Real.exp m.clockTolerance := Real.one_le_exp m.clockTolerance_nonneg
      nlinarith [Real.exp_pos (-m.clockTolerance)]
    unfold stormStallOff
    rw [show θ + d'.split s h * Rtt - θ = d'.split s h * Rtt by ring]
    nlinarith
  have hst := eventStall_le_cellWindowCost hex hd' σ lookahead hframes hr hu0 hu1
    (hNok d' hd' hs' hNs).2 hwM hwD hℓ.le (by linarith) hcap0 hout0 hquiet he_le hoff_le hprev
  dsimp only at hst
  refine le_min (min_le_left _ _) ((min_le_right _ _).trans (hst.trans_eq ?_))
  have hplays_eq : σ.plays (drawWorld m f hex d' hd') lookahead r = playsSG S G d' r :=
    funext fun k => (hNok d' hd' hs' hNs).1 r k
  have hD0' : D₀ < cellInc ℓ (d'.mediumStorm s) j := by rw [hinc_eq j le_rfl]; exact hD0
  have hne_iff : (d'.outAt f r (outSampleFromM m f d' r θ)
        ≤ θ + d'.split s h * Rtt + stormAvailLen m f ℓ M D₀ r d' j
            - 2 * Real.exp m.clockTolerance / m.rate)
      ↔ stormNonempty m f ℓ M D₀ r d' j := by
    unfold stormNonempty stormEndTime hostCutSample
    rw [Draw.outAtM_eq hd']
    exact ⟨fun hle => ⟨hD0', hav_pos, hk1, hle⟩, fun h => h.2.2.2⟩
  unfold stormWindowCostSG cellWindowCost stormEndSample stormEndTime hostCutSample
  rw [hplays_eq]
  by_cases hne : d'.outAt f r (outSampleFromM m f d' r θ)
      ≤ θ + d'.split s h * Rtt + stormAvailLen m f ℓ M D₀ r d' j
          - 2 * Real.exp m.clockTolerance / m.rate
  · rw [ite_eq_left hne, ite_eq_left (hne_iff.mp hne)]
  · rw [ite_eq_right hne, ite_eq_right (mt hne_iff.mpr hne)]

/-- Helper 2: independent 2-block expectation of the single-event storm lower bound. -/
private theorem stormCell_indep_expectation_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {u wM wD C_cap ℓ D₀ : ℝ} {M : ℕ}
    (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hℓ : 0 < ℓ) (hM : 2 ≤ M) (hD₀ : 0 ≤ D₀)
    {r : Fin R} (hr : m.host r ≠ m.sender) (hcoup : 1 ≤ f.stormCoupling m.sender (m.host r))
    (j : ℕ) (B : ℝ) :
    ENNReal.ofReal ℓ * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r B
      ≤ ∫⁻ ω₂, ({ω | D₀ < cellInc ℓ ((D ω).mediumStorm m.sender) j
            ∧ M - 1 < stormJumpOffset m ℓ M D₀ (D ω) j}).indicator
          (fun ω => eventStallCap m wM wD u C_cap B (stormStallOff m f u ℓ r)
            (max 0 (min (cellInc ℓ ((D ω).mediumStorm m.sender) j)
              ((M : ℝ) * ℓ - f.roundTrip m.sender (m.host r))))) ω₂ ∂P := by
  classical
  have _ := hD.prob
  have _ := f.stormLaw_prob m.sender
  set s := m.sender
  set Rtt := f.roundTrip s (m.host r)
  set off := stormStallOff m f u ℓ r
  set c := Real.toNNReal (f.stormRate s * ℓ)
  set lam := stormTruncRate m f ℓ D₀
  let φ : ℝ → ℝ≥0∞ := fun x =>
    if D₀ < x then eventStallCap m wM wD u C_cap B off (max 0 (min x ((M : ℝ) * ℓ - Rtt))) else 0
  have hφ_m : Measurable φ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((eventStallCap_mono_L m hwM hwD hu1 C_cap B off).measurable.comp
        (measurable_const.max (measurable_id.min measurable_const))) measurable_const
  let F_set : Set Ω := {ω₂ | M - 1 < stormJumpOffset m ℓ M D₀ (D ω₂) j}
  have hE_law := hD.mediumStorm_law s
  let t : Fin (M + 1) → Time := fun i => ((j + (i : ℕ) : ℕ) : ℝ) * ℓ
  have hmono_t : Monotone t := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hab j) hℓ.le
  have hi_M := hE_law.increments M t hmono_t
  let inc : Fin M → Ω → ℝ := fun i ω =>
    (D ω).mediumStorm s (t i.succ) - (D ω).mediumStorm s (t i.castSucc)
  have hinc_aem : ∀ i : Fin M, AEMeasurable (inc i) P := fun i =>
    (hE_law.law (t i.castSucc) (t i.succ) (hmono_t (Fin.castSucc_le_succ i))).aemeasurable
  let idx0 : Fin M := ⟨0, by omega⟩
  let S0 : Finset (Fin M) := {idx0}
  let S1 : Finset (Fin M) := Finset.univ.erase idx0
  have hind_ST := hi_M.indepFun_finset₀ S0 S1 (by simp [S0, S1]) hinc_aem
  let ψ0 : (S0 → ℝ) → ℝ≥0∞ := fun v => φ (v ⟨idx0, Finset.mem_singleton_self _⟩)
  let ψ1 : (S1 → ℝ) → ℝ≥0∞ :=
    (Set.pi Set.univ fun _ : S1 => Set.Iic D₀).indicator (fun _ => (1 : ℝ≥0∞))
  have hψ0_m : Measurable ψ0 := hφ_m.comp (measurable_pi_apply _)
  have hψ1_m : Measurable ψ1 :=
    measurable_const.indicator (MeasurableSet.univ_pi fun _ => measurableSet_Iic)
  have hind_φψ := hind_ST.comp hψ0_m hψ1_m
  have hX0_eq : ∀ ω, cellInc ℓ ((D ω).mediumStorm s) j = inc idx0 ω := fun ω => by
    unfold cellInc inc; dsimp only [t, idx0, Fin.val_succ, Fin.val_castSucc]; simp
  have hF_ind : ∀ ω, F_set.indicator (fun _ => (1 : ℝ≥0∞)) ω = ψ1 (fun i : S1 => inc i.1 ω) := by
    intro ω
    have hiff : ω ∈ F_set ↔ ∀ i : S1, inc i.1 ω ≤ D₀ := by
      simp only [F_set, Set.mem_ofPred_eq, stormJumpOffset]
      rw [show (M - 1 < firstJumpOffset M fun k => D₀ < cellInc ℓ ((D ω).mediumStorm s) (j + k))
          ↔ ∀ k ∈ Finset.Ico 1 M, ¬ D₀ < cellInc ℓ ((D ω).mediumStorm s) (j + k) by
        constructor
        · intro hlt k hk hpos
          have hle := firstJumpOffset_le_of (M := M) (P := fun k' =>
            D₀ < cellInc ℓ ((D ω).mediumStorm s) (j + k')) (Finset.mem_Ico.mp hk).1 hpos
          have := (Finset.mem_Ico.mp hk).2; omega
        · intro hall
          by_contra hle; rw [not_lt] at hle
          have hltM : firstJumpOffset M
              (fun k => D₀ < cellInc ℓ ((D ω).mediumStorm s) (j + k)) < M := by omega
          have h1 : 1 ≤ firstJumpOffset M
              (fun k => D₀ < cellInc ℓ ((D ω).mediumStorm s) (j + k)) :=
            firstJumpOffset_ge_one (by omega) _
          unfold firstJumpOffset at hltM hle h1
          split_ifs at hltM hle h1 with hex
          · exact hall (Nat.find hex) (Finset.mem_Ico.mpr ⟨h1, hltM⟩) (Nat.find_spec hex).2
          · omega]
      constructor
      · intro hall i
        have hi1 : 1 ≤ (i.1 : ℕ) := by
          have hne : i.1 ≠ idx0 := (Finset.mem_erase.mp i.2).1
          have : (i.1 : ℕ) ≠ 0 := fun h0 => hne (Fin.ext h0)
          omega
        have h1 := hall (i.1 : ℕ) (Finset.mem_Ico.mpr ⟨hi1, i.1.isLt⟩)
        rw [not_lt] at h1
        have hsub : cellInc ℓ ((D ω).mediumStorm s) (j + (i.1 : ℕ)) = inc i.1 ω := by
          unfold cellInc inc; dsimp only [t, Fin.val_succ, Fin.val_castSucc]
          rw [show j + (i.1 : ℕ) + 1 = j + ((i.1 : ℕ) + 1) by omega]
        rwa [← hsub]
      · intro hall k hk
        rw [not_lt]
        have hk1 := (Finset.mem_Ico.mp hk).1
        have hkM := (Finset.mem_Ico.mp hk).2
        have hmem : (⟨k, hkM⟩ : Fin M) ∈ S1 :=
          Finset.mem_erase.mpr ⟨fun h0 => by
            have := congrArg Fin.val h0; dsimp only [idx0] at this; omega,
            Finset.mem_univ _⟩
        have h1 := hall ⟨⟨k, hkM⟩, hmem⟩
        have hsub : cellInc ℓ ((D ω).mediumStorm s) (j + k) = inc ⟨k, hkM⟩ ω := by
          unfold cellInc inc; dsimp only [t, Fin.val_succ, Fin.val_castSucc]
          rw [show j + k + 1 = j + (k + 1) by omega]
        rwa [hsub]
    by_cases hmem : ω ∈ F_set
    · rw [Set.indicator_of_mem hmem]
      exact (Set.indicator_of_mem (Set.mem_univ_pi.mpr fun i =>
        Set.mem_Iic.mpr (hiff.mp hmem i)) (fun _ : S1 → ℝ => (1 : ℝ≥0∞))).symm
    · rw [Set.indicator_of_notMem hmem]
      exact (Set.indicator_of_notMem (fun hp =>
        hmem (hiff.mpr fun i => Set.mem_Iic.mp (Set.mem_univ_pi.mp hp i)))
        (fun _ : S1 → ℝ => (1 : ℝ≥0∞))).symm
  have hcongr_int : (∫⁻ ω₂, ({ω | D₀ < cellInc ℓ ((D ω).mediumStorm s) j
          ∧ M - 1 < stormJumpOffset m ℓ M D₀ (D ω) j}).indicator
        (fun ω => eventStallCap m wM wD u C_cap B off
          (max 0 (min (cellInc ℓ ((D ω).mediumStorm s) j) ((M : ℝ) * ℓ - Rtt)))) ω₂ ∂P)
      = ∫⁻ ω, (ψ0 fun i => inc i.1 ω) * (ψ1 fun i => inc i.1 ω) ∂P := by
    refine lintegral_congr fun ω => ?_
    rw [← hF_ind ω]; dsimp only [ψ0]; rw [← hX0_eq ω]
    by_cases h1 : D₀ < cellInc ℓ ((D ω).mediumStorm s) j <;>
    by_cases h2 : M - 1 < stormJumpOffset m ℓ M D₀ (D ω) j <;> simp [φ, F_set, h1, h2]
  have hae_v0 : AEMeasurable (fun ω (i : S0) => inc i.1 ω) P :=
    AEMeasurable.of_eval fun i => hinc_aem i.1
  have hae_v1 : AEMeasurable (fun ω (i : S1) => inc i.1 ω) P :=
    AEMeasurable.of_eval fun i => hinc_aem i.1
  have hprod_indep : (∫⁻ ω, (ψ0 fun i => inc i.1 ω) * (ψ1 fun i => inc i.1 ω) ∂P)
      = (∫⁻ ω, ψ0 (fun i => inc i.1 ω) ∂P) * (∫⁻ ω, ψ1 (fun i => inc i.1 ω) ∂P) :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
      (hψ0_m.comp_aemeasurable hae_v0) (hψ1_m.comp_aemeasurable hae_v1) hind_φψ
  rw [hcongr_int, hprod_indep]
  have hX0_law := hE_law.law (t idx0.castSucc) (t idx0.succ) (hmono_t (Fin.castSucc_le_succ idx0))
  have hdt0 : t idx0.succ - t idx0.castSucc = ℓ := by
    dsimp only [t, idx0, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  rw [hdt0] at hX0_law
  have hf1_ge : ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ))
        * (∫⁻ x in Set.Ioi D₀, eventStallCap m wM wD u C_cap B off
            (max 0 (min x ((M : ℝ) * ℓ - Rtt))) ∂(f.stormLaw s))
      ≤ ∫⁻ ω, ψ0 (fun i => inc i.1 ω) ∂P := by
    change _ ≤ ∫⁻ ω, φ (inc idx0 ω) ∂P
    rw [← lintegral_map' hφ_m.aemeasurable hX0_law.aemeasurable, hX0_law.map_eq]
    refine (lintegral_pauseLaw_Ioi_ge_one_above c D₀ _).trans_eq ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : D₀ < x
    · simp [φ, hx]
    · simp [φ, hx]
  have hf2_eq : (∫⁻ ω, ψ1 (fun i => inc i.1 ω) ∂P)
      = ENNReal.ofReal (Real.exp (-lam * ((M - 1 : ℕ) : ℝ) * ℓ)) := by
    have hcongr2 : (∫⁻ ω, ψ1 (fun i => inc i.1 ω) ∂P) = ∫⁻ ω, F_set.indicator 1 ω ∂P :=
      lintegral_congr fun ω => (hF_ind ω).symm
    rw [hcongr2]
    have hF_m : NullMeasurableSet F_set P :=
      ((measurable_stormJumpOffset m ℓ M D₀ j).comp_aemeasurable hD.aemeasurable).nullMeasurable
        measurableSet_Ioi
    rw [lintegral_indicator_one₀ hF_m]
    exact surv_stormJumpOffset hD hℓ hD₀ j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hc_coe : (c : ℝ) = f.stormRate s * ℓ :=
    Real.coe_toNNReal _ (mul_nonneg (f.stormRate_nonneg s) hℓ.le)
  have hcurve_eq : ENNReal.ofReal ℓ * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r B
      = (ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ))
          * ∫⁻ x in Set.Ioi D₀, eventStallCap m wM wD u C_cap B off
              (max 0 (min x ((M : ℝ) * ℓ - Rtt))) ∂(f.stormLaw s))
        * ENNReal.ofReal (Real.exp (-lam * ((M - 1 : ℕ) : ℝ) * ℓ)) := by
    unfold stormRateCurveFixed
    rw [ite_eq_right (show ¬ (m.host r = m.sender ∨ f.stormCoupling m.sender (m.host r) < 1) by
      intro ho; rcases ho with h1 | h2; exact hr h1; linarith)]
    dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul hℓ.le,
      mul_assoc (ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ))),
      mul_comm (∫⁻ x in Set.Ioi D₀, _ ∂(f.stormLaw s)),
      ← mul_assoc (ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ))),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le c.coe_nonneg)]
    congr 2; rw [hc_coe]; ring
  rw [hcurve_eq, hf2_eq]
  exact mul_le_mul_left hf1_ge _

open Classical in
/-- **Per-cell spliced expectation bound (`lintegral_stormCap_cell_ge`):**
for any cell `j`, the expected capped storm window cost dominates the expected ready-cell
`ℓ * stormRateCurveFixed` evaluated at the pre-storm buffer `bufHostAt`. -/
theorem lintegral_stormCap_cell_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {u wM wD C_cap ℓ D₀ : ℝ} {M : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    (hℓ : 0 < ℓ) (hM : 2 ≤ M) (hD₀ : 0 ≤ D₀) (r : Fin R)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ d (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
      ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    (j : ℕ) :
    ∫⁻ ω, (if D ω ∈ readyHostSet S m f ℓ r j then
        ENNReal.ofReal ℓ
          * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r (bufHostAt G m f ℓ r j (D ω))
      else 0) ∂P
      ≤ ∫⁻ ω, min (ENNReal.ofReal C_cap)
          (stormWindowCostSG m f ℓ M D₀ r wM wD S G (D ω) j) ∂P := by
  by_cases hskip : m.host r = m.sender ∨ f.stormCoupling m.sender (m.host r) < 1
  · have hzero : ∀ B, stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r B = 0 := fun B => by
      unfold stormRateCurveFixed; exact ite_eq_left hskip
    simp_rw [hzero, mul_zero, ite_self, lintegral_zero]; exact zero_le
  obtain ⟨hr, hcoup_lt⟩ := not_or.mp hskip
  have hcoup : 1 ≤ f.stormCoupling m.sender (m.host r) := not_lt.mp hcoup_lt
  have _ := hD.prob
  have hm := hD.aemeasurable
  set θ : Time := (j : ℝ) * ℓ
  have hθ0 : 0 ≤ θ := mul_nonneg (Nat.cast_nonneg j) hℓ.le
  set s := m.sender
  have hW_meas : Measurable fun d : Draw H R =>
      min (ENNReal.ofReal C_cap) (stormWindowCostSG m f ℓ M D₀ r wM wD S G d j) :=
    measurable_const.min (measurable_stormWindowCostSG m f ℓ M D₀ r wM wD hSm hGm j)
  have hmap_prod : (P.prod P).map (fun p : Ω × Ω => spliceMediumStorm s θ (D p.1) (D p.2))
      = P.map D := map_spliceMediumStorm hD s hθ0
  have hspl_aem : AEMeasurable (fun p : Ω × Ω => spliceMediumStorm s θ (D p.1) (D p.2))
      (P.prod P) :=
    (measurable_spliceMediumStorm s θ).comp_aemeasurable (hm.prodMap hm)
  have hW_spl_aem : AEMeasurable (fun p : Ω × Ω =>
      min (ENNReal.ofReal C_cap)
        (stormWindowCostSG m f ℓ M D₀ r wM wD S G (spliceMediumStorm s θ (D p.1) (D p.2)) j))
      (P.prod P) := hW_meas.comp_aemeasurable hspl_aem
  have hRHS_eq : ∫⁻ ω, min (ENNReal.ofReal C_cap)
        (stormWindowCostSG m f ℓ M D₀ r wM wD S G (D ω) j) ∂P
      = ∫⁻ ω₁, (∫⁻ ω₂, min (ENNReal.ofReal C_cap)
          (stormWindowCostSG m f ℓ M D₀ r wM wD S G
            (spliceMediumStorm s θ (D ω₁) (D ω₂)) j) ∂P) ∂P := by
    rw [← lintegral_map' hW_meas.aemeasurable hm, ← hmap_prod,
      lintegral_map' hW_meas.aemeasurable hspl_aem, lintegral_prod _ hW_spl_aem]
  rw [hRHS_eq]
  set N_bad : Set (Draw H R) := N ∪ {d : Draw H R | Tame (d.mediumStorm s)}ᶜ
  have hNbm : MeasurableSet N_bad := hNm.union (measurableSet_mediumStorm_tame s).compl
  have hNb0 : P (D ⁻¹' N_bad) = 0 := by
    refine le_antisymm ?_ zero_le
    dsimp only [N_bad]
    rw [Set.preimage_union]
    calc P (D ⁻¹' N ∪ D ⁻¹' {d : Draw H R | Tame (d.mediumStorm s)}ᶜ)
        ≤ P (D ⁻¹' N) + P (D ⁻¹' {d : Draw H R | Tame (d.mediumStorm s)}ᶜ) := measure_union_le _ _
      _ = 0 := by rw [hN0, ae_mediumStorm_tame hD s, add_zero]
  have hae_spl : ∀ᵐ p : Ω × Ω ∂(P.prod P), spliceMediumStorm s θ (D p.1) (D p.2) ∉ N_bad := by
    rw [ae_iff]
    have hpre : {p : Ω × Ω | ¬ spliceMediumStorm s θ (D p.1) (D p.2) ∉ N_bad}
        = (fun p : Ω × Ω => spliceMediumStorm s θ (D p.1) (D p.2)) ⁻¹' N_bad := by ext p; simp
    rw [hpre, ← Measure.map_apply_of_aemeasurable hspl_aem hNbm,
      hmap_prod, Measure.map_apply_of_aemeasurable hm hNbm]
    exact hNb0
  have hae_ω₁_spl := Measure.ae_ae_of_ae_prod hae_spl
  have hae_N₁ : ∀ᵐ ω₁ ∂P, D ω₁ ∉ N := by
    rw [ae_iff]; rw [show {ω | ¬ D ω ∉ N} = D ⁻¹' N by ext ω; simp]; exact hN0
  refine lintegral_mono_ae ?_
  filter_upwards [hD.ae_regular, hae_N₁, hae_ω₁_spl] with ω₁ hr₁ hN₁ hae₂
  by_cases hA₁ : D ω₁ ∈ readyHostSet S m f ℓ r j
  · rw [ite_eq_left hA₁]
    refine (stormCell_indep_expectation_ge hD hu1 hwM hwD hℓ hM hD₀ hr hcoup j
      (bufHostAt G m f ℓ r j (D ω₁))).trans (lintegral_mono_ae ?_)
    filter_upwards [hae₂] with ω₂ hNbad
    by_cases hE : D₀ < cellInc ℓ ((D ω₂).mediumStorm s) j
        ∧ M - 1 < stormJumpOffset m ℓ M D₀ (D ω₂) j
    · rw [Set.indicator_of_mem hE]
      exact stormCell_pointwise_le hex σ lookahead hframes hu0 hu1 hwM hwD hℓ hr hcoup hNok j
        hr₁ (hD.shaped ω₁) (hD.shaped ω₂) hN₁ hA₁ (fun hm => hNbad (Or.inl hm))
        (by by_contra hnt; exact hNbad (Or.inr hnt)) hE.1 hE.2
    · rw [Set.indicator_of_notMem hE]; exact zero_le
  · rw [ite_eq_right hA₁]; exact zero_le

end StormLevelLower

end Unisono.Solutions.Adaptive

end