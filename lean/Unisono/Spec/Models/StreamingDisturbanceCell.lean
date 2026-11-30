/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingDisturbanceLower

/-!
# Splice factorization, jump survival laws, and per-cell `d₂` integrals

Provides the probabilistic building blocks for the per-cell spliced expectation
lower bounds in `StreamingWorld`:

* `IndepFun.lintegral_eq_lintegral_lintegral` and `Prior.spliceLinkAndHost_cell_lower`,
* geometric survival probabilities of `firstSlowJumpAfter`,
  `min firstLinkSlowJumpAfter firstHostJumpAfterRtt`, and
  `min firstLinkAllJumpAfter firstHostJumpAfterRtt`,
* exact pure-`d₂` per-cell lower bounds (`Prior.lintegral_host_cell_ge`,
  `Prior.lintegral_linkPause_cell_ge`, `Prior.lintegral_outage_cell_ge`,
  `Prior.lintegral_jitter_cell_ge`).
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation backlogM Tame pauseLaw)

variable {H : Type} {R : ℕ}

/-! ## Measurability helpers for cell increments -/

theorem measurable_cellInc_path (ℓ : ℝ) (k : ℕ) :
    Measurable fun X : Time → ℝ => cellInc ℓ X k := by
  unfold cellInc
  exact (measurable_pi_apply (((k + 1 : ℕ) : ℝ) * ℓ)).sub (measurable_pi_apply ((k : ℝ) * ℓ))

private theorem indepFun_const_left {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] (c : α) (Y : Ω → β) :
    IndepFun (fun _ : Ω => c) Y P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  by_cases hc : c ∈ s
  · have hpre : (fun _ : Ω => c) ⁻¹' s = Set.univ := by ext ω; simp [hc]
    rw [hpre, Set.univ_inter, measure_univ, one_mul]
  · have hpre : (fun _ : Ω => c) ⁻¹' s = ∅ := by ext ω; simp [hc]
    rw [hpre, Set.empty_inter, measure_empty, zero_mul]

/-! ## Independent product integral and universal splice factorization -/

/-- For independent random variables `X` and `Y`, integrating a jointly measurable
nonnegative function `f (X ω) (Y ω)` factors as an iterated integral. -/
theorem IndepFun.lintegral_eq_lintegral_lintegral {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hind : IndepFun X Y P) {f : α → β → ℝ≥0∞}
    (hf : Measurable fun p : α × β => f p.1 p.2) :
    ∫⁻ ω, f (X ω) (Y ω) ∂P = ∫⁻ ω₁, ∫⁻ ω₂, f (X ω₁) (Y ω₂) ∂P ∂P := by
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have h1 : ∫⁻ ω, f (X ω) (Y ω) ∂P = ∫⁻ p : α × β, f p.1 p.2 ∂((P.map X).prod (P.map Y)) := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hind,
      lintegral_map' hf.aemeasurable (hX.prodMk hY)]
  rw [h1, MeasureTheory.lintegral_prod _ hf.aemeasurable,
    lintegral_map' hf.lintegral_prod_right'.aemeasurable hX]
  refine lintegral_congr fun ω₁ => ?_
  exact lintegral_map' (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable hY

/-- **Universal splice factorization lemma:** any pathwise lower bound
`low d₁ d₂ ≤ costFn (d₁.spliceLinkAndHost i₀ j₀ h₀ θ_L θ_H d₂)` holding on
`d₁ ∈ A₁ ⊆ I` (outside a `P`-null measurable set `N` and regular shaped draws)
integrates to an iterated expectation lower bound on `∫⁻ ω in D ⁻¹' I, costFn (D ω) ∂P`. -/
theorem Prior.spliceLinkAndHost_cell_lower [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {i₀ j₀ h₀ : H} {θ_L θ_H : Time} (hθL : 0 ≤ θ_L) (hθH : 0 ≤ θ_H)
    {I A₁ N : Set (Draw H R)} (hIm : MeasurableSet I) (hA₁m : MeasurableSet A₁)
    (hNm : MeasurableSet N) (hsub : A₁ ⊆ I)
    (hI_inv : ∀ d₁ d₂ : Draw H R, d₁.Shaped f → d₂.Shaped f →
      d₁ ∈ I → d₁.spliceLinkAndHost i₀ j₀ h₀ θ_L θ_H d₂ ∈ I)
    (hN0 : P (D ⁻¹' N) = 0)
    {costFn : Draw H R → ℝ≥0∞} (hcost : Measurable costFn)
    {low : Draw H R → Draw H R → ℝ≥0∞} (hlow : Measurable fun p : Draw H R × Draw H R => low p.1 p.2)
    (hpath : ∀ d₁ d₂ : Draw H R,
      d₁.Regular f → d₂.Regular f → d₁.Shaped f → d₂.Shaped f →
      d₁ ∉ N → d₂ ∉ N → d₁.spliceLinkAndHost i₀ j₀ h₀ θ_L θ_H d₂ ∉ N →
      d₁ ∈ A₁ → low d₁ d₂ ≤ costFn (d₁.spliceLinkAndHost i₀ j₀ h₀ θ_L θ_H d₂)) :
    ∫⁻ ω₁ in D ⁻¹' A₁, (∫⁻ ω₂, low (D ω₁) (D ω₂) ∂P) ∂P
      ≤ ∫⁻ ω in D ⁻¹' I, costFn (D ω) ∂P := by
  have _ := hD.prob
  have hm := hD.aemeasurable
  let spl : Ω × Ω → Draw H R := fun p => (D p.1).spliceLinkAndHost i₀ j₀ h₀ θ_L θ_H (D p.2)
  have hspl_m : AEMeasurable spl (P.prod P) :=
    (measurable_spliceLinkAndHost i₀ j₀ h₀ θ_L θ_H).comp_aemeasurable
      ((hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hmap := hD.map_spliceLinkAndHost i₀ j₀ h₀ hθL hθH
  have hRHS : ∫⁻ ω in D ⁻¹' I, costFn (D ω) ∂P
      = ∫⁻ p : Ω × Ω, I.indicator costFn (spl p) ∂(P.prod P) := by
    have hind : Measurable (I.indicator costFn) := hcost.indicator hIm
    rw [← lintegral_indicator₀ (hm.nullMeasurable hIm)]
    have hcomp : (D ⁻¹' I).indicator (fun ω => costFn (D ω)) = fun ω => I.indicator costFn (D ω) := by
      funext ω; by_cases h : D ω ∈ I <;> simp [h]
    rw [hcomp, ← lintegral_map' hind.aemeasurable hm, ← hmap,
      lintegral_map' hind.aemeasurable hspl_m]
  have hae_reg1 : ∀ᵐ p : Ω × Ω ∂(P.prod P), (D p.1).Regular f :=
    Measure.quasiMeasurePreserving_fst.ae hD.ae_regular
  have hae_reg2 : ∀ᵐ p : Ω × Ω ∂(P.prod P), (D p.2).Regular f :=
    Measure.quasiMeasurePreserving_snd.ae hD.ae_regular
  have hae_N : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]
    have : {a | ¬ D a ∉ N} = D ⁻¹' N := by ext ω; simp
    rw [this]; exact hN0
  have hae_N1 : ∀ᵐ p : Ω × Ω ∂(P.prod P), D p.1 ∉ N :=
    Measure.quasiMeasurePreserving_fst.ae hae_N
  have hae_N2 : ∀ᵐ p : Ω × Ω ∂(P.prod P), D p.2 ∉ N :=
    Measure.quasiMeasurePreserving_snd.ae hae_N
  have hae_Nspl : ∀ᵐ p : Ω × Ω ∂(P.prod P), spl p ∉ N := by
    rw [ae_iff]
    have hpre : {p : Ω × Ω | ¬ spl p ∉ N} = spl ⁻¹' N := by ext p; simp
    rw [hpre, ← Measure.map_apply_of_aemeasurable hspl_m hNm, hmap,
      Measure.map_apply_of_aemeasurable hm hNm]
    exact hN0
  have hle_prod : ∫⁻ p : Ω × Ω,
        (D ⁻¹' A₁).indicator (fun ω₁ => low (D ω₁) (D p.2)) p.1 ∂(P.prod P)
      ≤ ∫⁻ p : Ω × Ω, I.indicator costFn (spl p) ∂(P.prod P) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae_reg1, hae_reg2, hae_N1, hae_N2, hae_Nspl] with p hr1 hr2 hN1 hN2 hNs
    by_cases hA : D p.1 ∈ A₁
    · have hI1 : D p.1 ∈ I := hsub hA
      have hIs : spl p ∈ I := hI_inv (D p.1) (D p.2) (hD.shaped p.1) (hD.shaped p.2) hI1
      rw [Set.indicator_of_mem (show p.1 ∈ D ⁻¹' A₁ from hA), Set.indicator_of_mem hIs]
      exact hpath (D p.1) (D p.2) hr1 hr2 (hD.shaped p.1) (hD.shaped p.2) hN1 hN2 hNs hA
    · rw [Set.indicator_of_notMem (show p.1 ∉ D ⁻¹' A₁ from hA)]
      exact zero_le
  have hLHS_m : AEMeasurable
      (fun p : Ω × Ω => (D ⁻¹' A₁).indicator (fun ω₁ => low (D ω₁) (D p.2)) p.1) (P.prod P) := by
    have hrew : (fun p : Ω × Ω => (D ⁻¹' A₁).indicator (fun ω₁ => low (D ω₁) (D p.2)) p.1)
        = fun p => (A₁ ×ˢ Set.univ).indicator (fun q : Draw H R × Draw H R => low q.1 q.2)
            (D p.1, D p.2) := by
      funext ⟨ω₁, ω₂⟩
      by_cases h : D ω₁ ∈ A₁ <;> simp [h]
    rw [hrew]
    exact (hlow.indicator (hA₁m.prod MeasurableSet.univ)).comp_aemeasurable
      ((hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hLHS_eq : ∫⁻ p : Ω × Ω,
        (D ⁻¹' A₁).indicator (fun ω₁ => low (D ω₁) (D p.2)) p.1 ∂(P.prod P)
      = ∫⁻ ω₁ in D ⁻¹' A₁, (∫⁻ ω₂, low (D ω₁) (D ω₂) ∂P) ∂P := by
    rw [MeasureTheory.lintegral_prod _ hLHS_m, ← lintegral_indicator₀ (hm.nullMeasurable hA₁m)]
    refine lintegral_congr fun ω₁ => ?_
    by_cases hA : D ω₁ ∈ A₁ <;> simp [hA]
  rw [hRHS, ← hLHS_eq]
  exact hle_prod

/-! ## Survival probabilities of future jump offsets -/

private theorem gt_firstJumpOffset_iff {M : ℕ} {P : ℕ → Prop} {k : ℕ} (hkM : k < M) :
    k < firstJumpOffset M P ↔ ∀ i ∈ Finset.Ico 1 (k + 1), ¬ P i := by
  constructor
  · intro hlt i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    exact not_of_lt_firstJumpOffset hi1 (lt_of_le_of_lt hik hlt)
  · intro hnone
    by_contra hle
    have hle' : firstJumpOffset M P ≤ k := not_lt.mp hle
    have hM1 : 1 ≤ M := by omega
    have hge1 : 1 ≤ firstJumpOffset M P := firstJumpOffset_ge_one hM1 P
    have hltM : firstJumpOffset M P < M := lt_of_le_of_lt hle' hkM
    classical
    unfold firstJumpOffset at hltM hle' hge1
    by_cases hex : ∃ n : ℕ, n ∈ Finset.Ico 1 M ∧ P n
    · rw [dite_eq_left hex] at hle' hge1
      have hsp := Nat.find_spec hex
      exact hnone (Nat.find hex) (Finset.mem_Ico.mpr ⟨hge1, Nat.lt_succ_of_le hle'⟩) hsp.2
    · rw [dite_eq_right hex] at hltM
      exact lt_irrefl M hltM

private theorem cellInc_shift_eq (X : Time → ℝ) {ℓ : ℝ} (j i : ℕ) (hi : 1 ≤ i) :
    cellInc ℓ X (j + i)
      = X (((j + 1 : ℕ) : ℝ) * ℓ + (i : ℝ) * ℓ)
        - X (((j + 1 : ℕ) : ℝ) * ℓ + ((i - 1 : ℕ) : ℝ) * ℓ) := by
  unfold cellInc
  have h1 : ((j + i + 1 : ℕ) : ℝ) * ℓ = ((j + 1 : ℕ) : ℝ) * ℓ + (i : ℝ) * ℓ := by
    push_cast; ring
  have h2 : ((j + i : ℕ) : ℝ) * ℓ = ((j + 1 : ℕ) : ℝ) * ℓ + ((i - 1 : ℕ) : ℝ) * ℓ := by
    have hsub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi, Nat.cast_one]
    rw [hsub]; push_cast; ring
  rw [h1, h2]

/-- Geometric survival probability of `firstSlowJumpAfter` under `Prior`. -/
theorem Prior.surv_firstSlowJumpAfter [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} (r : Fin R) (j : ℕ) {k : ℕ} (hk : k ∈ Finset.Ico 1 M) :
    P {ω | k < firstSlowJumpAfter m ℓ M r (D ω) j}
      = ENNReal.ofReal (Real.exp (-slowRate m f r * (k : ℝ) * ℓ)) := by
  classical
  have _ := hD.prob
  set s := m.sender
  set h := m.host r
  set t₀ : Time := ((j + 1 : ℕ) : ℝ) * ℓ
  have hkM : k < M := (Finset.mem_Ico.mp hk).2
  have hk0 : 0 ≤ (k : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg k) hℓ.le
  have hset_eq : {ω | k < firstSlowJumpAfter m ℓ M r (D ω) j}
      = {ω | (D ω).linkPaused s h (t₀ + (k : ℝ) * ℓ) - (D ω).linkPaused s h t₀ = 0}
        ∩ {ω | (D ω).outage s h (t₀ + (k : ℝ) * ℓ) - (D ω).outage s h t₀ = 0}
        ∩ {ω | (D ω).hostPaused s (t₀ + (k : ℝ) * ℓ) - (D ω).hostPaused s t₀ = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, firstSlowJumpAfter, gt_firstJumpOffset_iff hkM]
    rw [← forall_subcell_nonpos_iff ((hD.linkPaused_law s h).monotone ω) t₀ hℓ k,
      ← forall_subcell_nonpos_iff ((hD.outage_law s h).monotone ω) t₀ hℓ k,
      ← forall_subcell_nonpos_iff ((hD.hostPaused_law s).monotone ω) t₀ hℓ k]
    constructor
    · intro hall
      refine ⟨⟨fun i hi hpos => ?_, fun i hi hpos => ?_⟩, fun i hi hpos => ?_⟩
      · have hi1 := (Finset.mem_Ico.mp hi).1
        exact hall i hi (Or.inl (by rwa [cellInc_shift_eq _ j i hi1]))
      · have hi1 := (Finset.mem_Ico.mp hi).1
        exact hall i hi (Or.inr (Or.inl (by rwa [cellInc_shift_eq _ j i hi1])))
      · have hi1 := (Finset.mem_Ico.mp hi).1
        exact hall i hi (Or.inr (Or.inr (by rwa [cellInc_shift_eq _ j i hi1])))
    · rintro ⟨⟨h1, h2⟩, h3⟩ i hi
      have hi1 := (Finset.mem_Ico.mp hi).1
      rw [cellInc_shift_eq _ j i hi1, cellInc_shift_eq _ j i hi1, cellInc_shift_eq _ j i hi1]
      exact not_or.mpr ⟨h1 i hi, not_or.mpr ⟨h2 i hi, h3 i hi⟩⟩
  rw [hset_eq]
  let o := refOrientation H
  let p1 : Part H R := .linkPaused s h
  let p2 : Part H R := .outage s h
  let p3 : Part H R := .hostPaused s
  have hne12 : p1 ≠ p2 := by simp [p1, p2]
  have hne13 : p1 ≠ p3 := by simp [p1, p3]
  have hne23 : p2 ≠ p3 := by simp [p2, p3]
  let S : Finset (Part H R) := {p1, p2, p3}
  let Z0 : Set (Time → ℝ) := {X | X (t₀ + (k : ℝ) * ℓ) - X t₀ = 0}
  have hZ0m : MeasurableSet Z0 :=
    (measurableSet_singleton 0).preimage
      ((measurable_pi_apply (t₀ + (k : ℝ) * ℓ)).sub (measurable_pi_apply t₀))
  let sets : (p : Part H R) → Set p.Val
    | .linkPaused _ _ => Z0
    | .outage _ _ => Z0
    | .hostPaused _ => Z0
    | _ => Set.univ
  have hsets_m : ∀ p ∈ S, MeasurableSet (sets p) := by
    intro p _; cases p <;> simp only [sets]
    all_goals first | exact hZ0m | exact MeasurableSet.univ
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hD.independent o))
    S (sets := sets) hsets_m
  have hLHS : (⋂ p ∈ S, (fun ω => (D ω).part o p) ⁻¹' sets p)
      = {ω | (D ω).linkPaused s h (t₀ + (k : ℝ) * ℓ) - (D ω).linkPaused s h t₀ = 0}
        ∩ {ω | (D ω).outage s h (t₀ + (k : ℝ) * ℓ) - (D ω).outage s h t₀ = 0}
        ∩ {ω | (D ω).hostPaused s (t₀ + (k : ℝ) * ℓ) - (D ω).hostPaused s t₀ = 0} := by
    ext ω
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hall
      exact ⟨⟨hall p1 (Or.inl rfl), hall p2 (Or.inr (Or.inl rfl))⟩, hall p3 (Or.inr (Or.inr rfl))⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ p (rfl | rfl | rfl)
      · exact h1
      · exact h2
      · exact h3
  rw [hLHS] at hind; rw [hind]
  have h1m : p1 ∉ ({p2, p3} : Finset (Part H R)) := by simp [hne12, hne13]
  have h2m : p2 ∉ ({p3} : Finset (Part H R)) := by simp [hne23]
  change (∏ x ∈ ({p1, p2, p3} : Finset (Part H R)), P ((fun ω => (D ω).part o x) ⁻¹' sets x)) = _
  rw [Finset.prod_insert h1m, Finset.prod_insert h2m, Finset.prod_singleton]
  have := f.linkPauseLength_prob s h
  have := f.outageLength_prob s h
  have := f.hostPauseLength_prob s
  have hp1 : P ((fun ω => (D ω).part o p1) ⁻¹' sets p1)
      = ENNReal.ofReal (Real.exp (-f.linkPauseRate s h * ((k : ℝ) * ℓ))) := by
    change P {ω | (D ω).linkPaused s h (t₀ + (k : ℝ) * ℓ) - (D ω).linkPaused s h t₀ = 0} = _
    have h1 := (hD.linkPaused_law s h).measure_sub_eq_zero (f.linkPauseRate_nonneg s h)
      (f.linkPauseLength_pos s h) (a := t₀) (b := t₀ + (k : ℝ) * ℓ) (by linarith)
    simpa only [add_sub_cancel_left] using h1
  have hp2 : P ((fun ω => (D ω).part o p2) ⁻¹' sets p2)
      = ENNReal.ofReal (Real.exp (-f.outageRate s h * ((k : ℝ) * ℓ))) := by
    change P {ω | (D ω).outage s h (t₀ + (k : ℝ) * ℓ) - (D ω).outage s h t₀ = 0} = _
    have h1 := (hD.outage_law s h).measure_sub_eq_zero (f.outageRate_nonneg s h)
      (f.outageLength_pos s h) (a := t₀) (b := t₀ + (k : ℝ) * ℓ) (by linarith)
    simpa only [add_sub_cancel_left] using h1
  have hp3 : P ((fun ω => (D ω).part o p3) ⁻¹' sets p3)
      = ENNReal.ofReal (Real.exp (-f.hostPauseRate s * ((k : ℝ) * ℓ))) := by
    change P {ω | (D ω).hostPaused s (t₀ + (k : ℝ) * ℓ) - (D ω).hostPaused s t₀ = 0} = _
    have h1 := (hD.hostPaused_law s).measure_sub_eq_zero (f.hostPauseRate_nonneg s)
      (f.hostPauseLength_pos s) (a := t₀) (b := t₀ + (k : ℝ) * ℓ) (by linarith)
    simpa only [add_sub_cancel_left] using h1
  rw [hp1, hp2, hp3, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  congr 2; unfold slowRate; ring

/-- Geometric survival probability of `min firstLinkSlowJumpAfter firstHostJumpAfterRtt`. -/
theorem Prior.surv_min_linkSlow_hostRtt [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} (r : Fin R) (j : ℕ) {k : ℕ} (hk : k ∈ Finset.Ico 1 M) :
    P {ω | k < min (firstLinkSlowJumpAfter m ℓ M r (D ω) j)
        (firstHostJumpAfterRtt m f ℓ M r (D ω) j)}
      = ENNReal.ofReal (Real.exp (-slowRate m f r * (k : ℝ) * ℓ)) := by
  classical
  have _ := hD.prob
  set s := m.sender
  set h := m.host r
  set t₀ : Time := ((j + 1 : ℕ) : ℝ) * ℓ
  set tH : Time := (j : ℝ) * ℓ + f.roundTrip s h
  have hkM : k < M := (Finset.mem_Ico.mp hk).2
  have hk0 : 0 ≤ (k : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg k) hℓ.le
  let ZH : Set (Time → ℝ) :=
    if f.hostPauseRate s = 0 then Set.univ else {X | X (tH + (k : ℝ) * ℓ) - X tH = 0}
  have hZHm : MeasurableSet ZH := by
    unfold ZH; split_ifs
    · exact MeasurableSet.univ
    · exact (measurableSet_singleton 0).preimage
        ((measurable_pi_apply (tH + (k : ℝ) * ℓ)).sub (measurable_pi_apply tH))
  have hset_eq : {ω | k < min (firstLinkSlowJumpAfter m ℓ M r (D ω) j)
        (firstHostJumpAfterRtt m f ℓ M r (D ω) j)}
      = {ω | (D ω).linkPaused s h (t₀ + (k : ℝ) * ℓ) - (D ω).linkPaused s h t₀ = 0}
        ∩ {ω | (D ω).outage s h (t₀ + (k : ℝ) * ℓ) - (D ω).outage s h t₀ = 0}
        ∩ {ω | (D ω).hostPaused s ∈ ZH} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, lt_min_iff, firstLinkSlowJumpAfter,
      gt_firstJumpOffset_iff hkM]
    have hHiff : k < firstHostJumpAfterRtt m f ℓ M r (D ω) j ↔ (D ω).hostPaused s ∈ ZH := by
      unfold firstHostJumpAfterRtt ZH
      by_cases h0 : f.hostPauseRate s = 0
      · simp only [s, h0, ↓reduceIte, Set.mem_univ, iff_true]; exact hkM
      · rw [ite_eq_right h0, ite_eq_right h0]
        dsimp only
        rw [gt_firstJumpOffset_iff hkM]
        exact forall_subcell_nonpos_iff ((hD.hostPaused_law s).monotone ω) tH hℓ k
    rw [hHiff,
      ← forall_subcell_nonpos_iff ((hD.linkPaused_law s h).monotone ω) t₀ hℓ k,
      ← forall_subcell_nonpos_iff ((hD.outage_law s h).monotone ω) t₀ hℓ k]
    constructor
    · rintro ⟨hall, hh⟩
      refine ⟨⟨fun i hi hpos => ?_, fun i hi hpos => ?_⟩, hh⟩
      · have hi1 := (Finset.mem_Ico.mp hi).1
        exact hall i hi (Or.inl (by rwa [cellInc_shift_eq _ j i hi1]))
      · have hi1 := (Finset.mem_Ico.mp hi).1
        exact hall i hi (Or.inr (by rwa [cellInc_shift_eq _ j i hi1]))
    · rintro ⟨⟨h1, h2⟩, hh⟩
      refine ⟨fun i hi => ?_, hh⟩
      have hi1 := (Finset.mem_Ico.mp hi).1
      rw [cellInc_shift_eq _ j i hi1, cellInc_shift_eq _ j i hi1]
      exact not_or.mpr ⟨h1 i hi, h2 i hi⟩
  rw [hset_eq]
  let o := refOrientation H
  let p1 : Part H R := .linkPaused s h
  let p2 : Part H R := .outage s h
  let p3 : Part H R := .hostPaused s
  have hne12 : p1 ≠ p2 := by simp [p1, p2]
  have hne13 : p1 ≠ p3 := by simp [p1, p3]
  have hne23 : p2 ≠ p3 := by simp [p2, p3]
  let S : Finset (Part H R) := {p1, p2, p3}
  let Z0 : Set (Time → ℝ) := {X | X (t₀ + (k : ℝ) * ℓ) - X t₀ = 0}
  have hZ0m : MeasurableSet Z0 :=
    (measurableSet_singleton 0).preimage
      ((measurable_pi_apply (t₀ + (k : ℝ) * ℓ)).sub (measurable_pi_apply t₀))
  let sets : (p : Part H R) → Set p.Val
    | .linkPaused _ _ => Z0
    | .outage _ _ => Z0
    | .hostPaused _ => ZH
    | _ => Set.univ
  have hsets_m : ∀ p ∈ S, MeasurableSet (sets p) := by
    intro p _; cases p <;> simp only [sets]
    all_goals first | exact hZ0m | exact hZHm | exact MeasurableSet.univ
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hD.independent o))
    S (sets := sets) hsets_m
  have hLHS : (⋂ p ∈ S, (fun ω => (D ω).part o p) ⁻¹' sets p)
      = {ω | (D ω).linkPaused s h (t₀ + (k : ℝ) * ℓ) - (D ω).linkPaused s h t₀ = 0}
        ∩ {ω | (D ω).outage s h (t₀ + (k : ℝ) * ℓ) - (D ω).outage s h t₀ = 0}
        ∩ {ω | (D ω).hostPaused s ∈ ZH} := by
    ext ω
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hall
      exact ⟨⟨hall p1 (Or.inl rfl), hall p2 (Or.inr (Or.inl rfl))⟩, hall p3 (Or.inr (Or.inr rfl))⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ p (rfl | rfl | rfl)
      · exact h1
      · exact h2
      · exact h3
  rw [hLHS] at hind; rw [hind]
  have h1m : p1 ∉ ({p2, p3} : Finset (Part H R)) := by simp [hne12, hne13]
  have h2m : p2 ∉ ({p3} : Finset (Part H R)) := by simp [hne23]
  change (∏ x ∈ ({p1, p2, p3} : Finset (Part H R)), P ((fun ω => (D ω).part o x) ⁻¹' sets x)) = _
  rw [Finset.prod_insert h1m, Finset.prod_insert h2m, Finset.prod_singleton]
  have := f.linkPauseLength_prob s h
  have := f.outageLength_prob s h
  have := f.hostPauseLength_prob s
  have hp1 : P ((fun ω => (D ω).part o p1) ⁻¹' sets p1)
      = ENNReal.ofReal (Real.exp (-f.linkPauseRate s h * ((k : ℝ) * ℓ))) := by
    change P {ω | (D ω).linkPaused s h (t₀ + (k : ℝ) * ℓ) - (D ω).linkPaused s h t₀ = 0} = _
    have h1 := (hD.linkPaused_law s h).measure_sub_eq_zero (f.linkPauseRate_nonneg s h)
      (f.linkPauseLength_pos s h) (a := t₀) (b := t₀ + (k : ℝ) * ℓ) (by linarith)
    simpa only [add_sub_cancel_left] using h1
  have hp2 : P ((fun ω => (D ω).part o p2) ⁻¹' sets p2)
      = ENNReal.ofReal (Real.exp (-f.outageRate s h * ((k : ℝ) * ℓ))) := by
    change P {ω | (D ω).outage s h (t₀ + (k : ℝ) * ℓ) - (D ω).outage s h t₀ = 0} = _
    have h1 := (hD.outage_law s h).measure_sub_eq_zero (f.outageRate_nonneg s h)
      (f.outageLength_pos s h) (a := t₀) (b := t₀ + (k : ℝ) * ℓ) (by linarith)
    simpa only [add_sub_cancel_left] using h1
  have hp3 : P ((fun ω => (D ω).part o p3) ⁻¹' sets p3)
      = ENNReal.ofReal (Real.exp (-f.hostPauseRate s * ((k : ℝ) * ℓ))) := by
    change P {ω | (D ω).hostPaused s ∈ ZH} = _
    unfold ZH
    by_cases h0 : f.hostPauseRate s = 0
    · simp [h0, measure_univ]
    · rw [ite_eq_right h0]
      change P {ω | (D ω).hostPaused s (tH + (k : ℝ) * ℓ) - (D ω).hostPaused s tH = 0} = _
      have h1 := (hD.hostPaused_law s).measure_sub_eq_zero (f.hostPauseRate_nonneg s)
        (f.hostPauseLength_pos s) (a := tH) (b := tH + (k : ℝ) * ℓ) (by linarith)
      simpa only [add_sub_cancel_left] using h1
  rw [hp1, hp2, hp3, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  congr 2; unfold slowRate; ring

/-- Geometric survival probability of `min firstLinkAllJumpAfter firstHostJumpAfterRtt`. -/
theorem Prior.surv_min_linkAll_hostRtt [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} (r : Fin R) (j : ℕ) {k : ℕ} (hk : k ∈ Finset.Ico 1 M) :
    P {ω | k < min (firstLinkAllJumpAfter m ℓ M r (D ω) j)
        (firstHostJumpAfterRtt m f ℓ M r (D ω) j)}
      = ENNReal.ofReal (Real.exp (-allRate m f r * (k : ℝ) * ℓ)) := by
  classical
  have _ := hD.prob
  set s := m.sender
  set h := m.host r
  set t₀ : Time := ((j + 1 : ℕ) : ℝ) * ℓ
  set tH : Time := (j : ℝ) * ℓ + f.roundTrip s h
  have hkM : k < M := (Finset.mem_Ico.mp hk).2
  have hk0 : 0 ≤ (k : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg k) hℓ.le
  let ZH : Set (Time → ℝ) :=
    if f.hostPauseRate s = 0 then Set.univ else {X | X (tH + (k : ℝ) * ℓ) - X tH = 0}
  have hZHm : MeasurableSet ZH := by
    unfold ZH; split_ifs
    · exact MeasurableSet.univ
    · exact (measurableSet_singleton 0).preimage
        ((measurable_pi_apply (tH + (k : ℝ) * ℓ)).sub (measurable_pi_apply tH))
  have hset_eq : {ω | k < min (firstLinkAllJumpAfter m ℓ M r (D ω) j)
        (firstHostJumpAfterRtt m f ℓ M r (D ω) j)}
      = {ω | (D ω).linkPaused s h (t₀ + (k : ℝ) * ℓ) - (D ω).linkPaused s h t₀ = 0}
        ∩ {ω | (D ω).outage s h (t₀ + (k : ℝ) * ℓ) - (D ω).outage s h t₀ = 0}
        ∩ {ω | (D ω).jitterCount s h (t₀ + (k : ℝ) * ℓ) - (D ω).jitterCount s h t₀ = 0}
        ∩ {ω | (D ω).hostPaused s ∈ ZH} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, lt_min_iff, firstLinkAllJumpAfter,
      gt_firstJumpOffset_iff hkM]
    have hHiff : k < firstHostJumpAfterRtt m f ℓ M r (D ω) j ↔ (D ω).hostPaused s ∈ ZH := by
      unfold firstHostJumpAfterRtt ZH
      by_cases h0 : f.hostPauseRate s = 0
      · simp only [s, h0, ↓reduceIte, Set.mem_univ, iff_true]; exact hkM
      · rw [ite_eq_right h0, ite_eq_right h0]
        dsimp only
        rw [gt_firstJumpOffset_iff hkM]
        exact forall_subcell_nonpos_iff ((hD.hostPaused_law s).monotone ω) tH hℓ k
    rw [hHiff,
      ← forall_subcell_nonpos_iff ((hD.linkPaused_law s h).monotone ω) t₀ hℓ k,
      ← forall_subcell_nonpos_iff ((hD.outage_law s h).monotone ω) t₀ hℓ k,
      ← forall_subcell_nonpos_iff ((hD.jitterCount_law s h).monotone ω) t₀ hℓ k]
    constructor
    · rintro ⟨hall, hh⟩
      refine ⟨⟨⟨fun i hi hpos => ?_, fun i hi hpos => ?_⟩, fun i hi hpos => ?_⟩, hh⟩
      · have hi1 := (Finset.mem_Ico.mp hi).1
        exact hall i hi (Or.inl (by rwa [cellInc_shift_eq _ j i hi1]))
      · have hi1 := (Finset.mem_Ico.mp hi).1
        exact hall i hi (Or.inr (Or.inl (by rwa [cellInc_shift_eq _ j i hi1])))
      · have hi1 := (Finset.mem_Ico.mp hi).1
        exact hall i hi (Or.inr (Or.inr (by rwa [cellInc_shift_eq _ j i hi1])))
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hh⟩
      refine ⟨fun i hi => ?_, hh⟩
      have hi1 := (Finset.mem_Ico.mp hi).1
      rw [cellInc_shift_eq _ j i hi1, cellInc_shift_eq _ j i hi1, cellInc_shift_eq _ j i hi1]
      exact not_or.mpr ⟨h1 i hi, not_or.mpr ⟨h2 i hi, h3 i hi⟩⟩
  rw [hset_eq]
  let o := refOrientation H
  let p1 : Part H R := .linkPaused s h
  let p2 : Part H R := .outage s h
  let p3 : Part H R := .jitterCount s h
  let p4 : Part H R := .hostPaused s
  have hne12 : p1 ≠ p2 := by simp [p1, p2]
  have hne13 : p1 ≠ p3 := by simp [p1, p3]
  have hne14 : p1 ≠ p4 := by simp [p1, p4]
  have hne23 : p2 ≠ p3 := by simp [p2, p3]
  have hne24 : p2 ≠ p4 := by simp [p2, p4]
  have hne34 : p3 ≠ p4 := by simp [p3, p4]
  let S : Finset (Part H R) := {p1, p2, p3, p4}
  let Z0 : Set (Time → ℝ) := {X | X (t₀ + (k : ℝ) * ℓ) - X t₀ = 0}
  have hZ0m : MeasurableSet Z0 :=
    (measurableSet_singleton 0).preimage
      ((measurable_pi_apply (t₀ + (k : ℝ) * ℓ)).sub (measurable_pi_apply t₀))
  let sets : (p : Part H R) → Set p.Val
    | .linkPaused _ _ => Z0
    | .outage _ _ => Z0
    | .jitterCount _ _ => Z0
    | .hostPaused _ => ZH
    | _ => Set.univ
  have hsets_m : ∀ p ∈ S, MeasurableSet (sets p) := by
    intro p _; cases p <;> simp only [sets]
    all_goals first | exact hZ0m | exact hZHm | exact MeasurableSet.univ
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hD.independent o))
    S (sets := sets) hsets_m
  have hLHS : (⋂ p ∈ S, (fun ω => (D ω).part o p) ⁻¹' sets p)
      = {ω | (D ω).linkPaused s h (t₀ + (k : ℝ) * ℓ) - (D ω).linkPaused s h t₀ = 0}
        ∩ {ω | (D ω).outage s h (t₀ + (k : ℝ) * ℓ) - (D ω).outage s h t₀ = 0}
        ∩ {ω | (D ω).jitterCount s h (t₀ + (k : ℝ) * ℓ) - (D ω).jitterCount s h t₀ = 0}
        ∩ {ω | (D ω).hostPaused s ∈ ZH} := by
    ext ω
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hall
      exact ⟨⟨⟨hall p1 (Or.inl rfl), hall p2 (Or.inr (Or.inl rfl))⟩,
        hall p3 (Or.inr (Or.inr (Or.inl rfl)))⟩, hall p4 (Or.inr (Or.inr (Or.inr rfl)))⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ p (rfl | rfl | rfl | rfl)
      · exact h1
      · exact h2
      · exact h3
      · exact h4
  rw [hLHS] at hind; rw [hind]
  have h1m : p1 ∉ ({p2, p3, p4} : Finset (Part H R)) := by simp [hne12, hne13, hne14]
  have h2m : p2 ∉ ({p3, p4} : Finset (Part H R)) := by simp [hne23, hne24]
  have h3m : p3 ∉ ({p4} : Finset (Part H R)) := by simp [hne34]
  change (∏ x ∈ ({p1, p2, p3, p4} : Finset (Part H R)), P ((fun ω => (D ω).part o x) ⁻¹' sets x)) = _
  rw [Finset.prod_insert h1m, Finset.prod_insert h2m, Finset.prod_insert h3m, Finset.prod_singleton]
  have := f.linkPauseLength_prob s h
  have := f.outageLength_prob s h
  have := f.hostPauseLength_prob s
  have hp1 : P ((fun ω => (D ω).part o p1) ⁻¹' sets p1)
      = ENNReal.ofReal (Real.exp (-f.linkPauseRate s h * ((k : ℝ) * ℓ))) := by
    change P {ω | (D ω).linkPaused s h (t₀ + (k : ℝ) * ℓ) - (D ω).linkPaused s h t₀ = 0} = _
    have h1 := (hD.linkPaused_law s h).measure_sub_eq_zero (f.linkPauseRate_nonneg s h)
      (f.linkPauseLength_pos s h) (a := t₀) (b := t₀ + (k : ℝ) * ℓ) (by linarith)
    simpa only [add_sub_cancel_left] using h1
  have hp2 : P ((fun ω => (D ω).part o p2) ⁻¹' sets p2)
      = ENNReal.ofReal (Real.exp (-f.outageRate s h * ((k : ℝ) * ℓ))) := by
    change P {ω | (D ω).outage s h (t₀ + (k : ℝ) * ℓ) - (D ω).outage s h t₀ = 0} = _
    have h1 := (hD.outage_law s h).measure_sub_eq_zero (f.outageRate_nonneg s h)
      (f.outageLength_pos s h) (a := t₀) (b := t₀ + (k : ℝ) * ℓ) (by linarith)
    simpa only [add_sub_cancel_left] using h1
  have hp3 : P ((fun ω => (D ω).part o p3) ⁻¹' sets p3)
      = ENNReal.ofReal (Real.exp (-f.jitterRate s h * ((k : ℝ) * ℓ))) := by
    change P {ω | (D ω).jitterCount s h (t₀ + (k : ℝ) * ℓ) - (D ω).jitterCount s h t₀ = 0} = _
    have hdir : Measure.dirac (1 : ℝ) (Set.Iic 0) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem (by norm_num)]
    have h1 := (hD.jitterCount_law s h).measure_sub_eq_zero (f.jitterRate_pos s h).le
      hdir (a := t₀) (b := t₀ + (k : ℝ) * ℓ) (by linarith)
    simpa only [add_sub_cancel_left] using h1
  have hp4 : P ((fun ω => (D ω).part o p4) ⁻¹' sets p4)
      = ENNReal.ofReal (Real.exp (-f.hostPauseRate s * ((k : ℝ) * ℓ))) := by
    change P {ω | (D ω).hostPaused s ∈ ZH} = _
    unfold ZH
    by_cases h0 : f.hostPauseRate s = 0
    · simp [h0, measure_univ]
    · rw [ite_eq_right h0]
      change P {ω | (D ω).hostPaused s (tH + (k : ℝ) * ℓ) - (D ω).hostPaused s tH = 0} = _
      have h1 := (hD.hostPaused_law s).measure_sub_eq_zero (f.hostPauseRate_nonneg s)
        (f.hostPauseLength_pos s) (a := tH) (b := tH + (k : ℝ) * ℓ) (by linarith)
      simpa only [add_sub_cancel_left] using h1
  rw [hp1, hp2, hp3, hp4, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2; unfold allRate slowRate; ring

/-! ## Independence of cell `j` increments from future jump offsets -/

private theorem firstJumpOffset_congr {M : ℕ} {P₁ P₂ : ℕ → Prop}
    (h : ∀ k ∈ Finset.Ico 1 M, P₁ k ↔ P₂ k) :
    firstJumpOffset M P₁ = firstJumpOffset M P₂ := by
  classical
  unfold firstJumpOffset
  have hiff : (∃ k, k ∈ Finset.Ico 1 M ∧ P₁ k) ↔ (∃ k, k ∈ Finset.Ico 1 M ∧ P₂ k) :=
    exists_congr fun k => and_congr_right (h k)
  by_cases hex : ∃ k, k ∈ Finset.Ico 1 M ∧ P₂ k
  · rw [dite_eq_left (hiff.mpr hex), dite_eq_left hex]
    exact Nat.find_congr' (and_congr_right (h _))
  · rw [dite_eq_right (mt hiff.mp hex), dite_eq_right hex]

private theorem indep_cell_firstSlow [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) (r : Fin R) (j : ℕ) :
    IndepFun
      (fun ω => ((cellInc ℓ ((D ω).linkPaused m.sender (m.host r)) j,
          cellInc ℓ ((D ω).outage m.sender (m.host r)) j),
        cellInc ℓ ((D ω).hostPaused m.sender) j))
      (fun ω => firstSlowJumpAfter m ℓ M r (D ω) j) P := by
  have _ := hD.prob
  have hm := hD.aemeasurable
  set s := m.sender
  set h := m.host r
  let o := refOrientation H
  let pP : Part H R := .linkPaused s h
  let pO : Part H R := .outage s h
  let pH : Part H R := .hostPaused s
  have hP := (hD.linkPaused_law s h).indepFun_cell_future hℓ j M
  have hO := (hD.outage_law s h).indepFun_cell_future hℓ j M
  have hH := (hD.hostPaused_law s).indepFun_cell_future hℓ j M
  let xP : Ω → ℝ := fun ω => cellInc ℓ ((D ω).linkPaused s h) j
  let yP : Ω → Fin M → ℝ := fun ω k => cellInc ℓ ((D ω).linkPaused s h) (j + (k : ℕ) + 1)
  let xO : Ω → ℝ := fun ω => cellInc ℓ ((D ω).outage s h) j
  let yO : Ω → Fin M → ℝ := fun ω k => cellInc ℓ ((D ω).outage s h) (j + (k : ℕ) + 1)
  let xH : Ω → ℝ := fun ω => cellInc ℓ ((D ω).hostPaused s) j
  let yH : Ω → Fin M → ℝ := fun ω k => cellInc ℓ ((D ω).hostPaused s) (j + (k : ℕ) + 1)
  have hpair_m : Measurable fun X : Time → ℝ =>
      (cellInc ℓ X j, fun k : Fin M => cellInc ℓ X (j + (k : ℕ) + 1)) :=
    (measurable_cellInc_path ℓ j).prodMk
      (measurable_pi_iff.mpr fun k => measurable_cellInc_path ℓ (j + (k : ℕ) + 1))
  have hmP1 : AEMeasurable xP P :=
    ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_linkPaused))).comp_aemeasurable hm
  have hmP2 : AEMeasurable yP P :=
    ((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp
      ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_linkPaused)))).comp_aemeasurable hm
  have hmO1 : AEMeasurable xO P :=
    ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_outage))).comp_aemeasurable hm
  have hmO2 : AEMeasurable yO P :=
    ((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp
      ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_outage)))).comp_aemeasurable hm
  have hmH1 : AEMeasurable xH P :=
    ((measurable_cellInc_path ℓ j).comp
      ((measurable_pi_apply s).comp measurable_draw_hostPaused)).comp_aemeasurable hm
  have hmH2 : AEMeasurable yH P :=
    ((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp
      ((measurable_pi_apply s).comp measurable_draw_hostPaused))).comp_aemeasurable hm
  have hPO_parts : IndepFun (fun ω => (xP ω, yP ω)) (fun ω => (xO ω, yO ω)) P :=
    ((hD.independent o).indepFun (show pP ≠ pO by simp [pP, pO])).comp hpair_m hpair_m
  have hPO := indepFun_prod_of_indepFun hmP1 hmP2 hmO1 hmO2 hP hO hPO_parts
  let SPO : Set (Part H R) := {pP, pO}
  let SH : Set (Part H R) := {pH}
  have hdisj : Disjoint SPO SH := by rw [Set.disjoint_singleton_right]; simp [SPO, pP, pO, pH]
  let idxP : SPO := ⟨pP, by simp [SPO]⟩
  let idxO : SPO := ⟨pO, by simp [SPO]⟩
  let idxH : SH := ⟨pH, rfl⟩
  have hPOH_parts : IndepFun (fun ω => ((xP ω, xO ω), (yP ω, yO ω))) (fun ω => (xH ω, yH ω)) P := by
    have hi := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      (fun p => (measurable_part o p).comp_aemeasurable hm)
    let φ : ((p : SPO) → p.1.Val) → (ℝ × ℝ) × ((Fin M → ℝ) × (Fin M → ℝ)) := fun v =>
      ((cellInc ℓ (v idxP) j, cellInc ℓ (v idxO) j),
       (fun k => cellInc ℓ (v idxP) (j + (k : ℕ) + 1),
        fun k => cellInc ℓ (v idxO) (j + (k : ℕ) + 1)))
    have hφ : Measurable φ :=
      (((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxP)).prodMk
        ((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxO))).prodMk
      ((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp (measurable_pi_apply idxP)).prodMk
        (measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp (measurable_pi_apply idxO)))
    exact hi.comp hφ (hpair_m.comp (measurable_pi_apply idxH))
  have hAll := indepFun_prod_of_indepFun (hmP1.prodMk hmO1) (hmP2.prodMk hmO2) hmH1 hmH2
    hPO hH hPOH_parts
  let extract : ((Fin M → ℝ) × (Fin M → ℝ)) × (Fin M → ℝ) → ℕ := fun v =>
    firstJumpOffset M fun k =>
      if hk : 1 ≤ k ∧ k < M then
        0 < v.1.1 ⟨k - 1, by omega⟩ ∨ 0 < v.1.2 ⟨k - 1, by omega⟩ ∨ 0 < v.2 ⟨k - 1, by omega⟩
      else False
  have hextract_m : Measurable extract := by
    refine measurable_firstJumpOffset M fun k => ?_
    by_cases hk : 1 ≤ k ∧ k < M
    · simp only [dite_eq_left hk]
      exact (measurableSet_lt measurable_const ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst))).union
        ((measurableSet_lt measurable_const ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))).union
          (measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_snd)))
    · simp only [dite_eq_right hk]; exact MeasurableSet.empty
  refine (hAll.comp measurable_id hextract_m).congr (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun ω => ?_)
  refine firstJumpOffset_congr fun k hk => ?_
  have hk' : 1 ≤ k ∧ k < M := Finset.mem_Ico.mp hk
  rw [dite_eq_left hk']
  have hidx : j + (k - 1) + 1 = j + k := by omega
  simp only [yP, yO, yH, hidx]; rfl

private theorem indep_cell_minLinkSlowHost [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) (r : Fin R) (j : ℕ) :
    IndepFun
      (fun ω => (cellInc ℓ ((D ω).linkPaused m.sender (m.host r)) j,
        cellInc ℓ ((D ω).outage m.sender (m.host r)) j))
      (fun ω => min (firstLinkSlowJumpAfter m ℓ M r (D ω) j)
        (firstHostJumpAfterRtt m f ℓ M r (D ω) j)) P := by
  have _ := hD.prob
  have hm := hD.aemeasurable
  set s := m.sender
  set h := m.host r
  let o := refOrientation H
  let pP : Part H R := .linkPaused s h
  let pO : Part H R := .outage s h
  let pH : Part H R := .hostPaused s
  have hP := (hD.linkPaused_law s h).indepFun_cell_future hℓ j M
  have hO := (hD.outage_law s h).indepFun_cell_future hℓ j M
  let xP : Ω → ℝ := fun ω => cellInc ℓ ((D ω).linkPaused s h) j
  let yP : Ω → Fin M → ℝ := fun ω k => cellInc ℓ ((D ω).linkPaused s h) (j + (k : ℕ) + 1)
  let xO : Ω → ℝ := fun ω => cellInc ℓ ((D ω).outage s h) j
  let yO : Ω → Fin M → ℝ := fun ω k => cellInc ℓ ((D ω).outage s h) (j + (k : ℕ) + 1)
  have hpair_m : Measurable fun X : Time → ℝ =>
      (cellInc ℓ X j, fun k : Fin M => cellInc ℓ X (j + (k : ℕ) + 1)) :=
    (measurable_cellInc_path ℓ j).prodMk
      (measurable_pi_iff.mpr fun k => measurable_cellInc_path ℓ (j + (k : ℕ) + 1))
  have hmP1 : AEMeasurable xP P :=
    ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_linkPaused))).comp_aemeasurable hm
  have hmP2 : AEMeasurable yP P :=
    ((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp
      ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_linkPaused)))).comp_aemeasurable hm
  have hmO1 : AEMeasurable xO P :=
    ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_outage))).comp_aemeasurable hm
  have hmO2 : AEMeasurable yO P :=
    ((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp
      ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_outage)))).comp_aemeasurable hm
  have hPO_parts : IndepFun (fun ω => (xP ω, yP ω)) (fun ω => (xO ω, yO ω)) P :=
    ((hD.independent o).indepFun (show pP ≠ pO by simp [pP, pO])).comp hpair_m hpair_m
  have hPO := indepFun_prod_of_indepFun hmP1 hmP2 hmO1 hmO2 hP hO hPO_parts
  let extractLS : (Fin M → ℝ) × (Fin M → ℝ) → ℕ := fun v =>
    firstJumpOffset M fun k =>
      if hk : 1 ≤ k ∧ k < M then 0 < v.1 ⟨k - 1, by omega⟩ ∨ 0 < v.2 ⟨k - 1, by omega⟩ else False
  have hextractLS_m : Measurable extractLS := by
    refine measurable_firstJumpOffset M fun k => ?_
    by_cases hk : 1 ≤ k ∧ k < M
    · simp only [dite_eq_left hk]
      exact (measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_fst)).union
        (measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_snd))
    · simp only [dite_eq_right hk]; exact MeasurableSet.empty
  have hLS_eq : ∀ ω, extractLS (yP ω, yO ω) = firstLinkSlowJumpAfter m ℓ M r (D ω) j := fun ω => by
    refine firstJumpOffset_congr fun k hk => ?_
    have hk' : 1 ≤ k ∧ k < M := Finset.mem_Ico.mp hk
    rw [dite_eq_left hk']
    have hidx : j + (k - 1) + 1 = j + k := by omega
    simp only [yP, yO, hidx]; rfl
  have hPO_LS : IndepFun (fun ω => (xP ω, xO ω)) (fun ω => firstLinkSlowJumpAfter m ℓ M r (D ω) j) P :=
    (hPO.comp measurable_id hextractLS_m).congr (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall hLS_eq)
  let SPO : Set (Part H R) := {pP, pO}
  let SH : Set (Part H R) := {pH}
  have hdisj : Disjoint SPO SH := by rw [Set.disjoint_singleton_right]; simp [SPO, pP, pO, pH]
  let idxP : SPO := ⟨pP, by simp [SPO]⟩
  let idxO : SPO := ⟨pO, by simp [SPO]⟩
  let idxH : SH := ⟨pH, rfl⟩
  have hH_ind : IndepFun
      (fun ω => ((xP ω, xO ω), firstLinkSlowJumpAfter m ℓ M r (D ω) j))
      (fun ω => ((), firstHostJumpAfterRtt m f ℓ M r (D ω) j)) P := by
    have hi := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      (fun p => (measurable_part o p).comp_aemeasurable hm)
    let φ : ((p : SPO) → p.1.Val) → (ℝ × ℝ) × ℕ := fun v =>
      ((cellInc ℓ (v idxP) j, cellInc ℓ (v idxO) j),
       extractLS (fun k => cellInc ℓ (v idxP) (j + (k : ℕ) + 1),
         fun k => cellInc ℓ (v idxO) (j + (k : ℕ) + 1)))
    have hφ : Measurable φ :=
      (((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxP)).prodMk
        ((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxO))).prodMk
      (hextractLS_m.comp
        ((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp (measurable_pi_apply idxP)).prodMk
          (measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp (measurable_pi_apply idxO))))
    let ψ : ((p : SH) → p.1.Val) → Unit × ℕ := fun v =>
      ((), if f.hostPauseRate s = 0 then M
        else firstJumpOffset M fun k =>
          0 < (v idxH) ((j : ℝ) * ℓ + f.roundTrip s h + (k : ℝ) * ℓ)
            - (v idxH) ((j : ℝ) * ℓ + f.roundTrip s h + ((k - 1 : ℕ) : ℝ) * ℓ))
    have hψ : Measurable ψ := by
      refine measurable_const.prodMk ?_
      by_cases h0 : f.hostPauseRate s = 0
      · simp only [ite_eq_left h0]; exact measurable_const
      · simp only [ite_eq_right h0]
        have hH : Measurable (fun v : (p : SH) → p.1.Val => (v idxH : Time → ℝ)) :=
          measurable_pi_apply idxH
        refine measurable_firstJumpOffset M fun k => measurableSet_lt measurable_const ?_
        exact ((measurable_pi_apply ((j : ℝ) * ℓ + f.roundTrip s h + (k : ℝ) * ℓ)).comp hH).sub
          ((measurable_pi_apply ((j : ℝ) * ℓ + f.roundTrip s h + ((k - 1 : ℕ) : ℝ) * ℓ)).comp hH)
    refine (hi.comp hφ hψ).congr (Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · simp only [Function.comp_apply, φ, Prod.mk.injEq]
      exact ⟨⟨rfl, rfl⟩, hLS_eq ω⟩
    · simp only [Function.comp_apply, ψ, firstHostJumpAfterRtt]; rfl
  have hcomb := indepFun_prod_of_indepFun (hmP1.prodMk hmO1)
    ((measurable_firstLinkSlowJumpAfter m ℓ M r j).comp_aemeasurable hm)
    aemeasurable_const ((measurable_firstHostJumpAfterRtt m f ℓ M r j).comp_aemeasurable hm)
    hPO_LS (indepFun_const_left () _) hH_ind
  exact hcomb.comp measurable_fst (measurable_fst.min measurable_snd)

private theorem indep_cell_minLinkAllHost [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) (r : Fin R) (j : ℕ) :
    IndepFun
      (fun ω => (((cellInc ℓ ((D ω).linkPaused m.sender (m.host r)) j,
          cellInc ℓ ((D ω).outage m.sender (m.host r)) j),
        cellInc ℓ ((D ω).jitterCount m.sender (m.host r)) j),
        (D ω).jitterLevel m.sender (m.host r) 1))
      (fun ω => min (firstLinkAllJumpAfter m ℓ M r (D ω) j)
        (firstHostJumpAfterRtt m f ℓ M r (D ω) j)) P := by
  have _ := hD.prob
  have hm := hD.aemeasurable
  set s := m.sender
  set h := m.host r
  let o := refOrientation H
  let pP : Part H R := .linkPaused s h
  let pO : Part H R := .outage s h
  let pJ : Part H R := .jitterCount s h
  let pL : Part H R := .jitterLevel s h
  let pH : Part H R := .hostPaused s
  have hP := (hD.linkPaused_law s h).indepFun_cell_future hℓ j M
  have hO := (hD.outage_law s h).indepFun_cell_future hℓ j M
  have hJ := (hD.jitterCount_law s h).indepFun_cell_future hℓ j M
  let xP : Ω → ℝ := fun ω => cellInc ℓ ((D ω).linkPaused s h) j
  let yP : Ω → Fin M → ℝ := fun ω k => cellInc ℓ ((D ω).linkPaused s h) (j + (k : ℕ) + 1)
  let xO : Ω → ℝ := fun ω => cellInc ℓ ((D ω).outage s h) j
  let yO : Ω → Fin M → ℝ := fun ω k => cellInc ℓ ((D ω).outage s h) (j + (k : ℕ) + 1)
  let xJ : Ω → ℝ := fun ω => cellInc ℓ ((D ω).jitterCount s h) j
  let yJ : Ω → Fin M → ℝ := fun ω k => cellInc ℓ ((D ω).jitterCount s h) (j + (k : ℕ) + 1)
  have hpair_m : Measurable fun X : Time → ℝ =>
      (cellInc ℓ X j, fun k : Fin M => cellInc ℓ X (j + (k : ℕ) + 1)) :=
    (measurable_cellInc_path ℓ j).prodMk
      (measurable_pi_iff.mpr fun k => measurable_cellInc_path ℓ (j + (k : ℕ) + 1))
  have hmP1 : AEMeasurable xP P :=
    ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_linkPaused))).comp_aemeasurable hm
  have hmP2 : AEMeasurable yP P :=
    ((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp
      ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_linkPaused)))).comp_aemeasurable hm
  have hmO1 : AEMeasurable xO P :=
    ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_outage))).comp_aemeasurable hm
  have hmO2 : AEMeasurable yO P :=
    ((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp
      ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_outage)))).comp_aemeasurable hm
  have hmJ1 : AEMeasurable xJ P :=
    ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_jitterCount))).comp_aemeasurable hm
  have hmJ2 : AEMeasurable yJ P :=
    ((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp
      ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_jitterCount)))).comp_aemeasurable hm
  have hmL : AEMeasurable (fun ω => (D ω).jitterLevel s h 1) P :=
    ((measurable_pi_apply (1 : ℤ)).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_jitterLevel))).comp_aemeasurable hm
  have hPO_parts : IndepFun (fun ω => (xP ω, yP ω)) (fun ω => (xO ω, yO ω)) P :=
    ((hD.independent o).indepFun (show pP ≠ pO by simp [pP, pO])).comp hpair_m hpair_m
  have hPO := indepFun_prod_of_indepFun hmP1 hmP2 hmO1 hmO2 hP hO hPO_parts
  let SPO : Set (Part H R) := {pP, pO}
  let SJ : Set (Part H R) := {pJ}
  have hdisjPOJ : Disjoint SPO SJ := by rw [Set.disjoint_singleton_right]; simp [SPO, pP, pO, pJ]
  let idxP2 : SPO := ⟨pP, by simp [SPO]⟩
  let idxO2 : SPO := ⟨pO, by simp [SPO]⟩
  let idxJ1 : SJ := ⟨pJ, rfl⟩
  have hPOJ_parts : IndepFun (fun ω => ((xP ω, xO ω), (yP ω, yO ω))) (fun ω => (xJ ω, yJ ω)) P := by
    have hi := iIndepFun.indepFun_set₀ hdisjPOJ (hD.independent o)
      (fun p => (measurable_part o p).comp_aemeasurable hm)
    let φ : ((p : SPO) → p.1.Val) → (ℝ × ℝ) × ((Fin M → ℝ) × (Fin M → ℝ)) := fun v =>
      ((cellInc ℓ (v idxP2) j, cellInc ℓ (v idxO2) j),
       (fun k => cellInc ℓ (v idxP2) (j + (k : ℕ) + 1),
        fun k => cellInc ℓ (v idxO2) (j + (k : ℕ) + 1)))
    have hφ : Measurable φ :=
      (((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxP2)).prodMk
        ((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxO2))).prodMk
      ((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp (measurable_pi_apply idxP2)).prodMk
        (measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp (measurable_pi_apply idxO2)))
    exact hi.comp hφ (hpair_m.comp (measurable_pi_apply idxJ1))
  have hPOJ := indepFun_prod_of_indepFun (hmP1.prodMk hmO1) (hmP2.prodMk hmO2) hmJ1 hmJ2
    hPO hJ hPOJ_parts
  let extractLA : ((Fin M → ℝ) × (Fin M → ℝ)) × (Fin M → ℝ) → ℕ := fun v =>
    firstJumpOffset M fun k =>
      if hk : 1 ≤ k ∧ k < M then
        0 < v.1.1 ⟨k - 1, by omega⟩ ∨ 0 < v.1.2 ⟨k - 1, by omega⟩ ∨ 0 < v.2 ⟨k - 1, by omega⟩
      else False
  have hextractLA_m : Measurable extractLA := by
    refine measurable_firstJumpOffset M fun k => ?_
    by_cases hk : 1 ≤ k ∧ k < M
    · simp only [dite_eq_left hk]
      exact (measurableSet_lt measurable_const ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst))).union
        ((measurableSet_lt measurable_const ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))).union
          (measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_snd)))
    · simp only [dite_eq_right hk]; exact MeasurableSet.empty
  have hLA_eq : ∀ ω, extractLA ((yP ω, yO ω), yJ ω) = firstLinkAllJumpAfter m ℓ M r (D ω) j := fun ω => by
    refine firstJumpOffset_congr fun k hk => ?_
    have hk' : 1 ≤ k ∧ k < M := Finset.mem_Ico.mp hk
    rw [dite_eq_left hk']
    have hidx : j + (k - 1) + 1 = j + k := by omega
    simp only [yP, yO, yJ, hidx]; rfl
  have hPOJ_LA : IndepFun (fun ω => ((xP ω, xO ω), xJ ω))
      (fun ω => firstLinkAllJumpAfter m ℓ M r (D ω) j) P :=
    (hPOJ.comp measurable_id hextractLA_m).congr (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall hLA_eq)
  have hLH_ind : IndepFun (fun ω => (D ω).jitterLevel s h 1)
      (fun ω => firstHostJumpAfterRtt m f ℓ M r (D ω) j) P := by
    have hi := (hD.independent o).indepFun (show pL ≠ pH by simp [pL, pH])
    let ψ : (Time → ℝ) → ℕ := fun X =>
      if f.hostPauseRate s = 0 then M
      else firstJumpOffset M fun k =>
        0 < X ((j : ℝ) * ℓ + f.roundTrip s h + (k : ℝ) * ℓ)
          - X ((j : ℝ) * ℓ + f.roundTrip s h + ((k - 1 : ℕ) : ℝ) * ℓ)
    have hψ : Measurable ψ := by
      unfold ψ; by_cases h0 : f.hostPauseRate s = 0
      · simp only [ite_eq_left h0]; exact measurable_const
      · simp only [ite_eq_right h0]
        refine measurable_firstJumpOffset M fun k =>
          measurableSet_lt measurable_const
            ((measurable_pi_apply ((j : ℝ) * ℓ + f.roundTrip s h + (k : ℝ) * ℓ)).sub
              (measurable_pi_apply ((j : ℝ) * ℓ + f.roundTrip s h + ((k - 1 : ℕ) : ℝ) * ℓ)))
    exact hi.comp (measurable_pi_apply (1 : ℤ)) hψ
  let SPOJ : Set (Part H R) := {pP, pO, pJ}
  let SLH : Set (Part H R) := {pL, pH}
  have hdisjAll : Disjoint SPOJ SLH := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    simp only [SPOJ, SLH, Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with h | h <;> simp [pP, pO, pJ, pL, pH] at h
  let idxP3 : SPOJ := ⟨pP, by simp [SPOJ]⟩
  let idxO3 : SPOJ := ⟨pO, by simp [SPOJ]⟩
  let idxJ3 : SPOJ := ⟨pJ, by simp [SPOJ]⟩
  let idxL2 : SLH := ⟨pL, by simp [SLH]⟩
  let idxH2 : SLH := ⟨pH, by simp [SLH]⟩
  have hAll_parts : IndepFun
      (fun ω => (((xP ω, xO ω), xJ ω), firstLinkAllJumpAfter m ℓ M r (D ω) j))
      (fun ω => ((D ω).jitterLevel s h 1, firstHostJumpAfterRtt m f ℓ M r (D ω) j)) P := by
    have hi := iIndepFun.indepFun_set₀ hdisjAll (hD.independent o)
      (fun p => (measurable_part o p).comp_aemeasurable hm)
    let φ : ((p : SPOJ) → p.1.Val) → ((ℝ × ℝ) × ℝ) × ℕ := fun v =>
      (((cellInc ℓ (v idxP3) j, cellInc ℓ (v idxO3) j), cellInc ℓ (v idxJ3) j),
       extractLA (((fun k => cellInc ℓ (v idxP3) (j + (k : ℕ) + 1)),
         (fun k => cellInc ℓ (v idxO3) (j + (k : ℕ) + 1))),
         (fun k => cellInc ℓ (v idxJ3) (j + (k : ℕ) + 1))))
    have hφ : Measurable φ :=
      ((((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxP3)).prodMk
        ((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxO3))).prodMk
        ((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxJ3))).prodMk
      (hextractLA_m.comp
        (((measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp (measurable_pi_apply idxP3)).prodMk
          (measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp (measurable_pi_apply idxO3))).prodMk
          (measurable_pi_iff.mpr fun k : Fin M => (measurable_cellInc_path ℓ (j + (k : ℕ) + 1)).comp (measurable_pi_apply idxJ3))))
    let ψ : ((p : SLH) → p.1.Val) → ℝ × ℕ := fun v =>
      ((v idxL2) (1 : ℤ),
       if f.hostPauseRate s = 0 then M
       else firstJumpOffset M fun k =>
         0 < (v idxH2) ((j : ℝ) * ℓ + f.roundTrip s h + (k : ℝ) * ℓ)
           - (v idxH2) ((j : ℝ) * ℓ + f.roundTrip s h + ((k - 1 : ℕ) : ℝ) * ℓ))
    have hψ : Measurable ψ := by
      refine ((measurable_pi_apply (1 : ℤ)).comp (measurable_pi_apply idxL2)).prodMk ?_
      by_cases h0 : f.hostPauseRate s = 0
      · simp only [ite_eq_left h0]; exact measurable_const
      · simp only [ite_eq_right h0]
        have hH : Measurable (fun v : (p : SLH) → p.1.Val => (v idxH2 : Time → ℝ)) :=
          measurable_pi_apply idxH2
        refine measurable_firstJumpOffset M fun k => measurableSet_lt measurable_const ?_
        exact ((measurable_pi_apply ((j : ℝ) * ℓ + f.roundTrip s h + (k : ℝ) * ℓ)).comp hH).sub
          ((measurable_pi_apply ((j : ℝ) * ℓ + f.roundTrip s h + ((k - 1 : ℕ) : ℝ) * ℓ)).comp hH)
    refine (hi.comp hφ hψ).congr (Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · simp only [Function.comp_apply, φ, Prod.mk.injEq]
      exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, hLA_eq ω⟩
    · simp only [Function.comp_apply, ψ, firstHostJumpAfterRtt]; rfl
  have hcomb := indepFun_prod_of_indepFun ((hmP1.prodMk hmO1).prodMk hmJ1)
    ((measurable_firstLinkAllJumpAfter m ℓ M r j).comp_aemeasurable hm)
    hmL ((measurable_firstHostJumpAfterRtt m f ℓ M r j).comp_aemeasurable hm)
    hPOJ_LA hLH_ind hAll_parts
  exact hcomb.comp measurable_id (measurable_fst.min measurable_snd)

/-! ## Pure `d₂`-integral lower bounds for all four disturbance types -/

/-- Pure `d₂`-integral lower bound for sender host pauses at buffer level `B₀ ≥ 0`. -/
theorem Prior.lintegral_host_cell_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {wM wD u C_cap ℓ : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} (hr : m.host r ≠ m.sender) (j : ℕ)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    let s := m.sender
    let h := m.host r
    let sep := if f.hostPauseRate s = 0 then (0 : ℝ) else f.roundTrip s h
    let off := hostDriftOffset m f u r + Real.exp m.clockTolerance * ℓ
    ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r B₀
      ≤ ∫⁻ ω, {ω' | 0 < f.hostPauseRate s
            ∧ cellInc ℓ ((D ω').linkPaused s h) j = 0
            ∧ cellInc ℓ ((D ω').outage s h) j = 0
            ∧ 0 < cellInc ℓ ((D ω').hostPaused s) j}.indicator
          (fun ω' => eventStallCap m wM wD u C_cap B₀ off
            (min (cellInc ℓ ((D ω').hostPaused s) j)
              (((firstSlowJumpAfter m ℓ M r (D ω') j - 1 : ℕ) : ℝ) * ℓ - sep))) ω ∂P := by
  dsimp only
  have _ := hD.prob
  have hm := hD.aemeasurable
  set s := m.sender
  set h := m.host r
  set lamS := slowRate m f r
  set sep := if f.hostPauseRate s = 0 then (0 : ℝ) else f.roundTrip s h
  set off := hostDriftOffset m f u r + Real.exp m.clockTolerance * ℓ
  have hoff_nn : 0 ≤ off :=
    add_nonneg (hostDriftOffset_nonneg m f hu0 r) (mul_nonneg (Real.exp_pos _).le hℓ.le)
  by_cases hhr0 : f.hostPauseRate s = 0
  · unfold hostCurveDisc
    rw [ite_eq_right hr]
    simp only [s] at hhr0
    simp [hhr0]
  · have hhrpos : 0 < f.hostPauseRate s := lt_of_le_of_ne (f.hostPauseRate_nonneg s) (Ne.symm hhr0)
    have hsep : 0 ≤ sep := by simp only [sep, ite_eq_right hhr0]; exact (f.roundTrip_pos s h).le
    let g_shift : ℝ → ℝ≥0∞ := fun t => eventStallCap m wM wD u C_cap B₀ off (t - sep)
    have hg_mono : Monotone g_shift := fun a b hab =>
      eventStallCap_mono_L m hwM hwD hu1 C_cap B₀ off (by linarith)
    have hg0 : ∀ t ≤ 0, g_shift t = 0 := fun t ht =>
      eventStallCap_zero_of_L_nonpos m hu1 hB₀ hoff_nn (by linarith)
    have hg_m : Measurable g_shift :=
      (measurable_eventStallCap m wM wD u C_cap B₀ off).comp (measurable_id.sub measurable_const)
    let f2 : ((ℝ × ℝ) × ℝ) → ℕ → ℝ≥0∞ := fun v z =>
      if v.1.1 = 0 ∧ v.1.2 = 0 ∧ 0 < v.2 then
        g_shift (min (v.2 + sep) (((z - 1 : ℕ) : ℝ) * ℓ))
      else 0
    have hf2_m : Measurable fun p : (((ℝ × ℝ) × ℝ) × ℕ) => f2 p.1 p.2 := by
      have hset : MeasurableSet {p : (((ℝ × ℝ) × ℝ) × ℕ) | p.1.1.1 = 0 ∧ p.1.1.2 = 0 ∧ 0 < p.1.2} :=
        ((measurableSet_singleton 0).preimage (measurable_fst.comp (measurable_fst.comp measurable_fst))).inter
          (((measurableSet_singleton 0).preimage (measurable_snd.comp (measurable_fst.comp measurable_fst))).inter
            (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst)))
      have hval : Measurable fun p : (((ℝ × ℝ) × ℝ) × ℕ) =>
          g_shift (min (p.1.2 + sep) (((p.2 - 1 : ℕ) : ℝ) * ℓ)) :=
        hg_m.comp (((measurable_snd.comp measurable_fst).add measurable_const).min
          (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
            (measurable_snd.sub measurable_const)).mul measurable_const))
      exact Measurable.ite hset hval measurable_const
    have hrew : ∀ ω, {ω' | 0 < f.hostPauseRate s
            ∧ cellInc ℓ ((D ω').linkPaused s h) j = 0
            ∧ cellInc ℓ ((D ω').outage s h) j = 0
            ∧ 0 < cellInc ℓ ((D ω').hostPaused s) j}.indicator
          (fun ω' => eventStallCap m wM wD u C_cap B₀ off
            (min (cellInc ℓ ((D ω').hostPaused s) j)
              (((firstSlowJumpAfter m ℓ M r (D ω') j - 1 : ℕ) : ℝ) * ℓ - sep))) ω
        = f2 ((cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j),
            cellInc ℓ ((D ω).hostPaused s) j) (firstSlowJumpAfter m ℓ M r (D ω) j) := fun ω => by
      have hmin : min (cellInc ℓ ((D ω).hostPaused s) j)
            (((firstSlowJumpAfter m ℓ M r (D ω) j - 1 : ℕ) : ℝ) * ℓ - sep)
          = min (cellInc ℓ ((D ω).hostPaused s) j + sep)
            (((firstSlowJumpAfter m ℓ M r (D ω) j - 1 : ℕ) : ℝ) * ℓ) - sep := by
        symm; rw [← min_sub_sub_right, add_sub_cancel_right]
      unfold f2 g_shift
      by_cases hc : cellInc ℓ ((D ω).linkPaused s h) j = 0
          ∧ cellInc ℓ ((D ω).outage s h) j = 0 ∧ 0 < cellInc ℓ ((D ω).hostPaused s) j
      · have hmem : ω ∈ {ω' | 0 < f.hostPauseRate s
            ∧ cellInc ℓ ((D ω').linkPaused s h) j = 0
            ∧ cellInc ℓ ((D ω').outage s h) j = 0
            ∧ 0 < cellInc ℓ ((D ω').hostPaused s) j} := ⟨hhrpos, hc⟩
        rw [Set.indicator_of_mem hmem, ite_eq_left hc, hmin]
      · have hnmem : ω ∉ {ω' | 0 < f.hostPauseRate s
            ∧ cellInc ℓ ((D ω').linkPaused s h) j = 0
            ∧ cellInc ℓ ((D ω').outage s h) j = 0
            ∧ 0 < cellInc ℓ ((D ω').hostPaused s) j} := fun h' => hc h'.2
        rw [Set.indicator_of_notMem hnmem, ite_eq_right hc]
    simp_rw [hrew]
    have hX_m : AEMeasurable (fun ω => ((cellInc ℓ ((D ω).linkPaused s h) j,
        cellInc ℓ ((D ω).outage s h) j), cellInc ℓ ((D ω).hostPaused s) j)) P := by
      have hm1 : Measurable fun d : Draw H R => ((cellInc ℓ (d.linkPaused s h) j,
          cellInc ℓ (d.outage s h) j), cellInc ℓ (d.hostPaused s) j) :=
        (((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
            ((measurable_pi_apply s).comp measurable_draw_linkPaused))).prodMk
          ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
            ((measurable_pi_apply s).comp measurable_draw_outage)))).prodMk
          ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply s).comp measurable_draw_hostPaused))
      exact hm1.comp_aemeasurable hm
    have hZ_m : AEMeasurable (fun ω => firstSlowJumpAfter m ℓ M r (D ω) j) P :=
      (measurable_firstSlowJumpAfter m ℓ M r j).comp_aemeasurable hm
    rw [IndepFun.lintegral_eq_lintegral_lintegral hX_m hZ_m (indep_cell_firstSlow hD hℓ M r j) hf2_m]
    have hinner : ∀ ω₁, ∫⁻ ω₂, f2 ((cellInc ℓ ((D ω₁).linkPaused s h) j,
            cellInc ℓ ((D ω₁).outage s h) j), cellInc ℓ ((D ω₁).hostPaused s) j)
          (firstSlowJumpAfter m ℓ M r (D ω₂) j) ∂P
        = if cellInc ℓ ((D ω₁).linkPaused s h) j = 0
            ∧ cellInc ℓ ((D ω₁).outage s h) j = 0
            ∧ 0 < cellInc ℓ ((D ω₁).hostPaused s) j then
          discreteCellSum lamS ℓ M g_shift (cellInc ℓ ((D ω₁).hostPaused s) j + sep)
        else 0 := fun ω₁ => by
      unfold f2
      by_cases hc : cellInc ℓ ((D ω₁).linkPaused s h) j = 0
          ∧ cellInc ℓ ((D ω₁).outage s h) j = 0 ∧ 0 < cellInc ℓ ((D ω₁).hostPaused s) j
      · simp only [ite_eq_left hc]
        have _ : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hm).mpr hD.prob
        have hm_comp : Measurable fun d : Draw H R =>
            g_shift (min (cellInc ℓ ((D ω₁).hostPaused s) j + sep)
              (((firstSlowJumpAfter m ℓ M r d j - 1 : ℕ) : ℝ) * ℓ)) :=
          hg_m.comp (measurable_const.min
            (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
              ((measurable_firstSlowJumpAfter m ℓ M r j).sub measurable_const)).mul measurable_const))
        rw [← lintegral_map' hm_comp.aemeasurable hm]
        refine lintegral_eq_discreteCellSum (slowRate_nonneg m f r) hℓ hM
          (measurable_firstSlowJumpAfter m ℓ M r j)
          (fun d => firstJumpOffset_ge_one hM _) (fun d => firstJumpOffset_le M _)
          (fun k hk => ?_) g_shift _
        rw [Measure.map_apply_of_aemeasurable hm (measurableSet_lt measurable_const (measurable_firstSlowJumpAfter m ℓ M r j))]
        exact hD.surv_firstSlowJumpAfter hℓ r j hk
      · simp [hc]
    simp_rw [hinner]
    let o := refOrientation H
    let pP : Part H R := .linkPaused s h
    let pO : Part H R := .outage s h
    let pH : Part H R := .hostPaused s
    let SPO : Set (Part H R) := {pP, pO}
    let SH : Set (Part H R) := {pH}
    have hdisj : Disjoint SPO SH := by rw [Set.disjoint_singleton_right]; simp [SPO, pP, pO, pH]
    let idxP : SPO := ⟨pP, by simp [SPO]⟩
    let idxO : SPO := ⟨pO, by simp [SPO]⟩
    let idxH : SH := ⟨pH, rfl⟩
    have hind_PO_H : IndepFun
        (fun ω => (cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j))
        (fun ω => cellInc ℓ ((D ω).hostPaused s) j) P := by
      have hi := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
        (fun p => (measurable_part o p).comp_aemeasurable hm)
      exact hi.comp
        (((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxP)).prodMk
          ((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxO)))
        ((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxH))
    let q : (ℝ × ℝ) → ℝ → ℝ≥0∞ := fun po L =>
      if po.1 = 0 ∧ po.2 = 0 ∧ 0 < L then discreteCellSum lamS ℓ M g_shift (L + sep) else 0
    have hq_m : Measurable fun p : (ℝ × ℝ) × ℝ => q p.1 p.2 := by
      have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.1 = 0 ∧ p.1.2 = 0 ∧ 0 < p.2} :=
        ((measurableSet_singleton 0).preimage (measurable_fst.comp measurable_fst)).inter
          (((measurableSet_singleton 0).preimage (measurable_snd.comp measurable_fst)).inter
            (measurableSet_lt measurable_const measurable_snd))
      have hdcs : Measurable fun L : ℝ => discreteCellSum lamS ℓ M g_shift (L + sep) :=
        (show Monotone fun L : ℝ => discreteCellSum lamS ℓ M g_shift (L + sep) from
          fun a b hab => discreteCellSum_mono_L hg_mono (by linarith)).measurable
      exact Measurable.ite hset (hdcs.comp measurable_snd) measurable_const
    have hPO_m : AEMeasurable
        (fun ω => (cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j)) P :=
      (((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
          ((measurable_pi_apply s).comp measurable_draw_linkPaused))).prodMk
        ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
          ((measurable_pi_apply s).comp measurable_draw_outage)))).comp_aemeasurable hm
    have hH_m : AEMeasurable (fun ω => cellInc ℓ ((D ω).hostPaused s) j) P :=
      ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply s).comp measurable_draw_hostPaused)).comp_aemeasurable hm
    change _ ≤ ∫⁻ ω₁, q (cellInc ℓ ((D ω₁).linkPaused s h) j, cellInc ℓ ((D ω₁).outage s h) j)
      (cellInc ℓ ((D ω₁).hostPaused s) j) ∂P
    rw [IndepFun.lintegral_eq_lintegral_lintegral hPO_m hH_m hind_PO_H hq_m]
    have hPO_prob : P {ω | cellInc ℓ ((D ω).linkPaused s h) j = 0
          ∧ cellInc ℓ ((D ω).outage s h) j = 0}
        = ENNReal.ofReal (Real.exp (-(f.linkPauseRate s h + f.outageRate s h) * ℓ)) := by
      have hi2 := ((hD.independent o).indepFun (show pP ≠ pO by simp [pP, pO])).comp
        (measurable_cellInc_path ℓ j) (measurable_cellInc_path ℓ j)
      have hpre := (indepFun_iff_measure_inter_preimage_eq_mul.mp hi2) {0} {0}
        (measurableSet_singleton 0) (measurableSet_singleton 0)
      have heqS : {ω | cellInc ℓ ((D ω).linkPaused s h) j = 0 ∧ cellInc ℓ ((D ω).outage s h) j = 0}
          = ((fun ω => cellInc ℓ ((D ω).linkPaused s h) j) ⁻¹' {0})
            ∩ ((fun ω => cellInc ℓ ((D ω).outage s h) j) ⁻¹' {0}) := rfl
      have hpre' : P (((fun ω => cellInc ℓ ((D ω).linkPaused s h) j) ⁻¹' {0})
            ∩ ((fun ω => cellInc ℓ ((D ω).outage s h) j) ⁻¹' {0}))
          = P ((fun ω => cellInc ℓ ((D ω).linkPaused s h) j) ⁻¹' {0})
            * P ((fun ω => cellInc ℓ ((D ω).outage s h) j) ⁻¹' {0}) := hpre
      rw [heqS, hpre']
      have := f.linkPauseLength_prob s h
      have := f.outageLength_prob s h
      have hdiff : ((j + 1 : ℕ) : ℝ) * ℓ - (j : ℝ) * ℓ = ℓ := by push_cast; ring
      have hp1 : P ((fun ω => cellInc ℓ ((D ω).linkPaused s h) j) ⁻¹' {0})
          = ENNReal.ofReal (Real.exp (-f.linkPauseRate s h * ℓ)) := by
        have h1 := (hD.linkPaused_law s h).measure_sub_eq_zero (f.linkPauseRate_nonneg s h)
          (f.linkPauseLength_pos s h) (a := (j : ℝ) * ℓ) (b := ((j + 1 : ℕ) : ℝ) * ℓ)
          (by push_cast; linarith)
        rw [hdiff] at h1; exact h1
      have hp2 : P ((fun ω => cellInc ℓ ((D ω).outage s h) j) ⁻¹' {0})
          = ENNReal.ofReal (Real.exp (-f.outageRate s h * ℓ)) := by
        have h1 := (hD.outage_law s h).measure_sub_eq_zero (f.outageRate_nonneg s h)
          (f.outageLength_pos s h) (a := (j : ℝ) * ℓ) (b := ((j + 1 : ℕ) : ℝ) * ℓ)
          (by push_cast; linarith)
        rw [hdiff] at h1; exact h1
      rw [hp1, hp2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    have hsplit_q : ∀ ω₁, ∫⁻ ω₂, q (cellInc ℓ ((D ω₁).linkPaused s h) j,
            cellInc ℓ ((D ω₁).outage s h) j) (cellInc ℓ ((D ω₂).hostPaused s) j) ∂P
        = ({ω | cellInc ℓ ((D ω).linkPaused s h) j = 0 ∧ cellInc ℓ ((D ω).outage s h) j = 0}).indicator
            (fun _ => ∫⁻ ω₂, ({ω' | 0 < cellInc ℓ ((D ω').hostPaused s) j}).indicator
              (fun ω' => discreteCellSum lamS ℓ M g_shift (cellInc ℓ ((D ω').hostPaused s) j + sep)) ω₂ ∂P)
            ω₁ := fun ω₁ => by
      by_cases hpo : cellInc ℓ ((D ω₁).linkPaused s h) j = 0 ∧ cellInc ℓ ((D ω₁).outage s h) j = 0
      · rw [Set.indicator_of_mem hpo]
        refine lintegral_congr fun ω₂ => ?_
        unfold q
        by_cases hh : 0 < cellInc ℓ ((D ω₂).hostPaused s) j
        · rw [ite_eq_left ⟨hpo.1, hpo.2, hh⟩, Set.indicator_of_mem hh]
        · rw [ite_eq_right (fun h' => hh h'.2.2), Set.indicator_of_notMem hh]
      · rw [Set.indicator_of_notMem hpo]
        refine (lintegral_eq_zero_iff' ?_).mpr (Eventually.of_forall fun ω₂ => ?_)
        · exact (hq_m.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable hH_m
        · unfold q; exact ite_eq_right fun h' => hpo ⟨h'.1, h'.2.1⟩
    simp_rw [hsplit_q]
    have hPO_nm : NullMeasurableSet {ω | cellInc ℓ ((D ω).linkPaused s h) j = 0
        ∧ cellInc ℓ ((D ω).outage s h) j = 0} P :=
      hPO_m.nullMeasurable (((measurableSet_singleton 0).preimage measurable_fst).inter
        ((measurableSet_singleton 0).preimage measurable_snd))
    rw [lintegral_indicator_const₀ hPO_nm, hPO_prob]
    have := f.hostPauseLength_prob s
    have hdiff : ((j + 1 : ℕ) : ℝ) * ℓ - (j : ℝ) * ℓ = ℓ := by push_cast; ring
    have hHlaw := (hD.hostPaused_law s).law ((j : ℝ) * ℓ) (((j + 1 : ℕ) : ℝ) * ℓ) (by push_cast; linarith)
    rw [hdiff] at hHlaw
    have hHdcs_m : Measurable fun L : ℝ => discreteCellSum lamS ℓ M g_shift (L + sep) :=
      (show Monotone fun L : ℝ => discreteCellSum lamS ℓ M g_shift (L + sep) from
        fun a b hab => discreteCellSum_mono_L hg_mono (by linarith)).measurable
    have hHint_eq : ∫⁻ ω₂, ({ω' | 0 < cellInc ℓ ((D ω').hostPaused s) j}).indicator
          (fun ω' => discreteCellSum lamS ℓ M g_shift (cellInc ℓ ((D ω').hostPaused s) j + sep)) ω₂ ∂P
        = ∫⁻ L in Set.Ioi (0 : ℝ), discreteCellSum lamS ℓ M g_shift (L + sep)
            ∂(pauseLaw (Real.toNNReal (f.hostPauseRate s * ℓ)) (f.hostPauseLength s)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← hHlaw.map_eq,
        lintegral_map' (hHdcs_m.indicator measurableSet_Ioi).aemeasurable hHlaw.aemeasurable]
      refine lintegral_congr fun ω₂ => ?_
      change _ = (Set.Ioi (0 : ℝ)).indicator (fun L => discreteCellSum lamS ℓ M g_shift (L + sep))
        (cellInc ℓ ((D ω₂).hostPaused s) j)
      by_cases hh : 0 < cellInc ℓ ((D ω₂).hostPaused s) j <;> simp [hh]
    rw [hHint_eq]
    have hHge := lintegral_pauseLaw_Ioi_ge_one (Real.toNNReal (f.hostPauseRate s * ℓ))
      (f.hostPauseLength_pos s) (fun L => discreteCellSum lamS ℓ M g_shift (L + sep))
    rw [Real.coe_toNNReal _ (mul_nonneg hhrpos.le hℓ.le)] at hHge
    have hinner_ge : ∀ L : ℝ,
        ENNReal.ofReal (Real.exp (-lamS * ℓ)) * ENNReal.ofReal (Real.exp (-lamS * sep))
          * expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
              (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - sep - ℓ))
        ≤ discreteCellSum lamS ℓ M g_shift (L + sep) := fun L => by
      have h1 := exp_mul_expTruncate_min_le_discreteCellSum (slowRate_nonneg m f r) hℓ hM
        hg_mono hg0 (L + sep)
      have harg : min (L + sep) (((M - 1 : ℕ) : ℝ) * ℓ) - ℓ
          = min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - sep - ℓ) + sep := by
        rw [← min_sub_sub_right, ← min_add_add_right]
        congr 1 <;> ring
      rw [harg, expTruncate_shift_arg (slowRate_nonneg m f r) hsep
        (fun t ht => eventStallCap_zero_of_L_nonpos m hu1 hB₀ hoff_nn ht), ← mul_assoc] at h1
      exact h1
    have hHge2 : ENNReal.ofReal (Real.exp (-(f.hostPauseRate s * ℓ)) * (f.hostPauseRate s * ℓ))
          * (ENNReal.ofReal (Real.exp (-lamS * ℓ)) * ENNReal.ofReal (Real.exp (-lamS * sep))
            * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
                (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - sep - ℓ)) ∂(f.hostPauseLength s))
        ≤ ∫⁻ L in Set.Ioi (0 : ℝ), discreteCellSum lamS ℓ M g_shift (L + sep)
            ∂(pauseLaw (Real.toNNReal (f.hostPauseRate s * ℓ)) (f.hostPauseLength s)) := by
      refine le_trans ?_ hHge
      refine mul_le_mul_right ?_ _
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      exact lintegral_mono hinner_ge
    unfold hostCurveDisc
    rw [ite_eq_right hr]
    calc ENNReal.ofReal ℓ
          * (ENNReal.ofReal (f.hostPauseRate s * Real.exp (-lamS * sep) * Real.exp (-2 * lamS * ℓ))
            * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
                (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - sep - ℓ)) ∂(f.hostPauseLength s))
        = (ENNReal.ofReal (Real.exp (-(f.linkPauseRate s h + f.outageRate s h) * ℓ))
            * (ENNReal.ofReal (Real.exp (-(f.hostPauseRate s * ℓ)) * (f.hostPauseRate s * ℓ))
              * (ENNReal.ofReal (Real.exp (-lamS * ℓ)) * ENNReal.ofReal (Real.exp (-lamS * sep)))))
          * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
              (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - sep - ℓ)) ∂(f.hostPauseLength s) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hℓ.le]
          congr 1
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (mul_nonneg hhrpos.le hℓ.le)),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          have hexp : Real.exp (-(f.linkPauseRate s h + f.outageRate s h) * ℓ)
                * Real.exp (-(f.hostPauseRate s * ℓ)) * Real.exp (-lamS * ℓ)
              = Real.exp (-2 * lamS * ℓ) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold lamS slowRate; ring
          calc ℓ * (f.hostPauseRate s * Real.exp (-lamS * sep) * Real.exp (-2 * lamS * ℓ))
              = (f.hostPauseRate s * ℓ) * Real.exp (-lamS * sep)
                  * (Real.exp (-(f.linkPauseRate s h + f.outageRate s h) * ℓ)
                    * Real.exp (-(f.hostPauseRate s * ℓ)) * Real.exp (-lamS * ℓ)) := by
                  rw [hexp]; ring
            _ = _ := by ring
      _ = (ENNReal.ofReal (Real.exp (-(f.hostPauseRate s * ℓ)) * (f.hostPauseRate s * ℓ))
            * (ENNReal.ofReal (Real.exp (-lamS * ℓ)) * ENNReal.ofReal (Real.exp (-lamS * sep))
              * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
                  (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - sep - ℓ)) ∂(f.hostPauseLength s)))
          * ENNReal.ofReal (Real.exp (-(f.linkPauseRate s h + f.outageRate s h) * ℓ)) := by ac_rfl
      _ ≤ _ := mul_le_mul_left hHge2 _

/-- Pure `d₂`-integral lower bound for link pauses at buffer level `B₀ ≥ 0`. -/
theorem Prior.lintegral_linkPause_cell_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {wM wD u C_cap ℓ : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) (r : Fin R) (j : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    let s := m.sender
    let h := m.host r
    let lamS := slowRate m f r
    let off := Real.exp m.clockTolerance * ℓ
    ENNReal.ofReal ℓ
        * (ENNReal.ofReal (f.linkPauseRate s h * Real.exp (-3 * lamS * ℓ))
          * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
              (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.linkPauseLength s h))
      ≤ ∫⁻ ω, {ω' | 0 < cellInc ℓ ((D ω').linkPaused s h) j
            ∧ cellInc ℓ ((D ω').outage s h) j = 0}.indicator
          (fun ω' => eventStallCap m wM wD u C_cap B₀ off
            (min (cellInc ℓ ((D ω').linkPaused s h) j)
              (((min (firstLinkSlowJumpAfter m ℓ M r (D ω') j)
                (firstHostJumpAfterRtt m f ℓ M r (D ω') j) - 1 : ℕ) : ℝ) * ℓ - ℓ))) ω ∂P := by
  dsimp only
  have _ := hD.prob
  have hm := hD.aemeasurable
  set s := m.sender
  set h := m.host r
  set lamS := slowRate m f r
  set off := Real.exp m.clockTolerance * ℓ
  have hoff_nn : 0 ≤ off := mul_nonneg (Real.exp_pos _).le hℓ.le
  let g_shift : ℝ → ℝ≥0∞ := fun t => eventStallCap m wM wD u C_cap B₀ off (t - ℓ)
  have hg_mono : Monotone g_shift := fun a b hab =>
    eventStallCap_mono_L m hwM hwD hu1 C_cap B₀ off (by linarith)
  have hg0 : ∀ t ≤ 0, g_shift t = 0 := fun t ht =>
    eventStallCap_zero_of_L_nonpos m hu1 hB₀ hoff_nn (by linarith)
  have hg_m : Measurable g_shift :=
    (measurable_eventStallCap m wM wD u C_cap B₀ off).comp (measurable_id.sub measurable_const)
  let Z : Draw H R → ℕ := fun d =>
    min (firstLinkSlowJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j)
  have hZm : Measurable Z :=
    (measurable_firstLinkSlowJumpAfter m ℓ M r j).min (measurable_firstHostJumpAfterRtt m f ℓ M r j)
  let f2 : (ℝ × ℝ) → ℕ → ℝ≥0∞ := fun po z =>
    if 0 < po.1 ∧ po.2 = 0 then g_shift (min (po.1 + ℓ) (((z - 1 : ℕ) : ℝ) * ℓ)) else 0
  have hf2_m : Measurable fun p : (ℝ × ℝ) × ℕ => f2 p.1 p.2 := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × ℕ | 0 < p.1.1 ∧ p.1.2 = 0} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton 0).preimage (measurable_snd.comp measurable_fst))
    have hval : Measurable fun p : (ℝ × ℝ) × ℕ => g_shift (min (p.1.1 + ℓ) (((p.2 - 1 : ℕ) : ℝ) * ℓ)) :=
      hg_m.comp (((measurable_fst.comp measurable_fst).add measurable_const).min
        (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
          (measurable_snd.sub measurable_const)).mul measurable_const))
    exact Measurable.ite hset hval measurable_const
  have hrew : ∀ ω, {ω' | 0 < cellInc ℓ ((D ω').linkPaused s h) j
          ∧ cellInc ℓ ((D ω').outage s h) j = 0}.indicator
        (fun ω' => eventStallCap m wM wD u C_cap B₀ off
          (min (cellInc ℓ ((D ω').linkPaused s h) j) (((Z (D ω') - 1 : ℕ) : ℝ) * ℓ - ℓ))) ω
      = f2 (cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j) (Z (D ω)) := fun ω => by
    have hmin : min (cellInc ℓ ((D ω).linkPaused s h) j) (((Z (D ω) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        = min (cellInc ℓ ((D ω).linkPaused s h) j + ℓ) (((Z (D ω) - 1 : ℕ) : ℝ) * ℓ) - ℓ := by
      symm; rw [← min_sub_sub_right, add_sub_cancel_right]
    unfold f2 g_shift
    by_cases hc : 0 < cellInc ℓ ((D ω).linkPaused s h) j ∧ cellInc ℓ ((D ω).outage s h) j = 0
    · rw [Set.indicator_of_mem hc, ite_eq_left hc, hmin]
    · rw [Set.indicator_of_notMem hc, ite_eq_right hc]
  have hrew_int : ∫⁻ ω, {ω' | 0 < cellInc ℓ ((D ω').linkPaused s h) j
          ∧ cellInc ℓ ((D ω').outage s h) j = 0}.indicator
        (fun ω' => eventStallCap m wM wD u C_cap B₀ off
          (min (cellInc ℓ ((D ω').linkPaused s h) j)
            (((min (firstLinkSlowJumpAfter m ℓ M r (D ω') j)
              (firstHostJumpAfterRtt m f ℓ M r (D ω') j) - 1 : ℕ) : ℝ) * ℓ - ℓ))) ω ∂P
      = ∫⁻ ω, f2 (cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j) (Z (D ω)) ∂P :=
    lintegral_congr hrew
  rw [hrew_int]
  let o := refOrientation H
  let pP : Part H R := .linkPaused s h
  let pO : Part H R := .outage s h
  have hPO_m : AEMeasurable
      (fun ω => (cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j)) P :=
    (((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
        ((measurable_pi_apply s).comp measurable_draw_linkPaused))).prodMk
      ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
        ((measurable_pi_apply s).comp measurable_draw_outage)))).comp_aemeasurable hm
  have hZD_m : AEMeasurable (fun ω => Z (D ω)) P := hZm.comp_aemeasurable hm
  rw [IndepFun.lintegral_eq_lintegral_lintegral hPO_m hZD_m
    (indep_cell_minLinkSlowHost hD hℓ M r j) hf2_m]
  have hinner : ∀ ω₁, ∫⁻ ω₂, f2 (cellInc ℓ ((D ω₁).linkPaused s h) j,
          cellInc ℓ ((D ω₁).outage s h) j) (Z (D ω₂)) ∂P
      = if 0 < cellInc ℓ ((D ω₁).linkPaused s h) j ∧ cellInc ℓ ((D ω₁).outage s h) j = 0 then
        discreteCellSum lamS ℓ M g_shift (cellInc ℓ ((D ω₁).linkPaused s h) j + ℓ)
      else 0 := fun ω₁ => by
    unfold f2
    by_cases hc : 0 < cellInc ℓ ((D ω₁).linkPaused s h) j ∧ cellInc ℓ ((D ω₁).outage s h) j = 0
    · simp only [ite_eq_left hc]
      have _ : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hm).mpr hD.prob
      have hm_comp : Measurable fun d : Draw H R =>
          g_shift (min (cellInc ℓ ((D ω₁).linkPaused s h) j + ℓ) (((Z d - 1 : ℕ) : ℝ) * ℓ)) :=
        hg_m.comp (measurable_const.min
          (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
            (hZm.sub measurable_const)).mul measurable_const))
      rw [← lintegral_map' hm_comp.aemeasurable hm]
      refine lintegral_eq_discreteCellSum (slowRate_nonneg m f r) hℓ hM hZm
        (fun d => le_min (firstJumpOffset_ge_one hM _) (by
          unfold firstHostJumpAfterRtt; split_ifs; exact hM; exact firstJumpOffset_ge_one hM _))
        (fun d => (min_le_left _ _).trans (firstJumpOffset_le M _))
        (fun k hk => ?_) g_shift _
      rw [Measure.map_apply_of_aemeasurable hm (measurableSet_lt measurable_const hZm)]
      exact hD.surv_min_linkSlow_hostRtt hℓ r j hk
    · simp [hc]
  simp_rw [hinner]
  have hind_PO : IndepFun (fun ω => cellInc ℓ ((D ω).linkPaused s h) j)
      (fun ω => cellInc ℓ ((D ω).outage s h) j) P :=
    ((hD.independent o).indepFun (show pP ≠ pO by simp [pP, pO])).comp
      (measurable_cellInc_path ℓ j) (measurable_cellInc_path ℓ j)
  have hP_m : AEMeasurable (fun ω => cellInc ℓ ((D ω).linkPaused s h) j) P :=
    ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_linkPaused))).comp_aemeasurable hm
  have hO_m : AEMeasurable (fun ω => cellInc ℓ ((D ω).outage s h) j) P :=
    ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_outage))).comp_aemeasurable hm
  have hdcs_m : Measurable fun L : ℝ => discreteCellSum lamS ℓ M g_shift (L + ℓ) :=
    (show Monotone fun L : ℝ => discreteCellSum lamS ℓ M g_shift (L + ℓ) from
      fun a b hab => discreteCellSum_mono_L hg_mono (by linarith)).measurable
  let q : ℝ → ℝ → ℝ≥0∞ := fun a b =>
    if 0 < a ∧ b = 0 then discreteCellSum lamS ℓ M g_shift (a + ℓ) else 0
  have hq_m : Measurable fun p : ℝ × ℝ => q p.1 p.2 :=
    Measurable.ite
      ((measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_singleton 0).preimage measurable_snd))
      (hdcs_m.comp measurable_fst) measurable_const
  change _ ≤ ∫⁻ ω, q (cellInc ℓ ((D ω).linkPaused s h) j) (cellInc ℓ ((D ω).outage s h) j) ∂P
  rw [IndepFun.lintegral_eq_lintegral_lintegral hP_m hO_m hind_PO hq_m]
  have := f.linkPauseLength_prob s h
  have := f.outageLength_prob s h
  have hdiff : ((j + 1 : ℕ) : ℝ) * ℓ - (j : ℝ) * ℓ = ℓ := by push_cast; ring
  have hO0 : P {ω | cellInc ℓ ((D ω).outage s h) j = 0}
      = ENNReal.ofReal (Real.exp (-f.outageRate s h * ℓ)) := by
    have h1 := (hD.outage_law s h).measure_sub_eq_zero (f.outageRate_nonneg s h)
      (f.outageLength_pos s h) (a := (j : ℝ) * ℓ) (b := ((j + 1 : ℕ) : ℝ) * ℓ) (by push_cast; linarith)
    rw [hdiff] at h1; exact h1
  have hinner2 : ∀ ω₁, ∫⁻ ω₂, q (cellInc ℓ ((D ω₁).linkPaused s h) j) (cellInc ℓ ((D ω₂).outage s h) j) ∂P
      = ENNReal.ofReal (Real.exp (-f.outageRate s h * ℓ))
        * ({ω' | 0 < cellInc ℓ ((D ω').linkPaused s h) j}).indicator
            (fun ω' => discreteCellSum lamS ℓ M g_shift (cellInc ℓ ((D ω').linkPaused s h) j + ℓ)) ω₁ := fun ω₁ => by
    by_cases hp : 0 < cellInc ℓ ((D ω₁).linkPaused s h) j
    · rw [Set.indicator_of_mem hp]
      have hrew2 : (fun ω₂ => q (cellInc ℓ ((D ω₁).linkPaused s h) j) (cellInc ℓ ((D ω₂).outage s h) j))
          = ({ω' | cellInc ℓ ((D ω').outage s h) j = 0}).indicator
              (fun _ => discreteCellSum lamS ℓ M g_shift (cellInc ℓ ((D ω₁).linkPaused s h) j + ℓ)) := by
        funext ω₂; unfold q
        by_cases ho : cellInc ℓ ((D ω₂).outage s h) j = 0 <;> simp [hp, ho]
      have hO0_nm : NullMeasurableSet {ω' | cellInc ℓ ((D ω').outage s h) j = 0} P :=
        hO_m.nullMeasurable (measurableSet_singleton 0)
      rw [hrew2, lintegral_indicator_const₀ hO0_nm, hO0, mul_comm]
    · rw [Set.indicator_of_notMem hp, mul_zero]
      refine (lintegral_eq_zero_iff' ?_).mpr (Eventually.of_forall fun ω₂ => by unfold q; simp [hp])
      exact (hq_m.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable hO_m
  simp_rw [hinner2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hPlaw := (hD.linkPaused_law s h).law ((j : ℝ) * ℓ) (((j + 1 : ℕ) : ℝ) * ℓ) (by push_cast; linarith)
  rw [hdiff] at hPlaw
  have hPint_eq : ∫⁻ ω₁, ({ω' | 0 < cellInc ℓ ((D ω').linkPaused s h) j}).indicator
        (fun ω' => discreteCellSum lamS ℓ M g_shift (cellInc ℓ ((D ω').linkPaused s h) j + ℓ)) ω₁ ∂P
      = ∫⁻ L in Set.Ioi (0 : ℝ), discreteCellSum lamS ℓ M g_shift (L + ℓ)
          ∂(pauseLaw (Real.toNNReal (f.linkPauseRate s h * ℓ)) (f.linkPauseLength s h)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hPlaw.map_eq,
      lintegral_map' (hdcs_m.indicator measurableSet_Ioi).aemeasurable hPlaw.aemeasurable]
    refine lintegral_congr fun ω₁ => ?_
    change _ = (Set.Ioi (0 : ℝ)).indicator (fun L => discreteCellSum lamS ℓ M g_shift (L + ℓ))
      (cellInc ℓ ((D ω₁).linkPaused s h) j)
    by_cases hp : 0 < cellInc ℓ ((D ω₁).linkPaused s h) j <;> simp [hp]
  rw [hPint_eq]
  have hPge := lintegral_pauseLaw_Ioi_ge_one (Real.toNNReal (f.linkPauseRate s h * ℓ))
    (f.linkPauseLength_pos s h) (fun L => discreteCellSum lamS ℓ M g_shift (L + ℓ))
  rw [Real.coe_toNNReal _ (mul_nonneg (f.linkPauseRate_nonneg s h) hℓ.le)] at hPge
  have hinner_ge : ∀ L : ℝ,
      ENNReal.ofReal (Real.exp (-lamS * ℓ)) * ENNReal.ofReal (Real.exp (-lamS * ℓ))
        * expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
            (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ))
      ≤ discreteCellSum lamS ℓ M g_shift (L + ℓ) := fun L => by
    have h1 := exp_mul_expTruncate_min_le_discreteCellSum (slowRate_nonneg m f r) hℓ hM
      hg_mono hg0 (L + ℓ)
    have harg : min (L + ℓ) (((M - 1 : ℕ) : ℝ) * ℓ) - ℓ
        = min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ) + ℓ := by
      rw [← min_sub_sub_right, ← min_add_add_right]
      congr 1 <;> ring
    rw [harg, expTruncate_shift_arg (slowRate_nonneg m f r) hℓ.le
      (fun t ht => eventStallCap_zero_of_L_nonpos m hu1 hB₀ hoff_nn ht), ← mul_assoc] at h1
    exact h1
  have hPge2 : ENNReal.ofReal (Real.exp (-(f.linkPauseRate s h * ℓ)) * (f.linkPauseRate s h * ℓ))
        * (ENNReal.ofReal (Real.exp (-lamS * ℓ)) * ENNReal.ofReal (Real.exp (-lamS * ℓ))
          * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
              (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.linkPauseLength s h))
      ≤ ∫⁻ L in Set.Ioi (0 : ℝ), discreteCellSum lamS ℓ M g_shift (L + ℓ)
          ∂(pauseLaw (Real.toNNReal (f.linkPauseRate s h * ℓ)) (f.linkPauseLength s h)) := by
    refine le_trans ?_ hPge
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    exact lintegral_mono hinner_ge
  have hexp_le : Real.exp (-3 * lamS * ℓ)
      ≤ Real.exp (-f.outageRate s h * ℓ) * Real.exp (-(f.linkPauseRate s h * ℓ))
        * Real.exp (-lamS * ℓ) * Real.exp (-lamS * ℓ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    unfold lamS slowRate
    nlinarith [f.hostPauseRate_nonneg s]
  calc ENNReal.ofReal ℓ
        * (ENNReal.ofReal (f.linkPauseRate s h * Real.exp (-3 * lamS * ℓ))
          * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
              (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.linkPauseLength s h))
      = ENNReal.ofReal (ℓ * (f.linkPauseRate s h * Real.exp (-3 * lamS * ℓ)))
        * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
            (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.linkPauseLength s h) := by
        rw [← mul_assoc, ENNReal.ofReal_mul hℓ.le]
    _ ≤ ENNReal.ofReal (Real.exp (-f.outageRate s h * ℓ)
          * (Real.exp (-(f.linkPauseRate s h * ℓ)) * (f.linkPauseRate s h * ℓ))
          * (Real.exp (-lamS * ℓ) * Real.exp (-lamS * ℓ)))
        * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
            (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.linkPauseLength s h) := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h1 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (f.linkPauseRate_nonneg s h) hℓ.le)
        linarith
    _ = ENNReal.ofReal (Real.exp (-f.outageRate s h * ℓ))
        * (ENNReal.ofReal (Real.exp (-(f.linkPauseRate s h * ℓ)) * (f.linkPauseRate s h * ℓ))
          * (ENNReal.ofReal (Real.exp (-lamS * ℓ)) * ENNReal.ofReal (Real.exp (-lamS * ℓ))
            * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
                (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.linkPauseLength s h))) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (Real.exp_pos _).le (mul_nonneg (f.linkPauseRate_nonneg s h) hℓ.le))),
          ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ac_rfl
    _ ≤ _ := mul_le_mul_right hPge2 _

/-- Pure `d₂`-integral lower bound for burst outages at buffer level `B₀ ≥ 0`. -/
theorem Prior.lintegral_outage_cell_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {wM wD u C_cap ℓ : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) (r : Fin R) (j : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    let s := m.sender
    let h := m.host r
    let lamS := slowRate m f r
    let off := Real.exp m.clockTolerance * ℓ
    ENNReal.ofReal ℓ
        * (ENNReal.ofReal (f.outageRate s h * Real.exp (-3 * lamS * ℓ))
          * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
              (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.outageLength s h))
      ≤ ∫⁻ ω, {ω' | cellInc ℓ ((D ω').linkPaused s h) j = 0
            ∧ 0 < cellInc ℓ ((D ω').outage s h) j}.indicator
          (fun ω' => eventStallCap m wM wD u C_cap B₀ off
            (min (cellInc ℓ ((D ω').outage s h) j)
              (((min (firstLinkSlowJumpAfter m ℓ M r (D ω') j)
                (firstHostJumpAfterRtt m f ℓ M r (D ω') j) - 1 : ℕ) : ℝ) * ℓ - ℓ))) ω ∂P := by
  dsimp only
  have _ := hD.prob
  have hm := hD.aemeasurable
  set s := m.sender
  set h := m.host r
  set lamS := slowRate m f r
  set off := Real.exp m.clockTolerance * ℓ
  have hoff_nn : 0 ≤ off := mul_nonneg (Real.exp_pos _).le hℓ.le
  let g_shift : ℝ → ℝ≥0∞ := fun t => eventStallCap m wM wD u C_cap B₀ off (t - ℓ)
  have hg_mono : Monotone g_shift := fun a b hab =>
    eventStallCap_mono_L m hwM hwD hu1 C_cap B₀ off (by linarith)
  have hg0 : ∀ t ≤ 0, g_shift t = 0 := fun t ht =>
    eventStallCap_zero_of_L_nonpos m hu1 hB₀ hoff_nn (by linarith)
  have hg_m : Measurable g_shift :=
    (measurable_eventStallCap m wM wD u C_cap B₀ off).comp (measurable_id.sub measurable_const)
  let Z : Draw H R → ℕ := fun d =>
    min (firstLinkSlowJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j)
  have hZm : Measurable Z :=
    (measurable_firstLinkSlowJumpAfter m ℓ M r j).min (measurable_firstHostJumpAfterRtt m f ℓ M r j)
  let f2 : (ℝ × ℝ) → ℕ → ℝ≥0∞ := fun po z =>
    if po.1 = 0 ∧ 0 < po.2 then g_shift (min (po.2 + ℓ) (((z - 1 : ℕ) : ℝ) * ℓ)) else 0
  have hf2_m : Measurable fun p : (ℝ × ℝ) × ℕ => f2 p.1 p.2 := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × ℕ | p.1.1 = 0 ∧ 0 < p.1.2} :=
      ((measurableSet_singleton 0).preimage (measurable_fst.comp measurable_fst)).inter
        (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst))
    have hval : Measurable fun p : (ℝ × ℝ) × ℕ => g_shift (min (p.1.2 + ℓ) (((p.2 - 1 : ℕ) : ℝ) * ℓ)) :=
      hg_m.comp (((measurable_snd.comp measurable_fst).add measurable_const).min
        (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
          (measurable_snd.sub measurable_const)).mul measurable_const))
    exact Measurable.ite hset hval measurable_const
  have hrew : ∀ ω, {ω' | cellInc ℓ ((D ω').linkPaused s h) j = 0
          ∧ 0 < cellInc ℓ ((D ω').outage s h) j}.indicator
        (fun ω' => eventStallCap m wM wD u C_cap B₀ off
          (min (cellInc ℓ ((D ω').outage s h) j) (((Z (D ω') - 1 : ℕ) : ℝ) * ℓ - ℓ))) ω
      = f2 (cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j) (Z (D ω)) := fun ω => by
    have hmin : min (cellInc ℓ ((D ω).outage s h) j) (((Z (D ω) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        = min (cellInc ℓ ((D ω).outage s h) j + ℓ) (((Z (D ω) - 1 : ℕ) : ℝ) * ℓ) - ℓ := by
      symm; rw [← min_sub_sub_right, add_sub_cancel_right]
    unfold f2 g_shift
    by_cases hc : cellInc ℓ ((D ω).linkPaused s h) j = 0 ∧ 0 < cellInc ℓ ((D ω).outage s h) j
    · rw [Set.indicator_of_mem hc, ite_eq_left hc, hmin]
    · rw [Set.indicator_of_notMem hc, ite_eq_right hc]
  have hrew_int : ∫⁻ ω, {ω' | cellInc ℓ ((D ω').linkPaused s h) j = 0
          ∧ 0 < cellInc ℓ ((D ω').outage s h) j}.indicator
        (fun ω' => eventStallCap m wM wD u C_cap B₀ off
          (min (cellInc ℓ ((D ω').outage s h) j)
            (((min (firstLinkSlowJumpAfter m ℓ M r (D ω') j)
              (firstHostJumpAfterRtt m f ℓ M r (D ω') j) - 1 : ℕ) : ℝ) * ℓ - ℓ))) ω ∂P
      = ∫⁻ ω, f2 (cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j) (Z (D ω)) ∂P :=
    lintegral_congr hrew
  rw [hrew_int]
  let o := refOrientation H
  let pP : Part H R := .linkPaused s h
  let pO : Part H R := .outage s h
  have hPO_m : AEMeasurable
      (fun ω => (cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j)) P :=
    (((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
        ((measurable_pi_apply s).comp measurable_draw_linkPaused))).prodMk
      ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
        ((measurable_pi_apply s).comp measurable_draw_outage)))).comp_aemeasurable hm
  have hZD_m : AEMeasurable (fun ω => Z (D ω)) P := hZm.comp_aemeasurable hm
  rw [IndepFun.lintegral_eq_lintegral_lintegral hPO_m hZD_m
    (indep_cell_minLinkSlowHost hD hℓ M r j) hf2_m]
  have hinner : ∀ ω₁, ∫⁻ ω₂, f2 (cellInc ℓ ((D ω₁).linkPaused s h) j,
          cellInc ℓ ((D ω₁).outage s h) j) (Z (D ω₂)) ∂P
      = if cellInc ℓ ((D ω₁).linkPaused s h) j = 0 ∧ 0 < cellInc ℓ ((D ω₁).outage s h) j then
        discreteCellSum lamS ℓ M g_shift (cellInc ℓ ((D ω₁).outage s h) j + ℓ)
      else 0 := fun ω₁ => by
    unfold f2
    by_cases hc : cellInc ℓ ((D ω₁).linkPaused s h) j = 0 ∧ 0 < cellInc ℓ ((D ω₁).outage s h) j
    · simp only [ite_eq_left hc]
      have _ : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hm).mpr hD.prob
      have hm_comp : Measurable fun d : Draw H R =>
          g_shift (min (cellInc ℓ ((D ω₁).outage s h) j + ℓ) (((Z d - 1 : ℕ) : ℝ) * ℓ)) :=
        hg_m.comp (measurable_const.min
          (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
            (hZm.sub measurable_const)).mul measurable_const))
      rw [← lintegral_map' hm_comp.aemeasurable hm]
      refine lintegral_eq_discreteCellSum (slowRate_nonneg m f r) hℓ hM hZm
        (fun d => le_min (firstJumpOffset_ge_one hM _) (by
          unfold firstHostJumpAfterRtt; split_ifs; exact hM; exact firstJumpOffset_ge_one hM _))
        (fun d => (min_le_left _ _).trans (firstJumpOffset_le M _))
        (fun k hk => ?_) g_shift _
      rw [Measure.map_apply_of_aemeasurable hm (measurableSet_lt measurable_const hZm)]
      exact hD.surv_min_linkSlow_hostRtt hℓ r j hk
    · simp [hc]
  simp_rw [hinner]
  have hind_PO : IndepFun (fun ω => cellInc ℓ ((D ω).linkPaused s h) j)
      (fun ω => cellInc ℓ ((D ω).outage s h) j) P :=
    ((hD.independent o).indepFun (show pP ≠ pO by simp [pP, pO])).comp
      (measurable_cellInc_path ℓ j) (measurable_cellInc_path ℓ j)
  have hP_m : AEMeasurable (fun ω => cellInc ℓ ((D ω).linkPaused s h) j) P :=
    ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_linkPaused))).comp_aemeasurable hm
  have hO_m : AEMeasurable (fun ω => cellInc ℓ ((D ω).outage s h) j) P :=
    ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_outage))).comp_aemeasurable hm
  have hdcs_m : Measurable fun L : ℝ => discreteCellSum lamS ℓ M g_shift (L + ℓ) :=
    (show Monotone fun L : ℝ => discreteCellSum lamS ℓ M g_shift (L + ℓ) from
      fun a b hab => discreteCellSum_mono_L hg_mono (by linarith)).measurable
  let q : ℝ → ℝ → ℝ≥0∞ := fun a b =>
    if a = 0 ∧ 0 < b then discreteCellSum lamS ℓ M g_shift (b + ℓ) else 0
  have hq_m : Measurable fun p : ℝ × ℝ => q p.1 p.2 :=
    Measurable.ite
      (((measurableSet_singleton 0).preimage measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))
      (hdcs_m.comp measurable_snd) measurable_const
  change _ ≤ ∫⁻ ω, q (cellInc ℓ ((D ω).linkPaused s h) j) (cellInc ℓ ((D ω).outage s h) j) ∂P
  rw [IndepFun.lintegral_eq_lintegral_lintegral hP_m hO_m hind_PO hq_m]
  have := f.linkPauseLength_prob s h
  have := f.outageLength_prob s h
  have hdiff : ((j + 1 : ℕ) : ℝ) * ℓ - (j : ℝ) * ℓ = ℓ := by push_cast; ring
  have hP0 : P {ω | cellInc ℓ ((D ω).linkPaused s h) j = 0}
      = ENNReal.ofReal (Real.exp (-f.linkPauseRate s h * ℓ)) := by
    have h1 := (hD.linkPaused_law s h).measure_sub_eq_zero (f.linkPauseRate_nonneg s h)
      (f.linkPauseLength_pos s h) (a := (j : ℝ) * ℓ) (b := ((j + 1 : ℕ) : ℝ) * ℓ) (by push_cast; linarith)
    rw [hdiff] at h1; exact h1
  have hinner2 : ∀ ω₁, ∫⁻ ω₂, q (cellInc ℓ ((D ω₁).linkPaused s h) j) (cellInc ℓ ((D ω₂).outage s h) j) ∂P
      = ({ω' | cellInc ℓ ((D ω').linkPaused s h) j = 0}).indicator
          (fun _ => ∫⁻ ω₂, ({ω' | 0 < cellInc ℓ ((D ω').outage s h) j}).indicator
            (fun ω' => discreteCellSum lamS ℓ M g_shift (cellInc ℓ ((D ω').outage s h) j + ℓ)) ω₂ ∂P)
          ω₁ := fun ω₁ => by
    by_cases hp : cellInc ℓ ((D ω₁).linkPaused s h) j = 0
    · rw [Set.indicator_of_mem hp]
      refine lintegral_congr fun ω₂ => ?_
      unfold q
      by_cases ho : 0 < cellInc ℓ ((D ω₂).outage s h) j <;> simp [hp, ho]
    · rw [Set.indicator_of_notMem hp]
      refine (lintegral_eq_zero_iff' ?_).mpr (Eventually.of_forall fun ω₂ => by unfold q; simp [hp])
      exact (hq_m.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable hO_m
  simp_rw [hinner2]
  have hP0_nm : NullMeasurableSet {ω' | cellInc ℓ ((D ω').linkPaused s h) j = 0} P :=
    hP_m.nullMeasurable (measurableSet_singleton 0)
  rw [lintegral_indicator_const₀ hP0_nm, hP0]
  have hOlaw := (hD.outage_law s h).law ((j : ℝ) * ℓ) (((j + 1 : ℕ) : ℝ) * ℓ) (by push_cast; linarith)
  rw [hdiff] at hOlaw
  have hOint_eq : ∫⁻ ω₂, ({ω' | 0 < cellInc ℓ ((D ω').outage s h) j}).indicator
        (fun ω' => discreteCellSum lamS ℓ M g_shift (cellInc ℓ ((D ω').outage s h) j + ℓ)) ω₂ ∂P
      = ∫⁻ L in Set.Ioi (0 : ℝ), discreteCellSum lamS ℓ M g_shift (L + ℓ)
          ∂(pauseLaw (Real.toNNReal (f.outageRate s h * ℓ)) (f.outageLength s h)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hOlaw.map_eq,
      lintegral_map' (hdcs_m.indicator measurableSet_Ioi).aemeasurable hOlaw.aemeasurable]
    refine lintegral_congr fun ω₂ => ?_
    change _ = (Set.Ioi (0 : ℝ)).indicator (fun L => discreteCellSum lamS ℓ M g_shift (L + ℓ))
      (cellInc ℓ ((D ω₂).outage s h) j)
    by_cases ho : 0 < cellInc ℓ ((D ω₂).outage s h) j <;> simp [ho]
  rw [hOint_eq]
  have hOge := lintegral_pauseLaw_Ioi_ge_one (Real.toNNReal (f.outageRate s h * ℓ))
    (f.outageLength_pos s h) (fun L => discreteCellSum lamS ℓ M g_shift (L + ℓ))
  rw [Real.coe_toNNReal _ (mul_nonneg (f.outageRate_nonneg s h) hℓ.le)] at hOge
  have hinner_ge : ∀ L : ℝ,
      ENNReal.ofReal (Real.exp (-lamS * ℓ)) * ENNReal.ofReal (Real.exp (-lamS * ℓ))
        * expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
            (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ))
      ≤ discreteCellSum lamS ℓ M g_shift (L + ℓ) := fun L => by
    have h1 := exp_mul_expTruncate_min_le_discreteCellSum (slowRate_nonneg m f r) hℓ hM
      hg_mono hg0 (L + ℓ)
    have harg : min (L + ℓ) (((M - 1 : ℕ) : ℝ) * ℓ) - ℓ
        = min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ) + ℓ := by
      rw [← min_sub_sub_right, ← min_add_add_right]
      congr 1 <;> ring
    rw [harg, expTruncate_shift_arg (slowRate_nonneg m f r) hℓ.le
      (fun t ht => eventStallCap_zero_of_L_nonpos m hu1 hB₀ hoff_nn ht), ← mul_assoc] at h1
    exact h1
  have hOge2 : ENNReal.ofReal (Real.exp (-(f.outageRate s h * ℓ)) * (f.outageRate s h * ℓ))
        * (ENNReal.ofReal (Real.exp (-lamS * ℓ)) * ENNReal.ofReal (Real.exp (-lamS * ℓ))
          * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
              (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.outageLength s h))
      ≤ ∫⁻ L in Set.Ioi (0 : ℝ), discreteCellSum lamS ℓ M g_shift (L + ℓ)
          ∂(pauseLaw (Real.toNNReal (f.outageRate s h * ℓ)) (f.outageLength s h)) := by
    refine le_trans ?_ hOge
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    exact lintegral_mono hinner_ge
  have hexp_le : Real.exp (-3 * lamS * ℓ)
      ≤ Real.exp (-f.linkPauseRate s h * ℓ) * Real.exp (-(f.outageRate s h * ℓ))
        * Real.exp (-lamS * ℓ) * Real.exp (-lamS * ℓ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    unfold lamS slowRate
    nlinarith [f.hostPauseRate_nonneg s]
  calc ENNReal.ofReal ℓ
        * (ENNReal.ofReal (f.outageRate s h * Real.exp (-3 * lamS * ℓ))
          * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
              (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.outageLength s h))
      = ENNReal.ofReal (ℓ * (f.outageRate s h * Real.exp (-3 * lamS * ℓ)))
        * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
            (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.outageLength s h) := by
        rw [← mul_assoc, ENNReal.ofReal_mul hℓ.le]
    _ ≤ ENNReal.ofReal (Real.exp (-f.linkPauseRate s h * ℓ)
          * (Real.exp (-(f.outageRate s h * ℓ)) * (f.outageRate s h * ℓ))
          * (Real.exp (-lamS * ℓ) * Real.exp (-lamS * ℓ)))
        * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
            (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.outageLength s h) := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h1 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (f.outageRate_nonneg s h) hℓ.le)
        linarith
    _ = (ENNReal.ofReal (Real.exp (-(f.outageRate s h * ℓ)) * (f.outageRate s h * ℓ))
          * (ENNReal.ofReal (Real.exp (-lamS * ℓ)) * ENNReal.ofReal (Real.exp (-lamS * ℓ))
            * ∫⁻ L, expTruncate lamS (eventStallCap m wM wD u C_cap B₀ off)
                (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.outageLength s h)))
        * ENNReal.ofReal (Real.exp (-f.linkPauseRate s h * ℓ)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (Real.exp_pos _).le (mul_nonneg (f.outageRate_nonneg s h) hℓ.le))),
          ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ac_rfl
    _ ≤ _ := mul_le_mul_left hOge2 _

/-- Pure `d₂`-integral lower bound for redrawn link jitter at buffer level `B₀ ≥ 0`. -/
theorem Prior.lintegral_jitter_cell_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {wM wD u C_cap ℓ : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu1 : u < 1) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} (hr : m.host r ≠ m.sender) (j : ℕ)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    let s := m.sender
    let h := m.host r
    let off := Real.exp m.clockTolerance * ℓ
    ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r B₀
      ≤ ∫⁻ ω, {ω' | cellInc ℓ ((D ω').linkPaused s h) j = 0
            ∧ cellInc ℓ ((D ω').outage s h) j = 0
            ∧ cellInc ℓ ((D ω').jitterCount s h) j = 1}.indicator
          (fun ω' => eventStallCap m wM wD u C_cap B₀ off
            (min ((D ω').jitterLevel s h 1)
              (((min (firstLinkAllJumpAfter m ℓ M r (D ω') j)
                (firstHostJumpAfterRtt m f ℓ M r (D ω') j) - 1 : ℕ) : ℝ) * ℓ - ℓ))) ω ∂P := by
  dsimp only
  have _ := hD.prob
  have hm := hD.aemeasurable
  set s := m.sender
  set h := m.host r
  set lamA := allRate m f r
  set off := Real.exp m.clockTolerance * ℓ
  have hoff_nn : 0 ≤ off := mul_nonneg (Real.exp_pos _).le hℓ.le
  let g_shift : ℝ → ℝ≥0∞ := fun t => eventStallCap m wM wD u C_cap B₀ off (t - ℓ)
  have hg_mono : Monotone g_shift := fun a b hab =>
    eventStallCap_mono_L m hwM hwD hu1 C_cap B₀ off (by linarith)
  have hg0 : ∀ t ≤ 0, g_shift t = 0 := fun t ht =>
    eventStallCap_zero_of_L_nonpos m hu1 hB₀ hoff_nn (by linarith)
  have hg_m : Measurable g_shift :=
    (measurable_eventStallCap m wM wD u C_cap B₀ off).comp (measurable_id.sub measurable_const)
  let Z : Draw H R → ℕ := fun d =>
    min (firstLinkAllJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j)
  have hZm : Measurable Z :=
    (measurable_firstLinkAllJumpAfter m ℓ M r j).min (measurable_firstHostJumpAfterRtt m f ℓ M r j)
  let f2 : (((ℝ × ℝ) × ℝ) × ℝ) → ℕ → ℝ≥0∞ := fun v z =>
    if v.1.1.1 = 0 ∧ v.1.1.2 = 0 ∧ v.1.2 = 1 then
      g_shift (min (v.2 + ℓ) (((z - 1 : ℕ) : ℝ) * ℓ))
    else 0
  have hf2_m : Measurable fun p : ((((ℝ × ℝ) × ℝ) × ℝ) × ℕ) => f2 p.1 p.2 := by
    have hset : MeasurableSet {p : ((((ℝ × ℝ) × ℝ) × ℝ) × ℕ) |
        p.1.1.1.1 = 0 ∧ p.1.1.1.2 = 0 ∧ p.1.1.2 = 1} :=
      ((measurableSet_singleton 0).preimage (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))).inter
        (((measurableSet_singleton 0).preimage (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))).inter
          ((measurableSet_singleton 1).preimage (measurable_snd.comp (measurable_fst.comp measurable_fst))))
    have hval : Measurable fun p : ((((ℝ × ℝ) × ℝ) × ℝ) × ℕ) =>
        g_shift (min (p.1.2 + ℓ) (((p.2 - 1 : ℕ) : ℝ) * ℓ)) :=
      hg_m.comp (((measurable_snd.comp measurable_fst).add measurable_const).min
        (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
          (measurable_snd.sub measurable_const)).mul measurable_const))
    exact Measurable.ite hset hval measurable_const
  have hrew : ∀ ω, {ω' | cellInc ℓ ((D ω').linkPaused s h) j = 0
          ∧ cellInc ℓ ((D ω').outage s h) j = 0
          ∧ cellInc ℓ ((D ω').jitterCount s h) j = 1}.indicator
        (fun ω' => eventStallCap m wM wD u C_cap B₀ off
          (min ((D ω').jitterLevel s h 1) (((Z (D ω') - 1 : ℕ) : ℝ) * ℓ - ℓ))) ω
      = f2 (((cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j),
          cellInc ℓ ((D ω).jitterCount s h) j), (D ω).jitterLevel s h 1) (Z (D ω)) := fun ω => by
    have hmin : min ((D ω).jitterLevel s h 1) (((Z (D ω) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        = min ((D ω).jitterLevel s h 1 + ℓ) (((Z (D ω) - 1 : ℕ) : ℝ) * ℓ) - ℓ := by
      symm; rw [← min_sub_sub_right, add_sub_cancel_right]
    unfold f2 g_shift
    by_cases hc : cellInc ℓ ((D ω).linkPaused s h) j = 0
        ∧ cellInc ℓ ((D ω).outage s h) j = 0 ∧ cellInc ℓ ((D ω).jitterCount s h) j = 1
    · rw [Set.indicator_of_mem hc, ite_eq_left hc, hmin]
    · rw [Set.indicator_of_notMem hc, ite_eq_right hc]
  have hrew_int : ∫⁻ ω, {ω' | cellInc ℓ ((D ω').linkPaused s h) j = 0
          ∧ cellInc ℓ ((D ω').outage s h) j = 0
          ∧ cellInc ℓ ((D ω').jitterCount s h) j = 1}.indicator
        (fun ω' => eventStallCap m wM wD u C_cap B₀ off
          (min ((D ω').jitterLevel s h 1)
            (((min (firstLinkAllJumpAfter m ℓ M r (D ω') j)
              (firstHostJumpAfterRtt m f ℓ M r (D ω') j) - 1 : ℕ) : ℝ) * ℓ - ℓ))) ω ∂P
      = ∫⁻ ω, f2 (((cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j),
          cellInc ℓ ((D ω).jitterCount s h) j), (D ω).jitterLevel s h 1) (Z (D ω)) ∂P :=
    lintegral_congr hrew
  rw [hrew_int]
  let o := refOrientation H
  let pP : Part H R := .linkPaused s h
  let pO : Part H R := .outage s h
  let pJ : Part H R := .jitterCount s h
  let pL : Part H R := .jitterLevel s h
  have hPOJ_m : AEMeasurable (fun ω => ((cellInc ℓ ((D ω).linkPaused s h) j,
      cellInc ℓ ((D ω).outage s h) j), cellInc ℓ ((D ω).jitterCount s h) j)) P :=
    ((((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
        ((measurable_pi_apply s).comp measurable_draw_linkPaused))).prodMk
      ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
        ((measurable_pi_apply s).comp measurable_draw_outage)))).prodMk
      ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
        ((measurable_pi_apply s).comp measurable_draw_jitterCount)))).comp_aemeasurable hm
  have hL_m : AEMeasurable (fun ω => (D ω).jitterLevel s h 1) P :=
    ((measurable_pi_apply (1 : ℤ)).comp ((measurable_pi_apply h).comp
      ((measurable_pi_apply s).comp measurable_draw_jitterLevel))).comp_aemeasurable hm
  have hZD_m : AEMeasurable (fun ω => Z (D ω)) P := hZm.comp_aemeasurable hm
  rw [IndepFun.lintegral_eq_lintegral_lintegral (hPOJ_m.prodMk hL_m) hZD_m
    (indep_cell_minLinkAllHost hD hℓ M r j) hf2_m]
  have hinner : ∀ ω₁, ∫⁻ ω₂, f2 (((cellInc ℓ ((D ω₁).linkPaused s h) j,
          cellInc ℓ ((D ω₁).outage s h) j), cellInc ℓ ((D ω₁).jitterCount s h) j),
        (D ω₁).jitterLevel s h 1) (Z (D ω₂)) ∂P
      = if cellInc ℓ ((D ω₁).linkPaused s h) j = 0
          ∧ cellInc ℓ ((D ω₁).outage s h) j = 0
          ∧ cellInc ℓ ((D ω₁).jitterCount s h) j = 1 then
        discreteCellSum lamA ℓ M g_shift ((D ω₁).jitterLevel s h 1 + ℓ)
      else 0 := fun ω₁ => by
    unfold f2
    by_cases hc : cellInc ℓ ((D ω₁).linkPaused s h) j = 0
        ∧ cellInc ℓ ((D ω₁).outage s h) j = 0 ∧ cellInc ℓ ((D ω₁).jitterCount s h) j = 1
    · simp only [ite_eq_left hc]
      have _ : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hm).mpr hD.prob
      have hm_comp : Measurable fun d : Draw H R =>
          g_shift (min ((D ω₁).jitterLevel s h 1 + ℓ) (((Z d - 1 : ℕ) : ℝ) * ℓ)) :=
        hg_m.comp (measurable_const.min
          (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
            (hZm.sub measurable_const)).mul measurable_const))
      rw [← lintegral_map' hm_comp.aemeasurable hm]
      refine lintegral_eq_discreteCellSum (allRate_pos m f r).le hℓ hM hZm
        (fun d => le_min (firstJumpOffset_ge_one hM _) (by
          unfold firstHostJumpAfterRtt; split_ifs; exact hM; exact firstJumpOffset_ge_one hM _))
        (fun d => (min_le_left _ _).trans (firstJumpOffset_le M _))
        (fun k hk => ?_) g_shift _
      rw [Measure.map_apply_of_aemeasurable hm (measurableSet_lt measurable_const hZm)]
      exact hD.surv_min_linkAll_hostRtt hℓ r j hk
    · simp [hc]
  simp_rw [hinner]
  let SPOJ : Set (Part H R) := {pP, pO, pJ}
  let SL : Set (Part H R) := {pL}
  have hdisj : Disjoint SPOJ SL := by rw [Set.disjoint_singleton_right]; simp [SPOJ, pP, pO, pJ, pL]
  let idxP : SPOJ := ⟨pP, by simp [SPOJ]⟩
  let idxO : SPOJ := ⟨pO, by simp [SPOJ]⟩
  let idxJ : SPOJ := ⟨pJ, by simp [SPOJ]⟩
  let idxL : SL := ⟨pL, rfl⟩
  have hind_POJ_L : IndepFun
      (fun ω => ((cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j),
        cellInc ℓ ((D ω).jitterCount s h) j))
      (fun ω => (D ω).jitterLevel s h 1) P := by
    have hi := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      (fun p => (measurable_part o p).comp_aemeasurable hm)
    exact hi.comp
      ((((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxP)).prodMk
        ((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxO))).prodMk
        ((measurable_cellInc_path ℓ j).comp (measurable_pi_apply idxJ)))
      ((measurable_pi_apply (1 : ℤ)).comp (measurable_pi_apply idxL))
  have hdcs_m : Measurable fun J : ℝ => discreteCellSum lamA ℓ M g_shift (J + ℓ) :=
    (show Monotone fun J : ℝ => discreteCellSum lamA ℓ M g_shift (J + ℓ) from
      fun a b hab => discreteCellSum_mono_L hg_mono (by linarith)).measurable
  let q : ((ℝ × ℝ) × ℝ) → ℝ → ℝ≥0∞ := fun v J =>
    if v.1.1 = 0 ∧ v.1.2 = 0 ∧ v.2 = 1 then discreteCellSum lamA ℓ M g_shift (J + ℓ) else 0
  have hq_m : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ => q p.1 p.2 :=
    Measurable.ite
      (((measurableSet_singleton 0).preimage (measurable_fst.comp (measurable_fst.comp measurable_fst))).inter
        (((measurableSet_singleton 0).preimage (measurable_snd.comp (measurable_fst.comp measurable_fst))).inter
          ((measurableSet_singleton 1).preimage (measurable_snd.comp measurable_fst))))
      (hdcs_m.comp measurable_snd) measurable_const
  change _ ≤ ∫⁻ ω, q ((cellInc ℓ ((D ω).linkPaused s h) j, cellInc ℓ ((D ω).outage s h) j),
      cellInc ℓ ((D ω).jitterCount s h) j) ((D ω).jitterLevel s h 1) ∂P
  rw [IndepFun.lintegral_eq_lintegral_lintegral hPOJ_m hL_m hind_POJ_L hq_m]
  have hPOJ_prob : P {ω | cellInc ℓ ((D ω).linkPaused s h) j = 0
        ∧ cellInc ℓ ((D ω).outage s h) j = 0
        ∧ cellInc ℓ ((D ω).jitterCount s h) j = 1}
      = ENNReal.ofReal (Real.exp (-f.linkPauseRate s h * ℓ) * Real.exp (-f.outageRate s h * ℓ)
          * (Real.exp (-(f.jitterRate s h * ℓ)) * (f.jitterRate s h * ℓ))) := by
    classical
    have hne12 : pP ≠ pO := by simp [pP, pO]
    have hne13 : pP ≠ pJ := by simp [pP, pJ]
    have hne23 : pO ≠ pJ := by simp [pO, pJ]
    let S3 : Finset (Part H R) := {pP, pO, pJ}
    let s0 : Set (Time → ℝ) := {X | cellInc ℓ X j = 0}
    let s1 : Set (Time → ℝ) := {X | cellInc ℓ X j = 1}
    have hs0 : MeasurableSet s0 := (measurableSet_singleton 0).preimage (measurable_cellInc_path ℓ j)
    have hs1 : MeasurableSet s1 := (measurableSet_singleton 1).preimage (measurable_cellInc_path ℓ j)
    let sets : (p : Part H R) → Set p.Val
      | .linkPaused _ _ => s0
      | .outage _ _ => s0
      | .jitterCount _ _ => s1
      | _ => Set.univ
    have hsets_m : ∀ p ∈ S3, MeasurableSet (sets p) := by
      intro p _; cases p <;> simp only [sets]
      all_goals first | exact hs0 | exact hs1 | exact MeasurableSet.univ
    have hind3 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hD.independent o))
      S3 (sets := sets) hsets_m
    have hLHS : (⋂ p ∈ S3, (fun ω => (D ω).part o p) ⁻¹' sets p)
        = {ω | cellInc ℓ ((D ω).linkPaused s h) j = 0
            ∧ cellInc ℓ ((D ω).outage s h) j = 0
            ∧ cellInc ℓ ((D ω).jitterCount s h) j = 1} := by
      ext ω
      simp only [S3, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, Set.mem_preimage,
        Set.mem_ofPred_eq]
      constructor
      · intro hall; exact ⟨hall pP (Or.inl rfl), hall pO (Or.inr (Or.inl rfl)),
          hall pJ (Or.inr (Or.inr rfl))⟩
      · rintro ⟨h1, h2, h3⟩ p (rfl | rfl | rfl)
        · exact h1
        · exact h2
        · exact h3
    rw [hLHS] at hind3; rw [hind3]
    have h1m : pP ∉ ({pO, pJ} : Finset (Part H R)) := by simp [hne12, hne13]
    have h2m : pO ∉ ({pJ} : Finset (Part H R)) := by simp [hne23]
    change (∏ x ∈ ({pP, pO, pJ} : Finset (Part H R)), P ((fun ω => (D ω).part o x) ⁻¹' sets x)) = _
    rw [Finset.prod_insert h1m, Finset.prod_insert h2m, Finset.prod_singleton]
    have := f.linkPauseLength_prob s h
    have := f.outageLength_prob s h
    have hdiff : ((j + 1 : ℕ) : ℝ) * ℓ - (j : ℝ) * ℓ = ℓ := by push_cast; ring
    have hp1 : P ((fun ω => (D ω).part o pP) ⁻¹' sets pP)
        = ENNReal.ofReal (Real.exp (-f.linkPauseRate s h * ℓ)) := by
      change P {ω | (D ω).linkPaused s h (((j + 1 : ℕ) : ℝ) * ℓ) - (D ω).linkPaused s h ((j : ℝ) * ℓ) = 0} = _
      have h1 := (hD.linkPaused_law s h).measure_sub_eq_zero (f.linkPauseRate_nonneg s h)
        (f.linkPauseLength_pos s h) (a := (j : ℝ) * ℓ) (b := ((j + 1 : ℕ) : ℝ) * ℓ) (by push_cast; linarith)
      rw [hdiff] at h1; exact h1
    have hp2 : P ((fun ω => (D ω).part o pO) ⁻¹' sets pO)
        = ENNReal.ofReal (Real.exp (-f.outageRate s h * ℓ)) := by
      change P {ω | (D ω).outage s h (((j + 1 : ℕ) : ℝ) * ℓ) - (D ω).outage s h ((j : ℝ) * ℓ) = 0} = _
      have h1 := (hD.outage_law s h).measure_sub_eq_zero (f.outageRate_nonneg s h)
        (f.outageLength_pos s h) (a := (j : ℝ) * ℓ) (b := ((j + 1 : ℕ) : ℝ) * ℓ) (by push_cast; linarith)
      rw [hdiff] at h1; exact h1
    have hp3 : P ((fun ω => (D ω).part o pJ) ⁻¹' sets pJ)
        = ENNReal.ofReal (Real.exp (-(f.jitterRate s h * ℓ)) * (f.jitterRate s h * ℓ)) := by
      have hJlaw := (hD.jitterCount_law s h).law ((j : ℝ) * ℓ) (((j + 1 : ℕ) : ℝ) * ℓ)
        (by push_cast; linarith)
      rw [hdiff] at hJlaw
      change P ((fun ω => (D ω).jitterCount s h (((j + 1 : ℕ) : ℝ) * ℓ)
          - (D ω).jitterCount s h ((j : ℝ) * ℓ)) ⁻¹' {1}) = _
      rw [← Measure.map_apply_of_aemeasurable hJlaw.aemeasurable (measurableSet_singleton 1),
        hJlaw.map_eq, pauseLaw_dirac_one_singleton_one,
        Real.coe_toNNReal _ (mul_nonneg (f.jitterRate_pos s h).le hℓ.le)]
    rw [hp1, hp2, hp3, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; ring
  have hsplit_q : ∀ ω₁, ∫⁻ ω₂, q ((cellInc ℓ ((D ω₁).linkPaused s h) j,
          cellInc ℓ ((D ω₁).outage s h) j), cellInc ℓ ((D ω₁).jitterCount s h) j)
        ((D ω₂).jitterLevel s h 1) ∂P
      = ({ω' | cellInc ℓ ((D ω').linkPaused s h) j = 0
            ∧ cellInc ℓ ((D ω').outage s h) j = 0
            ∧ cellInc ℓ ((D ω').jitterCount s h) j = 1}).indicator
          (fun _ => ∫⁻ ω₂, discreteCellSum lamA ℓ M g_shift ((D ω₂).jitterLevel s h 1 + ℓ) ∂P)
          ω₁ := fun ω₁ => by
    by_cases hc : cellInc ℓ ((D ω₁).linkPaused s h) j = 0
        ∧ cellInc ℓ ((D ω₁).outage s h) j = 0 ∧ cellInc ℓ ((D ω₁).jitterCount s h) j = 1
    · rw [Set.indicator_of_mem hc]
      exact lintegral_congr fun ω₂ => by unfold q; exact ite_eq_left hc
    · rw [Set.indicator_of_notMem hc]
      refine (lintegral_eq_zero_iff' ?_).mpr (Eventually.of_forall fun ω₂ => by unfold q; exact ite_eq_right hc)
      exact (hq_m.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable hL_m
  simp_rw [hsplit_q]
  have hPOJ_nm : NullMeasurableSet {ω | cellInc ℓ ((D ω).linkPaused s h) j = 0
      ∧ cellInc ℓ ((D ω).outage s h) j = 0 ∧ cellInc ℓ ((D ω).jitterCount s h) j = 1} P :=
    hPOJ_m.nullMeasurable
      (((measurableSet_singleton 0).preimage (measurable_fst.comp measurable_fst)).inter
        (((measurableSet_singleton 0).preimage (measurable_snd.comp measurable_fst)).inter
          ((measurableSet_singleton 1).preimage measurable_snd)))
  rw [lintegral_indicator_const₀ hPOJ_nm, hPOJ_prob]
  have := f.jitterLaw_prob s h
  have hLlaw : P.map (fun ω => (D ω).jitterLevel s h 1) = f.jitterLaw s h := by
    have hlaw_all := hD.jitterLevel_law s h
    have hcomp : (fun ω => (D ω).jitterLevel s h 1) = (fun v : ℤ → ℝ => v 1) ∘ fun ω => (D ω).jitterLevel s h := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply (1 : ℤ)).aemeasurable hlaw_all.aemeasurable,
      hlaw_all.map_eq, (measurePreserving_eval_infinitePi (fun _ : ℤ => f.jitterLaw s h) (1 : ℤ)).map_eq]
  rw [← lintegral_map' hdcs_m.aemeasurable hL_m, hLlaw]
  have hinner_ge : ∀ J : ℝ,
      ENNReal.ofReal (Real.exp (-lamA * ℓ)) * ENNReal.ofReal (Real.exp (-lamA * ℓ))
        * expTruncate lamA (eventStallCap m wM wD u C_cap B₀ off)
            (min (J - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ))
      ≤ discreteCellSum lamA ℓ M g_shift (J + ℓ) := fun J => by
    have h1 := exp_mul_expTruncate_min_le_discreteCellSum (allRate_pos m f r).le hℓ hM
      hg_mono hg0 (J + ℓ)
    have harg : min (J + ℓ) (((M - 1 : ℕ) : ℝ) * ℓ) - ℓ
        = min (J - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ) + ℓ := by
      rw [← min_sub_sub_right, ← min_add_add_right]
      congr 1 <;> ring
    rw [harg, expTruncate_shift_arg (allRate_pos m f r).le hℓ.le
      (fun t ht => eventStallCap_zero_of_L_nonpos m hu1 hB₀ hoff_nn ht), ← mul_assoc] at h1
    exact h1
  have hJge : ENNReal.ofReal (Real.exp (-lamA * ℓ)) * ENNReal.ofReal (Real.exp (-lamA * ℓ))
        * ∫⁻ J, expTruncate lamA (eventStallCap m wM wD u C_cap B₀ off)
            (min (J - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.jitterLaw s h)
      ≤ ∫⁻ J, discreteCellSum lamA ℓ M g_shift (J + ℓ) ∂(f.jitterLaw s h) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    exact lintegral_mono hinner_ge
  have hexp_le : Real.exp (-3 * lamA * ℓ)
      ≤ Real.exp (-f.linkPauseRate s h * ℓ) * Real.exp (-f.outageRate s h * ℓ)
        * Real.exp (-(f.jitterRate s h * ℓ)) * Real.exp (-lamA * ℓ) * Real.exp (-lamA * ℓ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    unfold lamA allRate slowRate
    nlinarith [f.hostPauseRate_nonneg s]
  unfold jitterCurveDisc
  rw [ite_eq_right hr]
  calc ENNReal.ofReal ℓ
        * (ENNReal.ofReal (f.jitterRate s h * Real.exp (-3 * lamA * ℓ))
          * ∫⁻ J, expTruncate lamA (eventStallCap m wM wD u C_cap B₀ off)
              (min (J - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.jitterLaw s h))
      = ENNReal.ofReal (ℓ * (f.jitterRate s h * Real.exp (-3 * lamA * ℓ)))
        * ∫⁻ J, expTruncate lamA (eventStallCap m wM wD u C_cap B₀ off)
            (min (J - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.jitterLaw s h) := by
        rw [← mul_assoc, ENNReal.ofReal_mul hℓ.le]
    _ ≤ ENNReal.ofReal (Real.exp (-f.linkPauseRate s h * ℓ) * Real.exp (-f.outageRate s h * ℓ)
          * (Real.exp (-(f.jitterRate s h * ℓ)) * (f.jitterRate s h * ℓ))
          * (Real.exp (-lamA * ℓ) * Real.exp (-lamA * ℓ)))
        * ∫⁻ J, expTruncate lamA (eventStallCap m wM wD u C_cap B₀ off)
            (min (J - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.jitterLaw s h) := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h1 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (f.jitterRate_pos s h).le hℓ.le)
        linarith
    _ = (ENNReal.ofReal (Real.exp (-lamA * ℓ)) * ENNReal.ofReal (Real.exp (-lamA * ℓ))
          * ∫⁻ J, expTruncate lamA (eventStallCap m wM wD u C_cap B₀ off)
              (min (J - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂(f.jitterLaw s h))
        * ENNReal.ofReal (Real.exp (-f.linkPauseRate s h * ℓ) * Real.exp (-f.outageRate s h * ℓ)
          * (Real.exp (-(f.jitterRate s h * ℓ)) * (f.jitterRate s h * ℓ))) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (mul_nonneg (Real.exp_pos _).le (mul_nonneg (f.jitterRate_pos s h).le hℓ.le))),
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ac_rfl
    _ ≤ _ := mul_le_mul_left hJge _

end Unisono.Spec.StreamingWorld
