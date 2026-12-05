/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingIdle
public import Unisono.Spec.CausalityDrop

/-!
# Law-preserving resampling of disturbances from a cutoff time `θ` onward

In `StreamingWorld`, every compound-Poisson episode process (`linkPaused`,
`outage`, `jitterCount`, `hostPaused`) has independent stationary increments,
and `jitterLevel` is i.i.d. across `ℤ`. Splicing the increments of link `(s, h)`
or sender host `m.sender` from a true time `θ ≥ 0` onward with an independent
draw preserves the exact joint law of `Draw H R`, while leaving the entire world
causally indistinguishable before `θ + δ` (for link splices) or before `θ`
(for sender host splices).

* `splicePath θ X Y`: agrees with `X` on `(-∞, θ)` and follows `Y`'s increments
  on `[θ, ∞)`. Preserves monotonicity, tameness, right-continuity, and the
  exact `HasIncrementLaws` path law (`HasIncrementLaws.map_splicePath`).
* `Draw.spliceLink`: replaces `(linkPaused s h, outage s h, jitterCount s h,
  jitterLevel s h)` from `θ` onward with an independent draw `d₂`, preserving
  the exact `Prior` law (`Prior.map_spliceLink`) and agreeing causally with
  `d₁` before `θ + δ` (`plays_eq_of_spliceLink`).
* `Draw.spliceSenderHost`: replaces `hostPaused m.sender` from `θ` onward with
  an independent draw `d₂`, preserving the exact `Prior` law
  (`Prior.map_spliceSenderHost`) and agreeing causally with `d₁` before `θ`
  even when a speaker shares the sender host (`plays_eq_of_spliceSenderHost`).
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf
  backlog Tame isBacklog_backlog handledAt)

variable {H : Type} {R : ℕ}

/-! ## Splicing a single episode path at `θ` -/

/-- The path that agrees with `X` strictly before `θ` and follows the
increments of `Y` from `θ` onward. -/
def splicePath (θ : Time) (X Y : Time → ℝ) (t : Time) : ℝ :=
  if t < θ then X t else X θ + (Y t - Y θ)

theorem splicePath_of_lt {θ : Time} (X Y : Time → ℝ) {t : Time} (ht : t < θ) :
    splicePath θ X Y t = X t := by
  unfold splicePath; exact ite_eq_left ht

theorem splicePath_of_ge {θ : Time} (X Y : Time → ℝ) {t : Time} (ht : θ ≤ t) :
    splicePath θ X Y t = X θ + (Y t - Y θ) := by
  unfold splicePath; exact ite_eq_right (not_lt.mpr ht)

theorem splicePath_at (θ : Time) (X Y : Time → ℝ) :
    splicePath θ X Y θ = X θ := by
  rw [splicePath_of_ge X Y le_rfl, sub_self, add_zero]

theorem splicePath_zero {θ : Time} (hθ : 0 ≤ θ) {X Y : Time → ℝ} (hX0 : X 0 = 0) :
    splicePath θ X Y 0 = 0 := by
  rcases eq_or_lt_of_le hθ with rfl | hpos
  · rw [splicePath_at, hX0]
  · rw [splicePath_of_lt X Y hpos, hX0]

theorem splicePath_sub_of_ge {θ : Time} (X Y : Time → ℝ) {s t : Time} (hs : θ ≤ s) (ht : θ ≤ t) :
    splicePath θ X Y t - splicePath θ X Y s = Y t - Y s := by
  rw [splicePath_of_ge X Y ht, splicePath_of_ge X Y hs]; ring

theorem splicePath_monotone {θ : Time} {X Y : Time → ℝ} (hX : Monotone X) (hY : Monotone Y) :
    Monotone (splicePath θ X Y) := by
  intro a b hab
  by_cases ha : a < θ
  · by_cases hb : b < θ
    · rw [splicePath_of_lt _ _ ha, splicePath_of_lt _ _ hb]; exact hX hab
    · rw [splicePath_of_lt _ _ ha, splicePath_of_ge _ _ (not_lt.mp hb)]
      have h1 : X a ≤ X θ := hX ha.le
      have h2 : Y θ ≤ Y b := hY (not_lt.mp hb)
      linarith
  · have ha' : θ ≤ a := not_lt.mp ha
    rw [splicePath_of_ge _ _ ha', splicePath_of_ge _ _ (ha'.trans hab)]
    linarith [hY hab]

theorem splicePath_rightContinuous {θ : Time} {X Y : Time → ℝ}
    (hX : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (hY : ∀ t, ContinuousWithinAt Y (Set.Ici t) t) (t : Time) :
    ContinuousWithinAt (splicePath θ X Y) (Set.Ici t) t := by
  by_cases ht : t < θ
  · refine (hX t).congr_of_eventuallyEq ?_ (splicePath_of_lt X Y ht)
    have hmem : Set.Iio θ ∈ 𝓝 t := isOpen_Iio.mem_nhds ht
    filter_upwards [nhdsWithin_le_nhds hmem] with u hu
    exact splicePath_of_lt X Y hu
  · have ht' : θ ≤ t := not_lt.mp ht
    have hcont : ContinuousWithinAt (fun u => X θ + (Y u - Y θ)) (Set.Ici t) t :=
      continuousWithinAt_const.add ((hY t).sub continuousWithinAt_const)
    refine hcont.congr_of_eventuallyEq ?_ (splicePath_of_ge X Y ht')
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact splicePath_of_ge X Y (ht'.trans hu)

theorem splicePath_tame {θ : Time} {X Y : Time → ℝ} (hXt : Tame X) (hYm : Monotone Y) :
    Tame (splicePath θ X Y) := by
  obtain ⟨B, hB⟩ := hXt
  set C : ℝ := |splicePath θ X Y 0 - X 0| + |Y 0 - Y θ| + 1
  refine ⟨B + ⌈C⌉₊ + 1, fun n => ?_⟩
  have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  by_cases hn : -(n : ℝ) < θ
  · rw [splicePath_of_lt X Y hn]
    have h1 := hB n
    have h2 : splicePath θ X Y 0 - X 0 ≤ |splicePath θ X Y 0 - X 0| := le_abs_self _
    have hC : |splicePath θ X Y 0 - X 0| ≤ C := by simp only [C]; linarith [abs_nonneg (Y 0 - Y θ)]
    push_cast; linarith
  · have hge : θ ≤ -(n : ℝ) := not_lt.mp hn
    have hge0 : θ ≤ 0 := hge.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [splicePath_of_ge X Y hge0, splicePath_of_ge X Y hge]
    have hYmono : Y θ ≤ Y (-(n : ℝ)) := hYm hge
    have h2 : Y 0 - Y θ ≤ |Y 0 - Y θ| := le_abs_self _
    have hC : |Y 0 - Y θ| ≤ C := by
      simp only [C]; linarith [abs_nonneg (splicePath θ X Y 0 - X 0)]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    push_cast; linarith

theorem measurable_splicePath (θ : Time) :
    Measurable fun p : (Time → ℝ) × (Time → ℝ) => splicePath θ p.1 p.2 := by
  refine measurable_pi_iff.mpr fun t => ?_
  by_cases ht : t < θ
  · have hfun : (fun p : (Time → ℝ) × (Time → ℝ) => splicePath θ p.1 p.2 t) = fun p => p.1 t :=
      funext fun p => splicePath_of_lt p.1 p.2 ht
    rw [hfun]
    exact (measurable_pi_apply t).comp measurable_fst
  · have hfun : (fun p : (Time → ℝ) × (Time → ℝ) => splicePath θ p.1 p.2 t)
        = fun p => p.1 θ + (p.2 t - p.2 θ) :=
      funext fun p => splicePath_of_ge p.1 p.2 (not_lt.mp ht)
    rw [hfun]
    exact ((measurable_pi_apply θ).comp measurable_fst).add
      (((measurable_pi_apply t).comp measurable_snd).sub
        ((measurable_pi_apply θ).comp measurable_snd))

/-- Backlogs of `splicePath θ X Y` agree with `X` at every `t ≤ θ`. -/
theorem backlog_splicePath_of_le {θ : Time} {X Y : Time → ℝ} {t : Time} (ht : t ≤ θ) :
    backlog (splicePath θ X Y) t = backlog X t := by
  have h1 : ∀ s ≤ t, splicePath θ X Y t - splicePath θ X Y s - (t - s)
      = X t - X s - (t - s) := fun s hs => by
    have hst : splicePath θ X Y t = X t := by
      rcases eq_or_lt_of_le ht with h | hlt
      · rw [h]; exact splicePath_at θ X Y
      · exact splicePath_of_lt X Y hlt
    have hss : splicePath θ X Y s = X s := by
      rcases eq_or_lt_of_le (hs.trans ht) with h | hlt
      · rw [h]; exact splicePath_at θ X Y
      · exact splicePath_of_lt X Y hlt
    rw [hst, hss]
  unfold backlog
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, h1 s hs⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, (h1 s hs).symm⟩

theorem handledAt_splicePath_ge {θ : Time} {X Y : Time → ℝ} (hXt : Tame X) (hXm : Monotone X)
    (hYm : Monotone Y) {t : Time} (ht : θ ≤ t) :
    θ ≤ handledAt (splicePath θ X Y) t :=
  ht.trans (GenerativeWorld.le_handledAt (splicePath_tame hXt hYm) (splicePath_monotone hXm hYm) t)

/-! ## Law preservation of `splicePath` for any `HasIncrementLaws` process -/

private theorem map_prod_fst_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : Ω → α} {g : Ω → β} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    (P.prod P).map (fun p : Ω × Ω => (f p.1, g p.2)) = (P.map f).prod (P.map g) := by
  have _ : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff hg).mpr inferInstance
  have hfg : AEMeasurable (fun p : Ω × Ω => (f p.1, g p.2)) (P.prod P) :=
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply_of_aemeasurable hfg (hs.prod ht),
    show (fun p : Ω × Ω => (f p.1, g p.2)) ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) from rfl,
    Measure.prod_prod, Measure.map_apply_of_aemeasurable hf hs,
    Measure.map_apply_of_aemeasurable hg ht]

private theorem hasLaw_comp_mp {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] {P : Measure Ω} {P' : Measure Ω'} {μ : Measure α}
    {f : Ω' → α} {g : Ω → Ω'} (hf : HasLaw f μ P') (hg : MeasurePreserving g P P') :
    HasLaw (f ∘ g) μ P :=
  ⟨hf.aemeasurable.comp_quasiMeasurePreserving hg.quasiMeasurePreserving, by
    have hfm : AEMeasurable f (P.map g) := by rw [hg.map_eq]; exact hf.aemeasurable
    rw [← AEMeasurable.map_map_of_aemeasurable hfm hg.measurable.aemeasurable,
      hg.map_eq, hf.map_eq]⟩

/-- Helper: independence of `V₁ p.1 + V₂ p.2` with past/future sets `U₁ × U₂` on `P.prod P`. -/
private theorem measure_prod_inter_add_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U₁ U₂ : Set Ω} {V₁ V₂ : Ω → ℝ} {S : Set ℝ}
    (hU₁ : NullMeasurableSet U₁ P) (hU₂ : NullMeasurableSet U₂ P)
    (hV₁ : AEMeasurable V₁ P) (hV₂ : AEMeasurable V₂ P) (hS : MeasurableSet S)
    (hsep₁ : ∀ T : Set ℝ, MeasurableSet T → P (U₁ ∩ V₁ ⁻¹' T) = P U₁ * P (V₁ ⁻¹' T))
    (hsep₂ : ∀ T : Set ℝ, MeasurableSet T → P (U₂ ∩ V₂ ⁻¹' T) = P U₂ * P (V₂ ⁻¹' T)) :
    (P.prod P) ({p : Ω × Ω | p.1 ∈ U₁ ∧ p.2 ∈ U₂ ∧ V₁ p.1 + V₂ p.2 ∈ S})
      = P U₁ * P U₂ * (P.prod P) {p : Ω × Ω | V₁ p.1 + V₂ p.2 ∈ S} := by
  let E : Set (Ω × Ω) := {p | V₁ p.1 + V₂ p.2 ∈ S}
  have hEm : NullMeasurableSet E (P.prod P) := by
    have hadd : AEMeasurable (fun p : Ω × Ω => V₁ p.1 + V₂ p.2) (P.prod P) :=
      (hV₁.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).add
        (hV₂.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact hadd.nullMeasurable hS
  have hEm_all : NullMeasurableSet ((U₁ ×ˢ U₂) ∩ E) (P.prod P) :=
    (hU₁.prod hU₂).inter hEm
  have hset_eq : {p : Ω × Ω | p.1 ∈ U₁ ∧ p.2 ∈ U₂ ∧ V₁ p.1 + V₂ p.2 ∈ S} = (U₁ ×ˢ U₂) ∩ E := by
    ext p; simp [E, and_assoc]
  rw [hset_eq, Measure.prod_apply₀ hEm_all]
  have hsec : ∀ ω₁ : Ω,
      P (Prod.mk ω₁ ⁻¹' ((U₁ ×ˢ U₂) ∩ E))
        = U₁.indicator (fun _ => P U₂) ω₁ * P {ω₂ | V₁ ω₁ + V₂ ω₂ ∈ S} := fun ω₁ => by
    by_cases hω : ω₁ ∈ U₁
    · rw [Set.indicator_of_mem hω]
      have hpre : Prod.mk ω₁ ⁻¹' ((U₁ ×ˢ U₂) ∩ E) = U₂ ∩ V₂ ⁻¹' {y | V₁ ω₁ + y ∈ S} := by
        ext ω₂; simp [E, hω]
      have hTm : MeasurableSet {y : ℝ | V₁ ω₁ + y ∈ S} :=
        hS.preimage (measurable_const.add measurable_id)
      rw [hpre, hsep₂ {y | V₁ ω₁ + y ∈ S} hTm]
      rfl
    · rw [Set.indicator_of_notMem hω, zero_mul]
      have hpre : Prod.mk ω₁ ⁻¹' ((U₁ ×ˢ U₂) ∩ E) = ∅ := by
        ext ω₂; simp [E, hω]
      rw [hpre, measure_empty]
  simp_rw [hsec]
  let g : ℝ → ℝ≥0∞ := fun a => P {ω₂ | a + V₂ ω₂ ∈ S}
  have hg_m : Measurable g := by
    have hadd_m : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
    have hSm : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S) := hS.preimage hadd_m
    have h_eq : g = fun a => (P.map V₂) (Prod.mk a ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S)) := by
      funext a
      have hSa : MeasurableSet (Prod.mk a ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S)) :=
        hSm.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply_of_aemeasurable hV₂ hSa]
      rfl
    rw [h_eq]
    have _ : IsProbabilityMeasure (P.map V₂) := (Measure.isProbabilityMeasure_map_iff hV₂).mpr inferInstance
    exact measurable_measure_prodMk_left hSm
  have hmap_rest : (P.restrict U₁).map V₁ = P U₁ • P.map V₁ := by
    refine Measure.ext fun T hT => ?_
    rw [Measure.map_apply_of_aemeasurable hV₁.restrict hT, smul_apply,
      Measure.map_apply_of_aemeasurable hV₁ hT, Measure.restrict_apply₀' hU₁,
      Set.inter_comm, hsep₁ T hT, smul_eq_mul]
  have hg_int : ∫⁻ ω₁, U₁.indicator (fun _ => P U₂) ω₁ * g (V₁ ω₁) ∂P
      = P U₁ * P U₂ * ∫⁻ ω₁, g (V₁ ω₁) ∂P := by
    have hrew : (fun ω₁ => U₁.indicator (fun _ => P U₂) ω₁ * g (V₁ ω₁))
        = fun ω₁ => P U₂ * U₁.indicator (fun x => g (V₁ x)) ω₁ := by
      funext ω₁; by_cases h : ω₁ ∈ U₁ <;> simp [h]
    rw [hrew, lintegral_const_mul' (P U₂) _ (measure_ne_top P U₂),
      lintegral_indicator₀ hU₁,
      ← lintegral_map' hg_m.aemeasurable hV₁.restrict, hmap_rest,
      lintegral_smul_measure, smul_eq_mul, lintegral_map' hg_m.aemeasurable hV₁]
    ac_rfl
  rw [show (∫⁻ ω₁, U₁.indicator (fun _ => P U₂) ω₁ * P {ω₂ | V₁ ω₁ + V₂ ω₂ ∈ S} ∂P)
        = ∫⁻ ω₁, U₁.indicator (fun _ => P U₂) ω₁ * g (V₁ ω₁) ∂P from rfl,
    hg_int, Measure.prod_apply₀ hEm]
  rfl

/-- Helper: given an `iIndepFun` family on `Fin (m + 1)` and measurable sets for
the first `m` coordinates, the intersection over the first `m` coordinates is
independent of the last coordinate. -/
private theorem iIndepFun_inter_last {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Y : Fin (m + 1) → Ω → ℝ}
    (hind : iIndepFun Y P) {S : Fin m → Set ℝ} (hS : ∀ i, MeasurableSet (S i))
    {T : Set ℝ} (hT : MeasurableSet T) :
    P ((⋂ i : Fin m, Y i.castSucc ⁻¹' S i) ∩ Y (Fin.last m) ⁻¹' T)
      = P (⋂ i : Fin m, Y i.castSucc ⁻¹' S i) * P (Y (Fin.last m) ⁻¹' T) := by
  let sets : Fin (m + 1) → Set ℝ := Fin.lastCases T S
  have hsets : ∀ i : Fin (m + 1), MeasurableSet (sets i) := fun i =>
    Fin.lastCases (motive := fun j => MeasurableSet (sets j))
      (by simpa [sets] using hT) (fun j => by simpa [sets] using hS j) i
  have hall := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
    (sets := sets) (fun i _ => hsets i)
  have hcast := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind)
    (Finset.univ.map Fin.castSuccEmb)
    (sets := sets) (fun i _ => hsets i)
  have hI_all : (⋂ i ∈ (Finset.univ : Finset (Fin (m + 1))), Y i ⁻¹' sets i)
      = (⋂ i : Fin m, Y i.castSucc ⁻¹' S i) ∩ Y (Fin.last m) ⁻¹' T := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_univ, forall_const, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · simpa [sets] using h i.castSucc
      · simpa [sets] using h (Fin.last m)
    · rintro ⟨h1, h2⟩ i
      refine Fin.lastCases (motive := fun j => Y j ω ∈ sets j) ?_ (fun j => ?_) i
      · simpa [sets] using h2
      · simpa [sets] using h1 j
  have hI_cast : (⋂ i ∈ Finset.univ.map Fin.castSuccEmb, Y i ⁻¹' sets i)
      = ⋂ i : Fin m, Y i.castSucc ⁻¹' S i := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_preimage]
    constructor
    · intro h j; simpa [sets] using h j.castSucc ⟨j, rfl⟩
    · rintro h _ ⟨j, rfl⟩; simpa [sets] using h j
  rw [hI_all, Fin.prod_univ_castSucc] at hall
  rw [hI_cast, Finset.prod_map] at hcast
  simp only [sets, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.castSuccEmb_apply] at hall hcast
  rw [hall, hcast]

/-- Helper: same for the `0`-th coordinate vs the remaining `m` coordinates. -/
private theorem iIndepFun_inter_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Y : Fin (m + 1) → Ω → ℝ}
    (hind : iIndepFun Y P) {S : Fin m → Set ℝ} (hS : ∀ i, MeasurableSet (S i))
    {T : Set ℝ} (hT : MeasurableSet T) :
    P ((⋂ i : Fin m, Y i.succ ⁻¹' S i) ∩ Y 0 ⁻¹' T)
      = P (⋂ i : Fin m, Y i.succ ⁻¹' S i) * P (Y 0 ⁻¹' T) := by
  let sets : Fin (m + 1) → Set ℝ := Fin.cases T S
  have hsets : ∀ i : Fin (m + 1), MeasurableSet (sets i) := fun i =>
    Fin.cases (motive := fun j => MeasurableSet (sets j))
      (by simpa [sets] using hT) (fun j => by simpa [sets] using hS j) i
  have hall := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
    (sets := sets) (fun i _ => hsets i)
  have hsucc := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind)
    (Finset.univ.map (Fin.succEmb m))
    (sets := sets) (fun i _ => hsets i)
  have hI_all : (⋂ i ∈ (Finset.univ : Finset (Fin (m + 1))), Y i ⁻¹' sets i)
      = (⋂ i : Fin m, Y i.succ ⁻¹' S i) ∩ Y 0 ⁻¹' T := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_univ, forall_const, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · simpa [sets] using h i.succ
      · simpa [sets] using h 0
    · rintro ⟨h1, h2⟩ i
      refine Fin.cases (motive := fun j => Y j ω ∈ sets j) ?_ (fun j => ?_) i
      · simpa [sets] using h2
      · simpa [sets] using h1 j
  have hI_succ : (⋂ i ∈ Finset.univ.map (Fin.succEmb m), Y i ⁻¹' sets i)
      = ⋂ i : Fin m, Y i.succ ⁻¹' S i := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_preimage]
    constructor
    · intro h j; simpa [sets] using h j.succ ⟨j, rfl⟩
    · rintro h _ ⟨j, rfl⟩; simpa [sets] using h j
  rw [hI_all, Fin.prod_univ_succ] at hall
  rw [hI_succ, Finset.prod_map] at hsucc
  simp only [sets, Fin.cases_zero, Fin.cases_succ, Fin.succEmb, Function.Embedding.coeFn_mk] at hall hsucc
  rw [hall, hsucc, mul_comm]

/-- **Splicing any `HasIncrementLaws` right-continuous process at `θ ≥ 0` with an
independent copy preserves the exact path law.** -/
theorem HasIncrementLaws.map_splicePath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℝ → ℝ → Measure ℝ} {X : ℝ → Ω → ℝ}
    (hX : HasIncrementLaws L X P)
    (hright : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t)
    {θ : Time} (hθ : 0 ≤ θ) :
    (P.prod P).map (fun p => splicePath θ (fun t => X t p.1) (fun t => X t p.2))
      = P.map (fun ω t => X t ω) := by
  let Z : ℝ → Ω × Ω → ℝ := fun t p => splicePath θ (fun u => X u p.1) (fun u => X u p.2) t
  have hZ_law : ∀ s t, s ≤ t → HasLaw (fun p => Z t p - Z s p) (L s t) (P.prod P) := by
    intro s t hst
    by_cases ht : t ≤ θ
    · have heq : (fun p : Ω × Ω => Z t p - Z s p) = fun p => X t p.1 - X s p.1 := by
        funext p
        have hs' : Z s p = X s p.1 := by
          rcases eq_or_lt_of_le (hst.trans ht) with h | hlt
          · rw [h]; exact splicePath_at θ _ _
          · exact splicePath_of_lt _ _ hlt
        have ht' : Z t p = X t p.1 := by
          rcases eq_or_lt_of_le ht with h | hlt
          · rw [h]; exact splicePath_at θ _ _
          · exact splicePath_of_lt _ _ hlt
        rw [hs', ht']
      rw [heq]
      exact hasLaw_comp_mp (hX.law s t hst) measurePreserving_fst
    · by_cases hs : θ ≤ s
      · have heq : (fun p : Ω × Ω => Z t p - Z s p) = fun p => X t p.2 - X s p.2 := by
          funext p
          exact splicePath_sub_of_ge _ _ hs (hs.trans hst)
        rw [heq]
        exact hasLaw_comp_mp (hX.law s t hst) measurePreserving_snd
      · have hs' : s < θ := not_le.mp hs
        have ht' : θ < t := not_le.mp ht
        have heq : (fun p : Ω × Ω => Z t p - Z s p)
            = fun p => (X θ p.1 - X s p.1) + (X t p.2 - X θ p.2) := by
          funext p
          change splicePath θ (fun u => X u p.1) (fun u => X u p.2) t
              - splicePath θ (fun u => X u p.1) (fun u => X u p.2) s = _
          rw [splicePath_of_ge _ _ ht'.le, splicePath_of_lt _ _ hs']
          ring
        rw [heq]
        have h1P : HasLaw (fun ω => X θ ω - X s ω) (L s θ) P := hX.law s θ hs'.le
        have h2P : HasLaw (fun ω => X t ω - X θ ω) (L θ t) P := hX.law θ t ht'.le
        have h12_P : IndepFun (fun ω => X θ ω - X s ω) (fun ω => X t ω - X θ ω) P := by
          let τ : Fin 3 → ℝ := ![s, θ, t]
          have hτ : Monotone τ := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp [τ] at hab ⊢ <;> linarith
          have hi := (hX.indep 2 τ hτ).indepFun (show (0 : Fin 2) ≠ 1 by decide)
          simpa [τ] using hi
        have h1PP : HasLaw (fun p : Ω × Ω => X θ p.1 - X s p.1) (L s θ) (P.prod P) :=
          hasLaw_comp_mp h1P measurePreserving_fst
        have h2PP : HasLaw (fun p : Ω × Ω => X t p.2 - X θ p.2) (L θ t) (P.prod P) :=
          hasLaw_comp_mp h2P measurePreserving_snd
        have hpair_eq : (P.prod P).map (fun p : Ω × Ω => (X θ p.1 - X s p.1, X t p.2 - X θ p.2))
            = P.map (fun ω => (X θ ω - X s ω, X t ω - X θ ω)) := by
          rw [map_prod_fst_snd h1P.aemeasurable h2P.aemeasurable,
            (indepFun_iff_map_prod_eq_prod_map_map h1P.aemeasurable h2P.aemeasurable).mp h12_P]
        have hadd_m : Measurable fun q : ℝ × ℝ => q.1 + q.2 := measurable_fst.add measurable_snd
        refine ⟨h1PP.aemeasurable.add h2PP.aemeasurable, ?_⟩
        calc (P.prod P).map (fun p => (X θ p.1 - X s p.1) + (X t p.2 - X θ p.2))
            = ((P.prod P).map (fun p => (X θ p.1 - X s p.1, X t p.2 - X θ p.2))).map
                (fun q : ℝ × ℝ => q.1 + q.2) :=
              (AEMeasurable.map_map_of_aemeasurable hadd_m.aemeasurable
                (h1PP.aemeasurable.prodMk h2PP.aemeasurable)).symm
          _ = (P.map (fun ω => (X θ ω - X s ω, X t ω - X θ ω))).map
                (fun q : ℝ × ℝ => q.1 + q.2) := by rw [hpair_eq]
          _ = P.map (fun ω => (X θ ω - X s ω) + (X t ω - X θ ω)) :=
              AEMeasurable.map_map_of_aemeasurable hadd_m.aemeasurable
                (h1P.aemeasurable.prodMk h2P.aemeasurable)
          _ = P.map (fun ω => X t ω - X s ω) := by congr 1; funext ω; ring
          _ = L s t := (hX.law s t hst).map_eq
  have hZ_indep : HasIndepIncrements Z (P.prod P) := by
    intro n t ht
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let sets' : Fin n → Set ℝ := fun i => if i ∈ S then sets i else Set.univ
    have hsets' : ∀ i : Fin n, MeasurableSet (sets' i) := fun i => by
      by_cases hi : i ∈ S
      · simp only [sets', ite_eq_left hi]; exact hsets i hi
      · simp only [sets', ite_eq_right hi]; exact MeasurableSet.univ
    have hLHS_eq : (⋂ i ∈ S, (fun p => Z (t i.succ) p - Z (t i.castSucc) p) ⁻¹' sets i)
        = ⋂ i : Fin n, (fun p => Z (t i.succ) p - Z (t i.castSucc) p) ⁻¹' sets' i := by
      ext p
      simp only [Set.mem_iInter, Set.mem_preimage, sets']
      constructor
      · intro h i; split_ifs with hi; exact h i hi; trivial
      · intro h i hi; have := h i; rwa [ite_eq_left hi] at this
    have hRHS_eq : ∏ i ∈ S, (P.prod P) ((fun p => Z (t i.succ) p - Z (t i.castSucc) p) ⁻¹' sets i)
        = ∏ i : Fin n, (P.prod P) ((fun p => Z (t i.succ) p - Z (t i.castSucc) p) ⁻¹' sets' i) := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun i hi => by simp only [sets', ite_eq_left hi]
      · intro i _ hi; simp only [sets', ite_eq_right hi, Set.preimage_univ, measure_univ]
    rw [hLHS_eq, hRHS_eq]
    have hinc_le : ∀ i : Fin n, t i.succ ≤ θ →
        (fun p : Ω × Ω => Z (t i.succ) p - Z (t i.castSucc) p)
          = fun p => X (t i.succ) p.1 - X (t i.castSucc) p.1 := fun i hi => by
      funext p
      have h1 : Z (t i.castSucc) p = X (t i.castSucc) p.1 := by
        rcases eq_or_lt_of_le ((ht (Fin.castSucc_le_succ i)).trans hi) with h | h
        · rw [h]; exact splicePath_at θ _ _
        · exact splicePath_of_lt _ _ h
      have h2 : Z (t i.succ) p = X (t i.succ) p.1 := by
        rcases eq_or_lt_of_le hi with h | h
        · rw [h]; exact splicePath_at θ _ _
        · exact splicePath_of_lt _ _ h
      rw [h1, h2]
    have hinc_ge : ∀ i : Fin n, θ ≤ t i.castSucc →
        (fun p : Ω × Ω => Z (t i.succ) p - Z (t i.castSucc) p)
          = fun p => X (t i.succ) p.2 - X (t i.castSucc) p.2 := fun i hi => by
      funext p
      exact splicePath_sub_of_ge _ _ hi (hi.trans (ht (Fin.castSucc_le_succ i)))
    by_cases hstr : ∃ k : Fin n, t k.castSucc < θ ∧ θ < t k.succ
    · obtain ⟨k, hk1, hk2⟩ := hstr
      have hlt_k : ∀ i : Fin n, i < k → t i.succ ≤ θ := fun i hi =>
        (ht (show i.succ ≤ k.castSucc from Nat.succ_le_of_lt hi)).trans hk1.le
      have hgt_k : ∀ i : Fin n, k < i → θ ≤ t i.castSucc := fun i hi =>
        hk2.le.trans (ht (show k.succ ≤ i.castSucc from Nat.succ_le_of_lt hi))
      let τ₁ : Fin (k.1 + 2) → ℝ := fun j =>
        if h : j.1 ≤ k.1 then t ⟨j.1, by omega⟩ else θ
      have hτ₁ : Monotone τ₁ := by
        intro a b hab
        simp only [τ₁]
        split_ifs with ha hb hb
        · exact ht (Fin.mk_le_mk.mpr hab)
        · exact (ht (Fin.mk_le_mk.mpr ha)).trans hk1.le
        · have : a.1 ≤ b.1 := hab; omega
        · exact le_rfl
      let Y₁ : Fin (k.1 + 1) → Ω → ℝ := fun i ω => X (τ₁ i.succ) ω - X (τ₁ i.castSucc) ω
      have hind₁ : iIndepFun Y₁ P := hX.indep (k.1 + 1) τ₁ hτ₁
      have hY₁_lt : ∀ j : Fin k.1, Y₁ j.castSucc
          = fun ω => X (t (⟨j.1, by omega⟩ : Fin n).succ) ω
              - X (t (⟨j.1, by omega⟩ : Fin n).castSucc) ω := fun j => by
        funext ω
        simp only [Y₁, τ₁, Fin.val_castSucc, Fin.val_succ, dite_eq_left (Nat.le_of_lt j.2),
          dite_eq_left (Nat.succ_le_of_lt j.2)]
        rfl
      have hY₁_last : Y₁ (Fin.last k.1) = fun ω => X θ ω - X (t k.castSucc) ω := by
        funext ω
        simp only [Y₁, τ₁, Fin.val_castSucc, Fin.val_last, Fin.val_succ, dite_eq_left le_rfl,
          dite_eq_right (Nat.not_le.mpr (Nat.lt_succ_self k.1))]
        rfl
      let m₂ : ℕ := n - 1 - k.1
      let τ₂ : Fin (m₂ + 2) → ℝ := fun j =>
        if h : j.1 = 0 then θ else t ⟨k.1 + j.1, by omega⟩
      have hτ₂ : Monotone τ₂ := by
        intro a b hab
        simp only [τ₂]
        split_ifs with ha hb hb
        · exact le_rfl
        · exact hk2.le.trans (ht (Fin.mk_le_mk.mpr (by omega)))
        · have : a.1 ≤ b.1 := hab; omega
        · exact ht (Fin.mk_le_mk.mpr (by have : a.1 ≤ b.1 := hab; omega))
      let Y₂ : Fin (m₂ + 1) → Ω → ℝ := fun i ω => X (τ₂ i.succ) ω - X (τ₂ i.castSucc) ω
      have hind₂ : iIndepFun Y₂ P := hX.indep (m₂ + 1) τ₂ hτ₂
      have hY₂_zero : Y₂ 0 = fun ω => X (t k.succ) ω - X θ ω := by
        funext ω
        have h01 : (0 : Fin (m₂ + 1)).castSucc.1 = 0 := rfl
        have h02 : (0 : Fin (m₂ + 1)).succ.1 ≠ 0 := by simp
        simp only [Y₂, τ₂, h01, dite_true, dite_eq_right h02]
        rfl
      have hY₂_gt : ∀ j : Fin m₂, Y₂ j.succ
          = fun ω => X (t (⟨k.1 + 1 + j.1, by omega⟩ : Fin n).succ) ω
              - X (t (⟨k.1 + 1 + j.1, by omega⟩ : Fin n).castSucc) ω := fun j => by
        funext ω
        simp only [Y₂, τ₂, Fin.val_castSucc, Fin.val_succ, dite_eq_right (Nat.succ_ne_zero _)]
        congr 1
        · congr 2; ext; dsimp; omega
        · congr 2; ext; dsimp; omega
      let U₁ : Set Ω := ⋂ j : Fin k.1, Y₁ j.castSucc ⁻¹' sets' ⟨j.1, by omega⟩
      let U₂ : Set Ω := ⋂ j : Fin m₂, Y₂ j.succ ⁻¹' sets' ⟨k.1 + 1 + j.1, by omega⟩
      have hU₁m : NullMeasurableSet U₁ P :=
        NullMeasurableSet.iInter fun j =>
          ((hX.law _ _ (hτ₁ (Fin.castSucc_le_succ _))).aemeasurable).nullMeasurable (hsets' _)
      have hU₂m : NullMeasurableSet U₂ P :=
        NullMeasurableSet.iInter fun j =>
          ((hX.law _ _ (hτ₂ (Fin.castSucc_le_succ _))).aemeasurable).nullMeasurable (hsets' _)
      have hsep₁ : ∀ T : Set ℝ, MeasurableSet T →
          P (U₁ ∩ (fun ω => X θ ω - X (t k.castSucc) ω) ⁻¹' T)
            = P U₁ * P ((fun ω => X θ ω - X (t k.castSucc) ω) ⁻¹' T) := fun T hT => by
        rw [← hY₁_last]
        exact iIndepFun_inter_last hind₁ (fun j => hsets' ⟨j.1, by omega⟩) hT
      have hsep₂ : ∀ T : Set ℝ, MeasurableSet T →
          P (U₂ ∩ (fun ω => X (t k.succ) ω - X θ ω) ⁻¹' T)
            = P U₂ * P ((fun ω => X (t k.succ) ω - X θ ω) ⁻¹' T) := fun T hT => by
        rw [← hY₂_zero]
        exact iIndepFun_inter_zero hind₂ (fun j => hsets' ⟨k.1 + 1 + j.1, by omega⟩) hT
      have hZk : (fun p : Ω × Ω => Z (t k.succ) p - Z (t k.castSucc) p)
          = fun p => (X θ p.1 - X (t k.castSucc) p.1) + (X (t k.succ) p.2 - X θ p.2) := by
        funext p
        change splicePath θ _ _ (t k.succ) - splicePath θ _ _ (t k.castSucc) = _
        rw [splicePath_of_ge _ _ hk2.le, splicePath_of_lt _ _ hk1]; ring
      have hInter_eq : (⋂ i : Fin n, (fun p => Z (t i.succ) p - Z (t i.castSucc) p) ⁻¹' sets' i)
          = {p : Ω × Ω | p.1 ∈ U₁ ∧ p.2 ∈ U₂
              ∧ (X θ p.1 - X (t k.castSucc) p.1) + (X (t k.succ) p.2 - X θ p.2) ∈ sets' k} := by
        ext p
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, U₁, U₂]
        constructor
        · intro h
          refine ⟨fun j => ?_, fun j => ?_, ?_⟩
          · rw [congr_fun (hY₁_lt j) p.1]
            have hj := h ⟨j.1, by omega⟩
            rwa [congr_fun (hinc_le _ (hlt_k ⟨j.1, by omega⟩ (Fin.mk_lt_mk.mpr j.2))) p] at hj
          · rw [congr_fun (hY₂_gt j) p.2]
            have hj := h ⟨k.1 + 1 + j.1, by omega⟩
            rwa [congr_fun (hinc_ge _ (hgt_k ⟨k.1 + 1 + j.1, by omega⟩ (by simp [Fin.lt_def]; omega))) p] at hj
          · have hk := h k; rwa [congr_fun hZk p] at hk
        · rintro ⟨h1, h2, h3⟩ i
          rcases lt_trichotomy i k with hlt | rfl | hgt
          · rw [congr_fun (hinc_le i (hlt_k i hlt)) p]
            have hj := h1 ⟨i.1, hlt⟩
            rw [congr_fun (hY₁_lt ⟨i.1, hlt⟩) p.1] at hj; exact hj
          · rw [congr_fun hZk p]; exact h3
          · rw [congr_fun (hinc_ge i (hgt_k i hgt)) p]
            have hj := h2 ⟨i.1 - (k.1 + 1), by omega⟩
            rw [congr_fun (hY₂_gt ⟨i.1 - (k.1 + 1), by omega⟩) p.2] at hj
            have hi_eq : (⟨k.1 + 1 + (i.1 - (k.1 + 1)), by omega⟩ : Fin n) = i := by
              ext; dsimp; have : k.1 < i.1 := hgt; omega
            simpa only [hi_eq] using hj
      rw [hInter_eq, measure_prod_inter_add_eq hU₁m hU₂m
        (hX.law _ _ hk1.le).aemeasurable (hX.law _ _ hk2.le).aemeasurable (hsets' k) hsep₁ hsep₂]
      have hPU₁ : P U₁ = ∏ j : Fin k.1,
          (P.prod P) ((fun p => Z (t (⟨j.1, by omega⟩ : Fin n).succ) p
            - Z (t (⟨j.1, by omega⟩ : Fin n).castSucc) p) ⁻¹' sets' ⟨j.1, by omega⟩) := by
        have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
          (hind₁.precomp (Fin.castSucc_injective k.1))) Finset.univ
          (sets := fun j : Fin k.1 => sets' ⟨j.1, by omega⟩) (fun j _ => hsets' _)
        have hI : (⋂ j ∈ (Finset.univ : Finset (Fin k.1)), Y₁ j.castSucc ⁻¹' sets' ⟨j.1, by omega⟩) = U₁ := by
          ext ω; simp [U₁]
        rw [hI] at h1; rw [h1]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hY₁_lt j, hinc_le _ (hlt_k ⟨j.1, by omega⟩ (Fin.mk_lt_mk.mpr j.2))]
        exact (measurePreserving_fst.measure_preimage
          (((hX.law _ _ (ht (Fin.castSucc_le_succ _))).aemeasurable).nullMeasurable (hsets' _))).symm
      have hPU₂ : P U₂ = ∏ j : Fin m₂,
          (P.prod P) ((fun p => Z (t (⟨k.1 + 1 + j.1, by omega⟩ : Fin n).succ) p
            - Z (t (⟨k.1 + 1 + j.1, by omega⟩ : Fin n).castSucc) p) ⁻¹' sets' ⟨k.1 + 1 + j.1, by omega⟩) := by
        have h2 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
          (hind₂.precomp (Fin.succ_injective m₂))) Finset.univ
          (sets := fun j : Fin m₂ => sets' ⟨k.1 + 1 + j.1, by omega⟩) (fun j _ => hsets' _)
        have hI : (⋂ j ∈ (Finset.univ : Finset (Fin m₂)), Y₂ j.succ ⁻¹' sets' ⟨k.1 + 1 + j.1, by omega⟩) = U₂ := by
          ext ω; simp [U₂]
        rw [hI] at h2; rw [h2]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hY₂_gt j, hinc_ge _ (hgt_k ⟨k.1 + 1 + j.1, by omega⟩ (by simp [Fin.lt_def]; omega))]
        exact (measurePreserving_snd.measure_preimage
          (((hX.law _ _ (ht (Fin.castSucc_le_succ _))).aemeasurable).nullMeasurable (hsets' _))).symm
      have hZk_set : {p : Ω × Ω | (X θ p.1 - X (t k.castSucc) p.1) + (X (t k.succ) p.2 - X θ p.2) ∈ sets' k}
          = (fun p => Z (t k.succ) p - Z (t k.castSucc) p) ⁻¹' sets' k := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, congr_fun hZk p]
      rw [hPU₁, hPU₂, hZk_set]
      let F_term : Fin n → ℝ≥0∞ := fun i =>
        (P.prod P) ((fun p => Z (t i.succ) p - Z (t i.castSucc) p) ⁻¹' sets' i)
      change (∏ j : Fin k.1, F_term ⟨j.1, by omega⟩)
          * (∏ j : Fin m₂, F_term ⟨k.1 + 1 + j.1, by omega⟩) * F_term k
        = ∏ i : Fin n, F_term i
      have hsplit : (Finset.univ : Finset (Fin n))
          = (Finset.univ.filter (· < k)) ∪ (Finset.univ.filter (k < ·)) ∪ {k} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          Finset.mem_singleton, true_and, true_iff]
        rcases lt_trichotomy i k with h | rfl | h <;> tauto
      have hd12 : Disjoint (Finset.univ.filter (· < k)) (Finset.univ.filter (k < ·)) :=
        Finset.disjoint_left.mpr fun i h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hd3 : Disjoint ((Finset.univ.filter (· < k)) ∪ (Finset.univ.filter (k < ·))) {k} :=
        Finset.disjoint_singleton_right.mpr fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact lt_irrefl k (Finset.mem_filter.mp h1).2
          · exact lt_irrefl k (Finset.mem_filter.mp h2).2
      rw [hsplit, Finset.prod_union hd3, Finset.prod_union hd12, Finset.prod_singleton]
      congr 1; congr 1
      · refine Finset.prod_nbij (fun j : Fin k.1 => (⟨j.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr j.2⟩
        · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
        · intro i hi
          have hlt : i.1 < k.1 := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      · refine Finset.prod_nbij (fun j : Fin m₂ => (⟨k.1 + 1 + j.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩
        · intro a _ b _ hab; exact Fin.ext (by have := Fin.mk.inj hab; omega)
        · intro i hi
          have hgt : k.1 < i.1 := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1 - (k.1 + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro _ _; rfl
    · push Not at hstr
      let S₁ : Finset (Fin n) := Finset.univ.filter fun i => t i.succ ≤ θ
      let S₂ : Finset (Fin n) := Finset.univ.filter fun i => ¬ (t i.succ ≤ θ)
      have hS₂_ge : ∀ i ∈ S₂, θ ≤ t i.castSucc := fun i hi => by
        have hgt : θ < t i.succ := not_le.mp (Finset.mem_filter.mp hi).2
        by_contra hlt
        exact not_lt.mpr (hstr i (not_le.mp hlt)) hgt
      let A₁ : Set Ω := ⋂ i ∈ S₁, (fun ω => X (t i.succ) ω - X (t i.castSucc) ω) ⁻¹' sets' i
      let A₂ : Set Ω := ⋂ i ∈ S₂, (fun ω => X (t i.succ) ω - X (t i.castSucc) ω) ⁻¹' sets' i
      have hInter_eq : (⋂ i : Fin n, (fun p => Z (t i.succ) p - Z (t i.castSucc) p) ⁻¹' sets' i)
          = A₁ ×ˢ A₂ := by
        ext p
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A₁, A₂, S₁, S₂,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · have h1 := h i; rwa [congr_fun (hinc_le i hi) p] at h1
          · have h1 := h i
            have hge := hS₂_ge i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
            rwa [congr_fun (hinc_ge i hge) p] at h1
        · rintro ⟨h1, h2⟩ i
          by_cases hi : t i.succ ≤ θ
          · rw [congr_fun (hinc_le i hi) p]; exact h1 i hi
          · have hge := hS₂_ge i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
            rw [congr_fun (hinc_ge i hge) p]; exact h2 i hi
      rw [hInter_eq, Measure.prod_prod]
      have hPA₁ := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hX.indep n t ht)) S₁
        (sets := sets') (fun i _ => hsets' i)
      have hPA₂ := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hX.indep n t ht)) S₂
        (sets := sets') (fun i _ => hsets' i)
      change P A₁ * P A₂ = _
      rw [hPA₁, hPA₂]
      have h1 : ∏ i ∈ S₁, P ((fun ω => X (t i.succ) ω - X (t i.castSucc) ω) ⁻¹' sets' i)
          = ∏ i ∈ S₁, (P.prod P) ((fun p => Z (t i.succ) p - Z (t i.castSucc) p) ⁻¹' sets' i) :=
        Finset.prod_congr rfl fun i hi => by
          rw [hinc_le i (Finset.mem_filter.mp hi).2]
          exact (measurePreserving_fst.measure_preimage
            (((hX.law _ _ (ht (Fin.castSucc_le_succ i))).aemeasurable).nullMeasurable (hsets' i))).symm
      have h2 : ∏ i ∈ S₂, P ((fun ω => X (t i.succ) ω - X (t i.castSucc) ω) ⁻¹' sets' i)
          = ∏ i ∈ S₂, (P.prod P) ((fun p => Z (t i.succ) p - Z (t i.castSucc) p) ⁻¹' sets' i) :=
        Finset.prod_congr rfl fun i hi => by
          rw [hinc_ge i (hS₂_ge i hi)]
          exact (measurePreserving_snd.measure_preimage
            (((hX.law _ _ (ht (Fin.castSucc_le_succ i))).aemeasurable).nullMeasurable (hsets' i))).symm
      rw [h1, h2, ← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
        Finset.filter_union_filter_not_eq]
  have hZ : HasIncrementLaws L Z (P.prod P) :=
    ⟨fun p => splicePath_zero hθ (hX.zero p.1), hZ_indep, hZ_law⟩
  refine hZ.map_path_eq hX ?_ ?_
  · exact aemeasurable_path (fun t => hZ.aemeasurable t) fun p t =>
      splicePath_rightContinuous (hright p.1) (hright p.2) t
  · exact aemeasurable_path (fun t => hX.aemeasurable t) fun ω t => hright ω t

/-! ## Splicing `Draw H R` on link `(s, h)` or on sender host `m.sender` -/

/-- Splice the four disturbance processes of link `(i₀, j₀)` (`linkPaused`,
`outage`, `jitterCount`, `jitterLevel`) from `θ` onward with `d₂`. -/
def Draw.spliceLink [DecidableEq H] (i₀ j₀ : H) (θ : Time) (d₁ d₂ : Draw H R) : Draw H R :=
  { d₁ with
    jitterCount := fun i j =>
      if i = i₀ ∧ j = j₀ then splicePath θ (d₁.jitterCount i j) (d₂.jitterCount i j)
      else d₁.jitterCount i j
    jitterLevel := fun i j n =>
      if i = i₀ ∧ j = j₀ then
        if n ≤ ⌊d₁.jitterCount i₀ j₀ θ⌋ then d₁.jitterLevel i j n
        else d₂.jitterLevel i j (n - ⌊d₁.jitterCount i₀ j₀ θ⌋)
      else d₁.jitterLevel i j n
    linkPaused := fun i j =>
      if i = i₀ ∧ j = j₀ then splicePath θ (d₁.linkPaused i j) (d₂.linkPaused i j)
      else d₁.linkPaused i j
    outage := fun i j =>
      if i = i₀ ∧ j = j₀ then splicePath θ (d₁.outage i j) (d₂.outage i j)
      else d₁.outage i j }

/-- Splice host `h₀`'s scheduling pauses (`hostPaused h₀`) from `θ` onward with `d₂`. -/
def Draw.spliceHost [DecidableEq H] (h₀ : H) (θ : Time) (d₁ d₂ : Draw H R) : Draw H R :=
  { d₁ with
    hostPaused := fun h =>
      if h = h₀ then splicePath θ (d₁.hostPaused h) (d₂.hostPaused h) else d₁.hostPaused h }

theorem measurable_spliceLink [DecidableEq H] (i₀ j₀ : H) (θ : Time) :
    Measurable fun p : Draw H R × Draw H R => p.1.spliceLink i₀ j₀ θ p.2 := by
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
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    by_cases h : i = i₀ ∧ j = j₀
    · simp only [Draw.spliceLink, ite_eq_left h]
      exact (measurable_splicePath θ).comp
        (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_jitterCount.comp measurable_fst))).prodMk
         ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_jitterCount.comp measurable_snd))))
    · simp only [Draw.spliceLink, ite_eq_right h]
      exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (measurable_draw_jitterCount.comp measurable_fst))
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun n => ?_
    by_cases h : i = i₀ ∧ j = j₀
    · simp only [Draw.spliceLink, ite_eq_left h]
      have hK : Measurable fun p : Draw H R × Draw H R => ⌊p.1.jitterCount i₀ j₀ θ⌋ :=
        Int.measurable_floor.comp ((measurable_pi_apply θ).comp
          ((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp
            (measurable_draw_jitterCount.comp measurable_fst))))
      have hL1 : Measurable fun p : Draw H R × Draw H R => p.1.jitterLevel i j n :=
        (measurable_pi_apply n).comp ((measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp (measurable_draw_jitterLevel.comp measurable_fst)))
      have hL2 : Measurable fun p : Draw H R × Draw H R => p.2.jitterLevel i j (n - ⌊p.1.jitterCount i₀ j₀ θ⌋) := by
        have heval : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 (n - q.2) :=
          measurable_from_prod_countable_left fun k => measurable_pi_apply (n - k)
        exact heval.comp
          (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            (measurable_draw_jitterLevel.comp measurable_snd))).prodMk hK)
      exact Measurable.ite (measurableSet_le measurable_const hK) hL1 hL2
    · simp only [Draw.spliceLink, ite_eq_right h]
      exact (measurable_pi_apply n).comp ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp (measurable_draw_jitterLevel.comp measurable_fst)))
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    by_cases h : i = i₀ ∧ j = j₀
    · simp only [Draw.spliceLink, ite_eq_left h]
      exact (measurable_splicePath θ).comp
        (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_linkPaused.comp measurable_fst))).prodMk
         ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_linkPaused.comp measurable_snd))))
    · simp only [Draw.spliceLink, ite_eq_right h]
      exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (measurable_draw_linkPaused.comp measurable_fst))
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    by_cases h : i = i₀ ∧ j = j₀
    · simp only [Draw.spliceLink, ite_eq_left h]
      exact (measurable_splicePath θ).comp
        (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_outage.comp measurable_fst))).prodMk
         ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_outage.comp measurable_snd))))
    · simp only [Draw.spliceLink, ite_eq_right h]
      exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (measurable_draw_outage.comp measurable_fst))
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
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.mediumStorm from
      measurable_draw_mediumStorm.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.stormLoss from
      measurable_draw_stormLoss.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.channelStorm from
      measurable_draw_channelStorm.comp measurable_fst

theorem measurable_spliceHost [DecidableEq H] (h₀ : H) (θ : Time) :
    Measurable fun p : Draw H R × Draw H R => p.1.spliceHost h₀ θ p.2 := by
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
  · refine measurable_pi_iff.mpr fun h => ?_
    by_cases hh : h = h₀
    · simp only [Draw.spliceHost, ite_eq_left hh]
      exact (measurable_splicePath θ).comp
        (((measurable_pi_apply h).comp (measurable_draw_hostPaused.comp measurable_fst)).prodMk
         ((measurable_pi_apply h).comp (measurable_draw_hostPaused.comp measurable_snd)))
    · simp only [Draw.spliceHost, ite_eq_right hh]
      exact (measurable_pi_apply h).comp (measurable_draw_hostPaused.comp measurable_fst)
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
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.mediumStorm from
      measurable_draw_mediumStorm.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.stormLoss from
      measurable_draw_stormLoss.comp measurable_fst
  · exact show Measurable fun p : Draw H R × Draw H R => p.1.channelStorm from
      measurable_draw_channelStorm.comp measurable_fst

/-- Regularity is preserved by `Draw.spliceLink`. -/
theorem Draw.Regular.spliceLink [DecidableEq H] {m : Told H R} {f : Member m} {d₁ d₂ : Draw H R}
    (h₁ : d₁.Regular f) (h₂ : d₂.Regular f) (i₀ j₀ : H) (θ : Time) :
    (d₁.spliceLink i₀ j₀ θ d₂).Regular f where
  split_mem := h₁.split_mem
  logRate_mem := h₁.logRate_mem
  wander_continuous := h₁.wander_continuous
  deviceLogRate_mem := h₁.deviceLogRate_mem
  deviceWander_continuous := h₁.deviceWander_continuous
  deviceJitter_nonneg := h₁.deviceJitter_nonneg
  txJitter_nonneg := h₁.txJitter_nonneg
  rxJitter_nonneg := h₁.rxJitter_nonneg
  pktJitter_nonneg := h₁.pktJitter_nonneg
  jitter_nonneg := fun i j n => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact h₁.jitter_nonneg i j n
    · exact h₂.jitter_nonneg i j _
    · exact h₁.jitter_nonneg i j n
  linkPaused_monotone := fun i j => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact splicePath_monotone (h₁.linkPaused_monotone i j) (h₂.linkPaused_monotone i j)
    · exact h₁.linkPaused_monotone i j
  linkPaused_tame := fun i j => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact splicePath_tame (h₁.linkPaused_tame i j) (h₂.linkPaused_monotone i j)
    · exact h₁.linkPaused_tame i j
  hostPaused_monotone := h₁.hostPaused_monotone
  hostPaused_tame := h₁.hostPaused_tame

/-- Regularity is preserved by `Draw.spliceHost`. -/
theorem Draw.Regular.spliceHost [DecidableEq H] {m : Told H R} {f : Member m} {d₁ d₂ : Draw H R}
    (h₁ : d₁.Regular f) (h₂ : d₂.Regular f) (h₀ : H) (θ : Time) :
    (d₁.spliceHost h₀ θ d₂).Regular f where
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
  hostPaused_monotone := fun h => by
    simp only [Draw.spliceHost]
    split_ifs
    · exact splicePath_monotone (h₁.hostPaused_monotone h) (h₂.hostPaused_monotone h)
    · exact h₁.hostPaused_monotone h
  hostPaused_tame := fun h => by
    simp only [Draw.spliceHost]
    split_ifs
    · exact splicePath_tame (h₁.hostPaused_tame h) (h₂.hostPaused_monotone h)
    · exact h₁.hostPaused_tame h

/-- Shapedness is preserved by `Draw.spliceLink` when `θ ≥ 0`. -/
theorem Draw.Shaped.spliceLink [DecidableEq H] {m : Told H R} {f : Member m} {d₁ d₂ : Draw H R}
    (h₁ : d₁.Shaped f) (h₂ : d₂.Shaped f) (i₀ j₀ : H) {θ : Time} (hθ : 0 ≤ θ) :
    (d₁.spliceLink i₀ j₀ θ d₂).Shaped f where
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
  jitterCount_zero := fun i j => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact splicePath_zero hθ (h₁.jitterCount_zero i j)
    · exact h₁.jitterCount_zero i j
  jitterCount_monotone := fun i j => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact splicePath_monotone (h₁.jitterCount_monotone i j) (h₂.jitterCount_monotone i j)
    · exact h₁.jitterCount_monotone i j
  jitterCount_right := fun i j => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact splicePath_rightContinuous (h₁.jitterCount_right i j) (h₂.jitterCount_right i j)
    · exact h₁.jitterCount_right i j
  jitterLevel_nonneg := fun i j n => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact h₁.jitterLevel_nonneg i j n
    · exact h₂.jitterLevel_nonneg i j _
    · exact h₁.jitterLevel_nonneg i j n
  linkPaused_zero := fun i j => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact splicePath_zero hθ (h₁.linkPaused_zero i j)
    · exact h₁.linkPaused_zero i j
  linkPaused_monotone := fun i j => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact splicePath_monotone (h₁.linkPaused_monotone i j) (h₂.linkPaused_monotone i j)
    · exact h₁.linkPaused_monotone i j
  linkPaused_right := fun i j => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact splicePath_rightContinuous (h₁.linkPaused_right i j) (h₂.linkPaused_right i j)
    · exact h₁.linkPaused_right i j
  outage_zero := fun i j => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact splicePath_zero hθ (h₁.outage_zero i j)
    · exact h₁.outage_zero i j
  outage_monotone := fun i j => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact splicePath_monotone (h₁.outage_monotone i j) (h₂.outage_monotone i j)
    · exact h₁.outage_monotone i j
  outage_right := fun i j => by
    simp only [Draw.spliceLink]
    split_ifs
    · exact splicePath_rightContinuous (h₁.outage_right i j) (h₂.outage_right i j)
    · exact h₁.outage_right i j
  hostPaused_zero := h₁.hostPaused_zero
  hostPaused_monotone := h₁.hostPaused_monotone
  hostPaused_right := h₁.hostPaused_right
  mediumStorm_zero := h₁.mediumStorm_zero
  mediumStorm_monotone := h₁.mediumStorm_monotone
  mediumStorm_right := h₁.mediumStorm_right
  stormLoss_zero := h₁.stormLoss_zero
  stormLoss_monotone := h₁.stormLoss_monotone
  stormLoss_right := h₁.stormLoss_right
  channelStorm_zero := h₁.channelStorm_zero
  channelStorm_monotone := h₁.channelStorm_monotone
  channelStorm_right := h₁.channelStorm_right

/-- Shapedness is preserved by `Draw.spliceHost` when `θ ≥ 0`. -/
theorem Draw.Shaped.spliceHost [DecidableEq H] {m : Told H R} {f : Member m} {d₁ d₂ : Draw H R}
    (h₁ : d₁.Shaped f) (h₂ : d₂.Shaped f) (h₀ : H) {θ : Time} (hθ : 0 ≤ θ) :
    (d₁.spliceHost h₀ θ d₂).Shaped f where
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
  hostPaused_zero := fun h => by
    simp only [Draw.spliceHost]
    split_ifs
    · exact splicePath_zero hθ (h₁.hostPaused_zero h)
    · exact h₁.hostPaused_zero h
  hostPaused_monotone := fun h => by
    simp only [Draw.spliceHost]
    split_ifs
    · exact splicePath_monotone (h₁.hostPaused_monotone h) (h₂.hostPaused_monotone h)
    · exact h₁.hostPaused_monotone h
  hostPaused_right := fun h => by
    simp only [Draw.spliceHost]
    split_ifs
    · exact splicePath_rightContinuous (h₁.hostPaused_right h) (h₂.hostPaused_right h)
    · exact h₁.hostPaused_right h
  mediumStorm_zero := h₁.mediumStorm_zero
  mediumStorm_monotone := h₁.mediumStorm_monotone
  mediumStorm_right := h₁.mediumStorm_right
  stormLoss_zero := h₁.stormLoss_zero
  stormLoss_monotone := h₁.stormLoss_monotone
  stormLoss_right := h₁.stormLoss_right
  channelStorm_zero := h₁.channelStorm_zero
  channelStorm_monotone := h₁.channelStorm_monotone
  channelStorm_right := h₁.channelStorm_right

/-! ## Exact law preservation of `Draw.spliceLink` and `Draw.spliceHost` -/

/-- Splicing two independent i.i.d. `ℤ → ℝ` sequences at a fixed threshold `K : ℤ`
preserves `Measure.infinitePi (fun _ : ℤ => ν)`. -/
private theorem map_spliceSeq (ν : Measure ℝ) [IsProbabilityMeasure ν] (K : ℤ) :
    ((Measure.infinitePi fun _ : ℤ => ν).prod (Measure.infinitePi fun _ : ℤ => ν)).map
        (fun p : (ℤ → ℝ) × (ℤ → ℝ) => fun n : ℤ => if n ≤ K then p.1 n else p.2 (n - K))
      = Measure.infinitePi fun _ : ℤ => ν := by
  let μ := Measure.infinitePi fun _ : ℤ => ν
  let φ : (ℤ → ℝ) × (ℤ → ℝ) → ℤ → ℝ := fun p n => if n ≤ K then p.1 n else p.2 (n - K)
  have hφm : Measurable φ := by
    refine measurable_pi_iff.mpr fun n => ?_
    by_cases hn : n ≤ K
    · simp only [φ, ite_eq_left hn]; exact (measurable_pi_apply n).comp measurable_fst
    · simp only [φ, ite_eq_right hn]; exact (measurable_pi_apply (n - K)).comp measurable_snd
  have hmarg : ∀ n : ℤ, (μ.prod μ).map (fun p => φ p n) = ν := fun n => by
    by_cases hn : n ≤ K
    · simp only [φ, ite_eq_left hn]
      have hmp := (measurePreserving_eval_infinitePi (fun _ : ℤ => ν) n).comp
        (measurePreserving_fst (μ := μ) (ν := μ))
      exact hmp.map_eq
    · simp only [φ, ite_eq_right hn]
      have hmp := (measurePreserving_eval_infinitePi (fun _ : ℤ => ν) (n - K)).comp
        (measurePreserving_snd (μ := μ) (ν := μ))
      exact hmp.map_eq
  have hind : iIndepFun (fun (n : ℤ) p => φ p n) (μ.prod μ) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let S₁ := S.filter (· ≤ K)
    let S₂ := S.filter fun n => ¬ n ≤ K
    have hpre : (⋂ n ∈ S, (fun p => φ p n) ⁻¹' sets n)
        = (⋂ n ∈ S₁, (fun x : ℤ → ℝ => x n) ⁻¹' sets n)
            ×ˢ (⋂ n ∈ S₂, (fun y : ℤ → ℝ => y (n - K)) ⁻¹' sets n) := by
      ext p
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₁, S₂, Finset.mem_filter]
      constructor
      · intro h
        refine ⟨fun n ⟨hn, hle⟩ => ?_, fun n ⟨hn, hgt⟩ => ?_⟩
        · have := h n hn; rwa [show φ p n = p.1 n by simp only [φ, ite_eq_left hle]] at this
        · have := h n hn; rwa [show φ p n = p.2 (n - K) by simp only [φ, ite_eq_right hgt]] at this
      · rintro ⟨h1, h2⟩ n hn
        by_cases hle : n ≤ K
        · rw [show φ p n = p.1 n by simp only [φ, ite_eq_left hle]]; exact h1 n ⟨hn, hle⟩
        · rw [show φ p n = p.2 (n - K) by simp only [φ, ite_eq_right hle]]; exact h2 n ⟨hn, hle⟩
    rw [hpre, Measure.prod_prod]
    have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (iIndepFun_infinitePi (P := fun _ : ℤ => ν) (X := fun _ => id) (fun _ => measurable_id)))
      S₁ (sets := sets) (fun n hn => hsets n (Finset.mem_filter.mp hn).1)
    have hinj : Function.Injective (fun n : ℤ => n - K) := fun a b h => sub_left_inj.mp h
    have h2 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      ((iIndepFun_infinitePi (P := fun _ : ℤ => ν) (X := fun _ => id) (fun _ => measurable_id)).precomp
        hinj)) S₂ (sets := sets) (fun n hn => hsets n (Finset.mem_filter.mp hn).1)
    simp only [id_eq] at h1 h2
    rw [h1, h2]
    have hm1 : ∏ n ∈ S₁, μ ((fun x : ℤ → ℝ => x n) ⁻¹' sets n)
        = ∏ n ∈ S₁, (μ.prod μ) ((fun p => φ p n) ⁻¹' sets n) :=
      Finset.prod_congr rfl fun n hn => by
        have hle := (Finset.mem_filter.mp hn).2
        have heq : (fun p => φ p n) = fun p : (ℤ → ℝ) × (ℤ → ℝ) => p.1 n :=
          funext fun p => by simp only [φ, ite_eq_left hle]
        rw [heq]
        exact (measurePreserving_fst.measure_preimage
          ((measurable_pi_apply n) (hsets n (Finset.mem_filter.mp hn).1)).nullMeasurableSet).symm
    have hm2 : ∏ n ∈ S₂, μ ((fun y : ℤ → ℝ => y (n - K)) ⁻¹' sets n)
        = ∏ n ∈ S₂, (μ.prod μ) ((fun p => φ p n) ⁻¹' sets n) :=
      Finset.prod_congr rfl fun n hn => by
        have hgt := (Finset.mem_filter.mp hn).2
        have heq : (fun p => φ p n) = fun p : (ℤ → ℝ) × (ℤ → ℝ) => p.2 (n - K) :=
          funext fun p => by simp only [φ, ite_eq_right hgt]
        rw [heq]
        exact (measurePreserving_snd.measure_preimage
          ((measurable_pi_apply (n - K)) (hsets n (Finset.mem_filter.mp hn).1)).nullMeasurableSet).symm
    rw [hm1, hm2, ← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
      Finset.filter_union_filter_not_eq]
  rw [hind.map_fun_eq_infinitePi_map₀ hφm.aemeasurable]
  congr 1; funext n; exact hmarg n

/-- `Draw.ofParts x` always satisfies `split i j + split j i = 1`. -/
private theorem Draw.ofParts_split_swap [DecidableEq H] (x : (p : Part H R) → p.Val) (i j : H) :
    (Draw.ofParts x).split i j + (Draw.ofParts x).split j i = 1 := by
  by_cases h : i = j
  · subst h; simp only [Draw.ofParts, dite_true]; norm_num
  · have h' : j ≠ i := Ne.symm h
    simp only [Draw.ofParts, dite_eq_right h, dite_eq_right h']
    have hpair : pairOf j i h' = pairOf i j h := by
      unfold pairOf; congr 1; exact Sym2.eq_swap
    rw [hpair]
    rcases refOrientation_pairOf i j h with hp | hp
    · have hne : (refOrientation H (pairOf i j h)).1 ≠ (j, i) := by
        rw [hp]; intro heq; exact h (Prod.mk.inj heq).1
      rw [ite_eq_left hp, ite_eq_right hne]; ring
    · have hne : (refOrientation H (pairOf i j h)).1 ≠ (i, j) := by
        rw [hp]; intro heq; exact h' (Prod.mk.inj heq).1
      rw [ite_eq_right hne, ite_eq_left hp]; ring

/-- Recovering any coordinate `p` from `Draw.ofParts x` returns `x p`. -/
private theorem Draw.ofParts_part [DecidableEq H] (x : (p : Part H R) → p.Val) (p : Part H R) :
    (Draw.ofParts x).part (refOrientation H) p = x p := by
  cases p with
  | split z =>
    set i := (refOrientation H z).1.1
    set j := (refOrientation H z).1.2
    have hne : i ≠ j := by
      intro heq
      have hz : s(i, j) = z.1 := (refOrientation H z).2
      exact z.2 (by rw [← hz, heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hpair : pairOf i j hne = z := Subtype.ext (refOrientation H z).2
    show (Draw.ofParts x).split i j = x (.split z)
    simp only [Draw.ofParts, dite_eq_right hne]
    rw [hpair]
    exact ite_eq_left rfl
  | _ => rfl

/-- Universal single-part replacement theorem: replacing one independent part `p₀` of `D`
by a measurable combiner `ψ rest x y` whose law under `(x, y) ~ ν × ν` equals `ν` for every
fixed `rest`, preserves the exact joint law `P.map D`. -/
private theorem Prior.map_replacePart [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (p₀ : Part H R)
    (g : Draw H R → p₀.Val → Draw H R)
    (hg_m : Measurable fun q : Draw H R × p₀.Val => g q.1 q.2)
    (hg_swap : ∀ d v, (∀ i j, d.split i j + d.split j i = 1) →
      ∀ i j, (g d v).split i j + (g d v).split j i = 1)
    (hg_ne : ∀ d v (p : Part H R), p ≠ p₀ →
      (g d v).part (refOrientation H) p = d.part (refOrientation H) p)
    (ψ : ((p : {p : Part H R // p ≠ p₀}) → p.1.Val) → p₀.Val → p₀.Val → p₀.Val)
    (hψ_m : Measurable fun q : (((p : {p : Part H R // p ≠ p₀}) → p.1.Val) × (p₀.Val × p₀.Val)) =>
      ψ q.1 q.2.1 q.2.2)
    (hg_eq : ∀ d v, (g d v).part (refOrientation H) p₀
      = ψ (fun p => d.part (refOrientation H) p.1) (d.part (refOrientation H) p₀) v)
    (hψ_law : ∀ rest,
      let ν := P.map (fun ω => (D ω).part (refOrientation H) p₀)
      (ν.prod ν).map (fun xy => ψ rest xy.1 xy.2) = ν) :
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
  have hg_rec : ∀ x₂ x₁ v, g (reconstruct (x₂, x₁)) v = reconstruct (x₂, ψ x₂ x₁ v) :=
    fun x₂ x₁ v => by
      have hswap1 : ∀ i j, (reconstruct (x₂, x₁)).split i j + (reconstruct (x₂, x₁)).split j i = 1 :=
        Draw.ofParts_split_swap _
      have hparts : (g (reconstruct (x₂, x₁)) v).part o = comb x₂ (ψ x₂ x₁ v) := by
        funext p
        by_cases h : p = p₀
        · subst h
          simp only [comb, dite_true]
          rw [hg_eq]
          congr 1
          · funext q; exact (Draw.ofParts_part _ q.1).trans (by simp [comb, dite_eq_right q.2])
          · exact (Draw.ofParts_part _ p).trans (by simp [comb])
        · simp only [comb, dite_eq_right h]
          rw [hg_ne _ _ p h, Draw.ofParts_part]
          simp only [comb, dite_eq_right h]
      rw [← Draw.ofParts_eq (g (reconstruct (x₂, x₁)) v) (hg_swap _ v hswap1), hparts]
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply hg_m hE, Measure.prod_apply (hE.preimage hg_m), ← hmap_D]
  have hmeas_sec : Measurable fun d : Draw H R => ν (Prod.mk d ⁻¹' ((fun q => g q.1 q.2) ⁻¹' E)) :=
    measurable_measure_prodMk_left (hE.preimage hg_m)
  rw [lintegral_map hmeas_sec hrec_m]
  have hrew : (fun q : (((p : S) → p.1.Val) × p₀.Val) =>
        ν (Prod.mk (reconstruct q) ⁻¹' ((fun p => g p.1 p.2) ⁻¹' E)))
      = fun q => ν {v | reconstruct (q.1, ψ q.1 q.2 v) ∈ E} := by
    funext q; congr 1; ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hg_rec]
  rw [hrew]
  have hE_ψ : MeasurableSet {q : (((p : S) → p.1.Val) × (p₀.Val × p₀.Val)) |
      reconstruct (q.1, ψ q.1 q.2.1 q.2.2) ∈ E} :=
    hE.preimage (hrec_m.comp (measurable_fst.prodMk hψ_m))
  have hmeas_inner : Measurable fun q : (((p : S) → p.1.Val) × p₀.Val) =>
      ν {v | reconstruct (q.1, ψ q.1 q.2 v) ∈ E} := by
    rw [← hrew]; exact hmeas_sec.comp hrec_m
  rw [lintegral_prod _ hmeas_inner.aemeasurable]
  have hstep : ∀ x₂ : (p : S) → p.1.Val,
      ∫⁻ x₁, ν {v | reconstruct (x₂, ψ x₂ x₁ v) ∈ E} ∂ν = ν {z | reconstruct (x₂, z) ∈ E} :=
    fun x₂ => by
      have hEx₂ : MeasurableSet {xy : p₀.Val × p₀.Val | reconstruct (x₂, ψ x₂ xy.1 xy.2) ∈ E} :=
        hE_ψ.preimage (measurable_const.prodMk measurable_id)
      have hprod_eq : ∫⁻ x₁, ν {v | reconstruct (x₂, ψ x₂ x₁ v) ∈ E} ∂ν
          = (ν.prod ν) {xy : p₀.Val × p₀.Val | reconstruct (x₂, ψ x₂ xy.1 xy.2) ∈ E} :=
        (Measure.prod_apply hEx₂).symm
      have hψ_x₂_m : Measurable fun xy : p₀.Val × p₀.Val => ψ x₂ xy.1 xy.2 :=
        hψ_m.comp (measurable_const.prodMk measurable_id)
      have hEz : MeasurableSet {z : p₀.Val | reconstruct (x₂, z) ∈ E} :=
        hE.preimage (hrec_m.comp (measurable_const.prodMk measurable_id))
      rw [hprod_eq, show {xy : p₀.Val × p₀.Val | reconstruct (x₂, ψ x₂ xy.1 xy.2) ∈ E}
          = (fun xy => ψ x₂ xy.1 xy.2) ⁻¹' {z | reconstruct (x₂, z) ∈ E} from rfl,
        ← Measure.map_apply hψ_x₂_m hEz, hψ_law x₂]
  simp_rw [hstep]
  calc ∫⁻ x₂, ν {z | reconstruct (x₂, z) ∈ E} ∂μ₂
      = (μ₂.prod ν) (reconstruct ⁻¹' E) := (Measure.prod_apply (hE.preimage hrec_m)).symm
    _ = ((μ₂.prod ν).map reconstruct) E := (Measure.map_apply hrec_m hE).symm

/-- Composing two measure-preserving stochastic transitions driven by independent inputs. -/
private theorem map_step_compose {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν₁ : Measure β} {ν₂ : Measure γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {f₁ : α → β → α} {f₂ : α → γ → α}
    (hf₁ : Measurable fun p : α × β => f₁ p.1 p.2)
    (hf₂ : Measurable fun p : α × γ => f₂ p.1 p.2)
    (h1 : (μ.prod ν₁).map (fun p => f₁ p.1 p.2) = μ)
    (h2 : (μ.prod ν₂).map (fun p => f₂ p.1 p.2) = μ) :
    (μ.prod (ν₁.prod ν₂)).map (fun p => f₂ (f₁ p.1 p.2.1) p.2.2) = μ := by
  have hcomp_m : Measurable fun p : α × (β × γ) => f₂ (f₁ p.1 p.2.1) p.2.2 :=
    hf₂.comp ((hf₁.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply hcomp_m hE, ← lintegral_indicator_one (hE.preimage hcomp_m)]
  have h1_ind : (fun p : α × (β × γ) =>
      ((fun p : α × (β × γ) => f₂ (f₁ p.1 p.2.1) p.2.2) ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) p)
      = fun p => E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ (f₁ p.1 p.2.1) p.2.2) := by
    funext p
    by_cases h : f₂ (f₁ p.1 p.2.1) p.2.2 ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show p ∈ _ from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show p ∉ _ from h)]
  change ∫⁻ p, ((fun p : α × (β × γ) => f₂ (f₁ p.1 p.2.1) p.2.2) ⁻¹' E).indicator
      (fun _ => (1 : ℝ≥0∞)) p ∂(μ.prod (ν₁.prod ν₂)) = μ E
  rw [h1_ind]
  have hm3 : Measurable fun p : α × (β × γ) =>
      E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ (f₁ p.1 p.2.1) p.2.2) :=
    (measurable_const.indicator hE).comp hcomp_m
  rw [lintegral_prod _ hm3.aemeasurable]
  have hinner : ∀ a : α,
      ∫⁻ bc, E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ (f₁ a bc.1) bc.2) ∂(ν₁.prod ν₂)
        = ∫⁻ c, ∫⁻ b, E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ (f₁ a b) c) ∂ν₁ ∂ν₂ := fun a => by
    have hma : Measurable fun bc : β × γ =>
        E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ (f₁ a bc.1) bc.2) :=
      hm3.comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod_symm _ hma.aemeasurable
  simp_rw [hinner]
  have hm2 : Measurable fun ac : α × γ =>
      ∫⁻ b, E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ (f₁ ac.1 b) ac.2) ∂ν₁ := by
    have h3 : Measurable fun q : (α × γ) × β =>
        E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ (f₁ q.1.1 q.2) q.1.2) :=
      (measurable_const.indicator hE).comp
        (hf₂.comp ((hf₁.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst)))
    exact h3.lintegral_prod_right'
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  have hstep1 : ∀ c : γ,
      ∫⁻ a, ∫⁻ b, E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ (f₁ a b) c) ∂ν₁ ∂μ
        = ∫⁻ a', E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ a' c) ∂μ := fun c => by
    have hmc : Measurable fun ab : α × β =>
        E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ (f₁ ab.1 ab.2) c) :=
      (measurable_const.indicator hE).comp (hf₂.comp (hf₁.prodMk measurable_const))
    have hmf2c : Measurable fun a' : α => E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ a' c) :=
      (measurable_const.indicator hE).comp (hf₂.comp (measurable_id.prodMk measurable_const))
    rw [← lintegral_prod _ hmc.aemeasurable, ← lintegral_map hmf2c hf₁, h1]
  simp_rw [hstep1]
  have hmf2 : Measurable fun ac : α × γ => E.indicator (fun _ => (1 : ℝ≥0∞)) (f₂ ac.1 ac.2) :=
    (measurable_const.indicator hE).comp hf₂
  rw [← lintegral_prod_symm _ hmf2.aemeasurable, ← lintegral_map (measurable_const.indicator hE) hf₂,
    h2]
  exact lintegral_indicator_one hE

/-- **Splicing host `h₀`'s pauses from `θ ≥ 0` onward preserves the exact law of `Draw H R`.** -/
theorem Prior.map_spliceHost [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (h₀ : H) {θ : Time} (hθ : 0 ≤ θ) :
    (P.prod P).map (fun p : Ω × Ω => (D p.1).spliceHost h₀ θ (D p.2)) = P.map D := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  let p₀ : Part H R := .hostPaused h₀
  let g : Draw H R → (Time → ℝ) → Draw H R := fun d v =>
    { d with hostPaused := fun h => if h = h₀ then splicePath θ (d.hostPaused h) v else d.hostPaused h }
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
    · refine measurable_pi_iff.mpr fun h => ?_
      by_cases hh : h = h₀
      · simp only [g, ite_eq_left hh]
        exact (measurable_splicePath θ).comp
          (((measurable_pi_apply h).comp (measurable_draw_hostPaused.comp measurable_fst)).prodMk
            measurable_snd)
      · simp only [g, ite_eq_right hh]
        exact (measurable_pi_apply h).comp (measurable_draw_hostPaused.comp measurable_fst)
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
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.mediumStorm from
        measurable_draw_mediumStorm.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.stormLoss from
        measurable_draw_stormLoss.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.channelStorm from
        measurable_draw_channelStorm.comp measurable_fst
  have hX₁m : AEMeasurable (fun ω => (D ω).part o p₀) P :=
    (measurable_part o p₀).comp_aemeasurable hm
  have hspl_law : ((P.map (fun ω => (D ω).part o p₀)).prod
        (P.map (fun ω => (D ω).part o p₀))).map (fun xy => splicePath θ xy.1 xy.2)
      = P.map (fun ω => (D ω).part o p₀) := by
    have hpair_m : AEMeasurable (fun q : Ω × Ω => ((D q.1).part o p₀, (D q.2).part o p₀)) (P.prod P) :=
      (hX₁m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        (hX₁m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    rw [← map_prod_fst_snd hX₁m hX₁m,
      AEMeasurable.map_map_of_aemeasurable (measurable_splicePath θ).aemeasurable hpair_m]
    have hE := hD.hostPaused_law h₀
    let L : ℝ → ℝ → Measure ℝ := fun s t =>
      GenerativeWorld.pauseLaw (Real.toNNReal (f.hostPauseRate h₀ * (t - s))) (f.hostPauseLength h₀)
    have hinc : HasIncrementLaws L (fun t ω => (D ω).hostPaused h₀ t) P :=
      ⟨hE.zero, hE.increments, hE.law⟩
    exact HasIncrementLaws.map_splicePath hinc hE.rightContinuous hθ
  have hstep := hD.map_replacePart p₀ g hg_m (fun _ _ h => h)
    (fun d v p hp => by
      cases p with
      | hostPaused h =>
        have hh : h ≠ h₀ := fun e => hp (by rw [e])
        simp only [g, Draw.part, ite_eq_right hh]
      | _ => rfl)
    (fun _ x y => splicePath θ x y)
    ((measurable_splicePath θ).comp measurable_snd)
    (fun d v => by simp only [g, p₀, Draw.part, ite_true])
    (fun _ => hspl_law)
  have hpair_m : AEMeasurable (fun q : Ω × Ω => (D q.1, (D q.2).part o p₀)) (P.prod P) :=
    (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (hX₁m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [← hstep, ← map_prod_fst_snd hm hX₁m,
    AEMeasurable.map_map_of_aemeasurable hg_m.aemeasurable hpair_m]
  congr 1; funext p
  simp only [Function.comp_apply, g, p₀, Draw.part, Draw.spliceHost]
  congr 1; funext h; split_ifs with hh
  · subst hh; rfl
  · rfl

/-- **Splicing link `(i₀, j₀)`'s disturbances from `θ ≥ 0` onward preserves the exact
law of `Draw H R`.** -/
theorem Prior.map_spliceLink [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i₀ j₀ : H) {θ : Time} (hθ : 0 ≤ θ) :
    (P.prod P).map (fun p : Ω × Ω => (D p.1).spliceLink i₀ j₀ θ (D p.2)) = P.map D := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  let pL : Part H R := .jitterLevel i₀ j₀
  let pC : Part H R := .jitterCount i₀ j₀
  let pO : Part H R := .outage i₀ j₀
  let pP : Part H R := .linkPaused i₀ j₀
  have hLm : AEMeasurable (fun ω => (D ω).part o pL) P := (measurable_part o pL).comp_aemeasurable hm
  have hCm : AEMeasurable (fun ω => (D ω).part o pC) P := (measurable_part o pC).comp_aemeasurable hm
  have hOm : AEMeasurable (fun ω => (D ω).part o pO) P := (measurable_part o pO).comp_aemeasurable hm
  have hPm : AEMeasurable (fun ω => (D ω).part o pP) P := (measurable_part o pP).comp_aemeasurable hm
  let μ := P.map D
  let νL := P.map (fun ω => (D ω).part o pL)
  let νC := P.map (fun ω => (D ω).part o pC)
  let νO := P.map (fun ω => (D ω).part o pO)
  let νP := P.map (fun ω => (D ω).part o pP)
  have _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm).mpr hprob
  have _ : IsProbabilityMeasure νL := (Measure.isProbabilityMeasure_map_iff hLm).mpr hprob
  have _ : IsProbabilityMeasure νC := (Measure.isProbabilityMeasure_map_iff hCm).mpr hprob
  have _ : IsProbabilityMeasure νO := (Measure.isProbabilityMeasure_map_iff hOm).mpr hprob
  have _ : IsProbabilityMeasure νP := (Measure.isProbabilityMeasure_map_iff hPm).mpr hprob
  -- Step 1: splice `jitterLevel i₀ j₀` using `K = ⌊d.jitterCount i₀ j₀ θ⌋`.
  let gL : Draw H R → (ℤ → ℝ) → Draw H R := fun d v =>
    { d with
      jitterLevel := fun i j n =>
        if i = i₀ ∧ j = j₀ then
          if n ≤ ⌊d.jitterCount i₀ j₀ θ⌋ then d.jitterLevel i j n
          else v (n - ⌊d.jitterCount i₀ j₀ θ⌋)
        else d.jitterLevel i j n }
  have hgL_m : Measurable fun q : Draw H R × (ℤ → ℝ) => gL q.1 q.2 := by
    apply measurable_draw
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.split from
        measurable_draw_split.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.offset from
        measurable_draw_offset.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.logRate from
        measurable_draw_logRate.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.wander from
        measurable_draw_wander.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.deviceLogRate from
        measurable_draw_deviceLogRate.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.deviceWander from
        measurable_draw_deviceWander.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.reportError from
        measurable_draw_reportError.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.deviceJitter from
        measurable_draw_deviceJitter.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.jitterCount from
        measurable_draw_jitterCount.comp measurable_fst
    · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
        measurable_pi_iff.mpr fun n => ?_
      by_cases h : i = i₀ ∧ j = j₀
      · simp only [gL, ite_eq_left h]
        have hK : Measurable fun q : Draw H R × (ℤ → ℝ) => ⌊q.1.jitterCount i₀ j₀ θ⌋ :=
          Int.measurable_floor.comp ((measurable_pi_apply θ).comp
            ((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp
              (measurable_draw_jitterCount.comp measurable_fst))))
        have hL1 : Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.jitterLevel i j n :=
          (measurable_pi_apply n).comp ((measurable_pi_apply j).comp
            ((measurable_pi_apply i).comp (measurable_draw_jitterLevel.comp measurable_fst)))
        have hL2 : Measurable fun q : Draw H R × (ℤ → ℝ) => q.2 (n - ⌊q.1.jitterCount i₀ j₀ θ⌋) := by
          have heval : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 (n - q.2) :=
            measurable_from_prod_countable_left fun k => measurable_pi_apply (n - k)
          exact heval.comp (measurable_snd.prodMk hK)
        exact Measurable.ite (measurableSet_le measurable_const hK) hL1 hL2
      · simp only [gL, ite_eq_right h]
        exact (measurable_pi_apply n).comp ((measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp (measurable_draw_jitterLevel.comp measurable_fst)))
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.linkPaused from
        measurable_draw_linkPaused.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.outage from
        measurable_draw_outage.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.dropped from
        measurable_draw_dropped.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.hostPaused from
        measurable_draw_hostPaused.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.reportQuant from
        measurable_draw_reportQuant.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.reportOutlier from
        measurable_draw_reportOutlier.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.txJitterCount from
        measurable_draw_txJitterCount.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.txJitterLevel from
        measurable_draw_txJitterLevel.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.rxJitterCount from
        measurable_draw_rxJitterCount.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.rxJitterLevel from
        measurable_draw_rxJitterLevel.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.pktJitter from
        measurable_draw_pktJitter.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.mediumStorm from
        measurable_draw_mediumStorm.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.stormLoss from
        measurable_draw_stormLoss.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (ℤ → ℝ) => q.1.channelStorm from
        measurable_draw_channelStorm.comp measurable_fst
  have hνL_eq : νL = Measure.infinitePi fun _ : ℤ => f.jitterLaw i₀ j₀ :=
    (hD.jitterLevel_law i₀ j₀).map_eq
  have hstepL : (μ.prod νL).map (fun q => gL q.1 q.2) = μ := by
    have hneCL : pC ≠ pL := by simp [pC, pL]
    let pC_sub : {p : Part H R // p ≠ pL} := ⟨pC, hneCL⟩
    let ψL : ((p : {p : Part H R // p ≠ pL}) → p.1.Val) → (ℤ → ℝ) → (ℤ → ℝ) → (ℤ → ℝ) :=
      fun rest x y n =>
        let K := ⌊rest pC_sub θ⌋
        if n ≤ K then x n else y (n - K)
    have hψL_m : Measurable fun q : (((p : {p : Part H R // p ≠ pL}) → p.1.Val) ×
        ((ℤ → ℝ) × (ℤ → ℝ))) => ψL q.1 q.2.1 q.2.2 := by
      refine measurable_pi_iff.mpr fun n => ?_
      have hK : Measurable fun q : (((p : {p : Part H R // p ≠ pL}) → p.1.Val) ×
          ((ℤ → ℝ) × (ℤ → ℝ))) => ⌊q.1 pC_sub θ⌋ :=
        Int.measurable_floor.comp ((measurable_pi_apply θ).comp
          ((measurable_pi_apply pC_sub).comp measurable_fst))
      have h1 : Measurable fun q : (((p : {p : Part H R // p ≠ pL}) → p.1.Val) ×
          ((ℤ → ℝ) × (ℤ → ℝ))) => q.2.1 n :=
        (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
      have h2 : Measurable fun q : (((p : {p : Part H R // p ≠ pL}) → p.1.Val) ×
          ((ℤ → ℝ) × (ℤ → ℝ))) => q.2.2 (n - ⌊q.1 pC_sub θ⌋) := by
        have heval : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 (n - q.2) :=
          measurable_from_prod_countable_left fun k => measurable_pi_apply (n - k)
        exact heval.comp ((measurable_snd.comp measurable_snd).prodMk hK)
      exact Measurable.ite (measurableSet_le measurable_const hK) h1 h2
    exact hD.map_replacePart pL gL hgL_m (fun _ _ h => h)
      (fun d v p hp => by
        cases p with
        | jitterLevel i j =>
          have hij : ¬ (i = i₀ ∧ j = j₀) := fun ⟨hi, hj⟩ => hp (by rw [hi, hj])
          funext n; simp only [gL, Draw.part, ite_eq_right hij]
        | _ => rfl)
      ψL hψL_m
      (fun d v => by funext n; simp only [gL, ψL, pL, pC, pC_sub, Draw.part, ite_true, and_self])
      (fun rest => by
        change (νL.prod νL).map (fun xy => ψL rest xy.1 xy.2) = νL
        rw [hνL_eq]
        have _ := f.jitterLaw_prob i₀ j₀
        exact map_spliceSeq (f.jitterLaw i₀ j₀) ⌊rest pC_sub θ⌋)
  -- Step 2: splice `jitterCount i₀ j₀`.
  let gC : Draw H R → (Time → ℝ) → Draw H R := fun d v =>
    { d with jitterCount := fun i j => if i = i₀ ∧ j = j₀ then splicePath θ (d.jitterCount i j) v else d.jitterCount i j }
  have hgC_m : Measurable fun q : Draw H R × (Time → ℝ) => gC q.1 q.2 := by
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
    · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      by_cases h : i = i₀ ∧ j = j₀
      · simp only [gC, ite_eq_left h]
        exact (measurable_splicePath θ).comp
          (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            (measurable_draw_jitterCount.comp measurable_fst))).prodMk measurable_snd)
      · simp only [gC, ite_eq_right h]
        exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_jitterCount.comp measurable_fst))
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
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.mediumStorm from
        measurable_draw_mediumStorm.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.stormLoss from
        measurable_draw_stormLoss.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.channelStorm from
        measurable_draw_channelStorm.comp measurable_fst
  have hstepC : (μ.prod νC).map (fun q => gC q.1 q.2) = μ := by
    have hspl : (νC.prod νC).map (fun xy => splicePath θ xy.1 xy.2) = νC := by
      have hpair_m : AEMeasurable (fun q : Ω × Ω => ((D q.1).part o pC, (D q.2).part o pC)) (P.prod P) :=
        (hCm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
          (hCm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      rw [← map_prod_fst_snd hCm hCm,
        AEMeasurable.map_map_of_aemeasurable (measurable_splicePath θ).aemeasurable hpair_m]
      have hE := hD.jitterCount_law i₀ j₀
      let L : ℝ → ℝ → Measure ℝ := fun s t =>
        GenerativeWorld.pauseLaw (Real.toNNReal (f.jitterRate i₀ j₀ * (t - s))) (Measure.dirac 1)
      have hinc : HasIncrementLaws L (fun t ω => (D ω).jitterCount i₀ j₀ t) P :=
        ⟨hE.zero, hE.increments, hE.law⟩
      exact HasIncrementLaws.map_splicePath hinc hE.rightContinuous hθ
    exact hD.map_replacePart pC gC hgC_m (fun _ _ h => h)
      (fun d v p hp => by
        cases p with
        | jitterCount i j =>
          have hij : ¬ (i = i₀ ∧ j = j₀) := fun ⟨hi, hj⟩ => hp (by rw [hi, hj])
          simp only [gC, Draw.part, ite_eq_right hij]
        | _ => rfl)
      (fun _ x y => splicePath θ x y)
      ((measurable_splicePath θ).comp measurable_snd)
      (fun d v => by simp only [gC, pC, Draw.part, ite_true, and_self])
      (fun _ => hspl)
  -- Step 3: splice `outage i₀ j₀`.
  let gO : Draw H R → (Time → ℝ) → Draw H R := fun d v =>
    { d with outage := fun i j => if i = i₀ ∧ j = j₀ then splicePath θ (d.outage i j) v else d.outage i j }
  have hgO_m : Measurable fun q : Draw H R × (Time → ℝ) => gO q.1 q.2 := by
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
    · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      by_cases h : i = i₀ ∧ j = j₀
      · simp only [gO, ite_eq_left h]
        exact (measurable_splicePath θ).comp
          (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            (measurable_draw_outage.comp measurable_fst))).prodMk measurable_snd)
      · simp only [gO, ite_eq_right h]
        exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_outage.comp measurable_fst))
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
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.mediumStorm from
        measurable_draw_mediumStorm.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.stormLoss from
        measurable_draw_stormLoss.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.channelStorm from
        measurable_draw_channelStorm.comp measurable_fst
  have hstepO : (μ.prod νO).map (fun q => gO q.1 q.2) = μ := by
    have hspl : (νO.prod νO).map (fun xy => splicePath θ xy.1 xy.2) = νO := by
      have hpair_m : AEMeasurable (fun q : Ω × Ω => ((D q.1).part o pO, (D q.2).part o pO)) (P.prod P) :=
        (hOm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
          (hOm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      rw [← map_prod_fst_snd hOm hOm,
        AEMeasurable.map_map_of_aemeasurable (measurable_splicePath θ).aemeasurable hpair_m]
      have hE := hD.outage_law i₀ j₀
      let L : ℝ → ℝ → Measure ℝ := fun s t =>
        GenerativeWorld.pauseLaw (Real.toNNReal (f.outageRate i₀ j₀ * (t - s))) (f.outageLength i₀ j₀)
      have hinc : HasIncrementLaws L (fun t ω => (D ω).outage i₀ j₀ t) P :=
        ⟨hE.zero, hE.increments, hE.law⟩
      exact HasIncrementLaws.map_splicePath hinc hE.rightContinuous hθ
    exact hD.map_replacePart pO gO hgO_m (fun _ _ h => h)
      (fun d v p hp => by
        cases p with
        | outage i j =>
          have hij : ¬ (i = i₀ ∧ j = j₀) := fun ⟨hi, hj⟩ => hp (by rw [hi, hj])
          simp only [gO, Draw.part, ite_eq_right hij]
        | _ => rfl)
      (fun _ x y => splicePath θ x y)
      ((measurable_splicePath θ).comp measurable_snd)
      (fun d v => by simp only [gO, pO, Draw.part, ite_true, and_self])
      (fun _ => hspl)
  -- Step 4: splice `linkPaused i₀ j₀`.
  let gP : Draw H R → (Time → ℝ) → Draw H R := fun d v =>
    { d with linkPaused := fun i j => if i = i₀ ∧ j = j₀ then splicePath θ (d.linkPaused i j) v else d.linkPaused i j }
  have hgP_m : Measurable fun q : Draw H R × (Time → ℝ) => gP q.1 q.2 := by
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
    · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      by_cases h : i = i₀ ∧ j = j₀
      · simp only [gP, ite_eq_left h]
        exact (measurable_splicePath θ).comp
          (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            (measurable_draw_linkPaused.comp measurable_fst))).prodMk measurable_snd)
      · simp only [gP, ite_eq_right h]
        exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_linkPaused.comp measurable_fst))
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
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.mediumStorm from
        measurable_draw_mediumStorm.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.stormLoss from
        measurable_draw_stormLoss.comp measurable_fst
    · exact show Measurable fun q : Draw H R × (Time → ℝ) => q.1.channelStorm from
        measurable_draw_channelStorm.comp measurable_fst
  have hstepP : (μ.prod νP).map (fun q => gP q.1 q.2) = μ := by
    have hspl : (νP.prod νP).map (fun xy => splicePath θ xy.1 xy.2) = νP := by
      have hpair_m : AEMeasurable (fun q : Ω × Ω => ((D q.1).part o pP, (D q.2).part o pP)) (P.prod P) :=
        (hPm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
          (hPm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      rw [← map_prod_fst_snd hPm hPm,
        AEMeasurable.map_map_of_aemeasurable (measurable_splicePath θ).aemeasurable hpair_m]
      have hE := hD.linkPaused_law i₀ j₀
      let L : ℝ → ℝ → Measure ℝ := fun s t =>
        GenerativeWorld.pauseLaw (Real.toNNReal (f.linkPauseRate i₀ j₀ * (t - s)))
          (f.linkPauseLength i₀ j₀)
      have hinc : HasIncrementLaws L (fun t ω => (D ω).linkPaused i₀ j₀ t) P :=
        ⟨hE.zero, hE.increments, hE.law⟩
      exact HasIncrementLaws.map_splicePath hinc hE.rightContinuous hθ
    exact hD.map_replacePart pP gP hgP_m (fun _ _ h => h)
      (fun d v p hp => by
        cases p with
        | linkPaused i j =>
          have hij : ¬ (i = i₀ ∧ j = j₀) := fun ⟨hi, hj⟩ => hp (by rw [hi, hj])
          simp only [gP, Draw.part, ite_eq_right hij]
        | _ => rfl)
      (fun _ x y => splicePath θ x y)
      ((measurable_splicePath θ).comp measurable_snd)
      (fun d v => by simp only [gP, pP, Draw.part, ite_true, and_self])
      (fun _ => hspl)
  -- Compose the four transitions on `μ.prod (((νL.prod νC).prod νO).prod νP)`!
  let fLC : Draw H R → ((ℤ → ℝ) × (Time → ℝ)) → Draw H R := fun d v => gC (gL d v.1) v.2
  have hfLC_m : Measurable fun p : Draw H R × ((ℤ → ℝ) × (Time → ℝ)) => fLC p.1 p.2 :=
    hgC_m.comp ((hgL_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  have hstepLC : (μ.prod (νL.prod νC)).map (fun p => fLC p.1 p.2) = μ :=
    map_step_compose hgL_m hgC_m hstepL hstepC
  let fLCO : Draw H R → (((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) → Draw H R :=
    fun d v => gO (fLC d v.1) v.2
  have hfLCO_m : Measurable fun p : Draw H R × (((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) => fLCO p.1 p.2 :=
    hgO_m.comp ((hfLC_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  have hstepLCO : (μ.prod ((νL.prod νC).prod νO)).map (fun p => fLCO p.1 p.2) = μ :=
    map_step_compose hfLC_m hgO_m hstepLC hstepO
  let fALL : Draw H R → ((((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ)) → Draw H R :=
    fun d v => gP (fLCO d v.1) v.2
  have hfALL_m : Measurable fun p : Draw H R × ((((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ)) =>
      fALL p.1 p.2 :=
    hgP_m.comp ((hfLCO_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  have hstepALL : (μ.prod (((νL.prod νC).prod νO).prod νP)).map (fun p => fALL p.1 p.2) = μ :=
    map_step_compose hfLCO_m hgP_m hstepLCO hstepP
  let tuple4 : Ω → (((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ) := fun ω =>
    ((((D ω).part o pL, (D ω).part o pC), (D ω).part o pO), (D ω).part o pP)
  have ht4_m : AEMeasurable tuple4 P := ((hLm.prodMk hCm).prodMk hOm).prodMk hPm
  have h12_LC : IndepFun (fun ω => (D ω).part o pL) (fun ω => (D ω).part o pC) P :=
    (hD.independent o).indepFun (by simp [pL, pC])
  have h12_LCO : IndepFun (fun ω => ((D ω).part o pL, (D ω).part o pC))
      (fun ω => (D ω).part o pO) P := by
    have hdisj : Disjoint ({pL, pC} : Set (Part H R)) ({pO} : Set (Part H R)) := by
      rw [Set.disjoint_singleton_right]; simp [pL, pC, pO]
    have hi := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      (fun p => (measurable_part o p).comp_aemeasurable hm)
    exact hi.comp
      ((measurable_pi_apply ⟨pL, by simp⟩).prodMk (measurable_pi_apply ⟨pC, by simp⟩))
      (measurable_pi_apply ⟨pO, by simp⟩)
  have h12_LCOP : IndepFun (fun ω => (((D ω).part o pL, (D ω).part o pC), (D ω).part o pO))
      (fun ω => (D ω).part o pP) P := by
    have hdisj : Disjoint ({pL, pC, pO} : Set (Part H R)) ({pP} : Set (Part H R)) := by
      rw [Set.disjoint_singleton_right]; simp [pL, pC, pO, pP]
    have hi := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      (fun p => (measurable_part o p).comp_aemeasurable hm)
    exact hi.comp
      (((measurable_pi_apply ⟨pL, by simp⟩).prodMk (measurable_pi_apply ⟨pC, by simp⟩)).prodMk
        (measurable_pi_apply ⟨pO, by simp⟩))
      (measurable_pi_apply ⟨pP, by simp⟩)
  have ht4_law : P.map tuple4 = ((νL.prod νC).prod νO).prod νP := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map ((hLm.prodMk hCm).prodMk hOm) hPm).mp h12_LCOP,
      (indepFun_iff_map_prod_eq_prod_map_map (hLm.prodMk hCm) hOm).mp h12_LCO,
      (indepFun_iff_map_prod_eq_prod_map_map hLm hCm).mp h12_LC]
  have hpair_all : (P.prod P).map (fun q : Ω × Ω => (D q.1, tuple4 q.2))
      = μ.prod (((νL.prod νC).prod νO).prod νP) := by
    rw [map_prod_fst_snd hm ht4_m, ht4_law]
  have hpair_all_m : AEMeasurable (fun q : Ω × Ω => (D q.1, tuple4 q.2)) (P.prod P) :=
    (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (ht4_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  change _ = μ
  rw [← hstepALL, ← hpair_all,
    AEMeasurable.map_map_of_aemeasurable hfALL_m.aemeasurable hpair_all_m]
  congr 1; funext p
  simp only [Function.comp_apply, fALL, fLCO, fLC, gP, gO, gC, gL, tuple4,
    pL, pC, pO, pP, Draw.part, Draw.spliceLink]
  congr 1
  · funext i j; by_cases hij : i = i₀ ∧ j = j₀
    · rcases hij with ⟨rfl, rfl⟩; simp
    · simp [ite_eq_right hij]
  · funext i j n; by_cases hij : i = i₀ ∧ j = j₀
    · rcases hij with ⟨rfl, rfl⟩; simp
    · simp [ite_eq_right hij]
  · funext i j; by_cases hij : i = i₀ ∧ j = j₀
    · rcases hij with ⟨rfl, rfl⟩; simp
    · simp [ite_eq_right hij]
  · funext i j; by_cases hij : i = i₀ ∧ j = j₀
    · rcases hij with ⟨rfl, rfl⟩; simp
    · simp [ite_eq_right hij]

/-! ## Causal indistinguishability before the splice cutoff -/

/-- **Pathwise causality for a link splice:** splicing link `(i₀, j₀)` from `θ`
onward does not change what any speaker plays for any playback block requested
strictly before `θ + d₁.split i₀ j₀ * f.roundTrip i₀ j₀`. -/
theorem plays_eq_of_spliceLink [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d₁ d₂ : Draw H R} (hd₁ : d₁.Regular f) (hd₂ : d₂.Regular f)
    {i₀ j₀ : H} (hjc₁ : Monotone (d₁.jitterCount i₀ j₀))
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (θ : Time) {r : Fin R} {b k : ℕ}
    (hb : ((drawWorld m f hex d₁ hd₁).speaker r).asked b < θ + d₁.split i₀ j₀ * f.roundTrip i₀ j₀)
    (hk : k ∈ ((drawWorld m f hex d₁ hd₁).speaker r).block b) :
    σ.plays (drawWorld m f hex (d₁.spliceLink i₀ j₀ θ d₂) (hd₁.spliceLink hd₂ i₀ j₀ θ)) lookahead r k
      = σ.plays (drawWorld m f hex d₁ hd₁) lookahead r k := by
  set d' := d₁.spliceLink i₀ j₀ θ d₂
  set hd' := hd₁.spliceLink hd₂ i₀ j₀ θ
  set T : Time := θ + d₁.split i₀ j₀ * f.roundTrip i₀ j₀
  have hT_def : T = θ + d₁.split i₀ j₀ * f.roundTrip i₀ j₀ := rfl
  have hnet : World.NetworkSameBefore T (drawWorld m f hex d₁ hd₁) (drawWorld m f hex d' hd') := by
    intro i j s q
    by_cases hij : i = i₀ ∧ j = j₀
    · rcases hij with ⟨rfl, rfl⟩
      have hleaves : d'.leaves i s = d₁.leaves i s := rfl
      by_cases hu : d₁.leaves i s ≤ θ
      · have hrel_eq : d'.released i j s = d₁.released i j s := by
          unfold Draw.released
          rw [hleaves]
          congr 1
          simp only [d', Draw.spliceLink, ite_true, and_self]
          exact backlog_splicePath_of_le hu
        by_cases hrel : d₁.released i j s < θ
        · left
          have hout_eq : backlog (d'.outage i j) (d'.released i j s)
              = backlog (d₁.outage i j) (d₁.released i j s) := by
            rw [hrel_eq]
            simp only [d', Draw.spliceLink, ite_true, and_self]
            exact backlog_splicePath_of_le hrel.le
          have hlost : d'.lost f i j s q ↔ d₁.lost f i j s q := by
            unfold Draw.lost Draw.channelTime; rw [hout_eq, hleaves]; rfl
          have hjit : d'.jitter i j (d'.released i j s) = d₁.jitter i j (d₁.released i j s) := by
            unfold Draw.jitter redrawn
            rw [hrel_eq]
            have hcnt : d'.jitterCount i j (d₁.released i j s)
                = d₁.jitterCount i j (d₁.released i j s) := by
              simp only [d', Draw.spliceLink, ite_true, and_self]
              exact splicePath_of_lt _ _ hrel
            have hle_fl : ⌊d₁.jitterCount i j (d₁.released i j s)⌋ ≤ ⌊d₁.jitterCount i j θ⌋ :=
              Int.floor_mono (hjc₁ hrel.le)
            rw [hcnt]
            simp only [d', Draw.spliceLink, ite_true, and_self, ite_eq_left hle_fl]
          have hreach : d'.reaches f i j s q = d₁.reaches f i j s q := by
            unfold Draw.reaches Draw.arrivesAtRx Draw.channelTime
            dsimp only; rw [hjit, hrel_eq, hleaves]; rfl
          have hobs : d'.observed f i j s q = d₁.observed f i j s q := by
            unfold Draw.observed; rw [hreach]; rfl
          refine ⟨?_, fun _ _ => hreach.symm⟩
          change d₁.delivery f i j s q = d'.delivery f i j s q
          classical
          unfold Draw.delivery
          by_cases hl : d₁.lost f i j s q
          · rw [ite_eq_left hl, ite_eq_left (hlost.mpr hl)]
          · rw [ite_eq_right hl, ite_eq_right (mt hlost.mp hl), hobs]
        · right
          have hrel_ge : θ ≤ d₁.released i j s := not_lt.mp hrel
          have hT1 : T ≤ d₁.observed f i j s q := by
            have h1 := hd₁.reaches_le_observed i j s q
            have hrx : 0 ≤ d₁.rxJitter j (d₁.arrivesAtRx f i j s q) := hd₁.rxJitter_nonneg j _
            have h2 : 0 ≤ d₁.jitter i j (d₁.released i j s) := hd₁.jitter_nonneg i j _
            have hsb : 0 ≤ f.stormCoupling i j * backlog (d₁.mediumStorm i) (d₁.leaves i s) :=
              mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
            have hchb : 0 ≤ f.channelCoupling i j
                * backlog d₁.channelStorm (d₁.channelTime f i s) :=
              mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
            have hjs : 0 ≤ (1 + (if 0 < backlog (d₁.mediumStorm i) (d₁.leaves i s)
                    then f.stormJitterFactor i j else 0)
                  + (if 0 < backlog d₁.channelStorm (d₁.channelTime f i s)
                    then f.channelJitterFactor i j else 0))
                * d₁.jitter i j (d₁.released i j s) := by
              refine mul_nonneg ?_ h2
              have hsf : 0 ≤ if 0 < backlog (d₁.mediumStorm i) (d₁.leaves i s)
                  then f.stormJitterFactor i j else 0 := by
                split_ifs
                · exact f.stormJitterFactor_nonneg i j
                · exact le_rfl
              have hcf : 0 ≤ if 0 < backlog d₁.channelStorm (d₁.channelTime f i s)
                  then f.channelJitterFactor i j else 0 := by
                split_ifs
                · exact f.channelJitterFactor_nonneg i j
                · exact le_rfl
              linarith
            have htx : 0 ≤ d₁.txJitter i (d₁.leaves i s) := hd₁.txJitter_nonneg i _
            have hpkt := hd₁.pktJitter_nonneg i j q
            unfold Draw.reaches Draw.arrivesAtRx at h1 hrx
            dsimp only at h1 hrx
            linarith
          have hT2 : T ≤ d'.observed f i j s q := by
            have h1 := hd'.reaches_le_observed i j s q
            have hrx : 0 ≤ d'.rxJitter j (d'.arrivesAtRx f i j s q) := hd'.rxJitter_nonneg j _
            have h2 : 0 ≤ d'.jitter i j (d'.released i j s) := hd'.jitter_nonneg i j _
            have hsb : 0 ≤ f.stormCoupling i j * backlog (d'.mediumStorm i) (d'.leaves i s) :=
              mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
            have hchb : 0 ≤ f.channelCoupling i j
                * backlog d'.channelStorm (d'.channelTime f i s) :=
              mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
            have hjs : 0 ≤ (1 + (if 0 < backlog (d'.mediumStorm i) (d'.leaves i s)
                    then f.stormJitterFactor i j else 0)
                  + (if 0 < backlog d'.channelStorm (d'.channelTime f i s)
                    then f.channelJitterFactor i j else 0))
                * d'.jitter i j (d'.released i j s) := by
              refine mul_nonneg ?_ h2
              have hsf : 0 ≤ if 0 < backlog (d'.mediumStorm i) (d'.leaves i s)
                  then f.stormJitterFactor i j else 0 := by
                split_ifs
                · exact f.stormJitterFactor_nonneg i j
                · exact le_rfl
              have hcf : 0 ≤ if 0 < backlog d'.channelStorm (d'.channelTime f i s)
                  then f.channelJitterFactor i j else 0 := by
                split_ifs
                · exact f.channelJitterFactor_nonneg i j
                · exact le_rfl
              linarith
            have htx : 0 ≤ d'.txJitter i (d'.leaves i s) := hd'.txJitter_nonneg i _
            have hpkt := hd'.pktJitter_nonneg i j q
            have hsp : d'.split i j = d₁.split i j := rfl
            unfold Draw.reaches Draw.arrivesAtRx at h1 hrx
            dsimp only at h1 hrx
            rw [hrel_eq] at h1 h2 hjs hrx
            rw [hsp] at h1 hrx
            linarith
          refine ⟨fun a₁ ha₁ => ?_, fun a₂ ha₂ => ?_⟩
          · classical
            change d₁.delivery f i j s q = some a₁ at ha₁
            unfold Draw.delivery at ha₁
            split_ifs at ha₁
            exact (Option.some.inj ha₁) ▸ hT1
          · classical
            change d'.delivery f i j s q = some a₂ at ha₂
            unfold Draw.delivery at ha₂
            split_ifs at ha₂
            exact (Option.some.inj ha₂) ▸ hT2
      · right
        have hu_gt : θ < d₁.leaves i s := not_le.mp hu
        have hT1 : T ≤ d₁.observed f i j s q := by
          have h1 := hd₁.reaches_le_observed i j s q
          have hrx : 0 ≤ d₁.rxJitter j (d₁.arrivesAtRx f i j s q) := hd₁.rxJitter_nonneg j _
          have h2 : 0 ≤ d₁.jitter i j (d₁.released i j s) := hd₁.jitter_nonneg i j _
          have hsb : 0 ≤ f.stormCoupling i j * backlog (d₁.mediumStorm i) (d₁.leaves i s) :=
            mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
          have hchb : 0 ≤ f.channelCoupling i j
              * backlog d₁.channelStorm (d₁.channelTime f i s) :=
            mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
          have hjs : 0 ≤ (1 + (if 0 < backlog (d₁.mediumStorm i) (d₁.leaves i s)
                  then f.stormJitterFactor i j else 0)
                + (if 0 < backlog d₁.channelStorm (d₁.channelTime f i s)
                  then f.channelJitterFactor i j else 0))
              * d₁.jitter i j (d₁.released i j s) := by
            refine mul_nonneg ?_ h2
            have hsf : 0 ≤ if 0 < backlog (d₁.mediumStorm i) (d₁.leaves i s)
                then f.stormJitterFactor i j else 0 := by
              split_ifs
              · exact f.stormJitterFactor_nonneg i j
              · exact le_rfl
            have hcf : 0 ≤ if 0 < backlog d₁.channelStorm (d₁.channelTime f i s)
                then f.channelJitterFactor i j else 0 := by
              split_ifs
              · exact f.channelJitterFactor_nonneg i j
              · exact le_rfl
            linarith
          have htx : 0 ≤ d₁.txJitter i (d₁.leaves i s) := hd₁.txJitter_nonneg i _
          have hpkt := hd₁.pktJitter_nonneg i j q
          have h3 := hd₁.linkBacklog_nonneg i j (d₁.leaves i s)
          have hrel_ge : θ ≤ d₁.released i j s := by unfold Draw.released; linarith
          unfold Draw.reaches Draw.arrivesAtRx at h1 hrx
          dsimp only at h1 hrx
          linarith
        have hT2 : T ≤ d'.observed f i j s q := by
          have h1 := hd'.reaches_le_observed i j s q
          have hrx : 0 ≤ d'.rxJitter j (d'.arrivesAtRx f i j s q) := hd'.rxJitter_nonneg j _
          have h2 : 0 ≤ d'.jitter i j (d'.released i j s) := hd'.jitter_nonneg i j _
          have hsb : 0 ≤ f.stormCoupling i j * backlog (d'.mediumStorm i) (d'.leaves i s) :=
            mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
          have hchb : 0 ≤ f.channelCoupling i j
              * backlog d'.channelStorm (d'.channelTime f i s) :=
            mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
          have hjs : 0 ≤ (1 + (if 0 < backlog (d'.mediumStorm i) (d'.leaves i s)
                  then f.stormJitterFactor i j else 0)
                + (if 0 < backlog d'.channelStorm (d'.channelTime f i s)
                  then f.channelJitterFactor i j else 0))
              * d'.jitter i j (d'.released i j s) := by
            refine mul_nonneg ?_ h2
            have hsf : 0 ≤ if 0 < backlog (d'.mediumStorm i) (d'.leaves i s)
                then f.stormJitterFactor i j else 0 := by
              split_ifs
              · exact f.stormJitterFactor_nonneg i j
              · exact le_rfl
            have hcf : 0 ≤ if 0 < backlog d'.channelStorm (d'.channelTime f i s)
                then f.channelJitterFactor i j else 0 := by
              split_ifs
              · exact f.channelJitterFactor_nonneg i j
              · exact le_rfl
            linarith
          have htx : 0 ≤ d'.txJitter i (d'.leaves i s) := hd'.txJitter_nonneg i _
          have hpkt := hd'.pktJitter_nonneg i j q
          have h3 := hd'.linkBacklog_nonneg i j (d'.leaves i s)
          have hsp : d'.split i j = d₁.split i j := rfl
          unfold Draw.reaches Draw.arrivesAtRx at h1 hrx
          dsimp only at h1 hrx
          have hrel_ge : θ ≤ d'.released i j s := by
            unfold Draw.released; rw [hleaves] at h3 ⊢; linarith
          rw [hsp] at h1 hrx
          linarith
        refine ⟨fun a₁ ha₁ => ?_, fun a₂ ha₂ => ?_⟩
        · classical
          change d₁.delivery f i j s q = some a₁ at ha₁
          unfold Draw.delivery at ha₁
          split_ifs at ha₁
          exact (Option.some.inj ha₁) ▸ hT1
        · classical
          change d'.delivery f i j s q = some a₂ at ha₂
          unfold Draw.delivery at ha₂
          split_ifs at ha₂
          exact (Option.some.inj ha₂) ▸ hT2
    · left
      have hleaves : d'.leaves i s = d₁.leaves i s := rfl
      have hrel : d'.released i j s = d₁.released i j s := by
        unfold Draw.released; simp only [d', Draw.spliceLink, Draw.leaves, ite_eq_right hij]
      have hlost : d'.lost f i j s q ↔ d₁.lost f i j s q := by
        unfold Draw.lost Draw.channelTime
        rw [hrel, hleaves]; simp only [d', Draw.spliceLink, ite_eq_right hij]
      have hjit : d'.jitter i j (d'.released i j s) = d₁.jitter i j (d₁.released i j s) := by
        unfold Draw.jitter redrawn; rw [hrel]; simp only [d', Draw.spliceLink, ite_eq_right hij]
      have hreach : d'.reaches f i j s q = d₁.reaches f i j s q := by
        unfold Draw.reaches Draw.arrivesAtRx Draw.channelTime
        dsimp only; rw [hjit, hrel, hleaves]; rfl
      have hobs : d'.observed f i j s q = d₁.observed f i j s q := by
        unfold Draw.observed; rw [hreach]; rfl
      refine ⟨?_, fun _ _ => hreach.symm⟩
      change d₁.delivery f i j s q = d'.delivery f i j s q
      classical
      unfold Draw.delivery
      by_cases hl : d₁.lost f i j s q
      · rw [ite_eq_left hl, ite_eq_left (hlost.mpr hl)]
      · rw [ite_eq_right hl, ite_eq_right (mt hlost.mp hl), hobs]
  exact σ.plays_eq_of_agreesBefore
    (w₁ := drawWorld m f hex d₁ hd₁) (w₂ := drawWorld m f hex d' hd')
    rfl rfl rfl (World.SourceHandedSameBefore.of_eq rfl) rfl rfl hnet lookahead hb hk

/-- **Pathwise causality for a host pause splice:** splicing host `h₀`'s scheduling
pauses from `θ` onward does not change what any speaker plays for any playback
block requested strictly before `θ` — even when a speaker shares `h₀`. -/
theorem plays_eq_of_spliceHost [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d₁ d₂ : Draw H R} (hd₁ : d₁.Regular f) (hd₂ : d₂.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (h₀ : H) (θ : Time) {r : Fin R} {b k : ℕ}
    (hb : ((drawWorld m f hex d₁ hd₁).speaker r).asked b < θ)
    (hk : k ∈ ((drawWorld m f hex d₁ hd₁).speaker r).block b) :
    σ.plays (drawWorld m f hex (d₁.spliceHost h₀ θ d₂) (hd₁.spliceHost hd₂ h₀ θ)) lookahead r k
      = σ.plays (drawWorld m f hex d₁ hd₁) lookahead r k := by
  set d' := d₁.spliceHost h₀ θ d₂
  set hd' := hd₁.spliceHost hd₂ h₀ θ
  have hbk_le : ∀ h t, t ≤ θ → backlog (d'.hostPaused h) t = backlog (d₁.hostPaused h) t :=
    fun h t ht => by
      by_cases hh : h = h₀
      · subst hh
        simp only [d', Draw.spliceHost, ite_true]
        exact backlog_splicePath_of_le ht
      · simp only [d', Draw.spliceHost, ite_eq_right hh]
  have hsrc : World.SourceHandedSameBefore θ (drawWorld m f hex d₁ hd₁) (drawWorld m f hex d' hd') :=
    { capture := rfl
      first := rfl
      reported := fun b' => by
        set t₀ := fifoMax (fun b'' => d₁.captureAt f ((b'' + 1) * m.devBlockSize none - 1)
          + d₁.deviceJitter none b'') b'
        by_cases ht : t₀ ≤ θ
        · left
          change d₁.reading f m.sender (d₁.captureAt f (b' * m.devBlockSize none))
              + d₁.totalReportError none b' (d₁.captureAt f (b' * m.devBlockSize none))
              + f.pauseReportBias none * backlog (d₁.hostPaused m.sender) t₀
            = d'.reading f m.sender (d'.captureAt f (b' * m.devBlockSize none))
              + d'.totalReportError none b' (d'.captureAt f (b' * m.devBlockSize none))
              + f.pauseReportBias none * backlog (d'.hostPaused m.sender) t₀
          rw [hbk_le m.sender t₀ ht]
          rfl
        · right
          have hgt : θ ≤ t₀ := (not_le.mp ht).le
          exact ⟨hgt.trans (GenerativeWorld.le_handledAt (hd₁.hostPaused_tame _)
              (hd₁.hostPaused_monotone _) t₀),
            hgt.trans (GenerativeWorld.le_handledAt (hd'.hostPaused_tame _)
              (hd'.hostPaused_monotone _) t₀)⟩
      handed := fun b' => by
        set t₀ := fifoMax (fun b'' => d₁.captureAt f ((b'' + 1) * m.devBlockSize none - 1)
          + d₁.deviceJitter none b'') b'
        by_cases ht : t₀ ≤ θ
        · left
          change handledAt (d₁.hostPaused m.sender) t₀ = handledAt (d'.hostPaused m.sender) t₀
          unfold handledAt
          rw [hbk_le m.sender t₀ ht]
        · right
          have hgt : θ ≤ t₀ := (not_le.mp ht).le
          exact ⟨hgt.trans (GenerativeWorld.le_handledAt (hd₁.hostPaused_tame _)
              (hd₁.hostPaused_monotone _) t₀),
            hgt.trans (GenerativeWorld.le_handledAt (hd'.hostPaused_tame _)
              (hd'.hostPaused_monotone _) t₀)⟩
      kept := fun b' => by
        set t₀ := fifoMax (fun b'' => d₁.captureAt f ((b'' + 1) * m.devBlockSize none - 1)
          + d₁.deviceJitter none b'') b'
        by_cases ht : t₀ ≤ θ
        · left
          have hh : (drawWorld m f hex d₁ hd₁).source.handed b'
              = (drawWorld m f hex d' hd').source.handed b' := by
            change handledAt (d₁.hostPaused m.sender) t₀ = handledAt (d'.hostPaused m.sender) t₀
            unfold handledAt
            rw [hbk_le m.sender t₀ ht]
          rw [Bool.eq_iff_iff, (drawWorld_builds m f hex d₁ hd₁).capture_kept b',
            (drawWorld_builds m f hex d' hd').capture_kept b', hh]
          exact Iff.rfl
        · right
          have hgt : θ ≤ t₀ := (not_le.mp ht).le
          exact ⟨hgt.trans (GenerativeWorld.le_handledAt (hd₁.hostPaused_tame _)
              (hd₁.hostPaused_monotone _) t₀),
            hgt.trans (GenerativeWorld.le_handledAt (hd'.hostPaused_tame _)
              (hd'.hostPaused_monotone _) t₀)⟩ }
  have hspk : World.SpeakerAskedSameBefore θ (drawWorld m f hex d₁ hd₁) (drawWorld m f hex d' hd') :=
    { out := fun _ => rfl
      first := fun _ => rfl
      reported := fun r' b' => by
        set t₀ := fifoMax (fun b'' => d₁.requestAt f r' b''
          + d₁.deviceJitter (some (m.device r')) b'') b'
        by_cases ht : t₀ ≤ θ
        · left
          change d₁.reading f (m.host r')
                (d₁.outAt f r' (b' * m.devBlockSize (some (m.device r'))))
              + d₁.totalReportError (some (m.device r')) b'
                  (d₁.outAt f r' (b' * m.devBlockSize (some (m.device r'))))
              + f.pauseReportBias (some (m.device r')) * backlog (d₁.hostPaused (m.host r')) t₀
            = d'.reading f (m.host r')
                (d'.outAt f r' (b' * m.devBlockSize (some (m.device r'))))
              + d'.totalReportError (some (m.device r')) b'
                  (d'.outAt f r' (b' * m.devBlockSize (some (m.device r'))))
              + f.pauseReportBias (some (m.device r')) * backlog (d'.hostPaused (m.host r')) t₀
          rw [hbk_le (m.host r') t₀ ht]
          rfl
        · right
          have hgt : θ ≤ t₀ := (not_le.mp ht).le
          exact ⟨hgt.trans (GenerativeWorld.le_handledAt (hd₁.hostPaused_tame _)
              (hd₁.hostPaused_monotone _) t₀),
            hgt.trans (GenerativeWorld.le_handledAt (hd'.hostPaused_tame _)
              (hd'.hostPaused_monotone _) t₀)⟩
      asked := fun r' b' => by
        set t₀ := fifoMax (fun b'' => d₁.requestAt f r' b''
          + d₁.deviceJitter (some (m.device r')) b'') b'
        by_cases ht : t₀ ≤ θ
        · left
          change handledAt (d₁.hostPaused (m.host r')) t₀
            = handledAt (d'.hostPaused (m.host r')) t₀
          unfold handledAt
          rw [hbk_le (m.host r') t₀ ht]
        · right
          have hgt : θ ≤ t₀ := (not_le.mp ht).le
          exact ⟨hgt.trans (GenerativeWorld.le_handledAt (hd₁.hostPaused_tame _)
              (hd₁.hostPaused_monotone _) t₀),
            hgt.trans (GenerativeWorld.le_handledAt (hd'.hostPaused_tame _)
              (hd'.hostPaused_monotone _) t₀)⟩ }
  have hnet : World.NetworkSameBefore θ (drawWorld m f hex d₁ hd₁) (drawWorld m f hex d' hd') := by
    intro i j s q
    by_cases hs : s ≤ θ
    · have hleaves : d'.leaves i s = d₁.leaves i s := by
        unfold Draw.leaves; rw [hbk_le i s hs]
      have hrel : d'.released i j s = d₁.released i j s := by
        unfold Draw.released; rw [hleaves]; rfl
      have hlost : d'.lost f i j s q ↔ d₁.lost f i j s q := by
        unfold Draw.lost Draw.channelTime; rw [hrel, hleaves]; rfl
      have hreach : d'.reaches f i j s q = d₁.reaches f i j s q := by
        unfold Draw.reaches Draw.arrivesAtRx Draw.channelTime Draw.jitter
        rw [hrel, hleaves]; rfl
      by_cases hr : d₁.reaches f i j s q ≤ θ
      · left
        have hobs : d'.observed f i j s q = d₁.observed f i j s q := by
          unfold Draw.observed; rw [hreach, hbk_le j _ hr]
        refine ⟨?_, fun _ _ => hreach.symm⟩
        change d₁.delivery f i j s q = d'.delivery f i j s q
        classical
        unfold Draw.delivery
        by_cases hl : d₁.lost f i j s q
        · rw [ite_eq_left hl, ite_eq_left (hlost.mpr hl)]
        · rw [ite_eq_right hl, ite_eq_right (mt hlost.mp hl), hobs]
      · right
        have hr_gt : θ ≤ d₁.reaches f i j s q := (not_le.mp hr).le
        have hT1 : θ ≤ d₁.observed f i j s q := hr_gt.trans (hd₁.reaches_le_observed i j s q)
        have hT2 : θ ≤ d'.observed f i j s q := by
          rw [← hreach] at hr_gt; exact hr_gt.trans (hd'.reaches_le_observed i j s q)
        refine ⟨fun a₁ ha₁ => ?_, fun a₂ ha₂ => ?_⟩
        · classical
          change d₁.delivery f i j s q = some a₁ at ha₁
          unfold Draw.delivery at ha₁
          split_ifs at ha₁
          exact (Option.some.inj ha₁) ▸ hT1
        · classical
          change d'.delivery f i j s q = some a₂ at ha₂
          unfold Draw.delivery at ha₂
          split_ifs at ha₂
          exact (Option.some.inj ha₂) ▸ hT2
    · right
      have hs_gt : θ ≤ s := (not_le.mp hs).le
      have hT1 : θ ≤ d₁.observed f i j s q :=
        hs_gt.trans ((hd₁.lt_reaches i j s q).le.trans (hd₁.reaches_le_observed i j s q))
      have hT2 : θ ≤ d'.observed f i j s q :=
        hs_gt.trans ((hd'.lt_reaches i j s q).le.trans (hd'.reaches_le_observed i j s q))
      refine ⟨fun a₁ ha₁ => ?_, fun a₂ ha₂ => ?_⟩
      · classical
        change d₁.delivery f i j s q = some a₁ at ha₁
        unfold Draw.delivery at ha₁
        split_ifs at ha₁
        exact (Option.some.inj ha₁) ▸ hT1
      · classical
        change d'.delivery f i j s q = some a₂ at ha₂
        unfold Draw.delivery at ha₂
        split_ifs at ha₂
        exact (Option.some.inj ha₂) ▸ hT2
  exact σ.plays_eq_of_agreesBefore_asked
    (w₁ := drawWorld m f hex d₁ hd₁) (w₂ := drawWorld m f hex d' hd')
    rfl rfl rfl hsrc hspk rfl hnet lookahead hb hk

/-! ## Simultaneous link and host splice -/

/-- Splices link `(i₀, j₀)` at `θ_L` and host `h₀`'s scheduling pauses at `θ_H`
simultaneously using the same independent draw `d₂`. -/
def Draw.spliceLinkAndHost [DecidableEq H] (d₁ : Draw H R) (i₀ j₀ h₀ : H)
    (θ_L θ_H : Time) (d₂ : Draw H R) : Draw H R :=
  (d₁.spliceLink i₀ j₀ θ_L d₂).spliceHost h₀ θ_H d₂

theorem Draw.Regular.spliceLinkAndHost [DecidableEq H] {m : Told H R} {f : Member m}
    {d₁ d₂ : Draw H R} (hd₁ : d₁.Regular f) (hd₂ : d₂.Regular f)
    (i₀ j₀ h₀ : H) (θ_L θ_H : Time) :
    (d₁.spliceLinkAndHost i₀ j₀ h₀ θ_L θ_H d₂).Regular f :=
  (hd₁.spliceLink hd₂ i₀ j₀ θ_L).spliceHost hd₂ h₀ θ_H

theorem Draw.Shaped.spliceLinkAndHost [DecidableEq H] {m : Told H R} {f : Member m}
    {d₁ d₂ : Draw H R} (hs₁ : d₁.Shaped f) (hs₂ : d₂.Shaped f)
    (i₀ j₀ h₀ : H) {θ_L θ_H : Time} (hθL : 0 ≤ θ_L) (hθH : 0 ≤ θ_H) :
    (d₁.spliceLinkAndHost i₀ j₀ h₀ θ_L θ_H d₂).Shaped f :=
  (hs₁.spliceLink hs₂ i₀ j₀ hθL).spliceHost hs₂ h₀ hθH

theorem measurable_spliceLinkAndHost [DecidableEq H] (i₀ j₀ h₀ : H) (θ_L θ_H : Time) :
    Measurable fun p : Draw H R × Draw H R => p.1.spliceLinkAndHost i₀ j₀ h₀ θ_L θ_H p.2 :=
  (measurable_spliceHost h₀ θ_H).comp
    ((measurable_spliceLink i₀ j₀ θ_L).prodMk measurable_snd)

/-- **Law preservation of simultaneous link + host splicing:** because link
`(i₀, j₀)`'s four processes and host `h₀`'s scheduling pauses are independent
parts of `d₂`, splicing both from independent `(d₁, d₂)` preserves `Prior`. -/
theorem Prior.map_spliceLinkAndHost [DecidableEq H] [Countable H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (i₀ j₀ h₀ : H) {θ_L θ_H : Time} (hθL : 0 ≤ θ_L) (hθH : 0 ≤ θ_H) :
    (P.prod P).map (fun p : Ω × Ω => (D p.1).spliceLinkAndHost i₀ j₀ h₀ θ_L θ_H (D p.2))
      = P.map D := by
  have _ := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  set μ := P.map D
  have _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm).mpr hD.prob
  let pL : Part H R := .jitterLevel i₀ j₀
  let pC : Part H R := .jitterCount i₀ j₀
  let pO : Part H R := .outage i₀ j₀
  let pP : Part H R := .linkPaused i₀ j₀
  let pH : Part H R := .hostPaused h₀
  let tuple4 : Draw H R → (((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ) := fun d =>
    (((d.jitterLevel i₀ j₀, d.jitterCount i₀ j₀), d.outage i₀ j₀), d.linkPaused i₀ j₀)
  have ht4_m : Measurable tuple4 :=
    ((((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp measurable_draw_jitterLevel)).prodMk
      ((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp measurable_draw_jitterCount))).prodMk
      ((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp measurable_draw_outage))).prodMk
      ((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp measurable_draw_linkPaused))
  have hH_m : Measurable fun d : Draw H R => d.hostPaused h₀ :=
    (measurable_pi_apply h₀).comp measurable_draw_hostPaused
  have hdisj : Disjoint ({pL, pC, pO, pP} : Set (Part H R)) ({pH} : Set (Part H R)) := by
    rw [Set.disjoint_singleton_right]; simp [pL, pC, pO, pP, pH]
  have hind : IndepFun (fun ω => tuple4 (D ω)) (fun ω => (D ω).hostPaused h₀) P := by
    have hi := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
      (fun p => (measurable_part o p).comp_aemeasurable hm)
    exact hi.comp
      ((((measurable_pi_apply ⟨pL, by simp⟩).prodMk (measurable_pi_apply ⟨pC, by simp⟩)).prodMk
        (measurable_pi_apply ⟨pO, by simp⟩)).prodMk (measurable_pi_apply ⟨pP, by simp⟩))
      (measurable_pi_apply ⟨pH, by simp⟩)
  let splL : Draw H R → (((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ) → Draw H R :=
    fun d v =>
      { d with
        jitterCount := fun i j => if i = i₀ ∧ j = j₀ then splicePath θ_L (d.jitterCount i j) v.1.1.2 else d.jitterCount i j
        jitterLevel := fun i j n =>
          if i = i₀ ∧ j = j₀ then
            if n ≤ ⌊d.jitterCount i₀ j₀ θ_L⌋ then d.jitterLevel i j n
            else v.1.1.1 (n - ⌊d.jitterCount i₀ j₀ θ_L⌋)
          else d.jitterLevel i j n
        linkPaused := fun i j => if i = i₀ ∧ j = j₀ then splicePath θ_L (d.linkPaused i j) v.2 else d.linkPaused i j
        outage := fun i j => if i = i₀ ∧ j = j₀ then splicePath θ_L (d.outage i j) v.1.2 else d.outage i j }
  let splH : Draw H R → (Time → ℝ) → Draw H R := fun d v =>
    { d with hostPaused := fun h => if h = h₀ then splicePath θ_H (d.hostPaused h) v else d.hostPaused h }
  have hsplL_eq : ∀ d₁ d₂ : Draw H R, splL d₁ (tuple4 d₂) = d₁.spliceLink i₀ j₀ θ_L d₂ := by
    intro d₁ d₂
    simp only [splL, tuple4, Draw.spliceLink]
    congr 1
    · funext i j; by_cases h : i = i₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [ite_eq_right h]
    · funext i j n; by_cases h : i = i₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [ite_eq_right h]
    · funext i j; by_cases h : i = i₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [ite_eq_right h]
    · funext i j; by_cases h : i = i₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [ite_eq_right h]
  have hsplH_eq : ∀ d₁ d₂ : Draw H R, splH d₁ (d₂.hostPaused h₀) = d₁.spliceHost h₀ θ_H d₂ := by
    intro d₁ d₂
    simp only [splH, Draw.spliceHost]
    congr 1
    funext h; by_cases hh : h = h₀
    · subst hh; simp
    · simp [ite_eq_right hh]
  have hsplL_m : Measurable fun q : Draw H R × ((((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ)) =>
      splL q.1 q.2 := by
    apply measurable_draw
    · exact show Measurable fun q : Draw H R × _ => q.1.split from measurable_draw_split.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.offset from measurable_draw_offset.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.logRate from measurable_draw_logRate.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.wander from measurable_draw_wander.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.deviceLogRate from measurable_draw_deviceLogRate.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.deviceWander from measurable_draw_deviceWander.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.reportError from measurable_draw_reportError.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.deviceJitter from measurable_draw_deviceJitter.comp measurable_fst
    · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      by_cases h : i = i₀ ∧ j = j₀
      · simp only [splL, ite_eq_left h]
        exact (measurable_splicePath θ_L).comp
          (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            (measurable_draw_jitterCount.comp measurable_fst))).prodMk
            (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))))
      · simp only [splL, ite_eq_right h]
        exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_jitterCount.comp measurable_fst))
    · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
        measurable_pi_iff.mpr fun n => ?_
      by_cases h : i = i₀ ∧ j = j₀
      · simp only [splL, ite_eq_left h]
        have hK : Measurable fun q : Draw H R × ((((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ)) =>
            ⌊q.1.jitterCount i₀ j₀ θ_L⌋ :=
          Int.measurable_floor.comp ((measurable_pi_apply θ_L).comp
            ((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp
              (measurable_draw_jitterCount.comp measurable_fst))))
        have hL1 : Measurable fun q : Draw H R × ((((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ)) =>
            q.1.jitterLevel i j n :=
          (measurable_pi_apply n).comp ((measurable_pi_apply j).comp
            ((measurable_pi_apply i).comp (measurable_draw_jitterLevel.comp measurable_fst)))
        have hL2 : Measurable fun q : Draw H R × ((((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ)) =>
            q.2.1.1.1 (n - ⌊q.1.jitterCount i₀ j₀ θ_L⌋) := by
          have heval : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 (n - q.2) :=
            measurable_from_prod_countable_left fun k => measurable_pi_apply (n - k)
          exact heval.comp ((measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk hK)
        exact Measurable.ite (measurableSet_le measurable_const hK) hL1 hL2
      · simp only [splL, ite_eq_right h]
        exact (measurable_pi_apply n).comp ((measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp (measurable_draw_jitterLevel.comp measurable_fst)))
    · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      by_cases h : i = i₀ ∧ j = j₀
      · simp only [splL, ite_eq_left h]
        exact (measurable_splicePath θ_L).comp
          (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            (measurable_draw_linkPaused.comp measurable_fst))).prodMk
            (measurable_snd.comp measurable_snd))
      · simp only [splL, ite_eq_right h]
        exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_linkPaused.comp measurable_fst))
    · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      by_cases h : i = i₀ ∧ j = j₀
      · simp only [splL, ite_eq_left h]
        exact (measurable_splicePath θ_L).comp
          (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            (measurable_draw_outage.comp measurable_fst))).prodMk
            (measurable_snd.comp (measurable_fst.comp measurable_snd)))
      · simp only [splL, ite_eq_right h]
        exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_draw_outage.comp measurable_fst))
    · exact show Measurable fun q : Draw H R × _ => q.1.dropped from measurable_draw_dropped.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.hostPaused from measurable_draw_hostPaused.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.reportQuant from measurable_draw_reportQuant.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.reportOutlier from measurable_draw_reportOutlier.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.txJitterCount from measurable_draw_txJitterCount.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.txJitterLevel from measurable_draw_txJitterLevel.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.rxJitterCount from measurable_draw_rxJitterCount.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.rxJitterLevel from measurable_draw_rxJitterLevel.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.pktJitter from measurable_draw_pktJitter.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.mediumStorm from
        measurable_draw_mediumStorm.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.stormLoss from
        measurable_draw_stormLoss.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.channelStorm from
        measurable_draw_channelStorm.comp measurable_fst
  have hsplH_m : Measurable fun q : Draw H R × (Time → ℝ) => splH q.1 q.2 := by
    apply measurable_draw
    · exact show Measurable fun q : Draw H R × _ => q.1.split from measurable_draw_split.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.offset from measurable_draw_offset.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.logRate from measurable_draw_logRate.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.wander from measurable_draw_wander.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.deviceLogRate from measurable_draw_deviceLogRate.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.deviceWander from measurable_draw_deviceWander.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.reportError from measurable_draw_reportError.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.deviceJitter from measurable_draw_deviceJitter.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.jitterCount from measurable_draw_jitterCount.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.jitterLevel from measurable_draw_jitterLevel.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.linkPaused from measurable_draw_linkPaused.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.outage from measurable_draw_outage.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.dropped from measurable_draw_dropped.comp measurable_fst
    · refine measurable_pi_iff.mpr fun h => ?_
      by_cases hh : h = h₀
      · simp only [splH, ite_eq_left hh]
        exact (measurable_splicePath θ_H).comp
          (((measurable_pi_apply h).comp (measurable_draw_hostPaused.comp measurable_fst)).prodMk measurable_snd)
      · simp only [splH, ite_eq_right hh]
        exact (measurable_pi_apply h).comp (measurable_draw_hostPaused.comp measurable_fst)
    · exact show Measurable fun q : Draw H R × _ => q.1.reportQuant from measurable_draw_reportQuant.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.reportOutlier from measurable_draw_reportOutlier.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.txJitterCount from measurable_draw_txJitterCount.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.txJitterLevel from measurable_draw_txJitterLevel.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.rxJitterCount from measurable_draw_rxJitterCount.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.rxJitterLevel from measurable_draw_rxJitterLevel.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.pktJitter from measurable_draw_pktJitter.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.mediumStorm from
        measurable_draw_mediumStorm.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.stormLoss from
        measurable_draw_stormLoss.comp measurable_fst
    · exact show Measurable fun q : Draw H R × _ => q.1.channelStorm from
        measurable_draw_channelStorm.comp measurable_fst
  set ν4 := P.map (fun ω => tuple4 (D ω))
  set νH := P.map (fun ω => (D ω).hostPaused h₀)
  have ht4_aem : AEMeasurable (fun ω => tuple4 (D ω)) P := ht4_m.comp_aemeasurable hm
  have hH_aem : AEMeasurable (fun ω => (D ω).hostPaused h₀) P := hH_m.comp_aemeasurable hm
  have _ : IsProbabilityMeasure ν4 := (Measure.isProbabilityMeasure_map_iff ht4_aem).mpr hD.prob
  have _ : IsProbabilityMeasure νH := (Measure.isProbabilityMeasure_map_iff hH_aem).mpr hD.prob
  have hstep1 : (μ.prod ν4).map (fun q => splL q.1 q.2) = μ := by
    have hp_m : AEMeasurable (fun p : Ω × Ω => (D p.1, tuple4 (D p.2))) (P.prod P) :=
      (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        (ht4_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    rw [← map_prod_fst_snd hm ht4_aem, AEMeasurable.map_map_of_aemeasurable hsplL_m.aemeasurable hp_m]
    have hfn : ((fun q : Draw H R × _ => splL q.1 q.2) ∘ fun p : Ω × Ω => (D p.1, tuple4 (D p.2)))
        = fun p => (D p.1).spliceLink i₀ j₀ θ_L (D p.2) :=
      funext fun p => hsplL_eq (D p.1) (D p.2)
    rw [hfn]
    exact hD.map_spliceLink i₀ j₀ hθL
  have hstep2 : (μ.prod νH).map (fun q => splH q.1 q.2) = μ := by
    have hp_m : AEMeasurable (fun p : Ω × Ω => (D p.1, (D p.2).hostPaused h₀)) (P.prod P) :=
      (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        (hH_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    rw [← map_prod_fst_snd hm hH_aem, AEMeasurable.map_map_of_aemeasurable hsplH_m.aemeasurable hp_m]
    have hfn : ((fun q : Draw H R × _ => splH q.1 q.2) ∘ fun p : Ω × Ω => (D p.1, (D p.2).hostPaused h₀))
        = fun p => (D p.1).spliceHost h₀ θ_H (D p.2) :=
      funext fun p => hsplH_eq (D p.1) (D p.2)
    rw [hfn]
    exact hD.map_spliceHost h₀ hθH
  have hcomp := map_step_compose hsplL_m hsplH_m hstep1 hstep2
  have hind_map : P.map (fun ω => (tuple4 (D ω), (D ω).hostPaused h₀)) = ν4.prod νH :=
    (indepFun_iff_map_prod_eq_prod_map_map ht4_aem hH_aem).mp hind
  have hpair_eq : (P.prod P).map (fun p : Ω × Ω => (D p.1, (tuple4 (D p.2), (D p.2).hostPaused h₀)))
      = μ.prod (ν4.prod νH) := by
    rw [map_prod_fst_snd hm (ht4_aem.prodMk hH_aem), hind_map]
  have hpair_m : AEMeasurable (fun p : Ω × Ω => (D p.1, (tuple4 (D p.2), (D p.2).hostPaused h₀))) (P.prod P) :=
    (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      ((ht4_aem.prodMk hH_aem).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hf_m : Measurable fun q : Draw H R × (((((ℤ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ)) =>
      splH (splL q.1 q.2.1) q.2.2 :=
    hsplH_m.comp ((hsplL_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  change _ = μ
  rw [← hcomp, ← hpair_eq, AEMeasurable.map_map_of_aemeasurable hf_m.aemeasurable hpair_m]
  congr 1; funext p
  simp only [Function.comp_apply, hsplL_eq, hsplH_eq, Draw.spliceLinkAndHost]

/-- **Pathwise causality for a simultaneous link + host splice:** agrees with `d₁`
for every playback block requested strictly before `min (θ_L + δ) θ_H`. -/
theorem plays_eq_of_spliceLinkAndHost [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d₁ d₂ : Draw H R} (hd₁ : d₁.Regular f) (hd₂ : d₂.Regular f)
    {i₀ j₀ h₀ : H} (hjc₁ : Monotone (d₁.jitterCount i₀ j₀))
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (θ_L θ_H : Time) {r : Fin R} {b k : ℕ}
    (hbL : ((drawWorld m f hex d₁ hd₁).speaker r).asked b < θ_L + d₁.split i₀ j₀ * f.roundTrip i₀ j₀)
    (hbH : ((drawWorld m f hex d₁ hd₁).speaker r).asked b < θ_H)
    (hk : k ∈ ((drawWorld m f hex d₁ hd₁).speaker r).block b) :
    σ.plays (drawWorld m f hex (d₁.spliceLinkAndHost i₀ j₀ h₀ θ_L θ_H d₂)
      (hd₁.spliceLinkAndHost hd₂ i₀ j₀ h₀ θ_L θ_H)) lookahead r k
      = σ.plays (drawWorld m f hex d₁ hd₁) lookahead r k := by
  set d_mid := d₁.spliceLink i₀ j₀ θ_L d₂
  set hd_mid := hd₁.spliceLink hd₂ i₀ j₀ θ_L
  have h1 : σ.plays (drawWorld m f hex (d_mid.spliceHost h₀ θ_H d₂) (hd_mid.spliceHost hd₂ h₀ θ_H))
        lookahead r k
      = σ.plays (drawWorld m f hex d_mid hd_mid) lookahead r k :=
    plays_eq_of_spliceHost hex hd_mid hd₂ σ lookahead h₀ θ_H hbH hk
  have h2 : σ.plays (drawWorld m f hex d_mid hd_mid) lookahead r k
      = σ.plays (drawWorld m f hex d₁ hd₁) lookahead r k :=
    plays_eq_of_spliceLink hex hd₁ hd₂ hjc₁ σ lookahead θ_L hbL hk
  exact h1.trans h2

end Unisono.Spec.StreamingWorld
