/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingGauge
public import Unisono.Spec.Models.StreamingMeasurable
public import Unisono.Spec.StarShift
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Peer-graph Bayes asymmetry risk and the gauge-fiber inequality

In `StreamingWorld`, every host shift `Δ : H → ℝ` fixing the sender (`Δ m.sender = 0`)
acts on the unordered link splits `s : Edge H → (0, 1)` by
`(s ⊕ Δ)_{(i,j)} = s_{ij} + (Δ j - Δ i) / roundTrip i j`.
Because every causal solution (star OR peer!) produces the exact same `plays`
in `d` and `d.gaugeShift m f Δ` (`Solution.plays_gaugeShift_eq`), the optimal
possible inference of `Δ` from all pairwise round-trip and clock-offset
measurements is the exact Beta`(m.shape, m.shape)` graph posterior `fiberMeasure`.

Main results in this file:
* `fiberMeasure`, `bayesShift`, `bayesAsymRiskAt`, `bayesAsymRisk`: the exact
  peer-graph posterior measure over gauge shifts, its posterior mean, and the
  exact single-frame and expected Bayes asymmetry risk.
* `ae_fiberZ_pos_lt_top`: for almost every split draw `s`, the fiber partition
  function satisfies `0 < fiberZ s < ⊤` and `fiberMeasure` is a probability measure.
* `integral_frameCost_gaugeShift`: **exact orthogonal Pythagorean separation**
  splitting expected `frameCost` over the gauge fiber into `bayesAsymRiskAt`
  plus `frameCost` evaluated at the gauge-centered latency `ℓ + bayesShift`.
* `ofReal_meanFin_le_lintegral_gaugeShift`: linear-latency Jensen inequality
  on the gauge fiber.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf)

variable {H : Type} {R : ℕ}

/-! ## Edge splits and non-sender host shifts -/

/-- Unordered pairs of distinct hosts. -/
abbrev Edge (H : Type) := {z : Sym2 H // ¬ z.IsDiag}

/-- Hosts other than the sender. -/
abbrev NonSender (m : Told H R) := {h : H // h ≠ m.sender}

/-- Extend a shift on non-sender hosts by `0` at the sender. -/
def extendDelta [DecidableEq H] (m : Told H R) (δ : NonSender m → ℝ) (h : H) : ℝ :=
  if hh : h = m.sender then 0 else δ ⟨h, hh⟩

theorem extendDelta_sender [DecidableEq H] (m : Told H R) (δ : NonSender m → ℝ) :
    extendDelta m δ m.sender = 0 := by
  simp [extendDelta]

theorem extendDelta_of_ne [DecidableEq H] (m : Told H R) (δ : NonSender m → ℝ)
    {h : H} (hh : h ≠ m.sender) :
    extendDelta m δ h = δ ⟨h, hh⟩ := by
  simp [extendDelta, hh]

theorem extendDelta_zero [DecidableEq H] (m : Told H R) (h : H) :
    extendDelta m 0 h = 0 := by
  by_cases hh : h = m.sender <;> simp [extendDelta, hh]

theorem extendDelta_add [DecidableEq H] (m : Told H R) (δ₁ δ₂ : NonSender m → ℝ) (h : H) :
    extendDelta m (δ₁ + δ₂) h = extendDelta m δ₁ h + extendDelta m δ₂ h := by
  by_cases hh : h = m.sender <;> simp [extendDelta, hh]

theorem extendDelta_neg [DecidableEq H] (m : Told H R) (δ : NonSender m → ℝ) (h : H) :
    extendDelta m (-δ) h = -extendDelta m δ h := by
  by_cases hh : h = m.sender <;> simp [extendDelta, hh]

theorem measurable_extendDelta [DecidableEq H] (m : Told H R) (h : H) :
    Measurable fun δ : NonSender m → ℝ => extendDelta m δ h := by
  by_cases hh : h = m.sender
  · simp only [extendDelta, hh, dite_true]; exact measurable_const
  · simp only [extendDelta, hh, dite_false]; exact measurable_pi_apply (⟨h, hh⟩ : NonSender m)

/-- Extract the edge-split vector (oriented by `refOrientation H`) from a draw. -/
def Draw.edgeSplits [DecidableEq H] (d : Draw H R) (z : Edge H) : ℝ :=
  d.split (refOrientation H z).1.1 (refOrientation H z).1.2

theorem measurable_edgeSplits [DecidableEq H] :
    Measurable (Draw.edgeSplits (H := H) (R := R)) :=
  measurable_pi_iff.mpr fun z =>
    (measurable_pi_apply (refOrientation H z).1.2).comp
      ((measurable_pi_apply (refOrientation H z).1.1).comp measurable_draw_split)

/-- Gauge-shift action on the edge-split vector `s : Edge H → ℝ`. -/
def shiftEdgeSplits [DecidableEq H] (m : Told H R) (f : Member m)
    (s : Edge H → ℝ) (δ : NonSender m → ℝ) (z : Edge H) : ℝ :=
  let i := (refOrientation H z).1.1
  let j := (refOrientation H z).1.2
  s z + (extendDelta m δ j - extendDelta m δ i) / f.roundTrip i j

theorem shiftEdgeSplits_zero [DecidableEq H] (m : Told H R) (f : Member m) (s : Edge H → ℝ) :
    shiftEdgeSplits m f s 0 = s := by
  funext z
  simp [shiftEdgeSplits, extendDelta_zero]

theorem shiftEdgeSplits_add [DecidableEq H] (m : Told H R) (f : Member m)
    (s : Edge H → ℝ) (δ₁ δ₂ : NonSender m → ℝ) :
    shiftEdgeSplits m f (shiftEdgeSplits m f s δ₁) δ₂
      = shiftEdgeSplits m f s (δ₁ + δ₂) := by
  funext z
  simp only [shiftEdgeSplits, extendDelta_add]
  ring

theorem shiftEdgeSplits_sub [DecidableEq H] (m : Told H R) (f : Member m)
    (s : Edge H → ℝ) (δ : NonSender m → ℝ) :
    shiftEdgeSplits m f (shiftEdgeSplits m f s δ) (-δ) = s := by
  rw [shiftEdgeSplits_add, add_neg_cancel, shiftEdgeSplits_zero]

theorem measurable_shiftEdgeSplits [DecidableEq H] (m : Told H R) (f : Member m) :
    Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      shiftEdgeSplits m f p.1 p.2 :=
  measurable_pi_iff.mpr fun z =>
    ((measurable_pi_apply z).comp measurable_fst).add
      ((((measurable_extendDelta m _).comp measurable_snd).sub
        ((measurable_extendDelta m _).comp measurable_snd)).div_const _)

theorem shiftEdgeSplits_mem_Ioo_iff [DecidableEq H] {m : Told H R} {f : Member m}
    {d : Draw H R} (hswap : ∀ i j, d.split i j + d.split j i = 1)
    (hself : ∀ i, d.split i i ∈ Set.Ioo (0 : ℝ) 1) (δ : NonSender m → ℝ) :
    (∀ z : Edge H, shiftEdgeSplits m f d.edgeSplits δ z ∈ Set.Ioo (0 : ℝ) 1)
      ↔ ∀ i j, d.split i j + (extendDelta m δ j - extendDelta m δ i) / f.roundTrip i j
          ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · intro hz i j
    by_cases hij : i = j
    · subst hij
      simpa using hself i
    · have hz' := hz (pairOf i j hij)
      unfold shiftEdgeSplits Draw.edgeSplits at hz'
      rcases refOrientation_pairOf i j hij with hp | hp
      · rw [hp] at hz'; exact hz'
      · rw [hp] at hz'
        dsimp only at hz'
        have h1 := hswap i j
        have hsym := f.roundTrip_symm i j
        rw [← hsym] at hz'
        have heq : d.split i j + (extendDelta m δ j - extendDelta m δ i) / f.roundTrip i j
            = 1 - (d.split j i + (extendDelta m δ i - extendDelta m δ j) / f.roundTrip i j) := by
          linarith [show (extendDelta m δ j - extendDelta m δ i) / f.roundTrip i j
            = -((extendDelta m δ i - extendDelta m δ j) / f.roundTrip i j) by ring]
        rw [heq]
        exact ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
  · intro hij z
    exact hij (refOrientation H z).1.1 (refOrientation H z).1.2

/-! ## Peer-graph Beta posterior fiber measure -/

section FiniteHosts

variable [Fintype H] [DecidableEq H]

/-- Unnormalized Beta`(m.edgeShape z, m.edgeShape z)` graph likelihood at shift
`δ` given splits `s`. -/
def fiberWeight (m : Told H R) (f : Member m) (s : Edge H → ℝ) (δ : NonSender m → ℝ) : ℝ≥0∞ :=
  ∏ z : Edge H, betaPDF (m.edgeShape z) (m.edgeShape z) (shiftEdgeSplits m f s δ z)

/-- Fiber partition function `Z(s) = ∫ fiberWeight s δ dδ`. -/
def fiberZ (m : Told H R) (f : Member m) (s : Edge H → ℝ) : ℝ≥0∞ :=
  ∫⁻ δ : NonSender m → ℝ, fiberWeight m f s δ ∂volume

/-- Normalized peer-graph posterior probability measure over gauge shifts given `s`. -/
def fiberMeasure (m : Told H R) (f : Member m) (s : Edge H → ℝ) : Measure (NonSender m → ℝ) :=
  (fiberZ m f s)⁻¹ • (volume.withDensity (fiberWeight m f s))

theorem measurable_fiberWeight (m : Told H R) (f : Member m) :
    Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) => fiberWeight m f p.1 p.2 := by
  unfold fiberWeight
  refine Finset.measurable_prod _ fun z _ => ?_
  have hpdf : Measurable (betaPDF (m.edgeShape z) (m.edgeShape z)) :=
    (measurable_betaPDFReal (m.edgeShape z) (m.edgeShape z)).ennreal_ofReal
  exact hpdf.comp ((measurable_pi_apply z).comp (measurable_shiftEdgeSplits m f))

theorem measurable_fiberZ (m : Told H R) (f : Member m) :
    Measurable (fiberZ m f) :=
  (measurable_fiberWeight m f).lintegral_prod_right'

theorem fiberWeight_shift (m : Told H R) (f : Member m) (s : Edge H → ℝ)
    (δ₀ δ : NonSender m → ℝ) :
    fiberWeight m f (shiftEdgeSplits m f s δ₀) δ = fiberWeight m f s (δ + δ₀) := by
  unfold fiberWeight
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [shiftEdgeSplits_add, add_comm]

theorem fiberZ_shift (m : Told H R) (f : Member m) (s : Edge H → ℝ) (δ₀ : NonSender m → ℝ) :
    fiberZ m f (shiftEdgeSplits m f s δ₀) = fiberZ m f s := by
  unfold fiberZ
  have hfun : (fun δ => fiberWeight m f (shiftEdgeSplits m f s δ₀) δ)
      = (fun δ => fiberWeight m f s δ) ∘ (· + δ₀) :=
    funext fun δ => fiberWeight_shift m f s δ₀ δ
  rw [hfun]
  have hmp : MeasurePreserving (· + δ₀) (volume : Measure (NonSender m → ℝ)) volume :=
    measurePreserving_add_right volume δ₀
  have hmeas : Measurable (fiberWeight m f s) :=
    (measurable_fiberWeight m f).comp (measurable_const.prodMk measurable_id)
  exact hmp.lintegral_comp_emb (measurableEmbedding_addRight δ₀) (fiberWeight m f s)

/-- The box `∏_{h ≠ sender} (-roundTrip sender h, roundTrip sender h)` containing
every feasible gauge shift. -/
def shiftBox (m : Told H R) (f : Member m) : Set (NonSender m → ℝ) :=
  Set.univ.pi fun h : NonSender m =>
    Set.Ioo (-f.roundTrip m.sender h.1) (f.roundTrip m.sender h.1)

omit [DecidableEq H] in
theorem measurableSet_shiftBox (m : Told H R) (f : Member m) :
    MeasurableSet (shiftBox m f) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem fiberWeight_eq_zero_of_notMem_Ioo {m : Told H R} {f : Member m}
    {s : Edge H → ℝ} {δ : NonSender m → ℝ} {z : Edge H}
    (hz : shiftEdgeSplits m f s δ z ∉ Set.Ioo (0 : ℝ) 1) :
    fiberWeight m f s δ = 0 := by
  unfold fiberWeight
  refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
  simp only [Set.mem_Ioo, not_and, not_lt] at hz
  by_cases h0 : 0 < shiftEdgeSplits m f s δ z
  · exact betaPDF_eq_zero_of_one_le (hz h0)
  · exact betaPDF_eq_zero_of_nonpos (not_lt.mp h0)

/-- If `s ∈ (0, 1)^E` and `δ ∉ shiftBox m f`, then `fiberWeight m f s δ = 0`. -/
theorem fiberWeight_eq_zero_of_notMem_shiftBox {m : Told H R} {f : Member m}
    {s : Edge H → ℝ} (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1)
    {δ : NonSender m → ℝ} (hδ : δ ∉ shiftBox m f) :
    fiberWeight m f s δ = 0 := by
  simp only [shiftBox, Set.mem_univ_pi, Set.mem_Ioo, not_forall] at hδ
  obtain ⟨h, hh⟩ := hδ
  let z := pairOf m.sender h.1 h.2.symm
  refine fiberWeight_eq_zero_of_notMem_Ioo (z := z) ?_
  have hrt : 0 < f.roundTrip m.sender h.1 := f.roundTrip_pos m.sender h.1
  have hsz := hs z
  unfold shiftEdgeSplits
  rcases refOrientation_pairOf m.sender h.1 h.2.symm with hp | hp
  · rw [hp]
    dsimp only
    rw [extendDelta_sender, extendDelta_of_ne m δ h.2, sub_zero]
    intro hmem
    apply hh
    have h1 : -f.roundTrip m.sender h.1 < δ h := by
      have : -1 < δ h / f.roundTrip m.sender h.1 := by linarith [hsz.2, hmem.1]
      rwa [lt_div_iff₀ hrt, neg_one_mul] at this
    have h2 : δ h < f.roundTrip m.sender h.1 := by
      have : δ h / f.roundTrip m.sender h.1 < 1 := by linarith [hsz.1, hmem.2]
      rwa [div_lt_iff₀ hrt, one_mul] at this
    exact ⟨h1, h2⟩
  · rw [hp]
    dsimp only
    rw [extendDelta_sender, extendDelta_of_ne m δ h.2, zero_sub, f.roundTrip_symm h.1 m.sender]
    intro hmem
    apply hh
    have h1 : -f.roundTrip m.sender h.1 < δ h := by
      have : -δ h / f.roundTrip m.sender h.1 < 1 := by linarith [hsz.1, hmem.2]
      rw [div_lt_iff₀ hrt, one_mul] at this
      linarith
    have h2 : δ h < f.roundTrip m.sender h.1 := by
      have : -1 < -δ h / f.roundTrip m.sender h.1 := by linarith [hsz.2, hmem.1]
      rw [lt_div_iff₀ hrt, neg_one_mul] at this
      linarith
    exact ⟨h1, h2⟩

/-- Product per-pair Beta`(m.edgeShape z, m.edgeShape z)` law on unordered edge splits. -/
def splitPrior (m : Told H R) : Measure (Edge H → ℝ) :=
  Measure.pi fun z : Edge H => betaMeasure (m.edgeShape z) (m.edgeShape z)

instance splitPrior_prob (m : Told H R) : IsProbabilityMeasure (splitPrior m) := by
  have _ : ∀ z : Edge H, IsProbabilityMeasure (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
    fun z => isProbabilityMeasureBeta (m.edgeShape_pos z) (m.edgeShape_pos z)
  exact inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun z : Edge H => betaMeasure (m.edgeShape z) (m.edgeShape z)))

private theorem lintegral_fin_nat_prod_eq_prod {n : ℕ}
    {μ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    exact Measure.pi_empty_univ _
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have h1 : ∫⁻ x : Fin (n + 1) → ℝ, ∏ i, f i (x i) ∂(Measure.pi μ)
        = ∫⁻ x : ℝ × (Fin n → ℝ),
            f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i)
              ∂((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      refine lintegral_congr fun x => ?_
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ]
    have hg : Measurable fun y : Fin n → ℝ => ∏ i : Fin n, f i.succ (y i) :=
      Finset.measurable_prod Finset.univ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [h1, lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable,
      ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

private theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → ℝ, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft μ e
  have h1 : ∫⁻ x : ι → ℝ, ∏ i, f i (x i) ∂(Measure.pi μ)
      = ∫⁻ y : Fin (Fintype.card ι) → ℝ, ∏ j, f (e j) (y j)
          ∂(Measure.pi fun j => μ (e j)) := by
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    refine lintegral_congr fun y => ?_
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [h1, lintegral_fin_nat_prod_eq_prod _ (fun j => hf (e j)),
    e.prod_comp (fun i => ∫⁻ x, f i x ∂(μ i))]

theorem splitPrior_eq_withDensity (m : Told H R) :
    splitPrior m = volume.withDensity fun s : Edge H → ℝ =>
      ∏ z : Edge H, betaPDF (m.edgeShape z) (m.edgeShape z) (s z) := by
  have _ : ∀ z : Edge H, IsProbabilityMeasure (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
    fun z => isProbabilityMeasureBeta (m.edgeShape_pos z) (m.edgeShape_pos z)
  unfold splitPrior
  have hmeas : ∀ z : Edge H, Measurable (betaPDF (m.edgeShape z) (m.edgeShape z)) := fun z =>
    (measurable_betaPDFReal (m.edgeShape z) (m.edgeShape z)).ennreal_ofReal
  refine Measure.pi_eq fun t ht => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht)]
  have h1 : ∀ z : Edge H,
      betaMeasure (m.edgeShape z) (m.edgeShape z) (t z)
        = ∫⁻ x, (t z).indicator (betaPDF (m.edgeShape z) (m.edgeShape z)) x ∂volume := fun z => by
    rw [betaMeasure, withDensity_apply _ (ht z), lintegral_indicator (ht z)]
  simp_rw [h1]
  rw [← lintegral_fintype_prod_eq_prod (μ := fun _ : Edge H => (volume : Measure ℝ))
    (fun z x => (t z).indicator (betaPDF (m.edgeShape z) (m.edgeShape z)) x)
    (fun z => (hmeas z).indicator (ht z))]
  have hvol : (Measure.pi fun _ : Edge H => (volume : Measure ℝ)) = volume := rfl
  rw [hvol, ← lintegral_indicator (MeasurableSet.univ_pi ht)]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Set.univ.pi t
  · rw [Set.indicator_of_mem hs]
    refine Finset.prod_congr rfl fun z _ => (Set.indicator_of_mem (hs z trivial) _).symm
  · rw [Set.indicator_of_notMem hs]
    simp only [Set.mem_univ_pi, not_forall] at hs
    obtain ⟨z, hz⟩ := hs
    exact (Finset.prod_eq_zero (Finset.mem_univ z) (Set.indicator_of_notMem hz _)).symm

/-- For every interior split vector `s ∈ (0, 1)^E`, `0 < fiberZ m f s`. -/
theorem fiberZ_pos_of_mem_Ioo {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1) :
    0 < fiberZ m f s := by
  let margin (z : Edge H) : ℝ :=
    min (s z) (1 - s z) * f.roundTrip (refOrientation H z).1.1 (refOrientation H z).1.2 / 4
  have hmarg_pos : ∀ z : Edge H, 0 < margin z := fun z => by
    have h1 := hs z
    have h2 : 0 < min (s z) (1 - s z) := lt_min h1.1 (sub_pos.mpr h1.2)
    have h3 : 0 < f.roundTrip (refOrientation H z).1.1 (refOrientation H z).1.2 := f.roundTrip_pos _ _
    positivity
  let ε : ℝ := Finset.univ.fold min 1 margin
  have hε_pos : 0 < ε := by
    have hfold : ∀ (S : Finset (Edge H)), 0 < S.fold min 1 margin := fun S => by
      induction S using Finset.induction_on with
      | empty => norm_num
      | insert a S ha ih => rw [Finset.fold_insert ha]; exact lt_min (hmarg_pos a) ih
    exact hfold Finset.univ
  have hε_le : ∀ z : Edge H, ε ≤ margin z := fun z => by
    have hfold : ∀ (S : Finset (Edge H)), z ∈ S → S.fold min 1 margin ≤ margin z := fun S hz => by
      induction S using Finset.induction_on with
      | empty => exact absurd hz (Finset.notMem_empty z)
      | insert a S ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hz with rfl | hS
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hS)
    exact hfold Finset.univ (Finset.mem_univ z)
  let box : Set (NonSender m → ℝ) := Set.univ.pi fun _ => Set.Ioo (-ε) ε
  have hbox_pos : 0 < volume box := by
    rw [volume_pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne')
  have hfw_pos : ∀ δ ∈ box, 0 < fiberWeight m f s δ := fun δ hδ => by
    unfold fiberWeight
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun z _ => ?_)
    have hδ_le : ∀ h, |extendDelta m δ h| ≤ ε := fun h => by
      by_cases hh : h = m.sender
      · rw [hh, extendDelta_sender, abs_zero]; exact hε_pos.le
      · rw [extendDelta_of_ne m δ hh]
        have hm := hδ ⟨h, hh⟩ trivial
        exact (abs_lt.mpr hm).le
    have hrt : 0 < f.roundTrip (refOrientation H z).1.1 (refOrientation H z).1.2 := f.roundTrip_pos _ _
    have hdiff : |(extendDelta m δ (refOrientation H z).1.2
          - extendDelta m δ (refOrientation H z).1.1)
          / f.roundTrip (refOrientation H z).1.1 (refOrientation H z).1.2|
        ≤ min (s z) (1 - s z) / 2 := by
      rw [abs_div, abs_of_pos hrt, div_le_iff₀ hrt]
      have h1 : |extendDelta m δ (refOrientation H z).1.2 - extendDelta m δ (refOrientation H z).1.1|
          ≤ 2 * ε := by
        calc |extendDelta m δ _ - extendDelta m δ _|
            ≤ |extendDelta m δ _| + |extendDelta m δ _| := abs_sub _ _
          _ ≤ ε + ε := add_le_add (hδ_le _) (hδ_le _)
          _ = 2 * ε := by ring
      have h2 := hε_le z
      dsimp only [margin] at h2
      linarith
    have hmem : shiftEdgeSplits m f s δ z ∈ Set.Ioo (0 : ℝ) 1 := by
      unfold shiftEdgeSplits
      dsimp only
      have h1 := (abs_le.mp hdiff).1
      have h2 := (abs_le.mp hdiff).2
      have hmin1 : min (s z) (1 - s z) ≤ s z := min_le_left _ _
      have hmin2 : min (s z) (1 - s z) ≤ 1 - s z := min_le_right _ _
      have hsz := hs z
      constructor <;> linarith [hsz.1, hsz.2]
    exact (ENNReal.ofReal_pos.mpr
      (betaPDFReal_pos hmem.1 hmem.2 (m.edgeShape_pos z) (m.edgeShape_pos z))).ne'
  have hfw_meas : Measurable (fiberWeight m f s) :=
    (measurable_fiberWeight m f).comp (measurable_const.prodMk measurable_id)
  calc (0 : ℝ≥0∞) < ∫⁻ δ in box, fiberWeight m f s δ ∂volume := by
        rw [setLIntegral_pos_iff hfw_meas]
        have hsub : box ⊆ Function.support (fiberWeight m f s) :=
          fun δ hδ => (hfw_pos δ hδ).ne'
        rwa [Set.inter_eq_right.mpr hsub]
    _ ≤ fiberZ m f s := setLIntegral_le_lintegral box _

/-- Integrating `fiberZ` over `(0, 1)^E` is finite for every `m.shape > 0`. -/
theorem setLIntegral_fiberZ_lt_top (m : Told H R) (f : Member m) :
    ∫⁻ s in Set.univ.pi (fun _ : Edge H => Set.Ioo (0 : ℝ) 1), fiberZ m f s ∂volume < ⊤ := by
  let U : Set (Edge H → ℝ) := Set.univ.pi fun _ : Edge H => Set.Ioo (0 : ℝ) 1
  have hU : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  let g (p : (Edge H → ℝ) × (NonSender m → ℝ)) : ℝ≥0∞ :=
    (U ×ˢ (Set.univ : Set (NonSender m → ℝ))).indicator (fun q => fiberWeight m f q.1 q.2) p
  have hmeas : Measurable g :=
    (measurable_fiberWeight m f).indicator (hU.prod MeasurableSet.univ)
  calc ∫⁻ s in U, fiberZ m f s ∂volume
      = ∫⁻ s, ∫⁻ δ, g (s, δ) ∂volume ∂volume := by
        rw [← lintegral_indicator hU]
        refine lintegral_congr fun s => ?_
        by_cases hs : s ∈ U
        · rw [Set.indicator_of_mem hs]
          unfold fiberZ
          refine lintegral_congr fun δ => ?_
          exact (Set.indicator_of_mem (Set.mk_mem_prod hs (Set.mem_univ δ))
            (fun q : (Edge H → ℝ) × (NonSender m → ℝ) => fiberWeight m f q.1 q.2)).symm
        · rw [Set.indicator_of_notMem hs]
          have h0 : ∀ δ, g (s, δ) = 0 := fun δ =>
            Set.indicator_of_notMem (fun h => hs (Set.mem_prod.mp h).1) _
          simp_rw [h0]
          simp
    _ = ∫⁻ δ, ∫⁻ s, g (s, δ) ∂volume ∂volume :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ δ, (shiftBox m f).indicator (fun _ => (1 : ℝ≥0∞)) δ ∂volume := by
        refine lintegral_mono fun δ => ?_
        by_cases hδ : δ ∈ shiftBox m f
        · rw [Set.indicator_of_mem hδ]
          calc ∫⁻ s, g (s, δ) ∂volume
              ≤ ∫⁻ s, fiberWeight m f s δ ∂volume :=
                lintegral_mono fun s => Set.indicator_le_self _ _ _
            _ = ∫⁻ s' : Edge H → ℝ,
                  ∏ z : Edge H, betaPDF (m.edgeShape z) (m.edgeShape z) (s' z) ∂volume := by
                let shiftVec : Edge H → ℝ := fun z =>
                  (extendDelta m δ (refOrientation H z).1.2
                    - extendDelta m δ (refOrientation H z).1.1)
                  / f.roundTrip (refOrientation H z).1.1 (refOrientation H z).1.2
                have hfun : (fun s => fiberWeight m f s δ)
                    = fun s => (fun s' : Edge H → ℝ =>
                        ∏ z : Edge H, betaPDF (m.edgeShape z) (m.edgeShape z) (s' z)) (s + shiftVec) := by
                  funext s; rfl
                rw [hfun]
                exact (measurePreserving_add_right (volume : Measure (Edge H → ℝ)) shiftVec).lintegral_comp_emb
                  (measurableEmbedding_addRight shiftVec)
                  (fun s' : Edge H → ℝ =>
                    ∏ z : Edge H, betaPDF (m.edgeShape z) (m.edgeShape z) (s' z))
            _ = splitPrior m Set.univ := by
                rw [splitPrior_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
                  Measure.restrict_univ]
            _ = 1 := measure_univ
        · rw [Set.indicator_of_notMem hδ]
          have h0 : ∀ s, g (s, δ) = 0 := fun s => by
            by_cases hs : s ∈ U
            · rw [show g (s, δ) = fiberWeight m f s δ from
                Set.indicator_of_mem (Set.mk_mem_prod hs (Set.mem_univ δ)) _]
              exact fiberWeight_eq_zero_of_notMem_shiftBox (fun z => hs z trivial) hδ
            · exact Set.indicator_of_notMem (fun h => hs (Set.mem_prod.mp h).1) _
          simp_rw [h0]
          simp
    _ = volume (shiftBox m f) := lintegral_indicator_one (measurableSet_shiftBox m f)
    _ < ⊤ := by
        rw [shiftBox, volume_pi_pi]
        refine ENNReal.prod_lt_top fun h _ => ?_
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top

/-- Under `splitPrior m`, `s ∈ (0, 1)^E` and `0 < fiberZ s < ⊤` hold almost surely. -/
theorem ae_fiberZ_pos_lt_top (m : Told H R) (f : Member m) :
    ∀ᵐ s ∂(splitPrior m),
      (∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1) ∧ 0 < fiberZ m f s ∧ fiberZ m f s < ⊤ := by
  have _ : ∀ z : Edge H, IsProbabilityMeasure (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
    fun z => isProbabilityMeasureBeta (m.edgeShape_pos z) (m.edgeShape_pos z)
  let U : Set (Edge H → ℝ) := Set.univ.pi fun _ : Edge H => Set.Ioo (0 : ℝ) 1
  have hU : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hU_ae : ∀ᵐ s ∂(splitPrior m), s ∈ U := by
    rw [ae_iff]
    have hU1 : splitPrior m U = 1 := by
      rw [splitPrior, Measure.pi_pi]
      refine Finset.prod_eq_one fun z _ => ?_
      rw [← prob_compl_eq_zero_iff measurableSet_Ioo]
      exact GenerativeWorld.betaMeasure_compl_Ioo (m.edgeShape z) (m.edgeShape z)
    exact (prob_compl_eq_zero_iff hU).mpr hU1
  have hfin_vol : ∀ᵐ s ∂(volume.restrict U), fiberZ m f s < ⊤ :=
    ae_lt_top (measurable_fiberZ m f) (setLIntegral_fiberZ_lt_top m f).ne
  have hfin_sp : ∀ᵐ s ∂(splitPrior m), fiberZ m f s < ⊤ := by
    rw [ae_iff]
    have hset : MeasurableSet {s | ¬ fiberZ m f s < ⊤} :=
      (measurableSet_lt (measurable_fiberZ m f) measurable_const).compl
    rw [splitPrior_eq_withDensity, withDensity_apply _ hset]
    have hnull_U : volume ({s | ¬ fiberZ m f s < ⊤} ∩ U) = 0 := by
      have := ae_iff.mp hfin_vol
      rwa [Measure.restrict_apply hset] at this
    have hunion : {s | ¬ fiberZ m f s < ⊤}
        = {s | ¬ fiberZ m f s < ⊤} ∩ U ∪ {s | ¬ fiberZ m f s < ⊤} ∩ Uᶜ := by
      rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hdisj : Disjoint ({s : Edge H → ℝ | ¬ fiberZ m f s < ⊤} ∩ U)
        ({s : Edge H → ℝ | ¬ fiberZ m f s < ⊤} ∩ Uᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    rw [hunion, lintegral_union (hset.inter hU.compl) hdisj]
    have h1 : ∫⁻ s in {s | ¬ fiberZ m f s < ⊤} ∩ U,
        ∏ z, betaPDF (m.edgeShape z) (m.edgeShape z) (s z) ∂volume = 0 :=
      setLIntegral_measure_zero _ _ hnull_U
    have h2 : ∫⁻ s in {s | ¬ fiberZ m f s < ⊤} ∩ Uᶜ,
        ∏ z, betaPDF (m.edgeShape z) (m.edgeShape z) (s z) ∂volume = 0 := by
      refine setLIntegral_eq_zero (hset.inter hU.compl) fun s hs => ?_
      have hnot : ¬ ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1 := fun hall => hs.2 (fun z _ => hall z)
      push Not at hnot
      obtain ⟨z, hz⟩ := hnot
      refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
      simp only [Set.mem_Ioo, not_and, not_lt] at hz
      by_cases h0 : 0 < s z
      · exact betaPDF_eq_zero_of_one_le (hz h0)
      · exact betaPDF_eq_zero_of_nonpos (not_lt.mp h0)
    rw [h1, h2, add_zero]
  filter_upwards [hU_ae, hfin_sp] with s hsU hfin
  have hsIoo : ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1 := fun z => hsU z trivial
  exact ⟨hsIoo, fiberZ_pos_of_mem_Ioo hsIoo, hfin⟩

theorem isProbabilityMeasure_fiberMeasure {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤) :
    IsProbabilityMeasure (fiberMeasure m f s) := by
  refine ⟨?_⟩
  rw [fiberMeasure, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne

theorem fiberMeasure_compl_shiftBox {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) :
    fiberMeasure m f s (shiftBox m f)ᶜ = 0 := by
  rw [fiberMeasure, smul_apply, smul_eq_mul,
    withDensity_apply _ (measurableSet_shiftBox m f).compl]
  have h0 : ∫⁻ δ in (shiftBox m f)ᶜ, fiberWeight m f s δ ∂volume = 0 :=
    setLIntegral_eq_zero (measurableSet_shiftBox m f).compl fun δ hδ =>
      fiberWeight_eq_zero_of_notMem_shiftBox hs hδ
  rw [h0, mul_zero]

/-! ## Bayes posterior mean and orthogonal frame-cost separation -/

/-- Bayes posterior mean of host `h`'s gauge shift given edge splits `s`. -/
def bayesShift (m : Told H R) (f : Member m) (s : Edge H → ℝ) (h : H) : ℝ :=
  ∫ δ, extendDelta m δ h ∂(fiberMeasure m f s)

theorem bayesShift_sender (m : Told H R) (f : Member m) (s : Edge H → ℝ) :
    bayesShift m f s m.sender = 0 := by
  simp [bayesShift, extendDelta_sender]

/-- Single-frame Bayes asymmetry risk at split vector `s`. -/
def bayesAsymRiskAt (m : Told H R) (f : Member m) (c : Weights) (s : Edge H → ℝ) : ℝ :=
  ∫ δ, shiftCost c (fun r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r))
    ∂(fiberMeasure m f s)

/-- Expected peer-graph Bayes asymmetry risk `J^*_asym(m, f, c)`. -/
def bayesAsymRisk (m : Told H R) (f : Member m) (c : Weights) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (bayesAsymRiskAt m f c s) ∂(splitPrior m)

theorem integrable_extendDelta_fiber {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (h : H) :
    Integrable (fun δ => extendDelta m δ h) (fiberMeasure m f s) := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  refine Integrable.of_bound (measurable_extendDelta m h).aestronglyMeasurable
    (f.roundTrip m.sender h) ?_
  have hae : ∀ᵐ δ ∂(fiberMeasure m f s), δ ∈ shiftBox m f := by
    rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
  filter_upwards [hae] with δ hδ
  rw [Real.norm_eq_abs]
  by_cases hh : h = m.sender
  · rw [hh, extendDelta_sender, abs_zero]; exact (f.roundTrip_pos _ _).le
  · rw [extendDelta_of_ne m δ hh]
    exact (abs_lt.mpr (hδ ⟨h, hh⟩ trivial)).le

theorem integrable_extendDelta_sq_fiber {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (h₁ h₂ : H) :
    Integrable (fun δ => extendDelta m δ h₁ * extendDelta m δ h₂) (fiberMeasure m f s) := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  refine Integrable.of_bound
    (((measurable_extendDelta m h₁).mul (measurable_extendDelta m h₂)).aestronglyMeasurable)
    (f.roundTrip m.sender h₁ * f.roundTrip m.sender h₂) ?_
  have hae : ∀ᵐ δ ∂(fiberMeasure m f s), δ ∈ shiftBox m f := by
    rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
  filter_upwards [hae] with δ hδ
  rw [Real.norm_eq_abs, abs_mul]
  have hb : ∀ h, |extendDelta m δ h| ≤ f.roundTrip m.sender h := fun h => by
    by_cases hh : h = m.sender
    · rw [hh, extendDelta_sender, abs_zero]; exact (f.roundTrip_pos _ _).le
    · rw [extendDelta_of_ne m δ hh]; exact (abs_lt.mpr (hδ ⟨h, hh⟩ trivial)).le
  exact mul_le_mul (hb h₁) (hb h₂) (abs_nonneg _) (f.roundTrip_pos _ _).le

/-- **Exact orthogonal Pythagorean separation of `frameCost` on the gauge fiber:**
for every latency vector `ℓ` and target `t`, averaging `frameCost` over the
posterior gauge fiber splits orthogonally into the exact Bayes asymmetry risk
`bayesAsymRiskAt` plus `frameCost` at the gauge-centered latency `ℓ + bayesShift`. -/
theorem integral_frameCost_gaugeShift {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (c : Weights) (hR : 0 < R) (ℓ : Fin R → ℝ) (t : ℝ) :
    ∫ δ, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂(fiberMeasure m f s)
      = bayesAsymRiskAt m f c s
        + frameCost c (fun r => ℓ r + bayesShift m f s (m.host r)) t := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  let μ := fiberMeasure m f s
  let a : Fin R → ℝ := fun r => ℓ r + bayesShift m f s (m.host r)
  let η : (NonSender m → ℝ) → Fin R → ℝ :=
    fun δ r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r)
  have hη_int : ∀ r, Integrable (fun δ => η δ r) μ := fun r =>
    (integrable_extendDelta_fiber hs hpos hfin (m.host r)).sub (integrable_const _)
  have hη_zero : ∀ r, ∫ δ, η δ r ∂μ = 0 := fun r => by
    dsimp only [η]
    rw [integral_sub (integrable_extendDelta_fiber hs hpos hfin (m.host r)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hη_sq_int : ∀ r₁ r₂, Integrable (fun δ => η δ r₁ * η δ r₂) μ := fun r₁ r₂ => by
    have hexp : (fun δ => η δ r₁ * η δ r₂)
        = fun δ => extendDelta m δ (m.host r₁) * extendDelta m δ (m.host r₂)
            - bayesShift m f s (m.host r₂) * extendDelta m δ (m.host r₁)
            - bayesShift m f s (m.host r₁) * extendDelta m δ (m.host r₂)
            + bayesShift m f s (m.host r₁) * bayesShift m f s (m.host r₂) :=
      funext fun δ => by simp only [η]; ring
    rw [hexp]
    exact (((integrable_extendDelta_sq_fiber hs hpos hfin _ _).sub
      ((integrable_extendDelta_fiber hs hpos hfin _).const_mul _)).sub
      ((integrable_extendDelta_fiber hs hpos hfin _).const_mul _)).add (integrable_const _)
  have hmean_int : Integrable (fun δ => meanFin (η δ)) μ := by
    unfold meanFin
    exact (integrable_finsetSum _ fun r _ => hη_int r).div_const _
  have hmean_zero : ∫ δ, meanFin (η δ) ∂μ = 0 := by
    unfold meanFin
    rw [integral_div, integral_finsetSum _ fun r _ => hη_int r]
    simp [hη_zero]
  have hmean_sq_int : Integrable (fun δ => meanFin (η δ) ^ 2) μ := by
    have hexp : (fun δ => meanFin (η δ) ^ 2)
        = fun δ => (∑ r₁ : Fin R, ∑ r₂ : Fin R, η δ r₁ * η δ r₂) / (R : ℝ) ^ 2 :=
      funext fun δ => by
        unfold meanFin
        rw [div_pow, sq, Finset.sum_mul_sum]
    rw [hexp]
    exact (integrable_finsetSum _ fun r₁ _ =>
      integrable_finsetSum _ fun r₂ _ => hη_sq_int r₁ r₂).div_const _
  have hvar_int : Integrable (fun δ => varFin (η δ)) μ := by
    have hexp : (fun δ => varFin (η δ))
        = fun δ => (∑ r : Fin R, η δ r * η δ r) / (R : ℝ) - meanFin (η δ) ^ 2 :=
      funext fun δ => by
        have h1 := modal_sq_split hR (η δ)
        have hsq : (∑ r : Fin R, η δ r ^ 2) = ∑ r : Fin R, η δ r * η δ r :=
          Finset.sum_congr rfl fun r _ => sq _
        rw [hsq] at h1
        linarith
    rw [hexp]
    exact ((integrable_finsetSum _ fun r _ => hη_sq_int r r).div_const _).sub hmean_sq_int
  have hpt : ∀ δ,
      frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t
        = shiftCost c (η δ) + frameCost c a t
          + 2 * ((c.sync : ℝ) + (c.tracking : ℝ))
              * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ))
          + 2 * (c.tracking : ℝ) * (meanFin a - t) * meanFin (η δ) := fun δ => by
    have hsplit : (fun r => ℓ r + extendDelta m δ (m.host r)) = fun r => a r + η δ r :=
      funext fun r => by simp only [a, η]; ring
    rw [hsplit]
    unfold frameCost shiftCost
    rw [meanFin_add, modal_sq_split hR (η δ)]
    have hvar_add : varFin (fun r => a r + η δ r)
        = varFin a + varFin (η δ)
          + 2 * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ)) := by
      unfold varFin
      rw [meanFin_add]
      have hsum : ∑ r : Fin R, (a r + η δ r - (meanFin a + meanFin (η δ))) ^ 2
          = (∑ r : Fin R, (a r - meanFin a) ^ 2) + (∑ r : Fin R, (η δ r - meanFin (η δ)) ^ 2)
            + 2 * ∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hsum]; ring
    rw [hvar_add]
    ring
  have hshift_int : Integrable (fun δ => shiftCost c (η δ)) μ := by
    have hexp : (fun δ => shiftCost c (η δ))
        = fun δ => ((c.sync : ℝ) + (c.tracking : ℝ)) * varFin (η δ)
            + (c.tracking : ℝ) * meanFin (η δ) ^ 2 :=
      funext fun δ => by unfold shiftCost; rw [modal_sq_split hR (η δ)]; ring
    rw [hexp]
    exact (hvar_int.const_mul _).add (hmean_sq_int.const_mul _)
  have hcross1_int : Integrable (fun δ =>
      (∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ)) μ :=
    (integrable_finsetSum _ fun r _ =>
      ((hη_int r).sub hmean_int).const_mul (a r - meanFin a)).div_const _
  have hcross1_zero : ∫ δ,
      (∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ) ∂μ = 0 := by
    rw [integral_div, integral_finsetSum (f := fun r δ => (a r - meanFin a) * (η δ r - meanFin (η δ)))
      _ fun r _ => ((hη_int r).sub hmean_int).const_mul (a r - meanFin a)]
    have hterm : ∀ r : Fin R,
        ∫ δ, (a r - meanFin a) * (η δ r - meanFin (η δ)) ∂μ = 0 := fun r => by
      rw [integral_const_mul, integral_sub (hη_int r) hmean_int, hη_zero r, hmean_zero, sub_self,
        mul_zero]
    simp [hterm]
  have heq : (fun δ => frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t)
      = fun δ => shiftCost c (η δ) + frameCost c a t
          + 2 * ((c.sync : ℝ) + (c.tracking : ℝ))
              * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ))
          + 2 * (c.tracking : ℝ) * (meanFin a - t) * meanFin (η δ) := funext hpt
  have h12 : Integrable (fun δ => shiftCost c (η δ) + frameCost c a t) μ :=
    hshift_int.add (integrable_const _)
  have h3 : Integrable (fun δ => 2 * ((c.sync : ℝ) + (c.tracking : ℝ))
      * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ))) μ :=
    hcross1_int.const_mul _
  have h4 : Integrable (fun δ => 2 * (c.tracking : ℝ) * (meanFin a - t) * meanFin (η δ)) μ :=
    hmean_int.const_mul _
  change ∫ δ, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ = _
  rw [heq,
    integral_add (f := fun δ => shiftCost c (η δ) + frameCost c a t
      + 2 * ((c.sync : ℝ) + (c.tracking : ℝ))
          * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ)))
      (g := fun δ => 2 * (c.tracking : ℝ) * (meanFin a - t) * meanFin (η δ))
      (h12.add h3) h4,
    integral_add (f := fun δ => shiftCost c (η δ) + frameCost c a t)
      (g := fun δ => 2 * ((c.sync : ℝ) + (c.tracking : ℝ))
          * ((∑ r : Fin R, (a r - meanFin a) * (η δ r - meanFin (η δ))) / (R : ℝ)))
      h12 h3,
    integral_add (f := fun δ => shiftCost c (η δ)) (g := fun _ => frameCost c a t)
      hshift_int (integrable_const _),
    integral_const_mul, integral_const_mul, hcross1_zero, hmean_zero,
    integral_const, probReal_univ, one_smul]
  unfold bayesAsymRiskAt
  ring

/-- Linear latency Jensen bound on the gauge fiber. -/
theorem ofReal_meanFin_le_lintegral_gaugeShift {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (ℓ : Fin R → ℝ) :
    ENNReal.ofReal (meanFin (fun r => ℓ r + bayesShift m f s (m.host r)))
      ≤ ∫⁻ δ, ENNReal.ofReal (meanFin (fun r => ℓ r + extendDelta m δ (m.host r)))
          ∂(fiberMeasure m f s) := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  let μ := fiberMeasure m f s
  have hint : Integrable (fun δ => meanFin (fun r => ℓ r + extendDelta m δ (m.host r))) μ := by
    unfold meanFin
    exact (integrable_finsetSum _ fun r _ =>
      (integrable_const (ℓ r)).add (integrable_extendDelta_fiber hs hpos hfin (m.host r))).div_const _
  have hmean_eq : ∫ δ, meanFin (fun r => ℓ r + extendDelta m δ (m.host r)) ∂μ
      = meanFin (fun r => ℓ r + bayesShift m f s (m.host r)) := by
    unfold meanFin
    rw [integral_div,
      integral_finsetSum (f := fun r δ => ℓ r + extendDelta m δ (m.host r)) _ fun r _ =>
        (integrable_const (ℓ r)).add (integrable_extendDelta_fiber hs hpos hfin (m.host r))]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_add (f := fun _ => ℓ r) (g := fun δ => extendDelta m δ (m.host r))
        (integrable_const _) (integrable_extendDelta_fiber hs hpos hfin (m.host r)),
      integral_const, probReal_univ, one_smul]
    rfl
  rw [← hmean_eq]
  by_cases h0 : 0 ≤ ∫ δ, meanFin (fun r => ℓ r + extendDelta m δ (m.host r)) ∂μ
  · have hmax_int : Integrable
        (fun δ => max (meanFin (fun r => ℓ r + extendDelta m δ (m.host r))) 0) μ :=
      hint.sup (integrable_const 0)
    have hle : ∫ δ, meanFin (fun r => ℓ r + extendDelta m δ (m.host r)) ∂μ
        ≤ ∫ δ, max (meanFin (fun r => ℓ r + extendDelta m δ (m.host r))) 0 ∂μ :=
      integral_mono hint hmax_int fun δ => le_max_left _ _
    have hnn : 0 ≤ᵐ[μ] fun δ => max (meanFin (fun r => ℓ r + extendDelta m δ (m.host r))) 0 :=
      Eventually.of_forall fun _ => le_max_right _ _
    calc ENNReal.ofReal (∫ δ, meanFin (fun r => ℓ r + extendDelta m δ (m.host r)) ∂μ)
        ≤ ENNReal.ofReal (∫ δ, max (meanFin (fun r => ℓ r + extendDelta m δ (m.host r))) 0 ∂μ) :=
          ENNReal.ofReal_le_ofReal hle
      _ = ∫⁻ δ, ENNReal.ofReal (max (meanFin (fun r => ℓ r + extendDelta m δ (m.host r))) 0) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hmax_int hnn
      _ = ∫⁻ δ, ENNReal.ofReal (meanFin (fun r => ℓ r + extendDelta m δ (m.host r))) ∂μ := by
          refine lintegral_congr fun δ => ?_
          by_cases hx : 0 ≤ meanFin (fun r => ℓ r + extendDelta m δ (m.host r))
          · rw [max_eq_left hx]
          · rw [max_eq_right (le_of_not_ge hx), ENNReal.ofReal_zero,
              ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h0)]
    exact zero_le

end FiniteHosts

end Unisono.Spec.StreamingWorld
