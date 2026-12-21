-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedFullPriorDisturbances
public import Unisono.Spec.Models.UnifiedWorldLower
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorld (measurable_pausedPath_uncurry)

variable {H : Type} {R : ℕ}

section CoreDelaysHelpers

private theorem d_measurable_xiNet (h : H) :
    Measurable fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h := by
  unfold PathSample.xiNet extractHyper extractHyperCoord; dsimp only
  exact (measurable_const.mul (measurable_pi_apply
      (HyperCoord.xiGlobalNet : HyperCoord H R))).add
    (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostNet h : HyperCoord H R)))

private theorem d_measurable_xiPairNet (i j : H) :
    Measurable fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j :=
  (d_measurable_xiNet i).max (d_measurable_xiNet j)

private theorem d_measurable_xiPairNet_u (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.xiPairNet (extractHyper p.1) i j :=
  (d_measurable_xiPairNet i j).comp measurable_fst

private theorem xiNet_eq_of_ne {h : H} {c₀ : HyperCoord H R}
    (h1 : HyperCoord.xiGlobalNet ≠ c₀) (h2 : HyperCoord.xiHostNet h ≠ c₀)
    {θ₁ θ₂ : HyperSpace H R} (hne : ∀ c ≠ c₀, θ₁ c = θ₂ c) :
    PathSample.xiNet (extractHyper θ₁) h = PathSample.xiNet (extractHyper θ₂) h := by
  unfold PathSample.xiNet extractHyper extractHyperCoord; dsimp only
  rw [hne _ h1, hne _ h2]

private theorem xiPairNet_eq_of_ne {i j : H} {c₀ : HyperCoord H R}
    (h1 : HyperCoord.xiGlobalNet ≠ c₀) (h2 : HyperCoord.xiHostNet i ≠ c₀)
    (h3 : HyperCoord.xiHostNet j ≠ c₀)
    {θ₁ θ₂ : HyperSpace H R} (hne : ∀ c ≠ c₀, θ₁ c = θ₂ c) :
    PathSample.xiPairNet (extractHyper θ₁) i j = PathSample.xiPairNet (extractHyper θ₂) i j := by
  unfold PathSample.xiPairNet
  rw [xiNet_eq_of_ne h1 h2 hne, xiNet_eq_of_ne h1 h3 hne]

private theorem linkRegime_eq_of_ne {i j : H} {c₀ : HyperCoord H R}
    (h1 : HyperCoord.swLinkCells i j ≠ c₀) (h2 : HyperCoord.swLinkRateG i j ≠ c₀)
    {θ₁ θ₂ : HyperSpace H R} (hne : ∀ c ≠ c₀, θ₁ c = θ₂ c) {t₁ t₂ : Time} (ht : t₁ = t₂) :
    PathSample.linkRegime (extractHyper θ₁) i j t₁
      = PathSample.linkRegime (extractHyper θ₂) i j t₂ := by
  unfold PathSample.linkRegime PathSample.linkSwRate extractHyper extractHyperCoord; dsimp only
  rw [hne _ h1, hne _ h2, ht]

theorem unitUniform_Iio_le_fp (p : ℝ) : unitUniform (Set.Iio p) ≤ ENNReal.ofReal p := by
  unfold unitUniform
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    inv_one, one_mul]
  calc volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio p)
      ≤ volume (Set.Ioo (0 : ℝ) p) := measure_mono fun x hx => ⟨hx.1.1, hx.2⟩
    _ = ENNReal.ofReal p := by rw [Real.volume_Ioo, sub_zero]

theorem hasLaw_unified_hyperCoord (c : HyperCoord H R) :
    HasLaw (fun p : UnifiedSpace H R => p.1 c) (hyperCoordLaw c) unifiedMeasure := by
  have h1 : HasLaw (fun p : UnifiedSpace H R => p.1) hyperMeasure unifiedMeasure :=
    ⟨measurable_fst.aemeasurable, by
      unfold unifiedMeasure; rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact (hasLaw_hyperCoord_fp c).comp h1

theorem hasLaw_unified_dynCoord (c : DynCoord H R) :
    HasLaw (fun p : UnifiedSpace H R => p.2 c) (dynCoordLaw c) unifiedMeasure := by
  have h1 : HasLaw (fun p : UnifiedSpace H R => p.2) dynMeasure unifiedMeasure :=
    ⟨measurable_snd.aemeasurable, by
      unfold unifiedMeasure; rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  exact (hasLaw_dynCoord_fp c).comp h1

theorem lintegral_unified_fst {f : HyperSpace H R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : UnifiedSpace H R, f p.1 ∂unifiedMeasure = ∫⁻ θ : HyperSpace H R, f θ ∂hyperMeasure := by
  unfold unifiedMeasure
  rw [lintegral_prod (f := fun p : UnifiedSpace H R => f p.1) (hf.comp measurable_fst).aemeasurable]
  simp [measure_univ]

/-- Reusable full-prior upper bound on `c * exp (μ + a * xiPairNet θ i j)` on `UnifiedSpace H R`. -/
private theorem d_lintegral_unified_xiPairNet_le (i j : H) {c μ a : ℝ} (hc : 0 ≤ c) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (c * Real.exp (μ + a * PathSample.xiPairNet (extractHyper p.1) i j)) ∂unifiedMeasure
      ≤ ENNReal.ofReal (c * 2 * Real.exp (μ + a ^ 2 / 2)) := by
  rw [lintegral_unified_fst (f := fun θ : HyperSpace H R =>
      ENNReal.ofReal (c * Real.exp (μ + a * PathSample.xiPairNet (extractHyper θ) i j)))
    (by have := d_measurable_xiPairNet (R := R) i j; fun_prop)]
  have h0 : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (c * Real.exp (μ + a * PathSample.xiPairNet (extractHyper θ) i j))
        = ENNReal.ofReal (c * Real.exp μ)
          * ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j)) := fun θ => by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  simp_rw [h0]
  rw [lintegral_const_mul _ (by have := d_measurable_xiPairNet (R := R) i j; fun_prop)]
  calc ENNReal.ofReal (c * Real.exp μ)
        * ∫⁻ θ, ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j))
            ∂hyperMeasure
      ≤ ENNReal.ofReal (c * Real.exp μ) * ENNReal.ofReal (2 * Real.exp (a ^ 2 / 2)) := by
        gcongr; exact lintegral_exp_xiPairNet_le i j a
    _ = ENNReal.ofReal (c * 2 * Real.exp (μ + a ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [show c * Real.exp μ * (2 * Real.exp (a ^ 2 / 2))
          = c * 2 * (Real.exp μ * Real.exp (a ^ 2 / 2)) by ring, ← Real.exp_add]

/-- **Master single-coordinate independence on `UnifiedSpace H R` (hyper coordinate):**
any measurable `f : UnifiedSpace H R → β` that does not depend on `p.1 c₀` is independent of
`p ↦ p.1 c₀` under `unifiedMeasure`. -/
theorem indepFun_unified_hyperCoord {β : Type*} [MeasurableSpace β] (c₀ : HyperCoord H R)
    (hv : Nonempty c₀.Val) {f : UnifiedSpace H R → β} (hf : Measurable f)
    (hind : ∀ θ₁ θ₂ ω, (∀ c ≠ c₀, θ₁ c = θ₂ c) → f (θ₁, ω) = f (θ₂, ω)) :
    IndepFun f (fun p : UnifiedSpace H R => p.1 c₀) unifiedMeasure := by
  classical
  let P : HyperCoord H R → Prop := fun c => c = c₀
  let U₁ := (c : {c : HyperCoord H R // P c}) → c.1.Val
  let U₂ := (c : {c : HyperCoord H R // ¬ P c}) → c.1.Val
  let e := splitPiEquiv P (fun c : HyperCoord H R => c.Val)
  let μ₁ : Measure U₁ := Measure.infinitePi fun c => hyperCoordLaw c.1
  let μ₂ : Measure U₂ := Measure.infinitePi fun c => hyperCoordLaw c.1
  have hmp : MeasurePreserving e hyperMeasure (μ₁.prod μ₂) :=
    measurePreserving_splitPiEquiv P (hyperCoordLaw (H := H) (R := R))
  have hmp_e : MeasurePreserving (fun p : UnifiedSpace H R => (e p.1, p.2))
      unifiedMeasure ((μ₁.prod μ₂).prod dynMeasure) :=
    hmp.prod (MeasurePreserving.id dynMeasure)
  let v₀ : c₀.Val := Classical.choice hv
  let u₀ : U₁ := fun c => c.2 ▸ v₀
  let g : U₂ × DynSpace H R → β := fun q => f (e.symm (u₀, q.1), q.2)
  have hg_m : Measurable g :=
    hf.comp ((e.symm.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)
  have hf_eq : f = fun p : UnifiedSpace H R => g ((e p.1).2, p.2) := by
    funext ⟨θ, ω⟩
    refine hind θ (e.symm (u₀, (e θ).2)) ω fun c hc => ?_
    have h1 : e.symm (u₀, (e θ).2) c = (e θ).2 ⟨c, hc⟩ := dite_eq_right hc
    rw [h1]; rfl
  have hc_eq : (fun p : UnifiedSpace H R => p.1 c₀)
      = (fun u : U₁ => u ⟨c₀, rfl⟩) ∘ (fun p => (e p.1).1) := rfl
  have hind_pair : IndepFun (fun p : UnifiedSpace H R => ((e p.1).2, p.2))
      (fun p : UnifiedSpace H R => (e p.1).1) unifiedMeasure := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hS : MeasurableSet {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A ∧ q.1.1 ∈ B} :=
      (hA.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).inter
        (hB.preimage (measurable_fst.comp measurable_fst))
    have hSA : MeasurableSet {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A} :=
      hA.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hSB : MeasurableSet {q : (U₁ × U₂) × DynSpace H R | q.1.1 ∈ B} :=
      hB.preimage (measurable_fst.comp measurable_fst)
    have hpre : (fun p : UnifiedSpace H R => ((e p.1).2, p.2)) ⁻¹' A
          ∩ (fun p : UnifiedSpace H R => (e p.1).1) ⁻¹' B
        = (fun p : UnifiedSpace H R => (e p.1, p.2)) ⁻¹'
            {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A ∧ q.1.1 ∈ B} := rfl
    have hpreA : (fun p : UnifiedSpace H R => ((e p.1).2, p.2)) ⁻¹' A
        = (fun p : UnifiedSpace H R => (e p.1, p.2)) ⁻¹'
            {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A} := rfl
    have hpreB : (fun p : UnifiedSpace H R => (e p.1).1) ⁻¹' B
        = (fun p : UnifiedSpace H R => (e p.1, p.2)) ⁻¹'
            {q : (U₁ × U₂) × DynSpace H R | q.1.1 ∈ B} := rfl
    rw [hpre, hpreA, hpreB, hmp_e.measure_preimage hS.nullMeasurableSet,
      hmp_e.measure_preimage hSA.nullMeasurableSet, hmp_e.measure_preimage hSB.nullMeasurableSet,
      Measure.prod_apply hS, Measure.prod_apply hSA, Measure.prod_apply hSB]
    have hsec : ∀ u : U₁ × U₂,
        dynMeasure (Prod.mk u ⁻¹' {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A ∧ q.1.1 ∈ B})
          = Set.indicator B (fun _ => (1 : ℝ≥0∞)) u.1
              * dynMeasure (Prod.mk u.2 ⁻¹' A) := fun u => by
      by_cases hu : u.1 ∈ B
      · rw [Set.indicator_of_mem hu, one_mul]; congr 1; ext ω; simp [hu]
      · rw [Set.indicator_of_notMem hu, zero_mul]
        have he : Prod.mk u ⁻¹'
            {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A ∧ q.1.1 ∈ B} = ∅ := by
          ext ω; simp [hu]
        rw [he, measure_empty]
    have hsecA : ∀ u : U₁ × U₂,
        dynMeasure (Prod.mk u ⁻¹' {q : (U₁ × U₂) × DynSpace H R | (q.1.2, q.2) ∈ A})
          = dynMeasure (Prod.mk u.2 ⁻¹' A) := fun _ => rfl
    have hsecB : ∀ u : U₁ × U₂,
        dynMeasure (Prod.mk u ⁻¹' {q : (U₁ × U₂) × DynSpace H R | q.1.1 ∈ B})
          = Set.indicator B (fun _ => (1 : ℝ≥0∞)) u.1 := fun u => by
      by_cases hu : u.1 ∈ B
      · rw [Set.indicator_of_mem hu]
        have he : Prod.mk u ⁻¹' {q : (U₁ × U₂) × DynSpace H R | q.1.1 ∈ B} = Set.univ := by
          ext ω; simp [hu]
        rw [he, measure_univ]
      · rw [Set.indicator_of_notMem hu]
        have he : Prod.mk u ⁻¹' {q : (U₁ × U₂) × DynSpace H R | q.1.1 ∈ B} = ∅ := by
          ext ω; simp [hu]
        rw [he, measure_empty]
    simp_rw [hsec, hsecA, hsecB]
    have hm1 : Measurable fun u₁ : U₁ => Set.indicator B (fun _ => (1 : ℝ≥0∞)) u₁ :=
      measurable_const.indicator hB
    have hm2 : Measurable fun u₂ : U₂ => dynMeasure (Prod.mk u₂ ⁻¹' A) :=
      measurable_measure_prodMk_left hA
    rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable,
      lintegral_prod (f := fun u : U₁ × U₂ => dynMeasure (Prod.mk u.2 ⁻¹' A))
        (hm2.comp measurable_snd).aemeasurable,
      lintegral_prod (f := fun u : U₁ × U₂ => Set.indicator B (fun _ => (1 : ℝ≥0∞)) u.1)
        (hm1.comp measurable_fst).aemeasurable]
    simp [measure_univ, mul_comm]
  rw [hf_eq, hc_eq]
  exact hind_pair.comp hg_m (measurable_pi_apply (⟨c₀, rfl⟩ : {c : HyperCoord H R // P c}))

/-- **Master single-coordinate independence on `UnifiedSpace H R` (dynamic coordinate):**
any measurable `f : UnifiedSpace H R → β` that does not depend on `p.2 d₀` is independent of
`p ↦ p.2 d₀` under `unifiedMeasure`. -/
theorem indepFun_unified_dynCoord {β : Type*} [MeasurableSpace β] (d₀ : DynCoord H R)
    (hv : Nonempty d₀.Val) {f : UnifiedSpace H R → β} (hf : Measurable f)
    (hind : ∀ θ ω₁ ω₂, (∀ d ≠ d₀, ω₁ d = ω₂ d) → f (θ, ω₁) = f (θ, ω₂)) :
    IndepFun f (fun p : UnifiedSpace H R => p.2 d₀) unifiedMeasure := by
  classical
  let P : DynCoord H R → Prop := fun d => d = d₀
  let U₁ := (d : {d : DynCoord H R // P d}) → d.1.Val
  let U₂ := (d : {d : DynCoord H R // ¬ P d}) → d.1.Val
  let e := splitPiEquiv P (fun d : DynCoord H R => d.Val)
  let μ₁ : Measure U₁ := Measure.infinitePi fun d => dynCoordLaw d.1
  let μ₂ : Measure U₂ := Measure.infinitePi fun d => dynCoordLaw d.1
  have hmp : MeasurePreserving e dynMeasure (μ₁.prod μ₂) :=
    measurePreserving_splitPiEquiv P (dynCoordLaw (H := H) (R := R))
  have hmp_e : MeasurePreserving (fun p : UnifiedSpace H R => (p.1, e p.2))
      unifiedMeasure (hyperMeasure.prod (μ₁.prod μ₂)) :=
    (MeasurePreserving.id hyperMeasure).prod hmp
  let v₀ : d₀.Val := Classical.choice hv
  let u₀ : U₁ := fun d => d.2 ▸ v₀
  let g : HyperSpace H R × U₂ → β := fun q => f (q.1, e.symm (u₀, q.2))
  have hg_m : Measurable g :=
    hf.comp (measurable_fst.prodMk
      (e.symm.measurable.comp (measurable_const.prodMk measurable_snd)))
  have hf_eq : f = fun p : UnifiedSpace H R => g (p.1, (e p.2).2) := by
    funext ⟨θ, ω⟩
    refine hind θ ω (e.symm (u₀, (e ω).2)) fun d hd => ?_
    have h1 : e.symm (u₀, (e ω).2) d = (e ω).2 ⟨d, hd⟩ := dite_eq_right hd
    rw [h1]; rfl
  have hd_eq : (fun p : UnifiedSpace H R => p.2 d₀)
      = (fun u : U₁ => u ⟨d₀, rfl⟩) ∘ (fun p => (e p.2).1) := rfl
  have hind_pair : IndepFun (fun p : UnifiedSpace H R => (p.1, (e p.2).2))
      (fun p : UnifiedSpace H R => (e p.2).1) unifiedMeasure := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hS : MeasurableSet {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A ∧ q.2.1 ∈ B} :=
      (hA.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).inter
        (hB.preimage (measurable_fst.comp measurable_snd))
    have hSA : MeasurableSet {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A} :=
      hA.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hSB : MeasurableSet {q : HyperSpace H R × (U₁ × U₂) | q.2.1 ∈ B} :=
      hB.preimage (measurable_fst.comp measurable_snd)
    have hpre : (fun p : UnifiedSpace H R => (p.1, (e p.2).2)) ⁻¹' A
          ∩ (fun p : UnifiedSpace H R => (e p.2).1) ⁻¹' B
        = (fun p : UnifiedSpace H R => (p.1, e p.2)) ⁻¹'
            {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A ∧ q.2.1 ∈ B} := rfl
    have hpreA : (fun p : UnifiedSpace H R => (p.1, (e p.2).2)) ⁻¹' A
        = (fun p : UnifiedSpace H R => (p.1, e p.2)) ⁻¹'
            {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A} := rfl
    have hpreB : (fun p : UnifiedSpace H R => (e p.2).1) ⁻¹' B
        = (fun p : UnifiedSpace H R => (p.1, e p.2)) ⁻¹'
            {q : HyperSpace H R × (U₁ × U₂) | q.2.1 ∈ B} := rfl
    rw [hpre, hpreA, hpreB, hmp_e.measure_preimage hS.nullMeasurableSet,
      hmp_e.measure_preimage hSA.nullMeasurableSet, hmp_e.measure_preimage hSB.nullMeasurableSet,
      Measure.prod_apply hS, Measure.prod_apply hSA, Measure.prod_apply hSB]
    have hsec : ∀ θ : HyperSpace H R,
        (μ₁.prod μ₂) (Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) |
            (q.1, q.2.2) ∈ A ∧ q.2.1 ∈ B})
          = μ₁ B * μ₂ (Prod.mk θ ⁻¹' A) := fun θ => by
      have hset : Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A ∧ q.2.1 ∈ B}
          = B ×ˢ (Prod.mk θ ⁻¹' A) := by ext ⟨u₁, u₂⟩; simp [and_comm]
      rw [hset, Measure.prod_prod]
    have hsecA : ∀ θ : HyperSpace H R,
        (μ₁.prod μ₂) (Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A})
          = μ₂ (Prod.mk θ ⁻¹' A) := fun θ => by
      have hset : Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) | (q.1, q.2.2) ∈ A}
          = Set.univ ×ˢ (Prod.mk θ ⁻¹' A) := by ext ⟨u₁, u₂⟩; simp
      rw [hset, Measure.prod_prod, measure_univ, one_mul]
    have hsecB : ∀ θ : HyperSpace H R,
        (μ₁.prod μ₂) (Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) | q.2.1 ∈ B})
          = μ₁ B := fun θ => by
      have hset : Prod.mk θ ⁻¹' {q : HyperSpace H R × (U₁ × U₂) | q.2.1 ∈ B}
          = B ×ˢ Set.univ := by ext ⟨u₁, u₂⟩; simp
      rw [hset, Measure.prod_prod, measure_univ, mul_one]
    simp_rw [hsec, hsecA, hsecB]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left hA),
      lintegral_const, measure_univ, mul_one, mul_comm]
  rw [hf_eq, hd_eq]
  exact hind_pair.comp hg_m (measurable_pi_apply (⟨d₀, rfl⟩ : {d : DynCoord H R // P d}))

/-- Joint measurability of `hostRegime θ h (τ p)` for any measurable random time `τ`. -/
theorem fp_measurable_hostRegime (h : H) {τ : UnifiedSpace H R → Time} (hτ : Measurable τ) :
    Measurable fun p : UnifiedSpace H R => PathSample.hostRegime (extractHyper p.1) h (τ p) := by
  have hsw : Measurable fun p : UnifiedSpace H R => p.1 (.swHostCells h) :=
    (measurable_pi_apply (HyperCoord.swHostCells h : HyperCoord H R)).comp measurable_fst
  have hlam : Measurable fun p : UnifiedSpace H R =>
      PathSample.hostSwRate (extractHyper p.1) h := by
    unfold PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    exact (((measurable_pi_apply (HyperCoord.swHostRateG h : HyperCoord H R)).comp
      measurable_fst).const_mul _).const_add _ |>.exp
  exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp (hsw.prodMk (hlam.mul hτ)))

/-- Joint measurability of `linkRegime θ i j (τ p)` for any measurable random time `τ`. -/
theorem fp_measurable_linkRegime (i j : H) {τ : UnifiedSpace H R → Time} (hτ : Measurable τ) :
    Measurable fun p : UnifiedSpace H R => PathSample.linkRegime (extractHyper p.1) i j (τ p) := by
  have hsw : Measurable fun p : UnifiedSpace H R => p.1 (.swLinkCells i j) :=
    (measurable_pi_apply (HyperCoord.swLinkCells i j : HyperCoord H R)).comp measurable_fst
  have hlam : Measurable fun p : UnifiedSpace H R =>
      PathSample.linkSwRate (extractHyper p.1) i j := by
    unfold PathSample.linkSwRate PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    exact (((measurable_pi_apply (HyperCoord.swLinkRateG i j : HyperCoord H R)).comp
      measurable_fst).const_mul _).const_add _ |>.exp
  exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp (hsw.prodMk (hlam.mul hτ)))

set_option linter.concreteInstances false in
/-- Joint measurability of `targetRegime θ (τ p)` for any measurable random time `τ`. -/
theorem fp_measurable_targetRegime [WorldPrior ℝ] {τ : UnifiedSpace H R → Time} (hτ : Measurable τ) :
    Measurable fun p : UnifiedSpace H R => PathSample.targetRegime (extractHyper p.1) (τ p) := by
  have hsw : Measurable fun p : UnifiedSpace H R => p.1 .swTargetCells :=
    (measurable_pi_apply (HyperCoord.swTargetCells : HyperCoord H R)).comp measurable_fst
  have hlam : Measurable fun p : UnifiedSpace H R =>
      PathSample.targetSwRate (extractHyper p.1) := by
    unfold PathSample.targetSwRate PathSample.logNorm extractHyper extractHyperCoord; dsimp only
    exact (((measurable_pi_apply (HyperCoord.swTargetRateG : HyperCoord H R)).comp
      measurable_fst).const_mul _).const_add _ |>.exp
  exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp (hsw.prodMk (hlam.mul hτ)))

/-- Cast-free helper: integrate `A p * exp (b * eval (M p) (p.1 (c (M p))))` when each
`eval m (p.1 (c m))` has law `gaussianReal 0 1` and `(A, M)` does not depend on `p.1 (c m)`. -/
theorem lintegral_unified_regimeExp_eq {c : ℤ → HyperCoord H R}
    (eval : ∀ m, (c m).Val → ℝ) (hval_m : ∀ m, Measurable (eval m))
    (hv : ∀ m, Nonempty (c m).Val)
    (hLaw : ∀ m, (hyperCoordLaw (c m)).map (eval m) = gaussianReal 0 1)
    {A : UnifiedSpace H R → ℝ≥0∞} {M : UnifiedSpace H R → ℤ}
    (hA : Measurable A) (hM : Measurable M)
    (hind : ∀ m θ₁ θ₂ ω, (∀ k ≠ c m, θ₁ k = θ₂ k) →
      (A (θ₁, ω), M (θ₁, ω)) = (A (θ₂, ω), M (θ₂, ω))) (b : ℝ) :
    ∫⁻ p : UnifiedSpace H R,
        A p * ENNReal.ofReal (Real.exp (b * eval (M p) (p.1 (c (M p))))) ∂unifiedMeasure
      = (∫⁻ p : UnifiedSpace H R, A p ∂unifiedMeasure)
          * ENNReal.ofReal (Real.exp (b ^ 2 / 2)) := by
  let Z : ℤ → UnifiedSpace H R → ℝ := fun m p => eval m (p.1 (c m))
  have hZ_m : ∀ m, Measurable (Z m) := fun m =>
    (hval_m m).comp ((measurable_pi_apply (c m)).comp measurable_fst)
  have hZ_law : ∀ m, HasLaw (Z m) (gaussianReal 0 1) unifiedMeasure := fun m => by
    refine ⟨(hZ_m m).aemeasurable, ?_⟩
    have hm : Measurable fun p : UnifiedSpace H R => p.1 (c m) :=
      (measurable_pi_apply (c m)).comp measurable_fst
    have h1 := hasLaw_unified_hyperCoord (c m)
    change unifiedMeasure.map ((eval m) ∘ fun p : UnifiedSpace H R => p.1 (c m)) = gaussianReal 0 1
    rw [← Measure.map_map (hval_m m) hm, h1.map_eq, hLaw m]
  have hZ_ind : ∀ m, IndepFun (fun p => (A p, M p)) (Z m) unifiedMeasure := fun m =>
    (indepFun_unified_hyperCoord (c m) (hv m) (hA.prodMk hM) (hind m)).comp
      measurable_id (hval_m m)
  rw [lintegral_regimeCoord (F := fun z => ENNReal.ofReal (Real.exp (b * z)))
    hA hM hZ_m hZ_law hZ_ind (by fun_prop)]
  congr 1
  have hG : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact lintegral_exp_of_hasLaw_gaussian hG b

/-- Helper: measurable evaluation of a `ℤ`-indexed real hyper-coordinate at a measurable random
index `M : UnifiedSpace H R → ℤ`. -/
private theorem measurable_hyperRegimeEval {Z : ℤ → HyperSpace H R → ℝ}
    (hZ : ∀ m, Measurable (Z m)) {M : UnifiedSpace H R → ℤ} (hM : Measurable M) :
    Measurable fun p : UnifiedSpace H R => Z (M p) p.1 :=
  (measurable_from_prod_countable_right (f := fun q : ℤ × HyperSpace H R => Z q.1 q.2) hZ).comp
    (hM.prodMk measurable_fst)

end CoreDelaysHelpers

section NonCoxLoss

theorem unified_dropProb_envelope (i j : H) {rel : UnifiedSpace H R → Time}
    (hrel_m : Measurable rel)
    (hrel_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 26 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω)) :
    ∃ f : UnifiedSpace H R → ℝ, Measurable f ∧
      (∀ p, PathSample.dropProbAt (extractHyper p.1) i j (rel p) ≤ f p) ∧
      (∀ p p', p.1 = p'.1 → rel p = rel p' → f p = f p') ∧
      (∫⁻ p, ENNReal.ofReal (f p) ∂unifiedMeasure) ≤ ENNReal.ofReal fpDropProbCap := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.linkRegime (extractHyper p.1) i j (rel p)
  have hM_m : Measurable M := fp_measurable_linkRegime i j hrel_m
  let pCap : UnifiedSpace H R → ℝ := fun p =>
    Real.exp (-23 / 2 + 3 * PathSample.xiPairNet (extractHyper p.1) i j
      + (4 / 5) * p.1 (.linkRegimeParam i j 26 (M p)))
  have hdp_le : ∀ p, PathSample.dropProbAt (extractHyper p.1) i j (rel p) ≤ pCap p := fun p => by
    unfold PathSample.dropProbAt pCap M
    have hst := sigmoid_mul_tanh_le_one
      ((1 / 2) * (extractHyper p.1) (.linkRegimeParam i j 27
        (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
      (PathSample.linkGP (extractHyper p.1) i j 6 (rel p))
    refine (sigmoid_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    have hg : (extractHyper p.1) (.linkRegimeParam i j 26
        (PathSample.linkRegime (extractHyper p.1) i j (rel p)))
      = p.1 (.linkRegimeParam i j 26 (PathSample.linkRegime (extractHyper p.1) i j (rel p))) := rfl
    rw [hg]; prior_values; linarith
  have hpCap_m : Measurable pCap := by
    have hxi := d_measurable_xiPairNet_u (R := R) i j
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.linkRegimeParam i j 26 m))
      (fun m => measurable_pi_apply (HyperCoord.linkRegimeParam i j 26 m : HyperCoord H R)) hM_m
    exact (((hxi.const_mul (3 : ℝ)).const_add (-23 / 2 : ℝ)).add (hg.const_mul (4 / 5 : ℝ))).exp
  refine ⟨pCap, hpCap_m, hdp_le, ?_, ?_⟩
  · intro p p' hθ ht
    dsimp only [pCap, M]
    rw [hθ, ht]
  calc (∫⁻ p, ENNReal.ofReal (pCap p) ∂unifiedMeasure)
    = ∫⁻ p, ENNReal.ofReal (1 * Real.exp (-23 / 2
            + 3 * PathSample.xiPairNet (extractHyper p.1) i j))
          * ENNReal.ofReal (Real.exp ((4 / 5) * p.1 (.linkRegimeParam i j 26 (M p))))
          ∂unifiedMeasure := by
        refine lintegral_congr fun p => ?_
        dsimp only [pCap]; rw [one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    _ = (∫⁻ p, ENNReal.ofReal (1 * Real.exp (-23 / 2
            + 3 * PathSample.xiPairNet (extractHyper p.1) i j)) ∂unifiedMeasure)
          * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) ^ 2 / 2)) :=
        lintegral_unified_regimeExp_eq (c := fun m => .linkRegimeParam i j 26 m)
          (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
          (by have := d_measurable_xiPairNet_u (R := R) i j; fun_prop) hM_m
          (fun m θ₁ θ₂ ω hne => Prod.ext
            (by rw [xiPairNet_eq_of_ne (by simp) (by simp) (by simp) hne])
            (linkRegime_eq_of_ne (by simp) (by simp) hne (hrel_noG m θ₁ θ₂ ω hne))) (4 / 5)
    _ ≤ ENNReal.ofReal (1 * 2 * Real.exp (-23 / 2 + (3 : ℝ) ^ 2 / 2))
          * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) ^ 2 / 2)) := by
        gcongr; exact d_lintegral_unified_xiPairNet_le i j zero_le_one
    _ = ENNReal.ofReal fpDropProbCap := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold fpDropProbCap; rw [one_mul, mul_assoc, ← Real.exp_add]

/-! ## Five failed MAC attempts at a measurable release time -/

/-- Weighted Young-inequality exponential bound for `sigmoid`: for any `p ∈ (0, 1)` and `x : ℝ`,
`sigmoid x ≤ p ^ p * (1 - p) ^ (1 - p) * Real.exp (p * x)`. -/
theorem sigmoid_le_young_exp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    sigmoid x ≤ p ^ p * (1 - p) ^ (1 - p) * Real.exp (p * x) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hgm := Real.geom_mean_le_arith_mean2_weighted h1p.le hp0.le
    (inv_nonneg.mpr h1p.le) (mul_nonneg (inv_nonneg.mpr hp0.le) (Real.exp_pos (-x)).le)
    (by ring : (1 - p) + p = 1)
  have hmul : (1 - p) * (1 - p)⁻¹ + p * (p⁻¹ * Real.exp (-x)) = 1 + Real.exp (-x) := by
    rw [mul_inv_cancel₀ h1p.ne', ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]
  rw [hmul, Real.mul_rpow (inv_nonneg.mpr hp0.le) (Real.exp_pos (-x)).le,
    ← Real.exp_mul, Real.inv_rpow h1p.le, Real.inv_rpow hp0.le] at hgm
  have hpos : 0 < (1 - p) ^ (1 - p)⁻¹ * (p ^ p⁻¹ * Real.exp (-x * p)) := by
    -- avoid typo: use direct rpow positivity
    positivity
  have hlhs_pos : 0 < ((1 - p) ^ (1 - p))⁻¹ * ((p ^ p)⁻¹ * Real.exp (-x * p)) := by positivity
  have hinv := inv_anti₀ hlhs_pos hgm
  unfold sigmoid
  refine hinv.trans_eq ?_
  rw [mul_inv, mul_inv, inv_inv, inv_inv, ← Real.exp_neg]
  ring_nf

/-- Elementary Young bound `sigmoid x ^ 5 ≤ (256 / 3125) * exp x` for all `x : ℝ` (no `rpow`!). -/
theorem sigmoid_pow_five_le_exp (x : ℝ) : sigmoid x ^ 5 ≤ (256 / 3125) * Real.exp x := by
  have h1 := sigmoid_le_young_exp (p := 1 / 5) (by norm_num) (by norm_num) x
  have h5 := pow_le_pow_left₀ (sigmoid_pos x).le h1 5
  refine h5.trans_eq ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 5),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 - 1 / 5),
    ← Real.exp_natCast_mul]
  have he1 : (1 / 5 : ℝ) ^ ((1 / 5 : ℝ) * (5 : ℕ)) = 1 / 5 := by
    rw [show (1 / 5 : ℝ) * (5 : ℕ) = 1 by norm_num, Real.rpow_one]
  have he4 : (1 - 1 / 5 : ℝ) ^ ((1 - 1 / 5 : ℝ) * (5 : ℕ)) = 256 / 625 := by
    rw [show (1 - 1 / 5 : ℝ) * (5 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hex : (5 : ℕ) * (1 / 5 * x) = x := by push_cast; ring
  rw [he1, he4, hex]; ring

private theorem sigmoid_mono {a b : ℝ} (h : a ≤ b) : sigmoid a ≤ sigmoid b := by
  unfold sigmoid
  have hpos : (0 : ℝ) < 1 + Real.exp (-b) := by positivity
  exact inv_anti₀ hpos (by linarith [Real.exp_le_exp.mpr (neg_le_neg h)])

theorem unified_macExhaust_envelope (i j : H) {rel ct : UnifiedSpace H R → Time}
    (hrel_m : Measurable rel)
    (hrel_noG : ∀ m θ₁ θ₂ ω, (∀ c ≠ .linkRegimeParam i j 28 m, θ₁ c = θ₂ c) →
      rel (θ₁, ω) = rel (θ₂, ω)) :
    ∃ f : UnifiedSpace H R → ℝ, Measurable f ∧
      (∀ p, PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^ 5 ≤ f p) ∧
      (∀ p p', p.1 = p'.1 → rel p = rel p' → f p = f p') ∧
      (∫⁻ p, ENNReal.ofReal (f p) ∂unifiedMeasure) ≤ ENNReal.ofReal fpMacExhaustCap := by
  let M : UnifiedSpace H R → ℤ := fun p => PathSample.linkRegime (extractHyper p.1) i j (rel p)
  have hM_m : Measurable M := fp_measurable_linkRegime i j hrel_m
  let pCap : UnifiedSpace H R → ℝ := fun p =>
    (3 / 5 : ℝ) ^ 5 * (256 / 3125) * Real.exp (-16 / 5 + 5 / 6
      + 2 * PathSample.xiPairNet (extractHyper p.1) i j
      + (1 / 2) * p.1 (.linkRegimeParam i j 28 (M p)))
  have hmf_le : ∀ p, PathSample.macFailProb (extractHyper p.1) i j (rel p) (ct p) 0 0 ^ 5
      ≤ pCap p := fun p => by
    unfold PathSample.macFailProb pCap M
    have h0 : ¬ (0 : Time) < 0 := lt_irrefl 0
    simp only [mul_zero, h0, ↓reduceIte, add_zero]
    prior_values
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have ht1 : Real.tanh (PathSample.linkGP (extractHyper p.1) i j 6 (rel p)) ≤ 1 :=
      (abs_le.mp (Streaming.abs_tanh_lt_one _).le).2
    have ht2 : Real.tanh (PathSample.chGP (extractHyper p.1) (ct p)) ≤ 1 :=
      (abs_le.mp (Streaming.abs_tanh_lt_one _).le).2
    have hg : (extractHyper p.1) (.linkRegimeParam i j 28
        (PathSample.linkRegime (extractHyper p.1) i j (rel p)))
      = p.1 (.linkRegimeParam i j 28 (PathSample.linkRegime (extractHyper p.1) i j (rel p))) := rfl
    have hsig_le : sigmoid ((-16 / 5 + 2 * PathSample.xiPairNet (extractHyper p.1) i j
          + (1 / 2) * (extractHyper p.1) (.linkRegimeParam i j 28
              (PathSample.linkRegime (extractHyper p.1) i j (rel p))))
          + (1 / 2) * Real.tanh (PathSample.linkGP (extractHyper p.1) i j 6 (rel p))
          + (1 / 3) * Real.tanh (PathSample.chGP (extractHyper p.1) (ct p)))
        ≤ sigmoid (-16 / 5 + 5 / 6 + 2 * PathSample.xiPairNet (extractHyper p.1) i j
          + (1 / 2) * p.1 (.linkRegimeParam i j 28
              (PathSample.linkRegime (extractHyper p.1) i j (rel p)))) := by
      refine sigmoid_mono ?_; rw [hg]; linarith
    exact (pow_le_pow_left₀ (sigmoid_pos _).le hsig_le 5).trans (sigmoid_pow_five_le_exp _)
  have hpCap_m : Measurable pCap := by
    have hxi := d_measurable_xiPairNet_u (R := R) i j
    have hg := measurable_hyperRegimeEval (Z := fun m θ => θ (.linkRegimeParam i j 28 m))
      (fun m => measurable_pi_apply (HyperCoord.linkRegimeParam i j 28 m : HyperCoord H R)) hM_m
    exact ((((hxi.const_mul (2 : ℝ)).const_add (-16 / 5 + 5 / 6 : ℝ)).add
      (hg.const_mul (1 / 2 : ℝ))).exp).const_mul _
  refine ⟨pCap, hpCap_m, hmf_le, ?_, ?_⟩
  · intro p p' hθ ht
    dsimp only [pCap, M]
    rw [hθ, ht]
  calc (∫⁻ p, ENNReal.ofReal (pCap p) ∂unifiedMeasure)
    = ∫⁻ p, ENNReal.ofReal ((3 / 5 : ℝ) ^ 5 * (256 / 3125) * Real.exp (-16 / 5 + 5 / 6
            + 2 * PathSample.xiPairNet (extractHyper p.1) i j))
          * ENNReal.ofReal (Real.exp ((1 / 2) * p.1 (.linkRegimeParam i j 28 (M p))))
          ∂unifiedMeasure := by
        refine lintegral_congr fun p => ?_
        dsimp only [pCap]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [Real.exp_add (-16 / 5 + 5 / 6 + 2 * PathSample.xiPairNet (extractHyper p.1) i j)]
        ring
    _ = (∫⁻ p, ENNReal.ofReal ((3 / 5 : ℝ) ^ 5 * (256 / 3125) * Real.exp (-16 / 5 + 5 / 6
            + 2 * PathSample.xiPairNet (extractHyper p.1) i j)) ∂unifiedMeasure)
          * ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) ^ 2 / 2)) :=
        lintegral_unified_regimeExp_eq (c := fun m => .linkRegimeParam i j 28 m)
          (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
          (by have := d_measurable_xiPairNet_u (R := R) i j; fun_prop) hM_m
          (fun m θ₁ θ₂ ω hne => Prod.ext
            (by rw [xiPairNet_eq_of_ne (by simp) (by simp) (by simp) hne])
            (linkRegime_eq_of_ne (by simp) (by simp) hne (hrel_noG m θ₁ θ₂ ω hne))) (1 / 2)
    _ ≤ ENNReal.ofReal ((3 / 5 : ℝ) ^ 5 * (256 / 3125) * 2
            * Real.exp (-16 / 5 + 5 / 6 + (2 : ℝ) ^ 2 / 2))
          * ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) ^ 2 / 2)) := by
        gcongr; exact d_lintegral_unified_xiPairNet_le i j (by positivity)
    _ = ENNReal.ofReal fpMacExhaustCap := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold fpMacExhaustCap; rw [mul_assoc, ← Real.exp_add]

end NonCoxLoss

section DeviceWanderTarget

/-- **Full-prior `targetSwRate` exact expectation** (`= fpTargetSwRateMean ≈ 0.00275 / s`). -/
theorem unified_targetSwRate_lintegral_eq :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ)) ∂hyperMeasure
      = ENNReal.ofReal fpTargetSwRateMean := by
  have hrew : ∀ θ : HyperSpace H R, ENNReal.ofReal (PathSample.targetSwRate (extractHyper θ))
      = ENNReal.ofReal (1 / 600) * ENNReal.ofReal (Real.exp (1 * θ .swTargetRateG)) := fun θ => by
    unfold PathSample.targetSwRate PathSample.logNorm
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; change Real.exp (Real.log (1 / 600) + 1 * θ .swTargetRateG) = _
    rw [Real.exp_add (Real.log _), Real.exp_log (by norm_num)]
  simp_rw [hrew]
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp .swTargetRateG) 1,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; unfold fpTargetSwRateMean; norm_num

end DeviceWanderTarget

end Unisono.Solutions.Adaptive.Unified
