/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedWindowBound
public import Unisono.Solutions.Adaptive.UnifiedStarBound

/-!
# Conditional Slice Measures, Gap-Based Window Ceilings, and Slice Baseline Lower Bounds

Generalizes the window-split cost ceiling and baseline lower-bound barriers from the full prior
`unifiedMeasure` to **any positive-mass Borel hyperparameter slice** `E ⊆ HyperSpace H R`
(`sliceMeasure E = ((hyperMeasure E)⁻¹ • hyperMeasure.restrict E).prod dynMeasure`):

1. **Conditional hyperparameter slice measures (`Section 1`):**
   - `hyperSliceMeasure E`, `sliceMeasure E`, probability measure instances, `sliceMeasure_univ`,
     and `ae_sliceMeasure_of_ae_unifiedMeasure`.
   - `TargetBaseIndependent E`: slices that leave `targetRegimeParam 0 m` unconstrained (including
     `Set.univ`, all four `UnifiedRegimes` slices `wiredLanSlice`, `hybridSlice`, `wifiSlice`,
     `congestedWifiSlice`, and any finite cylinder on non-target-base coordinates).
   - `measurePreserving_splitTargetEquiv_slice` and all-order target moments
     `unifiedWorld_accruedFrames_target_pow_lintegral_prod_le`.
2. **Zero-floor gap-based window-split ceiling (`Section 2`):**
   - `unifiedSolution_accruedOutputs_missed_le_of_gaps`: pointwise missed-sample bound
     `exp (2κ) * mutes + C_gap * resumeGaps` (eliminating the `(exp (2κ) - 1 + u) * rOut` floor!).
   - `unifiedGapWindowCeiling`, `unifiedSolution_avgExpectedCost_le_gapWindow_prod`,
     `unifiedSolution_avgExpectedCost_le_gapWindow_slice`, and
     `unifiedSolution_avgExpectedCost_le_gapWindow`.
3. **Slice baseline lower bounds (`Section 3`):**
   - `prod_silence_leastExpectedCost_ge` / `slice_silence_leastExpectedCost_ge` (`Silence`),
   - `prod_targetBlind_leastExpectedCost_ge` / `slice_targetBlind_leastExpectedCost_ge`
     (`TargetBlind` / `FixedDelay`),
   - `staticSlice_star_leastExpectedCost_ge` / `staticSlice_star_leastExpectedCost_ge_of_forall`
     (`Star`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (pairOf)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Conditional Hyperparameter Slice Measures and `TargetBaseIndependent` -/

section SliceMeasures

/-- Conditional probability measure on `HyperSpace H R` restricted to a Borel slice `E`. -/
def hyperSliceMeasure (E : Set (HyperSpace H R)) : Measure (HyperSpace H R) :=
  (hyperMeasure E)⁻¹ • hyperMeasure.restrict E

/-- Conditional probability measure on `UnifiedSpace H R` given hyperparameter event `θ ∈ E`. -/
def sliceMeasure (E : Set (HyperSpace H R)) : Measure (UnifiedSpace H R) :=
  (hyperSliceMeasure E).prod dynMeasure

theorem isProbabilityMeasure_hyperSliceMeasure {E : Set (HyperSpace H R)}
    (hpos : 0 < hyperMeasure E) : IsProbabilityMeasure (hyperSliceMeasure E) where
  measure_univ := by
    unfold hyperSliceMeasure
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)

theorem isProbabilityMeasure_sliceMeasure {E : Set (HyperSpace H R)}
    (hpos : 0 < hyperMeasure E) : IsProbabilityMeasure (sliceMeasure E) := by
  have := isProbabilityMeasure_hyperSliceMeasure hpos
  unfold sliceMeasure
  infer_instance

theorem sliceMeasure_univ :
    sliceMeasure (Set.univ : Set (HyperSpace H R)) = unifiedMeasure := by
  unfold sliceMeasure hyperSliceMeasure unifiedMeasure
  rw [measure_univ, inv_one, one_smul, Measure.restrict_univ]

theorem sliceMeasure_apply_le (E : Set (HyperSpace H R))
    (S : Set (UnifiedSpace H R)) :
    sliceMeasure E S ≤ (hyperMeasure E)⁻¹ * unifiedMeasure S := by
  unfold sliceMeasure hyperSliceMeasure unifiedMeasure
  have h1 : ((hyperMeasure E)⁻¹ • hyperMeasure.restrict E).prod (dynMeasure (H := H) (R := R))
      = (hyperMeasure E)⁻¹ • (hyperMeasure.restrict E).prod (dynMeasure (H := H) (R := R)) := by
    ext A hA
    rw [smul_apply, smul_eq_mul, Measure.prod_apply hA, Measure.prod_apply hA,
      lintegral_smul_measure, smul_eq_mul]
  rw [h1, smul_apply, smul_eq_mul]
  refine mul_le_mul_right ?_ _
  have hle : (hyperMeasure.restrict E).prod (dynMeasure (H := H) (R := R))
      ≤ hyperMeasure.prod (dynMeasure (H := H) (R := R)) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  exact Measure.le_iff'.mp hle S

theorem ae_sliceMeasure_of_ae_unifiedMeasure (E : Set (HyperSpace H R))
    {P : UnifiedSpace H R → Prop} (hP : ∀ᵐ p ∂unifiedMeasure, P p) :
    ∀ᵐ p ∂sliceMeasure E, P p := by
  rw [ae_iff] at hP ⊢
  have hle := sliceMeasure_apply_le E {p | ¬ P p}
  rw [hP, mul_zero] at hle
  exact le_antisymm hle zero_le

/-- Measure-preserving factorization of a probability measure `μ_h` on `HyperSpace H R` into
independent `targetBaseMeasure` and a non-target-hyperparameter probability measure `μ_nth`. -/
def HasIndepTargetBase (μ_h : Measure (HyperSpace H R)) : Prop :=
  ∃ μ_nth : Measure (NonTargetHyperSpace H R),
    IsProbabilityMeasure μ_nth
    ∧ Measure.map (splitPiEquiv (isTargetBaseCoord (H := H) (R := R))
        (HyperCoord.Val (H := H) (R := R))) μ_h
      = targetBaseMeasure.prod μ_nth

/-- A Borel hyperparameter slice `E ⊆ HyperSpace H R` is `TargetBaseIndependent` when it is the
pullback of a measurable set `E' ⊆ NonTargetHyperSpace H R` (leaving `targetRegimeParam 0 m`
completely unconstrained). -/
def TargetBaseIndependent (E : Set (HyperSpace H R)) : Prop :=
  ∃ E' : Set (NonTargetHyperSpace H R),
    MeasurableSet E'
    ∧ E = (splitPiEquiv (isTargetBaseCoord (H := H) (R := R))
        (HyperCoord.Val (H := H) (R := R))) ⁻¹' (Set.univ ×ˢ E')

theorem TargetBaseIndependent.measurableSet {E : Set (HyperSpace H R)}
    (hE : TargetBaseIndependent E) : MeasurableSet E := by
  obtain ⟨E', hE'_m, rfl⟩ := hE
  exact (MeasurableSet.univ.prod hE'_m).preimage (splitPiEquiv _ _).measurable

theorem targetBaseIndependent_univ :
    TargetBaseIndependent (Set.univ : Set (HyperSpace H R)) :=
  ⟨Set.univ, MeasurableSet.univ, by ext θ; simp⟩

theorem targetBaseIndependent_inter {E₁ E₂ : Set (HyperSpace H R)}
    (h₁ : TargetBaseIndependent E₁) (h₂ : TargetBaseIndependent E₂) :
    TargetBaseIndependent (E₁ ∩ E₂) := by
  obtain ⟨A₁, hA₁, rfl⟩ := h₁
  obtain ⟨A₂, hA₂, rfl⟩ := h₂
  refine ⟨A₁ ∩ A₂, hA₁.inter hA₂, ?_⟩
  ext θ; simp

theorem targetBaseIndependent_iInter {ι : Type*} [Countable ι] {E : ι → Set (HyperSpace H R)}
    (hE : ∀ i, TargetBaseIndependent (E i)) :
    TargetBaseIndependent (⋂ i, E i) := by
  choose A hAm hAeq using hE
  refine ⟨⋂ i, A i, MeasurableSet.iInter hAm, ?_⟩
  ext θ
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
  constructor
  · intro h i; have hi := h i; rw [hAeq i] at hi; exact hi.2
  · intro h i; rw [hAeq i]; exact ⟨trivial, h i⟩

theorem targetBaseIndependent_coord {c : HyperCoord H R} (hc : ¬ isTargetBaseCoord c)
    {A : Set c.Val} (hA : MeasurableSet A) :
    TargetBaseIndependent {θ : HyperSpace H R | θ c ∈ A} := by
  let c' : {c : HyperCoord H R // ¬ isTargetBaseCoord c} := ⟨c, hc⟩
  refine ⟨{y : NonTargetHyperSpace H R | y c' ∈ A},
    hA.preimage (measurable_pi_apply c'), ?_⟩
  ext θ
  simp [splitPiEquiv, c']

theorem targetBaseIndependent_macroRegimeSlice [Fintype H] [DecidableEq H]
    (gLo gHi hNetLo hNetHi hOsLo hOsHi chLo chHi rLo rHi rttLo rttHi spLo spHi : ℝ) :
    TargetBaseIndependent (macroRegimeSlice (H := H) (R := R)
      gLo gHi hNetLo hNetHi hOsLo hOsHi chLo chHi rLo rHi rttLo rttHi spLo spHi) := by
  have heq : macroRegimeSlice (H := H) (R := R)
      gLo gHi hNetLo hNetHi hOsLo hOsHi chLo chHi rLo rHi rttLo rttHi spLo spHi
      = {θ | θ .xiGlobalNet ∈ Set.Icc gLo gHi}
        ∩ (⋂ h : H, {θ | θ (.xiHostNet h) ∈ Set.Icc hNetLo hNetHi})
        ∩ (⋂ h : H, {θ | θ (.xiHostOs h) ∈ Set.Icc hOsLo hOsHi})
        ∩ {θ | θ .xiChannel ∈ Set.Icc chLo chHi}
        ∩ (⋂ z : HostPair H, {θ | θ (.xiPairRoute z) ∈ Set.Icc rLo rHi})
        ∩ (⋂ z : HostPair H, {θ | θ (.pairBaseRttG z) ∈ Set.Icc rttLo rttHi})
        ∩ (⋂ z : HostPair H, {θ | θ (.pairSplitSpreadG z) ∈ Set.Icc spLo spHi}) := by
    ext θ; simp [macroRegimeSlice, and_assoc]
  rw [heq]
  refine targetBaseIndependent_inter (targetBaseIndependent_inter (targetBaseIndependent_inter
    (targetBaseIndependent_inter (targetBaseIndependent_inter (targetBaseIndependent_inter ?_ ?_)
      ?_) ?_) ?_) ?_) ?_
  · exact targetBaseIndependent_coord (c := .xiGlobalNet) (by simp [isTargetBaseCoord])
      measurableSet_Icc
  · exact targetBaseIndependent_iInter fun h =>
      targetBaseIndependent_coord (c := .xiHostNet h) (by simp [isTargetBaseCoord])
        measurableSet_Icc
  · exact targetBaseIndependent_iInter fun h =>
      targetBaseIndependent_coord (c := .xiHostOs h) (by simp [isTargetBaseCoord])
        measurableSet_Icc
  · exact targetBaseIndependent_coord (c := .xiChannel) (by simp [isTargetBaseCoord])
      measurableSet_Icc
  · exact targetBaseIndependent_iInter fun z =>
      targetBaseIndependent_coord (c := .xiPairRoute z) (by simp [isTargetBaseCoord])
        measurableSet_Icc
  · exact targetBaseIndependent_iInter fun z =>
      targetBaseIndependent_coord (c := .pairBaseRttG z) (by simp [isTargetBaseCoord])
        measurableSet_Icc
  · exact targetBaseIndependent_iInter fun z =>
      targetBaseIndependent_coord (c := .pairSplitSpreadG z) (by simp [isTargetBaseCoord])
        measurableSet_Icc

theorem targetBaseIndependent_wiredLanSlice [Fintype H] [DecidableEq H] :
    TargetBaseIndependent (wiredLanSlice (H := H) (R := R)) :=
  targetBaseIndependent_macroRegimeSlice _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem targetBaseIndependent_hybridSlice [Fintype H] [DecidableEq H] :
    TargetBaseIndependent (hybridSlice (H := H) (R := R)) :=
  targetBaseIndependent_macroRegimeSlice _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem targetBaseIndependent_wifiSlice [Fintype H] [DecidableEq H] :
    TargetBaseIndependent (wifiSlice (H := H) (R := R)) :=
  targetBaseIndependent_macroRegimeSlice _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem targetBaseIndependent_congestedWifiSlice [Fintype H] [DecidableEq H] :
    TargetBaseIndependent (congestedWifiSlice (H := H) (R := R)) :=
  targetBaseIndependent_macroRegimeSlice _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Every positive-mass `TargetBaseIndependent` slice `E` preserves exact `targetBaseMeasure`
independence! -/
theorem hasIndepTargetBase_hyperSliceMeasure {E : Set (HyperSpace H R)}
    (hE : TargetBaseIndependent E) (hpos : 0 < hyperMeasure E) :
    HasIndepTargetBase (hyperSliceMeasure E) := by
  obtain ⟨E', hE'_m, rfl⟩ := hE
  set e := splitPiEquiv (isTargetBaseCoord (H := H) (R := R)) (HyperCoord.Val (H := H) (R := R))
  have hmp : MeasurePreserving e hyperMeasure (targetBaseMeasure.prod nonTargetHyperMeasure) :=
    measurePreserving_splitPiEquiv (isTargetBaseCoord (H := H) (R := R))
      (hyperCoordLaw (H := H) (R := R))
  have hmeas_eq : hyperMeasure (e ⁻¹' (Set.univ ×ˢ E')) = nonTargetHyperMeasure E' := by
    rw [hmp.measure_preimage (MeasurableSet.univ.prod hE'_m).nullMeasurableSet,
      Measure.prod_prod, measure_univ, one_mul]
  have hpos' : 0 < nonTargetHyperMeasure E' := hmeas_eq ▸ hpos
  let μ_nth : Measure (NonTargetHyperSpace H R) :=
    (nonTargetHyperMeasure E')⁻¹ • nonTargetHyperMeasure.restrict E'
  have hprob_nth : IsProbabilityMeasure μ_nth := ⟨by
    dsimp only [μ_nth]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hpos'.ne' (measure_ne_top _ _)⟩
  refine ⟨μ_nth, hprob_nth, ?_⟩
  ext A hA
  rw [Measure.map_apply e.measurable hA]
  unfold hyperSliceMeasure
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (hA.preimage e.measurable),
    ← Set.preimage_inter, hmeas_eq,
    hmp.measure_preimage (hA.inter (MeasurableSet.univ.prod hE'_m)).nullMeasurableSet,
    Measure.prod_apply hA, Measure.prod_apply (hA.inter (MeasurableSet.univ.prod hE'_m))]
  have hsec : ∀ tb : TargetBaseSpace H R,
      nonTargetHyperMeasure (Prod.mk tb ⁻¹' (A ∩ (Set.univ ×ˢ E')))
        = (nonTargetHyperMeasure.restrict E') (Prod.mk tb ⁻¹' A) := fun tb => by
    have hpre : Prod.mk tb ⁻¹' (A ∩ (Set.univ ×ˢ E')) = (Prod.mk tb ⁻¹' A) ∩ E' := by
      ext y; simp
    rw [hpre, Measure.restrict_apply (hA.preimage measurable_prodMk_left)]
  simp_rw [hsec]
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hpos'.ne')]
  refine lintegral_congr fun tb => ?_
  dsimp only [μ_nth]
  rw [smul_apply, smul_eq_mul]

theorem hasIndepTargetBase_hyperMeasure :
    HasIndepTargetBase (hyperMeasure (H := H) (R := R)) :=
  ⟨nonTargetHyperMeasure, inferInstance,
    (measurePreserving_splitPiEquiv (isTargetBaseCoord (H := H) (R := R))
      (hyperCoordLaw (H := H) (R := R))).map_eq⟩

theorem measurePreserving_splitTargetEquiv_prod {μ_h : Measure (HyperSpace H R)}
    [IsProbabilityMeasure μ_h] {μ_nth : Measure (NonTargetHyperSpace H R)}
    [IsProbabilityMeasure μ_nth]
    (hmap : Measure.map (splitPiEquiv (isTargetBaseCoord (H := H) (R := R))
        (HyperCoord.Val (H := H) (R := R))) μ_h
      = targetBaseMeasure.prod μ_nth) :
    MeasurePreserving (splitTargetEquiv (H := H) (R := R)) (μ_h.prod dynMeasure)
      (targetBaseMeasure.prod (μ_nth.prod dynMeasure)) := by
  have h1 : MeasurePreserving (splitPiEquiv (isTargetBaseCoord (H := H) (R := R))
      (HyperCoord.Val (H := H) (R := R))) μ_h (targetBaseMeasure.prod μ_nth) :=
    ⟨(splitPiEquiv _ _).measurable, hmap⟩
  have h2 := h1.prod (MeasurePreserving.id (dynMeasure (H := H) (R := R)))
  exact (MeasureTheory.measurePreserving_prodAssoc
    (targetBaseMeasure (H := H) (R := R)) μ_nth (dynMeasure (H := H) (R := R))).comp h2

/-- **All-order time-uniform target moments under ANY target-base-independent measure
`μ_h.prod dynMeasure`:** identical closed-form bound `unifiedTargetPowMoment k * (T + exp κ / rate)`
as under `unifiedMeasure`. -/
theorem unifiedWorld_accruedFrames_target_pow_lintegral_prod_le [DecidableEq H]
    (dep : Deployment H R) {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    (hind : HasIndepTargetBase μ_h) (k : ℕ) (T : Time) :
    ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ k)) T
        ∂(μ_h.prod dynMeasure)
      ≤ ENNReal.ofReal (unifiedTargetPowMoment k)
          * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
  obtain ⟨μ_nth, hprob_nth, hmap⟩ := hind
  set μ_nt : Measure (NonTargetSpace H R) := μ_nth.prod dynMeasure
  have : IsProbabilityMeasure μ_nt := inferInstance
  have hmp := measurePreserving_splitTargetEquiv_prod hmap
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ k)) T
      ≤ ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
          ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
            + ((k : ℝ) * (7 / 20)) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1)
                ((unifiedWorld dep p).source.capture n)))))
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
        else 0 := fun p => by
    unfold World.accruedFrames
    refine tsum_le_tsum fun n => ?_
    split_ifs with hlt
    · gcongr
      refine ENNReal.ofReal_le_ofReal ?_
      set t := (unifiedWorld dep p).source.capture n
      have hpos := PathSample.targetLatencyAt_pos (extractHyper p.1) t
      have hbase : PathSample.targetLatencyAt (extractHyper p.1) t
          ≤ Real.exp ((Real.log (1 / 20) + 1 / 2)
            + (7 / 20) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1) t))) := by
        unfold PathSample.targetLatencyAt PathSample.logNorm
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hgp : |PathSample.targetGP (extractHyper p.1) t| ≤ 1 := by
          unfold PathSample.targetGP
          exact abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ t
        have hs0 := sigmoid_pos (extractHyper p.1 (.targetRegimeParam 1
          (PathSample.targetRegime (extractHyper p.1) t)))
        have hs1 := sigmoid_lt_one (extractHyper p.1 (.targetRegimeParam 1
          (PathSample.targetRegime (extractHyper p.1) t)))
        have h1 := (abs_le.mp hgp).2
        have hmul : (1 / 2 : ℝ) * sigmoid (extractHyper p.1 (.targetRegimeParam 1
              (PathSample.targetRegime (extractHyper p.1) t)))
            * PathSample.targetGP (extractHyper p.1) t ≤ 1 / 2 := by nlinarith
        change Real.log (1 / 20) + 7 / 20 * p.1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper p.1) t)) + _ ≤ _
        linarith
      have hpow := pow_le_pow_left₀ hpos.le hbase k
      have hexpk : Real.exp ((Real.log (1 / 20) + 1 / 2)
            + (7 / 20) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1) t))) ^ k
          = Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
            + ((k : ℝ) * (7 / 20)) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1) t))) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      exact hpow.trans_eq hexpk
    · exact le_rfl
  let G : TargetBaseSpace H R × NonTargetSpace H R → ℝ≥0∞ := fun q =>
    let p0 := splitTargetEquiv.symm (zeroTargetBase, q.2)
    let w0 := unifiedWorld dep p0
    ∑' n : ℕ, if w0.source.capture n < T then
      ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
        + ((k : ℝ) * (7 / 20)) * q.1 ⟨.targetRegimeParam 0
          (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩))
        * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
    else 0
  have hG_eq : ∀ p : UnifiedSpace H R,
      (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
        ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
          + ((k : ℝ) * (7 / 20)) * p.1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper p.1)
              ((unifiedWorld dep p).source.capture n)))))
          * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
            - (unifiedWorld dep p).source.capture n)
      else 0) = G (splitTargetEquiv p) := fun p => by
    set q := splitTargetEquiv p
    set p0 := splitTargetEquiv.symm (zeroTargetBase, q.2)
    have hps : p = splitTargetEquiv.symm (q.1, q.2) := (splitTargetEquiv.symm_apply_apply p).symm
    have hsame := unifiedWorld_sameExceptTarget dep q.1 zeroTargetBase q.2
    have hcap_eq : ∀ n, (unifiedWorld dep p).source.capture n
        = (unifiedWorld dep p0).source.capture n := fun n => by
      rw [hps]; exact congrFun (congrArg CaptureDevice.capture hsame.source) n
    have hreg_eq : ∀ t, PathSample.targetRegime (extractHyper p.1) t
        = PathSample.targetRegime (extractHyper p0.1) t := fun t => by
      unfold PathSample.targetRegime PathSample.targetSwRate
      have h1 : extractHyper p.1 .swTargetCells = extractHyper p0.1 .swTargetCells := by
        rw [hps]; rfl
      have h2 : extractHyper p.1 .swTargetRateG = extractHyper p0.1 .swTargetRateG := by
        rw [hps]; rfl
      rw [h1, h2]
    dsimp only [G]
    refine tsum_congr fun n => ?_
    rw [hcap_eq n, hcap_eq (n + 1), hreg_eq]
    split_ifs
    · congr 4
    · rfl
  have hG_meas_slice : ∀ rem : NonTargetSpace H R, ∀ n : ℕ,
      Measurable fun tb : TargetBaseSpace H R =>
        let p0 := splitTargetEquiv.symm (zeroTargetBase, rem)
        let w0 := unifiedWorld dep p0
        if w0.source.capture n < T then
          ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
            + ((k : ℝ) * (7 / 20)) * tb ⟨.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩))
            * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
        else 0 := fun rem n => by
    dsimp only
    split_ifs
    · exact ((Real.continuous_exp.comp (continuous_const.add
        (continuous_const.mul continuous_id))).measurable.comp
        (measurable_pi_apply _)).ennreal_ofReal.mul measurable_const
    · exact measurable_const
  have hG_meas : Measurable G := by
    have hEq : G = (fun p : UnifiedSpace H R =>
        ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
          ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
            + ((k : ℝ) * (7 / 20)) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1)
                ((unifiedWorld dep p).source.capture n)))))
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
        else 0) ∘ splitTargetEquiv.symm := funext fun q => by
      have h1 := hG_eq (splitTargetEquiv.symm q)
      rw [splitTargetEquiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hEq]
    have hmaj : Measurable fun p : UnifiedSpace H R =>
        ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
          ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
            + ((k : ℝ) * (7 / 20)) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1)
                ((unifiedWorld dep p).source.capture n)))))
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
        else 0 := by
      have hts : ∀ f : ℕ → UnifiedSpace H R → ℝ≥0∞,
          (fun p => ∑' n, f n p) = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s, f n p :=
        fun _ => funext fun _ => tsum_eq_iSup_sum
      rw [hts]
      refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
      have hc0 := (unifiedWorld_measurableWorld dep).capture n
      have hc1 := (unifiedWorld_measurableWorld dep).capture (n + 1)
      have hreg_m : Measurable fun p : UnifiedSpace H R =>
          PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n) := by
        unfold PathSample.targetRegime PathSample.targetSwRate PathSample.logNorm regimeIdx
        have hsw : Measurable fun p : UnifiedSpace H R =>
            Real.exp (Real.log (1 / 600) + 1 * p.1 .swTargetRateG)
              * (unifiedWorld dep p).source.capture n :=
          (Real.continuous_exp.comp (continuous_const.add
            (continuous_const.mul continuous_id))).measurable.comp
              ((measurable_pi_apply HyperCoord.swTargetRateG).comp measurable_fst) |>.mul hc0
        have hpath : Measurable fun q : (UnifiedSpace H R) × Time =>
            (extractHyper q.1.1 .swTargetCells) q.2 := by
          have hm1 : Measurable fun q : (UnifiedSpace H R) × Time =>
              (q.1.1 .swTargetCells, q.2) :=
            ((measurable_pi_apply HyperCoord.swTargetCells).comp
              (measurable_fst.comp measurable_fst)).prodMk measurable_snd
          exact Unisono.Spec.UnifiedWorld.measurable_pausedPath_uncurry.comp hm1
        exact Int.measurable_floor.comp (hpath.comp (measurable_id.prodMk hsw))
      have hparam_m : Measurable fun p : UnifiedSpace H R =>
          p.1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper p.1)
              ((unifiedWorld dep p).source.capture n))) := by
        have hpair : Measurable fun q : ℤ × UnifiedSpace H R =>
            q.2.1 (.targetRegimeParam 0 q.1) :=
          measurable_from_prod_countable_right fun m =>
            (measurable_pi_apply (HyperCoord.targetRegimeParam 0 m)).comp measurable_fst
        exact hpair.comp (hreg_m.prodMk measurable_id)
      exact Measurable.ite (measurableSet_lt hc0 measurable_const)
        (((Real.continuous_exp.comp (continuous_const.add
          (continuous_const.mul continuous_id))).measurable.comp hparam_m).ennreal_ofReal.mul
          (hc1.sub hc0).ennreal_ofReal) measurable_const
    exact hmaj.comp splitTargetEquiv.symm.measurable
  have hmgf_tb : ∀ m : ℤ,
      ∫⁻ tb : TargetBaseSpace H R,
          ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
            + ((k : ℝ) * (7 / 20)) * tb ⟨.targetRegimeParam 0 m, trivial⟩))
          ∂targetBaseMeasure
        = ENNReal.ofReal (unifiedTargetPowMoment k) := fun m => by
    let c0 : {c : HyperCoord H R // isTargetBaseCoord c} := ⟨.targetRegimeParam 0 m, trivial⟩
    have hlaw : Measure.map (fun tb : TargetBaseSpace H R => tb c0)
        targetBaseMeasure = gaussianReal 0 1 := by
      unfold targetBaseMeasure
      exact (measurePreserving_eval_infinitePi _ c0).map_eq
    set f : ℝ → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2) + ((k : ℝ) * (7 / 20)) * x))
    have hfm : Measurable f := by unfold f; fun_prop
    have hmap' := lintegral_map hfm (measurable_pi_apply c0) (μ := targetBaseMeasure)
    rw [hlaw] at hmap'
    rw [← hmap']
    have hrew : ∀ x : ℝ, f x = ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)))
        * ENNReal.ofReal (Real.exp (((k : ℝ) * (7 / 20)) * x)) := fun x => by
      dsimp only [f]
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint : Integrable (fun x : ℝ => Real.exp (((k : ℝ) * (7 / 20)) * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    have hval := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) ((k : ℝ) * (7 / 20))
    unfold mgf at hval
    simp only [NNReal.coe_one, zero_mul, zero_add, one_mul, id_eq] at hval
    rw [hval, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    rfl
  have hinner : ∀ rem : NonTargetSpace H R,
      ∫⁻ tb : TargetBaseSpace H R, G (tb, rem) ∂targetBaseMeasure
        ≤ ENNReal.ofReal (unifiedTargetPowMoment k)
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := fun rem => by
    set p0 := splitTargetEquiv.symm (zeroTargetBase, rem)
    set w0 := unifiedWorld dep p0
    dsimp only [G]
    rw [lintegral_tsum fun n => (hG_meas_slice rem n).aemeasurable]
    calc ∑' n : ℕ, ∫⁻ tb : TargetBaseSpace H R,
            (if w0.source.capture n < T then
              ENNReal.ofReal (Real.exp ((k : ℝ) * (Real.log (1 / 20) + 1 / 2)
                + ((k : ℝ) * (7 / 20)) * tb ⟨.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩))
                * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
            else 0) ∂targetBaseMeasure
        = ∑' n : ℕ, ENNReal.ofReal (unifiedTargetPowMoment k)
            * (if w0.source.capture n < T then
                ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n) else 0) := by
            refine tsum_congr fun n => ?_
            split_ifs
            · rw [lintegral_mul_const _ (by
                  exact ((Real.continuous_exp.comp (continuous_const.add
                    (continuous_const.mul continuous_id))).measurable.comp
                    (measurable_pi_apply _)).ennreal_ofReal), hmgf_tb]
            · simp
      _ = ENNReal.ofReal (unifiedTargetPowMoment k)
            * ∑' n : ℕ, (if w0.source.capture n < T then
                ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n) else 0) :=
            ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (unifiedTargetPowMoment k)
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
            gcongr; exact unifiedWorld_frameSpan_le dep p0 T
  calc ∫⁻ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedFrames
            (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ k)) T
          ∂(μ_h.prod dynMeasure)
      ≤ ∫⁻ p : UnifiedSpace H R, G (splitTargetEquiv p) ∂(μ_h.prod dynMeasure) :=
          lintegral_mono fun p => (hpt p).trans_eq (hG_eq p)
    _ = ∫⁻ q : TargetBaseSpace H R × NonTargetSpace H R, G q ∂(targetBaseMeasure.prod μ_nt) := by
          rw [← hmp.map_eq, lintegral_map hG_meas splitTargetEquiv.measurable]
    _ = ∫⁻ rem : NonTargetSpace H R, (∫⁻ tb : TargetBaseSpace H R, G (tb, rem) ∂targetBaseMeasure)
          ∂μ_nt := MeasureTheory.lintegral_prod_symm G hG_meas.aemeasurable
    _ ≤ ∫⁻ _rem : NonTargetSpace H R,
          (ENNReal.ofReal (unifiedTargetPowMoment k)
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)) ∂μ_nt :=
          lintegral_mono hinner
    _ = ENNReal.ofReal (unifiedTargetPowMoment k)
          * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
          rw [lintegral_const, measure_univ, mul_one]

end SliceMeasures

/-! ## Section 2: Zero-Floor Gap-Based Window-Split Cost Ceiling on `μ_h.prod dynMeasure` -/

section GapWindowCeiling

variable [DecidableEq H]

/-- Indicator of a `none → some` resume-gap transition at output sample `k`. -/
def resumeGapAt (plays : ℕ → Option ℝ) (k : ℕ) : ℝ≥0∞ :=
  if (plays k).isSome ∧ 0 < k ∧ plays (k - 1) = none then 1 else 0

/-- **Zero-floor pointwise missed-sample bound for `unifiedSolution` on `UnifiedWorld`:**
directly converts `unifiedSolution_sum_missedAt_le_of_gaps` into an `accruedOutputs` inequality
with ZERO `(exp (2κ) - 1 + u) * rOut` floor and ZERO additive constant. -/
theorem unifiedSolution_accruedOutputs_missed_le_of_gaps (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 ≤ adaptTime)
    (ermWindow : ℕ) (p : UnifiedSpace H R) (T : Time) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    let Cgap := 2 + dep.rate * Real.exp maxClockLogRate
      * (2 * L + 2 * (Real.exp maxClockLogRate / dep.rate))
    w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate))
          * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
        + ENNReal.ofReal Cgap
          * w.accruedOutputs (fun r k => resumeGapAt (plays r) k) T := by
  dsimp only
  set w := unifiedWorld dep p
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set plays := σ.plays w lookahead
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set Cgap : ℝ := 2 + dep.rate * Real.exp maxClockLogRate
    * (2 * L + 2 * (Real.exp maxClockLogRate / dep.rate))
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha ermWindow
  have hCgap_nn : 0 ≤ Cgap := by
    have := dep.rate_pos; positivity
  unfold World.accruedOutputs
  conv_rhs =>
    rw [mul_left_comm (ENNReal.ofReal (Real.exp (2 * maxClockLogRate))),
      mul_left_comm (ENNReal.ofReal Cgap), ← mul_add,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
  set K := speakerSampleCount dep p r T
  have hiff : ∀ k : ℕ, (w.speaker r).out k < T ↔ k < K := fun k => by
    constructor
    · intro hlt
      by_contra hge
      have hle : K ≤ k := not_lt.mp hge
      have hspec : T ≤ (w.speaker r).out K := Nat.find_spec (exists_out_ge dep p r T)
      have hmono : (w.speaker r).out K ≤ (w.speaker r).out k :=
        (w.speaker r).out_strictMono.monotone hle
      linarith
    · intro hlt
      exact not_le.mp (Nat.find_min (exists_out_ge dep p r T) hlt)
  have hts_eq : ∀ f : ℕ → ℝ≥0∞,
      (∑' k : ℕ, if (w.speaker r).out k < T then f k else 0) = ∑ k ∈ Finset.range K, f k := by
    intro f
    rw [tsum_eq_sum (s := Finset.range K) (fun k hk => by
      have hnot : ¬ (w.speaker r).out k < T := by
        rw [hiff]; exact Finset.mem_range.not.mp hk
      simp [hnot])]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_left ((hiff k).mpr (Finset.mem_range.mp hk))]
  rw [hts_eq, hts_eq, hts_eq]
  have hsum_miss : ∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ≥0∞)
      = ENNReal.ofReal (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
    exact Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_natCast _).symm
  have hsum_none : ∑ k ∈ Finset.range K, (if plays r k = none then (1 : ℝ≥0∞) else 0)
      = ENNReal.ofReal (((Finset.range K).filter fun k => plays r k = none).card : ℝ) := by
    rw [ENNReal.ofReal_natCast, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have hsum_gap : ∑ k ∈ Finset.range K, resumeGapAt (plays r) k
      = ENNReal.ofReal (((Finset.range K).filter fun k =>
          (plays r k).isSome ∧ 0 < k ∧ plays r (k - 1) = none).card : ℝ) := by
    unfold resumeGapAt
    rw [ENNReal.ofReal_natCast, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [hsum_miss, hsum_none, hsum_gap,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hCgap_nn,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (unifiedSolution_sum_missedAt_le_of_gaps dep lookahead c hu0 hu1 ha ermWindow p r K)

/-- **Zero-floor gap-based window-split cost ceiling on `UnifiedWorld` (or any slice `E`):**
uses `unifiedSolution_accruedOutputs_missed_le_of_gaps` so the `c.missed` cost vanishes linearly
with `(μ, lamGap)` (ZERO `(exp (2κ) - 1 + u) * rOut` floor!). -/
def unifiedGapWindowCeiling (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ)
    (M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ) : ℝ≥0∞ :=
  let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  let e2 := Real.exp (2 * maxClockLogRate)
  let Cgap := 2 + rOut * (2 * L + 2 * (Real.exp maxClockLogRate / dep.rate))
  (c.sync : ℝ≥0∞) * ENNReal.ofReal (S_good + e2 * p_bad * (2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal (L_good + unifiedTargetPowMoment 1 + e2 * p_bad * L)
    + (c.tracking : ℝ≥0∞)
        * ENNReal.ofReal (T_good + e2 * p_bad * (2 * L ^ 2)
          + 2 * Real.sqrt (e2 * p_bad * unifiedTargetPowMoment 4))
    + (c.roughness : ℝ≥0∞)
        * ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate) * P_rate
          + 200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * M_lip
          + unifiedJumpRoughCap dep u * lamDisc)
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal (e2 * μ * rOut + Cgap * lamGap)
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal lamDisc

omit [DecidableEq H] in
theorem unifiedGapWindowCeiling_lt_top (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ)
    (M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ) :
    unifiedGapWindowCeiling dep lookahead c u adaptTime ermWindow
        M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc < ⊤ := by
  unfold unifiedGapWindowCeiling
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

private theorem badFrames_span_lintegral_prod_le (dep : Deployment H R)
    {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    {GoodFrame : ℕ → UnifiedSpace H R → Prop}
    (hmG : ∀ n, MeasurableSet {p | GoodFrame n p})
    {p_bad : ℝ} (hp0 : 0 ≤ p_bad)
    (hbad : ∀ n, (μ_h.prod dynMeasure) {p | ¬ GoodFrame n p} ≤ ENNReal.ofReal p_bad)
    {T : Time} (hT : 0 ≤ T) :
    ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p) T
        ∂(μ_h.prod dynMeasure)
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * p_bad) * ENNReal.ofReal T
        + ENNReal.ofReal (2 * Real.exp maxClockLogRate * p_bad / dep.rate) := by
  set N : ℕ := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ + 1
  have hrp : 0 < dep.rate := dep.rate_pos
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames
        (fun n => Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p) T
      ≤ ∑ n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p := fun p => by
    unfold World.accruedFrames
    have hsupp : ∀ n : ℕ, n ∉ Finset.range N →
        (if (unifiedWorld dep p).source.capture n < T then
          Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
        else 0) = 0 := fun n hn => by
      rw [Finset.mem_range, not_lt] at hn
      have hge : ¬ (unifiedWorld dep p).source.capture n < T := fun hlt => by
        have hbd := unifiedWorld_capture_lt_bound dep p hlt
        have hN : dep.rate * Real.exp maxClockLogRate * T ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [hge]
    rw [tsum_eq_sum hsupp]
    refine Finset.sum_le_sum fun n _ => ?_
    have hdt : (unifiedWorld dep p).source.capture (n + 1) - (unifiedWorld dep p).source.capture n
        ≤ Real.exp maxClockLogRate / dep.rate := by
      have h := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
      have hc : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
      rw [hc, mul_one_div] at h; exact h
    by_cases hG : GoodFrame n p
    · have hind : Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p = 0 :=
        Set.indicator_of_notMem (by simp [hG]) _
      simp [hind]
    · have hind : Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p = 1 :=
        Set.indicator_of_mem hG _
      rw [hind, mul_one, one_mul]
      split_ifs
      · exact ENNReal.ofReal_le_ofReal hdt
      · exact zero_le
  calc ∫⁻ p, (unifiedWorld dep p).accruedFrames
          (fun n => Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p) T
          ∂(μ_h.prod dynMeasure)
      ≤ ∫⁻ p, (∑ n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p)
          ∂(μ_h.prod dynMeasure) := lintegral_mono hpt
    _ = ∑ n ∈ Finset.range N, ∫⁻ p,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p
          ∂(μ_h.prod dynMeasure) :=
          lintegral_finsetSum _ fun n _ =>
            measurable_const.mul (measurable_const.indicator (hmG n).compl)
    _ = ∑ n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            * (μ_h.prod dynMeasure) {q | ¬ GoodFrame n q} := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; exact lintegral_indicator_one (hmG n).compl
    _ ≤ ∑ _n ∈ Finset.range N,
          ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * ENNReal.ofReal p_bad :=
          Finset.sum_le_sum fun n _ => mul_le_mul_right (hbad n) _
    _ = (N : ℝ≥0∞)
          * (ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) * ENNReal.ofReal p_bad) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) * p_bad) * ENNReal.ofReal T
          + ENNReal.ofReal (2 * Real.exp maxClockLogRate * p_bad / dep.rate) := by
          have hN_le : (N : ℝ) ≤ dep.rate * Real.exp maxClockLogRate * T + 2 := by
            have h1 := (Nat.ceil_lt_add_one (show 0 ≤ dep.rate * Real.exp maxClockLogRate * T by
              positivity)).le
            have h2 : (N : ℝ) = (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ : ℝ) + 1 := by
              dsimp only [N]; push_cast; rfl
            linarith
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (N : ℝ) * (Real.exp maxClockLogRate / dep.rate * p_bad)
              ≤ (dep.rate * Real.exp maxClockLogRate * T + 2)
                  * (Real.exp maxClockLogRate / dep.rate * p_bad) :=
                mul_le_mul_of_nonneg_right hN_le (by positivity)
            _ = Real.exp (2 * maxClockLogRate) * p_bad * T
                  + 2 * Real.exp maxClockLogRate * p_bad / dep.rate := by
                rw [show 2 * maxClockLogRate = maxClockLogRate + maxClockLogRate by ring,
                  Real.exp_add]
                field_simp [hrp.ne']

/-- **Zero-floor gap-based window-split cost ceiling under ANY target-base-independent measure
`μ_h.prod dynMeasure`:** unifies full-prior `unifiedMeasure` and every positive-mass hyperparameter
slice `sliceMeasure E` while eliminating the `(exp (2κ) - 1 + u) * rOut` floor in `c.missed`! -/
theorem unifiedSolution_avgExpectedCost_le_gapWindow_prod [Countable H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 < adaptTime) (ermWindow : ℕ)
    {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    (hind : HasIndepTargetBase μ_h)
    {M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ}
    (hM0 : 0 ≤ M_lip) (hS0 : 0 ≤ S_good) (hL0 : 0 ≤ L_good) (hT0 : 0 ≤ T_good) (hp0 : 0 ≤ p_bad)
    (hP0 : 0 ≤ P_rate) (hμ0 : 0 ≤ μ) (hgap0 : 0 ≤ lamGap) (hlam0 : 0 ≤ lamDisc)
    (hlip : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂μ_h
      ≤ ENNReal.ofReal M_lip)
    {GoodFrame : ℕ → UnifiedSpace H R → Prop}
    (hmG : ∀ n, MeasurableSet {p | GoodFrame n p})
    (hbad : ∀ n, (μ_h.prod dynMeasure) {p | ¬ GoodFrame n p} ≤ ENNReal.ofReal p_bad)
    (hgood_sync : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal S_good)
    (hgood_lat : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal (L_good + (unifiedWorld dep p).target n))
    (hgood_trk : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal T_good)
    (hpace : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (paceChangeSq ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead)) T ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal P_rate)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (hgap : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => resumeGapAt ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r) k) T ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal lamGap)
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt
            ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
              (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂(μ_h.prod dynMeasure))
      ≤ ENNReal.ofReal lamDisc) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        (μ_h.prod dynMeasure) (unifiedWorld dep) lookahead c
      ≤ unifiedGapWindowCeiling dep lookahead c u adaptTime ermWindow
          M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set P := μ_h.prod dynMeasure
  have : IsProbabilityMeasure P := inferInstance
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set rOut := dep.rate * Real.exp maxClockLogRate
  set e2 := Real.exp (2 * maxClockLogRate)
  set s0 := Real.exp maxClockLogRate / dep.rate
  set Cgap : ℝ := 2 + rOut * (2 * L + 2 * s0)
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha.le ermWindow
  have hrp : 0 < dep.rate := dep.rate_pos
  have hrOut_nn : 0 ≤ rOut := by positivity
  have hs0_nn : 0 ≤ s0 := by positivity
  have hCgap_nn : 0 ≤ Cgap := by positivity
  have he2_pos : 0 < e2 := Real.exp_pos _
  -- Auxiliary `longRun` terms.
  set fSpan : Time → ℝ≥0∞ := fun T => ENNReal.ofReal (T + s0)
  set badInd : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    Set.indicator {q | ¬ GoodFrame n q} (fun _ => (1 : ℝ≥0∞)) p
  set fBad : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames (fun n => badInd n p) T ∂P
  set fTgt1 : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames
      (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T ∂P
  set fTgt4 : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames
      (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)) T ∂P
  set fPace : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T ∂P
  set fLipOut : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
      * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂P
  set fMute : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs
      (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T ∂P
  set fGap : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs
      (fun r k => resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k) T ∂P
  set fDisc : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs
      (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂P
  have hspan_lr : longRun fSpan ≤ 1 := by
    refine longRun_le_of_nat_bound (fun _ _ h => ENNReal.ofReal_le_ofReal (by linarith))
      (C := ENNReal.ofReal (1 + s0)) ENNReal.ofReal_ne_top fun N => ?_
    rw [show (N : ℝ) + 1 + s0 = (N : ℝ) + (1 + s0) by ring,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by linarith), ENNReal.ofReal_natCast, one_mul]
  have hbad_lr : longRun fBad ≤ ENNReal.ofReal (e2 * p_bad) := by
    have hmono : Monotone fBad := fun T₁ T₂ h12 => lintegral_mono fun p =>
      World.accruedFrames_monotone _ _ h12
    refine longRun_le_of_nat_bound hmono
      (C := ENNReal.ofReal (e2 * p_bad + 2 * Real.exp maxClockLogRate * p_bad / dep.rate))
      ENNReal.ofReal_ne_top fun N => ?_
    refine (badFrames_span_lintegral_prod_le dep hmG hp0 hbad (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast, mul_add,
      ENNReal.ofReal_one, mul_one, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have htgt1_lr : longRun fTgt1 ≤ ENNReal.ofReal (unifiedTargetPowMoment 1) := by
    have hmono : Monotone fTgt1 := fun _ _ h => lintegral_mono fun _ =>
      World.accruedFrames_monotone _ _ h
    refine longRun_le_of_nat_bound hmono
      (C := ENNReal.ofReal (unifiedTargetPowMoment 1) * ENNReal.ofReal (1 + s0))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun N => ?_
    have h1 := unifiedWorld_accruedFrames_target_pow_lintegral_prod_le dep hind 1 ((N : ℝ) + 1)
    simp only [pow_one] at h1
    refine h1.trans_eq ?_
    rw [show (N : ℝ) + 1 + s0 = (N : ℝ) + (1 + s0) by ring,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by linarith), ENNReal.ofReal_natCast, mul_add]
  have htgt4_lr : longRun fTgt4 ≤ ENNReal.ofReal (unifiedTargetPowMoment 4) := by
    have hmono : Monotone fTgt4 := fun _ _ h => lintegral_mono fun _ =>
      World.accruedFrames_monotone _ _ h
    refine longRun_le_of_nat_bound hmono
      (C := ENNReal.ofReal (unifiedTargetPowMoment 4) * ENNReal.ofReal (1 + s0))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun N => ?_
    refine (unifiedWorld_accruedFrames_target_pow_lintegral_prod_le dep hind 4
      ((N : ℝ) + 1)).trans_eq ?_
    rw [show (N : ℝ) + 1 + s0 = (N : ℝ) + (1 + s0) by ring,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by linarith), ENNReal.ofReal_natCast, mul_add]
  have hlip_lr : longRun fLipOut ≤ ENNReal.ofReal (M_lip * rOut) := by
    have hmono : Monotone fLipOut := fun _ _ h => lintegral_mono fun _ =>
      mul_le_mul_right (World.accruedOutputs_monotone _ _ h) _
    have hm_lip : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) := by
      have hmh : ∀ h : H, Measurable fun θ : HyperSpace H R =>
          hostWanderLip (extractHyper θ) h := by
        intro h; unfold hostWanderLip PathSample.hostWanderAmp PathSample.hostWanderTime
          PathSample.logNorm
        refine Finset.measurable_sum Finset.univ fun k _ => ?_
        change Measurable fun θ : HyperSpace H R =>
          2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
            / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
              + (2 / 5) * θ (.hostWanderTimeG h k))
        fun_prop
      have hmd : ∀ x : Option (Fin R), Measurable fun θ : HyperSpace H R =>
          ownDevWanderLip (extractHyper θ) x := by
        intro x; unfold ownDevWanderLip PathSample.devWanderAmp PathSample.devWanderTime
          PathSample.logNorm
        refine Finset.measurable_sum Finset.univ fun k _ => ?_
        change Measurable fun θ : HyperSpace H R =>
          2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
            / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
              + (2 / 5) * θ (.devWanderTimeG x k))
        fun_prop
      unfold maxDevWanderLipSq devWanderLip
      exact (Finset.measurable_sum Finset.univ fun r _ =>
        (((hmh _).add (hmd _)).add ((hmh _).add (hmd _))).pow_const 2).ennreal_ofReal
    refine longRun_le_of_nat_bound hmono (C := ENNReal.ofReal (M_lip * (11 * rOut + 1)))
      ENNReal.ofReal_ne_top fun N => ?_
    by_cases hR : R = 0
    · subst hR; simp [fLipOut, World.accruedOutputs]
    · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
      have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      have hpt : ∀ p : UnifiedSpace H R,
          ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) ((N : ℝ) + 1)
          ≤ ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1)) := by
        intro p; gcongr; unfold World.accruedOutputs; gcongr with r _
        exact unifiedWorld_outCount_le dep p r (by positivity)
      have hm_prod : Measurable fun p : UnifiedSpace H R =>
          ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1)) := by
        refine (hm_lip.comp measurable_fst).mul (measurable_const.mul
          (Finset.measurable_sum Finset.univ fun r _ => ?_))
        change Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
          + max 0 (-(10 * p.2 (.devStartG (dep.device r))))) + 1)
        fun_prop
      calc fLipOut ((N : ℝ) + 1)
          ≤ ∫⁻ p, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
              * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                  + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1))
              ∂P := lintegral_mono hpt
        _ = ∫⁻ θ, (∫⁻ ω, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))
              * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                  + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1))
              ∂dynMeasure) ∂μ_h := MeasureTheory.lintegral_prod _ hm_prod.aemeasurable
        _ ≤ ∫⁻ θ, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))
              * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) ∂μ_h := by
              refine lintegral_mono fun θ => ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              gcongr
              rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
                lintegral_finsetSum _ fun r _ => by
                  change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                    + max 0 (-(10 * ω (.devStartG (dep.device r))))) + 1)
                  fun_prop]
              have hper : ∀ r : Fin R,
                  ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                    + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                    ∂dynMeasure
                  ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun r => by
                have hrew : ∀ ω : DynSpace H R,
                    ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                    = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                      + ENNReal.ofReal rOut * ENNReal.ofReal
                        (max 0 (-PathSample.devStartTime (extractDyn ω)
                          (dep.device r))) := fun ω => by
                  have h1 : rOut * (((N : ℝ) + 1)
                        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
                      = rOut * (N : ℝ) + (rOut + 1)
                        + rOut * max 0 (-PathSample.devStartTime (extractDyn ω)
                          (dep.device r)) := by ring
                  rw [h1,
                    ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
                    ENNReal.ofReal_add (by positivity) (by linarith), ENNReal.ofReal_mul hrOut_nn,
                    ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_natCast]
                simp_rw [hrew]
                rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                calc _ ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                      + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                        gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
                  _ = _ := by
                        have hm : ENNReal.ofReal rOut * ENNReal.ofReal 10
                            = ENNReal.ofReal (10 * rOut) := by
                          rw [← ENNReal.ofReal_mul hrOut_nn]; congr 1; ring
                        rw [add_assoc, hm, ← ENNReal.ofReal_add (by linarith) (by linarith)]
                        congr 2; ring
              calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                      (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
                      gcongr with r _; exact hper r
                _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                        ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
        _ = (∫⁻ θ, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂μ_h)
              * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) :=
              lintegral_mul_const _ hm_lip
        _ ≤ ENNReal.ofReal M_lip
              * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
              gcongr
        _ = ENNReal.ofReal (M_lip * rOut) * (N : ℝ≥0∞)
              + ENNReal.ofReal (M_lip * (11 * rOut + 1)) := by
              rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
  -- AM-GM parameter `α > 0` for the Bad-frame Cauchy–Schwarz target² term.
  have hmain_α : ∀ α : ℝ, 0 < α →
      σ.avgExpectedCost P (unifiedWorld dep) lookahead c
        ≤ (c.sync : ℝ≥0∞) * ENNReal.ofReal (S_good + e2 * p_bad * (2 * L) ^ 2)
          + (c.latency : ℝ≥0∞)
              * ENNReal.ofReal (L_good + unifiedTargetPowMoment 1 + e2 * p_bad * L)
          + (c.tracking : ℝ≥0∞)
              * ENNReal.ofReal (T_good + e2 * p_bad * (2 * L ^ 2)
                + (1 / α) * (e2 * p_bad) + α * unifiedTargetPowMoment 4)
          + (c.roughness : ℝ≥0∞)
              * ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate) * P_rate
                + 200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * M_lip
                + unifiedJumpRoughCap dep u * lamDisc)
          + (c.missed : ℝ≥0∞) * ENNReal.ofReal (e2 * μ * rOut + Cgap * lamGap)
          + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal lamDisc := by
    intro α hα
    set B_span : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal S_good
      + (c.latency : ℝ≥0∞) * ENNReal.ofReal L_good
      + (c.tracking : ℝ≥0∞) * ENNReal.ofReal T_good
    set B_bad : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
      + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
      + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2 + 1 / α)
    set B_tgt1 : ℝ≥0∞ := (c.latency : ℝ≥0∞)
    set B_tgt4 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal α
    set B_pace : ℝ≥0∞ := (c.roughness : ℝ≥0∞)
      * ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
    set B_lip : ℝ≥0∞ := (c.roughness : ℝ≥0∞)
      * ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
    set B_mute : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal e2
    set B_gap : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal Cgap
    set B_disc : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedJumpRoughCap dep u)
      + (c.discontinuities : ℝ≥0∞)
    set B_const : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedJumpRoughCap dep u)
    have hT_le : ∀ T : Time, 0 ≤ T →
        ∫⁻ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T ∂P
        ≤ B_span * fSpan T + B_bad * fBad T + B_tgt1 * fTgt1 T + B_tgt4 * fTgt4 T
          + B_pace * fPace T + B_lip * fLipOut T + B_mute * fMute T
          + B_gap * fGap T + B_disc * fDisc T + B_const := by
      intro T _hT_nn
      have hpt : ∀ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
          ≤ B_span * fSpan T
            + B_bad * (unifiedWorld dep p).accruedFrames (fun n => badInd n p) T
            + B_tgt1 * (unifiedWorld dep p).accruedFrames
                (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T
            + B_tgt4 * (unifiedWorld dep p).accruedFrames
                (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)) T
            + B_pace * (unifiedWorld dep p).accruedOutputs
                (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T
            + B_lip * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
            + B_mute * (unifiedWorld dep p).accruedOutputs
                (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                  then (1 : ℝ≥0∞) else 0) T
            + B_gap * (unifiedWorld dep p).accruedOutputs
                (fun r k => resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k) T
            + B_disc * (unifiedWorld dep p).accruedOutputs
                (fun r k => (discontinuityAt
                  (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
            + B_const := fun p => by
        set w := unifiedWorld dep p
        set plays := σ.plays w lookahead
        unfold World.accruedCost
        have hsync : w.accruedFrames (w.syncCost plays) T
            ≤ ENNReal.ofReal S_good * fSpan T
              + ENNReal.ofReal ((2 * L) ^ 2) * w.accruedFrames (fun n => badInd n p) T := by
          unfold World.accruedFrames
          calc ∑' n, (if w.source.capture n < T then
                  w.syncCost plays n
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                else 0)
              ≤ ∑' n, (ENNReal.ofReal S_good * (if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                  + ENNReal.ofReal ((2 * L) ^ 2) * (if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
                  tsum_le_tsum fun n => by
                    split_ifs with hlt
                    · by_cases hG : GoodFrame n p
                      · have h1 := hgood_sync p n hG
                        have h2 : w.syncCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal S_good
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                          gcongr
                        exact h2.trans (le_add_right le_rfl)
                      · have hind : badInd n p = 1 := Set.indicator_of_mem hG _
                        have h1 := unifiedSolution_syncCost_le dep lookahead c u ha.le ermWindow p n
                        have h2 : w.syncCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal ((2 * L) ^ 2)
                              * (badInd n p
                                * ENNReal.ofReal
                                  (w.source.capture (n + 1) - w.source.capture n)) := by
                          rw [hind, one_mul]; gcongr
                        exact h2.trans (le_add_left le_rfl)
                    · simp
            _ = ENNReal.ofReal S_good * (∑' n, if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal ((2 * L) ^ 2) * (∑' n, if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
                  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
            _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
        have hlat : w.accruedFrames (w.latencyCost plays) T
            ≤ ENNReal.ofReal L_good * fSpan T
              + w.accruedFrames (fun n => ENNReal.ofReal (w.target n)) T
              + ENNReal.ofReal L * w.accruedFrames (fun n => badInd n p) T := by
          unfold World.accruedFrames
          calc ∑' n, (if w.source.capture n < T then
                  w.latencyCost plays n
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                else 0)
              ≤ ∑' n, ((ENNReal.ofReal L_good * (if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                  + (if w.source.capture n < T then ENNReal.ofReal (w.target n)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
                  + ENNReal.ofReal L * (if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
                  tsum_le_tsum fun n => by
                    split_ifs with hlt
                    · by_cases hG : GoodFrame n p
                      · have h1 := hgood_lat p n hG
                        have hpos : 0 ≤ (unifiedWorld dep p).target n :=
                          (PathSample.targetLatencyAt_pos (extractHyper p.1)
                            (w.source.capture n)).le
                        rw [ENNReal.ofReal_add hL0 hpos] at h1
                        have h2 : w.latencyCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal L_good
                                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                              + ENNReal.ofReal (w.target n)
                                * ENNReal.ofReal
                                  (w.source.capture (n + 1) - w.source.capture n) := by
                          rw [← add_mul]; gcongr
                        exact h2.trans (le_add_right le_rfl)
                      · have hind : badInd n p = 1 := Set.indicator_of_mem hG _
                        have h1 := unifiedSolution_latencyCost_le dep lookahead c u ha.le ermWindow
                          p n
                        have h2 : w.latencyCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal L
                              * (badInd n p
                                * ENNReal.ofReal
                                  (w.source.capture (n + 1) - w.source.capture n)) := by
                          rw [hind, one_mul]; gcongr
                        exact h2.trans (le_add_left le_rfl)
                    · simp
            _ = ENNReal.ofReal L_good * (∑' n, if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + (∑' n, if w.source.capture n < T then ENNReal.ofReal (w.target n)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal L * (∑' n, if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
                  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
            _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
        have htrk : w.accruedFrames (w.trackingCost plays) T
            ≤ ENNReal.ofReal T_good * fSpan T
              + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * w.accruedFrames (fun n => badInd n p) T
              + ENNReal.ofReal α
                * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 4)) T := by
          unfold World.accruedFrames
          calc ∑' n, (if w.source.capture n < T then
                  w.trackingCost plays n
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                else 0)
              ≤ ∑' n, ((ENNReal.ofReal T_good * (if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                  + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * (if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
                  + ENNReal.ofReal α * (if w.source.capture n < T then
                    ENNReal.ofReal ((w.target n) ^ 4)
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
                  tsum_le_tsum fun n => by
                    split_ifs with hlt
                    · by_cases hG : GoodFrame n p
                      · have h1 := hgood_trk p n hG
                        have h2 : w.trackingCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal T_good
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                          gcongr
                        exact h2.trans ((le_add_right le_rfl).trans (le_add_right le_rfl))
                      · have hind : badInd n p = 1 := Set.indicator_of_mem hG _
                        have h1 := unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow
                          p n
                        have ham : 2 * (w.target n) ^ 2 ≤ 1 / α + α * (w.target n) ^ 4 := by
                          have hsq : 0 ≤ (1 - α * (w.target n) ^ 2) ^ 2 := sq_nonneg _
                          have hmul : 2 * α * (w.target n) ^ 2 ≤ 1 + α ^ 2 * (w.target n) ^ 4 := by
                            nlinarith
                          have hdiv := div_le_div_of_nonneg_right hmul hα.le
                          calc 2 * (w.target n) ^ 2 = (2 * α * (w.target n) ^ 2) / α := by
                                field_simp [hα.ne']
                            _ ≤ (1 + α ^ 2 * (w.target n) ^ 4) / α := hdiv
                            _ = 1 / α + α * (w.target n) ^ 4 := by field_simp [hα.ne']
                        have htrk_pt : w.trackingCost plays n
                            ≤ ENNReal.ofReal (2 * L ^ 2 + 1 / α)
                              + ENNReal.ofReal α * ENNReal.ofReal ((w.target n) ^ 4) := by
                          refine h1.trans ?_
                          rw [← ENNReal.ofReal_mul (by norm_num),
                            ← ENNReal.ofReal_add (by positivity) (by positivity),
                            ← ENNReal.ofReal_mul hα.le,
                            ← ENNReal.ofReal_add (by positivity) (by positivity)]
                          exact ENNReal.ofReal_le_ofReal (by linarith)
                        have h2 : w.trackingCost plays n
                              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                            ≤ ENNReal.ofReal (2 * L ^ 2 + 1 / α)
                                * (badInd n p
                                  * ENNReal.ofReal
                                    (w.source.capture (n + 1) - w.source.capture n))
                              + ENNReal.ofReal α
                                * (ENNReal.ofReal ((w.target n) ^ 4)
                                  * ENNReal.ofReal
                                    (w.source.capture (n + 1) - w.source.capture n)) := by
                          rw [hind, one_mul, ← mul_assoc, ← add_mul]; gcongr
                        calc _ ≤ _ := h2
                          _ ≤ _ := add_le_add (le_add_left le_rfl) le_rfl
                    · simp
            _ = ENNReal.ofReal T_good * (∑' n, if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * (∑' n, if w.source.capture n < T then
                    badInd n p
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal α * (∑' n, if w.source.capture n < T then
                    ENNReal.ofReal ((w.target n) ^ 4)
                      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
                  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
                    ENNReal.tsum_mul_left]
            _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
        have hrough : w.accruedOutputs (w.roughnessCost plays) T
            ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                * w.accruedOutputs (paceChangeSq plays) T
              + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
                * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                  * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
              + ENNReal.ofReal (unifiedJumpRoughCap dep u)
                * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1) := by
          have h1 := unifiedWorld_accruedOutputs_roughness_split_le dep p hu0 hu1
            (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
            (fun r k x y hx hy => by
              have hst := unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow w
                lookahead r hx hy
              obtain ⟨ha', hb'⟩ := abs_le.mp hst
              exact ⟨by linarith, by linarith⟩)
            (fun r k x hx => codedSolution_plays_nonneg σ w lookahead r k hx) T
          refine h1.trans_eq ?_
          congr 2
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        have hmiss := unifiedSolution_accruedOutputs_missed_le_of_gaps dep lookahead c hu0 hu1
          ha.le ermWindow p T
        calc (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
              + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
              + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
              + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
              + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
              + (c.discontinuities : ℝ≥0∞)
                  * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
            ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal S_good * fSpan T
                  + ENNReal.ofReal ((2 * L) ^ 2) * w.accruedFrames (fun n => badInd n p) T)
              + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L_good * fSpan T
                  + w.accruedFrames (fun n => ENNReal.ofReal (w.target n)) T
                  + ENNReal.ofReal L * w.accruedFrames (fun n => badInd n p) T)
              + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal T_good * fSpan T
                  + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * w.accruedFrames (fun n => badInd n p) T
                  + ENNReal.ofReal α
                    * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 4)) T)
              + (c.roughness : ℝ≥0∞)
                  * (ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                      * w.accruedOutputs (paceChangeSq plays) T
                    + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
                        / dep.rate)
                      * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                        * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
                    + ENNReal.ofReal (unifiedJumpRoughCap dep u)
                      * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
                        + 1))
              + (c.missed : ℝ≥0∞)
                  * (ENNReal.ofReal e2
                      * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
                    + ENNReal.ofReal Cgap
                      * w.accruedOutputs (fun r k => resumeGapAt (plays r) k) T)
              + (c.discontinuities : ℝ≥0∞)
                  * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T := by
              gcongr
          _ = _ := by
              dsimp only [B_span, B_bad, B_tgt1, B_tgt4, B_pace, B_lip, B_mute, B_gap, B_disc,
                B_const]
              ring
      let _ : MeasurableSpace H := ⊤
      have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
      classical
      obtain ⟨S, G, hSm, hGm, hSG⟩ := measurable_codedPlays_of_world
        (unifiedWorld_measurableWorld dep)
        (unifiedSolution_codedMeasurable dep lookahead c u adaptTime ermWindow) lookahead
      have hm_pace : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedOutputs
            (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T := by
        unfold World.accruedOutputs
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
        have hts : (fun p : UnifiedSpace H R =>
              ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T
                then paceChangeSq (σ.plays (unifiedWorld dep p) lookahead) r k else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
                if ((unifiedWorld dep p).speaker r).out k < T
                  then paceChangeSq (σ.plays (unifiedWorld dep p) lookahead) r k else 0 :=
          funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun k _ => ?_
        have hpc_eq : (fun p : UnifiedSpace H R =>
              paceChangeSq (σ.plays (unifiedWorld dep p) lookahead) r k)
            = fun p => if p ∈ S r k ∩ S r (k + 1) ∩ S r (k + 2) then
                ENNReal.ofReal (((G r (k + 2) p - G r (k + 1) p)
                  - (G r (k + 1) p - G r k p)) ^ 2) else 0 := funext fun p => by
          unfold paceChangeSq
          rw [hSG p r k, hSG p r (k + 1), hSG p r (k + 2)]
          unfold StreamingWorld.playsSG
          by_cases h0 : p ∈ S r k <;> by_cases h1 : p ∈ S r (k + 1) <;>
            by_cases h2 : p ∈ S r (k + 2) <;> simp [h0, h1, h2]
        refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
          measurable_const) ?_ measurable_const
        rw [hpc_eq]
        exact Measurable.ite (((hSm r k).inter (hSm r (k + 1))).inter (hSm r (k + 2)))
          ((((hGm r (k + 2)).sub (hGm r (k + 1))).sub
            ((hGm r (k + 1)).sub (hGm r k))).pow_const 2).ennreal_ofReal
          measurable_const
      have hm_mute : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedOutputs
            (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
              then (1 : ℝ≥0∞) else 0) T := by
        unfold World.accruedOutputs
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
        have hts : (fun p : UnifiedSpace H R =>
              ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                (if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0)
              else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
                if ((unifiedWorld dep p).speaker r).out k < T then
                  (if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0)
                else 0 := funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun k _ => ?_
        have hmn_eq : (fun p : UnifiedSpace H R =>
              if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0)
            = fun p => if p ∈ (S r k)ᶜ then (1 : ℝ≥0∞) else 0 := funext fun p => by
          rw [hSG p r k]; unfold StreamingWorld.playsSG
          by_cases h0 : p ∈ S r k <;> simp [h0]
        refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
          measurable_const) ?_ measurable_const
        rw [hmn_eq]
        exact Measurable.ite (hSm r k).compl measurable_const measurable_const
      have hm_gap : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedOutputs
            (fun r k => resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k) T := by
        unfold World.accruedOutputs
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
        have hts : (fun p : UnifiedSpace H R =>
              ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
                if ((unifiedWorld dep p).speaker r).out k < T then
                  resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k else 0 :=
          funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun k _ => ?_
        refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
          measurable_const) ?_ measurable_const
        cases k with
        | zero =>
            have hz : (fun p : UnifiedSpace H R =>
                resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) 0) = fun _ => 0 :=
              funext fun _ => by simp [resumeGapAt]
            rw [hz]; exact measurable_const
        | succ k' =>
            have hg_eq : (fun p : UnifiedSpace H R =>
                  resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) (k' + 1))
                = fun p => if p ∈ S r (k' + 1) ∩ (S r k')ᶜ then (1 : ℝ≥0∞) else 0 :=
              funext fun p => by
                unfold resumeGapAt
                rw [hSG p r (k' + 1), Nat.add_sub_cancel, hSG p r k']
                unfold StreamingWorld.playsSG
                by_cases h1 : p ∈ S r (k' + 1) <;> by_cases h0 : p ∈ S r k' <;> simp [h1, h0]
            rw [hg_eq]
            exact Measurable.ite ((hSm r (k' + 1)).inter (hSm r k').compl) measurable_const
              measurable_const
      have hm_disc : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedOutputs
            (fun r k => (discontinuityAt
              (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T := by
        unfold World.accruedOutputs
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
        have hts : (fun p : UnifiedSpace H R =>
              ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
                if ((unifiedWorld dep p).speaker r).out k < T then
                  (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0 :=
          funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun k _ => ?_
        have hd_eq : (fun p : UnifiedSpace H R =>
              (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞))
            = fun p => if p ∈ S r k ∩ (S r (k + 1)
                ∩ {q | G r k q < G r (k + 1) q}
                ∩ {q | G r (k + 1) q < G r k q + 2})ᶜ then (1 : ℝ≥0∞) else 0 := funext fun p => by
          unfold discontinuityAt PlaysContinuously
          rw [hSG p r k, hSG p r (k + 1)]
          unfold StreamingWorld.playsSG
          by_cases h0 : p ∈ S r k <;> by_cases h1 : p ∈ S r (k + 1)
          · by_cases hlt1 : G r k p < G r (k + 1) p <;>
              by_cases hlt2 : G r (k + 1) p < G r k p + 2 <;> simp [h0, h1, hlt1, hlt2]
          · simp [h0, h1]
          · simp [h0, h1]
          · simp [h0, h1]
        refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
          measurable_const) ?_ measurable_const
        rw [hd_eq]
        have hset : MeasurableSet (S r k ∩ (S r (k + 1)
            ∩ {q | G r k q < G r (k + 1) q}
            ∩ {q | G r (k + 1) q < G r k q + 2})ᶜ) :=
          (hSm r k).inter ((((hSm r (k + 1)).inter
              (measurableSet_lt (hGm r k) (hGm r (k + 1)))).inter
            (measurableSet_lt (hGm r (k + 1)) ((hGm r k).add measurable_const))).compl)
        exact Measurable.ite hset measurable_const measurable_const
      have hm_bad : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedFrames (fun n => badInd n p) T := by
        unfold World.accruedFrames
        have hts : (fun p : UnifiedSpace H R =>
              ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
                badInd n p * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                  - (unifiedWorld dep p).source.capture n)
              else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s,
                if (unifiedWorld dep p).source.capture n < T then
                  badInd n p * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                    - (unifiedWorld dep p).source.capture n)
                else 0 := funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
        have hc0 := (unifiedWorld_measurableWorld dep).capture n
        have hc1 := (unifiedWorld_measurableWorld dep).capture (n + 1)
        exact Measurable.ite (measurableSet_lt hc0 measurable_const)
          ((measurable_const.indicator (hmG n).compl).mul (hc1.sub hc0).ennreal_ofReal)
          measurable_const
      have hm_tgt1 : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedFrames
            (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T := by
        unfold World.accruedFrames
        have hts : (fun p : UnifiedSpace H R =>
              ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
                ENNReal.ofReal ((unifiedWorld dep p).target n)
                  * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                    - (unifiedWorld dep p).source.capture n)
              else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s,
                if (unifiedWorld dep p).source.capture n < T then
                  ENNReal.ofReal ((unifiedWorld dep p).target n)
                    * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                      - (unifiedWorld dep p).source.capture n)
                else 0 := funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
        have hc0 := (unifiedWorld_measurableWorld dep).capture n
        have hc1 := (unifiedWorld_measurableWorld dep).capture (n + 1)
        exact Measurable.ite (measurableSet_lt hc0 measurable_const)
          (((unifiedWorld_measurableWorld dep).target n).ennreal_ofReal.mul
            (hc1.sub hc0).ennreal_ofReal) measurable_const
      have hm_tgt4 : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedFrames
            (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)) T := by
        unfold World.accruedFrames
        have hts : (fun p : UnifiedSpace H R =>
              ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
                ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)
                  * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                    - (unifiedWorld dep p).source.capture n)
              else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s,
                if (unifiedWorld dep p).source.capture n < T then
                  ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)
                    * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                      - (unifiedWorld dep p).source.capture n)
                else 0 := funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
        have hc0 := (unifiedWorld_measurableWorld dep).capture n
        have hc1 := (unifiedWorld_measurableWorld dep).capture (n + 1)
        exact Measurable.ite (measurableSet_lt hc0 measurable_const)
          ((((unifiedWorld_measurableWorld dep).target n).pow_const 4).ennreal_ofReal.mul
            (hc1.sub hc0).ennreal_ofReal) measurable_const
      have hm_out : Measurable fun p : UnifiedSpace H R =>
          (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
        unfold World.accruedOutputs
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
        have hts : (fun p : UnifiedSpace H R =>
              ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0)
            = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
                if ((unifiedWorld dep p).speaker r).out k < T then (1 : ℝ≥0∞) else 0 :=
          funext fun _ => tsum_eq_iSup_sum
        rw [hts]
        exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ =>
          Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
            measurable_const) measurable_const measurable_const
      have hm_lip : Measurable fun p : UnifiedSpace H R =>
          ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
        have hmh : ∀ h : H, Measurable fun θ : HyperSpace H R =>
            hostWanderLip (extractHyper θ) h := by
          intro h; unfold hostWanderLip PathSample.hostWanderAmp PathSample.hostWanderTime
            PathSample.logNorm
          refine Finset.measurable_sum Finset.univ fun k _ => ?_
          change Measurable fun θ : HyperSpace H R =>
            2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
              / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
                + (2 / 5) * θ (.hostWanderTimeG h k))
          fun_prop
        have hmd : ∀ x : Option (Fin R), Measurable fun θ : HyperSpace H R =>
            ownDevWanderLip (extractHyper θ) x := by
          intro x; unfold ownDevWanderLip PathSample.devWanderAmp PathSample.devWanderTime
            PathSample.logNorm
          refine Finset.measurable_sum Finset.univ fun k _ => ?_
          change Measurable fun θ : HyperSpace H R =>
            2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
              / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
                + (2 / 5) * θ (.devWanderTimeG x k))
          fun_prop
        have hml : Measurable fun θ : HyperSpace H R =>
            ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) := by
          unfold maxDevWanderLipSq devWanderLip
          exact (Finset.measurable_sum Finset.univ fun r _ =>
            (((hmh _).add (hmd _)).add ((hmh _).add (hmd _))).pow_const 2).ennreal_ofReal
        exact (hml.comp measurable_fst).mul hm_out
      have hB_bad_top : B_bad ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
      have hB_tgt1_top : B_tgt1 ≠ ⊤ := ENNReal.coe_ne_top
      have hB_tgt4_top : B_tgt4 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      have hB_pace_top : B_pace ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      have hB_lip_top : B_lip ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      have hB_mute_top : B_mute ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      have hB_gap_top : B_gap ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      have hB_disc_top : B_disc ≠ ⊤ := ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
      calc ∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T ∂P
          ≤ ∫⁻ p, (B_span * fSpan T
              + B_bad * (unifiedWorld dep p).accruedFrames (fun n => badInd n p) T
              + B_tgt1 * (unifiedWorld dep p).accruedFrames
                  (fun n => ENNReal.ofReal ((unifiedWorld dep p).target n)) T
              + B_tgt4 * (unifiedWorld dep p).accruedFrames
                  (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 4)) T
              + B_pace * (unifiedWorld dep p).accruedOutputs
                  (paceChangeSq (σ.plays (unifiedWorld dep p) lookahead)) T
              + B_lip * (ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
                  * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
              + B_mute * (unifiedWorld dep p).accruedOutputs
                  (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                    then (1 : ℝ≥0∞) else 0) T
              + B_gap * (unifiedWorld dep p).accruedOutputs
                  (fun r k => resumeGapAt (σ.plays (unifiedWorld dep p) lookahead r) k) T
              + B_disc * (unifiedWorld dep p).accruedOutputs
                  (fun r k => (discontinuityAt
                    (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
              + B_const) ∂P := lintegral_mono hpt
        _ = B_span * fSpan T + B_bad * fBad T + B_tgt1 * fTgt1 T + B_tgt4 * fTgt4 T
              + B_pace * fPace T + B_lip * fLipOut T + B_mute * fMute T
              + B_gap * fGap T + B_disc * fDisc T + B_const := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_add_right _ (hm_disc.const_mul B_disc),
                lintegral_add_right _ (hm_gap.const_mul B_gap),
                lintegral_add_right _ (hm_mute.const_mul B_mute),
                lintegral_add_right _ (hm_lip.const_mul B_lip),
                lintegral_add_right _ (hm_pace.const_mul B_pace),
                lintegral_add_right _ (hm_tgt4.const_mul B_tgt4),
                lintegral_add_right _ (hm_tgt1.const_mul B_tgt1),
                lintegral_add_right _ (hm_bad.const_mul B_bad),
                lintegral_const, measure_univ, mul_one,
                lintegral_const_mul' _ _ hB_bad_top, lintegral_const_mul' _ _ hB_tgt1_top,
                lintegral_const_mul' _ _ hB_tgt4_top, lintegral_const_mul' _ _ hB_pace_top,
                lintegral_const_mul' _ _ hB_lip_top, lintegral_const_mul' _ _ hB_mute_top,
                lintegral_const_mul' _ _ hB_gap_top, lintegral_const_mul' _ _ hB_disc_top]
    have hB_span_top : B_span ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
    have hB_bad_top : B_bad ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
    have hB_tgt1_top : B_tgt1 ≠ ⊤ := ENNReal.coe_ne_top
    have hB_tgt4_top : B_tgt4 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hB_pace_top : B_pace ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hB_lip_top : B_lip ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hB_mute_top : B_mute ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hB_gap_top : B_gap ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hB_disc_top : B_disc ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩
    have hB_const_top : B_const ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hconst_zero : longRun (fun _ => B_const) = 0 :=
      le_antisymm (longRun_le_of_nat_bound (fun _ _ _ => le_rfl) hB_const_top fun _ => by simp)
        zero_le
    have havg_le : σ.avgExpectedCost P (unifiedWorld dep) lookahead c
        ≤ longRun (fun T => B_span * fSpan T + B_bad * fBad T + B_tgt1 * fTgt1 T
            + B_tgt4 * fTgt4 T + B_pace * fPace T + B_lip * fLipOut T + B_mute * fMute T
            + B_gap * fGap T + B_disc * fDisc T + B_const) := by
      unfold CodedSolution.avgExpectedCost longRun
      refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
      exact ENNReal.div_le_div_right (hT_le T hT) _
    have hsplit_lr : longRun (fun T => B_span * fSpan T + B_bad * fBad T + B_tgt1 * fTgt1 T
            + B_tgt4 * fTgt4 T + B_pace * fPace T + B_lip * fLipOut T + B_mute * fMute T
            + B_gap * fGap T + B_disc * fDisc T + B_const)
        ≤ longRun (fun T => B_span * fSpan T) + longRun (fun T => B_bad * fBad T)
          + longRun (fun T => B_tgt1 * fTgt1 T) + longRun (fun T => B_tgt4 * fTgt4 T)
          + longRun (fun T => B_pace * fPace T) + longRun (fun T => B_lip * fLipOut T)
          + longRun (fun T => B_mute * fMute T) + longRun (fun T => B_gap * fGap T)
          + longRun (fun T => B_disc * fDisc T) + longRun (fun _ => B_const) := by
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (longRun_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact longRun_add_le _ _
    have hlip_prod : ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
          * ENNReal.ofReal (M_lip * rOut)
        = ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * M_lip) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [rOut]
      rw [show 12 * maxClockLogRate = 11 * maxClockLogRate + maxClockLogRate by ring,
        Real.exp_add]
      field_simp [hrp.ne']
    have hmiss_sum : ENNReal.ofReal e2 * ENNReal.ofReal (μ * rOut)
          + ENNReal.ofReal Cgap * ENNReal.ofReal lamGap
        = ENNReal.ofReal (e2 * μ * rOut + Cgap * lamGap) := by
      rw [← ENNReal.ofReal_mul he2_pos.le, ← ENNReal.ofReal_mul hCgap_nn,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hjump_nn : 0 ≤ unifiedJumpRoughCap dep u := unifiedJumpRoughCap_nonneg dep u
    calc σ.avgExpectedCost P (unifiedWorld dep) lookahead c
        ≤ _ := havg_le.trans hsplit_lr
      _ ≤ B_span * longRun fSpan + B_bad * longRun fBad + B_tgt1 * longRun fTgt1
            + B_tgt4 * longRun fTgt4 + B_pace * longRun fPace + B_lip * longRun fLipOut
            + B_mute * longRun fMute + B_gap * longRun fGap + B_disc * longRun fDisc + 0 := by
            rw [hconst_zero]
            gcongr
            · exact longRun_const_mul_le hB_span_top fSpan
            · exact longRun_const_mul_le hB_bad_top fBad
            · exact longRun_const_mul_le hB_tgt1_top fTgt1
            · exact longRun_const_mul_le hB_tgt4_top fTgt4
            · exact longRun_const_mul_le hB_pace_top fPace
            · exact longRun_const_mul_le hB_lip_top fLipOut
            · exact longRun_const_mul_le hB_mute_top fMute
            · exact longRun_const_mul_le hB_gap_top fGap
            · exact longRun_const_mul_le hB_disc_top fDisc
      _ ≤ B_span * 1 + B_bad * ENNReal.ofReal (e2 * p_bad)
            + B_tgt1 * ENNReal.ofReal (unifiedTargetPowMoment 1)
            + B_tgt4 * ENNReal.ofReal (unifiedTargetPowMoment 4)
            + B_pace * ENNReal.ofReal P_rate
            + B_lip * ENNReal.ofReal (M_lip * rOut)
            + B_mute * ENNReal.ofReal (μ * rOut)
            + B_gap * ENNReal.ofReal lamGap
            + B_disc * ENNReal.ofReal lamDisc + 0 := by
            gcongr
      _ = _ := by
            dsimp only [B_span, B_bad, B_tgt1, B_tgt4, B_pace, B_lip, B_mute, B_gap, B_disc]
            rw [mul_one, add_zero]
            have hS : ENNReal.ofReal S_good + ENNReal.ofReal ((2 * L) ^ 2)
                  * ENNReal.ofReal (e2 * p_bad)
                = ENNReal.ofReal (S_good + e2 * p_bad * (2 * L) ^ 2) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add hS0 (by positivity)]
              congr 1; ring
            have hLa : ENNReal.ofReal L_good + ENNReal.ofReal (unifiedTargetPowMoment 1)
                  + ENNReal.ofReal L * ENNReal.ofReal (e2 * p_bad)
                = ENNReal.ofReal (L_good + unifiedTargetPowMoment 1 + e2 * p_bad * L) := by
              rw [← ENNReal.ofReal_mul hL_pos.le,
                ← ENNReal.ofReal_add hL0 (unifiedTargetPowMoment_pos 1).le,
                ← ENNReal.ofReal_add (add_nonneg hL0 (unifiedTargetPowMoment_pos 1).le)
                  (by positivity)]
              congr 1; ring
            have hTr : ENNReal.ofReal T_good
                  + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * ENNReal.ofReal (e2 * p_bad)
                  + ENNReal.ofReal α * ENNReal.ofReal (unifiedTargetPowMoment 4)
                = ENNReal.ofReal (T_good + e2 * p_bad * (2 * L ^ 2)
                  + (1 / α) * (e2 * p_bad) + α * unifiedTargetPowMoment 4) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hα.le,
                ← ENNReal.ofReal_add hT0 (by positivity),
                ← ENNReal.ofReal_add (add_nonneg hT0 (by positivity))
                  (mul_nonneg hα.le (unifiedTargetPowMoment_pos 4).le)]
              congr 1; ring
            have hRo : ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                    * ENNReal.ofReal P_rate
                  + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate)
                    * ENNReal.ofReal (M_lip * rOut)
                  + ENNReal.ofReal (unifiedJumpRoughCap dep u) * ENNReal.ofReal lamDisc
                = ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate) * P_rate
                  + 200 * (1 + u) ^ 2 * Real.exp (12 * maxClockLogRate) * M_lip
                  + unifiedJumpRoughCap dep u * lamDisc) := by
              rw [hlip_prod, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul hjump_nn,
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
            calc _ = (c.sync : ℝ≥0∞) * (ENNReal.ofReal S_good
                        + ENNReal.ofReal ((2 * L) ^ 2) * ENNReal.ofReal (e2 * p_bad))
                    + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L_good
                        + ENNReal.ofReal (unifiedTargetPowMoment 1)
                        + ENNReal.ofReal L * ENNReal.ofReal (e2 * p_bad))
                    + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal T_good
                        + ENNReal.ofReal (2 * L ^ 2 + 1 / α) * ENNReal.ofReal (e2 * p_bad)
                        + ENNReal.ofReal α * ENNReal.ofReal (unifiedTargetPowMoment 4))
                    + (c.roughness : ℝ≥0∞)
                        * (ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                            * ENNReal.ofReal P_rate
                          + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
                              / dep.rate)
                            * ENNReal.ofReal (M_lip * rOut)
                          + ENNReal.ofReal (unifiedJumpRoughCap dep u) * ENNReal.ofReal lamDisc)
                    + (c.missed : ℝ≥0∞) * (ENNReal.ofReal e2 * ENNReal.ofReal (μ * rOut)
                        + ENNReal.ofReal Cgap * ENNReal.ofReal lamGap)
                    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal lamDisc := by ring
              _ = _ := by rw [hS, hLa, hTr, hRo, hmiss_sum]
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · unfold unifiedGapWindowCeiling
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set M4 := unifiedTargetPowMoment 4
    have hM4_pos : 0 < M4 := unifiedTargetPowMoment_pos 4
    by_cases hcT : (c.tracking : ℝ≥0∞) = 0
    · have h1 := hmain_α 1 zero_lt_one
      simp only [hcT, zero_mul, mul_zero, zero_mul, add_zero] at h1 ⊢
      exact h1.trans (le_add_right le_rfl)
    · have hcT_pos : 0 < (c.tracking : ℝ) := by
        have : (c.tracking : ℝ≥0) ≠ 0 := fun h => hcT (by simp [h])
        exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr this)
      set δ : ℝ := (ε : ℝ)
      have hδ_pos : 0 < δ := NNReal.coe_pos.mpr hε
      have hδ_le : ENNReal.ofReal δ ≤ (ε : ℝ≥0∞) := by
        dsimp only [δ]; rw [ENNReal.ofReal_coe_nnreal]
      set α := δ / ((c.tracking : ℝ) * M4)
      have hα_pos : 0 < α := div_pos hδ_pos (mul_pos hcT_pos hM4_pos)
      have h1 := hmain_α α hα_pos
      simp only [mul_zero, zero_mul, add_zero] at h1
      refine h1.trans ?_
      have hsplit : (c.tracking : ℝ≥0∞) * ENNReal.ofReal (T_good + α * M4)
          ≤ (c.tracking : ℝ≥0∞) * ENNReal.ofReal T_good + ε := by
        rw [ENNReal.ofReal_add hT0 (mul_nonneg hα_pos.le hM4_pos.le), mul_add]
        refine add_le_add le_rfl ?_
        have hmul : (c.tracking : ℝ≥0∞) * ENNReal.ofReal (α * M4) = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.tracking.coe_nonneg]
          congr 1; dsimp only [α]; field_simp [hcT_pos.ne', hM4_pos.ne']
        rw [hmul]; exact hδ_le
      calc _ ≤ _ + ((c.tracking : ℝ≥0∞) * ENNReal.ofReal T_good + ε) + _ + _ + _ := by gcongr
        _ = _ := by ring
  · set M4 := unifiedTargetPowMoment 4
    have hM4_pos : 0 < M4 := unifiedTargetPowMoment_pos 4
    set α := Real.sqrt (e2 * p_bad / M4)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos (mul_pos he2_pos hp_pos) hM4_pos)
    refine (hmain_α α hα_pos).trans_eq ?_
    have heq : (1 / α) * (e2 * p_bad) + α * M4 = 2 * Real.sqrt (e2 * p_bad * M4) := by
      have h1 : α * M4 = Real.sqrt (e2 * p_bad * M4) := by
        calc α * M4 = Real.sqrt (e2 * p_bad / M4) * Real.sqrt (M4 ^ 2) := by
              rw [Real.sqrt_sq hM4_pos.le]
          _ = Real.sqrt ((e2 * p_bad / M4) * M4 ^ 2) := (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt (e2 * p_bad * M4) := by congr 1; field_simp [hM4_pos.ne']
      have h2 : (1 / α) * (e2 * p_bad) = Real.sqrt (e2 * p_bad * M4) := by
        rw [one_div, inv_mul_eq_div, div_eq_iff hα_pos.ne']
        dsimp only [α]
        rw [← Real.sqrt_mul (by positivity)]
        have hsq : e2 * p_bad * M4 * (e2 * p_bad / M4) = (e2 * p_bad) ^ 2 := by
          field_simp [hM4_pos.ne']
        rw [hsq, Real.sqrt_sq (by positivity)]
      linarith
    unfold unifiedGapWindowCeiling
    dsimp only [L, rOut, e2, Cgap, s0, M4] at heq ⊢
    rw [add_assoc (T_good + _), heq]

/-- Specialization of `unifiedSolution_avgExpectedCost_le_gapWindow_prod` to any positive-mass
`TargetBaseIndependent` slice `E ⊆ HyperSpace H R`. -/
theorem unifiedSolution_avgExpectedCost_le_gapWindow_slice [Countable H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 < adaptTime) (ermWindow : ℕ)
    {E : Set (HyperSpace H R)} (hE : TargetBaseIndependent E) (hpos : 0 < hyperMeasure E)
    {M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ}
    (hM0 : 0 ≤ M_lip) (hS0 : 0 ≤ S_good) (hL0 : 0 ≤ L_good) (hT0 : 0 ≤ T_good) (hp0 : 0 ≤ p_bad)
    (hP0 : 0 ≤ P_rate) (hμ0 : 0 ≤ μ) (hgap0 : 0 ≤ lamGap) (hlam0 : 0 ≤ lamDisc)
    (hlip : ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))
        ∂(hyperSliceMeasure E) ≤ ENNReal.ofReal M_lip)
    {GoodFrame : ℕ → UnifiedSpace H R → Prop}
    (hmG : ∀ n, MeasurableSet {p | GoodFrame n p})
    (hbad : ∀ n, sliceMeasure E {p | ¬ GoodFrame n p} ≤ ENNReal.ofReal p_bad)
    (hgood_sync : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal S_good)
    (hgood_lat : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal (L_good + (unifiedWorld dep p).target n))
    (hgood_trk : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal T_good)
    (hpace : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (paceChangeSq ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead)) T ∂(sliceMeasure E))
      ≤ ENNReal.ofReal P_rate)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂(sliceMeasure E))
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (hgap : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => resumeGapAt ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r) k) T ∂(sliceMeasure E))
      ≤ ENNReal.ofReal lamGap)
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt
            ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
              (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂(sliceMeasure E))
      ≤ ENNReal.ofReal lamDisc) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        (sliceMeasure E) (unifiedWorld dep) lookahead c
      ≤ unifiedGapWindowCeiling dep lookahead c u adaptTime ermWindow
          M_lip S_good L_good T_good p_bad P_rate μ lamGap lamDisc := by
  have := isProbabilityMeasure_hyperSliceMeasure hpos
  exact unifiedSolution_avgExpectedCost_le_gapWindow_prod dep lookahead c hu0 hu1 ha ermWindow
    (hasIndepTargetBase_hyperSliceMeasure hE hpos) hM0 hS0 hL0 hT0 hp0 hP0 hμ0 hgap0 hlam0 hlip
    hmG hbad hgood_sync hgood_lat hgood_trk hpace hmute hgap hdisc

/-- Specialization of `unifiedSolution_avgExpectedCost_le_gapWindow_prod` to the full prior
`unifiedMeasure` (`M_lip = R / 10 ^ 10`). -/
theorem unifiedSolution_avgExpectedCost_le_gapWindow [Countable H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ}
    (ha : 0 < adaptTime) (ermWindow : ℕ)
    {S_good L_good T_good p_bad P_rate μ lamGap lamDisc : ℝ}
    (hS0 : 0 ≤ S_good) (hL0 : 0 ≤ L_good) (hT0 : 0 ≤ T_good) (hp0 : 0 ≤ p_bad)
    (hP0 : 0 ≤ P_rate) (hμ0 : 0 ≤ μ) (hgap0 : 0 ≤ lamGap) (hlam0 : 0 ≤ lamDisc)
    {GoodFrame : ℕ → UnifiedSpace H R → Prop}
    (hmG : ∀ n, MeasurableSet {p | GoodFrame n p})
    (hbad : ∀ n, unifiedMeasure {p | ¬ GoodFrame n p} ≤ ENNReal.ofReal p_bad)
    (hgood_sync : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal S_good)
    (hgood_lat : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal (L_good + (unifiedWorld dep p).target n))
    (hgood_trk : ∀ p n, GoodFrame n p →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal T_good)
    (hpace : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (paceChangeSq ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead)) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal P_rate)
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal (μ * (dep.rate * Real.exp maxClockLogRate)))
    (hgap : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => resumeGapAt ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead r) k) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal lamGap)
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt
            ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
              (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal lamDisc) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ unifiedGapWindowCeiling dep lookahead c u adaptTime ermWindow
          ((R : ℝ) / 10 ^ 10) S_good L_good T_good p_bad P_rate μ lamGap lamDisc :=
  unifiedSolution_avgExpectedCost_le_gapWindow_prod dep lookahead c hu0 hu1 ha ermWindow
    hasIndepTargetBase_hyperMeasure (by positivity) hS0 hL0 hT0 hp0 hP0 hμ0 hgap0 hlam0
    (lintegral_maxDevWanderLipSq_le dep) hmG hbad hgood_sync hgood_lat hgood_trk
    hpace hmute hgap hdisc

end GapWindowCeiling

/-! ## Section 3: Slice Baseline Lower Bounds (`Silence`, `TargetBlind`, `Star`) -/

section SliceBaselineLowerBounds

variable [DecidableEq H]

/-- **`Silence` lower bound under ANY product measure `μ_h.prod dynMeasure`:** holds uniformly for
`unifiedMeasure`, every positive-mass hyperparameter slice `sliceMeasure E`, and every fixed-`θ`
conditional law `(Measure.dirac θ).prod dynMeasure`! -/
theorem prod_silence_leastExpectedCost_ge (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (hR : 0 < R) (μ_h : Measure (HyperSpace H R)) [IsProbabilityMeasure μ_h] :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost (μ_h.prod dynMeasure)
          (unifiedWorld dep) lookahead c := by
  set P := μ_h.prod dynMeasure
  have : IsProbabilityMeasure P := inferInstance
  set ρ := dep.rate * Real.exp (-maxClockLogRate)
  have hρpos : 0 < ρ := mul_pos dep.rate_pos (Real.exp_pos _)
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT_pos : ∀ n, 0 < T n := fun n => by positivity
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let M_p : UnifiedSpace H R → ℝ := fun p =>
    Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
      fun r => max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r))
  have hM_nn : ∀ p, 0 ≤ M_p p := fun p =>
    (le_max_left 0 _).trans (Finset.le_sup'
      (f := fun r => max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r)))
      (Finset.mem_univ ⟨0, hR⟩))
  let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    ENNReal.ofReal ((c.missed : ℝ) * ((ρ * (T n - M_p p) - 1) / T n))
  have hobs_bdd : ∀ n p, obs n p ≤ ENNReal.ofReal ((c.missed : ℝ) * ρ) := fun n p => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ c.missed.coe_nonneg)
    rw [div_le_iff₀ (hT_pos n)]
    nlinarith [hM_nn p, hρpos]
  have hpath : ∀ᵐ p ∂P, ∀ n, obs n p
      ≤ (unifiedWorld dep p).accruedCost
          ((CodedSolution.silence : CodedSolution H R Unit).plays (unifiedWorld dep p) lookahead)
          c (T n) / ENNReal.ofReal (T n) + 0 := by
    refine Eventually.of_forall fun p n => ?_
    rw [add_zero]
    have hpeq : (CodedSolution.silence : CodedSolution H R Unit).plays
        (unifiedWorld dep p) lookahead = fun _ _ => none :=
      funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
    rw [hpeq, world_accruedCost_none_eq]
    have hacc : ENNReal.ofReal (ρ * (T n - M_p p) - 1)
        ≤ (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) (T n) := by
      unfold World.accruedOutputs
      have havg : (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (ρ * (T n - M_p p) - 1)
          = ENNReal.ofReal (ρ * (T n - M_p p) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top R), one_mul]
      rw [← havg]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      rw [← speakerSampleCount_eq_tsum, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := (speakerSampleCount_bounds dep p r (hT_pos n)).1
      have hsup : max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ M_p p :=
        Finset.le_sup' (f := fun r => max 0 (PathSample.devStartTime (extractDyn p.2)
          (dep.device r))) (Finset.mem_univ r)
      have : ρ * (T n - M_p p) ≤ Real.exp (-maxClockLogRate) * dep.rate
          * (T n - max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r))) := by
        simp only [ρ]; nlinarith
      linarith
    dsimp only [obs]
    rw [ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_div_of_pos (hT_pos n), mul_div_assoc]
    exact mul_le_mul_right (ENNReal.div_le_div_right hacc _) _
  have hobs_meas : ∀ n, Measurable (obs n) := by
    intro n
    have hMm : Measurable M_p := by
      let f_r : Fin R → UnifiedSpace H R → ℝ := fun r p =>
        max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r))
      have hfm : ∀ r, Measurable (f_r r) := fun r =>
        measurable_const.max (measurable_const.mul
          ((measurable_pi_apply (DynCoord.devStartG (dep.device r))).comp measurable_snd))
      have hfold_eq : ∀ p, M_p p = Finset.univ.fold max 0 (fun r => f_r r p) := by
        intro p
        have hge : ∀ (s : Finset (Fin R)) (r : Fin R), r ∈ s →
            f_r r p ≤ s.fold max 0 (fun j => f_r j p) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro r hr; exact absurd hr (Finset.notMem_empty r)
          | insert a s ha ih =>
              intro r hr; rw [Finset.fold_insert ha]
              rcases Finset.mem_insert.mp hr with rfl | hrs
              · exact le_max_left _ _
              · exact (ih r hrs).trans (le_max_right _ _)
        have hle : ∀ s : Finset (Fin R), s.fold max 0 (fun j => f_r j p) ≤ M_p p := by
          intro s; induction s using Finset.induction_on with
          | empty => simp only [Finset.fold_empty]; exact hM_nn p
          | insert a s ha ih =>
              rw [Finset.fold_insert ha]
              exact max_le (Finset.le_sup' (f := fun j => f_r j p) (Finset.mem_univ a)) ih
        exact le_antisymm (Finset.sup'_le _ _ fun r hr => hge Finset.univ r hr) (hle Finset.univ)
      have hm_fold : ∀ s : Finset (Fin R), Measurable fun p => s.fold max 0 (fun j => f_r j p) := by
        intro s; induction s using Finset.induction_on with
        | empty => exact measurable_const
        | insert a s ha ih =>
            have : (fun p => (insert a s).fold max 0 (fun j => f_r j p))
                = fun p => max (f_r a p) (s.fold max 0 (fun j => f_r j p)) :=
              funext fun _ => Finset.fold_insert ha
            rw [this]; exact (hfm a).max ih
      rw [show M_p = fun p => Finset.univ.fold max 0 (fun j => f_r j p) from funext hfold_eq]
      exact hm_fold Finset.univ
    exact ((measurable_const.mul (measurable_const.sub hMm) |>.sub measurable_const).div_const _
      |>.const_mul _).ennreal_ofReal
  have htend_pt : ∀ p : UnifiedSpace H R,
      Tendsto (fun n => obs n p) atTop (𝓝 (ENNReal.ofReal ((c.missed : ℝ) * ρ))) := fun p => by
    have h1 : Tendsto (fun n : ℕ => (ρ * (T n - M_p p) - 1) / T n) atTop (𝓝 ρ) := by
      have hrew : ∀ n : ℕ, (ρ * (T n - M_p p) - 1) / T n = ρ - (ρ * M_p p + 1) / T n := fun n => by
        field_simp [(hT_pos n).ne']; ring
      simp_rw [hrew]
      have h0 : Tendsto (fun n : ℕ => (ρ * M_p p + 1) / T n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hT_top
      simpa using tendsto_const_nhds.sub h0
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h1.const_mul (c.missed : ℝ))
  have hfatou : ENNReal.ofReal ((c.missed : ℝ) * ρ)
      ≤ liminf (fun n => ∫⁻ p, obs n p ∂P) atTop := by
    calc ENNReal.ofReal ((c.missed : ℝ) * ρ)
        = ∫⁻ _p, ENNReal.ofReal ((c.missed : ℝ) * ρ) ∂P := by
            rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ p, liminf (fun n => obs n p) atTop ∂P :=
            lintegral_congr fun p => (htend_pt p).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ p, obs n p ∂P) atTop := lintegral_liminf_le hobs_meas
  have hleast :=
    (CodedSolution.silence : CodedSolution H R Unit).limsup_lintegral_le_leastExpectedCost
    (P := P) (world := unifiedWorld dep) (lookahead := lookahead) (c := c)
    hT_top ENNReal.ofReal_ne_top hobs_bdd (e := fun _ => 0) hpath
  rw [limsup_const, add_zero] at hleast
  have heq : (c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate) = (c.missed : ℝ) * ρ := by
    dsimp only [ρ]; ring
  rw [heq]
  exact hfatou.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hleast)

theorem slice_silence_leastExpectedCost_ge (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (hR : 0 < R) {E : Set (HyperSpace H R)} (hpos : 0 < hyperMeasure E) :
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
      ≤ (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost (sliceMeasure E)
          (unifiedWorld dep) lookahead c := by
  have := isProbabilityMeasure_hyperSliceMeasure hpos
  exact prod_silence_leastExpectedCost_ge dep lookahead c hR (hyperSliceMeasure E)

/-- **`TargetBlind` (`FixedDelay`) lower bound under ANY target-base-independent measure
`μ_h.prod dynMeasure`:** identical `unifiedTargetBlindFloor dep c u` holds on every positive-mass
`TargetBaseIndependent` slice (including `wiredLanSlice`, `hybridSlice`, `wifiSlice`,
`congestedWifiSlice`)! -/
theorem prod_targetBlind_leastExpectedCost_ge (dep : Deployment H R)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (htb : TargetBlind τ)
    {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    (hind : HasIndepTargetBase μ_h)
    (hmeas : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T)
    (hstep : ∀ᵐ p ∂(μ_h.prod dynMeasure), τ.WithinStep (unifiedWorld dep p) lookahead u) :
    unifiedTargetBlindFloor dep c u
      ≤ τ.leastExpectedCost (μ_h.prod dynMeasure) (unifiedWorld dep) lookahead c := by
  obtain ⟨μ_nth, hprob_nth, hmap⟩ := hind
  set P := μ_h.prod dynMeasure
  set μ_nt : Measure (NonTargetSpace H R) := μ_nth.prod dynMeasure
  have : IsProbabilityMeasure P := inferInstance
  have : IsProbabilityMeasure μ_nt := inferInstance
  have hmp := measurePreserving_splitTargetEquiv_prod hmap
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedTargetBlindFloor]
  unfold unifiedTargetBlindFloor
  rw [ite_eq_left ⟨hR, hu1⟩]
  set unitMin : ℝ≥0∞ :=
    min ((c.tracking : ℝ≥0∞) * targetBaseSqFloor
          * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
        ((c.missed : ℝ≥0∞) / 7)
  set coeff : ℝ≥0∞ :=
    ENNReal.ofReal ((1 / 4 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
  have hunit_ne_top : coeff * unitMin ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
      (ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num)) (min_le_right _ _))
  set B : ℝ≥0∞ :=
    (c.tracking : ℝ≥0∞) * ENNReal.ofReal ((1 + 2 / dep.rate) * targetBaseSqCap) + coeff * unitMin
  have hB_ne_top : B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, hunit_ne_top⟩
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT_tend : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hM₀_bound : ∀ M₀ : ℕ,
      P (startGoodSet dep (M₀ : ℝ)) * (coeff * unitMin)
        ≤ τ.leastExpectedCost P (unifiedWorld dep) lookahead c := by
    intro M₀
    let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
      min B ((unifiedWorld dep p).accruedCost
        (τ.plays (unifiedWorld dep p) lookahead) c (T n) / ENNReal.ofReal (T n))
    have hobs_bdd : ∀ n p, obs n p ≤ B := fun _ _ => min_le_left _ _
    have hobs_path : ∀ᵐ p ∂P, ∀ n,
        obs n p ≤ (unifiedWorld dep p).accruedCost
          (τ.plays (unifiedWorld dep p) lookahead) c (T n) / ENNReal.ofReal (T n) :=
      ae_of_all _ fun _ _ => min_le_right _ _
    have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (P := P)
      (world := unifiedWorld dep) (lookahead := lookahead) (c := c)
      hT_tend hB_ne_top hobs_bdd (fun _ _ => le_rfl) hobs_path
    have hevent : ∀ᶠ n : ℕ in atTop,
        P (startGoodSet dep (M₀ : ℝ)) * (coeff * unitMin) ≤ ∫⁻ p, obs n p ∂P := by
      have hden : 0 < (1 - u) * Real.exp (-2 * maxClockLogRate) :=
        mul_pos (by linarith) (Real.exp_pos _)
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge
        (16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate)))
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hT_ge1 : (1 : ℝ) ≤ T n := by dsimp only [T]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hT_pos : 0 < T n := lt_of_lt_of_le zero_lt_one hT_ge1
      have hT_big : 16 * ((M₀ : ℝ) + 2 / dep.rate)
          ≤ (1 - u) * Real.exp (-2 * maxClockLogRate) * T n := by
        have h1 : 16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate))
            ≤ T n := by
          have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          dsimp only [T]; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hden.le
        rwa [mul_div_cancel₀ _ hden.ne'] at h2
      have hmeas_obs : Measurable fun x : TargetBaseSpace H R × NonTargetSpace H R =>
          obs n (splitTargetEquiv.symm x) :=
        (measurable_const.min (((hmeas (T n)).div_const _))).comp splitTargetEquiv.symm.measurable
      have hfub : ∫⁻ p, obs n p ∂P
          = ∫⁻ rem, ∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem))
            ∂targetBaseMeasure ∂μ_nt := by
        have h1 := hmp.lintegral_comp (f := fun x => obs n (splitTargetEquiv.symm x)) hmeas_obs
        simp only [MeasurableEquiv.symm_apply_apply] at h1
        rw [h1, lintegral_prod_symm _ hmeas_obs.aemeasurable]
      have hstep_rem : ∀ᵐ rem ∂μ_nt,
          τ.WithinStep (unifiedWorld dep (splitTargetEquiv.symm (zeroTargetBase, rem)))
            lookahead u := by
        have hstep_prod : ∀ᵐ x ∂(targetBaseMeasure.prod μ_nt),
            τ.WithinStep (unifiedWorld dep (splitTargetEquiv.symm x)) lookahead u :=
          hmp.symm.quasiMeasurePreserving.ae hstep
        have hswap : ∀ᵐ y ∂(μ_nt.prod targetBaseMeasure),
            τ.WithinStep (unifiedWorld dep (splitTargetEquiv.symm (Prod.swap y))) lookahead u :=
          (Measure.measurePreserving_swap (μ := μ_nt)
            (ν := targetBaseMeasure)).quasiMeasurePreserving.ae hstep_prod
        filter_upwards [Measure.ae_ae_of_ae_prod hswap] with rem htb_ae
        obtain ⟨tb, htb_ok⟩ := htb_ae.exists
        have hpl_eq := targetBlind_plays_eq htb
          (unifiedWorld_sameExceptTarget dep tb zeroTargetBase rem) lookahead
        intro r k x y hx hy h1 h2
        rw [← hpl_eq] at hx hy
        exact htb_ok r k x y hx hy h1 h2
      let startGoodNT : Set (NonTargetSpace H R) :=
        {rem | ∀ r : Fin R, PathSample.devStartTime (extractDyn rem.2) (dep.device r) ≤ (M₀ : ℝ)}
      have hsg_m : MeasurableSet startGoodNT := by
        have heq : startGoodNT = ⋂ r : Fin R,
            {rem : NonTargetSpace H R | 10 * rem.2 (.devStartG (dep.device r)) ≤ (M₀ : ℝ)} := by
          ext rem; simp [startGoodNT, PathSample.devStartTime, extractDyn, extractDynCoord]
        rw [heq]
        exact MeasurableSet.iInter fun r => measurableSet_le
          (measurable_const.mul ((measurable_pi_apply (DynCoord.devStartG (dep.device r))).comp
            measurable_snd)) measurable_const
      have hsg_meas : μ_nt startGoodNT = P (startGoodSet dep (M₀ : ℝ)) := by
        have hpre : splitTargetEquiv ⁻¹' (Set.univ ×ˢ startGoodNT) = startGoodSet dep (M₀ : ℝ) := by
          ext p
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
            startGoodNT, startGoodSet, Set.mem_ofPred_eq]
          rfl
        rw [← hpre, hmp.measure_preimage (MeasurableSet.univ.prod hsg_m).nullMeasurableSet,
          Measure.prod_prod, measure_univ, one_mul]
      have hfiber : ∀ᵐ rem ∂μ_nt, rem ∈ startGoodNT →
          coeff * unitMin ≤ ∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem)) ∂targetBaseMeasure := by
        filter_upwards [hstep_rem] with rem hstep_r hrem_sg
        set p0 : UnifiedSpace H R := splitTargetEquiv.symm (zeroTargetBase, rem)
        set w0 := unifiedWorld dep p0
        set plays0 := τ.plays w0 lookahead
        set N := Nat.ceil (Real.exp maxClockLogRate * dep.rate * T n) + 1
        have hsim_all : ∀ tb,
            SameExceptTarget (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))) w0 :=
          fun tb => unifiedWorld_sameExceptTarget dep tb zeroTargetBase rem
        have hpl_all : ∀ tb,
            τ.plays (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))) lookahead = plays0 :=
          fun tb => targetBlind_plays_eq htb (hsim_all tb) lookahead
        set M : Fin R → ℕ := fun r =>
          ∑ k ∈ Finset.range (speakerSampleCount dep p0 r (T n)), missedAt (plays0 r) k
        set missedAvg : ℝ≥0∞ :=
          ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞)) / ENNReal.ofReal (T n)
        by_cases hmis_big : coeff * unitMin ≤ missedAvg
        · have hpt : ∀ tb : TargetBaseSpace H R,
              coeff * unitMin ≤ obs n (splitTargetEquiv.symm (tb, rem)) := fun tb => by
            dsimp only [obs]
            refine le_min (le_add_self) (hmis_big.trans (ENNReal.div_le_div_right ?_ _))
            rw [hpl_all tb]
            set w := unifiedWorld dep (splitTargetEquiv.symm (tb, rem))
            have hspk_eq : w.speaker = w0.speaker := (hsim_all tb).speaker
            have hmis_le : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞)
                ≤ (c.missed : ℝ≥0∞) * w.accruedOutputs
                    (fun r k => (missedAt (plays0 r) k : ℝ≥0∞)) (T n) := by
              unfold World.accruedOutputs
              conv_rhs => rw [mul_left_comm, Finset.mul_sum]
              refine mul_le_mul_right (Finset.sum_le_sum fun r _ => mul_le_mul_right ?_ _) _
              dsimp only [M]; rw [Nat.cast_sum]
              refine (Finset.sum_le_sum fun k hk => ?_).trans (sum_le_tsum _)
              have hout_lt : (w.speaker r).out k < T n := by
                rw [hspk_eq]
                exact not_le.mp
                  (Nat.find_min (exists_out_ge dep p0 r (T n)) (Finset.mem_range.mp hk))
              rw [ite_eq_left hout_lt]
            unfold World.accruedCost
            exact hmis_le.trans (le_trans le_add_self (le_add_right le_rfl))
          calc coeff * unitMin = ∫⁻ _tb, coeff * unitMin ∂targetBaseMeasure := by
                rw [lintegral_const, measure_univ, mul_one]
            _ ≤ _ := lintegral_mono hpt
        · have hmis_lt : missedAvg ≤ coeff * unitMin := (not_le.mp hmis_big).le
          let capTrk : Fin R → TargetBaseSpace H R → ℝ≥0∞ := fun r tb =>
            (c.tracking : ℝ≥0∞) * ∑ m ∈ (Finset.range N).filter
                (fun m => w0.source.capture m < T n ∧ (w0.latency plays0 r m).isSome),
                min (ENNReal.ofReal targetBaseSqCap)
                  ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt plays0 r m)
                  * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)
          have hcap_le_B : ∀ tb : TargetBaseSpace H R,
              ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb) / ENNReal.ofReal (T n)
                + missedAvg ≤ B := by
            intro tb
            refine add_le_add ?_ hmis_lt
            have hN_le : (N : ℝ) * (Real.exp (-maxClockLogRate) / dep.rate)
                ≤ (1 + 2 / dep.rate) * T n := by
              have hcl : (Nat.ceil (Real.exp maxClockLogRate * dep.rate * T n) : ℝ)
                  < Real.exp maxClockLogRate * dep.rate * T n + 1 :=
                Nat.ceil_lt_add_one (by have := dep.rate_pos; positivity)
              have hNr : (N : ℝ) ≤ Real.exp maxClockLogRate * dep.rate * T n + 2 := by
                dsimp only [N]; push_cast; linarith
              have hmul : (Real.exp maxClockLogRate * dep.rate * T n + 2)
                    * (Real.exp (-maxClockLogRate) / dep.rate)
                  = T n + 2 * Real.exp (-maxClockLogRate) / dep.rate := by
                have hne : dep.rate ≠ 0 := dep.rate_pos.ne'
                have hex : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
                  rw [← Real.exp_add]; simp
                field_simp [hne]
                linear_combination (dep.rate * T n) * hex
              have he1 : Real.exp (-maxClockLogRate) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by linarith [maxClockLogRate_pos])
              have h1 := mul_le_mul_of_nonneg_right hNr
                (div_nonneg (Real.exp_pos (-maxClockLogRate)).le dep.rate_pos.le)
              have h2 : 2 * Real.exp (-maxClockLogRate) / dep.rate ≤ (2 / dep.rate) * T n := by
                have h3 : 2 * Real.exp (-maxClockLogRate) / dep.rate ≤ 2 / dep.rate := by
                  rw [mul_div_right_comm]
                  exact mul_le_of_le_one_right (div_nonneg two_pos.le dep.rate_pos.le) he1
                nlinarith [div_pos two_pos dep.rate_pos]
              have hdist : (1 + 2 / dep.rate) * T n = T n + (2 / dep.rate) * T n := by ring
              linarith
            have hcap_each : ∀ r : Fin R, capTrk r tb
                ≤ (c.tracking : ℝ≥0∞) * ENNReal.ofReal ((1 + 2 / dep.rate) * targetBaseSqCap)
                  * ENNReal.ofReal (T n) := fun r => by
              dsimp only [capTrk]
              have hsum_le : ∑ m ∈ (Finset.range N).filter
                    (fun m => w0.source.capture m < T n ∧ (w0.latency plays0 r m).isSome),
                    min (ENNReal.ofReal targetBaseSqCap)
                      ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt plays0 r m)
                      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)
                  ≤ (N : ℝ≥0∞) * (ENNReal.ofReal targetBaseSqCap
                      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)) := by
                calc _ ≤ ∑ _m ∈ (Finset.range N).filter
                          (fun m => w0.source.capture m < T n ∧ (w0.latency plays0 r m).isSome),
                          (ENNReal.ofReal targetBaseSqCap
                            * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)) :=
                        Finset.sum_le_sum fun _ _ => mul_le_mul_left (min_le_left _ _) _
                  _ = (((Finset.range N).filter _).card : ℝ≥0∞)
                        * (ENNReal.ofReal targetBaseSqCap
                            * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (N : ℝ≥0∞) * _ := by
                        refine mul_le_mul_left ?_ _
                        exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
              refine (mul_le_mul_right hsum_le _).trans ?_
              rw [mul_assoc]
              refine mul_le_mul_right ?_ _
              have hr1 : (N : ℝ≥0∞) * (ENNReal.ofReal targetBaseSqCap
                    * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
                  = ENNReal.ofReal ((N : ℝ) * (Real.exp (-maxClockLogRate) / dep.rate)
                      * targetBaseSqCap) := by
                rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul targetBaseSqCap_pos.le,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
                congr 1; ring
              have hr2 :
                  ENNReal.ofReal ((1 + 2 / dep.rate) * targetBaseSqCap) * ENNReal.ofReal (T n)
                  = ENNReal.ofReal (((1 + 2 / dep.rate) * T n) * targetBaseSqCap) := by
                rw [← ENNReal.ofReal_mul (by
                  have := dep.rate_pos; have := targetBaseSqCap_pos; positivity)]
                congr 1; ring
              rw [hr1, hr2]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right hN_le targetBaseSqCap_pos.le)
            rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hT_pos).ne')
              (Or.inl ENNReal.ofReal_ne_top)]
            calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb
                ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                    ((c.tracking : ℝ≥0∞) * ENNReal.ofReal ((1 + 2 / dep.rate) * targetBaseSqCap)
                      * ENNReal.ofReal (T n)) :=
                  mul_le_mul_right (Finset.sum_le_sum fun r _ => hcap_each r) _
              _ = (c.tracking : ℝ≥0∞) * ENNReal.ofReal ((1 + 2 / dep.rate) * targetBaseSqCap)
                    * ENNReal.ofReal (T n) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← mul_assoc,
                    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top R),
                    one_mul]
          have hcap_le_cost : ∀ tb : TargetBaseSpace H R,
              ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb) / ENNReal.ofReal (T n) + missedAvg
                ≤ (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).accruedCost
                    (τ.plays (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))) lookahead) c (T n)
                    / ENNReal.ofReal (T n) := fun tb => by
            rw [hpl_all tb, ← ENNReal.add_div]
            refine ENNReal.div_le_div_right ?_ _
            set w := unifiedWorld dep (splitTargetEquiv.symm (tb, rem))
            have hsrc_eq : w.source = w0.source := (hsim_all tb).source
            have hspk_eq : w.speaker = w0.speaker := (hsim_all tb).speaker
            have htrk_le : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb
                ≤ (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays0) (T n) := by
              unfold World.accruedFrames World.trackingCost
              have htsum_sum : ∀ (s : Finset (Fin R)) (f : Fin R → ℕ → ℝ≥0∞),
                  ∑' m, ∑ r ∈ s, f r m = ∑ r ∈ s, ∑' m, f r m := by
                intro s f
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [tsum_add, ih]
              have hrw : (c.tracking : ℝ≥0∞) * ∑' m, (if w.source.capture m < T n then
                    ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.trackingAt plays0 r m)
                      * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
                  = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.tracking : ℝ≥0∞) * ∑' m,
                      (if w.source.capture m < T n then
                        w.trackingAt plays0 r m
                          * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m)
                        else 0) := by
                rw [← ENNReal.tsum_mul_left]
                have hinner : ∀ m, (c.tracking : ℝ≥0∞) * (if w.source.capture m < T n then
                      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.trackingAt plays0 r m)
                        * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
                    = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.tracking : ℝ≥0∞)
                        * (if w.source.capture m < T n then
                          w.trackingAt plays0 r m
                            * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m)
                          else 0) := by
                  intro m; split_ifs
                  · rw [mul_assoc ((R : ℝ≥0∞)⁻¹), mul_left_comm (c.tracking : ℝ≥0∞),
                      Finset.sum_mul, Finset.mul_sum]
                  · simp
                simp_rw [hinner, ENNReal.tsum_mul_left]
                congr 1; rw [htsum_sum]
                exact Finset.sum_congr rfl fun _ _ => ENNReal.tsum_mul_left
              rw [hrw]
              refine mul_le_mul_right (Finset.sum_le_sum fun r _ => mul_le_mul_right ?_ _) _
              refine (Finset.sum_le_sum fun m hm => ?_).trans (sum_le_tsum _)
              have hlt : w.source.capture m < T n := by
                rw [hsrc_eq]; exact (Finset.mem_filter.mp hm).2.1
              rw [ite_eq_left hlt]
              have hdt_ge : Real.exp (-maxClockLogRate) / dep.rate
                  ≤ w.source.capture (m + 1) - w.source.capture m := by
                have h := (unifiedWorld_capture_sub_bounds dep (splitTargetEquiv.symm (tb, rem))
                  (Nat.le_succ m)).1
                have hc : (((m + 1 : ℕ) : ℝ) - (m : ℝ)) / dep.rate = 1 / dep.rate := by
                  push_cast; ring
                rw [hc, mul_one_div] at h; exact h
              exact mul_le_mul' (min_le_right _ _) (ENNReal.ofReal_le_ofReal hdt_ge)
            have hmis_le : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞)
                ≤ (c.missed : ℝ≥0∞) * w.accruedOutputs
                    (fun r k => (missedAt (plays0 r) k : ℝ≥0∞)) (T n) := by
              unfold World.accruedOutputs
              conv_rhs => rw [mul_left_comm, Finset.mul_sum]
              refine mul_le_mul_right (Finset.sum_le_sum fun r _ => mul_le_mul_right ?_ _) _
              dsimp only [M]; rw [Nat.cast_sum]
              refine (Finset.sum_le_sum fun k hk => ?_).trans (sum_le_tsum _)
              have hout_lt : (w.speaker r).out k < T n := by
                rw [hspk_eq]
                exact not_le.mp
                  (Nat.find_min (exists_out_ge dep p0 r (T n)) (Finset.mem_range.mp hk))
              rw [ite_eq_left hout_lt]
            unfold World.accruedCost
            calc _ ≤ (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays0) (T n)
                    + (c.missed : ℝ≥0∞) * w.accruedOutputs
                        (fun r k => (missedAt (plays0 r) k : ℝ≥0∞)) (T n) :=
                  add_le_add htrk_le hmis_le
              _ ≤ _ := by
                  have h1 : (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays0) (T n)
                      ≤ (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays0) (T n)
                        + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays0) (T n)
                        + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays0) (T n)
                        + (c.roughness : ℝ≥0∞)
                            * w.accruedOutputs (w.roughnessCost plays0) (T n) :=
                    le_add_self.trans (le_add_right le_rfl)
                  exact (add_le_add h1 le_rfl).trans (le_add_right le_rfl)
          have hobs_ge : ∀ tb : TargetBaseSpace H R,
              ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb) / ENNReal.ofReal (T n) + missedAvg
                ≤ obs n (splitTargetEquiv.symm (tb, rem)) := fun tb =>
            le_min (hcap_le_B tb) (hcap_le_cost tb)
          have hcap_meas : ∀ (r : Fin R) (m : ℕ),
              Measurable fun tb : TargetBaseSpace H R =>
                min (ENNReal.ofReal targetBaseSqCap)
                  ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt plays0 r m)
                  * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate) := fun r m => by
            cases hl : w0.latency plays0 r m with
            | none =>
                have hzero : (fun tb : TargetBaseSpace H R =>
                      min (ENNReal.ofReal targetBaseSqCap)
                        ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt
                          plays0 r m)
                        * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
                    = fun _ => 0 := funext fun tb => by
                  have hlat : (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).latency
                      plays0 r m = none := by
                    unfold World.latency World.playTime at hl ⊢
                    rw [(hsim_all tb).source, (hsim_all tb).speaker]; exact hl
                  simp [World.trackingAt, hlat]
                rw [hzero]; exact measurable_const
            | some l =>
                have htrk_eq : ∀ tb : TargetBaseSpace H R,
                    (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt plays0 r m
                      = ENNReal.ofReal ((l - PathSample.targetLatencyAt
                          (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                          (w0.source.capture m)) ^ 2) := fun tb => by
                  have hlat : (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).latency
                      plays0 r m = some l := by
                    unfold World.latency World.playTime at hl ⊢
                    rw [(hsim_all tb).source, (hsim_all tb).speaker]; exact hl
                  unfold World.trackingAt; rw [hlat]; dsimp only
                  change ENNReal.ofReal ((l - PathSample.targetLatencyAt _
                    ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).source.capture m)) ^ 2)
                    = _
                  rw [(hsim_all tb).source]
                simp_rw [htrk_eq]
                have hmt : Measurable fun tb : TargetBaseSpace H R =>
                    PathSample.targetLatencyAt (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                      (w0.source.capture m) := by
                  have h1 : Measurable fun tb : TargetBaseSpace H R =>
                      (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).target m :=
                    ((unifiedWorld_measurableWorld dep).target m).comp
                      (splitTargetEquiv.symm.measurable.comp
                        (measurable_id.prodMk (measurable_const (a := rem))))
                  have heq : (fun tb : TargetBaseSpace H R =>
                        (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).target m)
                      = fun tb => PathSample.targetLatencyAt
                          (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                          (w0.source.capture m) := funext fun tb => by
                    change PathSample.targetLatencyAt _
                      ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).source.capture m) = _
                    rw [(hsim_all tb).source]
                  rwa [← heq]
                exact (measurable_const.min
                  (((measurable_const.sub hmt).pow_const 2).ennreal_ofReal)).mul_const _
          have hper_spk : ∀ r : Fin R,
              ENNReal.ofReal (T n) * (coeff * unitMin)
                ≤ (∫⁻ tb, capTrk r tb ∂targetBaseMeasure)
                  + (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞) := by
            intro r
            set Cov := (Finset.range N).filter fun m =>
              w0.source.capture m < T n ∧ (w0.latency plays0 r m).isSome
            dsimp only [capTrk]
            rw [lintegral_const_mul _ (Finset.measurable_sum _ fun m _ => hcap_meas r m),
              lintegral_finsetSum _ fun m _ => hcap_meas r m]
            have htrk_each : ∀ m ∈ Cov,
                targetBaseSqFloor * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)
                  ≤ ∫⁻ tb, min (ENNReal.ofReal targetBaseSqCap)
                        ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt
                          plays0 r m)
                      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)
                    ∂targetBaseMeasure := by
              intro m hm
              obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hm).2.2
              have hlat_eq : ∀ tb,
                  min (ENNReal.ofReal targetBaseSqCap)
                    ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt plays0 r m)
                  = min (ENNReal.ofReal targetBaseSqCap)
                      (ENNReal.ofReal ((l - PathSample.targetLatencyAt
                        (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                        (w0.source.capture m)) ^ 2)) := fun tb => by
                congr 1; unfold World.trackingAt
                have hlat : (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).latency
                    plays0 r m = some l := by
                  unfold World.latency World.playTime at hl ⊢
                  rw [(hsim_all tb).source, (hsim_all tb).speaker]; exact hl
                rw [hlat]
                change ENNReal.ofReal ((l - PathSample.targetLatencyAt _
                  ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).source.capture m)) ^ 2)
                  = _
                rw [(hsim_all tb).source]
              simp_rw [hlat_eq]
              have hm_min : Measurable fun tb : TargetBaseSpace H R =>
                  min (ENNReal.ofReal targetBaseSqCap)
                    (ENNReal.ofReal ((l - PathSample.targetLatencyAt
                      (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                      (w0.source.capture m)) ^ 2)) := by
                have hmt : Measurable fun tb : TargetBaseSpace H R =>
                    PathSample.targetLatencyAt (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                      (w0.source.capture m) := by
                  have h1 : Measurable fun tb : TargetBaseSpace H R =>
                      (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).target m :=
                    ((unifiedWorld_measurableWorld dep).target m).comp
                      (splitTargetEquiv.symm.measurable.comp
                        (measurable_id.prodMk (measurable_const (a := rem))))
                  have heq : (fun tb : TargetBaseSpace H R =>
                        (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).target m)
                      = fun tb => PathSample.targetLatencyAt
                          (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                          (w0.source.capture m) := funext fun tb => by
                    change PathSample.targetLatencyAt _
                      ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).source.capture m) = _
                    rw [(hsim_all tb).source]
                  rwa [← heq]
                exact measurable_const.min
                  (((measurable_const.sub hmt).pow_const 2).ennreal_ofReal)
              rw [lintegral_mul_const _ hm_min]
              exact mul_le_mul_left (lintegral_targetBase_sq_cap_ge rem (w0.source.capture m) l) _
            have hcov_bd := unifiedWorld_covered_add_missed_ge dep lookahead τ hu0 hu1 p0 hstep_r
              r (Nat.cast_nonneg M₀) hrem_sg hT_pos hT_big
            have hcov_enn :
                ENNReal.ofReal (T n) * coeff ≤ (Cov.card : ℝ≥0∞) + 7 * (M r : ℝ≥0∞) := by
              have hmul : ENNReal.ofReal (T n) * coeff
                  = ENNReal.ofReal
                      ((1 / 4 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate * T n) := by
                dsimp only [coeff]
                rw [← ENNReal.ofReal_mul hT_pos.le]; congr 1; ring
              rw [hmul]
              have hrhs : ENNReal.ofReal ((Cov.card : ℝ) + 7 * (M r : ℝ))
                  = (Cov.card : ℝ≥0∞) + 7 * (M r : ℝ≥0∞) := by
                rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity), ENNReal.ofReal_natCast,
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
              rw [← hrhs]
              exact ENNReal.ofReal_le_ofReal hcov_bd
            calc ENNReal.ofReal (T n) * (coeff * unitMin)
                = (ENNReal.ofReal (T n) * coeff) * unitMin := by ring
              _ ≤ ((Cov.card : ℝ≥0∞) + 7 * (M r : ℝ≥0∞)) * unitMin := mul_le_mul_left hcov_enn _
              _ = (Cov.card : ℝ≥0∞) * unitMin + (7 * (M r : ℝ≥0∞)) * unitMin := add_mul _ _ _
              _ ≤ (Cov.card : ℝ≥0∞) * ((c.tracking : ℝ≥0∞) * targetBaseSqFloor
                      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
                    + (7 * (M r : ℝ≥0∞)) * ((c.missed : ℝ≥0∞) / 7) :=
                    add_le_add (mul_le_mul_right (min_le_left _ _) _)
                      (mul_le_mul_right (min_le_right _ _) _)
              _ = (c.tracking : ℝ≥0∞) * ∑ _m ∈ Cov,
                      (targetBaseSqFloor
                        * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
                    + (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞) := by
                    congr 1
                    · rw [Finset.sum_const, nsmul_eq_mul]; ring
                    · rw [mul_comm (7 : ℝ≥0∞) (M r : ℝ≥0∞), mul_assoc,
                        ENNReal.mul_div_cancel (by norm_num) (by norm_num), mul_comm]
              _ ≤ _ := add_le_add (mul_le_mul_right (Finset.sum_le_sum htrk_each) _) le_rfl
          have havg_const : (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, (ENNReal.ofReal (T n) * (coeff * unitMin))
              = ENNReal.ofReal (T n) * (coeff * unitMin) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top R),
              one_mul]
          have htot_ge : ENNReal.ofReal (T n) * (coeff * unitMin)
              ≤ (∫⁻ tb, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb ∂targetBaseMeasure)
                + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞) := by
            calc ENNReal.ofReal (T n) * (coeff * unitMin)
                = (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, (ENNReal.ofReal (T n) * (coeff * unitMin)) :=
                    havg_const.symm
              _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                    ((∫⁻ tb, capTrk r tb ∂targetBaseMeasure)
                      + (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞)) :=
                    mul_le_mul_right (Finset.sum_le_sum fun r _ => hper_spk r) _
              _ = ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ tb, capTrk r tb ∂targetBaseMeasure)
                    + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞) := by
                    rw [Finset.sum_add_distrib, mul_add]
              _ = _ := by
                    congr 1
                    rw [lintegral_const_mul' _ _
                        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
                      lintegral_finsetSum _ fun r _ => (Finset.measurable_sum _ fun m _ =>
                        hcap_meas r m).const_mul _]
          have hdiv_ge : coeff * unitMin
              ≤ ∫⁻ tb, (((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb)
                  / ENNReal.ofReal (T n) + missedAvg)
                ∂targetBaseMeasure := by
            have hmeas_sum : Measurable fun tb => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb :=
              (Finset.measurable_sum _ fun r _ =>
                (Finset.measurable_sum _ fun m _ => hcap_meas r m).const_mul _).const_mul _
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
            dsimp only [missedAvg]
            simp_rw [div_eq_mul_inv]
            rw [lintegral_mul_const _ hmeas_sum, ← add_mul]
            simp_rw [← div_eq_mul_inv]
            rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hT_pos).ne')
              (Or.inl ENNReal.ofReal_ne_top), mul_comm]
            exact htot_ge
          exact hdiv_ge.trans (lintegral_mono hobs_ge)
      rw [hfub, ← hsg_meas]
      calc μ_nt startGoodNT * (coeff * unitMin)
          = ∫⁻ rem in startGoodNT, (coeff * unitMin) ∂μ_nt := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ rem in startGoodNT,
              (∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem)) ∂targetBaseMeasure) ∂μ_nt :=
              setLIntegral_mono_ae' hsg_m hfiber
        _ ≤ ∫⁻ rem, (∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem)) ∂targetBaseMeasure) ∂μ_nt :=
              setLIntegral_le_lintegral startGoodNT _
    exact (le_liminf_of_le (by isBoundedDefault) hevent).trans
      ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hrf)
  have hstart_lim : Tendsto (fun M₀ : ℕ => P (startGoodSet dep (M₀ : ℝ))) atTop (𝓝 1) := by
    have hmono : Monotone fun M₀ : ℕ => startGoodSet dep (M₀ : ℝ) := fun a b hab p hp r =>
      (hp r).trans (by exact_mod_cast hab)
    have hunion : (⋃ M₀ : ℕ, startGoodSet dep (M₀ : ℝ)) = Set.univ := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, startGoodSet, Set.mem_ofPred_eq]
      set M := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
        fun r => PathSample.devStartTime (extractDyn p.2) (dep.device r)
      obtain ⟨N, hN⟩ := exists_nat_ge M
      exact ⟨N, fun r => (Finset.le_sup'
        (f := fun r => PathSample.devStartTime (extractDyn p.2) (dep.device r))
        (Finset.mem_univ r)).trans hN⟩
    have hlim := MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) hmono
    rwa [hunion, measure_univ] at hlim
  have hlim := ENNReal.Tendsto.mul_const hstart_lim (b := coeff * unitMin) (Or.inr hunit_ne_top)
  rw [one_mul] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hM₀_bound)

theorem slice_targetBlind_leastExpectedCost_ge (dep : Deployment H R)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (htb : TargetBlind τ)
    {E : Set (HyperSpace H R)} (hE : TargetBaseIndependent E) (hpos : 0 < hyperMeasure E)
    (hmeas : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T)
    (hstep : ∀ᵐ p ∂sliceMeasure E, τ.WithinStep (unifiedWorld dep p) lookahead u) :
    unifiedTargetBlindFloor dep c u
      ≤ τ.leastExpectedCost (sliceMeasure E) (unifiedWorld dep) lookahead c := by
  have := isProbabilityMeasure_hyperSliceMeasure hpos
  exact prod_targetBlind_leastExpectedCost_ge dep τ lookahead c hu0 hu1 htb
    (hasIndepTargetBase_hyperSliceMeasure hE hpos) hmeas hstep

/-- Hyperparameter slice pulled back from a measurable set `E_s ⊆ StaticHyperSpace H R`. -/
def staticHyperSlice (E_s : Set (StaticHyperSpace H R)) : Set (HyperSpace H R) :=
  {θ : HyperSpace H R | (fun c : StaticHyperCoord H R => θ c.1) ∈ E_s}

/-- Conditional probability measure on `StaticHyperSpace H R` restricted to `E_s`. -/
def staticHyperSliceMeasure (E_s : Set (StaticHyperSpace H R)) : Measure (StaticHyperSpace H R) :=
  (staticHyperMeasure E_s)⁻¹ • staticHyperMeasure.restrict E_s

omit [DecidableEq H] in
theorem targetBaseIndependent_staticHyperSlice {E_s : Set (StaticHyperSpace H R)}
    (hE_s : MeasurableSet E_s) :
    TargetBaseIndependent (staticHyperSlice E_s) := by
  let proj : NonTargetHyperSpace H R → StaticHyperSpace H R := fun y c =>
    y ⟨c.1, by
      intro htb
      cases hc : c.1 with
      | targetRegimeParam idx m =>
          have hdyn := c.2
          rw [hc] at hdyn
          simp [isDynHyper] at hdyn
      | _ => simp [isTargetBaseCoord, hc] at htb⟩
  have hm_proj : Measurable proj :=
    Measurable.of_eval fun c => measurable_pi_apply _
  refine ⟨proj ⁻¹' E_s, hE_s.preimage hm_proj, ?_⟩
  ext θ
  simp only [staticHyperSlice, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_ofPred_eq]
  rfl

omit [DecidableEq H] in
theorem hyperMeasure_staticHyperSlice {E_s : Set (StaticHyperSpace H R)}
    (hE_s : MeasurableSet E_s) :
    hyperMeasure (staticHyperSlice E_s) = staticHyperMeasure E_s := by
  have hpre_raw : (fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
        assembleRaw a.1 a.2) ⁻¹' (staticHyperSlice E_s ×ˢ Set.univ)
      = E_s ×ˢ Set.univ := by
    ext ⟨θ_s, θ_d, ω⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, staticHyperSlice,
      Set.mem_ofPred_eq]
    have heq : (fun c : StaticHyperCoord H R => (assembleRaw θ_s (θ_d, ω)).1 c.1) = θ_s := by
      funext c
      simp [assembleRaw, mergePi, c.2]
    rw [heq]
  have h1 : unifiedMeasure (staticHyperSlice E_s ×ˢ Set.univ)
      = (staticHyperMeasure.prod (condMeasure (H := H) (R := R))) (E_s ×ˢ Set.univ) := by
    rw [← map_assembleRaw_eq, Measure.map_apply measurable_assembleRaw
      ((targetBaseIndependent_staticHyperSlice hE_s).measurableSet.prod MeasurableSet.univ),
      hpre_raw]
  unfold unifiedMeasure at h1
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one] at h1
  exact h1

omit [DecidableEq H] in
theorem map_assembleRaw_staticSlice_eq {E_s : Set (StaticHyperSpace H R)}
    (hE_s : MeasurableSet E_s) :
    Measure.map (fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
        assembleRaw a.1 a.2) ((staticHyperSliceMeasure E_s).prod (condMeasure (H := H) (R := R)))
      = sliceMeasure (staticHyperSlice E_s) := by
  have hmeas_eq := hyperMeasure_staticHyperSlice hE_s
  ext A hA
  rw [Measure.map_apply measurable_assembleRaw hA]
  have hsmul_l : (staticHyperSliceMeasure E_s).prod (condMeasure (H := H) (R := R))
      = (staticHyperMeasure E_s)⁻¹ • (staticHyperMeasure.restrict E_s).prod
          (condMeasure (H := H) (R := R)) := by
    ext B hB
    rw [smul_apply, smul_eq_mul, Measure.prod_apply hB, Measure.prod_apply hB,
      staticHyperSliceMeasure, lintegral_smul_measure, smul_eq_mul]
  have hsmul_r : sliceMeasure (staticHyperSlice E_s)
      = (staticHyperMeasure E_s)⁻¹ • (hyperMeasure.restrict (staticHyperSlice E_s)).prod
          (dynMeasure (H := H) (R := R)) := by
    ext B hB
    rw [smul_apply, smul_eq_mul, sliceMeasure, hyperSliceMeasure, hmeas_eq,
      Measure.prod_apply hB, Measure.prod_apply hB, lintegral_smul_measure, smul_eq_mul]
  rw [hsmul_l, hsmul_r, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  have hpre_E : (fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
        assembleRaw a.1 a.2) ⁻¹' (A ∩ (staticHyperSlice E_s ×ˢ Set.univ))
      = ((fun a => assembleRaw a.1 a.2) ⁻¹' A) ∩ (E_s ×ˢ Set.univ) := by
    ext ⟨θ_s, θ_d, ω⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      staticHyperSlice, Set.mem_ofPred_eq]
    have heq : (fun c : StaticHyperCoord H R => (assembleRaw θ_s (θ_d, ω)).1 c.1) = θ_s := by
      funext c; simp [assembleRaw, mergePi, c.2]
    rw [heq]
  have hlhs : ((staticHyperMeasure.restrict E_s).prod (condMeasure (H := H) (R := R)))
        ((fun a => assembleRaw a.1 a.2) ⁻¹' A)
      = (staticHyperMeasure.prod (condMeasure (H := H) (R := R)))
        (((fun a => assembleRaw a.1 a.2) ⁻¹' A) ∩ (E_s ×ˢ Set.univ)) := by
    have hAm := hA.preimage measurable_assembleRaw
    rw [Measure.prod_apply hAm, Measure.prod_apply (hAm.inter (hE_s.prod MeasurableSet.univ)),
      ← lintegral_indicator hE_s]
    refine lintegral_congr fun θ_s => ?_
    by_cases hθ : θ_s ∈ E_s
    · rw [Set.indicator_of_mem hθ]; congr 1; ext q; simp [hθ]
    · rw [Set.indicator_of_notMem hθ]
      have hemp : Prod.mk θ_s ⁻¹'
          (((fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
            assembleRaw a.1 a.2) ⁻¹' A) ∩ (E_s ×ˢ Set.univ)) = ∅ := by
        ext q; simp [hθ]
      rw [hemp, measure_empty]
  have hrhs : ((hyperMeasure.restrict (staticHyperSlice E_s)).prod (dynMeasure (H := H) (R := R))) A
      = unifiedMeasure (A ∩ (staticHyperSlice E_s ×ˢ Set.univ)) := by
    have hEm := (targetBaseIndependent_staticHyperSlice hE_s).measurableSet
    rw [Measure.prod_apply hA, unifiedMeasure,
      Measure.prod_apply (hA.inter (hEm.prod MeasurableSet.univ)), ← lintegral_indicator hEm]
    refine lintegral_congr fun θ => ?_
    by_cases hθ : θ ∈ staticHyperSlice E_s
    · rw [Set.indicator_of_mem hθ]; congr 1; ext ω; simp [hθ]
    · rw [Set.indicator_of_notMem hθ]
      have hemp : Prod.mk θ ⁻¹' (A ∩ (staticHyperSlice E_s ×ˢ Set.univ)) = ∅ := by
        ext ω; simp [hθ]
      rw [hemp, measure_empty]
  rw [hlhs, hrhs, ← hpre_E, ← map_assembleRaw_eq,
    Measure.map_apply measurable_assembleRaw
      (hA.inter ((targetBaseIndependent_staticHyperSlice hE_s).measurableSet.prod
        MeasurableSet.univ))]

/-- **`Star` Graph-Laplacian lower bound on ANY positive-mass static-hyperparameter slice `E_s`:**
integrates `UnifiedStarBound.cond_star_longRun_gaugeAsym_liminf` over `staticHyperSliceMeasure E_s`
via Fatou's lemma. -/
theorem staticSlice_star_leastExpectedCost_ge [Fintype H] {Msg : Type}
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights)
    {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (u : H → ℝ) (hu_s : u dep.sender = 0)
    {E_s : Set (StaticHyperSpace H R)} (hE_s : MeasurableSet E_s)
    (hpos : 0 < staticHyperMeasure E_s)
    (τ : CodedSolution H R Msg) (hstar : τ.IsStar dep.sender)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace H R → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice E_s),
      τ.WithinStep (unifiedWorld dep p) lookahead uMax) :
    ∫⁻ θ_s, ENNReal.ofReal
        (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂(staticHyperSliceMeasure E_s)
      ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice E_s))
          (unifiedWorld dep) lookahead c := by
  have hposE : 0 < hyperMeasure (staticHyperSlice E_s) := by
    rwa [hyperMeasure_staticHyperSlice hE_s]
  have : IsProbabilityMeasure (staticHyperSliceMeasure E_s) := ⟨by
    unfold staticHyperSliceMeasure
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)⟩
  have : IsProbabilityMeasure (sliceMeasure (staticHyperSlice E_s)) :=
    isProbabilityMeasure_sliceMeasure hposE
  have hmap := map_assembleRaw_staticSlice_eq hE_s
  choose F hFm hF_eq using hacc
  set M₀ : ℝ≥0∞ := ENNReal.ofReal ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))
  have hstep_ae : ∀ᵐ θ_s ∂staticHyperSliceMeasure E_s, ∀ᵐ q ∂condMeasure,
      τ.WithinStep (unifiedWorld dep (assembleRaw θ_s q)) lookahead uMax := by
    let S : Set (UnifiedSpace H R) :=
      {p : UnifiedSpace H R | ¬ τ.WithinStep (unifiedWorld dep p) lookahead uMax}
    let A0 : Set (UnifiedSpace H R) := toMeasurable (sliceMeasure (staticHyperSlice E_s)) S
    have hA0_m : MeasurableSet A0 := measurableSet_toMeasurable _ S
    have hSA0 : S ⊆ A0 := subset_toMeasurable _ S
    have hA0_zero : sliceMeasure (staticHyperSlice E_s) A0 = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.mp hstep
    let A : Set (StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R)) :=
      (fun a => assembleRaw a.1 a.2) ⁻¹' A0
    have hA_m : MeasurableSet A := hA0_m.preimage measurable_assembleRaw
    have hA_zero : ((staticHyperSliceMeasure E_s).prod condMeasure) A = 0 := by
      rw [← Measure.map_apply measurable_assembleRaw hA0_m, hmap]
      exact hA0_zero
    rw [Measure.prod_apply hA_m] at hA_zero
    have hae := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hA_m)).mp hA_zero
    refine hae.mono fun θ_s hθ => ?_
    rw [ae_iff]
    exact measure_mono_null (fun q hq => hSA0 hq) hθ
  let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
    min M₀ (F n (extractPaths p) / ENNReal.ofReal ((n : ℝ) + 1))
  have hobs_m : ∀ n, Measurable (obs n) := fun n =>
    measurable_const.min (((hFm n).comp measurable_extractPaths).div_const _)
  have hobs_ass : ∀ n, Measurable
      fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
        obs n (assembleRaw a.1 a.2) := fun n =>
    (hobs_m n).comp measurable_assembleRaw
  have hcond_ae : ∀ᵐ θ_s ∂staticHyperSliceMeasure E_s,
      ENNReal.ofReal
          (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ≤ liminf (fun n : ℕ => ∫⁻ q, obs n (assembleRaw θ_s q) ∂condMeasure) atTop :=
    hstep_ae.mono fun θ_s hst =>
      cond_star_longRun_gaugeAsym_liminf dep hR lookahead c hu0 hu1 u hu_s θ_s τ hstar
        F hFm hF_eq hst
  have hfatou : ∫⁻ θ_s, ENNReal.ofReal
        (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
        ∂(staticHyperSliceMeasure E_s)
      ≤ liminf (fun n : ℕ => ∫⁻ p, obs n p ∂sliceMeasure (staticHyperSlice E_s)) atTop := by
    have h1 := (lintegral_mono_ae hcond_ae).trans
      (lintegral_liminf_le fun n => Measurable.lintegral_prod_right (hobs_ass n))
    have h2 : (fun n : ℕ =>
          ∫⁻ θ_s, (∫⁻ q, obs n (assembleRaw θ_s q) ∂condMeasure)
            ∂(staticHyperSliceMeasure E_s))
        = fun n : ℕ => ∫⁻ p, obs n p ∂sliceMeasure (staticHyperSlice E_s) := funext fun n => by
      rw [← hmap, lintegral_map (hobs_m n) measurable_assembleRaw,
        MeasureTheory.lintegral_prod _ (hobs_ass n).aemeasurable]
    rwa [h2] at h1
  have hle_sup : liminf (fun n : ℕ => ∫⁻ p, obs n p ∂sliceMeasure (staticHyperSlice E_s)) atTop
      ≤ limsup (fun n : ℕ => ∫⁻ p, obs n p ∂sliceMeasure (staticHyperSlice E_s)) atTop :=
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  have hT : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hleast := τ.limsup_lintegral_le_leastExpectedCost
    (P := sliceMeasure (staticHyperSlice E_s)) (world := unifiedWorld dep)
    (lookahead := lookahead) (c := c) hT (obs := obs) (M := M₀) ENNReal.ofReal_ne_top
    (fun _ _ => min_le_left _ _) (e := fun _ => 0)
    (Eventually.of_forall fun p n => by
      rw [add_zero]
      dsimp only [obs]
      refine (min_le_right _ _).trans_eq ?_
      have h1 := hF_eq n (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      change F n (extractHyper p.1, extractDyn p.2) / ENNReal.ofReal ((n : ℝ) + 1) = _
      rw [← h1]; rfl)
  rw [limsup_const, add_zero] at hleast
  exact hfatou.trans (hle_sup.trans hleast)

/-- **Pointwise corollary for `Star` on a static-hyperparameter slice `E_s`:** if
`L_star ≤ starGaugeAsymLongRunFloor ...` for every `θ_s ∈ E_s`, then EVERY `Star` solution incurs
at least `ENNReal.ofReal L_star` on `sliceMeasure (staticHyperSlice E_s)`. -/
theorem staticSlice_star_leastExpectedCost_ge_of_forall [Fintype H] {Msg : Type}
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights)
    {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (u : H → ℝ) (hu_s : u dep.sender = 0)
    {E_s : Set (StaticHyperSpace H R)} (hE_s : MeasurableSet E_s)
    (hpos : 0 < staticHyperMeasure E_s)
    {L_star : ℝ}
    (hL : ∀ θ_s ∈ E_s, L_star
      ≤ starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
    (τ : CodedSolution H R Msg) (hstar : τ.IsStar dep.sender)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace H R → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths H R) (ω : DynPaths H R) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice E_s),
      τ.WithinStep (unifiedWorld dep p) lookahead uMax) :
    ENNReal.ofReal L_star
      ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice E_s))
          (unifiedWorld dep) lookahead c := by
  have h1 := staticSlice_star_leastExpectedCost_ge dep hR lookahead c hu0 hu1 u hu_s hE_s hpos
    τ hstar hacc hstep
  refine le_trans ?_ h1
  unfold staticHyperSliceMeasure
  rw [lintegral_smul_measure, smul_eq_mul]
  calc ENNReal.ofReal L_star
      = (staticHyperMeasure E_s)⁻¹ * (ENNReal.ofReal L_star * staticHyperMeasure E_s) := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _), mul_one]
    _ = (staticHyperMeasure E_s)⁻¹ * ∫⁻ _θ_s in E_s, ENNReal.ofReal L_star ∂staticHyperMeasure := by
          rw [setLIntegral_const]
    _ ≤ (staticHyperMeasure E_s)⁻¹ * ∫⁻ θ_s in E_s, ENNReal.ofReal
          (starGaugeAsymLongRunFloor dep (staticToHyper (extractStaticHyper θ_s)) c uMax u)
          ∂staticHyperMeasure :=
          mul_le_mul_right (setLIntegral_mono' hE_s fun θ_s hθ => ENNReal.ofReal_le_ofReal
            (hL θ_s hθ)) _

/-- **`NoArq` (`UnifiedHandoverOnly`) lower bound on ANY positive-mass static-hyperparameter slice
`E_s`:** transfers `staticSlice_noArq_outage_missed_lower_bound` directly to
`sliceMeasure (staticHyperSlice E_s)`. -/
theorem staticSlice_noArq_leastExpectedCost_ge (dep : Deployment H R)
    {E_s : Set (StaticHyperSpace H R)} (hE_s : MeasurableSet E_s)
    (hpos : 0 < staticHyperMeasure E_s)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hho : UnifiedHandoverOnly dep τ)
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice E_s),
      τ.WithinStep (unifiedWorld dep p) lookahead u) :
    ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if dep.host r ≠ dep.sender then
          (c.missed : ℝ≥0∞)
            * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
            * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s ∂(staticHyperSliceMeasure E_s)
        else 0)
      ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice E_s))
          (unifiedWorld dep) lookahead c := by
  have hmap := map_assembleRaw_staticSlice_eq hE_s
  rw [← hmap] at hstep ⊢
  exact staticSlice_noArq_outage_missed_lower_bound dep hE_s hpos τ lookahead c hu0 hu1 hho hstep

/-- **Pointwise corollary for `NoArq` (`UnifiedHandoverOnly`) on a static slice `E_s`:**
if some remote speaker `r₀` (`dep.host r₀ ≠ dep.sender`) satisfies
`ENNReal.ofReal p_out ≤ condNoArqOutageProb dep.sender (dep.host r₀) θ_s` for every `θ_s ∈ E_s`,
then EVERY `UnifiedHandoverOnly` solution incurs at least
`((c.missed : ℝ) * ((1 / 64) * (1 - u) * exp (-κ) * dep.rate) * p_out / R)` on
`sliceMeasure (staticHyperSlice E_s)`. -/
theorem staticSlice_noArq_leastExpectedCost_ge_of_forall (dep : Deployment H R)
    {E_s : Set (StaticHyperSpace H R)} (hE_s : MeasurableSet E_s)
    (hpos : 0 < staticHyperMeasure E_s)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hho : UnifiedHandoverOnly dep τ)
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice E_s),
      τ.WithinStep (unifiedWorld dep p) lookahead u)
    {r₀ : Fin R} (hrem : dep.host r₀ ≠ dep.sender) {p_out : ℝ}
    (hp : ∀ θ_s ∈ E_s, ENNReal.ofReal p_out ≤ condNoArqOutageProb dep.sender (dep.host r₀) θ_s) :
    (R : ℝ≥0∞)⁻¹ * ((c.missed : ℝ≥0∞)
        * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
        * ENNReal.ofReal p_out)
      ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice E_s))
          (unifiedWorld dep) lookahead c := by
  have h1 := staticSlice_noArq_leastExpectedCost_ge dep hE_s hpos τ lookahead c hu0 hu1 hho hstep
  refine le_trans ?_ h1
  refine mul_le_mul_right ?_ _
  have hterm : (c.missed : ℝ≥0∞)
        * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
        * ENNReal.ofReal p_out
      ≤ (c.missed : ℝ≥0∞)
        * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
        * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r₀) θ_s
            ∂(staticHyperSliceMeasure E_s) := by
    refine mul_le_mul_right ?_ _
    unfold staticHyperSliceMeasure
    rw [lintegral_smul_measure, smul_eq_mul]
    calc ENNReal.ofReal p_out
        = (staticHyperMeasure E_s)⁻¹ * (ENNReal.ofReal p_out * staticHyperMeasure E_s) := by
            rw [mul_left_comm, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _), mul_one]
      _ = (staticHyperMeasure E_s)⁻¹
            * ∫⁻ _θ_s in E_s, ENNReal.ofReal p_out ∂staticHyperMeasure := by
            rw [setLIntegral_const]
      _ ≤ _ := mul_le_mul_right (setLIntegral_mono' hE_s hp) _
  calc _ ≤ (if dep.host r₀ ≠ dep.sender then
            (c.missed : ℝ≥0∞)
              * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
              * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r₀) θ_s
                  ∂(staticHyperSliceMeasure E_s)
          else 0) := by rw [ite_eq_left hrem]; exact hterm
    _ ≤ _ := Finset.single_le_sum
          (f := fun r : Fin R => if dep.host r ≠ dep.sender then
            (c.missed : ℝ≥0∞)
              * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
              * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s
                  ∂(staticHyperSliceMeasure E_s)
          else 0)
          (fun _ _ => zero_le) (Finset.mem_univ r₀)

end SliceBaselineLowerBounds

end Unisono.Solutions.Adaptive.Unified
