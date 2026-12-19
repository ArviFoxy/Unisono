/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevSlow
public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevTightProb

/-!
# Macro-Frozen Device & Host-Pause Chernoff Bounds (`UnifiedRemoteClosedLoopDevChernoff`)

Provides the reusable macro-coordinate freezing Fubini engine (`UnifiedHyperSlice`) together with
fixed-`ξ_os ≤ z_os` exponential Chernoff and hybrid dyadic-Chernoff bounds for `hostPaused`,
`devCbJitter`, `devOutU`, `devReportGP`, `devBiasEp`, and both `slowRing` and `noSlow`
(`StaticClockOk`) speaker/capture device filters on `UnifiedWorld`:
1. **Section 1 (`UnifiedHyperSlice`):** generic hyper-coordinate freezing `unifiedFreezeHyper`,
   measurability-free Fubini upper bound `lintegral_unified_freezeHyper_le`, and macro-invariance
   lemmas reused by `NetSync`, `NetTube`, and `Prob`.
2. **Section 2 (`HostPausedAtXiOs`):** fixed-`ξ_os ≤ z_os` `hostPaused` increment/jump/variance,
   no-load dyadic Chebyshev, hybrid dyadic-Chernoff (`switchedCox_backlog_gt_hybrid_le`),
   compound-Poisson increment Chernoff, slot-jump Chernoff, bad-block count Chernoff, and strided
   dirty-anchor Chernoff.
3. **Section 3 (`DevAtXiOs`):** fixed-`ξ_os ≤ z_os` `devCbJitter` FIFO cover-sum Chernoff,
   `devOutU` Bernoulli Chernoff on arbitrary `tcb`-only sets, `devReportGP` union tail on
   `tcb`-only sets, and `devBiasEp` strided & chunk bounds.
4. **Section 4 (`SlowAndNoSlowDevMain`):** speaker & capture fixed-`ξ_os ≤ z_os` bad-block and
   exit-block bounds for BOTH `slowRing` and `StaticClockOk`-tightened `noSlow` regimes.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog
  isBacklog_backlog handledAt handledAt_mono le_handledAt)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one continuous_tanh fifoMax
  fifoMax_mono le_fifoMax)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Generic Hyper-Coordinate Freezing & Macro Invariance (`UnifiedHyperSlice`) -/

section UnifiedHyperSlice

/-- Predicate identifying the macro-level latent coordinates (`xiChannel`, `xiHostOs`,
`xiGlobalNet`, `xiHostNet`) frozen during the 3D nested Abel integration. -/
def isMacroHyperCoord : HyperCoord H R → Prop
  | .xiChannel => True
  | .xiHostOs _ => True
  | .xiGlobalNet => True
  | .xiHostNet _ => True
  | _ => False

theorem isClockDevHyperCoord_not_macro {c : HyperCoord H R} (h : isClockDevHyperCoord c) :
    ¬ isMacroHyperCoord c := by
  cases c <;> simp [isClockDevHyperCoord, isMacroHyperCoord] at h ⊢

/-- Freeze the hyper-coordinates satisfying `Ph` to `v` while leaving all other hyper-coordinates
and all dynamic coordinates unchanged. -/
def unifiedFreezeHyper (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (p : UnifiedSpace H R) :
    UnifiedSpace H R :=
  (fun c => if hc : Ph c then v ⟨c, hc⟩ else p.1 c, p.2)

/-- Hyper-space component of `unifiedFreezeHyper`. -/
def hyperFreeze (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (θ : HyperSpace H R) :
    HyperSpace H R :=
  fun c => if hc : Ph c then v ⟨c, hc⟩ else θ c

theorem unifiedFreezeHyper_eq (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (p : UnifiedSpace H R) :
    unifiedFreezeHyper Ph v p = (hyperFreeze Ph v p.1, p.2) := rfl

theorem hyperFreeze_pos {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    {v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val} {θ : HyperSpace H R}
    {c : HyperCoord H R} (hc : Ph c) :
    hyperFreeze Ph v θ c = v ⟨c, hc⟩ :=
  dite_eq_left hc

theorem hyperFreeze_neg {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    {v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val} {θ : HyperSpace H R}
    {c : HyperCoord H R} (hc : ¬ Ph c) :
    hyperFreeze Ph v θ c = θ c :=
  dite_eq_right hc

theorem measurable_hyperFreeze (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) :
    Measurable (hyperFreeze Ph v) := by
  refine measurable_pi_iff.mpr fun c => ?_
  by_cases hc : Ph c
  · have heq : (fun θ : HyperSpace H R => hyperFreeze Ph v θ c) = fun _ => v ⟨c, hc⟩ :=
      funext fun _ => hyperFreeze_pos hc
    rw [heq]; exact measurable_const
  · have heq : (fun θ : HyperSpace H R => hyperFreeze Ph v θ c) = fun θ => θ c :=
      funext fun _ => hyperFreeze_neg hc
    rw [heq]; exact measurable_pi_apply c

theorem measurable_unifiedFreezeHyper (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) :
    Measurable (unifiedFreezeHyper Ph v) :=
  ((measurable_hyperFreeze Ph v).comp measurable_fst).prodMk measurable_snd

/-- **Measurability-free hyper-coordinate freezing Fubini (`lintegral_unified_freezeHyper_le`):**
if `∫⁻ p, f (unifiedFreezeHyper Ph v p) ∂unifiedMeasure ≤ B v` for every frozen slice `v`, then
`∫⁻ p, f p ∂unifiedMeasure ≤ ∫⁻ v, B v ∂(Measure.infinitePi (fun c => hyperCoordLaw c.1))`. -/
theorem lintegral_unified_freezeHyper_le (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    {f : UnifiedSpace H R → ℝ≥0∞}
    {B : ((c : {c : HyperCoord H R // Ph c}) → c.1.Val) → ℝ≥0∞}
    (hbd : ∀ v, ∫⁻ p : UnifiedSpace H R, f (unifiedFreezeHyper Ph v p) ∂unifiedMeasure ≤ B v) :
    ∫⁻ p : UnifiedSpace H R, f p ∂unifiedMeasure
      ≤ ∫⁻ v, B v ∂(Measure.infinitePi fun c : {c : HyperCoord H R // Ph c} => hyperCoordLaw c.1) :=
  by
  let eh := splitPiEquiv Ph (fun c : HyperCoord H R => c.Val)
  let μ₁ := Measure.infinitePi (fun c : {c : HyperCoord H R // Ph c} => hyperCoordLaw c.1)
  let μ₂ := Measure.infinitePi (fun c : {c : HyperCoord H R // ¬ Ph c} => hyperCoordLaw c.1)
  have hmp_h : MeasurePreserving eh hyperMeasure (μ₁.prod μ₂) :=
    measurePreserving_splitPiEquiv Ph (hyperCoordLaw (H := H) (R := R))
  have hmp_u : MeasurePreserving (eh.prodCongr (MeasurableEquiv.refl (DynSpace H R)))
      unifiedMeasure ((μ₁.prod μ₂).prod dynMeasure) :=
    hmp_h.prod (MeasurePreserving.id dynMeasure)
  let e : UnifiedSpace H R ≃ᵐ
      ((c : {c : HyperCoord H R // Ph c}) → c.1.Val)
        × (((c : {c : HyperCoord H R // ¬ Ph c}) → c.1.Val) × DynSpace H R) :=
    (eh.prodCongr (MeasurableEquiv.refl (DynSpace H R))).trans MeasurableEquiv.prodAssoc
  have hmp_assoc : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (((c : {c : HyperCoord H R // Ph c}) → c.1.Val)
        × ((c : {c : HyperCoord H R // ¬ Ph c}) → c.1.Val)) × DynSpace H R → _)
      ((μ₁.prod μ₂).prod dynMeasure) (μ₁.prod (μ₂.prod dynMeasure)) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, by
      refine (Measure.prod_eq fun s t hs ht => ?_).symm
      classical
      rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable (hs.prod ht)]
      rw [Measure.prod_apply (MeasurableEquiv.prodAssoc.measurable (hs.prod ht)),
        lintegral_prod _ (by
          have hms : MeasurableSet (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t)) :=
            MeasurableEquiv.prodAssoc.measurable (hs.prod ht)
          exact (measurable_measure_prodMk_left hms).aemeasurable)]
      have hinner : ∀ u, ∫⁻ v, dynMeasure (Prod.mk (u, v) ⁻¹'
            (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t))) ∂μ₂
          = (if u ∈ s then (1 : ℝ≥0∞) else 0) * (μ₂.prod dynMeasure) t := fun u => by
        by_cases hu : u ∈ s
        · rw [ite_eq_left hu, one_mul, Measure.prod_apply ht]
          refine lintegral_congr fun v => ?_
          congr 1; ext d; simp [MeasurableEquiv.prodAssoc, hu]
        · rw [ite_eq_right hu, zero_mul]
          have h0 : ∀ v, dynMeasure (Prod.mk (u, v) ⁻¹'
              (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t))) = 0 := fun v => by
            have hemp : Prod.mk (u, v) ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ t)) = ∅ := by
              ext d; simp [MeasurableEquiv.prodAssoc, hu]
            rw [hemp, measure_empty]
          simp_rw [h0, lintegral_zero]
      simp_rw [hinner]
      have : IsProbabilityMeasure (μ₂.prod (dynMeasure (H := H) (R := R))) := inferInstance
      rw [lintegral_mul_const' _ _ (measure_ne_top _ t)]
      have hind : ∫⁻ u, (if u ∈ s then (1 : ℝ≥0∞) else 0) ∂μ₁ = μ₁ s := by
        rw [← lintegral_indicator_one hs]
        refine lintegral_congr fun u => ?_
        by_cases hu : u ∈ s <;> simp [hu]
      rw [hind]⟩
  have hmp : MeasurePreserving e unifiedMeasure (μ₁.prod (μ₂.prod dynMeasure)) :=
    hmp_assoc.comp hmp_u
  have hmp_symm : MeasurePreserving e.symm (μ₁.prod (μ₂.prod dynMeasure)) unifiedMeasure :=
    hmp.symm e
  have : IsProbabilityMeasure μ₁ := inferInstance
  have : IsProbabilityMeasure (μ₂.prod (dynMeasure (H := H) (R := R))) := inferInstance
  rw [← hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding]
  rw [lintegral_eq_nnreal]
  refine iSup₂_le fun g hg => ?_
  have hmeas_g : Measurable fun q => (g q : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp g.measurable
  rw [(SimpleFunc.lintegral_eq_lintegral _ _).symm]
  change ∫⁻ a, (g a : ℝ≥0∞) ∂(μ₁.prod (μ₂.prod dynMeasure)) ≤ _
  rw [lintegral_prod _ hmeas_g.aemeasurable]
  refine lintegral_mono fun v => ?_
  have hpt : ∀ (v' : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
      (w : ((c : {c : HyperCoord H R // ¬ Ph c}) → c.1.Val) × DynSpace H R),
      unifiedFreezeHyper Ph v (e.symm (v', w)) = e.symm (v, w) := fun v' w => by
    apply Prod.ext
    · funext c
      change (if hc : Ph c then v ⟨c, hc⟩ else eh.symm (v', w.1) c) = eh.symm (v, w.1) c
      by_cases hc : Ph c
      · simp [eh, splitPiEquiv, hc]
      · simp [eh, splitPiEquiv, hc]
    · rfl
  have hle_pt : ∀ q, (g (v, q.2) : ℝ≥0∞) ≤ f (unifiedFreezeHyper Ph v (e.symm q)) := fun q => by
    rw [hpt q.1 q.2]; exact hg (v, q.2)
  calc ∫⁻ w, (g (v, w) : ℝ≥0∞) ∂(μ₂.prod dynMeasure)
      = ∫⁻ _v', (∫⁻ w, (g (v, w) : ℝ≥0∞) ∂(μ₂.prod dynMeasure)) ∂μ₁ := by
          rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ q : _ × _, (g (v, q.2) : ℝ≥0∞) ∂(μ₁.prod (μ₂.prod dynMeasure)) :=
          (lintegral_prod (fun q : _ × _ => (g (v, q.2) : ℝ≥0∞))
            (hmeas_g.comp (measurable_const.prodMk measurable_snd)).aemeasurable).symm
    _ ≤ ∫⁻ q, f (unifiedFreezeHyper Ph v (e.symm q)) ∂(μ₁.prod (μ₂.prod dynMeasure)) :=
          lintegral_mono hle_pt
    _ = ∫⁻ p, f (unifiedFreezeHyper Ph v p) ∂unifiedMeasure :=
          hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding
            (fun p => f (unifiedFreezeHyper Ph v p))
    _ ≤ B v := hbd v

/-- Measure corollary of `lintegral_unified_freezeHyper_le` for any measurable event `S`. -/
theorem measure_unified_freezeHyper_le (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    {S : Set (UnifiedSpace H R)} (hS : MeasurableSet S)
    {B : ((c : {c : HyperCoord H R // Ph c}) → c.1.Val) → ℝ≥0∞}
    (hbd : ∀ v, unifiedMeasure {p | unifiedFreezeHyper Ph v p ∈ S} ≤ B v) :
    unifiedMeasure S
      ≤ ∫⁻ v, B v ∂(Measure.infinitePi fun c : {c : HyperCoord H R // Ph c} => hyperCoordLaw c.1) :=
  by
  rw [← lintegral_indicator_one hS]
  refine lintegral_unified_freezeHyper_le Ph fun v => ?_
  have hpre : MeasurableSet {p : UnifiedSpace H R | unifiedFreezeHyper Ph v p ∈ S} :=
    measurable_unifiedFreezeHyper Ph v hS
  have heq : (fun p : UnifiedSpace H R => S.indicator (1 : UnifiedSpace H R → ℝ≥0∞)
      (unifiedFreezeHyper Ph v p))
      = {p : UnifiedSpace H R | unifiedFreezeHyper Ph v p ∈ S}.indicator 1 := by
    funext p
    by_cases hp : unifiedFreezeHyper Ph v p ∈ S
    · simp only [Set.indicator_of_mem hp, Set.indicator_of_mem
        (show p ∈ {q | unifiedFreezeHyper Ph v q ∈ S} from hp), Pi.one_apply]
    · simp only [Set.indicator_of_notMem hp, Set.indicator_of_notMem
        (show p ∉ {q | unifiedFreezeHyper Ph v q ∈ S} from hp)]
  rw [heq, lintegral_indicator_one hpre]
  exact hbd v

/-- Macro-freezing preserves every non-macro hyper-coordinate. -/
theorem hyperFreeze_of_not_macro {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (θ : HyperSpace H R)
    {c : HyperCoord H R} (hc : ¬ isMacroHyperCoord c) :
    hyperFreeze Ph v θ c = θ c :=
  hyperFreeze_neg (fun h => hc (hPh c h))

theorem hyperFreeze_hostRegime_eq {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (θ : HyperSpace H R) (h : H) (t : Time) :
    PathSample.hostRegime (extractHyper (hyperFreeze Ph v θ)) h t
      = PathSample.hostRegime (extractHyper θ) h t := by
  unfold PathSample.hostRegime PathSample.hostSwRate regimeIdx extractHyper extractHyperCoord
  dsimp only
  rw [hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord]),
    hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])]

theorem hyperFreeze_hostSwRate_eq {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (θ : HyperSpace H R) (h : H) :
    PathSample.hostSwRate (extractHyper (hyperFreeze Ph v θ)) h
      = PathSample.hostSwRate (extractHyper θ) h := by
  unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
  rw [hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])]

theorem unifiedFreezeHyper_clockDev_eq {α : Type*} {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) {f : UnifiedSpace H R → α}
    (hf : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → f p₁ = f p₂)
    (p : UnifiedSpace H R) :
    f (unifiedFreezeHyper Ph v p) = f p :=
  hf _ _ (fun _ hc => hyperFreeze_of_not_macro hPh v p.1 (isClockDevHyperCoord_not_macro hc))
    (fun _ _ => rfl)

theorem unifiedFreezeHyper_staticClockHostOk_iff {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (z_w z_sk : ℝ) (h : H) (p : UnifiedSpace H R) :
    StaticClockHostOk z_w z_sk h (unifiedFreezeHyper Ph v p) ↔ StaticClockHostOk z_w z_sk h p := by
  unfold StaticClockHostOk
  have h0 : (unifiedFreezeHyper Ph v p).1 (.hostWanderAmpG h 0) = p.1 (.hostWanderAmpG h 0) :=
    hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])
  have h1 : (unifiedFreezeHyper Ph v p).1 (.hostWanderAmpG h 1) = p.1 (.hostWanderAmpG h 1) :=
    hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])
  have h2 : (unifiedFreezeHyper Ph v p).1 (.hostSkewScaleG h) = p.1 (.hostSkewScaleG h) :=
    hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])
  rw [h0, h1, h2]
  rfl

theorem unifiedFreezeHyper_staticClockDevOk_iff {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (z_w z_sk : ℝ) (x : Option (Fin R)) (p : UnifiedSpace H R) :
    StaticClockDevOk z_w z_sk x (unifiedFreezeHyper Ph v p) ↔ StaticClockDevOk z_w z_sk x p := by
  unfold StaticClockDevOk
  have h0 : (unifiedFreezeHyper Ph v p).1 (.devWanderAmpG x 0) = p.1 (.devWanderAmpG x 0) :=
    hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])
  have h1 : (unifiedFreezeHyper Ph v p).1 (.devWanderAmpG x 1) = p.1 (.devWanderAmpG x 1) :=
    hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])
  have h2 : (unifiedFreezeHyper Ph v p).1 (.devSkewScaleG x) = p.1 (.devSkewScaleG x) :=
    hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])
  rw [h0, h1, h2]
  rfl

/-- Shifting a backlog query forward in time: `s ≤ t → backlog X s ≤ backlog X t + (t - s)`. -/
private theorem backlog_le_backlog_add_sub {X : Time → ℝ} (hXmono : Monotone X)
    (hbl : ∀ u, GenerativeWorld.IsBacklog X u (backlog X u)) {s t : Time} (hst : s ≤ t) :
    backlog X s ≤ backlog X t + (t - s) := by
  refine (hbl s).2 ?_
  rintro y ⟨u, hus, rfl⟩
  have h1 : X t - X u - (t - u) ≤ backlog X t := (hbl t).1 ⟨u, hus.trans hst, rfl⟩
  have h2 : X s ≤ X t := hXmono hst
  linarith

/-- Measurability of `{p | x < backlog (switchedCox ...) t}` at deterministic `t` and `x > 0`. -/
theorem measurableSet_switchedCox_backlog_gt
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    (hsw_0 : ∀ θ, sw θ 0 = 0) (hsw_m : ∀ u, Measurable fun θ => sw θ u)
    (hsw_rc : ∀ θ u, ContinuousWithinAt (sw θ) (Set.Ici u) u)
    (hsw_mono : ∀ θ, Monotone (sw θ))
    (hlam_m : Measurable lamSw) (hlam_nn : ∀ θ, 0 ≤ lamSw θ)
    {rate₁ rate₂ : HyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : HyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ m, Continuous (rate₁ θ m)) (hcont₂ : ∀ θ m, Continuous (rate₂ θ m))
    (hnn₁ : ∀ θ m u, 0 ≤ rate₁ θ m u) (hnn₂ : ∀ θ m u, 0 ≤ rate₂ θ m u)
    (hbdd₁ : ∀ θ m u, rate₁ θ m u ≤ M₁ θ m) (hbdd₂ : ∀ θ m u, rate₂ θ m u ≤ M₂ θ m)
    (hm₁ : ∀ θ m, 0 ≤ mean₁ θ m) (hm₂ : ∀ θ m, 0 ≤ mean₂ θ m)
    (hrate₁_m : ∀ m, Measurable fun p : HyperSpace H R × Time => rate₁ p.1 m p.2)
    (hrate₂_m : ∀ m, Measurable fun p : HyperSpace H R × Time => rate₂ p.1 m p.2)
    (hmean₁_m : ∀ m, Measurable fun θ => mean₁ θ m)
    (hmean₂_m : ∀ m, Measurable fun θ => mean₂ θ m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    {t x : ℝ} (hx : 0 < x) :
    let X : UnifiedSpace H R → Time → ℝ := fun p =>
      switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
    MeasurableSet {p : UnifiedSpace H R | x < backlog (X p) t} := by
  intro X
  let raw : UnifiedSpace H R → Time → ℝ := fun p =>
    switchedCoxRaw (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
      (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
  have hraw_m : ∀ u, Measurable fun p : UnifiedSpace H R => raw p u := fun u =>
    measurable_switchedCoxRaw_all hsw_m hsw_rc hlam_m hrate₁_m hrate₂_m hmean₁_m hmean₂_m
      hcell₁_m hcell₂_m u
  have hraw_mono : ∀ p, Monotone (raw p) := fun p =>
    switchedCoxRaw_monotone (hsw_0 p.1) (hsw_mono p.1) (hlam_nn p.1) (hcont₁ p.1) (hcont₂ p.1)
      (hnn₁ p.1) (hnn₂ p.1) (hbdd₁ p.1) (hbdd₂ p.1) (hm₁ p.1) (hm₂ p.1)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have heq : {p : UnifiedSpace H R | x < backlog (X p) t}
      = {p | Tame (raw p)}
        ∩ ⋃ (q : ℚ), {p | (q : ℝ) ≤ t ∧ x < raw p t - raw p (q : ℝ) - (t - (q : ℝ))} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · intro hlt
      by_cases ht : Tame (raw p)
      · refine ⟨ht, ?_⟩
        rw [show X p = raw p from switchedCox_eq_raw ht (hraw_mono p)] at hlt
        have hbl := isBacklog_backlog ht (hraw_mono p) t
        by_contra hnone; push Not at hnone
        have hle : backlog (raw p) t ≤ x := by
          refine hbl.2 ?_
          rintro y ⟨u, hut, rfl⟩
          by_contra hgt; push Not at hgt
          set ε := raw p t - raw p u - (t - u) - x
          have hε : 0 < ε := by dsimp only [ε]; linarith
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u - ε < u by linarith)
          have hqt : (q : ℝ) ≤ t := hq2.le.trans hut
          have hmon : raw p (q : ℝ) ≤ raw p u := hraw_mono p hq2.le
          have hq_le := hnone q hqt
          linarith
        linarith
      · exfalso
        have h0 : X p = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
        rw [h0] at hlt
        have hbl0 : backlog (fun _ : Time => (0 : ℝ)) t ≤ 0 := by
          have ht0 : Tame (fun _ : Time => (0 : ℝ)) := ⟨0, fun n => by simp⟩
          have hb := isBacklog_backlog ht0 monotone_const t
          refine hb.2 ?_
          rintro y ⟨u, hut, rfl⟩; linarith
        linarith
    · rintro ⟨ht, q, hqt, hgt⟩
      rw [show X p = raw p from switchedCox_eq_raw ht (hraw_mono p)]
      have hbl := isBacklog_backlog ht (hraw_mono p) t
      have hle : raw p t - raw p (q : ℝ) - (t - (q : ℝ)) ≤ backlog (raw p) t :=
        hbl.1 ⟨(q : ℝ), hqt, rfl⟩
      linarith
  rw [heq]
  refine MeasurableSet.inter ?_ (MeasurableSet.iUnion fun q => ?_)
  · have htame_eq : {p : UnifiedSpace H R | Tame (raw p)}
        = ⋃ B : ℕ, ⋂ n : ℕ, {p | raw p 0 - raw p (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)} := by
      ext p; simp [Tame]
    rw [htame_eq]
    exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
      measurableSet_le (((hraw_m 0).sub (hraw_m (-(n : ℝ)))).sub measurable_const) measurable_const
  · exact (measurableSet_le (measurable_const (a := (q : ℝ)))
        (measurable_const (a := t))).inter
      (measurableSet_lt (measurable_const (a := x))
        (((hraw_m t).sub (hraw_m (q : ℝ))).sub (measurable_const (a := t - (q : ℝ)))))

/-- Right-continuity of `switchedCoxRaw` at every time `t`. -/
theorem switchedCoxRaw_rightContinuous
    {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {cell₁ cell₂ : ℤ → Cells} (t : Time) :
    ContinuousWithinAt (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ m)) (fun m => pausedPath (cell₂ m))) (Set.Ici t) t := by
  let raw := switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
    (fun m => pausedPath (cell₁ m)) (fun m => pausedPath (cell₂ m))
  let I₁ := regimeCumIntensity sw lamSw rate₁
  let I₂ := regimeCumIntensity sw lamSw rate₂
  let S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw t) (regimeIdx sw lamSw (t + 1))
  have hI_cont : ∀ (rate : ℤ → Time → ℝ) (M : ℤ → ℝ)
      (hc : ∀ m, Continuous (rate m)) (hn : ∀ m u, 0 ≤ rate m u)
      (hb : ∀ m u, rate m u ≤ M m) (m : ℤ),
      ContinuousWithinAt (regimeCumIntensity sw lamSw rate m) (Set.Ici t) t :=
        fun rate M hc hn hb m => by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set B : ℝ := max 1 (M m)
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨ε / B, div_pos hε hB, fun u hu hdist => ?_⟩
    have htu : t ≤ u := hu
    have hsub := regimeCumIntensity_sub (sw := sw) (lamSw := lamSw) hswm hlam m
      (hc m) (hn m) (hb m) t u
    have hnn_d : 0 ≤ regimeCumIntensity sw lamSw rate m u - regimeCumIntensity sw lamSw rate m t :=
      sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hc m) (hn m) (hb m) htu)
    have hle_B : regimeCumIntensity sw lamSw rate m u - regimeCumIntensity sw lamSw rate m t
        ≤ B * (u - t) := by
      rw [hsub]
      have hint := intervalIntegrable_regimeRate hswm hlam m (hc m) (hn m) (hb m) t u
      refine (intervalIntegral.integral_mono_on htu hint
          (intervalIntegrable_const (c := B)) fun v _ => ?_).trans_eq ?_
      · split_ifs
        · exact (hb m v).trans (le_max_right _ _)
        · exact hB.le
      · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [Real.dist_eq, abs_of_nonneg hnn_d]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)] at hdist
    calc _ ≤ B * (u - t) := hle_B
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hdist hB
      _ = ε := mul_div_cancel₀ ε hB.ne'
  have hcomp_rc : ∀ (rate : ℤ → Time → ℝ) (M : ℤ → ℝ) (cell : ℤ → Cells)
      (hc : ∀ m, Continuous (rate m)) (hn : ∀ m u, 0 ≤ rate m u)
      (hb : ∀ m u, rate m u ≤ M m) (m : ℤ),
      ContinuousWithinAt (fun u => pausedPath (cell m) (regimeCumIntensity sw lamSw rate m u))
        (Set.Ici t) t := fun rate M cell hc hn hb m =>
    (pausedPath_rightContinuous (cell m) (regimeCumIntensity sw lamSw rate m t)).comp
      (hI_cont rate M hc hn hb m)
      (fun u hu => regimeCumIntensity_mono hswm hlam m (hc m) (hn m) (hb m) hu)
  let g : Time → ℝ := fun u => raw t + ∑ m ∈ S,
    (mean₁ m * (pausedPath (cell₁ m) (I₁ m u) - pausedPath (cell₁ m) (I₁ m t))
      + mean₂ m * (pausedPath (cell₂ m) (I₂ m u) - pausedPath (cell₂ m) (I₂ m t)))
  have hg_rc : ContinuousWithinAt g (Set.Ici t) t := by
    have hsum_rc : ∀ (T : Finset ℤ), ContinuousWithinAt (fun u => ∑ m ∈ T,
        (mean₁ m * (pausedPath (cell₁ m) (I₁ m u) - pausedPath (cell₁ m) (I₁ m t))
          + mean₂ m * (pausedPath (cell₂ m) (I₂ m u) - pausedPath (cell₂ m) (I₂ m t))))
        (Set.Ici t) t := fun T => by
      classical
      induction T using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousWithinAt_const
      | @insert m T hm ih =>
          simp_rw [Finset.sum_insert hm]
          refine ((continuousWithinAt_const.mul ((hcomp_rc rate₁ M₁ cell₁ hcont₁ hnn₁ hbdd₁ m).sub
            continuousWithinAt_const)).add
            (continuousWithinAt_const.mul ((hcomp_rc rate₂ M₂ cell₂ hcont₂ hnn₂ hbdd₂ m).sub
              continuousWithinAt_const))).add ih
    exact continuousWithinAt_const.add (hsum_rc S)
  have hg_ev : g =ᶠ[𝓝[Set.Ici t] t] raw := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show t < t + 1 by linarith)),
      self_mem_nhdsWithin] with u hu1 hu2
    have htu : t ≤ u := hu2
    have hu_le : u ≤ t + 1 := le_of_lt hu1
    have hsub : Finset.Icc (regimeIdx sw lamSw t) (regimeIdx sw lamSw u) ⊆ S :=
      Finset.Icc_subset_Icc le_rfl (regimeIdx_mono hswm hlam hu_le)
    have hdiff := switchedCoxRaw_sub_eq_sum_tail (mean₁ := mean₁) (mean₂ := mean₂)
      hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      (fun m => pausedPath_zero (cell₁ m)) (fun m => pausedPath_zero (cell₂ m)) htu hsub
    dsimp only [g, raw, I₁, I₂]; linarith
  exact hg_rc.congr_of_eventuallyEq hg_ev.symm (by simp [g, raw])

/-- Count of dyadic sub-intervals of `[a, b]` of level `q` where `X` strictly increases. -/
def dyadicJumps (X : Time → ℝ) (a b : Time) (q : ℕ) : ℕ :=
  ∑ r : Fin (2 ^ q),
    if 0 < X (a + ((r.val + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ q)
        - X (a + (r.val : ℝ) * (b - a) / (2 : ℝ) ^ q)
    then 1 else 0

theorem dyadicJumps_mono (X : Time → ℝ) (a b : Time) :
    Monotone (dyadicJumps X a b) := by
  refine monotone_nat_of_le_succ fun q => ?_
  unfold dyadicJumps
  let f : ℕ → ℕ → ℕ := fun p r =>
    if 0 < X (a + ((r + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ p)
        - X (a + (r : ℝ) * (b - a) / (2 : ℝ) ^ p)
    then 1 else 0
  have h1 : ∀ p, (∑ r : Fin (2 ^ p), f p r.val) = ∑ r ∈ Finset.range (2 ^ p), f p r := fun p =>
    Fin.sum_univ_eq_sum_range (f p) (2 ^ p)
  have hsum2 : ∀ (n : ℕ) (g : ℕ → ℕ),
      ∑ r ∈ Finset.range (n * 2), g r = ∑ r ∈ Finset.range n, (g (2 * r) + g (2 * r + 1)) := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.succ_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have h1 : n * 2 = 2 * n := Nat.mul_comm n 2
        rw [h1]; omega
  change ∑ r : Fin (2 ^ q), f q r.val ≤ ∑ r : Fin (2 ^ (q + 1)), f (q + 1) r.val
  rw [h1 q, h1 (q + 1), pow_succ, hsum2]
  refine Finset.sum_le_sum fun r _ => ?_
  have hpt0 : a + (r : ℝ) * (b - a) / (2 : ℝ) ^ q
      = a + ((2 * r : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (q + 1) := by
    push_cast; rw [pow_succ]; ring
  have hpt2 : a + ((r + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ q
      = a + ((2 * r + 1 + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (q + 1) := by
    push_cast; rw [pow_succ]; ring
  dsimp only [f]
  by_cases hlt : 0 < X (a + ((r + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ q)
      - X (a + (r : ℝ) * (b - a) / (2 : ℝ) ^ q)
  · rw [ite_eq_left hlt]
    rw [hpt0, hpt2] at hlt
    set xm := X (a + ((2 * r + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (q + 1))
    set x0 := X (a + ((2 * r : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (q + 1))
    set x2 := X (a + ((2 * r + 1 + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (q + 1))
    by_cases hA : 0 < xm - x0
    · rw [ite_eq_left hA]; omega
    · have hB : 0 < x2 - xm := by linarith
      rw [ite_eq_right hA, ite_eq_left hB]
  · rw [ite_eq_right hlt]; exact Nat.zero_le _

/-- For any monotone right-continuous `X` and any strictly increasing grid `τ : Fin (N + 1) → Time`
in `[a, b]`, the number of slots where `X` jumps is at most `dyadicJumps X a b q` for some `q`. -/
theorem dyadicJumps_cover_strictMono {X : Time → ℝ} (hXmono : Monotone X)
    (hXrc : ∀ u, ContinuousWithinAt X (Set.Ici u) u) {a b : Time}
    {N : ℕ} {τ : Fin (N + 1) → Time} (hτ : StrictMono τ) (ha : a ≤ τ 0)
    (hb : τ (Fin.last N) ≤ b) :
    ∃ q : ℕ, (∑ j : Fin N, if 0 < X (τ j.succ) - X (τ j.castSucc) then 1 else 0)
      ≤ dyadicJumps X a b q := by
  classical
  set S_jmp : Finset (Fin N) := Finset.univ.filter fun j => 0 < X (τ j.succ) - X (τ j.castSucc)
  have hcard_eq : (∑ j : Fin N, if 0 < X (τ j.succ) - X (τ j.castSucc) then 1 else 0)
      = S_jmp.card := by
    rw [Finset.card_filter]
  rw [hcard_eq]
  rcases S_jmp.eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, by rw [hemp, Finset.card_empty]; exact Nat.zero_le _⟩
  have hab_lt : a < b := by
    obtain ⟨j₀, _⟩ := hne
    have h1 : τ 0 ≤ τ j₀.castSucc := hτ.monotone (Fin.zero_le _)
    have h2 : τ j₀.castSucc < τ j₀.succ := hτ Fin.castSucc_lt_succ
    have h3 : τ j₀.succ ≤ τ (Fin.last N) := hτ.monotone (Fin.le_last _)
    linarith
  have hη_ex : ∀ j ∈ S_jmp, ∃ η > 0, η < τ j.succ - τ j.castSucc
      ∧ X (τ j.castSucc + η) < X (τ j.succ) := fun j hj => by
    have hlt : X (τ j.castSucc) < X (τ j.succ) := by
      have := (Finset.mem_filter.mp hj).2; linarith
    have hrc := Metric.continuousWithinAt_iff.mp (hXrc (τ j.castSucc))
      ((X (τ j.succ) - X (τ j.castSucc)) / 2) (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := hrc
    have hgap : 0 < τ j.succ - τ j.castSucc := sub_pos.mpr (hτ Fin.castSucc_lt_succ)
    set η := min (δ / 2) ((τ j.succ - τ j.castSucc) / 2)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    have hη_lt : η < τ j.succ - τ j.castSucc :=
      (min_le_right _ _).trans_lt (by linarith)
    have hdist : dist (τ j.castSucc + η) (τ j.castSucc) < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hxdist := hδ (show τ j.castSucc ≤ τ j.castSucc + η by linarith) hdist
    rw [Real.dist_eq, abs_lt] at hxdist
    exact ⟨η, hη_pos, hη_lt, by linarith⟩
  choose ηf hη_pos hη_lt hη_val using hη_ex
  let η : ℝ := S_jmp.inf' hne fun j => if hj : j ∈ S_jmp then ηf j hj else 1
  have hη_p : 0 < η := by
    rw [Finset.lt_inf'_iff]; intro j hj; simp only [hj, ↓reduceDIte]; exact hη_pos j hj
  have hη_le : ∀ j (hj : j ∈ S_jmp), η ≤ ηf j hj := fun j hj => by
    have h := Finset.inf'_le (f := fun j => if hj : j ∈ S_jmp then ηf j hj else 1) hj
    simpa only [hj, ↓reduceDIte] using h
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (b - a) / (2 : ℝ) ^ q < η / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (η / 2))
    refine ⟨n, ?_⟩
    have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hpow : (b - a) / (η / 2) < (2 : ℝ) ^ n := hn.trans h2
    have h1 : b - a < (2 : ℝ) ^ n * (η / 2) := (div_lt_iff₀ (by linarith)).mp hpow
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨q, ?_⟩
  set h : ℝ := (b - a) / (2 : ℝ) ^ q
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab_lt) (by positivity)
  let g : ℕ → Time := fun r => a + (r : ℝ) * h
  have hg_eq : ∀ r : ℕ, g r = a + (r : ℝ) * (b - a) / (2 : ℝ) ^ q := fun r => by
    dsimp only [g, h]; ring
  set T : Finset (Fin (2 ^ q)) := Finset.univ.filter fun r =>
    0 < X (a + ((r.val + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ q)
        - X (a + (r.val : ℝ) * (b - a) / (2 : ℝ) ^ q)
  have hT_eq : dyadicJumps X a b q = T.card := by
    unfold dyadicJumps; rw [Finset.card_filter]
  rw [hT_eq]
  -- Map each `j ∈ S_jmp` to a jumping dyadic bin `r ∈ T` in `(τ j.castSucc + η - h, τ j.succ + h)`.
  have hbin : ∀ j ∈ S_jmp, ∃ r : Fin (2 ^ q), r ∈ T
      ∧ τ j.castSucc + η - h < g r.val ∧ g (r.val + 1) < τ j.succ + h := fun j hj => by
    have hlt_j : X (τ j.castSucc + η) < X (τ j.succ) :=
      (hXmono (by linarith [hη_le j hj])).trans_lt (hη_val j hj)
    have ha_le : a ≤ τ j.castSucc + η := by
      have : τ 0 ≤ τ j.castSucc := hτ.monotone (Fin.zero_le _); linarith
    have hb_ge : τ j.succ ≤ b := (hτ.monotone (Fin.le_last _)).trans hb
    set r_lo : ℕ := Nat.floor ((τ j.castSucc + η - a) / h)
    set r_hi : ℕ := Nat.ceil ((τ j.succ - a) / h)
    have hr_lo_le : g r_lo ≤ τ j.castSucc + η := by
      have h1 : (r_lo : ℝ) ≤ (τ j.castSucc + η - a) / h :=
        Nat.floor_le (div_nonneg (by linarith) hh_pos.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hh_pos.le
      rw [div_mul_cancel₀ _ hh_pos.ne'] at h2; dsimp only [g]; linarith
    have hr_lo_gt : τ j.castSucc + η - h < g r_lo := by
      have h1 : (τ j.castSucc + η - a) / h < (r_lo : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 := mul_lt_mul_of_pos_right h1 hh_pos
      rw [div_mul_cancel₀ _ hh_pos.ne'] at h2; dsimp only [g]; linarith
    have hr_hi_ge : τ j.succ ≤ g r_hi := by
      have h1 : (τ j.succ - a) / h ≤ (r_hi : ℝ) := Nat.le_ceil _
      have h2 := mul_le_mul_of_nonneg_right h1 hh_pos.le
      rw [div_mul_cancel₀ _ hh_pos.ne'] at h2; dsimp only [g]; linarith
    have hr_hi_lt : g r_hi < τ j.succ + h := by
      have hpos_arg : 0 < (τ j.succ - a) / h :=
        div_pos (by linarith [hη_lt j hj, hη_le j hj]) hh_pos
      have h1 : (r_hi : ℝ) < (τ j.succ - a) / h + 1 := Nat.ceil_lt_add_one hpos_arg.le
      have h2 := mul_lt_mul_of_pos_right h1 hh_pos
      rw [add_mul, one_mul, div_mul_cancel₀ _ hh_pos.ne'] at h2; dsimp only [g]; linarith
    have hr_hi_le_pow : r_hi ≤ 2 ^ q := by
      refine Nat.ceil_le.mpr ?_
      have hdiv : (b - a) / h = (2 : ℝ) ^ q := by
        dsimp only [h]; field_simp [(sub_pos.mpr hab_lt).ne']
      push_cast; rw [← hdiv]; exact div_le_div_of_nonneg_right (by linarith) hh_pos.le
    have hX_lo_lt_hi : X (g r_lo) < X (g r_hi) :=
      (hXmono hr_lo_le).trans_lt (hlt_j.trans_le (hXmono hr_hi_ge))
    have hlo_lt_hi : r_lo < r_hi := by
      by_contra hge; push Not at hge
      have : g r_hi ≤ g r_lo := by
        dsimp only [g]; have : (r_hi : ℝ) ≤ (r_lo : ℝ) := by exact_mod_cast hge
        nlinarith
      linarith [hXmono this]
    have hex_step : ∃ r ∈ Finset.Ico r_lo r_hi, 0 < X (g (r + 1)) - X (g r) := by
      by_contra hall; push Not at hall
      have hle_ind : ∀ d : ℕ, r_lo + d ≤ r_hi → X (g (r_lo + d)) ≤ X (g r_lo) := fun d => by
        induction d with
        | zero => intro _; simp
        | succ d ih =>
            intro hd
            have hmem : r_lo + d ∈ Finset.Ico r_lo r_hi := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            have hstep := hall (r_lo + d) hmem
            have ih' := ih (by omega)
            rw [← add_assoc]; linarith
      have hfin := hle_ind (r_hi - r_lo) (by omega)
      rw [Nat.add_sub_cancel' hlo_lt_hi.le] at hfin; linarith
    obtain ⟨r, hr_mem, hr_jmp⟩ := hex_step
    obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr_mem
    have hr_lt : r < 2 ^ q := lt_of_lt_of_le hr2 hr_hi_le_pow
    refine ⟨⟨r, hr_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, ?_⟩
    · rwa [← hg_eq (r + 1), ← hg_eq r]
    · have : g r_lo ≤ g r := by
        dsimp only [g]; have : (r_lo : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        nlinarith
      linarith
    · have : g (r + 1) ≤ g r_hi := by
        dsimp only [g]; have : ((r + 1 : ℕ) : ℝ) ≤ (r_hi : ℝ) := by exact_mod_cast hr2
        nlinarith
      linarith
  choose rf hrf_mem hrf_lo hrf_hi using hbin
  let F : Fin N → Fin (2 ^ q) := fun j => if hj : j ∈ S_jmp then rf j hj else ⟨0, by positivity⟩
  refine Finset.card_le_card_of_injOn F (fun j hj => ?_) ?_
  · have hj' : j ∈ S_jmp := hj
    change F j ∈ T
    dsimp only [F]; rw [dite_eq_left hj']; exact hrf_mem j hj'
  · intro j₁ hj₁ j₂ hj₂ heq
    have hj₁' : j₁ ∈ S_jmp := hj₁
    have hj₂' : j₂ ∈ S_jmp := hj₂
    have heq' : rf j₁ hj₁' = rf j₂ hj₂' := by
      dsimp only [F] at heq; rw [dite_eq_left hj₁', dite_eq_left hj₂'] at heq; exact heq
    by_contra hne_j
    have hlt_absurd : ∀ (a₁ a₂ : Fin N) (ha₁ : a₁ ∈ S_jmp) (ha₂ : a₂ ∈ S_jmp),
        rf a₁ ha₁ = rf a₂ ha₂ → a₁ < a₂ → False := fun a₁ a₂ ha₁ ha₂ heqa hlt_a => by
      have h1 : g ((rf a₁ ha₁).val + 1) < τ a₁.succ + h := hrf_hi a₁ ha₁
      have h2 : τ a₂.castSucc + η - h < g (rf a₂ ha₂).val := hrf_lo a₂ ha₂
      have h3 : τ a₁.succ ≤ τ a₂.castSucc := hτ.monotone (show a₁.succ ≤ a₂.castSucc by
        change a₁.val + 1 ≤ a₂.val; exact hlt_a)
      have h4 : g (rf a₂ ha₂).val ≤ g ((rf a₁ ha₁).val + 1) := by
        rw [heqa]; dsimp only [g]; push_cast; linarith
      linarith
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · exact hlt_absurd j₁ j₂ hj₁' hj₂' heq' hlt
    · exact hlt_absurd j₂ j₁ hj₂' hj₁' heq'.symm hgt

/-- Exists-bad-regime probability corollary of `unified_hostRegime_badPred_lintegral_le` at
deterministic `s ≤ t`. -/
theorem unified_hostRegime_exists_bad_prob_le (h : H) (P : ℤ → HyperSpace H R → Prop)
    {q : ℝ} (hq : 0 ≤ q)
    (hP_m : ∀ m, MeasurableSet {θ : HyperSpace H R | P m θ})
    (hP_indep : ∀ m s L, IndepFun (fun θ : HyperSpace H R =>
        (PathSample.hostRegime (extractHyper θ) h s,
          PathSample.hostRegime (extractHyper θ) h (s + L)))
      (fun θ : HyperSpace H R => Set.indicator {θ' | P m θ'} (1 : HyperSpace H R → ℝ≥0∞) θ)
      hyperMeasure)
    (hP_cd : ∀ m θ₁ θ₂, (∀ c, ¬ isClockDevHyperCoord c → θ₁ c = θ₂ c) → (P m θ₁ ↔ P m θ₂))
    (hP_prob : ∀ m, hyperMeasure {θ : HyperSpace H R | P m θ} ≤ ENNReal.ofReal q)
    {s t : Time} (hst : s ≤ t) :
    unifiedMeasure {p : UnifiedSpace H R |
        ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h s)
          (PathSample.hostRegime (extractHyper p.1) h t), P m p.1}
      ≤ ENNReal.ofReal (q * (1 + fpHostSwRateMean * (t - s))) := by
  classical
  have hm0 : Measurable fun p : UnifiedSpace H R => PathSample.hostRegime (extractHyper p.1) h s :=
    fp_measurable_hostRegime h measurable_const
  have hm1 : Measurable fun p : UnifiedSpace H R => PathSample.hostRegime (extractHyper p.1) h t :=
    fp_measurable_hostRegime h measurable_const
  have hms : MeasurableSet {p : UnifiedSpace H R |
      ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h s)
        (PathSample.hostRegime (extractHyper p.1) h t), P m p.1} := by
    have heq : {p : UnifiedSpace H R |
        ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h s)
          (PathSample.hostRegime (extractHyper p.1) h t), P m p.1}
        = ⋃ m : ℤ, {p | PathSample.hostRegime (extractHyper p.1) h s ≤ m
            ∧ m ≤ PathSample.hostRegime (extractHyper p.1) h t ∧ P m p.1} := by
      ext p; simp [Finset.mem_Icc]
    rw [heq]
    exact MeasurableSet.iUnion fun m => (measurableSet_le hm0 measurable_const).inter
      ((measurableSet_le measurable_const hm1).inter (measurable_fst (hP_m m)))
  rw [← lintegral_indicator_one hms]
  refine (lintegral_mono fun p => ?_).trans
    (unified_hostRegime_badPred_lintegral_le h P hq hP_m hP_indep hP_cd hP_prob
      (t₀ := fun _ => s) (t₁ := fun _ => t) (L := t - s) (sub_nonneg.mpr hst)
      (fun _ => hst) (fun _ => le_rfl) (fun _ _ _ _ => rfl))
  by_cases hp : ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h s)
      (PathSample.hostRegime (extractHyper p.1) h t), P m p.1
  · rw [Set.indicator_of_mem (show p ∈ _ from hp), Pi.one_apply]
    obtain ⟨m, hm, hPm⟩ := hp
    have hpos : 0 < ((Finset.Icc (PathSample.hostRegime (extractHyper p.1) h s)
        (PathSample.hostRegime (extractHyper p.1) h t)).filter fun m' => P m' p.1).card :=
      Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hPm⟩⟩
    exact_mod_cast hpos
  · rw [Set.indicator_of_notMem (show p ∉ _ from hp)]; exact bot_le

end UnifiedHyperSlice

/-! ## Section 2: Fixed-`ξ_os ≤ z_os` `hostPaused` Bounds (`HostPausedAtXiOs`) -/

section HostPausedAtXiOs

/-- Fixed-`z_os` expected load cap for `hostPaused`. -/
def hostPausedLoadAt (z_os : ℝ) : ℝ :=
  (1 / 4) * Real.exp (-6 + (3 / 2) * z_os + 2 / 25)

/-- Fixed-`z_os` expected jump-rate cap for `hostPaused`. -/
def hostPausedRateAt (z_os : ℝ) : ℝ :=
  (1 / 4) * (500 + 250 / 3) * Real.exp (-6 + (9 / 10) * z_os + 4 / 25)

/-- Fixed-`z_os` variance-load constant for `hostPaused`. -/
def hostPausedCvarAt (z_os : ℝ) : ℝ :=
  (1 / 4) * (1 / 500 + 3 / 250) * Real.exp (-6 + (21 / 10) * z_os + 4 / 25)

/-- Fixed-`(z_os, z_rh)` per-regime load cap for `hostPaused`. -/
def hostPausedCapLoad (z_os z_rh : ℝ) : ℝ :=
  (1 / 4) * Real.exp (-6 + (3 / 2) * z_os + (2 / 5) * z_rh)

/-- Fixed-`(z_os, z_rh)` per-regime jump-mean cap for `hostPaused`. -/
def hostPausedCapMean (z_os z_rh : ℝ) : ℝ :=
  (12 / 1000) * Real.exp ((3 / 5) * z_os + (2 / 5) * z_rh)

/-- Fixed-`(z_os, z_rh)` per-regime total jump-rate cap for `hostPaused`. -/
def hostPausedCapRate (z_os z_rh : ℝ) : ℝ :=
  (1 / 4) * (500 + 250 / 3) * Real.exp (-6 + (9 / 10) * z_os + Real.sqrt (8 / 25) * z_rh)

theorem hostPausedLoadAt_pos (z_os : ℝ) : 0 < hostPausedLoadAt z_os := by
  unfold hostPausedLoadAt; positivity

theorem hostPausedRateAt_pos (z_os : ℝ) : 0 < hostPausedRateAt z_os := by
  unfold hostPausedRateAt; positivity

theorem hostPausedCvarAt_pos (z_os : ℝ) : 0 < hostPausedCvarAt z_os := by
  unfold hostPausedCvarAt; positivity

theorem hostPausedCapLoad_pos (z_os z_rh : ℝ) : 0 < hostPausedCapLoad z_os z_rh := by
  unfold hostPausedCapLoad; positivity

theorem hostPausedCapMean_pos (z_os z_rh : ℝ) : 0 < hostPausedCapMean z_os z_rh := by
  unfold hostPausedCapMean; positivity

theorem hostPausedCapRate_pos (z_os z_rh : ℝ) : 0 < hostPausedCapRate z_os z_rh := by
  unfold hostPausedCapRate; positivity

/-- Hybrid dyadic-Chernoff upper tail for `backlog (hostPaused h) t > x` at `ξ_os ≤ z_os`. -/
def hostPausedHybridTail (z_os : ℝ) (K₀ : ℕ) (x z_rh : ℝ) : ℝ :=
  let m_max := hostPausedCapMean z_os z_rh
  let l_max := hostPausedCapLoad z_os z_rh
  3 * komatsuTail z_rh * (1 + fpHostSwRateMean * ((2 : ℝ) ^ K₀ * x))
    + Real.exp (-(x / m_max) * (1 - Real.sqrt l_max) ^ 2)
    + (∑ k ∈ Finset.range K₀,
        Real.exp (-(((2 : ℝ) ^ k + 1) * x / m_max)
          * (1 - Real.sqrt (l_max * (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k + 1))) ^ 2))
    + (32 / (2 : ℝ) ^ K₀) * hostPausedCvarAt z_os / x

theorem hostPausedHybridTail_nonneg (z_os : ℝ) (K₀ : ℕ) {x : ℝ} (hx : 0 < x) (z_rh : ℝ) :
    0 ≤ hostPausedHybridTail z_os K₀ x z_rh := by
  unfold hostPausedHybridTail
  have h1 : 0 ≤ 3 * komatsuTail z_rh * (1 + fpHostSwRateMean * ((2 : ℝ) ^ K₀ * x)) :=
    mul_nonneg (mul_nonneg (by norm_num) (komatsuTail_nonneg z_rh))
      (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg (by positivity)))
  have h2 : 0 ≤ Real.exp (-(x / hostPausedCapMean z_os z_rh)
      * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh)) ^ 2) := (Real.exp_pos _).le
  have h3 : 0 ≤ ∑ k ∈ Finset.range K₀,
      Real.exp (-(((2 : ℝ) ^ k + 1) * x / hostPausedCapMean z_os z_rh)
        * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * (2 : ℝ) ^ (k + 1)
          / ((2 : ℝ) ^ k + 1))) ^ 2) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have h4 : 0 ≤ (32 / (2 : ℝ) ^ K₀) * hostPausedCvarAt z_os / x :=
    div_nonneg (mul_nonneg (by positivity) (hostPausedCvarAt_pos z_os).le) hx.le
  linarith

/-- Helper: `hostBlockLoad θ h m u 0 ≤ (1 / 4) * exp (-6 + (3 / 2) * ξ_os + (2 / 5) * p_0)`. -/
private theorem hostBlockLoad0_le_exp (θ : HyperSpace H R) (h : H) (m : ℤ) (u : Time) :
    PathSample.hostBlockLoad (extractHyper θ) h m u 0
      ≤ (1 / 4) * Real.exp (-6 + (3 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.hostRegimeParam h 0 m))
    := by
  unfold PathSample.hostBlockLoad
  have hsm := softmaxLoad_le_exp (fun j : Fin 2 =>
    if j = 0 then (-7 + (3 / 2) * PathSample.xiOs (extractHyper θ) h
        + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 0 m))
      + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 1 m))
        * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u)
    else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h
        + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 2 m))
      + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 3 m))
        * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 u)) 0
  have hst1 := sigmoid_mul_tanh_le_one ((1 / 2) * θ (.hostRegimeParam h 1 m))
    (PathSample.hostGP (extractHyper θ) h 0 u)
  refine mul_le_mul_of_nonneg_left (hsm.trans (Real.exp_le_exp.mpr ?_)) (by norm_num)
  simp only [↓reduceIte, PathSample.xiOs, extractHyper, extractHyperCoord, id_eq]; linarith

private theorem hostBlockLoad0_le_quarter (θ : HyperSpace H R) (h : H) (m : ℤ) (u : Time) :
    PathSample.hostBlockLoad (extractHyper θ) h m u 0 ≤ 1 / 4 := by
  unfold PathSample.hostBlockLoad
  have hlt := softmaxLoad_lt_one (fun j : Fin 2 =>
    if j = 0 then (-7 + (3 / 2) * PathSample.xiOs (extractHyper θ) h
        + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 0 m))
      + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 1 m))
        * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u)
    else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h
        + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 2 m))
      + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 3 m))
        * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 u)) 0
  linarith

private theorem continuous_hostPaused_rates (θ : HyperSpace H R) (h : H) (m : ℤ) :
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    let μ := w * PathSample.hostPauseMean₁ (extractHyper θ) h m
      + (1 - w) * PathSample.hostPauseMean₂ (extractHyper θ) h m
    Continuous (fun t => w * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / μ)
      ∧ Continuous (fun t => (1 - w) * PathSample.hostBlockLoad (extractHyper θ) h m t 0 / μ) := by
  have hgp : ∀ idx : Fin 4, Continuous (PathSample.hostGP (extractHyper θ) h idx) := fun idx => by
    unfold PathSample.hostGP extractHyper extractHyperCoord; dsimp only
    exact (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)
  have hbl : Continuous fun t => PathSample.hostBlockLoad (extractHyper θ) h m t 0 := by
    unfold PathSample.hostBlockLoad
    refine continuous_const.mul (continuous_softmaxLoad_fin2 ?_ 0)
    intro l; fin_cases l
    · dsimp only
      exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 0)))
    · dsimp only
      exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 1)))
  exact ⟨(continuous_const.mul hbl).div_const _, (continuous_const.mul hbl).div_const _⟩

private theorem hostPaused_rate_identities (θ : HyperSpace H R) (h : H) (m : ℤ) (u : Time) :
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    let m₁ := PathSample.hostPauseMean₁ (extractHyper θ) h m
    let m₂ := PathSample.hostPauseMean₂ (extractHyper θ) h m
    let μ := w * m₁ + (1 - w) * m₂
    let r₁ := w * PathSample.hostBlockLoad (extractHyper θ) h m u 0 / μ
    let r₂ := (1 - w) * PathSample.hostBlockLoad (extractHyper θ) h m u 0 / μ
    0 < μ
      ∧ 0 ≤ r₁ ∧ 0 ≤ r₂
      ∧ m₁ * r₁ + m₂ * r₂ = PathSample.hostBlockLoad (extractHyper θ) h m u 0
      ∧ r₁ + r₂ ≤ PathSample.hostBlockLoad (extractHyper θ) h m u 0 * (m₁⁻¹ + m₂⁻¹)
      ∧ 2 * m₁ ^ 2 * r₁ + 2 * m₂ ^ 2 * r₂
          ≤ 2 * (m₁ + m₂) * PathSample.hostBlockLoad (extractHyper θ) h m u 0 := by
  intro w m₁ m₂ μ r₁ r₂
  have hw0 : 0 < w := sigmoid_pos _
  have hw1 : 0 < 1 - w := sub_pos.mpr (sigmoid_lt_one _)
  have hm₁ : 0 < m₁ := PathSample.logNorm_pos _ _ _
  have hm₂ : 0 < m₂ := PathSample.logNorm_pos _ _ _
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  have hbl0 : 0 ≤ PathSample.hostBlockLoad (extractHyper θ) h m u 0 := by
    unfold PathSample.hostBlockLoad
    exact mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le
  have hr₁ : 0 ≤ r₁ := div_nonneg (mul_nonneg hw0.le hbl0) hμ.le
  have hr₂ : 0 ≤ r₂ := div_nonneg (mul_nonneg hw1.le hbl0) hμ.le
  have hload : m₁ * r₁ + m₂ * r₂ = PathSample.hostBlockLoad (extractHyper θ) h m u 0 := by
    dsimp only [r₁, r₂, μ]; field_simp [hμ.ne']
  have hrate : r₁ + r₂ ≤ PathSample.hostBlockLoad (extractHyper θ) h m u 0 * (m₁⁻¹ + m₂⁻¹) := by
    have hsum : r₁ + r₂ = PathSample.hostBlockLoad (extractHyper θ) h m u 0 / μ := by
      dsimp only [r₁, r₂]; ring
    rw [hsum, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hbl0
    rw [inv_le_iff_one_le_mul₀' hμ]
    have hmul : μ * (m₁⁻¹ + m₂⁻¹) = w + (1 - w) + w * (m₁ / m₂) + (1 - w) * (m₂ / m₁) := by
      dsimp only [μ]; field_simp [hm₁.ne', hm₂.ne']; ring
    rw [hmul]
    have h1 : 0 ≤ w * (m₁ / m₂) := by positivity
    have h2 : 0 ≤ (1 - w) * (m₂ / m₁) := by positivity
    linarith
  have hvar : 2 * m₁ ^ 2 * r₁ + 2 * m₂ ^ 2 * r₂
      ≤ 2 * (m₁ + m₂) * PathSample.hostBlockLoad (extractHyper θ) h m u 0 := by
    rw [← hload]
    have h1 : 0 ≤ 2 * m₂ * (m₁ * r₁) := by positivity
    have h2 : 0 ≤ 2 * m₁ * (m₂ * r₂) := by positivity
    nlinarith
  exact ⟨hμ, hr₁, hr₂, hload, hrate, hvar⟩


/-- Named phase-1 intensity of macro-frozen `hostPaused` (keeps elaboration fast and avoids
`whnf` unfolding of repeated inline `let` expressions). -/
def hpRate₁ (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H)
    (θ : HyperSpace H R) (m : ℤ) (u : Time) : ℝ :=
  let θ' := hyperFreeze Ph v θ
  let w := PathSample.hostPauseWeight (extractHyper θ') h m
  let μ := w * PathSample.hostPauseMean₁ (extractHyper θ') h m
    + (1 - w) * PathSample.hostPauseMean₂ (extractHyper θ') h m
  w * PathSample.hostBlockLoad (extractHyper θ') h m u 0 / μ

/-- Named phase-2 intensity of macro-frozen `hostPaused`. -/
def hpRate₂ (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H)
    (θ : HyperSpace H R) (m : ℤ) (u : Time) : ℝ :=
  let θ' := hyperFreeze Ph v θ
  let w := PathSample.hostPauseWeight (extractHyper θ') h m
  let μ := w * PathSample.hostPauseMean₁ (extractHyper θ') h m
    + (1 - w) * PathSample.hostPauseMean₂ (extractHyper θ') h m
  (1 - w) * PathSample.hostBlockLoad (extractHyper θ') h m u 0 / μ

def hpMean₁ (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H)
    (θ : HyperSpace H R) (m : ℤ) : ℝ :=
  PathSample.hostPauseMean₁ (extractHyper (hyperFreeze Ph v θ)) h m

def hpMean₂ (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H)
    (θ : HyperSpace H R) (m : ℤ) : ℝ :=
  PathSample.hostPauseMean₂ (extractHyper (hyperFreeze Ph v θ)) h m

private theorem hp_mono (p : UnifiedSpace H R) (h : H) :
    Monotone (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) :=
  switchedCox_monotone _ _ _ _ _ _ _ _

private theorem hp_tame (p : UnifiedSpace H R) (h : H) :
    Tame (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) :=
  switchedCox_tame _ _ _ _ _ _ _ _

private theorem measurable_hostSwRate_hyper (h : H) :
    Measurable fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h := by
  unfold PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord; dsimp only
  exact Real.continuous_exp.measurable.comp
    (measurable_const.add (measurable_const.mul (measurable_pi_apply (HyperCoord.swHostRateG h))))

private def hpBound (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H)
    (θ : HyperSpace H R) (m : ℤ) : ℝ :=
  1 / (4 * (PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v θ)) h m
      * hpMean₁ Ph v h θ m
    + (1 - PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v θ)) h m)
      * hpMean₂ Ph v h θ m))

private def hpRaw (Ph : HyperCoord H R → Prop) [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H)
    (p : UnifiedSpace H R) : Time → ℝ :=
  switchedCoxRaw (pausedPath (p.1 (.swHostCells h))) (PathSample.hostSwRate (extractHyper p.1) h)
    (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
    (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
    (fun m => pausedPath (p.2 (.hostPauseCells h 1 m)))

private theorem hpRate₁_le_bound {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H)
    (θ : HyperSpace H R) (m : ℤ) (u : Time) :
    hpRate₁ Ph v h θ m u ≤ hpBound Ph v h θ m := by
  have hid := hostPaused_rate_identities (hyperFreeze Ph v θ) h m u
  have hbl := hostBlockLoad0_le_quarter (hyperFreeze Ph v θ) h m u
  have hbl0 : 0 ≤ PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v θ)) h m u 0 := by
    unfold PathSample.hostBlockLoad; exact mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le
  have hnum : PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v θ)) h m
      * PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v θ)) h m u 0 ≤ 1 / 4 :=
    (mul_le_mul (sigmoid_lt_one _).le hbl hbl0 zero_le_one).trans_eq (one_mul _)
  unfold hpRate₁ hpBound hpMean₁ hpMean₂
  calc _ ≤ (1 / 4) / _ := div_le_div_of_nonneg_right hnum hid.1.le
    _ = _ := by field_simp [hid.1.ne']

private theorem hpRate₂_le_bound {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H)
    (θ : HyperSpace H R) (m : ℤ) (u : Time) :
    hpRate₂ Ph v h θ m u ≤ hpBound Ph v h θ m := by
  have hid := hostPaused_rate_identities (hyperFreeze Ph v θ) h m u
  have hbl := hostBlockLoad0_le_quarter (hyperFreeze Ph v θ) h m u
  have hbl0 : 0 ≤ PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v θ)) h m u 0 := by
    unfold PathSample.hostBlockLoad; exact mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le
  have hw0 : 0 < PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v θ)) h m :=
    sigmoid_pos _
  have hw1 : 1 - PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v θ)) h m ≤ 1 := by
    linarith
  have hnum : (1 - PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v θ)) h m)
      * PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v θ)) h m u 0 ≤ 1 / 4 :=
    (mul_le_mul hw1 hbl hbl0 zero_le_one).trans_eq (one_mul _)
  unfold hpRate₂ hpBound hpMean₁ hpMean₂
  calc _ ≤ (1 / 4) / _ := div_le_div_of_nonneg_right hnum hid.1.le
    _ = _ := by field_simp [hid.1.ne']

private theorem hp_freeze_eq_switchedCox {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H) (p : UnifiedSpace H R) :
    PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
      = switchedCox (pausedPath (p.1 (.swHostCells h)))
          (PathSample.hostSwRate (extractHyper p.1) h)
          (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
          (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) := by
  unfold PathSample.hostPaused
  have hsw : (extractHyper (hyperFreeze Ph v p.1)) (.swHostCells h)
      = pausedPath (p.1 (.swHostCells h)) := by
    unfold extractHyper extractHyperCoord; dsimp only
    rw [hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])]
  rw [hsw, hyperFreeze_hostSwRate_eq hPh v p.1 h]; rfl

private theorem hpRaw_monotone {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H) (p : UnifiedSpace H R) :
    Monotone (hpRaw Ph v h p) :=
  switchedCoxRaw_monotone (pausedPath_zero _) (pausedPath_monotone _)
    (PathSample.logNorm_pos _ _ _).le
    (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v p.1) h m).1)
    (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v p.1) h m).2)
    (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v p.1) h m u).2.1)
    (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v p.1) h m u).2.2.1)
    (hpRate₁_le_bound v h p.1) (hpRate₂_le_bound v h p.1)
    (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
    (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)

private theorem hp_freeze_rightContinuous {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H) (p : UnifiedSpace H R) (u : Time) :
    ContinuousWithinAt (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
      (extractDyn p.2) h) (Set.Ici u) u := by
  rw [hp_freeze_eq_switchedCox hPh v h p]
  by_cases ht : Tame (hpRaw Ph v h p)
  · rw [show switchedCox (pausedPath (p.1 (.swHostCells h)))
        (PathSample.hostSwRate (extractHyper p.1) h)
        (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
        (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
        (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = hpRaw Ph v h p from
      switchedCox_eq_raw ht (hpRaw_monotone v h p)]
    exact switchedCoxRaw_rightContinuous (pausedPath_zero _) (pausedPath_monotone _)
      (PathSample.logNorm_pos _ _ _).le
      (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v p.1) h m).1)
      (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v p.1) h m).2)
      (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v p.1) h m u).2.1)
      (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v p.1) h m u).2.2.1)
      (hpRate₁_le_bound v h p.1) (hpRate₂_le_bound v h p.1) u
  · have h0 : switchedCox (pausedPath (p.1 (.swHostCells h)))
        (PathSample.hostSwRate (extractHyper p.1) h)
        (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
        (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
        (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = fun _ => 0 := by
      unfold switchedCox; exact ite_eq_right fun h' => ht h'.1
    rw [h0]; exact continuousWithinAt_const

private theorem hostPaused_iIndepFun_cells (h : H) :
    iIndepFun (fun (k : Fin 2 × ℤ) (ω : DynSpace H R) =>
      if k.1 = 0 then ω (.hostPauseCells h 0 k.2) else ω (.hostPauseCells h 1 k.2))
      dynMeasure := by
  let g : Fin 2 × ℤ → DynCoord H R := fun k => .hostPauseCells h k.1 k.2
  have hg_inj : Function.Injective g := fun ⟨p₁, m₁⟩ ⟨p₂, m₂⟩ heq => by
    simp only [g, DynCoord.hostPauseCells.injEq] at heq
    exact Prod.ext heq.2.1 heq.2.2
  have hpre := (iIndepFun_dynCoords_fp (H := H) (R := R)).precomp hg_inj
  have heq : (fun (k : Fin 2 × ℤ) (ω : DynSpace H R) =>
        if k.1 = 0 then ω (.hostPauseCells h 0 k.2) else ω (.hostPauseCells h 1 k.2))
      = fun k ω => ω (g k) := by
    funext ⟨ph, m⟩ ω; fin_cases ph
    · simp only [Fin.zero_eta, ↓reduceIte, g]
    · change (if (1 : Fin 2) = 0 then _ else _) = _; rw [ite_eq_right (by decide)]; rfl
  rw [heq]; exact hpre

/-- Macro-frozen `hostPaused` depends only on non-clock/dev coordinates. -/
theorem hostPaused_freeze_clockDev_comp {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H) {p₁ p₂ : UnifiedSpace H R}
    (hH : ∀ c, ¬ isClockDevHyperCoord c → p₁.1 c = p₂.1 c)
    (hD : ∀ d, ¬ isClockDevDynCoord d → p₁.2 d = p₂.2 d) :
    PathSample.hostPaused (extractHyper (hyperFreeze Ph v p₁.1)) (extractDyn p₁.2) h
      = PathSample.hostPaused (extractHyper (hyperFreeze Ph v p₂.1)) (extractDyn p₂.2) h := by
  refine hostPaused_clockDev_comp h (p₁ := unifiedFreezeHyper Ph v p₁)
    (p₂ := unifiedFreezeHyper Ph v p₂) (fun c hc => ?_) hD
  by_cases hpc : Ph c
  · simp only [unifiedFreezeHyper_eq, hyperFreeze_pos hpc]
  · simp only [unifiedFreezeHyper_eq, hyperFreeze_neg hpc]; exact hH c hc

private theorem hp_freeze_measurable {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H) (m : ℤ) :
    (Measurable fun p : HyperSpace H R × Time => hpRate₁ Ph v h p.1 m p.2)
    ∧ (Measurable fun p : HyperSpace H R × Time => hpRate₂ Ph v h p.1 m p.2)
    ∧ (Measurable fun θ : HyperSpace H R => hpMean₁ Ph v h θ m)
    ∧ (Measurable fun θ : HyperSpace H R => hpMean₂ Ph v h θ m) := by
  have hf := measurable_hyperFreeze Ph v
  have hm_w : Measurable fun θ : HyperSpace H R =>
      PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v θ)) h m := by
    have h1 : Measurable fun θ : HyperSpace H R =>
        hyperFreeze Ph v θ (.hostRegimeParam h 6 m) := (measurable_pi_apply _).comp hf
    unfold PathSample.hostPauseWeight extractHyper extractHyperCoord sigmoid; dsimp only; fun_prop
  have hm_m1 : Measurable fun θ : HyperSpace H R => hpMean₁ Ph v h θ m := by
    have h1 : Measurable fun θ : HyperSpace H R => hyperFreeze Ph v θ (.xiHostOs h) :=
      (measurable_pi_apply _).comp hf
    have h2 : Measurable fun θ : HyperSpace H R =>
        hyperFreeze Ph v θ (.hostRegimeParam h 4 m) := (measurable_pi_apply _).comp hf
    unfold hpMean₁ PathSample.hostPauseMean₁ PathSample.logNorm PathSample.xiOs
      extractHyper extractHyperCoord; dsimp only; fun_prop
  have hm_m2 : Measurable fun θ : HyperSpace H R => hpMean₂ Ph v h θ m := by
    have h1 : Measurable fun θ : HyperSpace H R => hyperFreeze Ph v θ (.xiHostOs h) :=
      (measurable_pi_apply _).comp hf
    have h2 : Measurable fun θ : HyperSpace H R =>
        hyperFreeze Ph v θ (.hostRegimeParam h 5 m) := (measurable_pi_apply _).comp hf
    unfold hpMean₂ PathSample.hostPauseMean₂ PathSample.logNorm PathSample.xiOs
      extractHyper extractHyperCoord; dsimp only; fun_prop
  have hm_gp : ∀ idx : Fin 4, Measurable fun p : HyperSpace H R × Time =>
      PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h idx p.2 := fun idx => by
    unfold PathSample.hostGP extractHyper extractHyperCoord; dsimp only
    have h1 : Measurable fun p : HyperSpace H R × Time =>
        hyperFreeze Ph v p.1 (.hostModGP h idx) :=
      ((measurable_pi_apply _).comp hf).comp measurable_fst
    have h2 : Measurable fun p : HyperSpace H R × Time =>
        hyperFreeze Ph v p.1 (.hostModTimeG h idx) :=
      ((measurable_pi_apply _).comp hf).comp measurable_fst
    have hdiv : Measurable fun p : HyperSpace H R × Time =>
        p.2 / PathSample.logNorm (Real.log 120) (3 / 5)
          (hyperFreeze Ph v p.1 (.hostModTimeG h idx)) := by
      unfold PathSample.logNorm; fun_prop
    exact (measurable_stationaryPath_uncurry 1 1).comp (h1.prodMk hdiv)
  have hm_bl : Measurable fun p : HyperSpace H R × Time =>
      PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v p.1)) h m p.2 0 := by
    unfold PathSample.hostBlockLoad softmaxLoad
    have h_a0 : Measurable fun p : HyperSpace H R × Time =>
        (-7 + (3 / 2) * PathSample.xiOs (extractHyper (hyperFreeze Ph v p.1)) h
          + (2 / 5) * hyperFreeze Ph v p.1 (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * hyperFreeze Ph v p.1 (.hostRegimeParam h 1 m))
          * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2) := by
      have h1 : Measurable fun p : HyperSpace H R × Time =>
          hyperFreeze Ph v p.1 (.xiHostOs h) :=
            ((measurable_pi_apply _).comp hf).comp measurable_fst
      have h2 : Measurable fun p : HyperSpace H R × Time =>
          hyperFreeze Ph v p.1 (.hostRegimeParam h 0 m) :=
        ((measurable_pi_apply _).comp hf).comp measurable_fst
      have h3 : Measurable fun p : HyperSpace H R × Time =>
          hyperFreeze Ph v p.1 (.hostRegimeParam h 1 m) :=
        ((measurable_pi_apply _).comp hf).comp measurable_fst
      have h4 : Measurable fun p : HyperSpace H R × Time =>
          Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2) :=
        continuous_tanh.measurable.comp (hm_gp 0)
      unfold PathSample.xiOs extractHyper extractHyperCoord sigmoid; dsimp only; fun_prop
    have h_a1 : Measurable fun p : HyperSpace H R × Time =>
        (-65 / 10 + 2 * PathSample.xiNet (extractHyper (hyperFreeze Ph v p.1)) h
          + (2 / 5) * hyperFreeze Ph v p.1 (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * hyperFreeze Ph v p.1 (.hostRegimeParam h 3 m))
          * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 1 p.2) := by
      have h1 : Measurable fun p : HyperSpace H R × Time =>
          hyperFreeze Ph v p.1 .xiGlobalNet := ((measurable_pi_apply _).comp hf).comp measurable_fst
      have h2 : Measurable fun p : HyperSpace H R × Time =>
          hyperFreeze Ph v p.1 (.xiHostNet h) :=
            ((measurable_pi_apply _).comp hf).comp measurable_fst
      have h3 : Measurable fun p : HyperSpace H R × Time =>
          hyperFreeze Ph v p.1 (.hostRegimeParam h 2 m) :=
        ((measurable_pi_apply _).comp hf).comp measurable_fst
      have h4 : Measurable fun p : HyperSpace H R × Time =>
          hyperFreeze Ph v p.1 (.hostRegimeParam h 3 m) :=
        ((measurable_pi_apply _).comp hf).comp measurable_fst
      have h5 : Measurable fun p : HyperSpace H R × Time =>
          Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 1 p.2) :=
        continuous_tanh.measurable.comp (hm_gp 1)
      unfold PathSample.xiNet extractHyper extractHyperCoord sigmoid; dsimp only; fun_prop
    have hfun_eq : (fun p : HyperSpace H R × Time =>
        (1 / 4 : ℝ) * (Real.exp (if (0 : Fin 2) = 0 then
            (-7 + (3 / 2) * PathSample.xiOs (extractHyper (hyperFreeze Ph v p.1)) h
              + (2 / 5) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 0 m))
            + sigmoid ((1 / 2) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 1 m))
              * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2)
          else
            (-65 / 10 + 2 * PathSample.xiNet (extractHyper (hyperFreeze Ph v p.1)) h
              + (2 / 5) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 2 m))
            + sigmoid ((1 / 2) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 3 m))
              * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 1 p.2))
          / (1 + ∑ j : Fin 2, Real.exp (if j = 0 then
            (-7 + (3 / 2) * PathSample.xiOs (extractHyper (hyperFreeze Ph v p.1)) h
              + (2 / 5) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 0 m))
            + sigmoid ((1 / 2) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 1 m))
              * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2)
          else
            (-65 / 10 + 2 * PathSample.xiNet (extractHyper (hyperFreeze Ph v p.1)) h
              + (2 / 5) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 2 m))
            + sigmoid ((1 / 2) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 3 m))
              * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 1 p.2)))))
        = fun p => (1 / 4 : ℝ) * (Real.exp ((-7 + (3 / 2) * PathSample.xiOs
              (extractHyper (hyperFreeze Ph v p.1)) h
              + (2 / 5) * hyperFreeze Ph v p.1 (.hostRegimeParam h 0 m))
            + sigmoid ((1 / 2) * hyperFreeze Ph v p.1 (.hostRegimeParam h 1 m))
              * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2))
          / (1 + (Real.exp ((-7 + (3 / 2) * PathSample.xiOs
                (extractHyper (hyperFreeze Ph v p.1)) h
                + (2 / 5) * hyperFreeze Ph v p.1 (.hostRegimeParam h 0 m))
              + sigmoid ((1 / 2) * hyperFreeze Ph v p.1 (.hostRegimeParam h 1 m))
                * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2))
            + Real.exp ((-65 / 10 + 2 * PathSample.xiNet
                (extractHyper (hyperFreeze Ph v p.1)) h
                + (2 / 5) * hyperFreeze Ph v p.1 (.hostRegimeParam h 2 m))
              + sigmoid ((1 / 2) * hyperFreeze Ph v p.1 (.hostRegimeParam h 3 m))
                * Real.tanh
                  (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 1 p.2))))) := by
      funext p; rw [Fin.sum_univ_two]; rfl
    rw [hfun_eq]
    exact measurable_const.mul ((Real.continuous_exp.measurable.comp h_a0).div
      (measurable_const.add ((Real.continuous_exp.measurable.comp h_a0).add
        (Real.continuous_exp.measurable.comp h_a1))))
  have hm_w' : Measurable fun p : HyperSpace H R × Time =>
      PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v p.1)) h m :=
    hm_w.comp measurable_fst
  have hm_m1' : Measurable fun p : HyperSpace H R × Time => hpMean₁ Ph v h p.1 m :=
    hm_m1.comp measurable_fst
  have hm_m2' : Measurable fun p : HyperSpace H R × Time => hpMean₂ Ph v h p.1 m :=
    hm_m2.comp measurable_fst
  refine ⟨?_, ?_, hm_m1, hm_m2⟩
  · exact (hm_w'.mul hm_bl).div ((hm_w'.mul hm_m1').add ((measurable_const.sub hm_w').mul hm_m2'))
  · exact ((measurable_const.sub hm_w').mul hm_bl).div
      ((hm_w'.mul hm_m1').add ((measurable_const.sub hm_w').mul hm_m2'))

private theorem hpRaw_measurable {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H) (u : Time) :
    Measurable fun p : UnifiedSpace H R => hpRaw Ph v h p u := by
  have heq : (fun p : UnifiedSpace H R => hpRaw Ph v h p u)
      = fun p : HyperSpace H R × DynSpace H R =>
          switchedCoxRaw (pausedPath (p.1 (.swHostCells h)))
            (PathSample.hostSwRate (extractHyper p.1) h)
            (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
            (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
            (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) u := rfl
  rw [heq]
  exact @measurable_switchedCoxRaw_all (HyperSpace H R) (DynSpace H R) _ _
    (fun θ => pausedPath (θ (.swHostCells h)))
    (fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (hpRate₁ Ph v h) (hpRate₂ Ph v h) (hpMean₁ Ph v h) (hpMean₂ Ph v h)
    (fun ω m => ω (.hostPauseCells h 0 m)) (fun ω m => ω (.hostPauseCells h 1 m))
    (fun w => (measurable_pausedPath w).comp (measurable_pi_apply (HyperCoord.swHostCells h)))
    (fun _ w => pausedPath_rightContinuous _ w)
    (measurable_hostSwRate_hyper h)
    (fun m => (hp_freeze_measurable v h m).1)
    (fun m => (hp_freeze_measurable v h m).2.1)
    (fun m => (hp_freeze_measurable v h m).2.2.1)
    (fun m => (hp_freeze_measurable v h m).2.2.2)
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 1 m : DynCoord H R)) u

private theorem measurable_hostRegime_hyper (h : H) (t : Time) :
    Measurable fun θ : HyperSpace H R => PathSample.hostRegime (extractHyper θ) h t := by
  have heq : (fun θ : HyperSpace H R => PathSample.hostRegime (extractHyper θ) h t)
      = (fun p : HyperSpace H R × Time =>
          regimeIdx (pausedPath (p.1 (.swHostCells h)))
            (PathSample.hostSwRate (extractHyper p.1) h) p.2) ∘ fun θ => (θ, t) := rfl
  rw [heq]
  exact (measurable_regimeIdx_uncurry
    (sw := fun θ : HyperSpace H R => pausedPath (θ (.swHostCells h)))
    (lamSw := fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swHostCells h)))
    (fun _ u => pausedPath_rightContinuous _ u)
    (measurable_hostSwRate_hyper h)).comp
    (measurable_id.prodMk (measurable_const (a := t)))

private theorem hp_mean_le_cap {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os z_rh : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    {θ : HyperSpace H R} {m : ℤ}
    (h4 : θ (.hostRegimeParam h 4 m) ≤ z_rh) (h5 : θ (.hostRegimeParam h 5 m) ≤ z_rh) :
    hpMean₁ Ph v h θ m ≤ hostPausedCapMean z_os z_rh
      ∧ hpMean₂ Ph v h θ m ≤ hostPausedCapMean z_os z_rh := by
  have hos : hyperFreeze Ph v θ (.xiHostOs h) ≤ z_os := by rw [hyperFreeze_pos hPh_os]; exact hv_os
  have hp4 : hyperFreeze Ph v θ (.hostRegimeParam h 4 m) = θ (.hostRegimeParam h 4 m) :=
    hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
  have hp5 : hyperFreeze Ph v θ (.hostRegimeParam h 5 m) = θ (.hostRegimeParam h 5 m) :=
    hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
  constructor
  · unfold hpMean₁ PathSample.hostPauseMean₁ PathSample.logNorm PathSample.xiOs
      extractHyper extractHyperCoord hostPausedCapMean; simp only [id_eq]; rw [hp4]
    rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num)]
    exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by norm_num)
  · unfold hpMean₂ PathSample.hostPauseMean₂ PathSample.logNorm PathSample.xiOs
      extractHyper extractHyperCoord hostPausedCapMean; simp only [id_eq]; rw [hp5]
    rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

private theorem hp_load_le_cap {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os z_rh : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    {θ : HyperSpace H R} {m : ℤ} (h0 : θ (.hostRegimeParam h 0 m) ≤ z_rh) (u : Time) :
    hpMean₁ Ph v h θ m * hpRate₁ Ph v h θ m u + hpMean₂ Ph v h θ m * hpRate₂ Ph v h θ m u
      ≤ hostPausedCapLoad z_os z_rh := by
  have hid := hostPaused_rate_identities (hyperFreeze Ph v θ) h m u
  have hload : hpMean₁ Ph v h θ m * hpRate₁ Ph v h θ m u
      + hpMean₂ Ph v h θ m * hpRate₂ Ph v h θ m u
      = PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v θ)) h m u 0 := hid.2.2.2.1
  rw [hload]
  have hbl := hostBlockLoad0_le_exp (hyperFreeze Ph v θ) h m u
  have hos : hyperFreeze Ph v θ (.xiHostOs h) ≤ z_os := by rw [hyperFreeze_pos hPh_os]; exact hv_os
  have hp0 : hyperFreeze Ph v θ (.hostRegimeParam h 0 m) = θ (.hostRegimeParam h 0 m) :=
    hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
  unfold hostPausedCapLoad
  refine hbl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  rw [hp0]; linarith

private theorem hp_rate_sum_le_exp {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    (θ : HyperSpace H R) (m : ℤ) (u : Time) :
    hpRate₁ Ph v h θ m u + hpRate₂ Ph v h θ m u
      ≤ (1 / 4) * (500 * Real.exp (-6 + (9 / 10) * z_os
            + (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 4 m))
          + (250 / 3) * Real.exp (-6 + (9 / 10) * z_os
            + (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 5 m))) := by
  have hid := hostPaused_rate_identities (hyperFreeze Ph v θ) h m u
  have hbl := hostBlockLoad0_le_exp (hyperFreeze Ph v θ) h m u
  have hos : hyperFreeze Ph v θ (.xiHostOs h) ≤ z_os := by rw [hyperFreeze_pos hPh_os]; exact hv_os
  have hp0 : hyperFreeze Ph v θ (.hostRegimeParam h 0 m) = θ (.hostRegimeParam h 0 m) :=
    hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
  have hp4 : hyperFreeze Ph v θ (.hostRegimeParam h 4 m) = θ (.hostRegimeParam h 4 m) :=
    hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
  have hp5 : hyperFreeze Ph v θ (.hostRegimeParam h 5 m) = θ (.hostRegimeParam h 5 m) :=
    hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
  have hbl_exp : PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v θ)) h m u 0
      ≤ (1 / 4) * Real.exp (-6 + (3 / 2) * hyperFreeze Ph v θ (.xiHostOs h)
        + (2 / 5) * θ (.hostRegimeParam h 0 m)) := by rwa [hp0] at hbl
  have hm1_inv : (hpMean₁ Ph v h θ m)⁻¹
      = 500 * Real.exp (-(3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
        + (-(2 / 5)) * θ (.hostRegimeParam h 4 m)) := by
    unfold hpMean₁ PathSample.hostPauseMean₁ PathSample.logNorm PathSample.xiOs
      extractHyper extractHyperCoord; simp only [id_eq]; rw [hp4, ← Real.exp_neg]
    have hl : Real.log (2 / 1000 : ℝ) = -Real.log 500 := by
      rw [show (2 / 1000 : ℝ) = (500 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have heq : -(Real.log (2 / 1000) + (3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
        + (2 / 5) * θ (.hostRegimeParam h 4 m))
        = Real.log 500 + (-(3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
          + (-(2 / 5)) * θ (.hostRegimeParam h 4 m)) := by rw [hl]; ring
    rw [heq, Real.exp_add, Real.exp_log (by norm_num)]
  have hm2_inv : (hpMean₂ Ph v h θ m)⁻¹
      = (250 / 3) * Real.exp (-(3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
        + (-(2 / 5)) * θ (.hostRegimeParam h 5 m)) := by
    unfold hpMean₂ PathSample.hostPauseMean₂ PathSample.logNorm PathSample.xiOs
      extractHyper extractHyperCoord; simp only [id_eq]; rw [hp5, ← Real.exp_neg]
    have hl : Real.log (12 / 1000 : ℝ) = -Real.log (250 / 3) := by
      rw [show (12 / 1000 : ℝ) = (250 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have heq : -(Real.log (12 / 1000) + (3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
        + (2 / 5) * θ (.hostRegimeParam h 5 m))
        = Real.log (250 / 3) + (-(3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
          + (-(2 / 5)) * θ (.hostRegimeParam h 5 m)) := by rw [hl]; ring
    rw [heq, Real.exp_add, Real.exp_log (by norm_num)]
  have hsum_le : hpRate₁ Ph v h θ m u + hpRate₂ Ph v h θ m u
      ≤ PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v θ)) h m u 0
        * ((hpMean₁ Ph v h θ m)⁻¹ + (hpMean₂ Ph v h θ m)⁻¹) := hid.2.2.2.2.1
  calc hpRate₁ Ph v h θ m u + hpRate₂ Ph v h θ m u
      ≤ ((1 / 4) * Real.exp (-6 + (3 / 2) * hyperFreeze Ph v θ (.xiHostOs h)
            + (2 / 5) * θ (.hostRegimeParam h 0 m)))
          * (500 * Real.exp (-(3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
              + (-(2 / 5)) * θ (.hostRegimeParam h 4 m))
            + (250 / 3) * Real.exp (-(3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
              + (-(2 / 5)) * θ (.hostRegimeParam h 5 m))) := by
          refine hsum_le.trans ?_; rw [hm1_inv, hm2_inv]
          exact mul_le_mul_of_nonneg_right hbl_exp (by positivity)
    _ = (1 / 4) * (500 * Real.exp (-6 + (9 / 10) * hyperFreeze Ph v θ (.xiHostOs h)
            + (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 4 m))
          + (250 / 3) * Real.exp (-6 + (9 / 10) * hyperFreeze Ph v θ (.xiHostOs h)
            + (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 5 m))) := by
          have he1 : Real.exp (-6 + (3 / 2) * hyperFreeze Ph v θ (.xiHostOs h)
                + (2 / 5) * θ (.hostRegimeParam h 0 m))
              * Real.exp (-(3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
                + (-(2 / 5)) * θ (.hostRegimeParam h 4 m))
              = Real.exp (-6 + (9 / 10) * hyperFreeze Ph v θ (.xiHostOs h)
                + (2 / 5) * θ (.hostRegimeParam h 0 m)
                + (-(2 / 5)) * θ (.hostRegimeParam h 4 m)) := by
            rw [← Real.exp_add]; congr 1; ring
          have he2 : Real.exp (-6 + (3 / 2) * hyperFreeze Ph v θ (.xiHostOs h)
                + (2 / 5) * θ (.hostRegimeParam h 0 m))
              * Real.exp (-(3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
                + (-(2 / 5)) * θ (.hostRegimeParam h 5 m))
              = Real.exp (-6 + (9 / 10) * hyperFreeze Ph v θ (.xiHostOs h)
                + (2 / 5) * θ (.hostRegimeParam h 0 m)
                + (-(2 / 5)) * θ (.hostRegimeParam h 5 m)) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination 125 * he1 + (125 / 6 : ℝ) * he2
    _ ≤ _ := by gcongr

/-- Measurable upper-cap integrand for `hostPaused` `Ivar` on `[s, t]` at `ξ_os ≤ z_os`. -/
def hostPausedIvarCap (z_os : ℝ) (h : H) (θ : HyperSpace H R) (s t : Time) : ℝ :=
  ∑ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper θ) h s)
      (PathSample.hostRegime (extractHyper θ) h t),
    (2 * ((1 / 4) * (1 / 500) * Real.exp (-6 + (21 / 10) * z_os
          + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 4 m))
        + (1 / 4) * (3 / 250) * Real.exp (-6 + (21 / 10) * z_os
          + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 5 m))))
      * (∫ u in s..t, if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0)

theorem measurable_hostPausedIvarCap (z_os : ℝ) (h : H) {s t : Time} (hst : s ≤ t) :
    Measurable fun θ : HyperSpace H R => ENNReal.ofReal (hostPausedIvarCap z_os h θ s t) := by
  have hreg := measurable_regimeIdx_uncurry
    (sw := fun θ : HyperSpace H R => pausedPath (θ (.swHostCells h)))
    (lamSw := fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swHostCells h)))
    (fun _ u => pausedPath_rightContinuous _ u)
    (measurable_hostSwRate_hyper h)
  have hlen_m : ∀ m : ℤ, Measurable fun θ : HyperSpace H R =>
      ∫ u in s..t, if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0 :=
        fun m => by
    have hms : MeasurableSet {p : HyperSpace H R × Time |
        PathSample.hostRegime (extractHyper p.1) h p.2 = m} :=
      (measurableSet_singleton m).preimage hreg
    have hint_m : Measurable fun p : HyperSpace H R × Time =>
        if PathSample.hostRegime (extractHyper p.1) h p.2 = m then (1 : ℝ) else 0 :=
      measurable_const.ite hms measurable_const
    have heq : (fun θ : HyperSpace H R =>
          ∫ u in s..t, if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0)
        = fun θ => ∫ u, (if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0)
            ∂(volume.restrict (Set.Ioc s t)) := by
      funext θ; rw [intervalIntegral.integral_of_le hst]
    rw [heq]; exact (hint_m.stronglyMeasurable.integral_prod_right').measurable
  let fterm : ℤ → HyperSpace H R → ℝ≥0∞ := fun m θ => ENNReal.ofReal (
    (2 * ((1 / 4) * (1 / 500) * Real.exp (-6 + (21 / 10) * z_os
          + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 4 m))
        + (1 / 4) * (3 / 250) * Real.exp (-6 + (21 / 10) * z_os
          + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 5 m))))
      * (∫ u in s..t, if PathSample.hostRegime (extractHyper θ) h u = m then (1 : ℝ) else 0))
  have hterm_m : ∀ m : ℤ, Measurable (fterm m) := fun m => by
    have h0 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m) :=
      measurable_pi_apply _
    have h4 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 4 m) :=
      measurable_pi_apply _
    have h5 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 5 m) :=
      measurable_pi_apply _
    have hl := hlen_m m
    dsimp only [fterm]; fun_prop
  have heq : (fun θ : HyperSpace H R => ENNReal.ofReal (hostPausedIvarCap z_os h θ s t))
      = fun θ => ⨆ S : Finset ℤ, ∑ m ∈ S, fterm m θ := by
    funext θ
    rw [← tsum_eq_iSup_sum]
    unfold hostPausedIvarCap
    rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hst fun u _ => by split_ifs <;> norm_num))]
    refine (tsum_eq_sum (s := Finset.Icc (PathSample.hostRegime (extractHyper θ) h s)
      (PathSample.hostRegime (extractHyper θ) h t)) fun m hm => ?_).symm
    have hzero : (∫ u in s..t, if PathSample.hostRegime (extractHyper θ) h u = m
        then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
      · exact intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hst] at hu; rw [ite_eq_right]; intro heq; subst heq
      exact hm (Finset.mem_Icc.mpr ⟨regimeIdx_mono (pausedPath_monotone _)
        (PathSample.logNorm_pos _ _ _).le hu.1,
        regimeIdx_mono (pausedPath_monotone _) (PathSample.logNorm_pos _ _ _).le hu.2⟩)
    change ENNReal.ofReal (_ * _) = 0
    rw [hzero, mul_zero, ENNReal.ofReal_zero]
  rw [heq]
  exact Measurable.iSup fun S => Finset.measurable_sum S fun m _ => hterm_m m

/-- Pointwise bound of `hostPaused` `Ivar` by `hostPausedIvarCap` and its `hyperMeasure` integral
`≤ 2 * hostPausedCvarAt z_os * (t - s)`. -/
theorem hostPaused_ivar_le_cap_and_lintegral
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    {s t : Time} (hst : s ≤ t) :
    (∀ θ : HyperSpace H R,
      (∑ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper θ) h s)
          (PathSample.hostRegime (extractHyper θ) h t),
        (2 * hpMean₁ Ph v h θ m ^ 2
            * (regimeCumIntensity (pausedPath (θ (.swHostCells h)))
                (PathSample.hostSwRate (extractHyper θ) h) (hpRate₁ Ph v h θ) m t
              - regimeCumIntensity (pausedPath (θ (.swHostCells h)))
                (PathSample.hostSwRate (extractHyper θ) h) (hpRate₁ Ph v h θ) m s)
          + 2 * hpMean₂ Ph v h θ m ^ 2
            * (regimeCumIntensity (pausedPath (θ (.swHostCells h)))
                (PathSample.hostSwRate (extractHyper θ) h) (hpRate₂ Ph v h θ) m t
              - regimeCumIntensity (pausedPath (θ (.swHostCells h)))
                (PathSample.hostSwRate (extractHyper θ) h) (hpRate₂ Ph v h θ) m s)))
      ≤ hostPausedIvarCap z_os h θ s t)
    ∧ (∫⁻ θ : HyperSpace H R, ENNReal.ofReal (hostPausedIvarCap z_os h θ s t) ∂hyperMeasure
        ≤ ENNReal.ofReal (2 * hostPausedCvarAt z_os * (t - s))) := by
  let Ssw : Set (HyperCoord H R) := {.swHostCells h, .swHostRateG h}
  let V_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    2 * ((1 / 4) * (1 / 500) * Real.exp (-6 + (21 / 10) * z_os
        + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 4 m))
      + (1 / 4) * (3 / 250) * Real.exp (-6 + (21 / 10) * z_os
        + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 5 m)))
  constructor
  · intro θ
    refine Finset.sum_le_sum fun m _ => ?_
    set θ' := hyperFreeze Ph v θ
    have hcont := continuous_hostPaused_rates θ' h m
    have hid := fun u => hostPaused_rate_identities θ' h m u
    have hsw_m := pausedPath_monotone (θ (.swHostCells h))
    have hlam_nn := (PathSample.logNorm_pos (Real.log (1 / 300)) 1 (θ (.swHostRateG h))).le
    have hs1 := regimeCumIntensity_sub (sw := pausedPath (θ (.swHostCells h)))
      (lamSw := PathSample.hostSwRate (extractHyper θ) h) hsw_m hlam_nn
      (phaseRate := hpRate₁ Ph v h θ)
      m hcont.1 (fun u => (hid u).2.1) (hpRate₁_le_bound v h θ m) s t
    have hs2 := regimeCumIntensity_sub (sw := pausedPath (θ (.swHostCells h)))
      (lamSw := PathSample.hostSwRate (extractHyper θ) h) hsw_m hlam_nn
      (phaseRate := hpRate₂ Ph v h θ)
      m hcont.2 (fun u => (hid u).2.2.1) (hpRate₂_le_bound v h θ m) s t
    rw [hs1, hs2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hi1 := intervalIntegrable_regimeRate (sw := pausedPath (θ (.swHostCells h)))
      (lamSw := PathSample.hostSwRate (extractHyper θ) h) hsw_m hlam_nn
      (phaseRate := hpRate₁ Ph v h θ)
      m hcont.1 (fun u => (hid u).2.1) (hpRate₁_le_bound v h θ m) s t
    have hi2 := intervalIntegrable_regimeRate (sw := pausedPath (θ (.swHostCells h)))
      (lamSw := PathSample.hostSwRate (extractHyper θ) h) hsw_m hlam_nn
      (phaseRate := hpRate₂ Ph v h θ)
      m hcont.2 (fun u => (hid u).2.2.1) (hpRate₂_le_bound v h θ m) s t
    rw [← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hst ((hi1.const_mul _).add (hi2.const_mul _))
      ((intervalIntegrable_regimeRate (sw := pausedPath (θ (.swHostCells h)))
        (lamSw := PathSample.hostSwRate (extractHyper θ) h) hsw_m hlam_nn
        (phaseRate := fun _ _ => (1 : ℝ)) m
        continuous_const (fun _ => zero_le_one) (M := 1) (fun _ => le_rfl) s t).const_mul _)
      fun u _ => ?_
    change _ ≤ V_cap θ m * if regimeIdx (pausedPath (θ (.swHostCells h)))
      (PathSample.hostSwRate (extractHyper θ) h) u = m then (1 : ℝ) else 0
    by_cases hm : regimeIdx (pausedPath (θ (.swHostCells h)))
        (PathSample.hostSwRate (extractHyper θ) h) u = m
    · simp only [hm, ↓reduceIte, mul_one]
      have hv1 := (hid u).2.2.2.2.2
      have hbl := hostBlockLoad0_le_exp θ' h m u
      have hos : hyperFreeze Ph v θ (.xiHostOs h) ≤ z_os := by
        rw [hyperFreeze_pos hPh_os]; exact hv_os
      have hp0 : hyperFreeze Ph v θ (.hostRegimeParam h 0 m) = θ (.hostRegimeParam h 0 m) :=
        hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
      have hp4 : hyperFreeze Ph v θ (.hostRegimeParam h 4 m) = θ (.hostRegimeParam h 4 m) :=
        hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
      have hp5 : hyperFreeze Ph v θ (.hostRegimeParam h 5 m) = θ (.hostRegimeParam h 5 m) :=
        hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
      have hbl' : PathSample.hostBlockLoad (extractHyper θ') h m u 0
          ≤ (1 / 4) * Real.exp (-6 + (3 / 2) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)) := by
        refine hbl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        dsimp only [θ']; rw [hp0]; linarith
      have hm1_le : hpMean₁ Ph v h θ m ≤ (1 / 500) * Real.exp ((3 / 5) * z_os
          + (2 / 5) * θ (.hostRegimeParam h 4 m)) := by
        unfold hpMean₁ PathSample.hostPauseMean₁ PathSample.logNorm PathSample.xiOs
          extractHyper extractHyperCoord; simp only [id_eq]; rw [hp4]
        calc Real.exp (Real.log (2 / 1000) + (3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
              + (2 / 5) * θ (.hostRegimeParam h 4 m))
            = (1 / 500) * Real.exp ((3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
                + (2 / 5) * θ (.hostRegimeParam h 4 m)) := by
              rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num)]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      have hm2_le : hpMean₂ Ph v h θ m ≤ (3 / 250) * Real.exp ((3 / 5) * z_os
          + (2 / 5) * θ (.hostRegimeParam h 5 m)) := by
        unfold hpMean₂ PathSample.hostPauseMean₂ PathSample.logNorm PathSample.xiOs
          extractHyper extractHyperCoord; simp only [id_eq]; rw [hp5]
        calc Real.exp (Real.log (12 / 1000) + (3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
              + (2 / 5) * θ (.hostRegimeParam h 5 m))
            = (3 / 250) * Real.exp ((3 / 5) * hyperFreeze Ph v θ (.xiHostOs h)
                + (2 / 5) * θ (.hostRegimeParam h 5 m)) := by
              rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num)]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      have hbl_nn : 0 ≤ PathSample.hostBlockLoad (extractHyper θ') h m u 0 := by
        unfold PathSample.hostBlockLoad; exact mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le
      calc 2 * hpMean₁ Ph v h θ m ^ 2 * hpRate₁ Ph v h θ m u
            + 2 * hpMean₂ Ph v h θ m ^ 2 * hpRate₂ Ph v h θ m u
          ≤ 2 * (hpMean₁ Ph v h θ m + hpMean₂ Ph v h θ m)
              * PathSample.hostBlockLoad (extractHyper θ') h m u 0 := hv1
        _ ≤ 2 * ((1 / 500) * Real.exp ((3 / 5) * z_os + (2 / 5) * θ (.hostRegimeParam h 4 m))
              + (3 / 250) * Real.exp ((3 / 5) * z_os + (2 / 5) * θ (.hostRegimeParam h 5 m)))
            * ((1 / 4) * Real.exp (-6 + (3 / 2) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m))) :=
            mul_le_mul (by linarith) hbl' hbl_nn (by positivity)
        _ = V_cap θ m := by
            dsimp only [V_cap]
            have he1 : Real.exp ((3 / 5) * z_os + (2 / 5) * θ (.hostRegimeParam h 4 m))
                * Real.exp (-6 + (3 / 2) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m))
                = Real.exp (-6 + (21 / 10) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)
                    + (2 / 5) * θ (.hostRegimeParam h 4 m)) := by rw [← Real.exp_add]; congr 1; ring
            have he2 : Real.exp ((3 / 5) * z_os + (2 / 5) * θ (.hostRegimeParam h 5 m))
                * Real.exp (-6 + (3 / 2) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m))
                = Real.exp (-6 + (21 / 10) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)
                    + (2 / 5) * θ (.hostRegimeParam h 5 m)) := by rw [← Real.exp_add]; congr 1; ring
            linear_combination (1 / 1000 : ℝ) * he1 + (3 / 500 : ℝ) * he2
    · simp [hm]
  · have hV_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (V_cap θ m) ∂hyperMeasure
        ≤ ENNReal.ofReal (2 * hostPausedCvarAt z_os) := fun m => by
      have hterm : ∀ (idx : Fin 18) (c₀ : ℝ), idx ≠ 0 → 0 ≤ c₀ →
          ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-6 + (21 / 10) * z_os
              + (2 / 5) * θ (.hostRegimeParam h 0 m)
              + (2 / 5) * θ (.hostRegimeParam h idx m))) ∂hyperMeasure
            ≤ ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-6 + (21 / 10) * z_os + 4 / 25)) :=
        fun idx c₀ hne hc₀ => by
          have hind : IndepFun (fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m))
              (fun θ : HyperSpace H R => θ (.hostRegimeParam h idx m)) hyperMeasure :=
            indepFun_hyper_of_disjoint (S := {.hostRegimeParam h 0 m})
              (T := {.hostRegimeParam h idx m})
              (Set.disjoint_singleton.mpr fun h' => by cases h'; exact hne rfl)
              (f' := fun u => u ⟨.hostRegimeParam h 0 m, rfl⟩)
              (g' := fun w => w ⟨.hostRegimeParam h idx m, rfl⟩)
              (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
          have hfact : ∀ θ : HyperSpace H R, ENNReal.ofReal ((1 / 4) * c₀
              * Real.exp (-6 + (21 / 10) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)
                + (2 / 5) * θ (.hostRegimeParam h idx m)))
              = ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-6 + (21 / 10) * z_os))
                * (ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostRegimeParam h 0 m)))
                  * ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostRegimeParam h idx m)))) :=
                    fun θ => by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [mul_assoc (1 / 4 * c₀), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
          simp_rw [hfact]
          have hm0 : Measurable fun θ : HyperSpace H R =>
              ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostRegimeParam h 0 m))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_pi_apply _)))
          have hmi : Measurable fun θ : HyperSpace H R =>
              ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostRegimeParam h idx m))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_pi_apply _)))
          have hind_e : IndepFun
              (fun θ : HyperSpace H R =>
                ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostRegimeParam h 0 m))))
              (fun θ : HyperSpace H R =>
                ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostRegimeParam h idx m))))
              hyperMeasure :=
            hind.comp (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul measurable_id)))
            (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul measurable_id)))
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_mul_of_indepFun hm0 hmi hind_e,
            lintegral_exp_of_hasLaw_gaussian
              (hasLaw_hyperCoord_fp (.hostRegimeParam h 0 m)) (2 / 5),
            lintegral_exp_of_hasLaw_gaussian
              (hasLaw_hyperCoord_fp (.hostRegimeParam h idx m)) (2 / 5),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
          refine le_of_eq (congrArg ENNReal.ofReal ?_)
          rw [mul_assoc (1 / 4 * c₀), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      have hsplit : ∀ θ, ENNReal.ofReal (V_cap θ m)
          = ENNReal.ofReal 2 * (ENNReal.ofReal ((1 / 4) * (1 / 500) * Real.exp (-6
              + (21 / 10) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)
              + (2 / 5) * θ (.hostRegimeParam h 4 m)))
            + ENNReal.ofReal ((1 / 4) * (3 / 250) * Real.exp (-6
              + (21 / 10) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)
              + (2 / 5) * θ (.hostRegimeParam h 5 m)))) := fun θ => by
        dsimp only [V_cap]
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity)]
      simp_rw [hsplit]
      have hm4 : Measurable fun θ : HyperSpace H R => ENNReal.ofReal ((1 / 4) * (1 / 500)
          * Real.exp (-6 + (21 / 10) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)
            + (2 / 5) * θ (.hostRegimeParam h 4 m))) := by
        have h0 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m) :=
          measurable_pi_apply _
        have h4 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 4 m) :=
          measurable_pi_apply _
        fun_prop
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm4]
      calc ENNReal.ofReal 2 * (∫⁻ θ, _ ∂hyperMeasure + ∫⁻ θ, _ ∂hyperMeasure)
          ≤ ENNReal.ofReal 2 * (ENNReal.ofReal ((1 / 4) * (1 / 500)
                * Real.exp (-6 + (21 / 10) * z_os + 4 / 25))
              + ENNReal.ofReal ((1 / 4) * (3 / 250)
                * Real.exp (-6 + (21 / 10) * z_os + 4 / 25))) := by
            gcongr
            · exact hterm 4 (1 / 500) (by decide) (by norm_num)
            · exact hterm 5 (3 / 250) (by decide) (by norm_num)
        _ = ENNReal.ofReal (2 * hostPausedCvarAt z_os) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; unfold hostPausedCvarAt; ring
    exact hyperMeasure_regime_weighted_sum_le (Ssw := Ssw)
      (sw' := fun u => pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
      (lamSw' := fun u =>
        PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩))
      (fun _ => rfl) (fun _ => rfl)
      (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
      (fun _ u => pausedPath_rightContinuous _ u) (fun _ => pausedPath_monotone _)
      (Real.continuous_exp.measurable.comp
        (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))
      (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun _ _ => by dsimp only [V_cap]; positivity)
      (mul_nonneg (by norm_num) (hostPausedCvarAt_pos z_os).le)
      (fun m => by
        have h0 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m) :=
          measurable_pi_apply _
        have h4 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 4 m) :=
          measurable_pi_apply _
        have h5 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 5 m) :=
          measurable_pi_apply _
        dsimp only [V_cap]; fun_prop)
      (fun m => indepFun_hyper_of_disjoint
        (S := {.hostRegimeParam h 0 m, .hostRegimeParam h 4 m, .hostRegimeParam h 5 m}) (T := Ssw)
        (Set.disjoint_left.mpr fun c hc1 hc2 => by
          simp only [Ssw, Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
          rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with h' | h' <;> cases h')
        (f' := fun u => ENNReal.ofReal (2 * ((1 / 4) * (1 / 500) * Real.exp (-6 + (21 / 10) * z_os
            + (2 / 5) * u ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
            + (2 / 5) * u ⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩)
          + (1 / 4) * (3 / 250) * Real.exp (-6 + (21 / 10) * z_os
            + (2 / 5) * u ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
            + (2 / 5) * u ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩))))
        (g' := fun w => w) (fun _ => rfl) (fun _ => rfl)
        (by
          have h0 : Measurable fun u : (c : ({.hostRegimeParam h 0 m, .hostRegimeParam h 4 m,
              .hostRegimeParam h 5 m} : Set (HyperCoord H R))) → c.1.Val =>
              (u ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩ : ℝ) := measurable_pi_apply _
          have h4 : Measurable fun u : (c : ({.hostRegimeParam h 0 m, .hostRegimeParam h 4 m,
              .hostRegimeParam h 5 m} : Set (HyperCoord H R))) → c.1.Val =>
              (u ⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩ : ℝ) := measurable_pi_apply _
          have h5 : Measurable fun u : (c : ({.hostRegimeParam h 0 m, .hostRegimeParam h 4 m,
              .hostRegimeParam h 5 m} : Set (HyperCoord H R))) → c.1.Val =>
              (u ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩ : ℝ) := measurable_pi_apply _
          fun_prop)
        measurable_id)
      hV_int hst

/-- Helper: 3-Gaussian host regime bad-event probability (`g₀, g₄, g₅ > z_rh`) on `[s, t]`. -/
private theorem hostPaused_regBad3_prob_le (h : H) (z_rh : ℝ) {s t : Time} (hst : s ≤ t) :
    unifiedMeasure {p : UnifiedSpace H R |
        ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h s)
          (PathSample.hostRegime (extractHyper p.1) h t),
          z_rh < p.1 (.hostRegimeParam h 0 m)
            ∨ z_rh < p.1 (.hostRegimeParam h 4 m)
            ∨ z_rh < p.1 (.hostRegimeParam h 5 m)}
      ≤ ENNReal.ofReal (3 * komatsuTail z_rh * (1 + fpHostSwRateMean * (t - s))) := by
  let P : ℤ → HyperSpace H R → Prop := fun m θ =>
    z_rh < θ (.hostRegimeParam h 0 m) ∨ z_rh < θ (.hostRegimeParam h 4 m)
      ∨ z_rh < θ (.hostRegimeParam h 5 m)
  refine unified_hostRegime_exists_bad_prob_le h P
    (mul_nonneg (by norm_num) (komatsuTail_nonneg z_rh))
    (fun m => (measurableSet_lt (measurable_const (a := z_rh))
        (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m))).union
      ((measurableSet_lt (measurable_const (a := z_rh))
        (measurable_pi_apply (HyperCoord.hostRegimeParam h 4 m))).union
      (measurableSet_lt (measurable_const (a := z_rh))
        (measurable_pi_apply (HyperCoord.hostRegimeParam h 5 m)))))
    (fun m s' L' => indepFun_hyper_of_disjoint
      (S := {.swHostCells h, .swHostRateG h})
      (T := {.hostRegimeParam h 0 m, .hostRegimeParam h 4 m, .hostRegimeParam h 5 m})
      (Set.disjoint_left.mpr fun c hc1 hc2 => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
        rcases hc1 with rfl | rfl <;> rcases hc2 with h' | h' | h' <;> cases h')
      (f' := fun u => (regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) s',
        regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) (s' + L')))
      (g' := fun w => Set.indicator {w' | z_rh < w' ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
          ∨ z_rh < w' ⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩
          ∨ z_rh < w' ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩} 1 w)
      (fun _ => rfl) (fun θ => by
        let T₃ : Set (HyperCoord H R) :=
          {.hostRegimeParam h 0 m, .hostRegimeParam h 4 m, .hostRegimeParam h 5 m}
        by_cases hP : P m θ
        · rw [Set.indicator_of_mem (show θ ∈ {θ' | P m θ'} from hP)]
          exact (Set.indicator_of_mem
            (show (fun k : T₃ => θ k.1) ∈ {w' : (k : T₃) → k.1.Val |
              z_rh < w' ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
                ∨ z_rh < w' ⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩
                ∨ z_rh < w' ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩} from hP) 1).symm
        · rw [Set.indicator_of_notMem (show θ ∉ {θ' | P m θ'} from hP)]
          exact (Set.indicator_of_notMem
            (show (fun k : T₃ => θ k.1) ∉ {w' : (k : T₃) → k.1.Val |
              z_rh < w' ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
                ∨ z_rh < w' ⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩
                ∨ z_rh < w' ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩} from hP) 1).symm)
      (Measurable.prodMk
        ((measurable_regimeIdx_uncurry
          (sw := fun u : (c : ({HyperCoord.swHostCells h, HyperCoord.swHostRateG h} :
              Set (HyperCoord H R))) → c.1.Val => pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (lamSw := fun u => PathSample.logNorm (Real.log (1 / 300)) 1
              (u ⟨.swHostRateG h, Or.inr rfl⟩))
          (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
          (fun _ u => pausedPath_rightContinuous _ u)
          (Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))).comp
          (measurable_id.prodMk (measurable_const (a := s'))))
        ((measurable_regimeIdx_uncurry
          (sw := fun u : (c : ({HyperCoord.swHostCells h, HyperCoord.swHostRateG h} :
              Set (HyperCoord H R))) → c.1.Val => pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (lamSw := fun u => PathSample.logNorm (Real.log (1 / 300)) 1
              (u ⟨.swHostRateG h, Or.inr rfl⟩))
          (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
          (fun _ u => pausedPath_rightContinuous _ u)
          (Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))).comp
          (measurable_id.prodMk (measurable_const (a := s' + L')))))
      (by
        let T₃ : Set (HyperCoord H R) :=
          {.hostRegimeParam h 0 m, .hostRegimeParam h 4 m, .hostRegimeParam h 5 m}
        exact measurable_const.indicator
          ((measurableSet_lt (measurable_const (a := z_rh))
              (measurable_pi_apply (⟨.hostRegimeParam h 0 m, Or.inl rfl⟩ : T₃))).union
            ((measurableSet_lt (measurable_const (a := z_rh))
              (measurable_pi_apply (⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩ : T₃))).union
            (measurableSet_lt (measurable_const (a := z_rh))
              (measurable_pi_apply (⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩ : T₃)))))))
    (fun m θ₁ θ₂ hEq => by
      dsimp only [P]
      rw [hEq (.hostRegimeParam h 0 m) (by simp [isClockDevHyperCoord]),
        hEq (.hostRegimeParam h 4 m) (by simp [isClockDevHyperCoord]),
        hEq (.hostRegimeParam h 5 m) (by simp [isClockDevHyperCoord])])
    (fun m => by
      have htail : ∀ idx : Fin 18,
          hyperMeasure {θ : HyperSpace H R | z_rh < θ (.hostRegimeParam h idx m)}
            ≤ ENNReal.ofReal (komatsuTail z_rh) := fun idx => by
        have hlaw := hasLaw_hyperCoord_fp (H := H) (R := R) (.hostRegimeParam h idx m)
        have hpre : {θ : HyperSpace H R | z_rh < θ (.hostRegimeParam h idx m)}
            = (fun θ : HyperSpace H R => θ (.hostRegimeParam h idx m)) ⁻¹' Set.Ioi z_rh := rfl
        rw [hpre, ← Measure.map_apply (measurable_pi_apply _) measurableSet_Ioi, hlaw.map_eq]
        exact gaussianReal_Ioi_le_komatsuTail z_rh
      have hcov : {θ : HyperSpace H R | P m θ}
          = {θ | z_rh < θ (.hostRegimeParam h 0 m)}
            ∪ ({θ | z_rh < θ (.hostRegimeParam h 4 m)}
              ∪ {θ | z_rh < θ (.hostRegimeParam h 5 m)}) := by ext θ; simp [P]
      rw [hcov]
      calc hyperMeasure _
          ≤ hyperMeasure {θ | z_rh < θ (.hostRegimeParam h 0 m)}
            + (hyperMeasure {θ | z_rh < θ (.hostRegimeParam h 4 m)}
              + hyperMeasure {θ | z_rh < θ (.hostRegimeParam h 5 m)}) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
        _ ≤ ENNReal.ofReal (komatsuTail z_rh)
            + (ENNReal.ofReal (komatsuTail z_rh) + ENNReal.ofReal (komatsuTail z_rh)) :=
            add_le_add (htail 0) (add_le_add (htail 4) (htail 5))
        _ = ENNReal.ofReal (3 * komatsuTail z_rh) := by
            rw [← ENNReal.ofReal_add (komatsuTail_nonneg _) (komatsuTail_nonneg _),
              ← ENNReal.ofReal_add (komatsuTail_nonneg _) (by linarith [komatsuTail_nonneg z_rh])]
            congr 1; ring)
    hst

/-- Helper: 2-Gaussian host regime rate bad-event probability on `[s, t]`. -/
private theorem hostPaused_regBadRate2_prob_le (h : H) (z_rh : ℝ) {s t : Time} (hst : s ≤ t) :
    unifiedMeasure {p : UnifiedSpace H R |
        ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h s)
          (PathSample.hostRegime (extractHyper p.1) h t),
          Real.sqrt (8 / 25) * z_rh
            < (2 / 5) * p.1 (.hostRegimeParam h 0 m) + (-(2 / 5)) * p.1 (.hostRegimeParam h 4 m)
          ∨ Real.sqrt (8 / 25) * z_rh
            < (2 / 5) * p.1 (.hostRegimeParam h 0 m) + (-(2 / 5)) * p.1 (.hostRegimeParam h 5 m)}
      ≤ ENNReal.ofReal (2 * komatsuTail z_rh * (1 + fpHostSwRateMean * (t - s))) := by
  let P : ℤ → HyperSpace H R → Prop := fun m θ =>
    Real.sqrt (8 / 25) * z_rh
      < (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 4 m)
    ∨ Real.sqrt (8 / 25) * z_rh
      < (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 5 m)
  refine unified_hostRegime_exists_bad_prob_le h P
    (mul_nonneg (by norm_num) (komatsuTail_nonneg z_rh))
    (fun m => (measurableSet_lt (measurable_const (a := Real.sqrt (8 / 25) * z_rh))
        ((measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 4 m))))).union
      (measurableSet_lt (measurable_const (a := Real.sqrt (8 / 25) * z_rh))
        ((measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m))).add
          (measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 5 m))))))
    (fun m s' L' => indepFun_hyper_of_disjoint
      (S := {.swHostCells h, .swHostRateG h})
      (T := {.hostRegimeParam h 0 m, .hostRegimeParam h 4 m, .hostRegimeParam h 5 m})
      (Set.disjoint_left.mpr fun c hc1 hc2 => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
        rcases hc1 with rfl | rfl <;> rcases hc2 with h' | h' | h' <;> cases h')
      (f' := fun u => (regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) s',
        regimeIdx (pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩)) (s' + L')))
      (g' := fun w => Set.indicator {w' | Real.sqrt (8 / 25) * z_rh
            < (2 / 5) * w' ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
              + (-(2 / 5)) * w' ⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩
          ∨ Real.sqrt (8 / 25) * z_rh
            < (2 / 5) * w' ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
              + (-(2 / 5)) * w' ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩} 1 w)
      (fun _ => rfl) (fun θ => by
        let T₃ : Set (HyperCoord H R) :=
          {.hostRegimeParam h 0 m, .hostRegimeParam h 4 m, .hostRegimeParam h 5 m}
        by_cases hP : P m θ
        · rw [Set.indicator_of_mem (show θ ∈ {θ' | P m θ'} from hP)]
          exact (Set.indicator_of_mem
            (show (fun k : T₃ => θ k.1) ∈ {w' : (k : T₃) → k.1.Val |
              Real.sqrt (8 / 25) * z_rh
                  < (2 / 5) * w' ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
                    + (-(2 / 5)) * w' ⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩
                ∨ Real.sqrt (8 / 25) * z_rh
                  < (2 / 5) * w' ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
                    + (-(2 / 5))
                      * w' ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩} from hP) 1).symm
        · rw [Set.indicator_of_notMem (show θ ∉ {θ' | P m θ'} from hP)]
          exact (Set.indicator_of_notMem
            (show (fun k : T₃ => θ k.1) ∉ {w' : (k : T₃) → k.1.Val |
              Real.sqrt (8 / 25) * z_rh
                  < (2 / 5) * w' ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
                    + (-(2 / 5)) * w' ⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩
                ∨ Real.sqrt (8 / 25) * z_rh
                  < (2 / 5) * w' ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
                    + (-(2 / 5))
                      * w' ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩} from hP) 1).symm)
      (Measurable.prodMk
        ((measurable_regimeIdx_uncurry
          (sw := fun u : (c : ({HyperCoord.swHostCells h, HyperCoord.swHostRateG h} :
              Set (HyperCoord H R))) → c.1.Val => pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (lamSw := fun u => PathSample.logNorm (Real.log (1 / 300)) 1
              (u ⟨.swHostRateG h, Or.inr rfl⟩))
          (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
          (fun _ u => pausedPath_rightContinuous _ u)
          (Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))).comp
          (measurable_id.prodMk (measurable_const (a := s'))))
        ((measurable_regimeIdx_uncurry
          (sw := fun u : (c : ({HyperCoord.swHostCells h, HyperCoord.swHostRateG h} :
              Set (HyperCoord H R))) → c.1.Val => pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
          (lamSw := fun u => PathSample.logNorm (Real.log (1 / 300)) 1
              (u ⟨.swHostRateG h, Or.inr rfl⟩))
          (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
          (fun _ u => pausedPath_rightContinuous _ u)
          (Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))).comp
          (measurable_id.prodMk (measurable_const (a := s' + L')))))
      (by
        let T₃ : Set (HyperCoord H R) :=
          {.hostRegimeParam h 0 m, .hostRegimeParam h 4 m, .hostRegimeParam h 5 m}
        let c0 : T₃ := ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
        let c4 : T₃ := ⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩
        let c5 : T₃ := ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩
        exact measurable_const.indicator
          ((measurableSet_lt (measurable_const (a := Real.sqrt (8 / 25) * z_rh))
              ((measurable_const.mul (measurable_pi_apply c0)).add
                (measurable_const.mul (measurable_pi_apply c4)))).union
            (measurableSet_lt (measurable_const (a := Real.sqrt (8 / 25) * z_rh))
              ((measurable_const.mul (measurable_pi_apply c0)).add
                (measurable_const.mul (measurable_pi_apply c5)))))))
    (fun m θ₁ θ₂ hEq => by
      dsimp only [P]
      rw [hEq (.hostRegimeParam h 0 m) (by simp [isClockDevHyperCoord]),
        hEq (.hostRegimeParam h 4 m) (by simp [isClockDevHyperCoord]),
        hEq (.hostRegimeParam h 5 m) (by simp [isClockDevHyperCoord])])
    (fun m => by
      have hpair : ∀ idx : Fin 18, idx ≠ 0 →
          hyperMeasure {θ : HyperSpace H R | Real.sqrt (8 / 25) * z_rh
              < (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h idx m)}
            ≤ ENNReal.ofReal (komatsuTail z_rh) := fun idx hne => by
        have hind : IndepFun (fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m))
            (fun θ : HyperSpace H R => θ (.hostRegimeParam h idx m)) hyperMeasure :=
          indepFun_hyper_of_disjoint (S := {.hostRegimeParam h 0 m})
            (T := {.hostRegimeParam h idx m})
            (Set.disjoint_singleton.mpr fun h' => by cases h'; exact hne rfl)
            (f' := fun u => u ⟨.hostRegimeParam h 0 m, rfl⟩)
            (g' := fun w => w ⟨.hostRegimeParam h idx m, rfl⟩)
            (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
        have hlin := fp_hasLaw_gaussian_linear
          (hasLaw_hyperCoord_fp (.hostRegimeParam h 0 m))
          (hasLaw_hyperCoord_fp (.hostRegimeParam h idx m)) hind (2 / 5) (-(2 / 5))
        set s8 : ℝ := Real.sqrt (8 / 25)
        have hs8 : 0 < s8 := Real.sqrt_pos.mpr (by norm_num)
        have hv_eq : NNReal.mk ((2 / 5 : ℝ) ^ 2) (sq_nonneg _) * 1
            + NNReal.mk ((-(2 / 5 : ℝ)) ^ 2) (sq_nonneg _) * 1
            = NNReal.mk (8 / 25 : ℝ) (by norm_num) := by ext; push_cast; norm_num
        rw [hv_eq] at hlin
        have hsc : HasLaw (fun θ : HyperSpace H R =>
            ((2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h idx m)) / s8)
            (gaussianReal 0 1) hyperMeasure := by
          refine ⟨hlin.aemeasurable.div_const s8, ?_⟩
          have hmap := gaussianReal_map_const_mul (μ := (0 : ℝ))
            (v := NNReal.mk (8 / 25 : ℝ) (by norm_num)) s8⁻¹
          rw [mul_zero] at hmap
          have h1 : (fun θ : HyperSpace H R =>
              ((2 / 5) * θ (.hostRegimeParam h 0 m)
                + (-(2 / 5)) * θ (.hostRegimeParam h idx m)) / s8)
              = (fun x => s8⁻¹ * x) ∘ (fun θ => (2 / 5) * θ (.hostRegimeParam h 0 m)
                + (-(2 / 5)) * θ (.hostRegimeParam h idx m)) := by
            funext θ; simp only [Function.comp_apply, div_eq_mul_inv]; ring
          rw [h1, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul s8⁻¹).aemeasurable
            hlin.aemeasurable, hlin.map_eq, hmap]
          congr 1; ext; push_cast
          rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hpre : {θ : HyperSpace H R | s8 * z_rh
              < (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h idx m)}
            = (fun θ => ((2 / 5) * θ (.hostRegimeParam h 0 m)
                + (-(2 / 5)) * θ (.hostRegimeParam h idx m)) / s8) ⁻¹' Set.Ioi z_rh := by
          ext θ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, lt_div_iff₀ hs8]
          rw [mul_comm]
        have hm_sc : Measurable fun θ : HyperSpace H R =>
            ((2 / 5) * θ (.hostRegimeParam h 0 m)
              + (-(2 / 5)) * θ (.hostRegimeParam h idx m)) / s8 := by
          have h0 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m) :=
            measurable_pi_apply _
          have hi : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h idx m) :=
            measurable_pi_apply _
          fun_prop
        rw [hpre, ← Measure.map_apply hm_sc measurableSet_Ioi, hsc.map_eq]
        exact gaussianReal_Ioi_le_komatsuTail z_rh
      have hcov : {θ : HyperSpace H R | P m θ}
          = {θ | Real.sqrt (8 / 25) * z_rh
              < (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 4 m)}
            ∪ {θ | Real.sqrt (8 / 25) * z_rh
              < (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 5 m)} :=
        by ext θ; simp [P]
      rw [hcov]
      calc hyperMeasure _
          ≤ ENNReal.ofReal (komatsuTail z_rh) + ENNReal.ofReal (komatsuTail z_rh) :=
            (measure_union_le _ _).trans (add_le_add (hpair 4 (by decide)) (hpair 5 (by decide)))
        _ = ENNReal.ofReal (2 * komatsuTail z_rh) := by
            rw [← ENNReal.ofReal_add (komatsuTail_nonneg _) (komatsuTail_nonneg _)]; congr 1; ring)
    hst

/-- **Fixed-`ξ_os ≤ z_os` `hostPaused` increment and jump-rate bounds** on `[s, t]`. -/
theorem unified_hostPaused_inc_and_jump_det_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h t
          - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h s)
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (hostPausedLoadAt z_os * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h s
          < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h t}
      ≤ ENNReal.ofReal (hostPausedRateAt z_os * (t - s))) := by
  let Ssw : Set (HyperCoord H R) := {.swHostCells h, .swHostRateG h}
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * Real.exp (-6 + (3 / 2) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m))
  let R_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * (500 * Real.exp (-6 + (9 / 10) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)
          + (-(2 / 5)) * θ (.hostRegimeParam h 4 m))
      + (250 / 3) * Real.exp (-6 + (9 / 10) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)
          + (-(2 / 5)) * θ (.hostRegimeParam h 5 m)))
  simp_rw [hp_freeze_eq_switchedCox hPh v h]
  have hL_int : ∀ m, ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal (hostPausedLoadAt z_os) := fun m => by
    have hfact : ∀ θ : HyperSpace H R, ENNReal.ofReal (L_cap θ m)
        = ENNReal.ofReal ((1 / 4) * Real.exp (-6 + (3 / 2) * z_os))
          * ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostRegimeParam h 0 m))) := fun θ => by
      dsimp only [L_cap]; rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [mul_assoc, ← Real.exp_add]
    simp_rw [hfact]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.hostRegimeParam h 0 m)) (2 / 5),
      ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    unfold hostPausedLoadAt; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hR_int : ∀ m, ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (R_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal (hostPausedRateAt z_os) := fun m => by
    have hterm : ∀ (idx : Fin 18) (c₀ : ℝ), idx ≠ 0 → 0 ≤ c₀ →
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (c₀ * Real.exp (-6 + (9 / 10) * z_os
            + (2 / 5) * θ (.hostRegimeParam h 0 m)
            + (-(2 / 5)) * θ (.hostRegimeParam h idx m))) ∂hyperMeasure
          ≤ ENNReal.ofReal (c₀ * Real.exp (-6 + (9 / 10) * z_os + 4 / 25)) :=
      fun idx c₀ hne hc₀ => by
        have hind : IndepFun (fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m))
            (fun θ : HyperSpace H R => θ (.hostRegimeParam h idx m)) hyperMeasure :=
          indepFun_hyper_of_disjoint (S := {.hostRegimeParam h 0 m})
            (T := {.hostRegimeParam h idx m})
            (Set.disjoint_singleton.mpr fun h' => by cases h'; exact hne rfl)
            (f' := fun u => u ⟨.hostRegimeParam h 0 m, rfl⟩)
            (g' := fun w => w ⟨.hostRegimeParam h idx m, rfl⟩)
            (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
        have hfact : ∀ θ : HyperSpace H R, ENNReal.ofReal (c₀ * Real.exp (-6 + (9 / 10) * z_os
            + (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h idx m)))
            = ENNReal.ofReal (c₀ * Real.exp (-6 + (9 / 10) * z_os))
              * (ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostRegimeParam h 0 m)))
                * ENNReal.ofReal (Real.exp ((-(2 / 5)) * θ (.hostRegimeParam h idx m)))) :=
                  fun θ => by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_assoc c₀, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        simp_rw [hfact]
        have hm0 : Measurable fun θ : HyperSpace H R =>
            ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostRegimeParam h 0 m))) :=
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_pi_apply _)))
        have hmi : Measurable fun θ : HyperSpace H R =>
            ENNReal.ofReal (Real.exp ((-(2 / 5)) * θ (.hostRegimeParam h idx m))) :=
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_pi_apply _)))
        have hind_e : IndepFun
            (fun θ : HyperSpace H R =>
              ENNReal.ofReal (Real.exp ((2 / 5) * θ (.hostRegimeParam h 0 m))))
            (fun θ : HyperSpace H R =>
              ENNReal.ofReal (Real.exp ((-(2 / 5)) * θ (.hostRegimeParam h idx m))))
            hyperMeasure :=
          hind.comp (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id)))
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id)))
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_mul_of_indepFun hm0 hmi hind_e,
          lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.hostRegimeParam h 0 m)) (2 / 5),
          lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.hostRegimeParam h idx m))
            (-(2 / 5)),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        rw [mul_assoc c₀, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hsp : ∀ θ, ENNReal.ofReal (R_cap θ m)
        = ENNReal.ofReal (1 / 4)
          * (ENNReal.ofReal (500 * Real.exp (-6 + (9 / 10) * z_os
              + (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 4 m)))
            + ENNReal.ofReal ((250 / 3) * Real.exp (-6 + (9 / 10) * z_os
              + (2 / 5) * θ (.hostRegimeParam h 0 m)
              + (-(2 / 5)) * θ (.hostRegimeParam h 5 m)))) := fun θ => by
      dsimp only [R_cap]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp_rw [hsp]
    have hm4 : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (500 * Real.exp (-6
        + (9 / 10) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)
        + (-(2 / 5)) * θ (.hostRegimeParam h 4 m))) := by
      have h0 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m) :=
        measurable_pi_apply _
      have h4 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 4 m) :=
        measurable_pi_apply _
      fun_prop
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm4]
    calc ENNReal.ofReal (1 / 4) * (∫⁻ θ, _ ∂hyperMeasure + ∫⁻ θ, _ ∂hyperMeasure)
        ≤ ENNReal.ofReal (1 / 4) * (ENNReal.ofReal (500 * Real.exp (-6 + (9 / 10) * z_os + 4 / 25))
            + ENNReal.ofReal ((250 / 3) * Real.exp (-6 + (9 / 10) * z_os + 4 / 25))) := by
          gcongr
          · exact hterm 4 500 (by decide) (by norm_num)
          · exact hterm 5 (250 / 3) (by decide) (by norm_num)
      _ = ENNReal.ofReal (hostPausedRateAt z_os) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; unfold hostPausedRateAt; ring
  exact switchedCox_unified_inc_and_jump_le (Ssw := Ssw)
    (sw' := fun u => pausedPath (u ⟨.swHostCells h, Or.inl rfl⟩))
    (lamSw' := fun u => PathSample.logNorm (Real.log (1 / 300)) 1 (u ⟨.swHostRateG h, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ u => pausedPath_rightContinuous _ u) (fun _ => pausedPath_monotone _)
    (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (M₁ := hpBound Ph v h) (M₂ := hpBound Ph v h)
    (fun θ m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).1)
    (fun θ m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).2)
    (fun θ m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.1)
    (fun θ m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.2.1)
    (hpRate₁_le_bound v h) (hpRate₂_le_bound v h)
    (fun _ _ => (PathSample.logNorm_pos _ _ _).le) (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => (hp_freeze_measurable v h m).1)
    (fun m => (hp_freeze_measurable v h m).2.1)
    (fun m => (hp_freeze_measurable v h m).2.2.1)
    (fun m => (hp_freeze_measurable v h m).2.2.2)
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 0 m))
    (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 1 m))
    (L_cap := L_cap) (R_cap := R_cap)
    (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [R_cap]; positivity)
    (hostPausedLoadAt_pos z_os).le (hostPausedRateAt_pos z_os).le
    (fun θ m u => by
      change hpMean₁ Ph v h θ m * hpRate₁ Ph v h θ m u
          + hpMean₂ Ph v h θ m * hpRate₂ Ph v h θ m u ≤ L_cap θ m
      have hid := hostPaused_rate_identities (hyperFreeze Ph v θ) h m u
      have hload : hpMean₁ Ph v h θ m * hpRate₁ Ph v h θ m u
          + hpMean₂ Ph v h θ m * hpRate₂ Ph v h θ m u
          = PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v θ)) h m u 0 := hid.2.2.2.1
      rw [hload]
      have hbl := hostBlockLoad0_le_exp (hyperFreeze Ph v θ) h m u
      have hos : hyperFreeze Ph v θ (.xiHostOs h) ≤ z_os := by
        rw [hyperFreeze_pos hPh_os]; exact hv_os
      have hp0 : hyperFreeze Ph v θ (.hostRegimeParam h 0 m) = θ (.hostRegimeParam h 0 m) :=
        hyperFreeze_of_not_macro hPh v θ (by simp [isMacroHyperCoord])
      refine hbl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      rw [hp0]; linarith)
    (fun θ m u => hp_rate_sum_le_exp hPh v h hPh_os hv_os θ m u)
    (fun m => by
      have h0 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m) :=
        measurable_pi_apply _
      dsimp only [L_cap]; fun_prop)
    (fun m => by
      have h0 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m) :=
        measurable_pi_apply _
      have h4 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 4 m) :=
        measurable_pi_apply _
      have h5 : Measurable fun θ : HyperSpace H R => θ (.hostRegimeParam h 5 m) :=
        measurable_pi_apply _
      dsimp only [R_cap]; fun_prop)
    (fun m => indepFun_hyper_of_disjoint (S := {.hostRegimeParam h 0 m}) (T := Ssw)
      (Set.disjoint_left.mpr fun c hc1 hc2 => by
        simp only [Ssw, Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
        rcases hc1 with rfl; rcases hc2 with h' | h' <;> cases h')
      (f' := fun u => ENNReal.ofReal ((1 / 4) * Real.exp (-6 + (3 / 2) * z_os
        + (2 / 5) * u ⟨.hostRegimeParam h 0 m, rfl⟩)))
      (g' := fun w => w) (fun _ => rfl) (fun _ => rfl)
      (by have h0 : Measurable fun u : (c : ({.hostRegimeParam h 0 m} : Set (HyperCoord H R))) →
              c.1.Val => (u ⟨.hostRegimeParam h 0 m, rfl⟩ : ℝ) := measurable_pi_apply _
          fun_prop)
      measurable_id)
    (fun m => indepFun_hyper_of_disjoint
      (S := {.hostRegimeParam h 0 m, .hostRegimeParam h 4 m, .hostRegimeParam h 5 m}) (T := Ssw)
      (Set.disjoint_left.mpr fun c hc1 hc2 => by
        simp only [Ssw, Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
        rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with h' | h' <;> cases h')
      (f' := fun u => ENNReal.ofReal ((1 / 4) * (500 * Real.exp (-6 + (9 / 10) * z_os
          + (2 / 5) * u ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
          + (-(2 / 5)) * u ⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩)
        + (250 / 3) * Real.exp (-6 + (9 / 10) * z_os
          + (2 / 5) * u ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩
          + (-(2 / 5)) * u ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩))))
      (g' := fun w => w) (fun _ => rfl) (fun _ => rfl)
      (by
        have h0 : Measurable fun u : (c : ({.hostRegimeParam h 0 m, .hostRegimeParam h 4 m,
            .hostRegimeParam h 5 m} : Set (HyperCoord H R))) → c.1.Val =>
            (u ⟨.hostRegimeParam h 0 m, Or.inl rfl⟩ : ℝ) := measurable_pi_apply _
        have h4 : Measurable fun u : (c : ({.hostRegimeParam h 0 m, .hostRegimeParam h 4 m,
            .hostRegimeParam h 5 m} : Set (HyperCoord H R))) → c.1.Val =>
            (u ⟨.hostRegimeParam h 4 m, Or.inr (Or.inl rfl)⟩ : ℝ) := measurable_pi_apply _
        have h5 : Measurable fun u : (c : ({.hostRegimeParam h 0 m, .hostRegimeParam h 4 m,
            .hostRegimeParam h 5 m} : Set (HyperCoord H R))) → c.1.Val =>
            (u ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr rfl)⟩ : ℝ) := measurable_pi_apply _
        fun_prop)
      measurable_id)
    hL_int hR_int hst

/-- **Fixed-`ξ_os ≤ z_os` `hostPaused` increment and jump-rate bounds** for clock/dev-only
random times `t₀ ≤ t₁` with `t₁ - t₀ ≤ L`. -/
theorem unified_hostPaused_inc_and_jump_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    {t₀ t₁ : UnifiedSpace H R → Time} {L : ℝ} (hL : 0 ≤ L)
    (ht_span : ∀ p, t₁ p - t₀ p ≤ L) (ht₀_m : Measurable t₀)
    (ht₀_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₁ p)
          - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₀ p))
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (hostPausedLoadAt z_os * L))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₀ p)
          < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₁ p)}
      ≤ ENNReal.ofReal (hostPausedRateAt z_os * L)) := by
  classical
  constructor
  · refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans
      (lintegral_unified_split_frozen_le isClockDevHyperCoord isClockDevDynCoord
        (τ := t₀) (F := fun p s => ENNReal.ofReal
          (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (s + L)
            - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h s))
        ht₀_cd (fun p₁ p₂ s hH hD => by rw [hostPaused_freeze_clockDev_comp v h hH hD])
        (fun s => by
          have hb := (unified_hostPaused_inc_and_jump_det_at_xiOs_le hPh v h hPh_os hv_os
            (by linarith : s ≤ s + L)).1
          rwa [add_sub_cancel_left] at hb))
    have hmono := hp_mono (unifiedFreezeHyper Ph v p) h (show t₁ p ≤ t₀ p + L by
      linarith [ht_span p])
    change PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₁ p)
      ≤ PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₀ p + L)
      at hmono
    linarith
  · have hbound : ∀ n : ℕ, unifiedMeasure {p : UnifiedSpace H R |
        PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₀ p)
          < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₁ p)}
        ≤ ENNReal.ofReal (hostPausedRateAt z_os * (L + 1 / ((n : ℝ) + 1))) := fun n => by
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let m : UnifiedSpace H R → ℤ := fun p => Int.floor (t₀ p / ε)
      let Q : ℤ → Set (UnifiedSpace H R) := fun k =>
        {p | PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
            ((k : ℝ) * ε)
          < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
            (((k : ℝ) + 1) * ε + L)}
      have hsub : {p : UnifiedSpace H R |
            PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₀ p)
              < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
                (t₁ p)}
          ⊆ {p | p ∈ Q (m p)} := fun p hlt => by
        have hfl1 : (m p : ℝ) * ε ≤ t₀ p := (le_div_iff₀ hε).mp (Int.floor_le (t₀ p / ε))
        have hfl2 : t₀ p < ((m p : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _)
        have h1 := hp_mono (unifiedFreezeHyper Ph v p) h hfl1
        have h2 := hp_mono (unifiedFreezeHyper Ph v p) h
          (show t₁ p ≤ ((m p : ℝ) + 1) * ε + L by linarith [ht_span p])
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)
      refine (measure_mono hsub).trans
        (measure_unified_split_countable_le isClockDevHyperCoord isClockDevDynCoord
          (Int.measurable_floor.comp (ht₀_m.div_const ε))
          (fun p₁ p₂ hH hD => by dsimp only [m]; rw [ht₀_cd p₁ p₂ hH hD])
          (fun k p₁ p₂ hH hD => by
            change (_ < _) ↔ (_ < _)
            rw [hostPaused_freeze_clockDev_comp v h hH hD])
          (fun k => by
            have hb := (unified_hostPaused_inc_and_jump_det_at_xiOs_le hPh v h hPh_os hv_os
              (by linarith : (k : ℝ) * ε ≤ ((k : ℝ) + 1) * ε + L)).2
            have hdiff : ((k : ℝ) + 1) * ε + L - (k : ℝ) * ε = L + ε := by ring
            rwa [hdiff] at hb))
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
        (hostPausedRateAt z_os * (L + 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ENNReal.ofReal (hostPausedRateAt z_os * L))) := by
      have h1 : Tendsto (fun n : ℕ => L + 1 / ((n : ℝ) + 1)) atTop (𝓝 L) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact (ENNReal.continuous_ofReal.tendsto _).comp (h1.const_mul (hostPausedRateAt z_os))
    exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-- **Fixed-`ξ_os ≤ z_os` `hostPaused` no-load dyadic Chebyshev backlog tail** at any clock/dev-only
random time `τ`: `≤ (118 / 9) * hostPausedCvarAt z_os / x`. -/
theorem unified_hostPaused_backlog_noLoad_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → τ p₁ = τ p₂)
    {x : ℝ} (hx : 0 < x) :
    unifiedMeasure {p : UnifiedSpace H R |
        x < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
          (extractDyn p.2) h) (τ p)}
      ≤ ENNReal.ofReal ((118 / 9) * hostPausedCvarAt z_os / x) := by
  classical
  have hdet : ∀ (t : Time) {y : ℝ}, 0 < y →
      unifiedMeasure {p : UnifiedSpace H R |
          y < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) t}
        ≤ ENNReal.ofReal ((118 / 9) * hostPausedCvarAt z_os / y) := fun t y hy => by
    have hms : MeasurableSet {p : UnifiedSpace H R |
        y < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
          (extractDyn p.2) h) t} := by
      simp_rw [hp_freeze_eq_switchedCox hPh v h]
      exact measurableSet_switchedCox_backlog_gt
        (sw := fun θ : HyperSpace H R => pausedPath (θ (.swHostCells h)))
        (lamSw := fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h)
        (fun _ => pausedPath_zero _)
        (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swHostCells h)))
        (fun _ u => pausedPath_rightContinuous _ u) (fun _ => pausedPath_monotone _)
        (measurable_hostSwRate_hyper h)
        (fun _ => (PathSample.logNorm_pos _ _ _).le)
        (fun θ m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).1)
        (fun θ m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).2)
        (fun θ m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.1)
        (fun θ m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.2.1)
        (hpRate₁_le_bound v h) (hpRate₂_le_bound v h)
        (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
        (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
        (fun m => (hp_freeze_measurable v h m).1)
        (fun m => (hp_freeze_measurable v h m).2.1)
        (fun m => (hp_freeze_measurable v h m).2.2.1)
        (fun m => (hp_freeze_measurable v h m).2.2.2)
        (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 0 m : DynCoord H R))
        (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 1 m : DynCoord H R)) hy
    have hcap := fun {a b : Time} (hab : a ≤ b) =>
      hostPaused_ivar_le_cap_and_lintegral hPh v h hPh_os hv_os hab
    have hslice : ∀ θ : HyperSpace H R,
        dynMeasure (Prod.mk θ ⁻¹' {p : UnifiedSpace H R |
            y < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
              (extractDyn p.2) h) t})
          ≤ ENNReal.ofReal ((16 / 9) * hostPausedIvarCap z_os h θ (t - y) t / y ^ 2)
            + ∑' k : ℕ, ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - 2 ^ (k + 1) * y) t
                / (((2 : ℝ) ^ k / 2 + 1) * y) ^ 2) := fun θ => by
      have hpre : Prod.mk θ ⁻¹' {p : UnifiedSpace H R |
            y < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
              (extractDyn p.2) h) t}
          = {ω | y < backlog (switchedCox (pausedPath (θ (.swHostCells h)))
              (PathSample.hostSwRate (extractHyper θ) h)
              (hpRate₁ Ph v h θ) (hpRate₂ Ph v h θ) (hpMean₁ Ph v h θ) (hpMean₂ Ph v h θ)
              (fun m => pausedPath (ω (.hostPauseCells h 0 m)))
              (fun m => pausedPath (ω (.hostPauseCells h 1 m)))) t} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hp_freeze_eq_switchedCox hPh v h (θ, ω)]
      rw [hpre]
      have hdyn := switchedCox_backlog_gt_dyadic_noLoad_le (μΩ := dynMeasure (H := H) (R := R))
        (pausedPath_zero (θ (.swHostCells h))) (pausedPath_monotone _)
        (lamSw := PathSample.hostSwRate (extractHyper θ) h) (PathSample.logNorm_pos _ _ _).le
        (rate₁ := hpRate₁ Ph v h θ) (rate₂ := hpRate₂ Ph v h θ)
        (mean₁ := hpMean₁ Ph v h θ) (mean₂ := hpMean₂ Ph v h θ)
        (M₁ := hpBound Ph v h θ) (M₂ := hpBound Ph v h θ)
        (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).1)
        (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).2)
        (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.1)
        (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.2.1)
        (hpRate₁_le_bound v h θ) (hpRate₂_le_bound v h θ)
        (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
        (cell₁ := fun ω m => ω (.hostPauseCells h 0 m))
        (cell₂ := fun ω m => ω (.hostPauseCells h 1 m))
        (hostPaused_iIndepFun_cells h)
        (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 0 m))
        (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 1 m))
        (fun m u => by
          have hid := hostPaused_rate_identities (hyperFreeze Ph v θ) h m u
          have hl : hpMean₁ Ph v h θ m * hpRate₁ Ph v h θ m u
              + hpMean₂ Ph v h θ m * hpRate₂ Ph v h θ m u
              = PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v θ)) h m u 0 := hid.2.2.2.1
          rw [hl]; exact hostBlockLoad0_le_quarter (hyperFreeze Ph v θ) h m u)
        (t := t) hy
      refine hdyn.trans (add_le_add ?_ (tsum_le_tsum fun k => ?_))
      · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((hcap (sub_le_self t hy.le)).1 θ) (by norm_num))
          (by positivity))
      · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          ((hcap (sub_le_self t (mul_nonneg (pow_nonneg zero_le_two (k + 1)) hy.le))).1 θ)
          (by positivity))
    change (hyperMeasure.prod dynMeasure) _ ≤ _
    rw [Measure.prod_apply hms]
    refine (lintegral_mono hslice).trans ?_
    have hm_first : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal ((16 / 9) * hostPausedIvarCap z_os h θ (t - y) t / y ^ 2) := by
      have h1 : ∀ θ : HyperSpace H R,
          ENNReal.ofReal ((16 / 9) * hostPausedIvarCap z_os h θ (t - y) t / y ^ 2)
          = ENNReal.ofReal ((16 / 9) / y ^ 2)
            * ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - y) t) := fun θ => by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      simp_rw [h1]
      exact measurable_const.mul (measurable_hostPausedIvarCap z_os h (sub_le_self t hy.le))
    have hm_term : ∀ k : ℕ, Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - 2 ^ (k + 1) * y) t
          / (((2 : ℝ) ^ k / 2 + 1) * y) ^ 2) := fun k => by
      have h1 : ∀ θ : HyperSpace H R,
          ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - 2 ^ (k + 1) * y) t
            / (((2 : ℝ) ^ k / 2 + 1) * y) ^ 2)
          = ENNReal.ofReal (1 / (((2 : ℝ) ^ k / 2 + 1) * y) ^ 2)
            * ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - 2 ^ (k + 1) * y) t) := fun θ => by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      simp_rw [h1]
      exact measurable_const.mul (measurable_hostPausedIvarCap z_os h
        (sub_le_self t (mul_nonneg (pow_nonneg zero_le_two (k + 1)) hy.le)))
    rw [lintegral_add_left hm_first, lintegral_tsum fun k => (hm_term k).aemeasurable]
    have hpart1 : ∫⁻ θ : HyperSpace H R,
          ENNReal.ofReal ((16 / 9) * hostPausedIvarCap z_os h θ (t - y) t / y ^ 2)
          ∂hyperMeasure ≤ ENNReal.ofReal ((32 / 9) * hostPausedCvarAt z_os / y) := by
      have h1 : ∀ θ : HyperSpace H R,
          ENNReal.ofReal ((16 / 9) * hostPausedIvarCap z_os h θ (t - y) t / y ^ 2)
          = ENNReal.ofReal ((16 / 9) / y ^ 2)
            * ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - y) t) := fun θ => by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      simp_rw [h1]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc _ ≤ ENNReal.ofReal ((16 / 9) / y ^ 2)
            * ENNReal.ofReal (2 * hostPausedCvarAt z_os * (t - (t - y))) :=
            mul_le_mul' le_rfl ((hcap (by linarith)).2)
        _ = ENNReal.ofReal ((32 / 9) * hostPausedCvarAt z_os / y) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hy.ne']; ring
    have hpart2 : ∑' k : ℕ, ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (hostPausedIvarCap z_os h θ
            (t - 2 ^ (k + 1) * y) t / (((2 : ℝ) ^ k / 2 + 1) * y) ^ 2) ∂hyperMeasure
        ≤ ENNReal.ofReal ((86 / 9) * hostPausedCvarAt z_os / y) := by
      have htk : ∀ k : ℕ, ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (hostPausedIvarCap z_os h θ
            (t - 2 ^ (k + 1) * y) t / (((2 : ℝ) ^ k / 2 + 1) * y) ^ 2) ∂hyperMeasure
          ≤ ENNReal.ofReal (2 * hostPausedCvarAt z_os / y)
            * ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2) := fun k => by
        have h1 : ∀ θ : HyperSpace H R,
            ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - 2 ^ (k + 1) * y) t
              / (((2 : ℝ) ^ k / 2 + 1) * y) ^ 2)
            = ENNReal.ofReal (1 / (((2 : ℝ) ^ k / 2 + 1) * y) ^ 2)
              * ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - 2 ^ (k + 1) * y) t) := fun θ => by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        simp_rw [h1]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hle_t : t - 2 ^ (k + 1) * y ≤ t :=
          sub_le_self t (mul_nonneg (pow_nonneg zero_le_two (k + 1)) hy.le)
        calc _ ≤ ENNReal.ofReal (1 / (((2 : ℝ) ^ k / 2 + 1) * y) ^ 2)
              * ENNReal.ofReal (2 * hostPausedCvarAt z_os * (t - (t - 2 ^ (k + 1) * y))) :=
              mul_le_mul' le_rfl ((hcap hle_t).2)
          _ = ENNReal.ofReal (2 * hostPausedCvarAt z_os / y)
              * ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
                exact div_nonneg (mul_nonneg zero_le_two (hostPausedCvarAt_pos z_os).le) hy.le)]
              congr 1; field_simp [hy.ne']; ring
      calc ∑' k : ℕ, _
          ≤ ENNReal.ofReal (2 * hostPausedCvarAt z_os / y)
              * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2) := by
            rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum htk
        _ ≤ ENNReal.ofReal (2 * hostPausedCvarAt z_os / y) * ENNReal.ofReal (43 / 9) :=
            mul_le_mul' le_rfl tsum_dyadic_chebyshev_le
        _ = ENNReal.ofReal ((86 / 9) * hostPausedCvarAt z_os / y) := by
            rw [← ENNReal.ofReal_mul (div_nonneg
              (mul_nonneg zero_le_two (hostPausedCvarAt_pos z_os).le) hy.le)]
            congr 1; ring
    calc _ ≤ ENNReal.ofReal ((32 / 9) * hostPausedCvarAt z_os / y)
          + ENNReal.ofReal ((86 / 9) * hostPausedCvarAt z_os / y) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal ((118 / 9) * hostPausedCvarAt z_os / y) := by
          rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg (by norm_num)
              (hostPausedCvarAt_pos z_os).le) hy.le)
            (div_nonneg (mul_nonneg (by norm_num) (hostPausedCvarAt_pos z_os).le) hy.le)]
          congr 1; ring
  have hbound : ∀ n : ℕ,
      unifiedMeasure {p : UnifiedSpace H R |
          x < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) (τ p)}
        ≤ ENNReal.ofReal ((118 / 9) * hostPausedCvarAt z_os / (x - x / ((n : ℝ) + 2))) :=
          fun n => by
    set ε : ℝ := x / ((n : ℝ) + 2)
    have hε_pos : 0 < ε := div_pos hx (by positivity)
    have hy_pos : 0 < x - ε := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
    let m : UnifiedSpace H R → ℤ := fun p => Int.floor (τ p / ε)
    let Q : ℤ → Set (UnifiedSpace H R) := fun k =>
      {p | x - ε < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
        (extractDyn p.2) h) (((k : ℝ) + 1) * ε)}
    have hsub : {p : UnifiedSpace H R |
          x < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) (τ p)}
        ⊆ {p | p ∈ Q (m p)} := fun p hgt => by
      have hfl1 : (m p : ℝ) * ε ≤ τ p := (le_div_iff₀ hε_pos).mp (Int.floor_le (τ p / ε))
      have hfl2 : τ p < ((m p : ℝ) + 1) * ε := (div_lt_iff₀ hε_pos).mp (Int.lt_floor_add_one _)
      have hshift := backlog_le_backlog_add_sub
        (hp_mono (unifiedFreezeHyper Ph v p) h)
        (fun u => isBacklog_backlog (hp_tame (unifiedFreezeHyper Ph v p) h)
          (hp_mono (unifiedFreezeHyper Ph v p) h) u) hfl2.le
      rw [unifiedFreezeHyper_eq] at hshift
      dsimp only [Set.mem_ofPred_eq] at hgt
      change x - ε < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
        (extractDyn p.2) h) (((m p : ℝ) + 1) * ε)
      linarith
    refine (measure_mono hsub).trans
      (measure_unified_split_countable_le isClockDevHyperCoord isClockDevDynCoord
        (Int.measurable_floor.comp (hτ_m.div_const ε))
        (fun p₁ p₂ hH hD => by dsimp only [m]; rw [hτ_cd p₁ p₂ hH hD])
        (fun k p₁ p₂ hH hD => by
          change (_ < _) ↔ (_ < _); rw [hostPaused_freeze_clockDev_comp v h hH hD])
        (fun k => hdet (((k : ℝ) + 1) * ε) hy_pos))
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((118 / 9) * hostPausedCvarAt z_os / (x - x / ((n : ℝ) + 2)))) atTop
      (𝓝 (ENNReal.ofReal ((118 / 9) * hostPausedCvarAt z_os / x))) := by
    have h1 : Tendsto (fun n : ℕ => x / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).const_mul x
      rw [mul_zero] at h0
      refine h0.congr fun n => ?_; simp only [Function.comp_apply]; push_cast; ring
    have h2 : Tendsto (fun n : ℕ => x - x / ((n : ℝ) + 2)) atTop (𝓝 x) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div h2 hx.ne')
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-- **Fixed-`ξ_os ≤ z_os` `hostPaused` hybrid dyadic-Chernoff backlog tail** at any clock/dev-only
random time `τ`. -/
theorem unified_hostPaused_backlog_hybrid_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    {τ : UnifiedSpace H R → Time} (hτ_m : Measurable τ)
    (hτ_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → τ p₁ = τ p₂)
    (K₀ : ℕ) {x z_rh : ℝ} (hx : 0 < x) (hload_half : hostPausedCapLoad z_os z_rh < 1 / 2) :
    unifiedMeasure {p : UnifiedSpace H R |
        x < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
          (extractDyn p.2) h) (τ p)}
      ≤ ENNReal.ofReal (hostPausedHybridTail z_os K₀ x z_rh) := by
  classical
  have hdet : ∀ (t : Time) {y : ℝ}, 0 < y →
      unifiedMeasure {p : UnifiedSpace H R |
          y < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) t}
        ≤ ENNReal.ofReal (hostPausedHybridTail z_os K₀ y z_rh) := fun t y hy => by
    let t_lo : Time := t - (2 : ℝ) ^ K₀ * y
    have hlo_le : t_lo ≤ t := by
      dsimp only [t_lo]
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ K₀ * y := by positivity
      linarith
    let E_reg : Set (HyperSpace H R) := {θ |
      ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper θ) h t_lo)
        (PathSample.hostRegime (extractHyper θ) h t),
        z_rh < θ (.hostRegimeParam h 0 m) ∨ z_rh < θ (.hostRegimeParam h 4 m)
          ∨ z_rh < θ (.hostRegimeParam h 5 m)}
    have hE_reg_prob : unifiedMeasure {p : UnifiedSpace H R | p.1 ∈ E_reg}
        ≤ ENNReal.ofReal (3 * komatsuTail z_rh * (1 + fpHostSwRateMean * ((2 : ℝ) ^ K₀ * y))) := by
      have h1 := hostPaused_regBad3_prob_le (H := H) (R := R) h z_rh hlo_le
      have hdiff : t - t_lo = (2 : ℝ) ^ K₀ * y := by dsimp only [t_lo]; ring
      rwa [hdiff] at h1
    have hms_bl : MeasurableSet {p : UnifiedSpace H R |
        y < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
          (extractDyn p.2) h) t} := by
      simp_rw [hp_freeze_eq_switchedCox hPh v h]
      exact measurableSet_switchedCox_backlog_gt
        (sw := fun θ : HyperSpace H R => pausedPath (θ (.swHostCells h)))
        (lamSw := fun θ : HyperSpace H R => PathSample.hostSwRate (extractHyper θ) h)
        (fun _ => pausedPath_zero _)
        (fun u => (measurable_pausedPath u).comp (measurable_pi_apply (HyperCoord.swHostCells h)))
        (fun _ u => pausedPath_rightContinuous _ u) (fun _ => pausedPath_monotone _)
        (measurable_hostSwRate_hyper h)
        (fun _ => (PathSample.logNorm_pos _ _ _).le)
        (fun θ m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).1)
        (fun θ m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).2)
        (fun θ m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.1)
        (fun θ m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.2.1)
        (hpRate₁_le_bound v h) (hpRate₂_le_bound v h)
        (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
        (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
        (fun m => (hp_freeze_measurable v h m).1)
        (fun m => (hp_freeze_measurable v h m).2.1)
        (fun m => (hp_freeze_measurable v h m).2.2.1)
        (fun m => (hp_freeze_measurable v h m).2.2.2)
        (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 0 m : DynCoord H R))
        (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 1 m : DynCoord H R)) hy
    have hms_reg : MeasurableSet E_reg := by
      have heq : E_reg = ⋃ m : ℤ, {θ | PathSample.hostRegime (extractHyper θ) h t_lo ≤ m
          ∧ m ≤ PathSample.hostRegime (extractHyper θ) h t
          ∧ (z_rh < θ (.hostRegimeParam h 0 m) ∨ z_rh < θ (.hostRegimeParam h 4 m)
            ∨ z_rh < θ (.hostRegimeParam h 5 m))} := by
        ext θ; simp [E_reg, Finset.mem_Icc]
      rw [heq]
      exact MeasurableSet.iUnion fun m =>
        (measurableSet_le (measurable_hostRegime_hyper h t_lo) (measurable_const (a := m))).inter
          ((measurableSet_le (measurable_const (a := m)) (measurable_hostRegime_hyper h t)).inter
            ((measurableSet_lt (measurable_const (a := z_rh))
                (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m))).union
              ((measurableSet_lt (measurable_const (a := z_rh))
                (measurable_pi_apply (HyperCoord.hostRegimeParam h 4 m))).union
              (measurableSet_lt (measurable_const (a := z_rh))
                (measurable_pi_apply (HyperCoord.hostRegimeParam h 5 m))))))
    have hcov : {p : UnifiedSpace H R |
          y < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) t}
        ⊆ {p | p.1 ∈ E_reg}
          ∪ {p | p.1 ∉ E_reg ∧ y < backlog (PathSample.hostPaused
              (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h) t} := fun p hp => by
      by_cases hr : p.1 ∈ E_reg
      · exact Or.inl hr
      · exact Or.inr ⟨hr, hp⟩
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    have hms_good : MeasurableSet {p : UnifiedSpace H R | p.1 ∉ E_reg
        ∧ y < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
          (extractDyn p.2) h) t} := (measurable_fst hms_reg.compl).inter hms_bl
    let m_max := hostPausedCapMean z_os z_rh
    let l_max := hostPausedCapLoad z_os z_rh
    let C_exp : ℝ := Real.exp (-(y / m_max) * (1 - Real.sqrt l_max) ^ 2)
      + ∑ k ∈ Finset.range K₀, Real.exp (-(((2 : ℝ) ^ k + 1) * y / m_max)
          * (1 - Real.sqrt (l_max * (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k + 1))) ^ 2)
    have hcap := fun {a b : Time} (hab : a ≤ b) =>
      hostPaused_ivar_le_cap_and_lintegral hPh v h hPh_os hv_os hab
    have hgood_le : unifiedMeasure {p : UnifiedSpace H R | p.1 ∉ E_reg
          ∧ y < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) t}
        ≤ ENNReal.ofReal (C_exp + (32 / (2 : ℝ) ^ K₀) * hostPausedCvarAt z_os / y) := by
      change (hyperMeasure.prod dynMeasure) _ ≤ _
      rw [Measure.prod_apply hms_good]
      have hslice : ∀ θ : HyperSpace H R,
          dynMeasure (Prod.mk θ ⁻¹' {p | p.1 ∉ E_reg
              ∧ y < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) h) t})
            ≤ ENNReal.ofReal C_exp
              + ∑' k : ℕ, ENNReal.ofReal (hostPausedIvarCap z_os h θ
                  (t - 2 ^ (k + K₀ + 1) * y) t / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * y) ^ 2) :=
                    fun θ => by
        by_cases hr : θ ∈ E_reg
        · have hemp : Prod.mk θ ⁻¹' {p | p.1 ∉ E_reg ∧ y < backlog (PathSample.hostPaused
              (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h) t} = ∅ := by
            ext ω; simp [hr]
          rw [hemp, measure_empty]; exact bot_le
        · have hpre : Prod.mk θ ⁻¹' {p | p.1 ∉ E_reg ∧ y < backlog (PathSample.hostPaused
                (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h) t}
              = {ω | y < backlog (switchedCox (pausedPath (θ (.swHostCells h)))
                  (PathSample.hostSwRate (extractHyper θ) h)
                  (hpRate₁ Ph v h θ) (hpRate₂ Ph v h θ) (hpMean₁ Ph v h θ) (hpMean₂ Ph v h θ)
                  (fun m => pausedPath (ω (.hostPauseCells h 0 m)))
                  (fun m => pausedPath (ω (.hostPauseCells h 1 m)))) t} := by
            ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hr, not_false_eq_true,
              true_and, hp_freeze_eq_switchedCox hPh v h (θ, ω)]
          rw [hpre]
          have hok : ∀ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper θ) h t_lo)
              (PathSample.hostRegime (extractHyper θ) h t),
              θ (.hostRegimeParam h 0 m) ≤ z_rh ∧ θ (.hostRegimeParam h 4 m) ≤ z_rh
                ∧ θ (.hostRegimeParam h 5 m) ≤ z_rh := fun m hm => by
            by_contra hbad; push Not at hbad; refine hr ⟨m, hm, ?_⟩
            by_cases h0 : z_rh < θ (.hostRegimeParam h 0 m)
            · exact Or.inl h0
            · by_cases h4 : z_rh < θ (.hostRegimeParam h 4 m)
              · exact Or.inr (Or.inl h4)
              · exact Or.inr (Or.inr (hbad (not_lt.mp h0) (not_lt.mp h4)))
          have hdyn := switchedCox_backlog_gt_hybrid_le (μΩ := dynMeasure (H := H) (R := R))
            (pausedPath_zero (θ (.swHostCells h))) (pausedPath_monotone _)
            (lamSw := PathSample.hostSwRate (extractHyper θ) h) (PathSample.logNorm_pos _ _ _).le
            (rate₁ := hpRate₁ Ph v h θ) (rate₂ := hpRate₂ Ph v h θ)
            (mean₁ := hpMean₁ Ph v h θ) (mean₂ := hpMean₂ Ph v h θ)
            (M₁ := hpBound Ph v h θ) (M₂ := hpBound Ph v h θ)
            (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).1)
            (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).2)
            (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.1)
            (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.2.1)
            (hpRate₁_le_bound v h θ) (hpRate₂_le_bound v h θ)
            (fun _ => (PathSample.logNorm_pos _ _ _).le)
            (fun _ => (PathSample.logNorm_pos _ _ _).le)
            (cell₁ := fun ω m => ω (.hostPauseCells h 0 m))
            (cell₂ := fun ω m => ω (.hostPauseCells h 1 m))
            (hostPaused_iIndepFun_cells h)
            (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 0 m))
            (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 1 m))
            (fun m u => by
              have hid := hostPaused_rate_identities (hyperFreeze Ph v θ) h m u
              have hl : hpMean₁ Ph v h θ m * hpRate₁ Ph v h θ m u
                  + hpMean₂ Ph v h θ m * hpRate₂ Ph v h θ m u
                  = PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v θ)) h m u 0 :=
                hid.2.2.2.1
              rw [hl]; exact hostBlockLoad0_le_quarter (hyperFreeze Ph v θ) h m u)
            K₀ (t := t) hy (hostPausedCapMean_pos z_os z_rh) (hostPausedCapLoad_pos z_os z_rh).le
            hload_half
            (fun m hm => hp_mean_le_cap hPh v h hPh_os hv_os (hok m hm).2.1 (hok m hm).2.2)
            (fun m hm u _ => hp_load_le_cap hPh v h hPh_os hv_os (hok m hm).1 u)
          refine hdyn.trans (add_le_add ?_ (tsum_le_tsum fun k => ?_))
          · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
              ← ENNReal.ofReal_add (Real.exp_pos _).le
                (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
          · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
              ((hcap (sub_le_self t (mul_nonneg (pow_nonneg zero_le_two (k + K₀ + 1)) hy.le))).1 θ)
              (by positivity))
      refine (lintegral_mono hslice).trans ?_
      have hm_term : ∀ k : ℕ, Measurable fun θ : HyperSpace H R =>
          ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - 2 ^ (k + K₀ + 1) * y) t
            / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * y) ^ 2) := fun k => by
        have h1 : ∀ θ : HyperSpace H R,
            ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - 2 ^ (k + K₀ + 1) * y) t
              / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * y) ^ 2)
            = ENNReal.ofReal (1 / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * y) ^ 2)
              * ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - 2 ^ (k + K₀ + 1) * y) t) :=
          fun θ => by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        simp_rw [h1]
        exact measurable_const.mul (measurable_hostPausedIvarCap z_os h
          (sub_le_self t (mul_nonneg (pow_nonneg zero_le_two (k + K₀ + 1)) hy.le)))
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum fun k => (hm_term k).aemeasurable]
      have htail_le : ∑' k : ℕ, ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (hostPausedIvarCap z_os h θ
              (t - 2 ^ (k + K₀ + 1) * y) t / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * y) ^ 2) ∂hyperMeasure
          ≤ ENNReal.ofReal ((32 / (2 : ℝ) ^ K₀) * hostPausedCvarAt z_os / y) := by
        have htk : ∀ k : ℕ, ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (hostPausedIvarCap z_os h θ
              (t - 2 ^ (k + K₀ + 1) * y) t / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * y) ^ 2) ∂hyperMeasure
            ≤ ENNReal.ofReal (hostPausedCvarAt z_os / y)
              * ENNReal.ofReal ((4 : ℝ) * (2 : ℝ) ^ (k + K₀)
                / ((2 : ℝ) ^ (k + K₀) / 2 + 1) ^ 2) := fun k => by
          have h1 : ∀ θ : HyperSpace H R,
              ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - 2 ^ (k + K₀ + 1) * y) t
                / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * y) ^ 2)
              = ENNReal.ofReal (1 / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * y) ^ 2)
                * ENNReal.ofReal (hostPausedIvarCap z_os h θ (t - 2 ^ (k + K₀ + 1) * y) t) :=
            fun θ => by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          simp_rw [h1]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hle_t : t - 2 ^ (k + K₀ + 1) * y ≤ t :=
            sub_le_self t (mul_nonneg (pow_nonneg zero_le_two (k + K₀ + 1)) hy.le)
          calc _ ≤ ENNReal.ofReal (1 / (((2 : ℝ) ^ (k + K₀) / 2 + 1) * y) ^ 2)
                * ENNReal.ofReal (2 * hostPausedCvarAt z_os * (t - (t - 2 ^ (k + K₀ + 1) * y))) :=
                mul_le_mul' le_rfl ((hcap hle_t).2)
            _ = ENNReal.ofReal (hostPausedCvarAt z_os / y)
                * ENNReal.ofReal ((4 : ℝ) * (2 : ℝ) ^ (k + K₀)
                  / ((2 : ℝ) ^ (k + K₀) / 2 + 1) ^ 2) := by
                rw [← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (div_nonneg (hostPausedCvarAt_pos z_os).le hy.le)]
                congr 1; rw [pow_succ]; field_simp [hy.ne']; ring
        have hsum_ofReal : ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) * (2 : ℝ) ^ (k + K₀)
              / ((2 : ℝ) ^ (k + K₀) / 2 + 1) ^ 2)
            ≤ ENNReal.ofReal (32 / (2 : ℝ) ^ K₀) := by
          have hsumm : Summable fun k : ℕ =>
              (4 : ℝ) * (2 : ℝ) ^ (k + K₀) / ((2 : ℝ) ^ (k + K₀) / 2 + 1) ^ 2 := by
            have hg := ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (16 / (2 : ℝ) ^ K₀)).summable
            refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hg
            have h2 : (0 : ℝ) < (2 : ℝ) ^ (k + K₀) := by positivity
            have hden : ((2 : ℝ) ^ (k + K₀) / 2) ^ 2 ≤ ((2 : ℝ) ^ (k + K₀) / 2 + 1) ^ 2 := by
              nlinarith
            refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq ?_
            rw [pow_add, one_div, inv_pow]; field_simp [h2.ne']; ring
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]
          exact ENNReal.ofReal_le_ofReal (tsum_dyadic_chebyshev_tail_le K₀)
        calc ∑' k : ℕ, _
            ≤ ENNReal.ofReal (hostPausedCvarAt z_os / y)
                * ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) * (2 : ℝ) ^ (k + K₀)
                  / ((2 : ℝ) ^ (k + K₀) / 2 + 1) ^ 2) := by
              rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum htk
          _ ≤ ENNReal.ofReal (hostPausedCvarAt z_os / y) * ENNReal.ofReal (32 / (2 : ℝ) ^ K₀) :=
              mul_le_mul' le_rfl hsum_ofReal
          _ = ENNReal.ofReal ((32 / (2 : ℝ) ^ K₀) * hostPausedCvarAt z_os / y) := by
              rw [← ENNReal.ofReal_mul (div_nonneg (hostPausedCvarAt_pos z_os).le hy.le)]
              congr 1; ring
      have hC_nn : 0 ≤ C_exp := add_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      calc ENNReal.ofReal C_exp + _
          ≤ ENNReal.ofReal C_exp
              + ENNReal.ofReal ((32 / (2 : ℝ) ^ K₀) * hostPausedCvarAt z_os / y) :=
            add_le_add le_rfl htail_le
        _ = ENNReal.ofReal (C_exp + (32 / (2 : ℝ) ^ K₀) * hostPausedCvarAt z_os / y) :=
            (ENNReal.ofReal_add hC_nn
              (div_nonneg (mul_nonneg (by positivity) (hostPausedCvarAt_pos z_os).le) hy.le)).symm
    calc _ ≤ ENNReal.ofReal (3 * komatsuTail z_rh * (1 + fpHostSwRateMean * ((2 : ℝ) ^ K₀ * y)))
          + ENNReal.ofReal (C_exp + (32 / (2 : ℝ) ^ K₀) * hostPausedCvarAt z_os / y) :=
          add_le_add hE_reg_prob hgood_le
      _ = ENNReal.ofReal (hostPausedHybridTail z_os K₀ y z_rh) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by norm_num) (komatsuTail_nonneg _))
              (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg (by positivity))))
            (add_nonneg (add_nonneg (Real.exp_pos _).le
              (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
              (div_nonneg (mul_nonneg (by positivity) (hostPausedCvarAt_pos z_os).le) hy.le))]
          congr 1; unfold hostPausedHybridTail; dsimp only [C_exp, m_max, l_max]; ring
  have hbound : ∀ n : ℕ,
      unifiedMeasure {p : UnifiedSpace H R |
          x < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) (τ p)}
        ≤ ENNReal.ofReal (hostPausedHybridTail z_os K₀ (x - x / ((n : ℝ) + 2)) z_rh) := fun n => by
    set ε : ℝ := x / ((n : ℝ) + 2)
    have hε_pos : 0 < ε := div_pos hx (by positivity)
    have hy_pos : 0 < x - ε := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
    let m : UnifiedSpace H R → ℤ := fun p => Int.floor (τ p / ε)
    let Q : ℤ → Set (UnifiedSpace H R) := fun k =>
      {p | x - ε < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
        (extractDyn p.2) h) (((k : ℝ) + 1) * ε)}
    have hsub : {p : UnifiedSpace H R |
          x < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) (τ p)}
        ⊆ {p | p ∈ Q (m p)} := fun p hgt => by
      have hfl1 : (m p : ℝ) * ε ≤ τ p := (le_div_iff₀ hε_pos).mp (Int.floor_le (τ p / ε))
      have hfl2 : τ p < ((m p : ℝ) + 1) * ε := (div_lt_iff₀ hε_pos).mp (Int.lt_floor_add_one _)
      have hshift := backlog_le_backlog_add_sub
        (hp_mono (unifiedFreezeHyper Ph v p) h)
        (fun u => isBacklog_backlog (hp_tame (unifiedFreezeHyper Ph v p) h)
          (hp_mono (unifiedFreezeHyper Ph v p) h) u) hfl2.le
      rw [unifiedFreezeHyper_eq] at hshift
      dsimp only [Set.mem_ofPred_eq] at hgt
      change x - ε < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
        (extractDyn p.2) h) (((m p : ℝ) + 1) * ε)
      linarith
    refine (measure_mono hsub).trans
      (measure_unified_split_countable_le isClockDevHyperCoord isClockDevDynCoord
        (Int.measurable_floor.comp (hτ_m.div_const ε))
        (fun p₁ p₂ hH hD => by dsimp only [m]; rw [hτ_cd p₁ p₂ hH hD])
        (fun k p₁ p₂ hH hD => by
          change (_ < _) ↔ (_ < _); rw [hostPaused_freeze_clockDev_comp v h hH hD])
        (fun k => hdet (((k : ℝ) + 1) * ε) hy_pos))
  have hcont_at : ContinuousAt (fun y => hostPausedHybridTail z_os K₀ y z_rh) x := by
    unfold hostPausedHybridTail
    have h1 : ContinuousAt (fun y : ℝ => 3 * komatsuTail z_rh
        * (1 + fpHostSwRateMean * ((2 : ℝ) ^ K₀ * y))) x := by fun_prop
    have h2 : ContinuousAt (fun y : ℝ => Real.exp (-(y / hostPausedCapMean z_os z_rh)
        * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh)) ^ 2)) x := by fun_prop
    have h3 : ContinuousAt (fun y : ℝ => ∑ k ∈ Finset.range K₀,
        Real.exp (-(((2 : ℝ) ^ k + 1) * y / hostPausedCapMean z_os z_rh)
          * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * (2 : ℝ) ^ (k + 1)
            / ((2 : ℝ) ^ k + 1))) ^ 2)) x := by
      have hsum_c : ∀ (S : Finset ℕ), ContinuousAt (fun y : ℝ => ∑ k ∈ S,
          Real.exp (-(((2 : ℝ) ^ k + 1) * y / hostPausedCapMean z_os z_rh)
            * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * (2 : ℝ) ^ (k + 1)
              / ((2 : ℝ) ^ k + 1))) ^ 2)) x := fun S => by
        induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuousAt_const
        | @insert k S hk ih =>
            simp_rw [Finset.sum_insert hk]
            exact (by fun_prop : ContinuousAt (fun y : ℝ => Real.exp
              (-(((2 : ℝ) ^ k + 1) * y / hostPausedCapMean z_os z_rh)
                * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * (2 : ℝ) ^ (k + 1)
                  / ((2 : ℝ) ^ k + 1))) ^ 2)) x).add ih
      exact hsum_c (Finset.range K₀)
    have h4 : ContinuousAt (fun y : ℝ => (32 / (2 : ℝ) ^ K₀) * hostPausedCvarAt z_os / y) x :=
      continuousAt_const.div continuousAt_id hx.ne'
    exact ((h1.add h2).add h3).add h4
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      (hostPausedHybridTail z_os K₀ (x - x / ((n : ℝ) + 2)) z_rh)) atTop
      (𝓝 (ENNReal.ofReal (hostPausedHybridTail z_os K₀ x z_rh))) := by
    have h1 : Tendsto (fun n : ℕ => x / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).const_mul x
      rw [mul_zero] at h0
      refine h0.congr fun n => ?_; simp only [Function.comp_apply]; push_cast; ring
    have h2 : Tendsto (fun n : ℕ => x - x / ((n : ℝ) + 2)) atTop (𝓝 x) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hcont_at.tendsto.comp h2)
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-- **Fixed-`ξ_os ≤ z_os` `hostPaused` compound-Poisson increment Chernoff bound** for any
clock/dev-only random interval `[t₀, t₁]` of span `≤ L`. -/
theorem unified_hostPaused_sub_chernoff_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    {t₀ t₁ : UnifiedSpace H R → Time} {L : ℝ} (hL : 0 ≤ L)
    (ht_span : ∀ p, t₁ p - t₀ p ≤ L) (ht₀_m : Measurable t₀)
    (ht₀_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂)
    {B z_rh : ℝ} (hB : 0 < B) (hρ : hostPausedCapLoad z_os z_rh * L < B) :
    unifiedMeasure {p : UnifiedSpace H R |
        B < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₁ p)
          - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₀ p)}
      ≤ ENNReal.ofReal (3 * komatsuTail z_rh * (1 + fpHostSwRateMean * L)
          + Real.exp (-(B / hostPausedCapMean z_os z_rh)
            * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * L / B)) ^ 2)) := by
  classical
  have hdet : ∀ {s t : Time}, s ≤ t → hostPausedCapLoad z_os z_rh * (t - s) < B →
      unifiedMeasure {p : UnifiedSpace H R |
          B < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h t
            - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h s}
        ≤ ENNReal.ofReal (3 * komatsuTail z_rh * (1 + fpHostSwRateMean * (t - s))
            + Real.exp (-(B / hostPausedCapMean z_os z_rh)
              * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * (t - s) / B)) ^ 2)) :=
    fun {s t} hst hρst => by
    have hX_le_raw : ∀ p : UnifiedSpace H R,
        PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h t
          - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h s
          ≤ hpRaw Ph v h p t - hpRaw Ph v h p s := fun p => by
      rw [hp_freeze_eq_switchedCox hPh v h p]
      by_cases ht : Tame (hpRaw Ph v h p)
      · rw [show switchedCox (pausedPath (p.1 (.swHostCells h)))
            (PathSample.hostSwRate (extractHyper p.1) h)
            (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
            (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
            (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = hpRaw Ph v h p from
          switchedCox_eq_raw ht (hpRaw_monotone v h p)]
      · have h0 : switchedCox (pausedPath (p.1 (.swHostCells h)))
            (PathSample.hostSwRate (extractHyper p.1) h)
            (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
            (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
            (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = fun _ => 0 := by
          unfold switchedCox; exact ite_eq_right fun h' => ht h'.1
        rw [h0, sub_self]; exact sub_nonneg.mpr (hpRaw_monotone v h p hst)
    let E_reg : Set (HyperSpace H R) := {θ |
      ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper θ) h s)
        (PathSample.hostRegime (extractHyper θ) h t),
        z_rh < θ (.hostRegimeParam h 0 m) ∨ z_rh < θ (.hostRegimeParam h 4 m)
          ∨ z_rh < θ (.hostRegimeParam h 5 m)}
    have hms_reg : MeasurableSet E_reg := by
      have heq : E_reg = ⋃ m : ℤ, {θ | PathSample.hostRegime (extractHyper θ) h s ≤ m
          ∧ m ≤ PathSample.hostRegime (extractHyper θ) h t
          ∧ (z_rh < θ (.hostRegimeParam h 0 m) ∨ z_rh < θ (.hostRegimeParam h 4 m)
            ∨ z_rh < θ (.hostRegimeParam h 5 m))} := by ext θ; simp [E_reg, Finset.mem_Icc]
      rw [heq]
      exact MeasurableSet.iUnion fun m =>
        (measurableSet_le (measurable_hostRegime_hyper h s) (measurable_const (a := m))).inter
          ((measurableSet_le (measurable_const (a := m)) (measurable_hostRegime_hyper h t)).inter
            ((measurableSet_lt (measurable_const (a := z_rh))
                (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m))).union
              ((measurableSet_lt (measurable_const (a := z_rh))
                (measurable_pi_apply (HyperCoord.hostRegimeParam h 4 m))).union
              (measurableSet_lt (measurable_const (a := z_rh))
                (measurable_pi_apply (HyperCoord.hostRegimeParam h 5 m))))))
    have hcov : {p : UnifiedSpace H R |
          B < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h t
            - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h s}
        ⊆ {p | p.1 ∈ E_reg} ∪ {p | p.1 ∉ E_reg ∧ B < hpRaw Ph v h p t - hpRaw Ph v h p s} :=
      fun p hp => by
        by_cases hr : p.1 ∈ E_reg
        · exact Or.inl hr
        · exact Or.inr ⟨hr, lt_of_lt_of_le hp (hX_le_raw p)⟩
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    have hms_good : MeasurableSet {p : UnifiedSpace H R |
        p.1 ∉ E_reg ∧ B < hpRaw Ph v h p t - hpRaw Ph v h p s} :=
      (measurable_fst hms_reg.compl).inter
        (measurableSet_lt (measurable_const (a := B))
          ((hpRaw_measurable v h t).sub (hpRaw_measurable v h s)))
    have hgood_le : unifiedMeasure {p : UnifiedSpace H R |
          p.1 ∉ E_reg ∧ B < hpRaw Ph v h p t - hpRaw Ph v h p s}
        ≤ ENNReal.ofReal (Real.exp (-(B / hostPausedCapMean z_os z_rh)
            * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * (t - s) / B)) ^ 2)) := by
      change (hyperMeasure.prod dynMeasure) _ ≤ _
      rw [Measure.prod_apply hms_good]
      refine (lintegral_mono fun θ => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
      by_cases hr : θ ∈ E_reg
      · have hemp : Prod.mk θ ⁻¹' {p | p.1 ∉ E_reg ∧ B < hpRaw Ph v h p t - hpRaw Ph v h p s}
            = ∅ := by ext ω; simp [hr]
        rw [hemp, measure_empty]; exact bot_le
      · have hpre : Prod.mk θ ⁻¹' {p | p.1 ∉ E_reg ∧ B < hpRaw Ph v h p t - hpRaw Ph v h p s}
            = {ω | B < hpRaw Ph v h (θ, ω) t - hpRaw Ph v h (θ, ω) s} := by ext ω; simp [hr]
        rw [hpre]
        have hok : ∀ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper θ) h s)
            (PathSample.hostRegime (extractHyper θ) h t),
            θ (.hostRegimeParam h 0 m) ≤ z_rh ∧ θ (.hostRegimeParam h 4 m) ≤ z_rh
              ∧ θ (.hostRegimeParam h 5 m) ≤ z_rh := fun m hm => by
          by_contra hbad; push Not at hbad; refine hr ⟨m, hm, ?_⟩
          by_cases h0 : z_rh < θ (.hostRegimeParam h 0 m)
          · exact Or.inl h0
          · by_cases h4 : z_rh < θ (.hostRegimeParam h 4 m)
            · exact Or.inr (Or.inl h4)
            · exact Or.inr (Or.inr (hbad (not_lt.mp h0) (not_lt.mp h4)))
        exact switchedCoxRaw_sub_chernoff_le (μΩ := dynMeasure)
          (pausedPath_zero (θ (.swHostCells h))) (pausedPath_monotone _)
          (lamSw := PathSample.hostSwRate (extractHyper θ) h) (PathSample.logNorm_pos _ _ _).le
          (rate₁ := hpRate₁ Ph v h θ) (rate₂ := hpRate₂ Ph v h θ)
          (mean₁ := hpMean₁ Ph v h θ) (mean₂ := hpMean₂ Ph v h θ)
          (M₁ := hpBound Ph v h θ) (M₂ := hpBound Ph v h θ)
          (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).1)
          (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).2)
          (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.1)
          (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.2.1)
          (hpRate₁_le_bound v h θ) (hpRate₂_le_bound v h θ)
          (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
          (hostPaused_iIndepFun_cells h)
          (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 0 m))
          (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 1 m))
          hst (hostPausedCapMean_pos z_os z_rh) (hostPausedCapLoad_pos z_os z_rh).le hB hρst
          (fun m hm => hp_mean_le_cap hPh v h hPh_os hv_os (hok m hm).2.1 (hok m hm).2.2)
          (fun m hm u _ => hp_load_le_cap hPh v h hPh_os hv_os (hok m hm).1 u)
    calc _ ≤ ENNReal.ofReal (3 * komatsuTail z_rh * (1 + fpHostSwRateMean * (t - s)))
          + ENNReal.ofReal (Real.exp (-(B / hostPausedCapMean z_os z_rh)
              * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * (t - s) / B)) ^ 2)) :=
          add_le_add (hostPaused_regBad3_prob_le h z_rh hst) hgood_le
      _ = ENNReal.ofReal _ := (ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg (by norm_num) (komatsuTail_nonneg _))
            (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg (sub_nonneg.mpr hst))))
          (Real.exp_pos _).le).symm
  set gap : ℝ := (B - hostPausedCapLoad z_os z_rh * L) / (hostPausedCapLoad z_os z_rh + 1)
  have hgap_pos : 0 < gap :=
    div_pos (sub_pos.mpr hρ) (by linarith [hostPausedCapLoad_pos z_os z_rh])
  have hbound : ∀ n : ℕ,
      unifiedMeasure {p : UnifiedSpace H R |
          B < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₁ p)
            - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₀ p)}
        ≤ ENNReal.ofReal (3 * komatsuTail z_rh * (1 + fpHostSwRateMean * (L + gap / ((n : ℝ) + 2)))
            + Real.exp (-(B / hostPausedCapMean z_os z_rh)
              * (1 - Real.sqrt
                (hostPausedCapLoad z_os z_rh * (L + gap / ((n : ℝ) + 2)) / B)) ^ 2)) :=
    fun n => by
    set ε : ℝ := gap / ((n : ℝ) + 2)
    have hε_pos : 0 < ε := div_pos hgap_pos (by positivity)
    have hε_lt : ε < gap := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    have hρ_eps : hostPausedCapLoad z_os z_rh * (L + ε) < B := by
      have h1 : hostPausedCapLoad z_os z_rh * ε < hostPausedCapLoad z_os z_rh * gap :=
        mul_lt_mul_of_pos_left hε_lt (hostPausedCapLoad_pos z_os z_rh)
      have h2 : hostPausedCapLoad z_os z_rh * gap < B - hostPausedCapLoad z_os z_rh * L := by
        dsimp only [gap]
        have hden : 0 < hostPausedCapLoad z_os z_rh + 1 := by
          linarith [hostPausedCapLoad_pos z_os z_rh]
        rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith [sub_pos.mpr hρ]
      linarith
    let m : UnifiedSpace H R → ℤ := fun p => Int.floor (t₀ p / ε)
    let Q : ℤ → Set (UnifiedSpace H R) := fun k =>
      {p | B < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
          (((k : ℝ) + 1) * ε + L)
        - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
          ((k : ℝ) * ε)}
    have hsub : {p : UnifiedSpace H R |
          B < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₁ p)
            - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h (t₀ p)}
        ⊆ {p | p ∈ Q (m p)} := fun p hgt => by
      have hfl1 : (m p : ℝ) * ε ≤ t₀ p := (le_div_iff₀ hε_pos).mp (Int.floor_le (t₀ p / ε))
      have hfl2 : t₀ p < ((m p : ℝ) + 1) * ε := (div_lt_iff₀ hε_pos).mp (Int.lt_floor_add_one _)
      have h1 := hp_mono (unifiedFreezeHyper Ph v p) h hfl1
      have h2 := hp_mono (unifiedFreezeHyper Ph v p) h
        (show t₁ p ≤ ((m p : ℝ) + 1) * ε + L by linarith [ht_span p])
      rw [unifiedFreezeHyper_eq] at h1 h2
      dsimp only [Set.mem_ofPred_eq] at hgt
      change B < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
          (((m p : ℝ) + 1) * ε + L)
        - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
          ((m p : ℝ) * ε)
      linarith
    refine (measure_mono hsub).trans
      (measure_unified_split_countable_le isClockDevHyperCoord isClockDevDynCoord
        (Int.measurable_floor.comp (ht₀_m.div_const ε))
        (fun p₁ p₂ hH hD => by dsimp only [m]; rw [ht₀_cd p₁ p₂ hH hD])
        (fun k p₁ p₂ hH hD => by
          change (_ < _) ↔ (_ < _); rw [hostPaused_freeze_clockDev_comp v h hH hD])
        (fun k => by
          have hdiff : ((k : ℝ) + 1) * ε + L - (k : ℝ) * ε = L + ε := by ring
          have hd := hdet (by linarith : (k : ℝ) * ε ≤ ((k : ℝ) + 1) * ε + L) (by rwa [hdiff])
          rwa [hdiff] at hd))
  have hcont : Continuous (fun y : ℝ =>
      3 * komatsuTail z_rh * (1 + fpHostSwRateMean * y)
      + Real.exp (-(B / hostPausedCapMean z_os z_rh)
        * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * y / B)) ^ 2)) := by fun_prop
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      (3 * komatsuTail z_rh * (1 + fpHostSwRateMean * (L + gap / ((n : ℝ) + 2)))
        + Real.exp (-(B / hostPausedCapMean z_os z_rh)
          * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * (L + gap / ((n : ℝ) + 2)) / B)) ^ 2)))
      atTop (𝓝 (ENNReal.ofReal (3 * komatsuTail z_rh * (1 + fpHostSwRateMean * L)
        + Real.exp (-(B / hostPausedCapMean z_os z_rh)
          * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * L / B)) ^ 2)))) := by
    have h1 : Tendsto (fun n : ℕ => gap / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).const_mul gap
      rw [mul_zero] at h0
      refine h0.congr fun n => ?_; simp only [Function.comp_apply]; push_cast; ring
    have h2 : Tendsto (fun n : ℕ => L + gap / ((n : ℝ) + 2)) atTop (𝓝 L) := by
      simpa only [add_zero] using tendsto_const_nhds.add h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((hcont.tendsto L).comp h2)
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-- **Fixed-`ξ_os ≤ z_os` `hostPaused` Poisson slot-jump Chernoff bound** for ANY clock/dev-only
bounding interval `[t₀, t₁]` of span `≤ L` and ANY strictly increasing random grid `τ p` inside
`[t₀ p, t₁ p]` (even if `τ p` depends on `hostPaused` and `devCbJitter`!). -/
theorem unified_hostPaused_slot_jumps_chernoff_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    {t₀ t₁ : UnifiedSpace H R → Time} {L : ℝ} (hL : 0 < L)
    (ht_span : ∀ p, t₁ p - t₀ p ≤ L) (ht₀_m : Measurable t₀)
    (ht₀_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂)
    {N : ℕ} {τ : UnifiedSpace H R → Fin (N + 1) → Time}
    (hτ_mono : ∀ p, StrictMono (τ p))
    (hτ_lo : ∀ p, t₀ p ≤ τ p 0) (hτ_hi : ∀ p, τ p (Fin.last N) ≤ t₁ p)
    {k z_rh : ℝ} (hk : hostPausedCapRate z_os z_rh * L < k) :
    let Λ_cap := hostPausedCapRate z_os z_rh * L
    unifiedMeasure {p : UnifiedSpace H R |
        k ≤ ∑ j : Fin N,
          if 0 < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
              (extractDyn p.2) h (τ p j.succ)
            - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
              (extractDyn p.2) h (τ p j.castSucc)
          then (1 : ℝ) else 0}
      ≤ ENNReal.ofReal (2 * komatsuTail z_rh * (1 + fpHostSwRateMean * L)
          + Real.exp (Λ_cap * (k / Λ_cap - 1) - k * Real.log (k / Λ_cap))) := by
  classical
  intro Λ_cap
  have hdet : ∀ {a b : Time}, a < b → hostPausedCapRate z_os z_rh * (b - a) < k →
      unifiedMeasure (⋃ q : ℕ, {p : UnifiedSpace H R |
          k ≤ (dyadicJumps (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) a b q : ℝ)})
        ≤ ENNReal.ofReal (2 * komatsuTail z_rh * (1 + fpHostSwRateMean * (b - a))
            + Real.exp ((hostPausedCapRate z_os z_rh * (b - a))
                * (k / (hostPausedCapRate z_os z_rh * (b - a)) - 1)
              - k * Real.log (k / (hostPausedCapRate z_os z_rh * (b - a))))) :=
    fun {a b} hab hkab => by
    have hΛ_pos : 0 < hostPausedCapRate z_os z_rh * (b - a) :=
      mul_pos (hostPausedCapRate_pos z_os z_rh) (sub_pos.mpr hab)
    have hk_pos : 0 < k := hΛ_pos.trans hkab
    have hsub_raw : (⋃ q : ℕ, {p : UnifiedSpace H R |
          k ≤ (dyadicJumps (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) a b q : ℝ)})
        ⊆ ⋃ q : ℕ, {p : UnifiedSpace H R | k ≤ (dyadicJumps (hpRaw Ph v h p) a b q : ℝ)} :=
      Set.iUnion_mono fun q p hp => by
        dsimp only [Set.mem_ofPred_eq] at hp ⊢
        rw [hp_freeze_eq_switchedCox hPh v h p] at hp
        by_cases ht : Tame (hpRaw Ph v h p)
        · have hEq : switchedCox (pausedPath (p.1 (.swHostCells h)))
              (PathSample.hostSwRate (extractHyper p.1) h)
              (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
              (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
              (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = hpRaw Ph v h p :=
            switchedCox_eq_raw ht (hpRaw_monotone v h p)
          rwa [hEq] at hp
        · exfalso
          have h0 : switchedCox (pausedPath (p.1 (.swHostCells h)))
              (PathSample.hostSwRate (extractHyper p.1) h)
              (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
              (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
              (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = fun _ => 0 := by
            unfold switchedCox; exact ite_eq_right fun h' => ht h'.1
          rw [h0] at hp
          have hdj0 : dyadicJumps (fun _ : Time => (0 : ℝ)) a b q = 0 := by
            unfold dyadicJumps; simp
          rw [hdj0, Nat.cast_zero] at hp; linarith
    refine (measure_mono hsub_raw).trans ?_
    let E_reg : Set (HyperSpace H R) := {θ |
      ∃ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper θ) h a)
        (PathSample.hostRegime (extractHyper θ) h b),
        Real.sqrt (8 / 25) * z_rh
          < (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 4 m)
        ∨ Real.sqrt (8 / 25) * z_rh
          < (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 5 m)}
    have hms_reg : MeasurableSet E_reg := by
      have heq : E_reg = ⋃ m : ℤ, {θ | PathSample.hostRegime (extractHyper θ) h a ≤ m
          ∧ m ≤ PathSample.hostRegime (extractHyper θ) h b
          ∧ (Real.sqrt (8 / 25) * z_rh
              < (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 4 m)
            ∨ Real.sqrt (8 / 25) * z_rh
              < (2 / 5) * θ (.hostRegimeParam h 0 m)
                + (-(2 / 5)) * θ (.hostRegimeParam h 5 m))} := by
        ext θ; simp [E_reg, Finset.mem_Icc]
      rw [heq]
      exact MeasurableSet.iUnion fun m =>
        (measurableSet_le (measurable_hostRegime_hyper h a) (measurable_const (a := m))).inter
          ((measurableSet_le (measurable_const (a := m)) (measurable_hostRegime_hyper h b)).inter
            ((measurableSet_lt (measurable_const (a := Real.sqrt (8 / 25) * z_rh))
              ((measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m))).add
                (measurable_const.mul
                  (measurable_pi_apply (HyperCoord.hostRegimeParam h 4 m))))).union
            (measurableSet_lt (measurable_const (a := Real.sqrt (8 / 25) * z_rh))
              ((measurable_const.mul (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m))).add
                (measurable_const.mul
                  (measurable_pi_apply (HyperCoord.hostRegimeParam h 5 m)))))))
    have hcov : (⋃ q : ℕ, {p : UnifiedSpace H R | k ≤ (dyadicJumps (hpRaw Ph v h p) a b q : ℝ)})
        ⊆ {p | p.1 ∈ E_reg}
          ∪ ⋃ q : ℕ, {p | p.1 ∉ E_reg ∧ k ≤ (dyadicJumps (hpRaw Ph v h p) a b q : ℝ)} := by
      intro p hp
      by_cases hr : p.1 ∈ E_reg
      · exact Or.inl hr
      · obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hp; exact Or.inr (Set.mem_iUnion.mpr ⟨q, hr, hq⟩)
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    have hmono_q : Monotone fun q : ℕ =>
        {p : UnifiedSpace H R | p.1 ∉ E_reg ∧ k ≤ (dyadicJumps (hpRaw Ph v h p) a b q : ℝ)} :=
      fun q₁ q₂ hq p ⟨hr, hk1⟩ => ⟨hr, hk1.trans (by
        exact_mod_cast dyadicJumps_mono (hpRaw Ph v h p) a b hq)⟩
    rw [hmono_q.measure_iUnion]
    have hq_le : ∀ q : ℕ,
        unifiedMeasure {p : UnifiedSpace H R |
            p.1 ∉ E_reg ∧ k ≤ (dyadicJumps (hpRaw Ph v h p) a b q : ℝ)}
          ≤ ENNReal.ofReal (Real.exp ((hostPausedCapRate z_os z_rh * (b - a))
              * (k / (hostPausedCapRate z_os z_rh * (b - a)) - 1)
            - k * Real.log (k / (hostPausedCapRate z_os z_rh * (b - a))))) := fun q => by
      have hms_q : MeasurableSet {p : UnifiedSpace H R |
          p.1 ∉ E_reg ∧ k ≤ (dyadicJumps (hpRaw Ph v h p) a b q : ℝ)} := by
        refine (measurable_fst hms_reg.compl).inter
          (measurableSet_le (measurable_const (a := k)) ?_)
        have heq : (fun p : UnifiedSpace H R => (dyadicJumps (hpRaw Ph v h p) a b q : ℝ))
            = fun p => ∑ r : Fin (2 ^ q),
                if 0 < hpRaw Ph v h p (a + ((r.val + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ q)
                  - hpRaw Ph v h p (a + (r.val : ℝ) * (b - a) / (2 : ℝ) ^ q)
                then (1 : ℝ) else 0 := by
          funext p; unfold dyadicJumps; push_cast
          refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
        rw [heq]
        exact Finset.measurable_sum _ fun r _ =>
          measurable_const.ite (measurableSet_lt measurable_const
            ((hpRaw_measurable v h _).sub (hpRaw_measurable v h _))) measurable_const
      change (hyperMeasure.prod dynMeasure) _ ≤ _
      rw [Measure.prod_apply hms_q]
      refine (lintegral_mono fun θ => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
      by_cases hr : θ ∈ E_reg
      · have hemp : Prod.mk θ ⁻¹' {p | p.1 ∉ E_reg ∧ k ≤ (dyadicJumps (hpRaw Ph v h p) a b q : ℝ)}
            = ∅ := by ext ω; simp [hr]
        rw [hemp, measure_empty]; exact bot_le
      · let grid : Fin (2 ^ q + 1) → Time := fun j => a + (j.val : ℝ) * (b - a) / (2 : ℝ) ^ q
        have hgrid_mono : Monotone grid := fun j₁ j₂ hj => by
          dsimp only [grid]
          have : (j₁.val : ℝ) ≤ (j₂.val : ℝ) := by exact_mod_cast hj
          have h1 := mul_le_mul_of_nonneg_right this (sub_pos.mpr hab).le
          have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ q)
          linarith
        have hg0 : grid 0 = a := by dsimp only [grid]; simp
        have hglast : grid (Fin.last (2 ^ q)) = b := by
          dsimp only [grid]; simp only [Fin.val_last, Nat.cast_pow, Nat.cast_ofNat]
          have hne : ((2 : ℝ) ^ q) ≠ 0 := by positivity
          field_simp [hne]; ring
        have hpre : Prod.mk θ ⁻¹' {p | p.1 ∉ E_reg ∧ k ≤ (dyadicJumps (hpRaw Ph v h p) a b q : ℝ)}
            = {ω | k ≤ ∑ j : Fin (2 ^ q),
                if 0 < hpRaw Ph v h (θ, ω) (grid j.succ) - hpRaw Ph v h (θ, ω) (grid j.castSucc)
                then (1 : ℝ) else 0} := by
          ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hr, not_false_eq_true, true_and]
          have heq : (dyadicJumps (hpRaw Ph v h (θ, ω)) a b q : ℝ)
              = ∑ j : Fin (2 ^ q),
                  if 0 < hpRaw Ph v h (θ, ω) (grid j.succ) - hpRaw Ph v h (θ, ω) (grid j.castSucc)
                  then (1 : ℝ) else 0 := by
            unfold dyadicJumps; push_cast
            refine Finset.sum_congr rfl fun j _ => by
              dsimp only [grid]
              simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
          rw [heq]
        rw [hpre]
        refine switchedCoxRaw_slot_jumps_chernoff_le (μΩ := dynMeasure)
          (pausedPath_zero (θ (.swHostCells h))) (pausedPath_monotone _)
          (lamSw := PathSample.hostSwRate (extractHyper θ) h) (PathSample.logNorm_pos _ _ _).le
          (rate₁ := hpRate₁ Ph v h θ) (rate₂ := hpRate₂ Ph v h θ)
          (mean₁ := hpMean₁ Ph v h θ) (mean₂ := hpMean₂ Ph v h θ)
          (M₁ := hpBound Ph v h θ) (M₂ := hpBound Ph v h θ)
          (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).1)
          (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).2)
          (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.1)
          (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.2.1)
          (hpRate₁_le_bound v h θ) (hpRate₂_le_bound v h θ)
          (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
          (hostPaused_iIndepFun_cells h)
          (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 0 m))
          (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 1 m))
          hgrid_mono hΛ_pos hkab ?_
        rw [hg0, hglast]
        have hok : ∀ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper θ) h a)
            (PathSample.hostRegime (extractHyper θ) h b),
            (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 4 m)
              ≤ Real.sqrt (8 / 25) * z_rh
            ∧ (2 / 5) * θ (.hostRegimeParam h 0 m) + (-(2 / 5)) * θ (.hostRegimeParam h 5 m)
              ≤ Real.sqrt (8 / 25) * z_rh := fun m hm => by
          by_contra hbad; push Not at hbad; refine hr ⟨m, hm, ?_⟩
          by_cases h4 : Real.sqrt (8 / 25) * z_rh < (2 / 5) * θ (.hostRegimeParam h 0 m)
              + (-(2 / 5)) * θ (.hostRegimeParam h 4 m)
          · exact Or.inl h4
          · exact Or.inr (hbad (not_lt.mp h4))
        have hrate_le : ∀ m ∈ Finset.Icc (PathSample.hostRegime (extractHyper θ) h a)
            (PathSample.hostRegime (extractHyper θ) h b), ∀ u ∈ Set.Icc a b,
            hpRate₁ Ph v h θ m u + hpRate₂ Ph v h θ m u ≤ hostPausedCapRate z_os z_rh :=
          fun m hm u _ => by
            obtain ⟨h04, h05⟩ := hok m hm
            refine (hp_rate_sum_le_exp hPh v h hPh_os hv_os θ m u).trans ?_
            unfold hostPausedCapRate
            have he1 : Real.exp (-6 + (9 / 10) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)
                  + (-(2 / 5)) * θ (.hostRegimeParam h 4 m))
                ≤ Real.exp (-6 + (9 / 10) * z_os + Real.sqrt (8 / 25) * z_rh) :=
              Real.exp_le_exp.mpr (by linarith)
            have he2 : Real.exp (-6 + (9 / 10) * z_os + (2 / 5) * θ (.hostRegimeParam h 0 m)
                  + (-(2 / 5)) * θ (.hostRegimeParam h 5 m))
                ≤ Real.exp (-6 + (9 / 10) * z_os + Real.sqrt (8 / 25) * z_rh) :=
              Real.exp_le_exp.mpr (by linarith)
            nlinarith
        have hsum := sum_mean_mul_regimeCumIntensity_le_Icc
          (sw := pausedPath (θ (.swHostCells h))) (pausedPath_monotone _)
          (lamSw := PathSample.hostSwRate (extractHyper θ) h) (PathSample.logNorm_pos _ _ _).le
          (rate₁ := hpRate₁ Ph v h θ) (rate₂ := hpRate₂ Ph v h θ)
          (mean₁ := fun _ => 1) (mean₂ := fun _ => 1)
          (M₁ := hpBound Ph v h θ) (M₂ := hpBound Ph v h θ)
          (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).1)
          (fun m => (continuous_hostPaused_rates (hyperFreeze Ph v θ) h m).2)
          (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.1)
          (fun m u => (hostPaused_rate_identities (hyperFreeze Ph v θ) h m u).2.2.1)
          (hpRate₁_le_bound v h θ) (hpRate₂_le_bound v h θ) hab.le
          (fun m hm u hu => by simpa only [one_mul] using hrate_le m hm u hu)
        simpa only [one_mul] using hsum
    calc _ ≤ ENNReal.ofReal (2 * komatsuTail z_rh * (1 + fpHostSwRateMean * (b - a)))
          + ENNReal.ofReal (Real.exp ((hostPausedCapRate z_os z_rh * (b - a))
              * (k / (hostPausedCapRate z_os z_rh * (b - a)) - 1)
            - k * Real.log (k / (hostPausedCapRate z_os z_rh * (b - a))))) :=
          add_le_add (hostPaused_regBadRate2_prob_le h z_rh hab.le) (iSup_le hq_le)
      _ = ENNReal.ofReal _ := (ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg (by norm_num) (komatsuTail_nonneg _))
            (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg (sub_pos.mpr hab).le)))
          (Real.exp_pos _).le).symm
  set gap : ℝ := (k - hostPausedCapRate z_os z_rh * L) / (hostPausedCapRate z_os z_rh + 1)
  have hgap_pos : 0 < gap :=
    div_pos (sub_pos.mpr hk) (by linarith [hostPausedCapRate_pos z_os z_rh])
  have hbound : ∀ n : ℕ,
      unifiedMeasure {p : UnifiedSpace H R |
          k ≤ ∑ j : Fin N,
            if 0 < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) h (τ p j.succ)
              - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) h (τ p j.castSucc)
            then (1 : ℝ) else 0}
        ≤ ENNReal.ofReal (2 * komatsuTail z_rh * (1 + fpHostSwRateMean * (L + gap / ((n : ℝ) + 2)))
            + Real.exp ((hostPausedCapRate z_os z_rh * (L + gap / ((n : ℝ) + 2)))
                * (k / (hostPausedCapRate z_os z_rh * (L + gap / ((n : ℝ) + 2))) - 1)
              - k * Real.log (k / (hostPausedCapRate z_os z_rh * (L + gap / ((n : ℝ) + 2)))))) :=
    fun n => by
    set ε : ℝ := gap / ((n : ℝ) + 2)
    have hε_pos : 0 < ε := div_pos hgap_pos (by positivity)
    have hε_lt : ε < gap := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    have hk_eps : hostPausedCapRate z_os z_rh * (L + ε) < k := by
      have h1 : hostPausedCapRate z_os z_rh * ε < hostPausedCapRate z_os z_rh * gap :=
        mul_lt_mul_of_pos_left hε_lt (hostPausedCapRate_pos z_os z_rh)
      have h2 : hostPausedCapRate z_os z_rh * gap < k - hostPausedCapRate z_os z_rh * L := by
        dsimp only [gap]
        have hden : 0 < hostPausedCapRate z_os z_rh + 1 := by
          linarith [hostPausedCapRate_pos z_os z_rh]
        rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith [sub_pos.mpr hk]
      linarith
    let m : UnifiedSpace H R → ℤ := fun p => Int.floor (t₀ p / ε)
    let Q : ℤ → Set (UnifiedSpace H R) := fun c =>
      ⋃ q : ℕ, {p | k ≤ (dyadicJumps (PathSample.hostPaused
        (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h)
        ((c : ℝ) * ε) (((c : ℝ) + 1) * ε + L) q : ℝ)}
    have hsub : {p : UnifiedSpace H R |
          k ≤ ∑ j : Fin N,
            if 0 < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) h (τ p j.succ)
              - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) h (τ p j.castSucc)
            then (1 : ℝ) else 0}
        ⊆ {p | p ∈ Q (m p)} := fun p hp => by
      have hfl1 : (m p : ℝ) * ε ≤ t₀ p := (le_div_iff₀ hε_pos).mp (Int.floor_le (t₀ p / ε))
      have hfl2 : t₀ p < ((m p : ℝ) + 1) * ε := (div_lt_iff₀ hε_pos).mp (Int.lt_floor_add_one _)
      obtain ⟨q, hq⟩ := dyadicJumps_cover_strictMono
        (hp_mono (unifiedFreezeHyper Ph v p) h)
        (hp_freeze_rightContinuous hPh v h p) (hτ_mono p)
        (hfl1.trans (hτ_lo p)) ((hτ_hi p).trans (show t₁ p ≤ ((m p : ℝ) + 1) * ε + L by
          linarith [ht_span p]))
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      dsimp only [Set.mem_ofPred_eq] at hp ⊢
      have hcast : (∑ j : Fin N,
            if 0 < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) h (τ p j.succ)
              - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) h (τ p j.castSucc)
            then (1 : ℝ) else 0)
          = ((∑ j : Fin N,
            if 0 < PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) h (τ p j.succ)
              - PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) h (τ p j.castSucc)
            then (1 : ℕ) else 0 : ℕ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hcast] at hp; exact hp.trans (by exact_mod_cast hq)
    refine (measure_mono hsub).trans
      (measure_unified_split_countable_le isClockDevHyperCoord isClockDevDynCoord
        (Int.measurable_floor.comp (ht₀_m.div_const ε))
        (fun p₁ p₂ hH hD => by dsimp only [m]; rw [ht₀_cd p₁ p₂ hH hD])
        (fun c p₁ p₂ hH hD => by
          simp only [Q, Set.mem_iUnion, Set.mem_ofPred_eq]
          rw [hostPaused_freeze_clockDev_comp v h hH hD])
        (fun c => by
          have hdiff : ((c : ℝ) + 1) * ε + L - (c : ℝ) * ε = L + ε := by ring
          have hd := hdet (by linarith : (c : ℝ) * ε < ((c : ℝ) + 1) * ε + L) (by rwa [hdiff])
          rwa [hdiff] at hd))
  have hΛ_pos_L : 0 < Λ_cap := mul_pos (hostPausedCapRate_pos z_os z_rh) hL
  have hk_pos : 0 < k := hΛ_pos_L.trans hk
  have hcont_at : ContinuousAt (fun y : ℝ =>
      2 * komatsuTail z_rh * (1 + fpHostSwRateMean * y)
      + Real.exp ((hostPausedCapRate z_os z_rh * y)
          * (k / (hostPausedCapRate z_os z_rh * y) - 1)
        - k * Real.log (k / (hostPausedCapRate z_os z_rh * y)))) L := by
    have hne : hostPausedCapRate z_os z_rh * L ≠ 0 := hΛ_pos_L.ne'
    have hdiv_ne : k / (hostPausedCapRate z_os z_rh * L) ≠ 0 := (div_pos hk_pos hΛ_pos_L).ne'
    have h1 : ContinuousAt (fun y : ℝ => 2 * komatsuTail z_rh * (1 + fpHostSwRateMean * y)) L := by
      fun_prop
    have h2 : ContinuousAt (fun y : ℝ => hostPausedCapRate z_os z_rh * y) L := by fun_prop
    have h3 : ContinuousAt (fun y : ℝ => k / (hostPausedCapRate z_os z_rh * y)) L :=
      continuousAt_const.div h2 hne
    have h4 : ContinuousAt (fun y : ℝ => Real.log (k / (hostPausedCapRate z_os z_rh * y))) L :=
      h3.log hdiv_ne
    exact h1.add (Real.continuous_exp.continuousAt.comp
      ((h2.mul (h3.sub continuousAt_const)).sub (continuousAt_const.mul h4)))
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      (2 * komatsuTail z_rh * (1 + fpHostSwRateMean * (L + gap / ((n : ℝ) + 2)))
        + Real.exp ((hostPausedCapRate z_os z_rh * (L + gap / ((n : ℝ) + 2)))
            * (k / (hostPausedCapRate z_os z_rh * (L + gap / ((n : ℝ) + 2))) - 1)
          - k * Real.log (k / (hostPausedCapRate z_os z_rh * (L + gap / ((n : ℝ) + 2)))))))
      atTop (𝓝 (ENNReal.ofReal (2 * komatsuTail z_rh * (1 + fpHostSwRateMean * L)
        + Real.exp (Λ_cap * (k / Λ_cap - 1) - k * Real.log (k / Λ_cap))))) := by
    have h1 : Tendsto (fun n : ℕ => gap / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).const_mul gap
      rw [mul_zero] at h0
      refine h0.congr fun n => ?_; simp only [Function.comp_apply]; push_cast; ring
    have h2 : Tendsto (fun n : ℕ => L + gap / ((n : ℝ) + 2)) atTop (𝓝 L) := by
      simpa only [add_zero] using tendsto_const_nhds.add h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hcont_at.tendsto.comp h2)
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

end HostPausedAtXiOs

end Unisono.Solutions.Adaptive.Unified
