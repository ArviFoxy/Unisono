/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingGaugeFiber
public import Unisono.Spec.ShiftedPlayback
public import Unisono.Spec.Models.GenerativeLimit

/-!
# Measurable null sets, simultaneous integer jump counts, and wandering-clock bounds

Shared lower-bound infrastructure for `StreamingWorld`:

* **Measurable null sets on `Draw H R` (`exists_measurableNull_of_almostSurely`,
  `exists_measurableNull_of_compared`):** pushing the canonical prior onto the
  subtype `ShapedDraw m f := {d : Draw H R // d.Regular f ∧ d.Shaped f}` turns
  any `AlmostSurely m f p` property (and the `Compared` properties `F = τ.cost`,
  `τ.plays = playsSG`, `WithinStep`, `WithinBudget`) into a single measurable
  null set `N : Set (Draw H R)` with `P (D ⁻¹' N) = 0`, which transports across
  gauge shifts, time shifts, and disturbance resamplings.
* **Jointly measurable gauge shift (`Draw.gaugeShiftM`):** agrees identically
  with `Draw.gaugeShift` on every shaped draw and preserves `Draw.Shaped`.
* **Simultaneous integer `jitterCount` (`Prior.ae_jitterCount_int_all`):**
  by right-continuity and countable density of `ℚ`, almost every draw has
  `d.jitterCount i j t ∈ ℤ` simultaneously for all `i, j : H` and all `t : Time`.
* **Wandering-clock rate bounds (`Draw.Regular.captureAt_bounds`,
  `outAt_bounds`, `capture_unbounded`, `out_unbounded`, `asked_unbounded`),
  Zeno stall floor (`World.cost_ge_of_stalled_rates`), and wandering-clock skip
  accounting (`exists_time_paid_rates`).**
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf)

variable {H : Type} {R : ℕ}

/-! ## Pushing `Prior` onto `ShapedDraw` to extract measurable null sets -/

/-- A draw that is both regular and shaped for member `f`. -/
abbrev ShapedDraw (m : Told H R) (f : Member m) := {d : Draw H R // d.Regular f ∧ d.Shaped f}

private theorem iIndepFun_map_of_comp {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {φ : α → β} (hφ : Measurable φ)
    {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    {g : (i : ι) → β → γ i} (hg : ∀ i, Measurable (g i))
    (hind : iIndepFun (fun i a => g i (φ a)) μ) :
    iIndepFun g (μ.map φ) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, g i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi => hg i (hsets i hi)
  rw [Measure.map_apply hφ hmeas_inter]
  have hpre : φ ⁻¹' (⋂ i ∈ S, g i ⁻¹' sets i) = ⋂ i ∈ S, (fun a => g i (φ a)) ⁻¹' sets i := by
    ext a; simp
  rw [hpre, hind S hsets]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Measure.map_apply hφ (hg i (hsets i hi))]
  rfl

section ShapedSpace

variable [DecidableEq H]

/-- Embedding of the canonical product space into `ShapedDraw m f`. -/
def canonicalShaped (m : Told H R) (f : Member m) (y : ∀ p : Part H R, p.Coordinate) :
    ShapedDraw m f :=
  ⟨canonicalDraw f y, canonicalDraw_regular f y, (canonicalDraw_prior m f).shaped y⟩

theorem measurable_canonicalShaped (m : Told H R) (f : Member m) :
    Measurable (canonicalShaped m f) := by
  have hcan : Measurable (canonicalDraw (H := H) (R := R) f) := by
    have hcomp : canonicalDraw (H := H) (R := R) f
        = Draw.ofParts ∘ fun y (p : Part H R) => partMap f (refOrientation H) p (y p) := by
      funext y
      have hpe : (fun p : Part H R => partMap f (refOrientation H) p (y p))
          = (canonicalDraw f y).part (refOrientation H) :=
        funext fun p => (canonicalDraw_part f (refOrientation H) p y).symm
      rw [Function.comp_apply, hpe]
      exact (Draw.ofParts_eq (canonicalDraw f y) ((canonicalDraw_prior m f).split_swap y)).symm
    rw [hcomp]
    exact measurable_ofParts.comp
      (measurable_pi_iff.mpr fun p => (measurable_partMap f (refOrientation H) p).comp
        (measurable_pi_apply p))
  exact hcan.subtype_mk

/-- The pushforward probability measure on `ShapedDraw m f`. -/
def shapedMeasure (m : Told H R) (f : Member m) : Measure (ShapedDraw m f) :=
  (Measure.infinitePi (partLaw m f)).map (canonicalShaped m f)

instance shapedMeasure_prob (m : Told H R) (f : Member m) :
    IsProbabilityMeasure (shapedMeasure m f) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_canonicalShaped m f).aemeasurable).mpr
    inferInstance

/-- `Subtype.val : ShapedDraw m f → Draw H R` carries a valid `Prior m f`. -/
theorem shapedPrior (m : Told H R) (f : Member m) :
    Prior m f (shapedMeasure m f) (Subtype.val : ShapedDraw m f → Draw H R) := by
  set P₀ := Measure.infinitePi (partLaw m f)
  set φ := canonicalShaped m f
  have hφ : Measurable φ := measurable_canonicalShaped m f
  have hP₀ : Prior m f P₀ (canonicalDraw f) := canonicalDraw_prior m f
  have hlaw : ∀ {β : Type} [MeasurableSpace β] (g : Draw H R → β) {ν : Measure β},
      Measurable g → HasLaw (fun y => g (canonicalDraw f y)) ν P₀ →
        HasLaw (fun x : ShapedDraw m f => g x.1) ν (P₀.map φ) := by
    intro β _ g ν hg h
    exact ⟨(hg.comp measurable_subtypeVal).aemeasurable, by
      change Measure.map (g ∘ Subtype.val) (Measure.map φ P₀) = _
      rw [Measure.map_map (hg.comp measurable_subtypeVal) hφ]
      exact h.map_eq⟩
  have hgauss : ∀ (g : Draw H R → Time → ℝ),
      Measurable g →
      IsGaussianProcess (fun t y => g (canonicalDraw f y) t) P₀ →
        IsGaussianProcess (fun t (x : ShapedDraw m f) => g x.1 t) (P₀.map φ) := fun g hg hG => by
    refine ⟨fun I => ?_⟩
    have hI := hG.hasGaussianLaw I
    have hres : Measurable fun x : ShapedDraw m f => I.restrict (fun t => g x.1 t) :=
      measurable_pi_iff.mpr fun t => (measurable_pi_apply t.1).comp (hg.comp measurable_subtypeVal)
    refine ⟨hres.aemeasurable, ?_⟩
    change IsGaussian ((P₀.map φ).map (fun x : ShapedDraw m f => I.restrict (fun t => g x.1 t)))
    rw [Measure.map_map hres hφ]
    exact hI.isGaussian_map
  have hmean : ∀ (g : Draw H R → Time → ℝ) (hg : Measurable g) (t : Time),
      ∫ x : ShapedDraw m f, g x.1 t ∂(P₀.map φ)
        = ∫ y, g (canonicalDraw f y) t ∂P₀ := fun g hg t =>
    MeasureTheory.integral_map hφ.aemeasurable
      (((measurable_pi_apply t).comp (hg.comp measurable_subtypeVal)).aestronglyMeasurable)
  have hcov : ∀ (g : Draw H R → Time → ℝ) (hg : Measurable g) (s t : Time),
      cov[fun x : ShapedDraw m f => g x.1 s, fun x => g x.1 t; P₀.map φ]
        = cov[fun y => g (canonicalDraw f y) s, fun y => g (canonicalDraw f y) t; P₀] := fun g hg s t =>
    covariance_map_fun
      (((measurable_pi_apply s).comp (hg.comp measurable_subtypeVal)).aestronglyMeasurable)
      (((measurable_pi_apply t).comp (hg.comp measurable_subtypeVal)).aestronglyMeasurable)
      hφ.aemeasurable
  have hindepInc : ∀ (g : Draw H R → Time → ℝ) (hg : Measurable g),
      HasIndepIncrements (fun t y => g (canonicalDraw f y) t) P₀ →
        HasIndepIncrements (fun t (x : ShapedDraw m f) => g x.1 t) (P₀.map φ) := fun g hg hI n t ht =>
    iIndepFun_map_of_comp hφ
      (fun i => ((measurable_pi_apply (t (Fin.succ i))).comp (hg.comp measurable_subtypeVal)).sub
        ((measurable_pi_apply (t (Fin.castSucc i))).comp (hg.comp measurable_subtypeVal)))
      (hI n t ht)
  refine
    { prob := shapedMeasure_prob m f
      split_swap := fun x => x.2.2.split_swap
      split_mem := fun x => x.2.2.split_mem
      split_law := fun i j hij =>
        hlaw (fun d => d.split i j)
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_split))
          (hP₀.split_law i j hij)
      offset_law := fun h =>
        hlaw (fun d => d.offset h)
          ((measurable_pi_apply h).comp measurable_draw_offset) (hP₀.offset_law h)
      logRate_law := fun h =>
        hlaw (fun d => d.logRate h)
          ((measurable_pi_apply h).comp measurable_draw_logRate) (hP₀.logRate_law h)
      logRate_mem := fun x => x.2.2.logRate_mem
      wander_gaussian := fun h k =>
        hgauss (fun d => d.wander h k)
          ((measurable_pi_apply k).comp ((measurable_pi_apply h).comp measurable_draw_wander))
          (hP₀.wander_gaussian h k)
      wander_mean := fun h k t =>
        (hmean (fun d => d.wander h k)
          ((measurable_pi_apply k).comp ((measurable_pi_apply h).comp measurable_draw_wander)) t).trans
          (hP₀.wander_mean h k t)
      wander_covariance := fun h k s t =>
        (hcov (fun d => d.wander h k)
          ((measurable_pi_apply k).comp ((measurable_pi_apply h).comp measurable_draw_wander)) s t).trans
          (hP₀.wander_covariance h k s t)
      wander_continuous := fun x => x.2.2.wander_continuous
      deviceLogRate_law := fun x =>
        hlaw (fun d => d.deviceLogRate x)
          ((measurable_pi_apply x).comp measurable_draw_deviceLogRate) (hP₀.deviceLogRate_law x)
      deviceLogRate_mem := fun x => x.2.2.deviceLogRate_mem
      deviceWander_gaussian := fun x k =>
        hgauss (fun d => d.deviceWander x k)
          ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_draw_deviceWander))
          (hP₀.deviceWander_gaussian x k)
      deviceWander_mean := fun x k t =>
        (hmean (fun d => d.deviceWander x k)
          ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_draw_deviceWander)) t).trans
          (hP₀.deviceWander_mean x k t)
      deviceWander_covariance := fun x k s t =>
        (hcov (fun d => d.deviceWander x k)
          ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_draw_deviceWander)) s t).trans
          (hP₀.deviceWander_covariance x k s t)
      deviceWander_continuous := fun x => x.2.2.deviceWander_continuous
      reportError_gaussian := fun x =>
        hgauss (fun d => d.reportError x)
          ((measurable_pi_apply x).comp measurable_draw_reportError) (hP₀.reportError_gaussian x)
      reportError_mean := fun x t =>
        (hmean (fun d => d.reportError x)
          ((measurable_pi_apply x).comp measurable_draw_reportError) t).trans
          (hP₀.reportError_mean x t)
      reportError_covariance := fun x s t =>
        (hcov (fun d => d.reportError x)
          ((measurable_pi_apply x).comp measurable_draw_reportError) s t).trans
          (hP₀.reportError_covariance x s t)
      reportError_continuous := fun x => x.2.2.reportError_continuous
      reportQuant_law := fun x =>
        hlaw (fun d => d.reportQuant x)
          ((measurable_pi_apply x).comp measurable_draw_reportQuant) (hP₀.reportQuant_law x)
      reportQuant_mem := fun x => x.2.2.reportQuant_mem
      reportOutlier_law := fun x =>
        hlaw (fun d => d.reportOutlier x)
          ((measurable_pi_apply x).comp measurable_draw_reportOutlier) (hP₀.reportOutlier_law x)
      deviceJitter_law := fun x =>
        hlaw (fun d => d.deviceJitter x)
          ((measurable_pi_apply x).comp measurable_draw_deviceJitter) (hP₀.deviceJitter_law x)
      deviceJitter_nonneg := fun x => x.2.2.deviceJitter_nonneg
      txJitterCount_law := fun h =>
        { zero := fun x => x.2.2.txJitterCount_zero h
          monotone := fun x => x.2.2.txJitterCount_monotone h
          rightContinuous := fun x t => x.2.2.txJitterCount_right h t
          increments := hindepInc (fun d => d.txJitterCount h)
            ((measurable_pi_apply h).comp measurable_draw_txJitterCount)
            (hP₀.txJitterCount_law h).increments
          law := fun s t hst =>
            hlaw (fun d => d.txJitterCount h t - d.txJitterCount h s)
              (((measurable_pi_apply t).sub (measurable_pi_apply s)).comp
                ((measurable_pi_apply h).comp measurable_draw_txJitterCount))
              ((hP₀.txJitterCount_law h).law s t hst) }
      txJitterLevel_law := fun h =>
        hlaw (fun d => d.txJitterLevel h)
          ((measurable_pi_apply h).comp measurable_draw_txJitterLevel) (hP₀.txJitterLevel_law h)
      txJitterLevel_nonneg := fun x => x.2.2.txJitterLevel_nonneg
      rxJitterCount_law := fun h =>
        { zero := fun x => x.2.2.rxJitterCount_zero h
          monotone := fun x => x.2.2.rxJitterCount_monotone h
          rightContinuous := fun x t => x.2.2.rxJitterCount_right h t
          increments := hindepInc (fun d => d.rxJitterCount h)
            ((measurable_pi_apply h).comp measurable_draw_rxJitterCount)
            (hP₀.rxJitterCount_law h).increments
          law := fun s t hst =>
            hlaw (fun d => d.rxJitterCount h t - d.rxJitterCount h s)
              (((measurable_pi_apply t).sub (measurable_pi_apply s)).comp
                ((measurable_pi_apply h).comp measurable_draw_rxJitterCount))
              ((hP₀.rxJitterCount_law h).law s t hst) }
      rxJitterLevel_law := fun h =>
        hlaw (fun d => d.rxJitterLevel h)
          ((measurable_pi_apply h).comp measurable_draw_rxJitterLevel) (hP₀.rxJitterLevel_law h)
      rxJitterLevel_nonneg := fun x => x.2.2.rxJitterLevel_nonneg
      pktJitter_law := fun i j =>
        hlaw (fun d => d.pktJitter i j)
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_pktJitter))
          (hP₀.pktJitter_law i j)
      pktJitter_nonneg := fun x => x.2.2.pktJitter_nonneg
      jitterCount_law := fun i j =>
        { zero := fun x => x.2.2.jitterCount_zero i j
          monotone := fun x => x.2.2.jitterCount_monotone i j
          rightContinuous := fun x t => x.2.2.jitterCount_right i j t
          increments := hindepInc (fun d => d.jitterCount i j) ((measurable_pi_apply j).comp
              ((measurable_pi_apply i).comp measurable_draw_jitterCount))
            (hP₀.jitterCount_law i j).increments
          law := fun s t hst =>
            hlaw (fun d => d.jitterCount i j t - d.jitterCount i j s)
              (((measurable_pi_apply t).sub (measurable_pi_apply s)).comp
                ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_jitterCount)))
              ((hP₀.jitterCount_law i j).law s t hst) }
      jitterLevel_law := fun i j =>
        hlaw (fun d => d.jitterLevel i j)
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_jitterLevel))
          (hP₀.jitterLevel_law i j)
      jitterLevel_nonneg := fun x => x.2.2.jitterLevel_nonneg
      linkPaused_law := fun i j =>
        { zero := fun x => x.2.2.linkPaused_zero i j
          monotone := fun x => x.2.2.linkPaused_monotone i j
          rightContinuous := fun x t => x.2.2.linkPaused_right i j t
          increments := hindepInc (fun d => d.linkPaused i j) ((measurable_pi_apply j).comp
              ((measurable_pi_apply i).comp measurable_draw_linkPaused))
            (hP₀.linkPaused_law i j).increments
          law := fun s t hst =>
            hlaw (fun d => d.linkPaused i j t - d.linkPaused i j s)
              (((measurable_pi_apply t).sub (measurable_pi_apply s)).comp
                ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_linkPaused)))
              ((hP₀.linkPaused_law i j).law s t hst) }
      outage_law := fun i j =>
        { zero := fun x => x.2.2.outage_zero i j
          monotone := fun x => x.2.2.outage_monotone i j
          rightContinuous := fun x t => x.2.2.outage_right i j t
          increments := hindepInc (fun d => d.outage i j) ((measurable_pi_apply j).comp
              ((measurable_pi_apply i).comp measurable_draw_outage))
            (hP₀.outage_law i j).increments
          law := fun s t hst =>
            hlaw (fun d => d.outage i j t - d.outage i j s)
              (((measurable_pi_apply t).sub (measurable_pi_apply s)).comp
                ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_outage)))
              ((hP₀.outage_law i j).law s t hst) }
      dropped_law := fun i j q =>
        hlaw (fun d => d.dropped i j q)
          ((measurable_pi_apply q).comp ((measurable_pi_apply j).comp
            ((measurable_pi_apply i).comp measurable_draw_dropped))) (hP₀.dropped_law i j q)
      hostPaused_law := fun h =>
        { zero := fun x => x.2.2.hostPaused_zero h
          monotone := fun x => x.2.2.hostPaused_monotone h
          rightContinuous := fun x t => x.2.2.hostPaused_right h t
          increments := hindepInc (fun d => d.hostPaused h)
            ((measurable_pi_apply h).comp measurable_draw_hostPaused)
            (hP₀.hostPaused_law h).increments
          law := fun s t hst =>
            hlaw (fun d => d.hostPaused h t - d.hostPaused h s)
              (((measurable_pi_apply t).sub (measurable_pi_apply s)).comp
                ((measurable_pi_apply h).comp measurable_draw_hostPaused))
              ((hP₀.hostPaused_law h).law s t hst) }
      mediumStorm_law := fun h =>
        { zero := fun x => x.2.2.mediumStorm_zero h
          monotone := fun x => x.2.2.mediumStorm_monotone h
          rightContinuous := fun x t => x.2.2.mediumStorm_right h t
          increments := hindepInc (fun d => d.mediumStorm h)
            ((measurable_pi_apply h).comp measurable_draw_mediumStorm)
            (hP₀.mediumStorm_law h).increments
          law := fun s t hst =>
            hlaw (fun d => d.mediumStorm h t - d.mediumStorm h s)
              (((measurable_pi_apply t).sub (measurable_pi_apply s)).comp
                ((measurable_pi_apply h).comp measurable_draw_mediumStorm))
              ((hP₀.mediumStorm_law h).law s t hst) }
      stormLoss_law := fun i j =>
        { zero := fun x => x.2.2.stormLoss_zero i j
          monotone := fun x => x.2.2.stormLoss_monotone i j
          rightContinuous := fun x t => x.2.2.stormLoss_right i j t
          increments := hindepInc (fun d => d.stormLoss i j) ((measurable_pi_apply j).comp
              ((measurable_pi_apply i).comp measurable_draw_stormLoss))
            (hP₀.stormLoss_law i j).increments
          law := fun s t hst =>
            hlaw (fun d => d.stormLoss i j t - d.stormLoss i j s)
              (((measurable_pi_apply t).sub (measurable_pi_apply s)).comp
                ((measurable_pi_apply j).comp
                  ((measurable_pi_apply i).comp measurable_draw_stormLoss)))
              ((hP₀.stormLoss_law i j).law s t hst) }
      channelStorm_law :=
        { zero := fun x => x.2.2.channelStorm_zero
          monotone := fun x => x.2.2.channelStorm_monotone
          rightContinuous := fun x t => x.2.2.channelStorm_right t
          increments := hindepInc (fun d => d.channelStorm) measurable_draw_channelStorm
            hP₀.channelStorm_law.increments
          law := fun s t hst =>
            hlaw (fun d => d.channelStorm t - d.channelStorm s)
              (((measurable_pi_apply t).sub (measurable_pi_apply s)).comp
                measurable_draw_channelStorm)
              (hP₀.channelStorm_law.law s t hst) }
      independent := fun o =>
        iIndepFun_map_of_comp hφ (fun p => (measurable_part o p).comp measurable_subtypeVal)
          (hP₀.independent o) }

/-- **Any almost-sure world property yields a measurable null set on `Draw H R`**
outside which every regular shaped draw satisfies the property. -/
theorem exists_measurableNull_of_almostSurely [Countable H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {p : World H R → Prop} (hp : AlmostSurely m f p) :
    ∃ N : Set (Draw H R), MeasurableSet N ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R),
        Prior m f P D → P (D ⁻¹' N) = 0) ∧
      ∀ (d : Draw H R) (hr : d.Regular f), d.Shaped f → d ∉ N →
        p (drawWorld m f hex d hr) := by
  have hP := shapedPrior m f
  have hae := hp (ShapedDraw m f) (shapedMeasure m f) Subtype.val
    (fun x => drawWorld m f hex x.1 x.2.1) hP
    (fun x => drawWorld_builds m f hex x.1 x.2.1)
  rw [ae_iff] at hae
  obtain ⟨M', hsub, hM'm, hM'0⟩ := exists_measurable_superset_of_null hae
  rcases MeasurableSpace.measurableSet_comap.mp hM'm with ⟨N, hNm, hNpre⟩
  refine ⟨N, hNm, ?_, ?_⟩
  · intro Ω _ P D hD
    have hmap := hD.map_draw_eq hP
    rw [← Measure.map_apply_of_aemeasurable hD.aemeasurable hNm, hmap,
      Measure.map_apply_of_aemeasurable hP.aemeasurable hNm, hNpre]
    exact hM'0
  · intro d hr hs hdN
    by_contra hnot
    have hmem : (⟨d, hr, hs⟩ : ShapedDraw m f) ∈ M' := hsub hnot
    rw [← hNpre] at hmem
    exact hdN hmem

/-- **Measurable null set for a `Compared` solution:** given `hτ : Compared`,
there exist a measurable function `F : Draw H R → ℝ≥0∞` and a measurable null
set `N_bad : Set (Draw H R)` outside which every regular shaped draw satisfies
`τ.cost = F`, `τ.WithinStep`, and `τ.WithinBudget`. -/
theorem exists_measurableNull_of_compared [Countable H] {m : Told H R} {f : Member m}
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ (F : Draw H R → ℝ≥0∞) (N : Set (Draw H R)),
      Measurable F ∧ MeasurableSet N ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R),
        Prior m f P D → P (D ⁻¹' N) = 0) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R)
        (world : Ω → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ᵐ ω ∂P, τ.cost (world ω) lookahead c = F (D ω)) ∧
      ∀ (d : Draw H R) (hr : d.Regular f), d.Shaped f → d ∉ N →
        τ.cost (drawWorld m f hex d hr) lookahead c = F d
          ∧ τ.WithinStep (drawWorld m f hex d hr) lookahead u
          ∧ τ.WithinBudget (drawWorld m f hex d hr) lookahead m.messages m.frames := by
  obtain ⟨F, hFm, hFeq⟩ := hτ.measurable
  have hP := shapedPrior m f
  have hae_cost := hFeq (ShapedDraw m f) (shapedMeasure m f) Subtype.val
    (fun x => drawWorld m f hex x.1 x.2.1) hP
    (fun x => drawWorld_builds m f hex x.1 x.2.1)
  rw [ae_iff] at hae_cost
  obtain ⟨M₁, hsub₁, hM₁m, hM₁0⟩ := exists_measurable_superset_of_null hae_cost
  rcases MeasurableSpace.measurableSet_comap.mp hM₁m with ⟨N₁, hN₁m, hN₁pre⟩
  obtain ⟨N₂, hN₂m, hN₂0, hN₂ok⟩ := exists_measurableNull_of_almostSurely hex hτ.withinStep
  obtain ⟨N₃, hN₃m, hN₃0, hN₃ok⟩ := exists_measurableNull_of_almostSurely hex hτ.withinBudget
  refine ⟨F, N₁ ∪ N₂ ∪ N₃, hFm, (hN₁m.union hN₂m).union hN₃m, ?_, hFeq, ?_⟩
  · intro Ω _ P D hD
    have hN₁0 : P (D ⁻¹' N₁) = 0 := by
      have hmap := hD.map_draw_eq hP
      rw [← Measure.map_apply_of_aemeasurable hD.aemeasurable hN₁m, hmap,
        Measure.map_apply_of_aemeasurable hP.aemeasurable hN₁m, hN₁pre]
      exact hM₁0
    have hpre : D ⁻¹' (N₁ ∪ N₂ ∪ N₃) = (D ⁻¹' N₁ ∪ D ⁻¹' N₂) ∪ D ⁻¹' N₃ := rfl
    rw [hpre]
    exact measure_union_null (measure_union_null hN₁0 (hN₂0 Ω P D hD)) (hN₃0 Ω P D hD)
  · intro d hr hs hdN
    have hd1 : d ∉ N₁ := fun h => hdN (Or.inl (Or.inl h))
    have hd2 : d ∉ N₂ := fun h => hdN (Or.inl (Or.inr h))
    have hd3 : d ∉ N₃ := fun h => hdN (Or.inr h)
    refine ⟨?_, hN₂ok d hr hs hd2, hN₃ok d hr hs hd3⟩
    by_contra hne
    have hmem : (⟨d, hr, hs⟩ : ShapedDraw m f) ∈ M₁ := hsub₁ hne
    rw [← hN₁pre] at hmem
    exact hd1 hmem

end ShapedSpace

/-! ## Jointly measurable `gaugeShiftM` and preservation of `Draw.Shaped` -/

/-- Jointly measurable version of `Draw.gaugeShift`. -/
def Draw.gaugeShiftM (m : Told H R) (f : Member m) (Δ : H → ℝ) (d : Draw H R) : Draw H R :=
  let d₁ := d.shiftByM m (fun h => -Δ h)
  { d₁ with
    split := fun i j => d.split i j + (Δ j - Δ i) / f.roundTrip i j
    offset := fun h => d.offset h + d.clockAdvanceAtM f h (-Δ h) }

theorem measurable_gaugeShiftM (m : Told H R) (f : Member m) :
    Measurable fun p : Draw H R × (H → ℝ) => p.1.gaugeShiftM m f p.2 := by
  have hneg : Measurable fun p : Draw H R × (H → ℝ) => fun h : H => -p.2 h :=
    measurable_pi_iff.mpr fun h => measurable_neg.comp ((measurable_pi_apply h).comp measurable_snd)
  have harg_sh : Measurable fun p : Draw H R × (H → ℝ) => (p.1, fun h : H => -p.2 h) :=
    measurable_fst.prodMk hneg
  have hsh := (measurable_shiftByM m).comp harg_sh
  refine measurable_draw ?_ ?_
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).logRate
        exact measurable_draw_logRate.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).wander
        exact measurable_draw_wander.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).deviceLogRate
        exact measurable_draw_deviceLogRate.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).deviceWander
        exact measurable_draw_deviceWander.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).reportError
        exact measurable_draw_reportError.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).deviceJitter
        exact measurable_draw_deviceJitter.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).jitterCount
        exact measurable_draw_jitterCount.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).jitterLevel
        exact measurable_draw_jitterLevel.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).linkPaused
        exact measurable_draw_linkPaused.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).outage
        exact measurable_draw_outage.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).dropped
        exact measurable_draw_dropped.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).hostPaused
        exact measurable_draw_hostPaused.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).reportQuant
        exact measurable_draw_reportQuant.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).reportOutlier
        exact measurable_draw_reportOutlier.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).txJitterCount
        exact measurable_draw_txJitterCount.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).txJitterLevel
        exact measurable_draw_txJitterLevel.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).rxJitterCount
        exact measurable_draw_rxJitterCount.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).rxJitterLevel
        exact measurable_draw_rxJitterLevel.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) => (p.1.shiftByM m (fun h => -p.2 h)).pktJitter
        exact measurable_draw_pktJitter.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).mediumStorm
        exact measurable_draw_mediumStorm.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).stormLoss
        exact measurable_draw_stormLoss.comp hsh)
    (by change Measurable fun p : Draw H R × (H → ℝ) =>
          (p.1.shiftByM m (fun h => -p.2 h)).channelStorm
        exact measurable_draw_channelStorm.comp hsh)
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    have hsp : Measurable fun p : Draw H R × (H → ℝ) => p.1.split i j :=
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_split)).comp measurable_fst
    have hdi : Measurable fun p : Draw H R × (H → ℝ) => p.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have hdj : Measurable fun p : Draw H R × (H → ℝ) => p.2 j :=
      (measurable_pi_apply j).comp measurable_snd
    exact hsp.add ((hdj.sub hdi).div_const (f.roundTrip i j))
  · refine measurable_pi_iff.mpr fun h => ?_
    have hoff : Measurable fun p : Draw H R × (H → ℝ) => p.1.offset h :=
      ((measurable_pi_apply h).comp measurable_draw_offset).comp measurable_fst
    have hdh : Measurable fun p : Draw H R × (H → ℝ) => -p.2 h :=
      measurable_neg.comp ((measurable_pi_apply h).comp measurable_snd)
    have harg := measurable_fst.prodMk hdh
    have hca := (measurable_clockAdvanceAtM f h).comp harg
    exact hoff.add hca

theorem Draw.gaugeShiftM_eq_gaugeShift {m : Told H R} {f : Member m} {d : Draw H R}
    (hs : d.Shaped f) (Δ : H → ℝ) :
    d.gaugeShiftM m f Δ = d.gaugeShift m f Δ := by
  have hsh := Draw.shiftByM_eq_shiftBy (m := m) (d := d) (fun h => -Δ h)
    hs.wander_continuous hs.deviceWander_continuous hs.reportError_continuous
    hs.jitterCount_right hs.linkPaused_right hs.outage_right hs.hostPaused_right
    hs.txJitterCount_right hs.rxJitterCount_right hs.mediumStorm_right hs.stormLoss_right
    hs.channelStorm_right
  have hoff : (fun h => d.offset h + d.clockAdvanceAtM f h (-Δ h))
      = fun h => d.offset h + d.offsetShift f h (Δ h) := by
    funext h
    rw [Draw.clockAdvanceAtM_eq_offsetShift hs.wander_continuous h (Δ h)]
  unfold Draw.gaugeShiftM Draw.gaugeShift
  dsimp only
  rw [hsh, hoff]

/-- `gaugeShift` preserves `Draw.Shaped` whenever the shifted splits stay in `(0, 1)`. -/
theorem Draw.Shaped.gaugeShift {m : Told H R} {f : Member m} {d : Draw H R}
    (hs : d.Shaped f) (Δ : H → ℝ)
    (hsplit : ∀ i j, d.split i j + (Δ j - Δ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1) :
    (d.gaugeShift m f Δ).Shaped f := by
  have hright : ∀ (X : Time → ℝ) (c : ℝ),
      (∀ t, ContinuousWithinAt X (Set.Ici t) t) →
      ∀ t, ContinuousWithinAt (fun u => X (u + c) - X c) (Set.Ici t) t := fun X c hX t => by
    have hmaps : Set.MapsTo (fun u : ℝ => u + c) (Set.Ici t) (Set.Ici (t + c)) := fun u hu => by
      simp only [Set.mem_Ici] at hu ⊢; linarith
    have hcont_add : ContinuousWithinAt (fun u : ℝ => u + c) (Set.Ici t) t :=
      (continuous_id.add continuous_const).continuousWithinAt
    have hcomp : ContinuousWithinAt (fun u : ℝ => X (u + c)) (Set.Ici t) t :=
      ContinuousWithinAt.comp (g := X) (f := fun u => u + c) (hX (t + c)) hcont_add hmaps
    exact hcomp.sub continuousWithinAt_const
  exact
    { split_swap := fun i j => by
        dsimp only [Draw.gaugeShift]
        rw [f.roundTrip_symm j i]
        have hsw := hs.split_swap i j
        have hneg : (Δ i - Δ j) / f.roundTrip i j = -((Δ j - Δ i) / f.roundTrip i j) := by ring
        linarith
      split_mem := hsplit
      logRate_mem := hs.logRate_mem
      wander_continuous := fun h k =>
        (hs.wander_continuous h k).comp (continuous_id.add continuous_const)
      deviceLogRate_mem := hs.deviceLogRate_mem
      deviceWander_continuous := fun x k =>
        (hs.deviceWander_continuous x k).comp (continuous_id.add continuous_const)
      reportError_continuous := fun x =>
        (hs.reportError_continuous x).comp (continuous_id.add continuous_const)
      reportQuant_mem := hs.reportQuant_mem
      deviceJitter_nonneg := hs.deviceJitter_nonneg
      txJitterLevel_nonneg := fun h n => hs.txJitterLevel_nonneg h _
      txJitterCount_zero := fun h => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      txJitterCount_monotone := fun h a b hab => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.txJitterCount_monotone h (by linarith)) _
      txJitterCount_right := fun h t => hright (d.txJitterCount h) (-Δ h) (hs.txJitterCount_right h) t
      rxJitterLevel_nonneg := fun h n => hs.rxJitterLevel_nonneg h _
      rxJitterCount_zero := fun h => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      rxJitterCount_monotone := fun h a b hab => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.rxJitterCount_monotone h (by linarith)) _
      rxJitterCount_right := fun h t => hright (d.rxJitterCount h) (-Δ h) (hs.rxJitterCount_right h) t
      pktJitter_nonneg := hs.pktJitter_nonneg
      jitterLevel_nonneg := fun i j n => hs.jitterLevel_nonneg i j _
      jitterCount_zero := fun i j => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      jitterCount_monotone := fun i j a b hab => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.jitterCount_monotone i j (by linarith)) _
      jitterCount_right := fun i j t => hright (d.jitterCount i j) (-Δ i) (hs.jitterCount_right i j) t
      linkPaused_zero := fun i j => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      linkPaused_monotone := fun i j a b hab => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.linkPaused_monotone i j (by linarith)) _
      linkPaused_right := fun i j t => hright (d.linkPaused i j) (-Δ i) (hs.linkPaused_right i j) t
      outage_zero := fun i j => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      outage_monotone := fun i j a b hab => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.outage_monotone i j (by linarith)) _
      outage_right := fun i j t => hright (d.outage i j) (-Δ i) (hs.outage_right i j) t
      hostPaused_zero := fun h => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      hostPaused_monotone := fun h a b hab => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.hostPaused_monotone h (by linarith)) _
      hostPaused_right := fun h t => hright (d.hostPaused h) (-Δ h) (hs.hostPaused_right h) t
      mediumStorm_zero := fun h => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      mediumStorm_monotone := fun h a b hab => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.mediumStorm_monotone h (by linarith)) _
      mediumStorm_right := fun h t =>
        hright (d.mediumStorm h) (-Δ h) (hs.mediumStorm_right h) t
      stormLoss_zero := fun i j => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      stormLoss_monotone := fun i j a b hab => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.stormLoss_monotone i j (by linarith)) _
      stormLoss_right := fun i j t =>
        hright (d.stormLoss i j) (-Δ i) (hs.stormLoss_right i j) t
      channelStorm_zero := by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        simp
      channelStorm_monotone := fun a b hab => by
        dsimp only [Draw.gaugeShift, Draw.shiftBy, Draw.shiftIndep, Draw.shiftJitterLevels]
        exact sub_le_sub_right (hs.channelStorm_monotone (by linarith)) _
      channelStorm_right := fun t =>
        hright d.channelStorm (-Δ m.sender) hs.channelStorm_right t }

/-! ## Simultaneous integer values of `jitterCount` everywhere -/

private theorem ae_int_all_of_episodePath {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} {X : Time → Ω → ℝ}
    (hX : IsEpisodePath r (Measure.dirac 1) X P) :
    ∀ᵐ ω ∂P, ∀ t : Time, ∃ k : ℤ, X t ω = (k : ℝ) := by
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∃ k : ℤ, X (q : ℝ) ω = (k : ℝ) :=
    ae_all_iff.mpr fun q => hX.ae_int_at_dirac_one (q : ℝ)
  filter_upwards [hrat] with ω hω t
  have hrc := hX.rightContinuous ω t
  have hlim : Tendsto (fun n : ℕ => X (GenerativeWorld.ratAfter n t : ℝ) ω)
      atTop (𝓝 (X t ω)) :=
    hrc.tendsto.comp (GenerativeWorld.tendsto_ratAfter t)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := hω (GenerativeWorld.ratAfter N t)
  refine ⟨k, ?_⟩
  by_contra hne
  set y := X t ω
  have hpos : 0 < |y - (k : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨M, hM⟩ := hlim (min (1 / 2) |y - (k : ℝ)|) (lt_min (by norm_num) hpos)
  set n := max N M
  obtain ⟨k', hk'⟩ := hω (GenerativeWorld.ratAfter n t)
  have h1 : |(k' : ℝ) - y| < 1 / 2 := by
    have := hN n (le_max_left N M)
    rwa [Real.dist_eq, hk'] at this
  have h2 : |(k : ℝ) - y| < 1 / 2 := by
    have := hN N le_rfl
    rwa [Real.dist_eq, hk] at this
  have hdiff : |(k' : ℝ) - (k : ℝ)| < 1 := by
    have htri : |(k' : ℝ) - (k : ℝ)| ≤ |(k' : ℝ) - y| + |(k : ℝ) - y| := by
      have : (k' : ℝ) - (k : ℝ) = ((k' : ℝ) - y) - ((k : ℝ) - y) := by ring
      rw [this]; exact abs_sub _ _
    linarith
  have hk_eq : k' = k := by
    have habs : ((|k' - k| : ℤ) : ℝ) < 1 := by exact_mod_cast hdiff
    have hint : |k' - k| < 1 := by exact_mod_cast habs
    have ⟨hlo, hhi⟩ := abs_lt.mp hint
    omega
  have h3 : |(k' : ℝ) - y| < |y - (k : ℝ)| := by
    have := hM n (le_max_right N M)
    rw [Real.dist_eq, hk'] at this
    exact lt_of_lt_of_le this (min_le_right _ _)
  rw [hk_eq, abs_sub_comm] at h3
  exact lt_irrefl _ h3

/-- Almost surely, every link's `jitterCount` takes integer values simultaneously
at EVERY true time `t : Time` (not merely at a single fixed `t`). -/
theorem Prior.ae_jitterCount_int_all [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) :
    ∀ᵐ ω ∂P, ∀ i j (t : Time), ∃ k : ℤ, (D ω).jitterCount i j t = (k : ℝ) := by
  have _ := hD.prob
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    ae_int_all_of_episodePath (hD.jitterCount_law i j)

/-- Almost surely, every host's `txJitterCount` takes integer values simultaneously
at EVERY true time `t : Time`. -/
theorem Prior.ae_txJitterCount_int_all [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) :
    ∀ᵐ ω ∂P, ∀ h (t : Time), ∃ k : ℤ, (D ω).txJitterCount h t = (k : ℝ) := by
  have _ := hD.prob
  exact ae_all_iff.mpr fun h => ae_int_all_of_episodePath (hD.txJitterCount_law h)

/-- Almost surely, every host's `rxJitterCount` takes integer values simultaneously
at EVERY true time `t : Time`. -/
theorem Prior.ae_rxJitterCount_int_all [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) :
    ∀ᵐ ω ∂P, ∀ h (t : Time), ∃ k : ℤ, (D ω).rxJitterCount h t = (k : ℝ) := by
  have _ := hD.prob
  exact ae_all_iff.mpr fun h => ae_int_all_of_episodePath (hD.rxJitterCount_law h)

/-! ## Wandering-clock deterministic rate bounds -/

namespace Draw.Regular

variable {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
include hd

theorem captureAt_bounds (n : ℕ) :
    d.captureAt f 0 + (n : ℝ) / (m.rate * Real.exp m.clockTolerance) ≤ d.captureAt f n
      ∧ d.captureAt f n ≤ d.captureAt f 0 + (n : ℝ) / (m.rate * Real.exp (-m.clockTolerance)) := by
  have h := hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
    (a := 0) (b := (n : ℝ) / m.rate) (div_nonneg (Nat.cast_nonneg n) m.rate_pos.le)
  have h0 : d.deviceTime f none (d.timeOf f m.sender f.captureStart) 0 = d.captureAt f 0 := by
    simp [Draw.captureAt]
  rw [sub_zero, h0] at h
  have h1 : Real.exp (-m.clockTolerance) * ((n : ℝ) / m.rate)
      = (n : ℝ) / (m.rate * Real.exp m.clockTolerance) := by
    rw [Real.exp_neg]; field_simp
  have h2 : Real.exp m.clockTolerance * ((n : ℝ) / m.rate)
      = (n : ℝ) / (m.rate * Real.exp (-m.clockTolerance)) := by
    rw [Real.exp_neg]; field_simp
  rw [h1, h2] at h
  change _ ≤ d.captureAt f n - d.captureAt f 0 ∧ d.captureAt f n - d.captureAt f 0 ≤ _ at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem outAt_bounds (r : Fin R) (k : ℕ) :
    d.outAt f r 0 + (k : ℝ) / (m.rate * Real.exp m.clockTolerance) ≤ d.outAt f r k
      ∧ d.outAt f r k ≤ d.outAt f r 0 + (k : ℝ) / (m.rate * Real.exp (-m.clockTolerance)) := by
  have h := hd.deviceTime_sub_bounds (some (m.device r))
    (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
    (a := 0) (b := (k : ℝ) / m.rate) (div_nonneg (Nat.cast_nonneg k) m.rate_pos.le)
  have h0 : d.deviceTime f (some (m.device r))
      (d.timeOf f (m.host r) (f.speakerStart (m.device r))) 0 = d.outAt f r 0 := by
    simp [Draw.outAt]
  rw [sub_zero, h0] at h
  have h1 : Real.exp (-m.clockTolerance) * ((k : ℝ) / m.rate)
      = (k : ℝ) / (m.rate * Real.exp m.clockTolerance) := by
    rw [Real.exp_neg]; field_simp
  have h2 : Real.exp m.clockTolerance * ((k : ℝ) / m.rate)
      = (k : ℝ) / (m.rate * Real.exp (-m.clockTolerance)) := by
    rw [Real.exp_neg]; field_simp
  rw [h1, h2] at h
  change _ ≤ d.outAt f r k - d.outAt f r 0 ∧ d.outAt f r k - d.outAt f r 0 ≤ _ at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem capture_unbounded (T : Time) : ∃ n : ℕ, T ≤ d.captureAt f n := by
  have hρ : 0 < m.rate * Real.exp m.clockTolerance :=
    mul_pos m.rate_pos (Real.exp_pos _)
  obtain ⟨n, hn⟩ := exists_nat_ge ((T - d.captureAt f 0) * (m.rate * Real.exp m.clockTolerance))
  refine ⟨n, ?_⟩
  have h1 := (hd.captureAt_bounds n).1
  have h2 : T - d.captureAt f 0 ≤ (n : ℝ) / (m.rate * Real.exp m.clockTolerance) :=
    (le_div_iff₀ hρ).mpr hn
  linarith

theorem out_unbounded (r : Fin R) (T : Time) : ∃ k : ℕ, T ≤ d.outAt f r k := by
  have hρ : 0 < m.rate * Real.exp m.clockTolerance :=
    mul_pos m.rate_pos (Real.exp_pos _)
  obtain ⟨k, hk⟩ := exists_nat_ge ((T - d.outAt f r 0) * (m.rate * Real.exp m.clockTolerance))
  refine ⟨k, ?_⟩
  have h1 := (hd.outAt_bounds r k).1
  have h2 : T - d.outAt f r 0 ≤ (k : ℝ) / (m.rate * Real.exp m.clockTolerance) :=
    (le_div_iff₀ hρ).mpr hk
  linarith

theorem asked_unbounded (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (r : Fin R) (T : Time) :
    ∃ b : ℕ, T < ((drawWorld m f hex d hd).speaker r).asked b := by
  have hρ : 0 < m.rate * Real.exp m.clockTolerance :=
    mul_pos m.rate_pos (Real.exp_pos _)
  obtain ⟨b, hb⟩ := exists_nat_gt
    ((T + Real.exp m.clockTolerance * m.speakerLead r - d.outAt f r 0)
      * (m.rate * Real.exp m.clockTolerance))
  refine ⟨b, ?_⟩
  have hreq_le : d.requestAt f r b ≤ ((drawWorld m f hex d hd).speaker r).asked b := by
    have h1 : d.requestAt f r b ≤ d.requestAt f r b + d.deviceJitter (some (m.device r)) b := by
      linarith [hd.deviceJitter_nonneg (some (m.device r)) b]
    have h2 := le_fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter (some (m.device r)) b') b
    have h3 := GenerativeWorld.le_handledAt (hd.hostPaused_tame (m.host r))
      (hd.hostPaused_monotone (m.host r))
      (fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter (some (m.device r)) b') b)
    exact h1.trans (h2.trans h3)
  have hlead := (hd.outAt_sub_requestAt_bounds r b).2
  have hout := (hd.outAt_bounds r (b * m.devBlockSize (some (m.device r)))).1
  have hbs : (b : ℝ) ≤ ((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right b (m.devBlockSize_pos (some (m.device r)))
  have hdiv : (b : ℝ) / (m.rate * Real.exp m.clockTolerance)
      ≤ ((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / (m.rate * Real.exp m.clockTolerance) :=
    div_le_div_of_nonneg_right hbs hρ.le
  have hlt : T + Real.exp m.clockTolerance * m.speakerLead r - d.outAt f r 0
      < (b : ℝ) / (m.rate * Real.exp m.clockTolerance) := by
    rwa [lt_div_iff₀ hρ]
  linarith

end Draw.Regular

/-! ## Wandering-clock Zeno stall floor -/

/-- **A playback that eventually stops playing pays at least `c.missed * ρ_lo`**
even when playback device clocks wander, provided every output sample `k` leaves
by `o r + k / ρ_lo`. -/
theorem World.cost_ge_of_eventually_none_rates (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) (hR : 0 < R) {ρ_lo : ℝ} (hρ : 0 < ρ_lo) (o : Fin R → ℝ)
    (hout_ub : ∀ r k, (w.speaker r).out k ≤ o r + (k : ℝ) / ρ_lo)
    (hout_unb : ∀ r (T : Time), ∃ k, T ≤ (w.speaker r).out k)
    (hnone : ∀ r, ∃ K₀, ∀ k, K₀ ≤ k → plays r k = none) :
    ENNReal.ofReal ((c.missed : ℝ) * ρ_lo) ≤ w.cost plays c := by
  classical
  choose K₀ hK₀ using hnone
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hRne : (R : ℝ≥0∞) ≠ 0 := by positivity
  let C : ℝ := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    (fun r : Fin R => ρ_lo * |o r| + (K₀ r : ℝ) + 1)
  have hC0 : 0 ≤ C := by
    have h0 : 0 ≤ ρ_lo * |o ⟨0, hR⟩| + (K₀ ⟨0, hR⟩ : ℝ) + 1 := by positivity
    exact h0.trans (Finset.le_sup' (f := fun r : Fin R => ρ_lo * |o r| + (K₀ r : ℝ) + 1)
      (Finset.mem_univ ⟨0, hR⟩))
  have hlower : ∀ T : Time, 0 < T →
      ENNReal.ofReal ((c.missed : ℝ) * (ρ_lo - C / T))
        ≤ ((c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T)
            / ENNReal.ofReal T := by
    intro T hT
    rw [w.accruedOutputs_eq_sum _ (fun r => hout_unb r T)]
    have hspeaker : ∀ r : Fin R,
        ENNReal.ofReal (ρ_lo * T - C)
          ≤ ∑ k ∈ Finset.range (Nat.find (hout_unb r T)), (missedAt (plays r) k : ℝ≥0∞) := by
      intro r
      set K := Nat.find (hout_unb r T)
      have hTK : T ≤ o r + (K : ℝ) / ρ_lo := (Nat.find_spec (hout_unb r T)).trans (hout_ub r K)
      have hKge : ρ_lo * (T - o r) ≤ (K : ℝ) := by
        have : T - o r ≤ (K : ℝ) / ρ_lo := by linarith
        rwa [le_div_iff₀ hρ, mul_comm] at this
      have hCr : ρ_lo * |o r| + (K₀ r : ℝ) + 1 ≤ C :=
        Finset.le_sup' (f := fun r : Fin R => ρ_lo * |o r| + (K₀ r : ℝ) + 1) (Finset.mem_univ r)
      have hor : o r ≤ |o r| := le_abs_self _
      have hKsub : ρ_lo * T - C ≤ ((K - K₀ r : ℕ) : ℝ) := by
        by_cases hle : K₀ r ≤ K
        · rw [Nat.cast_sub hle]
          have : ρ_lo * o r ≤ ρ_lo * |o r| := mul_le_mul_of_nonneg_left hor hρ.le
          linarith
        · have hKlt : (K : ℝ) < (K₀ r : ℝ) := by exact_mod_cast not_le.mp hle
          have : ρ_lo * o r ≤ ρ_lo * |o r| := mul_le_mul_of_nonneg_left hor hρ.le
          have h0 : (0 : ℝ) ≤ ((K - K₀ r : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
      calc ENNReal.ofReal (ρ_lo * T - C)
          ≤ ENNReal.ofReal ((K - K₀ r : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal hKsub
        _ = ((K - K₀ r : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
        _ = ∑ k ∈ Finset.Ico (K₀ r) K, (1 : ℝ≥0∞) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        _ = ∑ k ∈ Finset.Ico (K₀ r) K, (missedAt (plays r) k : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [missedAt_of_none (hK₀ r k (Finset.mem_Ico.mp hk).1), Nat.cast_one]
        _ ≤ ∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ≥0∞) := by
            refine Finset.sum_le_sum_of_subset fun k hk => ?_
            exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have hsum : (R : ℝ≥0∞) * ENNReal.ofReal (ρ_lo * T - C)
        ≤ ∑ r : Fin R, ∑ k ∈ Finset.range (Nat.find (hout_unb r T)),
            (missedAt (plays r) k : ℝ≥0∞) := by
      calc (R : ℝ≥0∞) * ENNReal.ofReal (ρ_lo * T - C)
          = ∑ _ : Fin R, ENNReal.ofReal (ρ_lo * T - C) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun r _ => hspeaker r
    have havg : ENNReal.ofReal (ρ_lo * T - C)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑ k ∈ Finset.range (Nat.find (hout_unb r T)),
            (missedAt (plays r) k : ℝ≥0∞) := by
      calc ENNReal.ofReal (ρ_lo * T - C)
          = (R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * ENNReal.ofReal (ρ_lo * T - C)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hRne (by simp), one_mul]
        _ ≤ _ := mul_le_mul_right hsum _
    have hmul : ENNReal.ofReal ((c.missed : ℝ) * (ρ_lo * T - C))
        ≤ (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ∑ k ∈ Finset.range (Nat.find (hout_unb r T)), (missedAt (plays r) k : ℝ≥0∞)) := by
      rw [ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul_right havg _
    have hdiv : ENNReal.ofReal ((c.missed : ℝ) * (ρ_lo - C / T))
        = ENNReal.ofReal ((c.missed : ℝ) * (ρ_lo * T - C)) / ENNReal.ofReal T := by
      rw [← ENNReal.ofReal_div_of_pos hT]
      congr 1
      field_simp [hT.ne']
    rw [hdiv]
    exact ENNReal.div_le_div_right hmul _
  have hlim : Tendsto (fun T : Time => ENNReal.ofReal ((c.missed : ℝ) * (ρ_lo - C / T)))
      atTop (𝓝 (ENNReal.ofReal ((c.missed : ℝ) * ρ_lo))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hCdiv : Tendsto (fun T : Time => C / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub hCdiv)
  have h1 : ENNReal.ofReal ((c.missed : ℝ) * ρ_lo)
      ≤ longRun (fun T => (c.missed : ℝ≥0∞)
          * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T) := by
    unfold longRun
    rw [← hlim.limsup_eq]
    refine Filter.limsup_le_limsup ?_
      (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
      (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    filter_upwards [eventually_gt_atTop (0 : Time)] with T hT
    exact hlower T hT
  refine h1.trans ?_
  unfold World.cost longRun
  refine Filter.limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
    (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
    (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
  exact le_add_right le_add_self

/-- **Stalled-run floor for wandering-clock worlds:** if a solution stops making
progress in `w`, its cost is at least `c.missed * ρ_lo`. -/
theorem Solution.cost_ge_of_stalled_rates [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+) (c : Weights)
    (hR : 0 < R) {ρ_lo : ℝ} (hρ : 0 < ρ_lo) (o : Fin R → ℝ)
    (hout_ub : ∀ r k, (w.speaker r).out k ≤ o r + (k : ℝ) / ρ_lo)
    (hout_unb : ∀ r (T : Time), ∃ k, T ≤ (w.speaker r).out k)
    (hasked : ∀ r (T : Time), ∃ b, T < (w.speaker r).asked b)
    (hno : ¬ ∀ T : Time, ∃ n, T < σ.eventTime w lookahead n) :
    ENNReal.ofReal ((c.missed : ℝ) * ρ_lo) ≤ σ.cost w lookahead c := by
  push Not at hno
  obtain ⟨T, hT⟩ := hno
  refine World.cost_ge_of_eventually_none_rates w (σ.plays w lookahead) c hR hρ o hout_ub hout_unb fun r => ?_
  obtain ⟨b₀, hb₀⟩ := hasked r T
  exact ⟨(w.speaker r).first b₀, fun k hk => σ.plays_eq_none_of_stalled w lookahead hT r hb₀ hk⟩

/-! ## Wandering-clock skip accounting (`exists_time_paid_rates`) -/

/-- **Wandering-clock generalization of `Skips.exists_time_paid`:**
when captured frames arrive at rate at most `ρ_hi` (`F T ≤ ρ_hi * T + a`) and
output samples leave at rate at least `ρ_lo` (`ρ_lo * T - a ≤ K r T`), a per-frame
unplayed penalty `w_f ≥ 0` is paid for by a single missed-sample stream weighted
by `π ≥ 0` whenever `6 * w_f * ρ_hi ≤ π * s * ρ_lo` (i.e.
`6 * (w_f * ρ_lo) * (ρ_hi / ρ_lo ^ 2) ≤ π * s`). -/
theorem exists_time_paid_rates {R : ℕ} {ρ_lo ρ_hi s a π w_f : ℝ}
    (hρlo : 0 < ρ_lo) (hρle : ρ_lo ≤ ρ_hi) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (ha : 0 ≤ a) (hπ0 : 0 ≤ π) (hw0 : 0 ≤ w_f)
    (Ψ Q : Fin R → ℕ → ℕ) (c₀ : Fin R → ℕ)
    (hΨle : ∀ r N, Ψ r N ≤ N)
    (hpay : ∀ r (K N : ℕ), (N : ℝ) ≤ s * K - 3 * (Q r (K + 1) : ℝ) →
      Ψ r N ≤ c₀ r + 3 * Q r (K + 1))
    (hbudget : 6 * w_f * ρ_hi ≤ π * s * ρ_lo)
    (F : ℝ → ℕ) (K : Fin R → ℝ → ℕ)
    (hF : ∀ T, 0 ≤ T → (F T : ℝ) ≤ ρ_hi * T + a)
    (hK : ∀ r T, 0 ≤ T → ρ_lo * T - a ≤ K r T)
    {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ) :
    ∃ T, T₀ ≤ T ∧
      w_f * ∑ r, (Ψ r (F T) : ℝ) - π * ∑ r, (Q r (K r T) : ℝ) ≤ ε * T := by
  by_contra hcon
  push Not at hcon
  have hρhi : 0 < ρ_hi := lt_of_lt_of_le hρlo hρle
  let γ : ℝ := (s / 2) * (ρ_lo / ρ_hi)
  have hγpos : 0 < γ := by positivity
  have hγle : γ ≤ 1 / 2 := by
    calc γ = (s / 2) * (ρ_lo / ρ_hi) := rfl
      _ ≤ (1 / 2) * 1 := mul_le_mul (by linarith) ((div_le_one hρhi).mpr hρle) (by positivity) (by positivity)
      _ = 1 / 2 := mul_one _
  have hγlt1 : γ < 1 := by linarith
  let κ : ℝ := w_f / γ
  have hκ0 : 0 ≤ κ := div_nonneg hw0 hγpos.le
  have hκle : κ ≤ π / 3 := by
    rw [div_le_iff₀ hγpos]
    have hγmul : (π / 3) * γ = (π * s * ρ_lo) / (6 * ρ_hi) := by
      simp only [γ]; ring
    rw [hγmul, le_div_iff₀ (by positivity)]
    linarith
  let c₁ : ℝ := s * a + s + a
  have hc₁ : 0 ≤ c₁ := by positivity
  let C : Fin R → ℝ := fun r => (π / 3) * ((c₀ r : ℝ) + c₁) + κ * a
  have hspeaker : ∀ r T, (a + 1) / ρ_lo ≤ T →
      κ * (Ψ r (F (γ * T)) : ℝ) - C r ≤ π * (Q r (K r T) : ℝ) := by
    intro r T hT
    have hρT : a + 1 ≤ ρ_lo * T := by
      rw [div_le_iff₀ hρlo] at hT; linarith
    have hT0 : 0 ≤ T := by
      by_contra hneg
      have : ρ_lo * T < 0 := mul_neg_of_pos_of_neg hρlo (not_le.mp hneg)
      linarith
    have hKr := hK r T hT0
    have hKge1 : 1 ≤ K r T := by
      have : (1 : ℝ) ≤ (K r T : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = K r T := ⟨K r T - 1, by omega⟩
    have hqeq : Q r (m + 1) = Q r (K r T) := congrArg (Q r) hm
    have hmlow : ρ_lo * T - a - 1 ≤ (m : ℝ) := by
      have hcast : ((m + 1 : ℕ) : ℝ) = (K r T : ℝ) := by rw [hm]
      push_cast at hcast; linarith
    have hNup : (F (γ * T) : ℝ) ≤ ρ_hi * (γ * T) + a := hF _ (by positivity)
    have hρhiγ : ρ_hi * (γ * T) = (s / 2) * ρ_lo * T := by
      simp only [γ]; field_simp [hρhi.ne']
    rw [hρhiγ] at hNup
    have hΨN : (Ψ r (F (γ * T)) : ℝ) ≤ F (γ * T) := by exact_mod_cast hΨle r _
    have hΨ0 : (0 : ℝ) ≤ Ψ r (F (γ * T)) := Nat.cast_nonneg _
    have hc₀0 : (0 : ℝ) ≤ c₀ r := Nat.cast_nonneg _
    have hκa : 0 ≤ κ * a := mul_nonneg hκ0 ha
    by_cases hcase : (F (γ * T) : ℝ) ≤ s * m - 3 * (Q r (m + 1) : ℝ)
    · have h3 : (Ψ r (F (γ * T)) : ℝ) ≤ c₀ r + 3 * Q r (m + 1) := by
        exact_mod_cast hpay r m _ hcase
      rw [hqeq] at h3
      have hA1 : (π / 3) * ((Ψ r (F (γ * T)) : ℝ) - c₀ r) ≤ π * Q r (K r T) := by
        have := mul_le_mul_of_nonneg_left (show (Ψ r (F (γ * T)) : ℝ) - c₀ r ≤ 3 * Q r (K r T) by linarith)
          (show (0 : ℝ) ≤ π / 3 by positivity)
        linarith
      have hA2 := mul_le_mul_of_nonneg_right hκle hΨ0
      have hA3 : 0 ≤ (π / 3) * c₁ := by positivity
      show κ * (Ψ r (F (γ * T)) : ℝ) - ((π / 3) * ((c₀ r : ℝ) + c₁) + κ * a) ≤ _
      linarith
    · have hlt : s * m - 3 * (Q r (m + 1) : ℝ) < F (γ * T) := not_le.mp hcase
      rw [hqeq] at hlt
      have hsm : s * (ρ_lo * T - a - 1) ≤ s * m := mul_le_mul_of_nonneg_left hmlow hs0.le
      have h3q : (s / 2) * ρ_lo * T - c₁ ≤ 3 * Q r (K r T) := by
        show (s / 2) * ρ_lo * T - (s * a + s + a) ≤ _
        nlinarith
      have hB1 : (π / 3) * ((s / 2) * ρ_lo * T - c₁) ≤ π * Q r (K r T) := by
        have := mul_le_mul_of_nonneg_left h3q (show (0 : ℝ) ≤ π / 3 by positivity)
        linarith
      have hB2 : κ * (Ψ r (F (γ * T)) : ℝ) ≤ κ * ((s / 2) * ρ_lo * T + a) :=
        mul_le_mul_of_nonneg_left (hΨN.trans hNup) hκ0
      have hB3 : κ * ((s / 2) * ρ_lo * T) ≤ (π / 3) * ((s / 2) * ρ_lo * T) :=
        mul_le_mul_of_nonneg_right hκle (by positivity)
      have hB4 : 0 ≤ (π / 3) * c₀ r := by positivity
      show κ * (Ψ r (F (γ * T)) : ℝ) - ((π / 3) * ((c₀ r : ℝ) + c₁) + κ * a) ≤ _
      linarith
  let Φ : ℝ → ℝ := fun T => w_f * ∑ r, (Ψ r (F T) : ℝ)
  have hΦ0 : ∀ T, 0 ≤ Φ T := fun T =>
    mul_nonneg hw0 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hsum : ∀ T, (a + 1) / ρ_lo ≤ T →
      Φ (γ * T) / γ - ∑ r, C r ≤ π * ∑ r, (Q r (K r T) : ℝ) := by
    intro T hT
    have hscale : ∑ r, κ * (Ψ r (F (γ * T)) : ℝ) = Φ (γ * T) / γ := by
      rw [← Finset.mul_sum]
      show (w_f / γ) * _ = (w_f * _) / γ
      ring
    rw [← hscale, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => hspeaker r T hT
  have hΦup : ∀ T, 0 ≤ T → a / ρ_hi ≤ T → Φ T ≤ 2 * (w_f * (R : ℝ) * ρ_hi) * T := by
    intro T hT0 hT
    have haT : a ≤ ρ_hi * T := by
      rw [div_le_iff₀ hρhi] at hT; linarith
    have hFT := hF T hT0
    have hle : ∑ r : Fin R, (Ψ r (F T) : ℝ) ≤ (R : ℝ) * (2 * ρ_hi * T) := by
      calc ∑ r : Fin R, (Ψ r (F T) : ℝ)
          ≤ ∑ _ : Fin R, (ρ_hi * T + a) := Finset.sum_le_sum fun r _ => by
            have : (Ψ r (F T) : ℝ) ≤ F T := by exact_mod_cast hΨle r _
            linarith
        _ = (R : ℝ) * (ρ_hi * T + a) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (R : ℝ) * (2 * ρ_hi * T) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg R)
    calc Φ T = w_f * ∑ r : Fin R, (Ψ r (F T) : ℝ) := rfl
      _ ≤ w_f * ((R : ℝ) * (2 * ρ_hi * T)) := mul_le_mul_of_nonneg_left hle hw0
      _ = 2 * (w_f * (R : ℝ) * ρ_hi) * T := by ring
  let Tstar : ℝ := max (max T₀ ((a + 1) / ρ_lo)) (max (2 * (∑ r, C r) / ε) 1)
  have hTstar1 : 1 ≤ Tstar := (le_max_right _ _).trans (le_max_right _ _)
  have hTstar0 : T₀ ≤ Tstar := (le_max_left _ _).trans (le_max_left _ _)
  have hTstarρ : (a + 1) / ρ_lo ≤ Tstar := (le_max_right _ _).trans (le_max_left _ _)
  have hTstarC : 2 * (∑ r, C r) / ε ≤ Tstar := (le_max_left _ _).trans (le_max_right _ _)
  have hlam : 1 ≤ γ⁻¹ := (one_le_inv₀ hγpos).mpr hγlt1.le
  let Tseq : ℕ → ℝ := fun j => Tstar * γ⁻¹ ^ j
  have hTseq_ge : ∀ j, Tstar ≤ Tseq j := fun j =>
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ hlam)
  have hTseq_succ : ∀ j, γ * Tseq (j + 1) = Tseq j := fun j => by
    show γ * (Tstar * γ⁻¹ ^ (j + 1)) = Tstar * γ⁻¹ ^ j
    rw [pow_succ]; field_simp [hγpos.ne']
  have hgrow : ∀ j : ℕ, (j : ℝ) * (ε / 2) * Tseq j ≤ Φ (Tseq j) := by
    intro j
    induction j with
    | zero => simpa using hΦ0 (Tseq 0)
    | succ j ih =>
      have hTj := hTseq_ge (j + 1)
      have h1 := hcon (Tseq (j + 1)) (hTstar0.trans hTj)
      have h2 := hsum (Tseq (j + 1)) (hTstarρ.trans hTj)
      rw [hTseq_succ j] at h2
      have h3 : Φ (Tseq j) / γ = γ⁻¹ * Φ (Tseq j) := by rw [div_eq_mul_inv, mul_comm]
      have h4 : γ⁻¹ * Tseq j = Tseq (j + 1) := by
        rw [← hTseq_succ j]; field_simp [hγpos.ne']
      have h5 : γ⁻¹ * ((j : ℝ) * (ε / 2) * Tseq j) ≤ γ⁻¹ * Φ (Tseq j) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have h6 : γ⁻¹ * ((j : ℝ) * (ε / 2) * Tseq j) = (j : ℝ) * (ε / 2) * Tseq (j + 1) := by
        rw [← h4]; ring
      have h7 : ∑ r, C r ≤ ε / 2 * Tseq (j + 1) := by
        have h8 : 2 * (∑ r, C r) / ε ≤ Tseq (j + 1) := hTstarC.trans hTj
        rw [div_le_iff₀ hε] at h8; linarith
      push_cast
      nlinarith
  obtain ⟨j, hj⟩ := exists_nat_gt (4 * (w_f * (R : ℝ) * ρ_hi) / ε)
  have hTj := hTseq_ge j
  have hTjpos : 0 < Tseq j := by linarith
  have haρ : a / ρ_hi ≤ (a + 1) / ρ_lo := by
    calc a / ρ_hi ≤ a / ρ_lo := div_le_div_of_nonneg_left ha hρlo hρle
      _ ≤ (a + 1) / ρ_lo := div_le_div_of_nonneg_right (by linarith) hρlo.le
  have hup := hΦup (Tseq j) hTjpos.le (haρ.trans (hTstarρ.trans hTj))
  have hlow := hgrow j
  have h9 : (j : ℝ) * (ε / 2) ≤ 2 * (w_f * (R : ℝ) * ρ_hi) := by
    by_contra hlt
    have := mul_lt_mul_of_pos_right (not_le.mp hlt) hTjpos
    linarith
  rw [div_lt_iff₀ hε] at hj
  linarith

end Unisono.Spec.StreamingWorld
