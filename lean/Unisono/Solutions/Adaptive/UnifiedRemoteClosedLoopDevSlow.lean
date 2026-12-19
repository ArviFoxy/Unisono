/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevTight
public import Unisono.Solutions.Adaptive.UnifiedFullPriorTail
public import Unisono.Solutions.Adaptive.UnifiedFullPriorCoxTail

/-!
# Static Clock-Rate Cap & Deterministic `slowRing` Bounds (`UnifiedRemoteClosedLoopDevSlow`)

Deterministic and static-tail foundation for tight long-horizon strided device-filter bounds on
`UnifiedWorld`:
1. **Section 1 (`StaticClockOk`):** global static clock-rate/wander cap event
   `StaticClockHostOk` / `StaticClockDevOk` with Komatsu tail probability
   `2 * komatsuTail z_w + komatsuTail z_sk + 2 * komatsuTail (z_sk + 2/5)` per entity, tightened
   effective log-rate cap `staticKappaEff`, exact FTC affine residual bound
   `staticClockOk_devResidual_affine`, and tightened `κ_eff` pause-gate acceptance.
2. **Section 2 (`SlowRingExactAndFreshness`):** exact closed-loop invariant
   `unifiedHostStateAt_slowRings_exact` equating `capSlowRing` / `outSlowRing` to pure recursive
   `devSlowRingAt`, intrinsic `pauseGateAccepts` equivalence (`devSlowRingAt_eq_allPushes`),
   10-line exact freshness `devSlowRingAt_full_and_fresh_of_unacc_le`, and chunk anchor union
   cardinality bound `devSlowRingAt_chunk_union_card_le`.
3. **Section 3 (`SlowRingSlopeAndReadErr`):** `halfWindowSlopes_median_err_of_dirty_lt` and
   drop-in tight `slowRing` read-error theorems `unifiedOutRead_slow_err_of_window` and
   `unifiedCapRead_slow_err_of_window`.
4. **Section 4 (`StridedCoxTelescoping`):** exact pathwise telescoping bounds
   `strided_backlog_gt_card_mul_le` (`hostPaused` dirty-anchor count),
   `strided_backlog_pos_card_le` (`devBiasEp` dirty-anchor count), and `backlog_pos_on_Icc_imp`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog
  isBacklog_backlog handledAt handledAt_mono le_handledAt)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one fifoMax fifoMax_mono le_fifoMax
  clockAdvance_sub_bounds clockAdvance_tendsto_atTop_of_bdd clockAdvance_tendsto_atBot_of_bdd)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Global static clock-rate & wander cap (`StaticClockOk`) -/

section StaticClockOk

/-- `komatsuTail x` is nonnegative for all `x : ℝ`. -/
theorem komatsuTail_nonneg (x : ℝ) : 0 ≤ komatsuTail x := by
  unfold komatsuTail
  split_ifs with hx
  · positivity
  · have hy : 0 < -x := by linarith
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt ((-x) ^ 2 + 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hden_ge2 : (2 : ℝ) ≤ -x + Real.sqrt ((-x) ^ 2 + 4) := by linarith
    have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hsqrt_le1 : Real.sqrt (2 / Real.pi) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one (by linarith)).mpr hpi.le)
    have hexp_le1 : Real.exp (-((-x) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hnum_le1 : Real.sqrt (2 / Real.pi) * Real.exp (-((-x) ^ 2 / 2)) ≤ 1 :=
      (mul_le_mul hsqrt_le1 hexp_le1 (Real.exp_pos _).le zero_le_one).trans (by norm_num)
    have hdiv_le1 : Real.sqrt (2 / Real.pi) * Real.exp (-((-x) ^ 2 / 2))
        / (-x + Real.sqrt ((-x) ^ 2 + 4)) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    linarith

/-- `|clampLogRate x| ≤ min maxClockLogRate |x|`. -/
theorem abs_clampLogRate_le_min (x : ℝ) : |clampLogRate x| ≤ min maxClockLogRate |x| := by
  refine le_min (abs_clampLogRate_le x) ?_
  have h0 : clampLogRate 0 = 0 := by unfold clampLogRate; simp
  simpa only [h0, sub_zero] using abs_clampLogRate_sub_le x 0

/-- Amplitude ceiling on the 2-band bounded clock wander `∑ k : Fin 2, scaledBand ...`. -/
def staticWanderCap (z_w : ℝ) : ℝ :=
  2 * (1 / 200000) * Real.exp ((2 / 5) * z_w)

theorem staticWanderCap_pos (z_w : ℝ) : 0 < staticWanderCap z_w := by
  unfold staticWanderCap; positivity

/-- Ceiling on the static crystal skew `|skewScale * logRateG|`. -/
def staticSkewCap (z_sk : ℝ) : ℝ :=
  (3 / 200000) * Real.exp ((2 / 5) * z_sk) * (z_sk + 2 / 5)

theorem staticSkewCap_nonneg {z_sk : ℝ} (hz : 0 ≤ z_sk) : 0 ≤ staticSkewCap z_sk := by
  unfold staticSkewCap; positivity

/-- Tightened effective log-rate ceiling `κ_eff = min maxClockLogRate (L₀ + W₁)`. -/
def staticKappaEff (z_w z_sk : ℝ) : ℝ :=
  min maxClockLogRate (staticSkewCap z_sk + staticWanderCap z_w)

theorem staticKappaEff_pos {z_w z_sk : ℝ} (hz : 0 ≤ z_sk) : 0 < staticKappaEff z_w z_sk :=
  lt_min maxClockLogRate_pos (add_pos_of_nonneg_of_pos (staticSkewCap_nonneg hz)
    (staticWanderCap_pos z_w))

theorem staticKappaEff_le_max (z_w z_sk : ℝ) : staticKappaEff z_w z_sk ≤ maxClockLogRate :=
  min_le_left _ _

/-- Relative wander-slope error ceiling `C_W = exp(2 * min κ L₀) * (exp(2 * W₁) - 1)`. -/
def staticWanderSlopeCap (z_w z_sk : ℝ) : ℝ :=
  Real.exp (2 * min maxClockLogRate (staticSkewCap z_sk))
    * (Real.exp (2 * staticWanderCap z_w) - 1)

theorem staticWanderSlopeCap_nonneg (z_w z_sk : ℝ) : 0 ≤ staticWanderSlopeCap z_w z_sk := by
  unfold staticWanderSlopeCap
  refine mul_nonneg (Real.exp_pos _).le ?_
  have h1 : (0 : ℝ) ≤ 2 * staticWanderCap z_w := by linarith [staticWanderCap_pos z_w]
  linarith [Real.one_le_exp h1]

/-- Per-entity Komatsu tail probability for `StaticClockHostOk` / `StaticClockDevOk`. -/
def staticClockEntityTail (z_w z_sk : ℝ) : ℝ :=
  2 * komatsuTail z_w + komatsuTail z_sk + 2 * komatsuTail (z_sk + 2 / 5)

theorem staticClockEntityTail_nonneg (z_w z_sk : ℝ) : 0 ≤ staticClockEntityTail z_w z_sk := by
  unfold staticClockEntityTail
  linarith [komatsuTail_nonneg z_w, komatsuTail_nonneg z_sk, komatsuTail_nonneg (z_sk + 2 / 5)]

/-- Static clock-rate & wander-amplitude cap event for a single host `h : H`. -/
def StaticClockHostOk (z_w z_sk : ℝ) (h : H) (p : UnifiedSpace H R) : Prop :=
  p.1 (.hostWanderAmpG h 0) ≤ z_w ∧ p.1 (.hostWanderAmpG h 1) ≤ z_w
    ∧ p.1 (.hostSkewScaleG h) ≤ z_sk ∧ |p.2 (.hostLogRateG h)| ≤ z_sk + 2 / 5

/-- Static clock-rate & wander-amplitude cap event for an audio device `x : Option (Fin R)`. -/
def StaticClockDevOk (z_w z_sk : ℝ) (x : Option (Fin R)) (p : UnifiedSpace H R) : Prop :=
  p.1 (.devWanderAmpG x 0) ≤ z_w ∧ p.1 (.devWanderAmpG x 1) ≤ z_w
    ∧ p.1 (.devSkewScaleG x) ≤ z_sk ∧ |p.2 (.devLogRateG x)| ≤ z_sk + 2 / 5

theorem measurableSet_staticClockHostOk (z_w z_sk : ℝ) (h : H) :
    MeasurableSet {p : UnifiedSpace H R | StaticClockHostOk z_w z_sk h p} := by
  unfold StaticClockHostOk
  have h1 : Measurable fun p : UnifiedSpace H R => p.1 (.hostWanderAmpG h 0) :=
    (measurable_pi_apply _).comp measurable_fst
  have h2 : Measurable fun p : UnifiedSpace H R => p.1 (.hostWanderAmpG h 1) :=
    (measurable_pi_apply _).comp measurable_fst
  have h3 : Measurable fun p : UnifiedSpace H R => p.1 (.hostSkewScaleG h) :=
    (measurable_pi_apply _).comp measurable_fst
  have h4 : Measurable fun p : UnifiedSpace H R => |p.2 (.hostLogRateG h)| :=
    ((measurable_pi_apply _).comp measurable_snd).abs
  exact (measurableSet_le h1 measurable_const).inter
    ((measurableSet_le h2 measurable_const).inter
      ((measurableSet_le h3 measurable_const).inter (measurableSet_le h4 measurable_const)))

theorem measurableSet_staticClockDevOk (z_w z_sk : ℝ) (x : Option (Fin R)) :
    MeasurableSet {p : UnifiedSpace H R | StaticClockDevOk z_w z_sk x p} := by
  unfold StaticClockDevOk
  have h1 : Measurable fun p : UnifiedSpace H R => p.1 (.devWanderAmpG x 0) :=
    (measurable_pi_apply _).comp measurable_fst
  have h2 : Measurable fun p : UnifiedSpace H R => p.1 (.devWanderAmpG x 1) :=
    (measurable_pi_apply _).comp measurable_fst
  have h3 : Measurable fun p : UnifiedSpace H R => p.1 (.devSkewScaleG x) :=
    (measurable_pi_apply _).comp measurable_fst
  have h4 : Measurable fun p : UnifiedSpace H R => |p.2 (.devLogRateG x)| :=
    ((measurable_pi_apply _).comp measurable_snd).abs
  exact (measurableSet_le h1 measurable_const).inter
    ((measurableSet_le h2 measurable_const).inter
      ((measurableSet_le h3 measurable_const).inter (measurableSet_le h4 measurable_const)))

private theorem unifiedMeasure_gaussian_gt_le_komatsu {X : UnifiedSpace H R → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) unifiedMeasure) (z : ℝ) :
    unifiedMeasure {p | z < X p} ≤ ENNReal.ofReal (komatsuTail z) := by
  have hset : {p : UnifiedSpace H R | z < X p} = X ⁻¹' Set.Ioi z := rfl
  rw [hset, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi, hX.map_eq]
  exact gaussianReal_Ioi_le_komatsuTail z

private theorem unifiedMeasure_gaussian_abs_gt_le_komatsu {X : UnifiedSpace H R → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) unifiedMeasure) (z : ℝ) :
    unifiedMeasure {p | z < |X p|} ≤ ENNReal.ofReal (2 * komatsuTail z) := by
  have hsub : {p : UnifiedSpace H R | z < |X p|} ⊆ {p | z < X p} ∪ {p | z < -X p} := fun p hp => by
    change z < |X p| at hp
    rcases lt_abs.mp hp with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hneg : HasLaw (fun p => -X p) (gaussianReal 0 1) unifiedMeasure := by
    refine ⟨hX.aemeasurable.neg, ?_⟩
    have hc : (fun p => -X p) = (fun x : ℝ => (-1 : ℝ) * x) ∘ X :=
      funext fun p => by simp only [Function.comp_apply]; ring
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (-1)).aemeasurable
      hX.aemeasurable, hX.map_eq]
    have hm := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1 : ℝ)
    simpa using hm
  calc unifiedMeasure {p | z < |X p|}
      ≤ unifiedMeasure ({p | z < X p} ∪ {p | z < -X p}) := measure_mono hsub
    _ ≤ unifiedMeasure {p | z < X p} + unifiedMeasure {p | z < -X p} :=
        measure_union_le (μ := unifiedMeasure) _ _
    _ ≤ ENNReal.ofReal (komatsuTail z) + ENNReal.ofReal (komatsuTail z) :=
        add_le_add (unifiedMeasure_gaussian_gt_le_komatsu hX z)
          (unifiedMeasure_gaussian_gt_le_komatsu hneg z)
    _ = ENNReal.ofReal (2 * komatsuTail z) := by
        rw [← ENNReal.ofReal_add (komatsuTail_nonneg z) (komatsuTail_nonneg z)]; ring_nf

/-- Komatsu tail bound on `¬ StaticClockHostOk z_w z_sk h`. -/
theorem unifiedMeasure_not_staticClockHostOk_le (z_w z_sk : ℝ) (h : H) :
    unifiedMeasure {p : UnifiedSpace H R | ¬ StaticClockHostOk z_w z_sk h p}
      ≤ ENNReal.ofReal (staticClockEntityTail z_w z_sk) := by
  have hsub : {p : UnifiedSpace H R | ¬ StaticClockHostOk z_w z_sk h p}
      ⊆ ({p | z_w < p.1 (.hostWanderAmpG h 0)} ∪ {p | z_w < p.1 (.hostWanderAmpG h 1)})
        ∪ ({p | z_sk < p.1 (.hostSkewScaleG h)}
          ∪ {p | z_sk + 2 / 5 < |p.2 (.hostLogRateG h)|}) := by
    intro p hp; unfold StaticClockHostOk at hp; push Not at hp
    by_cases h1 : p.1 (.hostWanderAmpG h 0) ≤ z_w
    · by_cases h2 : p.1 (.hostWanderAmpG h 1) ≤ z_w
      · by_cases h3 : p.1 (.hostSkewScaleG h) ≤ z_sk
        · exact Or.inr (Or.inr (hp h1 h2 h3))
        · exact Or.inr (Or.inl (lt_of_not_ge h3))
      · exact Or.inl (Or.inr (lt_of_not_ge h2))
    · exact Or.inl (Or.inl (lt_of_not_ge h1))
  have hl1 := unifiedMeasure_gaussian_gt_le_komatsu
    (hasLaw_unified_hyperCoord (.hostWanderAmpG h 0 : HyperCoord H R)) z_w
  have hl2 := unifiedMeasure_gaussian_gt_le_komatsu
    (hasLaw_unified_hyperCoord (.hostWanderAmpG h 1 : HyperCoord H R)) z_w
  have hl3 := unifiedMeasure_gaussian_gt_le_komatsu
    (hasLaw_unified_hyperCoord (.hostSkewScaleG h : HyperCoord H R)) z_sk
  have hl4 := unifiedMeasure_gaussian_abs_gt_le_komatsu
    (hasLaw_unified_dynCoord (.hostLogRateG h : DynCoord H R)) (z_sk + 2 / 5)
  calc unifiedMeasure {p : UnifiedSpace H R | ¬ StaticClockHostOk z_w z_sk h p}
      ≤ unifiedMeasure (({p | z_w < p.1 (.hostWanderAmpG h 0)}
            ∪ {p | z_w < p.1 (.hostWanderAmpG h 1)})
          ∪ ({p | z_sk < p.1 (.hostSkewScaleG h)}
            ∪ {p | z_sk + 2 / 5 < |p.2 (.hostLogRateG h)|})) := measure_mono hsub
    _ ≤ (unifiedMeasure {p | z_w < p.1 (.hostWanderAmpG h 0)}
          + unifiedMeasure {p | z_w < p.1 (.hostWanderAmpG h 1)})
        + (unifiedMeasure {p | z_sk < p.1 (.hostSkewScaleG h)}
          + unifiedMeasure {p | z_sk + 2 / 5 < |p.2 (.hostLogRateG h)|}) := by
        refine (measure_union_le (μ := unifiedMeasure) _ _).trans ?_
        exact add_le_add (measure_union_le (μ := unifiedMeasure) _ _)
          (measure_union_le (μ := unifiedMeasure) _ _)
    _ ≤ (ENNReal.ofReal (komatsuTail z_w) + ENNReal.ofReal (komatsuTail z_w))
        + (ENNReal.ofReal (komatsuTail z_sk) + ENNReal.ofReal (2 * komatsuTail (z_sk + 2 / 5))) :=
        add_le_add (add_le_add hl1 hl2) (add_le_add hl3 hl4)
    _ = ENNReal.ofReal (staticClockEntityTail z_w z_sk) := by
        have hw := komatsuTail_nonneg z_w
        have hs := komatsuTail_nonneg z_sk
        have hs2 := komatsuTail_nonneg (z_sk + 2 / 5)
        rw [← ENNReal.ofReal_add hw hw, ← ENNReal.ofReal_add hs (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; unfold staticClockEntityTail; ring

/-- Komatsu tail bound on `¬ StaticClockDevOk z_w z_sk x`. -/
theorem unifiedMeasure_not_staticClockDevOk_le (z_w z_sk : ℝ) (x : Option (Fin R)) :
    unifiedMeasure {p : UnifiedSpace H R | ¬ StaticClockDevOk z_w z_sk x p}
      ≤ ENNReal.ofReal (staticClockEntityTail z_w z_sk) := by
  have hsub : {p : UnifiedSpace H R | ¬ StaticClockDevOk z_w z_sk x p}
      ⊆ ({p | z_w < p.1 (.devWanderAmpG x 0)} ∪ {p | z_w < p.1 (.devWanderAmpG x 1)})
        ∪ ({p | z_sk < p.1 (.devSkewScaleG x)}
          ∪ {p | z_sk + 2 / 5 < |p.2 (.devLogRateG x)|}) := by
    intro p hp; unfold StaticClockDevOk at hp; push Not at hp
    by_cases h1 : p.1 (.devWanderAmpG x 0) ≤ z_w
    · by_cases h2 : p.1 (.devWanderAmpG x 1) ≤ z_w
      · by_cases h3 : p.1 (.devSkewScaleG x) ≤ z_sk
        · exact Or.inr (Or.inr (hp h1 h2 h3))
        · exact Or.inr (Or.inl (lt_of_not_ge h3))
      · exact Or.inl (Or.inr (lt_of_not_ge h2))
    · exact Or.inl (Or.inl (lt_of_not_ge h1))
  have hl1 := unifiedMeasure_gaussian_gt_le_komatsu
    (hasLaw_unified_hyperCoord (.devWanderAmpG x 0 : HyperCoord H R)) z_w
  have hl2 := unifiedMeasure_gaussian_gt_le_komatsu
    (hasLaw_unified_hyperCoord (.devWanderAmpG x 1 : HyperCoord H R)) z_w
  have hl3 := unifiedMeasure_gaussian_gt_le_komatsu
    (hasLaw_unified_hyperCoord (.devSkewScaleG x : HyperCoord H R)) z_sk
  have hl4 := unifiedMeasure_gaussian_abs_gt_le_komatsu
    (hasLaw_unified_dynCoord (.devLogRateG x : DynCoord H R)) (z_sk + 2 / 5)
  calc unifiedMeasure {p : UnifiedSpace H R | ¬ StaticClockDevOk z_w z_sk x p}
      ≤ unifiedMeasure (({p | z_w < p.1 (.devWanderAmpG x 0)}
            ∪ {p | z_w < p.1 (.devWanderAmpG x 1)})
          ∪ ({p | z_sk < p.1 (.devSkewScaleG x)}
            ∪ {p | z_sk + 2 / 5 < |p.2 (.devLogRateG x)|})) := measure_mono hsub
    _ ≤ (unifiedMeasure {p | z_w < p.1 (.devWanderAmpG x 0)}
          + unifiedMeasure {p | z_w < p.1 (.devWanderAmpG x 1)})
        + (unifiedMeasure {p | z_sk < p.1 (.devSkewScaleG x)}
          + unifiedMeasure {p | z_sk + 2 / 5 < |p.2 (.devLogRateG x)|}) := by
        refine (measure_union_le (μ := unifiedMeasure) _ _).trans ?_
        exact add_le_add (measure_union_le (μ := unifiedMeasure) _ _)
          (measure_union_le (μ := unifiedMeasure) _ _)
    _ ≤ (ENNReal.ofReal (komatsuTail z_w) + ENNReal.ofReal (komatsuTail z_w))
        + (ENNReal.ofReal (komatsuTail z_sk) + ENNReal.ofReal (2 * komatsuTail (z_sk + 2 / 5))) :=
        add_le_add (add_le_add hl1 hl2) (add_le_add hl3 hl4)
    _ = ENNReal.ofReal (staticClockEntityTail z_w z_sk) := by
        have hw := komatsuTail_nonneg z_w
        have hs := komatsuTail_nonneg z_sk
        have hs2 := komatsuTail_nonneg (z_sk + 2 / 5)
        rw [← ENNReal.ofReal_add hw hw, ← ENNReal.ofReal_add hs (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; unfold staticClockEntityTail; ring

/-- Static clamped host baseline log-rate `L_h0`. -/
def staticHostBaseLogRate (p : UnifiedSpace H R) (h : H) : ℝ :=
  clampLogRate (PathSample.hostSkewScale (extractHyper p.1) h
    * extractDyn p.2 (.hostLogRateG h))

/-- Static clamped device baseline log-rate `L_x0`. -/
def staticDevBaseLogRate (dep : Deployment H R) (p : UnifiedSpace H R) (x : Option (Fin R)) : ℝ :=
  let θ := extractHyper p.1; let ω := extractDyn p.2
  let α := sigmoid (θ (.devHostCouplingG x))
  clampLogRate (α * (PathSample.hostSkewScale θ (PathSample.devHost dep x)
        * ω (.hostLogRateG (PathSample.devHost dep x)))
    + (1 - α) * (PathSample.devSkewScale θ x * ω (.devLogRateG x)))

/-- Static relative device-vs-host slope `s₀ = exp (L_h0 - L_x0) - 1`. -/
def staticDevRelSlope (dep : Deployment H R) (p : UnifiedSpace H R) (x : Option (Fin R)) : ℝ :=
  Real.exp (staticHostBaseLogRate p (PathSample.devHost dep x)
    - staticDevBaseLogRate dep p x) - 1

private theorem logNorm_le_of_le {c σ g z : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ) (hgz : g ≤ z) :
    PathSample.logNorm (Real.log c) σ g ≤ c * Real.exp (σ * z) := by
  unfold PathSample.logNorm
  rw [Real.exp_add, Real.exp_log hc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgz hσ)) hc.le

private theorem staticClockHostOk_parts {z_w z_sk : ℝ} {h : H} {p : UnifiedSpace H R}
    (hok : StaticClockHostOk z_w z_sk h p) (t : Time) :
    let θ := extractHyper p.1; let ω := extractDyn p.2
    |PathSample.hostSkewScale θ h * ω (.hostLogRateG h)| ≤ staticSkewCap z_sk
      ∧ |∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp θ h k)
          (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t|
            ≤ staticWanderCap z_w := by
  intro θ ω
  have hskew : PathSample.hostSkewScale θ h ≤ (3 / 200000) * Real.exp ((2 / 5) * z_sk) :=
    logNorm_le_of_le (by norm_num) (by norm_num) hok.2.2.1
  have hskew_nn : 0 ≤ PathSample.hostSkewScale θ h := (PathSample.logNorm_pos _ _ _).le
  have h1 : |PathSample.hostSkewScale θ h * ω (.hostLogRateG h)| ≤ staticSkewCap z_sk := by
    rw [abs_mul, abs_of_nonneg hskew_nn]
    exact mul_le_mul hskew hok.2.2.2 (abs_nonneg _) (by positivity)
  have hwa : ∀ k : Fin 2,
      PathSample.hostWanderAmp θ h k ≤ (1 / 200000) * Real.exp ((2 / 5) * z_w) := fun k => by
    fin_cases k
    · exact logNorm_le_of_le (by norm_num) (by norm_num) hok.1
    · exact logNorm_le_of_le (by norm_num) (by norm_num) hok.2.1
  have h2 : |∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp θ h k)
        (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t|
      ≤ staticWanderCap z_w := by
    rw [Fin.sum_univ_two]
    have hb0 := abs_scaledBand_le (ν := PathSample.hostWanderAmp θ h 0)
      (τ := PathSample.hostWanderTime θ h 0)
      (PathSample.logNorm_pos _ _ _).le (PathSample.logNorm_pos _ _ _) (ω (.hostWanderGP h 0)) t
    have hb1 := abs_scaledBand_le (ν := PathSample.hostWanderAmp θ h 1)
      (τ := PathSample.hostWanderTime θ h 1)
      (PathSample.logNorm_pos _ _ _).le (PathSample.logNorm_pos _ _ _) (ω (.hostWanderGP h 1)) t
    calc |scaledBand _ _ _ t + scaledBand _ _ _ t|
        ≤ |scaledBand _ _ _ t| + |scaledBand _ _ _ t| := abs_add_le _ _
      _ ≤ PathSample.hostWanderAmp θ h 0 + PathSample.hostWanderAmp θ h 1 := add_le_add hb0 hb1
      _ ≤ (1 / 200000) * Real.exp ((2 / 5) * z_w) + (1 / 200000) * Real.exp ((2 / 5) * z_w) :=
          add_le_add (hwa 0) (hwa 1)
      _ = staticWanderCap z_w := by unfold staticWanderCap; ring
  exact ⟨h1, h2⟩

private theorem staticClockDevOk_parts {z_w z_sk : ℝ} {x : Option (Fin R)} {p : UnifiedSpace H R}
    (hok : StaticClockDevOk z_w z_sk x p) (t : Time) :
    let θ := extractHyper p.1; let ω := extractDyn p.2
    |PathSample.devSkewScale θ x * ω (.devLogRateG x)| ≤ staticSkewCap z_sk
      ∧ |∑ k : Fin 2, scaledBand (PathSample.devWanderAmp θ x k)
          (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t|
            ≤ staticWanderCap z_w := by
  intro θ ω
  have hskew : PathSample.devSkewScale θ x ≤ (3 / 200000) * Real.exp ((2 / 5) * z_sk) :=
    logNorm_le_of_le (by norm_num) (by norm_num) hok.2.2.1
  have hskew_nn : 0 ≤ PathSample.devSkewScale θ x := (PathSample.logNorm_pos _ _ _).le
  have h1 : |PathSample.devSkewScale θ x * ω (.devLogRateG x)| ≤ staticSkewCap z_sk := by
    rw [abs_mul, abs_of_nonneg hskew_nn]
    exact mul_le_mul hskew hok.2.2.2 (abs_nonneg _) (by positivity)
  have hwa : ∀ k : Fin 2,
      PathSample.devWanderAmp θ x k ≤ (1 / 200000) * Real.exp ((2 / 5) * z_w) := fun k => by
    fin_cases k
    · exact logNorm_le_of_le (by norm_num) (by norm_num) hok.1
    · exact logNorm_le_of_le (by norm_num) (by norm_num) hok.2.1
  have h2 : |∑ k : Fin 2, scaledBand (PathSample.devWanderAmp θ x k)
        (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t|
      ≤ staticWanderCap z_w := by
    rw [Fin.sum_univ_two]
    have hb0 := abs_scaledBand_le (ν := PathSample.devWanderAmp θ x 0)
      (τ := PathSample.devWanderTime θ x 0)
      (PathSample.logNorm_pos _ _ _).le (PathSample.logNorm_pos _ _ _) (ω (.devWanderGP x 0)) t
    have hb1 := abs_scaledBand_le (ν := PathSample.devWanderAmp θ x 1)
      (τ := PathSample.devWanderTime θ x 1)
      (PathSample.logNorm_pos _ _ _).le (PathSample.logNorm_pos _ _ _) (ω (.devWanderGP x 1)) t
    calc |scaledBand _ _ _ t + scaledBand _ _ _ t|
        ≤ |scaledBand _ _ _ t| + |scaledBand _ _ _ t| := abs_add_le _ _
      _ ≤ PathSample.devWanderAmp θ x 0 + PathSample.devWanderAmp θ x 1 := add_le_add hb0 hb1
      _ ≤ (1 / 200000) * Real.exp ((2 / 5) * z_w) + (1 / 200000) * Real.exp ((2 / 5) * z_w) :=
          add_le_add (hwa 0) (hwa 1)
      _ = staticWanderCap z_w := by unfold staticWanderCap; ring
  exact ⟨h1, h2⟩

theorem staticClockHostOk_logRate_bounds {z_w z_sk : ℝ} {h : H} {p : UnifiedSpace H R}
    (hok : StaticClockHostOk z_w z_sk h p) (t : Time) :
    |staticHostBaseLogRate p h| ≤ min maxClockLogRate (staticSkewCap z_sk)
      ∧ |PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h t
          - staticHostBaseLogRate p h| ≤ staticWanderCap z_w
      ∧ |PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h t|
          ≤ staticKappaEff z_w z_sk := by
  obtain ⟨hsk, hw⟩ := staticClockHostOk_parts hok t
  have hb1 : |staticHostBaseLogRate p h| ≤ min maxClockLogRate (staticSkewCap z_sk) :=
    (abs_clampLogRate_le_min _).trans (min_le_min_left _ hsk)
  have hb2 : |PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h t
      - staticHostBaseLogRate p h| ≤ staticWanderCap z_w := by
    unfold PathSample.hostLogRateAt PathSample.rawHostLogRateAt staticHostBaseLogRate
    refine (abs_clampLogRate_sub_le _ _).trans ?_
    simpa only [add_sub_cancel_left] using hw
  have hb3 : |PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h t|
      ≤ staticKappaEff z_w z_sk := by
    unfold staticKappaEff PathSample.hostLogRateAt PathSample.rawHostLogRateAt
    refine (abs_clampLogRate_le_min _).trans (min_le_min_left _ ?_)
    exact (abs_add_le _ _).trans (add_le_add hsk hw)
  exact ⟨hb1, hb2, hb3⟩

theorem staticClockDevOk_logRate_bounds (dep : Deployment H R) {z_w z_sk : ℝ}
    {x : Option (Fin R)} {p : UnifiedSpace H R}
    (hh : StaticClockHostOk z_w z_sk (PathSample.devHost dep x) p)
    (hd : StaticClockDevOk z_w z_sk x p) (t : Time) :
    |staticDevBaseLogRate dep p x| ≤ min maxClockLogRate (staticSkewCap z_sk)
      ∧ |PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep x t
          - staticDevBaseLogRate dep p x| ≤ staticWanderCap z_w
      ∧ |PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep x t|
          ≤ staticKappaEff z_w z_sk := by
  set θ := extractHyper p.1; set ω := extractDyn p.2
  set h := PathSample.devHost dep x
  set α := sigmoid (θ (.devHostCouplingG x))
  have hα0 : 0 ≤ α := (sigmoid_pos _).le
  have hα1 : 0 ≤ 1 - α := by linarith [sigmoid_lt_one (θ (.devHostCouplingG x))]
  obtain ⟨hsk_h, hw_h⟩ := staticClockHostOk_parts hh t
  obtain ⟨hsk_d, hw_d⟩ := staticClockDevOk_parts hd t
  have hsk_blend : |α * (PathSample.hostSkewScale θ h * ω (.hostLogRateG h))
      + (1 - α) * (PathSample.devSkewScale θ x * ω (.devLogRateG x))| ≤ staticSkewCap z_sk := by
    calc |α * _ + (1 - α) * _|
        ≤ |α * _| + |(1 - α) * _| := abs_add_le _ _
      _ = α * |_| + (1 - α) * |_| := by
          rw [abs_mul α, abs_mul (1 - α), abs_of_nonneg hα0, abs_of_nonneg hα1]
      _ ≤ α * staticSkewCap z_sk + (1 - α) * staticSkewCap z_sk :=
          add_le_add (mul_le_mul_of_nonneg_left hsk_h hα0) (mul_le_mul_of_nonneg_left hsk_d hα1)
      _ = staticSkewCap z_sk := by ring
  have hw_blend : |α * (∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp θ h k)
        (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t)
      + (1 - α) * (∑ k : Fin 2, scaledBand (PathSample.devWanderAmp θ x k)
        (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t)| ≤ staticWanderCap z_w := by
    calc |α * _ + (1 - α) * _|
        ≤ |α * _| + |(1 - α) * _| := abs_add_le _ _
      _ = α * |_| + (1 - α) * |_| := by
          rw [abs_mul α, abs_mul (1 - α), abs_of_nonneg hα0, abs_of_nonneg hα1]
      _ ≤ α * staticWanderCap z_w + (1 - α) * staticWanderCap z_w :=
          add_le_add (mul_le_mul_of_nonneg_left hw_h hα0) (mul_le_mul_of_nonneg_left hw_d hα1)
      _ = staticWanderCap z_w := by ring
  have hraw_eq :
      α * PathSample.rawHostLogRateAt θ ω h t + (1 - α) * PathSample.ownDevLogRateAt θ ω x t
      = (α * (PathSample.hostSkewScale θ h * ω (.hostLogRateG h))
          + (1 - α) * (PathSample.devSkewScale θ x * ω (.devLogRateG x)))
        + (α * (∑ k : Fin 2, scaledBand (PathSample.hostWanderAmp θ h k)
              (PathSample.hostWanderTime θ h k) (ω (.hostWanderGP h k)) t)
          + (1 - α) * (∑ k : Fin 2, scaledBand (PathSample.devWanderAmp θ x k)
              (PathSample.devWanderTime θ x k) (ω (.devWanderGP x k)) t)) := by
    unfold PathSample.rawHostLogRateAt PathSample.ownDevLogRateAt; ring
  have hb1 : |staticDevBaseLogRate dep p x| ≤ min maxClockLogRate (staticSkewCap z_sk) :=
    (abs_clampLogRate_le_min _).trans (min_le_min_left _ hsk_blend)
  have hb2 : |PathSample.devLogRateAt θ ω dep x t - staticDevBaseLogRate dep p x|
      ≤ staticWanderCap z_w := by
    unfold PathSample.devLogRateAt staticDevBaseLogRate
    refine (abs_clampLogRate_sub_le _ _).trans ?_
    rw [hraw_eq, add_sub_cancel_left]; exact hw_blend
  have hb3 : |PathSample.devLogRateAt θ ω dep x t| ≤ staticKappaEff z_w z_sk := by
    unfold staticKappaEff PathSample.devLogRateAt
    refine (abs_clampLogRate_le_min _).trans (min_le_min_left _ ?_)
    rw [hraw_eq]; exact (abs_add_le _ _).trans (add_le_add hsk_blend hw_blend)
  exact ⟨hb1, hb2, hb3⟩

theorem staticClockOk_hostReading_diff_bounds {z_w z_sk : ℝ} {h : H} {p : UnifiedSpace H R}
    (hok : StaticClockHostOk z_w z_sk h p) {t₁ t₂ : Time} (hle : t₁ ≤ t₂) :
    Real.exp (-staticKappaEff z_w z_sk) * (t₂ - t₁)
        ≤ PathSample.hostReading (extractHyper p.1) (extractDyn p.2) h t₂
          - PathSample.hostReading (extractHyper p.1) (extractDyn p.2) h t₁
      ∧ PathSample.hostReading (extractHyper p.1) (extractDyn p.2) h t₂
          - PathSample.hostReading (extractHyper p.1) (extractDyn p.2) h t₁
          ≤ Real.exp (staticKappaEff z_w z_sk) * (t₂ - t₁) := by
  have hsb := clockAdvance_sub_bounds
    (PathSample.continuous_hostLogRateAt (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) h)
    (fun t => (staticClockHostOk_logRate_bounds hok t).2.2) hle
  have heq : PathSample.hostReading (extractHyper p.1) (extractDyn p.2) h t₂
        - PathSample.hostReading (extractHyper p.1) (extractDyn p.2) h t₁
      = clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₂
        - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₁ := by
    unfold PathSample.hostReading; ring
  rw [heq]; exact hsb

theorem staticClockOk_devTimeOf_sub_bounds (dep : Deployment H R) {z_w z_sk : ℝ}
    {x : Option (Fin R)} {p : UnifiedSpace H R}
    (hh : StaticClockHostOk z_w z_sk (PathSample.devHost dep x) p)
    (hd : StaticClockDevOk z_w z_sk x p)
    (t₀ : Time) {s₁ s₂ : ℝ} (hle : s₁ ≤ s₂) :
    let t₁ := PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ s₁
    let t₂ := PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ s₂
    Real.exp (-staticKappaEff z_w z_sk) * (s₂ - s₁) ≤ t₂ - t₁
      ∧ t₂ - t₁ ≤ Real.exp (staticKappaEff z_w z_sk) * (s₂ - s₁) := by
  intro t₁ t₂
  set θ := extractHyper p.1; set ω := extractDyn p.2; set hreg := extractRegular p.1 p.2
  set ρ := PathSample.devLogRateAt θ ω dep x
  have hcont : Continuous ρ := PathSample.continuous_devLogRateAt θ ω hreg dep x
  have hbdd : ∀ t, |ρ t| ≤ staticKappaEff z_w z_sk :=
    fun t => (staticClockDevOk_logRate_bounds dep hh hd t).2.2
  have hca_eq : clockAdvance ρ t₂ - clockAdvance ρ t₁ = s₂ - s₁ := by
    have hsurj := clockAdvance_surjective hcont
      (clockAdvance_tendsto_atTop_of_bdd hcont (PathSample.abs_devLogRateAt_le θ ω dep x))
      (clockAdvance_tendsto_atBot_of_bdd hcont (PathSample.abs_devLogRateAt_le θ ω dep x))
    have h1 : clockAdvance ρ t₁ = clockAdvance ρ t₀ + s₁ :=
      clockAdvance_clockAdvanceTime hsurj (clockAdvance ρ t₀ + s₁)
    have h2 : clockAdvance ρ t₂ = clockAdvance ρ t₀ + s₂ :=
      clockAdvance_clockAdvanceTime hsurj (clockAdvance ρ t₀ + s₂)
    linarith
  have ht_le : t₁ ≤ t₂ := by
    by_contra hlt; push Not at hlt
    have hsb := clockAdvance_sub_bounds hcont hbdd hlt.le
    have hpos : 0 < Real.exp (-staticKappaEff z_w z_sk) * (t₁ - t₂) :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr hlt)
    linarith
  obtain ⟨hlo, hhi⟩ := clockAdvance_sub_bounds hcont hbdd ht_le
  rw [hca_eq] at hlo hhi
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-staticKappaEff z_w z_sk)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
  · have h1 := mul_le_mul_of_nonneg_left hlo (Real.exp_pos (staticKappaEff z_w z_sk)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1

theorem staticDevRelSlope_abs_le (dep : Deployment H R) {z_w z_sk : ℝ}
    {x : Option (Fin R)} {p : UnifiedSpace H R}
    (hh : StaticClockHostOk z_w z_sk (PathSample.devHost dep x) p)
    (hd : StaticClockDevOk z_w z_sk x p) :
    |staticDevRelSlope dep p x| ≤ Real.exp (2 * min maxClockLogRate (staticSkewCap z_sk)) - 1 := by
  unfold staticDevRelSlope
  set Lh := staticHostBaseLogRate p (PathSample.devHost dep x)
  set Lx := staticDevBaseLogRate dep p x
  set M := min maxClockLogRate (staticSkewCap z_sk)
  have hLh : |Lh| ≤ M := (staticClockHostOk_logRate_bounds hh 0).1
  have hLx : |Lx| ≤ M := (staticClockDevOk_logRate_bounds dep hh hd 0).1
  have hd_le : |Lh - Lx| ≤ 2 * M := by
    calc |Lh - Lx| ≤ |Lh| + |Lx| := abs_sub _ _
      _ ≤ M + M := add_le_add hLh hLx
      _ = 2 * M := by ring
  have hM0 : 0 ≤ 2 * M := by
    have : 0 ≤ |Lh - Lx| := abs_nonneg _
    linarith
  rw [abs_le]; constructor
  · have h1 : Real.exp (-(2 * M)) ≤ Real.exp (Lh - Lx) :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hd_le).1])
    have h2 : 2 ≤ Real.exp (2 * M) + Real.exp (-(2 * M)) := by
      have hp : 0 ≤ (Real.exp M - Real.exp (-M)) ^ 2 := sq_nonneg _
      have he : (Real.exp M - Real.exp (-M)) ^ 2
          = Real.exp (2 * M) - 2 + Real.exp (-(2 * M)) := by
        have e1 : Real.exp M * Real.exp M = Real.exp (2 * M) := by
          rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (-M) * Real.exp (-M) = Real.exp (-(2 * M)) := by
          rw [← Real.exp_add]; congr 1; ring
        have e3 : Real.exp M * Real.exp (-M) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      linarith
    linarith
  · linarith [Real.exp_le_exp.mpr (abs_le.mp hd_le).2]

/-- **Exact FTC relative-residual affine bound (`staticClockOk_devResidual_affine`):**
under `StaticClockHostOk` and `StaticClockDevOk`, the host-vs-device residual at ANY two nominal
device times `s₁, s₂` is linear with static slope `s₀ = staticDevRelSlope dep p x` up to
`staticWanderSlopeCap z_w z_sk * |s₂ - s₁|`. -/
theorem staticClockOk_devResidual_affine (dep : Deployment H R) {z_w z_sk : ℝ}
    {x : Option (Fin R)} {p : UnifiedSpace H R}
    (hh : StaticClockHostOk z_w z_sk (PathSample.devHost dep x) p)
    (hd : StaticClockDevOk z_w z_sk x p) (t₀ : Time) (s₁ s₂ : ℝ) :
    let θ := extractHyper p.1; let ω := extractDyn p.2
    let h := PathSample.devHost dep x
    let t₁ := PathSample.devTimeOf θ ω dep x t₀ s₁
    let t₂ := PathSample.devTimeOf θ ω dep x t₀ s₂
    |((PathSample.hostReading θ ω h t₂ - s₂) - (PathSample.hostReading θ ω h t₁ - s₁))
        - staticDevRelSlope dep p x * (s₂ - s₁)|
      ≤ staticWanderSlopeCap z_w z_sk * |s₂ - s₁| := by
  intro θ ω h t₁ t₂
  suffices hle : ∀ a b : ℝ, a ≤ b →
      let ta := PathSample.devTimeOf θ ω dep x t₀ a
      let tb := PathSample.devTimeOf θ ω dep x t₀ b
      |((PathSample.hostReading θ ω h tb - b) - (PathSample.hostReading θ ω h ta - a))
          - staticDevRelSlope dep p x * (b - a)|
        ≤ staticWanderSlopeCap z_w z_sk * (b - a) by
    rcases le_total s₁ s₂ with h12 | h21
    · simpa only [abs_of_nonneg (sub_nonneg.mpr h12)] using hle s₁ s₂ h12
    · have h1 := hle s₂ s₁ h21
      rw [abs_of_nonpos (sub_nonpos.mpr h21), neg_sub]
      rw [show ((PathSample.hostReading θ ω h t₂ - s₂) - (PathSample.hostReading θ ω h t₁ - s₁))
            - staticDevRelSlope dep p x * (s₂ - s₁)
          = -(((PathSample.hostReading θ ω h t₁ - s₁) - (PathSample.hostReading θ ω h t₂ - s₂))
            - staticDevRelSlope dep p x * (s₁ - s₂)) by ring, abs_neg]
      exact h1
  intro a b hab ta tb
  set hreg := extractRegular p.1 p.2
  set ρh := PathSample.hostLogRateAt θ ω h
  set ρx := PathSample.devLogRateAt θ ω dep x
  set Lh := staticHostBaseLogRate p h
  set Lx := staticDevBaseLogRate dep p x
  set C_W := staticWanderSlopeCap z_w z_sk
  have hch : Continuous ρh := PathSample.continuous_hostLogRateAt θ ω hreg h
  have hcx : Continuous ρx := PathSample.continuous_devLogRateAt θ ω hreg dep x
  have hta_le_tb : ta ≤ tb := by
    have hsb := staticClockOk_devTimeOf_sub_bounds dep hh hd t₀ hab
    have hnn : 0 ≤ Real.exp (-staticKappaEff z_w z_sk) * (b - a) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hab)
    linarith [hsb.1]
  have hba : b - a = ∫ u in ta..tb, Real.exp (ρx u) := by
    have hsurj := clockAdvance_surjective hcx
      (clockAdvance_tendsto_atTop_of_bdd hcx (PathSample.abs_devLogRateAt_le θ ω dep x))
      (clockAdvance_tendsto_atBot_of_bdd hcx (PathSample.abs_devLogRateAt_le θ ω dep x))
    have h1 : clockAdvance ρx ta = clockAdvance ρx t₀ + a :=
      clockAdvance_clockAdvanceTime hsurj (clockAdvance ρx t₀ + a)
    have h2 : clockAdvance ρx tb = clockAdvance ρx t₀ + b :=
      clockAdvance_clockAdvanceTime hsurj (clockAdvance ρx t₀ + b)
    rw [← clockAdvance_sub hcx ta tb]; linarith
  have hhr : PathSample.hostReading θ ω h tb - PathSample.hostReading θ ω h ta
      = ∫ u in ta..tb, Real.exp (ρh u) := by
    have heq : PathSample.hostReading θ ω h tb - PathSample.hostReading θ ω h ta
        = clockAdvance ρh tb - clockAdvance ρh ta := by unfold PathSample.hostReading; ring
    rw [heq, clockAdvance_sub hch ta tb]
  have hdiff_eq :
      ((PathSample.hostReading θ ω h tb - b) - (PathSample.hostReading θ ω h ta - a))
        - staticDevRelSlope dep p x * (b - a)
      = ∫ u in ta..tb, (Real.exp (ρh u) - Real.exp (Lh - Lx) * Real.exp (ρx u)) := by
    have h1 : ((PathSample.hostReading θ ω h tb - b) - (PathSample.hostReading θ ω h ta - a))
          - staticDevRelSlope dep p x * (b - a)
        = (PathSample.hostReading θ ω h tb - PathSample.hostReading θ ω h ta)
          - Real.exp (Lh - Lx) * (b - a) := by
      unfold staticDevRelSlope; ring
    have hint1 : IntervalIntegrable (fun u => Real.exp (ρh u)) volume ta tb :=
      (Real.continuous_exp.comp hch).intervalIntegrable ta tb
    have hint2 : IntervalIntegrable (fun u => Real.exp (Lh - Lx) * Real.exp (ρx u)) volume ta tb :=
      (continuous_const.mul (Real.continuous_exp.comp hcx)).intervalIntegrable ta tb
    rw [h1, hhr, hba, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint1 hint2]
  rw [hdiff_eq]
  have hpt : ∀ u ∈ Set.Icc ta tb,
      |Real.exp (ρh u) - Real.exp (Lh - Lx) * Real.exp (ρx u)| ≤ C_W * Real.exp (ρx u) := by
    intro u _
    have hfac : Real.exp (ρh u) - Real.exp (Lh - Lx) * Real.exp (ρx u)
        = Real.exp (ρx u) * Real.exp (Lh - Lx) * (Real.exp ((ρh u - Lh) - (ρx u - Lx)) - 1) := by
      have h1 : Real.exp (ρx u) * Real.exp (Lh - Lx) * Real.exp ((ρh u - Lh) - (ρx u - Lx))
          = Real.exp (ρh u) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (ρx u) * Real.exp (Lh - Lx) = Real.exp (Lh - Lx) * Real.exp (ρx u) :=
        mul_comm _ _
      linarith
    rw [hfac, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hδ : |(ρh u - Lh) - (ρx u - Lx)| ≤ 2 * staticWanderCap z_w := by
      have hb_h := (staticClockHostOk_logRate_bounds hh u).2.1
      have hb_x := (staticClockDevOk_logRate_bounds dep hh hd u).2.1
      calc |(ρh u - Lh) - (ρx u - Lx)|
          ≤ |ρh u - Lh| + |ρx u - Lx| := abs_sub _ _
        _ ≤ staticWanderCap z_w + staticWanderCap z_w := add_le_add hb_h hb_x
        _ = 2 * staticWanderCap z_w := by ring
    have hexp_δ : |Real.exp ((ρh u - Lh) - (ρx u - Lx)) - 1|
        ≤ Real.exp (2 * staticWanderCap z_w) - 1 := by
      set W := 2 * staticWanderCap z_w
      have hW0 : 0 ≤ W := by linarith [staticWanderCap_pos z_w]
      rw [abs_le]; constructor
      · have h1 : Real.exp (-W) ≤ Real.exp ((ρh u - Lh) - (ρx u - Lx)) :=
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp hδ).1])
        have h2 : 2 ≤ Real.exp W + Real.exp (-W) := by
          have hp : 0 ≤ (Real.exp (W / 2) - Real.exp (-(W / 2))) ^ 2 := sq_nonneg _
          have he : (Real.exp (W / 2) - Real.exp (-(W / 2))) ^ 2
              = Real.exp W - 2 + Real.exp (-W) := by
            have e1 : Real.exp (W / 2) * Real.exp (W / 2) = Real.exp W := by
              rw [← Real.exp_add]; congr 1; ring
            have e2 : Real.exp (-(W / 2)) * Real.exp (-(W / 2)) = Real.exp (-W) := by
              rw [← Real.exp_add]; congr 1; ring
            have e3 : Real.exp (W / 2) * Real.exp (-(W / 2)) = 1 := by rw [← Real.exp_add]; simp
            nlinarith
          linarith
        linarith
      · linarith [Real.exp_le_exp.mpr (abs_le.mp hδ).2]
    have hL_le : Real.exp (Lh - Lx) ≤ Real.exp (2 * min maxClockLogRate (staticSkewCap z_sk)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp (staticClockHostOk_logRate_bounds hh 0).1).2
      have h2 := (abs_le.mp (staticClockDevOk_logRate_bounds dep hh hd 0).1).1
      linarith
    have h1 := mul_le_mul hL_le hexp_δ (abs_nonneg _) (Real.exp_pos _).le
    calc Real.exp (ρx u) * Real.exp (Lh - Lx) * |Real.exp ((ρh u - Lh) - (ρx u - Lx)) - 1|
        = Real.exp (ρx u) * (Real.exp (Lh - Lx) * |Real.exp ((ρh u - Lh) - (ρx u - Lx)) - 1|) := by
          ring
      _ ≤ Real.exp (ρx u) * C_W := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C_W * Real.exp (ρx u) := mul_comm _ _
  have hint_g : IntervalIntegrable (fun u => C_W * Real.exp (ρx u)) volume ta tb :=
    (continuous_const.mul (Real.continuous_exp.comp hcx)).intervalIntegrable ta tb
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun u => Real.exp (ρh u) - Real.exp (Lh - Lx) * Real.exp (ρx u))
    (g := fun u => C_W * Real.exp (ρx u)) hta_le_tb
    (Eventually.of_forall fun u hu => by
      simpa only [Real.norm_eq_abs] using hpt u ⟨hu.1.le, hu.2⟩) hint_g
  rw [intervalIntegral.integral_const_mul, ← hba] at hint_le
  simpa only [Real.norm_eq_abs] using hint_le

/-- Tightened `κ_eff` pause-gate acceptance: under `StaticClockHostOk` & `StaticClockDevOk`,
`exp(κ_eff) * δ + win * (exp(2 κ_eff) - 1) * D ≤ tol` suffices for `pauseGateAccepts = true`. -/
theorem staticClockOk_pauseGateAccepts_true_of_delay_le (dep : Deployment H R) {z_w z_sk : ℝ}
    {x : Option (Fin R)} {p : UnifiedSpace H R}
    (hh : StaticClockHostOk z_w z_sk (PathSample.devHost dep x) p)
    (hd : StaticClockDevOk z_w z_sk x p)
    {t₀ D tol δ : ℝ} (hD0 : 0 ≤ D) (hδ0 : 0 ≤ δ) {win : ℕ}
    (hκ_gate : Real.exp (staticKappaEff z_w z_sk) * δ
        + (win : ℝ) * (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D ≤ tol)
    {sOff : ℝ} {tcb : ℕ → Time} (hge : ∀ i : ℕ,
      PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ ((i : ℝ) * D + sOff)
        ≤ tcb i)
    {j : ℕ} (hdelay :
      tcb j - PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀
        ((j : ℝ) * D + sOff) ≤ δ) :
    pauseGateAccepts win tol D
      (fun i => PathSample.hostReading (extractHyper p.1) (extractDyn p.2)
        (PathSample.devHost dep x) (tcb i)) j = true := by
  set θ := extractHyper p.1; set ω := extractDyn p.2
  set h := PathSample.devHost dep x
  set ch := PathSample.hostReading θ ω h
  set κ := staticKappaEff z_w z_sk
  set tBase : ℕ → Time := fun i => PathSample.devTimeOf θ ω dep x t₀ ((i : ℝ) * D + sOff)
  unfold pauseGateAccepts
  rw [decide_eq_true_iff, sub_le_iff_le_add]
  have hmin_le : ∀ i ∈ Finset.Icc (j - win) j,
      ch (tcb j) - (j : ℝ) * D ≤ (ch (tcb i) - (i : ℝ) * D) + tol := fun i hi => by
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have hch_mono : ch (tBase i) ≤ ch (tcb i) := by
      have hsb := staticClockOk_hostReading_diff_bounds hh (hge i)
      have hnn : 0 ≤ Real.exp (-κ) * (tcb i - tBase i) :=
        mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hge i))
      linarith [hsb.1]
    have hch_j : ch (tcb j) - ch (tBase j) ≤ Real.exp κ * δ := by
      have hsb := staticClockOk_hostReading_diff_bounds hh (hge j)
      exact hsb.2.trans (mul_le_mul_of_nonneg_left hdelay (Real.exp_pos _).le)
    have hnom : (i : ℝ) * D + sOff ≤ (j : ℝ) * D + sOff := by
      have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hi2
      nlinarith
    have hdt := staticClockOk_devTimeOf_sub_bounds dep hh hd t₀ hnom
    have hdiff_s : ((j : ℝ) * D + sOff) - ((i : ℝ) * D + sOff) = ((j : ℝ) - (i : ℝ)) * D := by ring
    rw [hdiff_s] at hdt
    have ht_le : tBase i ≤ tBase j := by
      have hnn : 0 ≤ Real.exp (-κ) * (((j : ℝ) - (i : ℝ)) * D) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi2)) hD0)
      linarith [hdt.1]
    have hdh := staticClockOk_hostReading_diff_bounds hh ht_le
    have he2 : Real.exp κ * Real.exp κ = Real.exp (2 * κ) := by rw [← Real.exp_add]; congr 1; ring
    have hbase_drift : (ch (tBase j) - (j : ℝ) * D) - (ch (tBase i) - (i : ℝ) * D)
        ≤ (Real.exp (2 * κ) - 1) * (((j : ℝ) - (i : ℝ)) * D) := by
      have h1 : ch (tBase j) - ch (tBase i) ≤ Real.exp (2 * κ) * (((j : ℝ) - (i : ℝ)) * D) := by
        calc ch (tBase j) - ch (tBase i)
            ≤ Real.exp κ * (tBase j - tBase i) := hdh.2
          _ ≤ Real.exp κ * (Real.exp κ * (((j : ℝ) - (i : ℝ)) * D)) :=
              mul_le_mul_of_nonneg_left hdt.2 (Real.exp_pos _).le
          _ = Real.exp (2 * κ) * (((j : ℝ) - (i : ℝ)) * D) := by rw [← mul_assoc, he2]
      linarith
    have hji_le : ((j : ℝ) - (i : ℝ)) ≤ (win : ℝ) := by
      have : j - i ≤ win := by omega
      have h1 : ((j - i : ℕ) : ℝ) ≤ (win : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub hi2] at h1
    have he2_nn : 0 ≤ Real.exp (2 * κ) - 1 := by
      have hκ_nn : 0 ≤ 2 * κ := by
        have h1 : 0 ≤ Real.exp κ * δ := mul_nonneg (Real.exp_pos _).le hδ0
        have : 0 ≤ |PathSample.hostLogRateAt θ ω h 0| := abs_nonneg _
        linarith [(staticClockHostOk_logRate_bounds hh 0).2.2]
      linarith [Real.one_le_exp hκ_nn]
    have hdrift_w : (Real.exp (2 * κ) - 1) * (((j : ℝ) - (i : ℝ)) * D)
        ≤ (win : ℝ) * (Real.exp (2 * κ) - 1) * D := by
      have h1 : ((j : ℝ) - (i : ℝ)) * D ≤ (win : ℝ) * D := mul_le_mul_of_nonneg_right hji_le hD0
      calc (Real.exp (2 * κ) - 1) * (((j : ℝ) - (i : ℝ)) * D)
          ≤ (Real.exp (2 * κ) - 1) * ((win : ℝ) * D) := mul_le_mul_of_nonneg_left h1 he2_nn
        _ = (win : ℝ) * (Real.exp (2 * κ) - 1) * D := by ring
    linarith
  unfold slidingMinEnv
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf'
    (⟨j, Finset.mem_Icc.2 ⟨Nat.sub_le j win, le_rfl⟩⟩ : (Finset.Icc (j - win) j).Nonempty)
    (fun i => ch (tcb i) - (i : ℝ) * D)
  rw [heq]; linarith [hmin_le i hi]

end StaticClockOk

/-! ## Section 2: Exact closed-loop `slowRing` invariant & greedy freshness -/

section SlowRingExactAndFreshness

/-- Pure single-step update of `slowRing` at block `b`. -/
def devSlowStep (slowCap : ℕ+) (stride win : ℕ) (tol D : ℝ) (tcb rep : ℕ → ℝ)
    (b : ℕ) (slowRing : List (ℕ × ℝ)) : List (ℕ × ℝ) :=
  let ring := deviceRing (2 * win) tcb rep b
  let accBlocks := ((ring.drop (ring.length - win)).map Prod.fst).filter
    (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
  let acc := accBlocks.map fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)
  updateSlowRing slowCap stride slowRing acc

/-- Pure recursive `slowRing` state after `count` blocks (`0, ..., count - 1`). -/
def devSlowRingAt (slowCap : ℕ+) (stride win : ℕ) (tol D : ℝ) (tcb rep : ℕ → ℝ) :
    ℕ → List (ℕ × ℝ)
  | 0 => []
  | k + 1 =>
      devSlowStep slowCap stride win tol D tcb rep k
        (devSlowRingAt slowCap stride win tol D tcb rep k)

/-- Pure recursive trace of ALL strided accepted blocks pushed during `0, ..., count - 1`. -/
def devSlowAllPushes (stride win : ℕ) (tol D : ℝ) (tcb : ℕ → ℝ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
      let prev := devSlowAllPushes stride win tol D tcb k
      let canPush := match prev.getLast? with
        | none => true
        | some bLast => decide (bLast + stride ≤ k)
      if pauseGateAccepts win tol D tcb k = true ∧ canPush = true then prev ++ [k] else prev

private theorem ringValue_deviceRing_eq_slow {cap b j : ℕ} {tcb rep : ℕ → ℝ} (D : ℝ)
    (pick : ℝ × ℝ → ℝ) (hj : j ∈ lastBlocks cap b) :
    ringValue D pick (deviceRing cap tcb rep b) j = pick (tcb j, rep j) := by
  unfold ringValue deviceRing
  have hsome : ((lastBlocks cap b).find? fun i => decide (i = j)) = some j := by
    cases hf : (lastBlocks cap b).find? (fun i => decide (i = j)) with
    | none => exact absurd (List.find?_eq_none.mp hf j hj) (by simp)
    | some k =>
        have hkj : k = j := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (i = j)) hf)
        subst hkj; rfl
  rw [List.find?_map, show (fun e : ℕ × ℝ × ℝ => decide (e.1 = j))
    ∘ (fun i => (i, tcb i, rep i)) = fun i => decide (i = j) from rfl, hsome]; rfl

private theorem mem_lastBlocks_iff (cap b j : ℕ) :
    j ∈ lastBlocks cap b ↔ b + 1 - cap ≤ j ∧ j ≤ b := by
  unfold lastBlocks
  simp only [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨j - (b + 1 - cap), by omega, by omega⟩

private theorem deviceRing_drop_map_fst (win b : ℕ) (tcb rep : ℕ → ℝ) :
    ((deviceRing (2 * win) tcb rep b).drop
      ((deviceRing (2 * win) tcb rep b).length - win)).map Prod.fst
      = lastBlocks win b := by
  unfold deviceRing lastBlocks
  rw [List.length_map, List.length_range', ← List.map_drop, List.map_map]
  have hcomp : Prod.fst ∘ (fun i => (i, tcb i, rep i)) = id := rfl
  rw [hcomp, List.map_id, List.drop_range']
  congr 1 <;> omega

/-- For EVERY `k : ℕ` and `j ∈ lastBlocks win k`, `pauseGateAccepts` on `deviceRing (2 * win)`
agrees identically with `pauseGateAccepts` on the true callback stream `tcb`. -/
theorem pauseGateAccepts_deviceRing_eq {win k j : ℕ} {tol D : ℝ} {tcb rep : ℕ → ℝ}
    (hj : j ∈ lastBlocks win k) :
    pauseGateAccepts win tol D (ringValue D Prod.fst (deviceRing (2 * win) tcb rep k)) j
      = pauseGateAccepts win tol D tcb j := by
  obtain ⟨hj1, hj2⟩ := (mem_lastBlocks_iff win k j).mp hj
  have hj_ring : j ∈ lastBlocks (2 * win) k :=
    (mem_lastBlocks_iff (2 * win) k j).mpr ⟨by omega, hj2⟩
  unfold pauseGateAccepts slidingMinEnv
  rw [ringValue_deviceRing_eq_slow D Prod.fst hj_ring]
  congr 1; congr 1; congr 1
  refine Finset.inf'_congr _ rfl fun i hi => ?_
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  have hi_ring : i ∈ lastBlocks (2 * win) k :=
    (mem_lastBlocks_iff (2 * win) k i).mpr ⟨by omega, by omega⟩
  rw [ringValue_deviceRing_eq_slow D Prod.fst hi_ring]

private theorem devSlowAllPushes_props {stride win : ℕ} {tol D : ℝ} {tcb : ℕ → ℝ}
    (k : ℕ) :
    let ps := devSlowAllPushes stride win tol D tcb k
    (∀ p ∈ ps, p < k ∧ pauseGateAccepts win tol D tcb p = true)
      ∧ (∀ i (hi : i + 1 < ps.length), ps[i] + stride ≤ ps[i + 1])
      ∧ (∀ j < k, pauseGateAccepts win tol D tcb j = true →
          ∃ p ∈ ps, p ≤ j ∧ j < p + max 1 stride) := by
  induction k with
  | zero => exact ⟨fun _ h => by simp [devSlowAllPushes] at h,
      fun _ hi => by simp [devSlowAllPushes] at hi, fun _ h => by omega⟩
  | succ k ih =>
      obtain ⟨ih_mem, ih_gap, ih_cov⟩ := ih
      set prev := devSlowAllPushes stride win tol D tcb k
      set canPush := match prev.getLast? with
        | none => true
        | some bLast => decide (bLast + stride ≤ k)
      by_cases hcond : pauseGateAccepts win tol D tcb k = true ∧ canPush = true
      · have heq : devSlowAllPushes stride win tol D tcb (k + 1) = prev ++ [k] := by
          simp only [devSlowAllPushes, prev, canPush, hcond, and_self, ↓reduceIte]
        suffices ∀ ps : List ℕ, ps = prev ++ [k] →
            (∀ p ∈ ps, p < k + 1 ∧ pauseGateAccepts win tol D tcb p = true)
            ∧ (∀ i (hi : i + 1 < ps.length), ps[i] + stride ≤ ps[i + 1])
            ∧ (∀ j < k + 1, pauseGateAccepts win tol D tcb j = true →
                ∃ p ∈ ps, p ≤ j ∧ j < p + max 1 stride) from this _ heq
        rintro _ rfl
        refine ⟨fun p hp => ?_, fun i hi => ?_, fun j hj hacc => ?_⟩
        · rcases List.mem_append.mp hp with hp' | hp'
          · exact ⟨Nat.lt_succ_of_lt (ih_mem p hp').1, (ih_mem p hp').2⟩
          · simp only [List.mem_singleton] at hp'; rw [hp']; exact ⟨Nat.lt_succ_self k, hcond.1⟩
        · rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < prev.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact ih_gap i hlt
          · have hi_eq : i + 1 = prev.length := by omega
            have hne : prev ≠ [] := by intro h; simp [h] at hi_eq
            have hlast : prev.getLast? = some prev[i] := by
              rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
              congr 2; omega
            have hcp := hcond.2
            dsimp only [canPush] at hcp; rw [hlast, decide_eq_true_eq] at hcp
            rw [List.getElem_append_left (by omega),
              List.getElem_append_right (by omega)]
            simpa only [hi_eq, Nat.sub_self, List.getElem_singleton] using hcp
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjk
          · obtain ⟨p, hp, h1, h2⟩ := ih_cov j hlt hacc
            exact ⟨p, List.mem_append_left _ hp, h1, h2⟩
          · rw [hjk]
            exact ⟨k, List.mem_append_right _ (List.mem_singleton_self _), le_rfl, by omega⟩
      · have heq : devSlowAllPushes stride win tol D tcb (k + 1) = prev := by
          simp only [devSlowAllPushes, prev, canPush, hcond, ↓reduceIte]
        suffices ∀ ps : List ℕ, ps = prev →
            (∀ p ∈ ps, p < k + 1 ∧ pauseGateAccepts win tol D tcb p = true)
            ∧ (∀ i (hi : i + 1 < ps.length), ps[i] + stride ≤ ps[i + 1])
            ∧ (∀ j < k + 1, pauseGateAccepts win tol D tcb j = true →
                ∃ p ∈ ps, p ≤ j ∧ j < p + max 1 stride) from this _ heq
        rintro _ rfl
        refine ⟨fun p hp => ⟨Nat.lt_succ_of_lt (ih_mem p hp).1, (ih_mem p hp).2⟩, ih_gap,
          fun j hj hacc => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjk
        · exact ih_cov j hlt hacc
        · rw [hjk] at hacc ⊢
          have hncp : canPush ≠ true := fun hc => hcond ⟨hacc, hc⟩
          cases hlast : prev.getLast? with
          | none => simp [canPush, hlast] at hncp
          | some bLast =>
              have hnotle : ¬ (bLast + stride ≤ k) := by
                intro hle; apply hncp
                dsimp only [canPush]; rw [hlast, decide_eq_true_eq]; exact hle
              have hmem : bLast ∈ prev := List.mem_of_getLast? hlast
              exact ⟨bLast, hmem, (ih_mem bLast hmem).1.le, by omega⟩

private theorem pushBounded_drop_eq {α : Type} (cap : ℕ) (x : α) (l : List α) :
    pushBounded cap x (l.drop (l.length - cap))
      = (l ++ [x]).drop ((l ++ [x]).length - cap) := by
  unfold pushBounded
  rw [List.length_append, List.length_singleton, List.length_drop]
  by_cases h : l.length < cap
  · have h1 : l.length - cap = 0 := by omega
    have h2 : l.length + 1 - cap = 0 := by omega
    rw [h1, h2, List.drop_zero, List.drop_zero]
    have h3 : l.length - 0 + 1 - cap = 0 := by omega
    rw [h3, List.drop_zero]
  · have hle : cap ≤ l.length := le_of_not_gt h
    have h1 : l.length - (l.length - cap) + 1 - cap = 1 := by omega
    rw [h1]
    by_cases hc0 : cap = 0
    · subst hc0; simp
    · have hlt : l.length - cap < l.length := by omega
      have hdrop : (l.drop (l.length - cap) ++ [x]).drop 1
          = (l.drop (l.length - cap)).drop 1 ++ [x] := by
        rw [List.drop_append]
        have hl : 1 ≤ (l.drop (l.length - cap)).length := by rw [List.length_drop]; omega
        rw [show 1 - (l.drop (l.length - cap)).length = 0 by omega, List.drop_zero]
      rw [hdrop, List.drop_drop,
        show l.length - cap + 1 = l.length + 1 - cap by omega]
      rw [List.drop_append]
      have hl2 : l.length + 1 - cap ≤ l.length := by omega
      rw [show l.length + 1 - cap - l.length = 0 by omega, List.drop_zero]

private theorem devSlowAllPushes_mono_getLast? {stride win : ℕ} {tol D : ℝ} {tcb : ℕ → ℝ}
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) {b₁ : ℕ}
    (hl1 : (devSlowAllPushes stride win tol D tcb k₁).getLast? = some b₁) :
    ∃ b₂, (devSlowAllPushes stride win tol D tcb k₂).getLast? = some b₂ ∧ b₁ ≤ b₂ := by
  induction h12 with
  | refl => exact ⟨b₁, hl1, le_rfl⟩
  | @step m hm ih =>
      obtain ⟨bm, hlm, hbm⟩ := ih
      set prev := devSlowAllPushes stride win tol D tcb m
      set canPush := match prev.getLast? with
        | none => true
        | some bLast => decide (bLast + stride ≤ m)
      by_cases hcond : pauseGateAccepts win tol D tcb m = true ∧ canPush = true
      · have heq : devSlowAllPushes stride win tol D tcb (m + 1) = prev ++ [m] := by
          simp only [devSlowAllPushes, prev, canPush, hcond, and_self, ↓reduceIte]
        rw [heq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        have hm_lt : bm < m := ((devSlowAllPushes_props m).1 bm (List.mem_of_getLast? hlm)).1
        exact ⟨m, rfl, by omega⟩
      · have heq : devSlowAllPushes stride win tol D tcb (m + 1) = prev := by
          simp only [devSlowAllPushes, prev, canPush, hcond, ↓reduceIte]
        rw [heq]; exact ⟨bm, hlm, hbm⟩

/-- **Exact characterization of `devSlowRingAt` (`devSlowRingAt_eq_allPushes`):**
for `1 ≤ stride`, `devSlowRingAt` never pushes a stale `bAcc < k` and equals the last `slowCap`
elements of `devSlowAllPushes` mapped with `fun j => (j, rep j - j * D)`. -/
theorem devSlowRingAt_eq_allPushes (slowCap : ℕ+) {stride win : ℕ} (hstr : 1 ≤ stride)
    (hwin : 1 ≤ win) (tol D : ℝ) (tcb rep : ℕ → ℝ) (k : ℕ) :
    devSlowRingAt slowCap stride win tol D tcb rep k
      = ((devSlowAllPushes stride win tol D tcb k).drop
          ((devSlowAllPushes stride win tol D tcb k).length - (slowCap : ℕ))).map
            fun j => (j, rep j - (j : ℝ) * D) := by
  induction k with
  | zero => simp [devSlowRingAt, devSlowAllPushes]
  | succ k ih =>
      set prev := devSlowAllPushes stride win tol D tcb k
      set f : ℕ → ℕ × ℝ := fun j => (j, rep j - (j : ℝ) * D)
      set ring := deviceRing (2 * win) tcb rep k
      set accBlocks := ((ring.drop (ring.length - win)).map Prod.fst).filter
        (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
      set acc := accBlocks.map fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)
      have haccB : accBlocks = (lastBlocks win k).filter (pauseGateAccepts win tol D tcb) := by
        dsimp only [accBlocks, ring]
        rw [deviceRing_drop_map_fst win k tcb rep]
        exact List.filter_congr fun j hj => pauseGateAccepts_deviceRing_eq hj
      have hacc : acc = accBlocks.map f := by
        dsimp only [acc, f]
        refine List.map_congr_left fun j hj => ?_
        rw [haccB] at hj
        have hjw : j ∈ lastBlocks win k := (List.mem_filter.mp hj).1
        obtain ⟨h1, h2⟩ := (mem_lastBlocks_iff win k j).mp hjw
        have hjr : j ∈ lastBlocks (2 * win) k :=
          (mem_lastBlocks_iff (2 * win) k j).mpr ⟨by omega, h2⟩
        rw [ringValue_deviceRing_eq_slow D Prod.snd hjr]
      have hlast_drop : (prev.drop (prev.length - (slowCap : ℕ))).getLast? = prev.getLast? := by
        cases hprev : prev with
        | nil => simp
        | cons a tl =>
            have hne : (a :: tl).drop ((a :: tl).length - (slowCap : ℕ)) ≠ [] := by
              intro hemp
              have hlen := congrArg List.length hemp
              rw [List.length_drop, List.length_nil] at hlen
              have hcap : 1 ≤ (slowCap : ℕ) := slowCap.pos
              simp only [List.length_cons] at hlen; omega
            rw [List.getLast?_eq_some_getLast hne,
              List.getLast?_eq_some_getLast (List.cons_ne_nil a tl),
              List.getLast_drop hne]
      have hsr_last : ((prev.drop (prev.length - (slowCap : ℕ))).map f).getLast?
          = prev.getLast?.map f := by
        rw [List.getLast?_map, hlast_drop]
      change updateSlowRing slowCap stride
        (devSlowRingAt slowCap stride win tol D tcb rep k) acc = _
      rw [ih]
      by_cases hacc_k : pauseGateAccepts win tol D tcb k = true
      · have hk_last : accBlocks.getLast? = some k := by
          rw [haccB]
          have hlb : lastBlocks win k = (lastBlocks win k).dropLast ++ [k] := by
            unfold lastBlocks
            have hne : (List.range' (k + 1 - win) (k + 1 - (k + 1 - win))) ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            have hlast : (List.range' (k + 1 - win) (k + 1 - (k + 1 - win))).getLast hne = k := by
              rw [List.getLast_range']; simp
            exact (List.dropLast_append_getLast hne).symm.trans (by rw [hlast])
          rw [hlb, List.filter_append, List.filter_cons, hacc_k, List.filter_nil]
          simp only [↓reduceIte, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        have hacc_last : acc.getLast? = some (f k) := by
          rw [hacc, List.getLast?_map, hk_last]; rfl
        unfold updateSlowRing; rw [hacc_last, hsr_last]
        cases hpl : prev.getLast? with
        | none =>
            simp only [Option.map_none, ↓reduceIte, devSlowAllPushes, prev, hpl, hacc_k, and_self]
            have hpb := pushBounded_drop_eq (slowCap : ℕ) (f k) (prev.map f)
            simpa only [List.map_drop, List.map_append, List.map_singleton, List.length_map,
              List.length_append, List.length_singleton, f] using hpb
        | some bLast =>
            simp only [Option.map_some, f, devSlowAllPushes, prev, hpl, hacc_k, true_and]
            by_cases hcp : bLast + stride ≤ k
            · simp only [hcp, decide_true, ↓reduceIte]
              have hpb := pushBounded_drop_eq (slowCap : ℕ) (f k) (prev.map f)
              simpa only [List.map_drop, List.map_append, List.map_singleton, List.length_map,
                List.length_append, List.length_singleton, f] using hpb
            · simp only [hcp, decide_false, Bool.false_eq_true, ↓reduceIte]
      · -- `k` is NOT accepted: show `updateSlowRing` CANNOT push ANY `bAcc < k`!
        have hno_push_all : devSlowAllPushes stride win tol D tcb (k + 1) = prev := by
          unfold devSlowAllPushes; dsimp only
          exact ite_eq_right fun h => hacc_k h.1
        rw [hno_push_all]
        unfold updateSlowRing; rw [hacc, List.getLast?_map]
        cases hlast_b : accBlocks.getLast? with
        | none => rfl
        | some bAcc =>
            have hbAcc_mem : bAcc ∈ accBlocks := List.mem_of_getLast? hlast_b
            rw [haccB, List.mem_filter] at hbAcc_mem
            have hbAcc_le : bAcc ≤ k := ((mem_lastBlocks_iff win k bAcc).mp hbAcc_mem.1).2
            have hbAcc_lt : bAcc < k := lt_of_le_of_ne hbAcc_le fun heq => by
              subst heq; exact hacc_k hbAcc_mem.2
            obtain ⟨p, hp_mem, hp_le, hp_lt⟩ :=
              (devSlowAllPushes_props k).2.2 bAcc hbAcc_lt hbAcc_mem.2
            have hne_prev : prev ≠ [] := List.ne_nil_of_mem hp_mem
            have hbLast : prev.getLast? = some (prev.getLast hne_prev) :=
              List.getLast?_eq_some_getLast hne_prev
            set bLast := prev.getLast hne_prev
            have hp_le_bLast : p ≤ bLast := by
              obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hp_mem
              have hmono : ∀ i j (hi : i < prev.length) (hj : j < prev.length),
                  i ≤ j → prev[i] ≤ prev[j] := by
                intro i j hi hj hij
                induction hij with
                | refl => exact le_rfl
                | @step m hm ih =>
                    exact (ih (by omega)).trans (by linarith [(devSlowAllPushes_props k).2.1 m hj])
              have hbl_eq : bLast = prev[prev.length - 1]'(Nat.sub_lt
                  (List.length_pos_of_ne_nil hne_prev) Nat.zero_lt_one) :=
                List.getLast_eq_getElem hne_prev
              have hidx_prev : idx < prev.length := hidx_lt
              rw [hbl_eq]; exact hmono idx (prev.length - 1) hidx_prev _ (by omega)
            have hmax : max 1 stride = stride := max_eq_right hstr
            rw [hmax] at hp_lt
            have hnot_cp : ¬ (bLast + stride ≤ bAcc) := by omega
            simp only [Option.map_some, hsr_last, hbLast, f, decide_eq_false hnot_cp,
              Bool.false_eq_true, ↓reduceIte]

/-- **Exact greedy freshness for `devSlowRingAt` (`devSlowRingAt_full_and_fresh_of_unacc_le`):**
if `1 ≤ stride`, `1 ≤ win`, `span_blk = (slowCap + 1) * stride + L_slack ≤ b + 1`, and at most
`L_slack` blocks in `[b + 1 - span_blk, b]` fail `pauseGateAccepts`, then
`sr := devSlowRingAt ... (b + 1)` has full length `slowCap`, consecutive entries spaced by
`≥ stride`, and every entry inside `[b + 1 - span_blk, b]`! -/
theorem devSlowRingAt_full_and_fresh_of_unacc_le (slowCap : ℕ+) {stride win L_slack b : ℕ}
    (hstr : 1 ≤ stride) (hwin : 1 ≤ win) (tol D : ℝ) (tcb rep : ℕ → ℝ)
    (hb : ((slowCap : ℕ) + 1) * stride + L_slack ≤ b + 1)
    (hunacc : ((Finset.Icc (b + 1 - (((slowCap : ℕ) + 1) * stride + L_slack)) b).filter
      fun k => pauseGateAccepts win tol D tcb k ≠ true).card ≤ L_slack) :
    let span := ((slowCap : ℕ) + 1) * stride + L_slack
    let k₀ := b + 1 - span
    let sr := devSlowRingAt slowCap stride win tol D tcb rep (b + 1)
    sr.length = (slowCap : ℕ)
      ∧ (∀ e ∈ sr, k₀ ≤ e.1 ∧ e.1 ≤ b ∧ e.2 = rep e.1 - (e.1 : ℝ) * D)
      ∧ (∀ i (hi : i + 1 < sr.length), sr[i].1 + stride ≤ sr[i + 1].1) := by
  intro span k₀ sr
  set ps := devSlowAllPushes stride win tol D tcb (b + 1)
  have hsr_eq : sr = (ps.drop (ps.length - (slowCap : ℕ))).map fun j => (j, rep j - (j : ℝ) * D) :=
    devSlowRingAt_eq_allPushes slowCap hstr hwin tol D tcb rep (b + 1)
  obtain ⟨hps_mem, hps_gap, hps_cov⟩ := devSlowAllPushes_props (stride := stride) (win := win)
    (tol := tol) (D := D) (tcb := tcb) (b + 1)
  -- Count pushes in `[k₀, b]` via the covering inequality:
  let Unacc := (Finset.Icc k₀ b).filter fun k => pauseGateAccepts win tol D tcb k ≠ true
  let Pwin := (Finset.Icc k₀ b).filter fun k => k ∈ ps
  have hcov_set : Finset.Icc k₀ b
      ⊆ Unacc ∪ (Finset.Ico k₀ (k₀ + (stride - 1))
          ∪ Pwin.biUnion fun p => Finset.Ico p (p + stride)) := by
    intro k hk
    by_cases hacc : pauseGateAccepts win tol D tcb k = true
    · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      obtain ⟨p, hp_mem, hp_le, hp_lt⟩ := hps_cov k (by omega) hacc
      have hmax : max 1 stride = stride := max_eq_right hstr
      rw [hmax] at hp_lt
      by_cases hpk0 : k₀ ≤ p
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpk0, by omega⟩,
          hp_mem⟩, Finset.mem_Ico.mpr ⟨hp_le, hp_lt⟩⟩
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        exact Finset.mem_Ico.mpr ⟨hk1, by omega⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hacc⟩)
  have hcard_le : span ≤ Unacc.card + ((stride - 1) + Pwin.card * stride) := by
    have hIcc : (Finset.Icc k₀ b).card = span := by rw [Nat.card_Icc]; omega
    calc span = (Finset.Icc k₀ b).card := hIcc.symm
      _ ≤ (Unacc ∪ (Finset.Ico k₀ (k₀ + (stride - 1))
            ∪ Pwin.biUnion fun p => Finset.Ico p (p + stride))).card := Finset.card_le_card hcov_set
      _ ≤ Unacc.card + (Finset.Ico k₀ (k₀ + (stride - 1))
            ∪ Pwin.biUnion fun p => Finset.Ico p (p + stride)).card := Finset.card_union_le _ _
      _ ≤ Unacc.card + ((Finset.Ico k₀ (k₀ + (stride - 1))).card
            + (Pwin.biUnion fun p => Finset.Ico p (p + stride)).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ Unacc.card + ((stride - 1) + ∑ p ∈ Pwin, (Finset.Ico p (p + stride)).card) := by
          have h1 : (Finset.Ico k₀ (k₀ + (stride - 1))).card = stride - 1 := by
            rw [Nat.card_Ico]; omega
          rw [h1]
          exact Nat.add_le_add_left (Nat.add_le_add_left Finset.card_biUnion_le _) _
      _ = Unacc.card + ((stride - 1) + Pwin.card * stride) := by
          simp only [Nat.card_Ico, Nat.add_sub_cancel_left, Finset.sum_const, smul_eq_mul]
  have hPwin_ge : (slowCap : ℕ) + 1 ≤ Pwin.card := by
    have hu : Unacc.card ≤ L_slack := hunacc
    have hst : stride - 1 + 1 = stride := Nat.sub_add_cancel hstr
    have h1 : (slowCap : ℕ) * stride + 1 ≤ Pwin.card * stride := by
      dsimp only [span] at hcard_le; nlinarith
    nlinarith
  have hps_nodup : ps.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hlt_imp : ∀ a c : Fin ps.length, a.val < c.val → ps[a.val] < ps[c.val] := fun a c hac => by
      have : ∀ d (hd : a.val + d + 1 < ps.length), ps[a.val]'(by omega) < ps[a.val + d + 1]'hd := by
        intro d; induction d with
        | zero => intro hd; have := hps_gap a.val hd; dsimp only [ps] at *; linarith
        | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            have h2 := hps_gap (a.val + d + 1) (by omega)
            have hidx_eq : a.val + (d + 1) + 1 = a.val + d + 1 + 1 := by omega
            have helem : (devSlowAllPushes stride win tol D tcb (b + 1))[a.val + (d + 1) + 1]'hd
                = (devSlowAllPushes stride win tol D tcb (b + 1))[a.val + d + 1 + 1]'(by omega) :=
              by congr 1
            dsimp only [ps] at *; rw [helem]; linarith
      have hd : c.val = a.val + (c.val - a.val - 1) + 1 := by omega
      have h1 := this (c.val - a.val - 1) (by omega)
      simpa only [← hd] using h1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact absurd hij (hlt_imp i j hlt).ne
    · exact absurd hij.symm (hlt_imp j i hgt).ne
  have hps_ge : (slowCap : ℕ) ≤ ps.length := by
    have hsub : Pwin ⊆ ps.toFinset := fun x hx => List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hps_nodup] at h1; omega
  have hps_ge_k0 : ∀ idx, ps.length - (slowCap : ℕ) ≤ idx → (hidx : idx < ps.length) →
      k₀ ≤ ps[idx] := by
    intro idx hlo hlt
    by_contra hlt_k0; push Not at hlt_k0
    have hmono : ∀ i j (hi : i < ps.length) (hj : j < ps.length), i ≤ j → ps[i] ≤ ps[j] := by
      intro i j hi hj hij
      induction hij with
      | refl => exact le_rfl
      | @step m hm ih => exact (ih (by omega)).trans (by linarith [hps_gap m hj])
    have hsub : Pwin ⊆ (Finset.Ico (idx + 1) ps.length).image
        (fun i => if hi : i < ps.length then ps[i] else 0) := by
      intro x hx
      obtain ⟨hx_icc, hx_mem⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hx_mem
      have hj_gt : idx < j := by
        by_contra hle; push Not at hle
        have := hmono j idx hj_lt hlt hle
        have := (Finset.mem_Icc.mp hx_icc).1
        omega
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj_gt, hj_lt⟩, ?_⟩
      simp [hj_lt]
    have h1 : Pwin.card ≤ ps.length - (idx + 1) := by
      calc Pwin.card ≤ ((Finset.Ico (idx + 1) ps.length).image _).card := Finset.card_le_card hsub
        _ ≤ (Finset.Ico (idx + 1) ps.length).card := Finset.card_image_le
        _ = ps.length - (idx + 1) := Nat.card_Ico _ _
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hsr_eq, List.length_map, List.length_drop]; omega
  · intro e he
    rw [hsr_eq, List.mem_map] at he
    obtain ⟨j, hj, rfl⟩ := he
    obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hj
    rw [List.length_drop] at hi_lt
    rw [List.getElem_drop]
    have hidx : ps.length - (slowCap : ℕ) + i < ps.length := by omega
    refine ⟨hps_ge_k0 _ (Nat.le_add_right _ _) hidx, ?_, rfl⟩
    have hlt := (hps_mem _ (List.getElem_mem hidx)).1; omega
  · intro i hi
    simp only [hsr_eq, List.length_map, List.length_drop] at hi
    simp only [hsr_eq, List.getElem_map, List.getElem_drop]
    have h1 : ps.length - (slowCap : ℕ) + i + 1 < ps.length := by omega
    simpa only [Nat.add_assoc] using hps_gap (ps.length - (slowCap : ℕ) + i) h1

/-- **Chunk anchor union cardinality bound (`devSlowRingAt_chunk_union_card_le`):**
for any chunk `[b₀, b₀ + L_exit)`, ALL anchors appearing in `devSlowRingAt ... (b + 1)` for ANY
`b ∈ [b₀, b₀ + L_exit)` are contained in a single `tcb`-only `Finset ℕ` of size at most
`slowCap + L_exit / stride + 1` (provided `sr(b₀)` is fresh in `[k₀, b₀]` or unconditionally
taking the last `slowCap + L_exit / stride + 1` elements of `devSlowAllPushes ... (b₀ + L_exit)`!).
-/
theorem devSlowRingAt_chunk_union_subset_tail (slowCap : ℕ+) {stride win b₀ L_exit : ℕ}
    (hstr : 1 ≤ stride) (hwin : 1 ≤ win) (tol D : ℝ) (tcb rep : ℕ → ℝ) :
    let psEnd := devSlowAllPushes stride win tol D tcb (b₀ + L_exit)
    let M := (slowCap : ℕ) + L_exit / stride + 1
    let S_all : Finset ℕ := (psEnd.drop (psEnd.length - M)).toFinset
    S_all.card ≤ M
      ∧ (∀ b, b₀ ≤ b → b < b₀ + L_exit →
          ∀ e ∈ devSlowRingAt slowCap stride win tol D tcb rep (b + 1), e.1 ∈ S_all) := by
  intro psEnd M S_all
  have hcard : S_all.card ≤ M := by
    calc S_all.card ≤ (psEnd.drop (psEnd.length - M)).length := List.toFinset_card_le _
      _ = psEnd.length - (psEnd.length - M) := List.length_drop
      _ ≤ M := by
          have : ∀ x y : ℕ, x - (x - y) ≤ y := fun x y => by omega
          exact this psEnd.length M
  refine ⟨hcard, fun b hb0 hb1 e he => ?_⟩
  rw [devSlowRingAt_eq_allPushes slowCap hstr hwin tol D tcb rep (b + 1), List.mem_map] at he
  obtain ⟨j, hj, rfl⟩ := he
  -- Note `devSlowAllPushes ... (b + 1)` is a PREFIX of `psEnd` with at most `L_exit / stride + 1`
  -- elements appended after `b + 1`!
  have hprefix : ∀ k₁ k₂, k₁ ≤ k₂ →
      ∃ suf, devSlowAllPushes stride win tol D tcb k₂
        = devSlowAllPushes stride win tol D tcb k₁ ++ suf
        ∧ ∀ x ∈ suf, k₁ ≤ x ∧ x < k₂ := by
    intro k₁ k₂ h12
    induction h12 with
    | refl => exact ⟨[], by simp, fun _ h => by simp at h⟩
    | @step m hm ih =>
        obtain ⟨suf, hsuf, hmem⟩ := ih
        set prev := devSlowAllPushes stride win tol D tcb m
        set canPush := match prev.getLast? with
          | none => true
          | some bLast => decide (bLast + stride ≤ m)
        by_cases hcond : pauseGateAccepts win tol D tcb m = true ∧ canPush = true
        · have heq : devSlowAllPushes stride win tol D tcb (m + 1) = prev ++ [m] := by
            simp only [devSlowAllPushes, prev, canPush, hcond, and_self, ↓reduceIte]
          refine ⟨suf ++ [m], by rw [heq, hsuf, List.append_assoc], fun x hx => ?_⟩
          rcases List.mem_append.mp hx with hx' | hx'
          · exact ⟨(hmem x hx').1, Nat.lt_succ_of_lt (hmem x hx').2⟩
          · simp only [List.mem_singleton] at hx'; subst hx'; exact ⟨hm, Nat.lt_succ_self x⟩
        · have heq : devSlowAllPushes stride win tol D tcb (m + 1) = prev := by
            simp only [devSlowAllPushes, prev, canPush, hcond, ↓reduceIte]
          exact ⟨suf, by rw [heq, hsuf],
            fun x hx => ⟨(hmem x hx).1, Nat.lt_succ_of_lt (hmem x hx).2⟩⟩
  obtain ⟨suf, hsuf_eq, hsuf_mem⟩ := hprefix (b + 1) (b₀ + L_exit) (by omega)
  set psB := devSlowAllPushes stride win tol D tcb (b + 1)
  -- Bound `suf.length ≤ L_exit / stride + 1` using consecutive spacing `≥ stride` in `psEnd`:
  have hsuf_len : suf.length ≤ L_exit / stride + 1 := by
    by_cases h0 : suf.length = 0
    · rw [h0]; exact Nat.zero_le _
    · have h1 : (suf.length - 1) * stride ≤ suf[suf.length - 1]'(by omega) - suf[0]'(by omega) := by
        have hgap := (devSlowAllPushes_props (stride := stride) (win := win) (tol := tol)
          (D := D) (tcb := tcb) (b₀ + L_exit)).2.1
        have hstep : ∀ d (hd : d < suf.length),
            suf[0]'(by omega) + d * stride ≤ suf[d]'hd := by
          intro d; induction d with
          | zero => intro _; simp
          | succ d ih =>
              intro hd
              have hih := ih (by omega)
              have hi_lt : psB.length + d + 1 < psEnd.length := by
                rw [show psEnd = psB ++ suf from hsuf_eq, List.length_append]; omega
              have hg := hgap (psB.length + d) hi_lt
              have he1 : psEnd[psB.length + d]'(by omega) = suf[d]'(by omega) := by
                simp only [psEnd, hsuf_eq]
                rw [List.getElem_append_right (Nat.le_add_right _ _)]
                simp
              have he2 : psEnd[psB.length + d + 1]'hi_lt = suf[d + 1]'hd := by
                simp only [psEnd, hsuf_eq]
                rw [List.getElem_append_right (by omega)]
                congr 1; omega
              rw [he1, he2] at hg
              nlinarith
        have hlast := hstep (suf.length - 1) (by omega)
        omega
      have hlo := (hsuf_mem _ (List.getElem_mem (show 0 < suf.length by omega))).1
      have hhi := (hsuf_mem _ (List.getElem_mem (show suf.length - 1 < suf.length by omega))).2
      have hdiff : suf[suf.length - 1]'(by omega) - suf[0]'(by omega) ≤ L_exit := by omega
      have hmul : (suf.length - 1) * stride ≤ L_exit := h1.trans hdiff
      have hdiv : suf.length - 1 ≤ L_exit / stride := (Nat.le_div_iff_mul_le hstr).mpr hmul
      omega
  obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hj
  rw [List.length_drop] at hi_lt
  rw [List.getElem_drop]
  have hi_psB : psB.length - (slowCap : ℕ) + i < psB.length := by omega
  have hpsEnd_len : psEnd.length = psB.length + suf.length := by
    rw [show psEnd = psB ++ suf from hsuf_eq, List.length_append]
  have hidx_ge : psEnd.length - M ≤ psB.length - (slowCap : ℕ) + i := by
    dsimp only [M]; omega
  refine List.mem_toFinset.mpr ?_
  have heq_elem : psB[psB.length - (slowCap : ℕ) + i]'hi_psB
      = (psEnd.drop (psEnd.length - M))[psB.length - (slowCap : ℕ) + i - (psEnd.length - M)]'(by
          rw [List.length_drop]; omega) := by
    rw [List.getElem_drop]
    have hidx_eq : psEnd.length - M + (psB.length - (slowCap : ℕ) + i - (psEnd.length - M))
        = psB.length - (slowCap : ℕ) + i := by omega
    have hget_end :
        psEnd[psEnd.length - M + (psB.length - (slowCap : ℕ) + i - (psEnd.length - M))]'(by omega)
        = psEnd[psB.length - (slowCap : ℕ) + i]'(by omega) := by congr 1
    rw [hget_end]
    have hget_app : ∀ L (hL : L = psB ++ suf) (hidx : psB.length - (slowCap : ℕ) + i < L.length),
        psB[psB.length - (slowCap : ℕ) + i]'hi_psB = L[psB.length - (slowCap : ℕ) + i]'hidx := by
      rintro _ rfl _; exact (List.getElem_append_left hi_psB).symm
    exact hget_app psEnd hsuf_eq (by omega)
  rw [heq_elem]
  exact List.getElem_mem _

private theorem unifiedStepHost_slowRings_other [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h₀ : H) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ) :
    ((∀ frames rep, e.obs ≠ .handed frames rep) →
      (unifiedStepHost Nat.floor Int.floor cfg up h₀ st e).1.capSlowRing = st.capSlowRing)
    ∧ (∀ r : Fin R, (∀ outs rep, e.obs ≠ .asked r outs rep) →
      (unifiedStepHost Nat.floor Int.floor cfg up h₀ st e).1.outSlowRing r
        = st.outSlowRing r) := by
  unfold unifiedStepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := e.reading }
  have h0 : st0.capSlowRing = st.capSlowRing ∧ st0.outSlowRing = st.outSlowRing := by
    dsimp only [st0]; split_ifs <;> exact ⟨rfl, rfl⟩
  constructor
  · intro hne; cases hobs : e.obs with
    | handed f r => exact (hne f r hobs).elim
    | asked _ _ _ => exact h0.1
    | timer => unfold unifiedStepTimer; dsimp only; split_ifs <;> exact h0.1
    | received _ m _ _ =>
        unfold unifiedStepReceived; dsimp only; cases m with
        | ping _ | edgeReport _ _ => dsimp only; split_ifs <;> exact h0.1
        | pong _ _ _ =>
            unfold unifiedReceivePong; dsimp only
            by_cases hh : h₀ = cfg.sender
            · simp only [hh, ↓reduceIte]
              set pe := unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                up.knobs.slopePenFrac up.base
              cases pe _ _ <;> exact h0.1
            · simp only [hh, ↓reduceIte]; split_ifs <;> exact h0.1
        | sync _ =>
            dsimp only; split_ifs; · exact h0.1
            · unfold unifiedApplySync; dsimp only; split_ifs <;> exact h0.1
        | audio _ _ _ _ _ _ =>
            dsimp only; split_ifs; · exact h0.1
            · unfold unifiedReceiveAudio unifiedApplySync; dsimp only; split_ifs <;> exact h0.1
        | feedback _ _ _ =>
            dsimp only; split_ifs
            · unfold unifiedReceiveFeedback; exact h0.1
            · exact h0.1
  · intro r hne; cases hobs : e.obs with
    | handed _ _ => dsimp only [unifiedStepHanded]; rw [h0.2]
    | asked r' o' rep' =>
        have hrr : r' ≠ r := fun heq => hne o' rep' (by rw [hobs, heq])
        simp [unifiedStepAsked, Function.update_of_ne (Ne.symm hrr), h0.2]
    | timer => unfold unifiedStepTimer; dsimp only; split_ifs <;> rw [h0.2]
    | received _ m _ _ =>
        unfold unifiedStepReceived; dsimp only; cases m with
        | ping _ | edgeReport _ _ => dsimp only; split_ifs <;> rw [h0.2]
        | pong _ _ _ =>
            unfold unifiedReceivePong; dsimp only
            by_cases hh : h₀ = cfg.sender
            · simp only [hh, ↓reduceIte]
              set pe := unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                up.knobs.slopePenFrac up.base
              cases pe _ _ <;> rw [h0.2]
            · simp only [hh, ↓reduceIte]; split_ifs <;> rw [h0.2]
        | sync _ =>
            dsimp only; split_ifs; · rw [h0.2]
            · unfold unifiedApplySync; dsimp only; split_ifs <;> rw [h0.2]
        | audio _ _ _ _ _ _ =>
            dsimp only; split_ifs; · rw [h0.2]
            · unfold unifiedReceiveAudio unifiedApplySync; dsimp only; split_ifs <;> rw [h0.2]
        | feedback _ _ _ =>
            dsimp only; split_ifs
            · unfold unifiedReceiveFeedback; rw [h0.2]
            · rw [h0.2]

private theorem runUnifiedHostStep_append_one_slow [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h₀ : H) (vs : List (Event H R (Msg H R ℝ × CodedSend)))
    (ev : Event H R (Msg H R ℝ × CodedSend)) :
    (runUnifiedHostStep Nat.floor Int.floor cfg up h₀ ((vs ++ [ev]).map toHostEvent)).1
      = (unifiedStepHost Nat.floor Int.floor cfg up h₀
          (runUnifiedHostStep Nat.floor Int.floor cfg up h₀ (vs.map toHostEvent)).1
          (toHostEvent ev)).1 := by
  rw [List.map_append, List.map_singleton]; unfold runUnifiedHostStep
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem pushBounded_deviceRing_step_slow (cap : ℕ) (tcb rep : ℕ → ℝ) (b : ℕ) :
    pushBounded cap (b, tcb b, rep b) (if b = 0 then [] else deviceRing cap tcb rep (b - 1))
      = deviceRing cap tcb rep b := by
  by_cases hc : cap = 0
  · subst hc; unfold pushBounded deviceRing lastBlocks; simp
  · by_cases hb : b = 0
    · subst hb; unfold pushBounded deviceRing lastBlocks
      have h1 : 1 - cap = 0 := by omega
      simp [h1]
    · simp only [hb, ↓reduceIte]
      unfold deviceRing lastBlocks pushBounded
      rw [← List.map_singleton (f := fun i => (i, tcb i, rep i)), ← List.map_append,
        List.length_map, List.length_range', ← List.map_drop]
      congr 1
      have hrc : ∀ a m, List.range' a m ++ [a + m] = List.range' a (m + 1) := by
        intro a m; induction m generalizing a with
        | zero => simp
        | succ m ih =>
            rw [List.range'_succ, List.cons_append,
              show a + (m + 1) = (a + 1) + m by omega, ih (a + 1), ← List.range'_succ]
      have hsum : b - 1 + 1 - cap + (b - 1 + 1 - (b - 1 + 1 - cap)) = b := by omega
      rw [show [b] = [b - 1 + 1 - cap + (b - 1 + 1 - (b - 1 + 1 - cap))] by rw [hsum], hrc,
        List.drop_range']
      congr 1 <;> omega

private theorem handle_handedNext_askedNext_slow [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (st : CodedState H R Msg) (h : H)
    (t : Time) (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).handedNext = st.handedNext
      ∧ (st.handle σ w la h t obs).askedNext = st.askedNext := by
  have hf := CodedState.sendAll_fields w h t (st.held h ∪ obs.frames)
    (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).sends (st.observe w h t obs)
  exact ⟨hf.2.2.1, hf.2.2.2.1⟩

private theorem unifiedHostStateAt_of_views_slow [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    (h : H) (n : ℕ) {vs : List (Event H R (Msg H R ℝ × CodedSend))}
    (hv : ((unifiedSolution dep lookahead c u knobs).states w la n).views h = vs) :
    unifiedHostStateAt dep lookahead c u knobs w la h n
      = (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) h (vs.map toHostEvent)).1 := by
  unfold unifiedHostStateAt; rw [hv]

/-- **Exact closed-loop `capSlowRing` / `outSlowRing` invariant
(`unifiedHostStateAt_slowRings_exact`):** at every run step `n`, `stS.capSlowRing` and
`stR.outSlowRing r` equal `devSlowRingAt` evaluated on the exact host-clock callback times and
safe reports. -/
theorem unifiedHostStateAt_slowRings_exact [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u knobs
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let cs := σ.states w la n
    let stS := unifiedHostStateAt dep lookahead c u knobs w la dep.sender n
    stS.capSlowRing = devSlowRingAt knobs.devSlowCap up.capSlowStride win
        (gateTol physRateBound win cfg.blockDur) cfg.blockDur
        (fun b => (w.clock dep.sender).read (w.source.handed b))
        (unifiedCapSafeRep dep knobs w) cs.handedNext
      ∧ ∀ r : Fin R,
          let stR := unifiedHostStateAt dep lookahead c u knobs w la (dep.host r) n
          let outD := cfg.outBlockDur r
          let outStride := devSlowStride Nat.floor knobs.slowStrideDur outD
          stR.outSlowRing r = devSlowRingAt knobs.devSlowCap outStride win
            (gateTol physRateBound win outD) outD
            (fun b => (w.clock (dep.host r)).read ((w.speaker r).asked b))
            (unifiedOutSafeRep dep knobs w r) (cs.askedNext r) := by
  intro σ w cfg up win
  have hwin_eq : up.base.devWin = win := rfl
  induction n with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ k ih =>
      obtain ⟨ihCap, ihOut⟩ := ih
      have hrings := unifiedHostStateAt_devRings_exact dep lookahead c u knobs p la k
      obtain ⟨hcapCnt, hcapRing, houtRings⟩ := hrings
      set cs := σ.states w la k
      obtain ⟨e₀, he₀⟩ := earliest_exists (cs.toState.key w) cs.toState.due_ne_nil
      have hmem := (earliest_spec _ _ _ he₀).1
      have hstep_eq : σ.states w la (k + 1) = cs.step σ w la := rfl
      rcases cs.toState.mem_due hmem with rfl | ⟨r₀, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · -- Case 1: `.handed cs.handedNext`
        have hnext : σ.states w la (k + 1) =
            { cs.handle σ w la dep.sender (w.source.handed cs.handedNext)
                (.handed ((w.source.brings cs.handedNext).map fun n => (n, w.target n))
                  (w.source.reported cs.handedNext)) with handedNext := cs.handedNext + 1 } := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only; rfl
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock dep.sender).read (w.source.handed cs.handedNext),
            .handed ((w.source.brings cs.handedNext).map fun n => (n, w.target n))
              (w.source.reported cs.handedNext)⟩
        have hv_eq : ∀ h', (σ.states w la (k + 1)).views h'
            = Function.update cs.views dep.sender (cs.views dep.sender ++ [ev]) h' := fun h' => by
          rw [hnext]; exact congrFun (handle_views_eq σ w la cs dep.sender _ _) h'
        have hhn : (σ.states w la (k + 1)).handedNext = cs.handedNext + 1 := by rw [hnext]
        have han : (σ.states w la (k + 1)).askedNext = cs.askedNext := by
          rw [hnext]; exact (handle_handedNext_askedNext_slow σ w la cs dep.sender _ _).2
        refine ⟨?_, fun r => ?_⟩
        · rw [hhn, unifiedHostStateAt_of_views_slow dep lookahead c u knobs w la dep.sender (k + 1)
            (hv_eq dep.sender), Function.update_self, runUnifiedHostStep_append_one_slow]
          have htick : ∀ st' : UnifiedState H R ℝ,
              (unifiedStepHost Nat.floor Int.floor cfg up dep.sender st'
                (toHostEvent ev)).1.capSlowRing
              = (unifiedStepHanded cfg up dep.sender st'
                  ((w.clock dep.sender).read (w.source.handed cs.handedNext))
                  ((w.source.brings cs.handedNext).map fun n => (n, w.target n))
                  (w.source.reported cs.handedNext)).state.capSlowRing := fun st' => by
            unfold unifiedStepHost toHostEvent; dsimp only [ev]; split_ifs <;> rfl
          rw [htick]
          change (unifiedStepHanded cfg up dep.sender
              (unifiedHostStateAt dep lookahead c u knobs w la dep.sender k)
              ((w.clock dep.sender).read (w.source.handed cs.handedNext))
              ((w.source.brings cs.handedNext).map fun n => (n, w.target n))
              (w.source.reported cs.handedNext)).state.capSlowRing = _
          dsimp only [unifiedStepHanded, deviceFilterWithSlow]
          rw [hcapCnt, hcapRing, ihCap]
          have hfirst : (((w.source.brings cs.handedNext).map fun n => (n, w.target n)).head?.map
              Prod.fst).getD (cs.handedNext * cfg.capBlock) = cs.handedNext * cfg.capBlock := by
            change (((if w.source.kept cs.handedNext then w.source.block cs.handedNext else []).map
              _).head?.map Prod.fst).getD _ = _
            by_cases hk : w.source.kept cs.handedNext = true
            · rw [ite_eq_left hk]
              have hblk : w.source.block cs.handedNext
                  = List.range' (cs.handedNext * dep.devBlockSize none)
                      (dep.devBlockSize none) := by
                change List.range' (cs.handedNext * dep.devBlockSize none)
                  ((cs.handedNext + 1) * dep.devBlockSize none
                    - cs.handedNext * dep.devBlockSize none) = _
                rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
              rw [hblk]
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (dep.devBlockSize_pos none).ne'
              rw [hm, List.range'_succ]; simp only [List.map_cons, List.head?_cons,
                Option.map_some, Option.getD_some, cfg, UnifiedConfig.ofDeployment,
                UnifiedConfig.capBlock, Nat.max_eq_right (dep.devBlockSize_pos none)]
              rw [hm]
            · rw [ite_eq_right hk]; rfl
          rw [hfirst]; simp only [sub_self, zero_div, sub_zero]
          have hdur : cfg.blockDur = (dep.devBlockSize none : ℝ) / dep.rate := by
            unfold UnifiedConfig.blockDur UnifiedConfig.capBlock
            simp [cfg, UnifiedConfig.ofDeployment, Nat.max_eq_right (dep.devBlockSize_pos none)]
          have hsr_eq : devSafeReport up.knobs.cbJitterTol
                (devBiasTol up.knobs.biasTolFloor cfg.blockDur (-cfg.blockDur)) (-cfg.blockDur)
                ((w.clock dep.sender).read (w.source.handed cs.handedNext))
                (w.source.reported cs.handedNext)
              = unifiedCapSafeRep dep knobs w cs.handedNext := by
            rw [hdur]; rfl
          rw [hsr_eq, hwin_eq,
            pushBounded_deviceRing_step_slow (2 * win)
              (fun b => (w.clock dep.sender).read (w.source.handed b))
              (unifiedCapSafeRep dep knobs w) cs.handedNext]
          rfl
        · rw [han, unifiedHostStateAt_of_views_slow dep lookahead c u knobs w la
            (dep.host r) (k + 1) (hv_eq (dep.host r))]
          by_cases hh : dep.host r = dep.sender
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one_slow]
            have hstep := (unifiedStepHost_slowRings_other cfg up dep.sender
              (runUnifiedHostStep Nat.floor Int.floor cfg up dep.sender
                ((cs.views dep.sender).map toHostEvent)).1 (toHostEvent ev)).2 r
              fun _ _ h => by cases h
            have hi := ihOut r; rw [hh] at hi
            exact hstep.trans hi
          · rw [Function.update_of_ne hh]; exact ihOut r
      · -- Case 2: `.asked r₀ (cs.askedNext r₀)`
        have hnext : σ.states w la (k + 1) =
            { cs.handle σ w la (dep.host r₀) ((w.speaker r₀).asked (cs.askedNext r₀))
                (.asked r₀ ((w.speaker r₀).block (cs.askedNext r₀))
                  ((w.speaker r₀).reported (cs.askedNext r₀))) with
              askedNext := Function.update cs.askedNext r₀ (cs.askedNext r₀ + 1) } := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only; rfl
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock (dep.host r₀)).read ((w.speaker r₀).asked (cs.askedNext r₀)),
            .asked r₀ ((w.speaker r₀).block (cs.askedNext r₀))
              ((w.speaker r₀).reported (cs.askedNext r₀))⟩
        have hv_eq : ∀ h', (σ.states w la (k + 1)).views h'
            = Function.update cs.views (dep.host r₀) (cs.views (dep.host r₀) ++ [ev]) h' := by
          intro h'; rw [hnext]; exact congrFun (handle_views_eq σ w la cs (dep.host r₀) _ _) h'
        have hhn : (σ.states w la (k + 1)).handedNext = cs.handedNext := by
          rw [hnext]; exact (handle_handedNext_askedNext_slow σ w la cs (dep.host r₀) _ _).1
        have han : (σ.states w la (k + 1)).askedNext
            = Function.update cs.askedNext r₀ (cs.askedNext r₀ + 1) := by rw [hnext]
        refine ⟨?_, fun r => ?_⟩
        · rw [hhn, unifiedHostStateAt_of_views_slow dep lookahead c u knobs w la dep.sender (k + 1)
            (hv_eq dep.sender)]
          by_cases hh : dep.sender = dep.host r₀
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one_slow]
            have hstep := (unifiedStepHost_slowRings_other cfg up (dep.host r₀)
              (runUnifiedHostStep Nat.floor Int.floor cfg up (dep.host r₀)
                ((cs.views (dep.host r₀)).map toHostEvent)).1
              (toHostEvent ev)).1 fun _ _ h => by cases h
            have hi := ihCap; rw [hh] at hi
            exact hstep.trans hi
          · rw [Function.update_of_ne hh]; exact ihCap
        · rw [han, unifiedHostStateAt_of_views_slow dep lookahead c u knobs w la
            (dep.host r) (k + 1) (hv_eq (dep.host r))]
          by_cases hr : r = r₀
          · subst hr
            rw [Function.update_self, Function.update_self, runUnifiedHostStep_append_one_slow]
            dsimp only
            have htick : ∀ st' : UnifiedState H R ℝ,
                (unifiedStepHost Nat.floor Int.floor cfg up (dep.host r) st'
                  (toHostEvent ev)).1.outSlowRing r
                = (unifiedStepAsked Nat.floor cfg up (dep.host r) st'
                    ((w.clock (dep.host r)).read ((w.speaker r).asked (cs.askedNext r))) r
                    ((w.speaker r).block (cs.askedNext r))
                    ((w.speaker r).reported (cs.askedNext r))).state.outSlowRing r := fun st' => by
              unfold unifiedStepHost toHostEvent; dsimp only [ev]; split_ifs <;> rfl
            rw [htick]
            change (unifiedStepAsked Nat.floor cfg up (dep.host r)
                (unifiedHostStateAt dep lookahead c u knobs w la (dep.host r) k)
                ((w.clock (dep.host r)).read ((w.speaker r).asked (cs.askedNext r))) r
                ((w.speaker r).block (cs.askedNext r))
                ((w.speaker r).reported (cs.askedNext r))).state.outSlowRing r = _
            dsimp only [unifiedStepAsked, deviceFilterWithSlow]
            rw [Function.update_self, (houtRings r).1, (houtRings r).2, ihOut r]
            have hfirst : ((w.speaker r).block (cs.askedNext r)).head?.getD 0
                = cs.askedNext r * cfg.outBlock r := by
              have hblk : (w.speaker r).block (cs.askedNext r)
                  = List.range' (cs.askedNext r * dep.devBlockSize (some (dep.device r)))
                      (dep.devBlockSize (some (dep.device r))) := by
                change List.range' (cs.askedNext r * dep.devBlockSize (some (dep.device r)))
                  ((cs.askedNext r + 1) * dep.devBlockSize (some (dep.device r))
                    - cs.askedNext r * dep.devBlockSize (some (dep.device r))) = _
                rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
              rw [hblk]
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
                (dep.devBlockSize_pos (some (dep.device r))).ne'
              rw [hm, List.range'_succ]; simp only [List.head?_cons, Option.getD_some, cfg,
                UnifiedConfig.ofDeployment, UnifiedConfig.outBlock,
                Nat.max_eq_right (dep.devBlockSize_pos (some (dep.device r)))]
              rw [hm]
            rw [hfirst]; simp only [sub_self, zero_div, sub_zero]
            have hdur : cfg.outBlockDur r
                = (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate := by
              unfold UnifiedConfig.outBlockDur UnifiedConfig.outBlock
              simp [cfg, UnifiedConfig.ofDeployment,
                Nat.max_eq_right (dep.devBlockSize_pos (some (dep.device r)))]
            have hsr_eq : devSafeReport up.knobs.cbJitterTol
                  (devBiasTol up.knobs.biasTolFloor (cfg.outBlockDur r) (cfg.speakerLead r))
                  (cfg.speakerLead r)
                  ((w.clock (dep.host r)).read ((w.speaker r).asked (cs.askedNext r)))
                  ((w.speaker r).reported (cs.askedNext r))
                = unifiedOutSafeRep dep knobs w r (cs.askedNext r) := by
              rw [hdur]; rfl
            rw [hsr_eq, hwin_eq,
              pushBounded_deviceRing_step_slow (2 * win)
                (fun b => (w.clock (dep.host r)).read ((w.speaker r).asked b))
                (unifiedOutSafeRep dep knobs w r) (cs.askedNext r)]
            rfl
          · rw [Function.update_of_ne hr]
            by_cases hh : dep.host r = dep.host r₀
            · rw [hh, Function.update_self, runUnifiedHostStep_append_one_slow]
              have hstep := (unifiedStepHost_slowRings_other cfg up (dep.host r₀)
                (runUnifiedHostStep Nat.floor Int.floor cfg up (dep.host r₀)
                  ((cs.views (dep.host r₀)).map toHostEvent)).1
                (toHostEvent ev)).2 r fun _ _ h => by cases h; exact hr rfl
              have hi := ihOut r; rw [hh] at hi
              exact hstep.trans hi
            · rw [Function.update_of_ne hh]; exact ihOut r
      · -- Case 3: `.arrival q`
        set cs₁ : CodedState H R (Msg H R ℝ) := { cs with inFlight := cs.inFlight.eraseIdx q }
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock cs.inFlight[q].destination).read cs.inFlight[q].arrival,
            .received cs.inFlight[q].origin cs.inFlight[q].contents (cs.brought cs.inFlight[q])
              ((w.clock cs.inFlight[q].destination).read cs.inFlight[q].reached)⟩
        have hnext : σ.states w la (k + 1) = cs₁.handle σ w la cs.inFlight[q].destination
            cs.inFlight[q].arrival ev.observation := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]
          simp only [List.getElem?_eq_getElem hq]; rfl
        have hv_eq : ∀ h', (σ.states w la (k + 1)).views h'
            = Function.update cs.views cs.inFlight[q].destination
                (cs.views cs.inFlight[q].destination ++ [ev]) h' := fun h' => by
          rw [hnext]; exact congrFun (handle_views_eq σ w la cs₁ _ _ _) h'
        have hha := handle_handedNext_askedNext_slow σ w la cs₁ cs.inFlight[q].destination
          cs.inFlight[q].arrival ev.observation
        have hhn : (σ.states w la (k + 1)).handedNext = cs.handedNext := by rw [hnext]; exact hha.1
        have han : (σ.states w la (k + 1)).askedNext = cs.askedNext := by rw [hnext]; exact hha.2
        refine ⟨?_, fun r => ?_⟩
        · rw [hhn, unifiedHostStateAt_of_views_slow dep lookahead c u knobs w la dep.sender (k + 1)
            (hv_eq dep.sender)]
          by_cases hh : dep.sender = cs.inFlight[q].destination
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one_slow]
            have hstep := (unifiedStepHost_slowRings_other cfg up cs.inFlight[q].destination
              (runUnifiedHostStep Nat.floor Int.floor cfg up cs.inFlight[q].destination
                ((cs.views cs.inFlight[q].destination).map toHostEvent)).1
              (toHostEvent ev)).1 fun _ _ h => by cases h
            have hi := ihCap; rw [hh] at hi; exact hstep.trans hi
          · rw [Function.update_of_ne hh]; exact ihCap
        · rw [han, unifiedHostStateAt_of_views_slow dep lookahead c u knobs w la
            (dep.host r) (k + 1) (hv_eq (dep.host r))]
          by_cases hh : dep.host r = cs.inFlight[q].destination
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one_slow]
            have hstep := (unifiedStepHost_slowRings_other cfg up cs.inFlight[q].destination
              (runUnifiedHostStep Nat.floor Int.floor cfg up cs.inFlight[q].destination
                ((cs.views cs.inFlight[q].destination).map toHostEvent)).1
              (toHostEvent ev)).2 r fun _ _ h => by cases h
            have hi := ihOut r; rw [hh] at hi; exact hstep.trans hi
          · rw [Function.update_of_ne hh]; exact ihOut r
      · -- Case 4: `.timer q`
        set cs₁ : CodedState H R (Msg H R ℝ) := { cs with timers := cs.timers.eraseIdx q }
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock cs.timers[q].host).read cs.timers[q].time, .timer⟩
        have hnext : σ.states w la (k + 1) = cs₁.handle σ w la cs.timers[q].host
            cs.timers[q].time .timer := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]
          simp only [List.getElem?_eq_getElem hq]; rfl
        have hv_eq : ∀ h', (σ.states w la (k + 1)).views h'
            = Function.update cs.views cs.timers[q].host
                (cs.views cs.timers[q].host ++ [ev]) h' := fun h' => by
          rw [hnext]; exact congrFun (handle_views_eq σ w la cs₁ _ _ _) h'
        have hha := handle_handedNext_askedNext_slow σ w la cs₁ cs.timers[q].host
          cs.timers[q].time .timer
        have hhn : (σ.states w la (k + 1)).handedNext = cs.handedNext := by rw [hnext]; exact hha.1
        have han : (σ.states w la (k + 1)).askedNext = cs.askedNext := by rw [hnext]; exact hha.2
        refine ⟨?_, fun r => ?_⟩
        · rw [hhn, unifiedHostStateAt_of_views_slow dep lookahead c u knobs w la dep.sender (k + 1)
            (hv_eq dep.sender)]
          by_cases hh : dep.sender = cs.timers[q].host
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one_slow]
            have hstep := (unifiedStepHost_slowRings_other cfg up cs.timers[q].host
              (runUnifiedHostStep Nat.floor Int.floor cfg up cs.timers[q].host
                ((cs.views cs.timers[q].host).map toHostEvent)).1
              (toHostEvent ev)).1 fun _ _ h => by cases h
            have hi := ihCap; rw [hh] at hi; exact hstep.trans hi
          · rw [Function.update_of_ne hh]; exact ihCap
        · rw [han, unifiedHostStateAt_of_views_slow dep lookahead c u knobs w la
            (dep.host r) (k + 1) (hv_eq (dep.host r))]
          by_cases hh : dep.host r = cs.timers[q].host
          · rw [hh, Function.update_self, runUnifiedHostStep_append_one_slow]
            have hstep := (unifiedStepHost_slowRings_other cfg up cs.timers[q].host
              (runUnifiedHostStep Nat.floor Int.floor cfg up cs.timers[q].host
                ((cs.views cs.timers[q].host).map toHostEvent)).1
              (toHostEvent ev)).2 r fun _ _ h => by cases h
            have hi := ihOut r; rw [hh] at hi; exact hstep.trans hi
          · rw [Function.update_of_ne hh]; exact ihOut r

end SlowRingExactAndFreshness

/-! ## Section 3: Deterministic `slowRing` slope & tight device read-error bounds -/

section SlowRingSlopeAndReadErr

private theorem finset_filter_range_card_eq_list_filter_length {α : Type*} (l : List α)
    (P : α → Bool) :
    ((Finset.range l.length).filter fun j =>
      if hj : j < l.length then P (l[j]'hj) = true else False).card
    = (l.filter P).length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
      rw [List.filter_append, List.filter_cons, List.filter_nil]
      have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
      have hcongr_top : ((Finset.range (xs ++ [x]).length).filter fun j =>
            if hj : j < (xs ++ [x]).length then P ((xs ++ [x])[j]'hj) = true else False)
          = (Finset.range (xs.length + 1)).filter fun j =>
            if hj : j < xs.length + 1 then P ((xs ++ [x])[j]'(by omega)) = true else False := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : j < xs.length + 1 := by omega
          refine ⟨h1', ?_⟩
          simp only [h1, ↓reduceDIte] at h2
          simp only [h1', ↓reduceDIte]; exact h2
        · rintro ⟨h1, h2⟩
          have h1' : j < (xs ++ [x]).length := by omega
          refine ⟨h1', ?_⟩
          simp only [h1, ↓reduceDIte] at h2
          simp only [h1', ↓reduceDIte]; exact h2
      rw [hcongr_top, Finset.range_add_one, Finset.filter_insert]
      conv_rhs => rw [List.length_append]
      have hcongr : (Finset.range xs.length).filter (fun j =>
          if hj : j < xs.length + 1 then P ((xs ++ [x])[j]'(by omega)) = true else False)
        = (Finset.range xs.length).filter (fun j =>
          if hj : j < xs.length then P (xs[j]'hj) = true else False) := by
        refine Finset.filter_congr fun j hj => ?_
        have hjlt : j < xs.length := Finset.mem_range.mp hj
        have hj1 : j < xs.length + 1 := by omega
        simp only [hjlt, hj1, ↓reduceDIte, List.getElem_append_left hjlt]
      rw [hcongr]
      have hnot : xs.length ∉ (Finset.range xs.length).filter (fun j =>
          if hj : j < xs.length then P (xs[j]'hj) = true else False) := by simp
      have hlast : (xs ++ [x])[xs.length]'(by omega) = x := by simp
      by_cases hPx : P x = true
      · simp only [Nat.lt_succ_self, ↓reduceDIte, hlast, hPx, ↓reduceIte,
          Finset.card_insert_of_notMem hnot, List.length_singleton, ih]
      · simp only [Nat.lt_succ_self, ↓reduceDIte, hlast, hPx, Bool.false_eq_true, ↓reduceIte,
          ih, List.length_nil, add_zero]

/-- **Tight half-window pairwise median slope bound (`halfWindowSlopes_median_err_of_dirty_lt`):**
if `sr` has length `m ≥ 2`, consecutive entries spaced by `≥ stride` (`1 ≤ stride`), strictly fewer
than `(m / 2) / 2` dirty entries (i.e. `2 * dirty < m / 2`), and `|s₀| ≤ maxRelSkew`, then
`medianOf (halfWindowSlopes D sr)` lies within `(2 * ε_slow) / ((m - m / 2) * stride * D) + C_W`
of `s₀`. -/
theorem halfWindowSlopes_median_err_of_dirty_lt {D s₀ C_W ε_slow : ℝ} {stride : ℕ}
    (hD : 0 < D) (hstr : 1 ≤ stride) (hε : 0 ≤ ε_slow) (_hCW : 0 ≤ C_W)
    (hs₀ : |s₀| ≤ maxRelSkew) {trueRes : ℕ → ℝ}
    (haff : ∀ i j, i ≤ j → |(trueRes j - trueRes i) - s₀ * (((j : ℝ) - (i : ℝ)) * D)|
      ≤ C_W * (((j : ℝ) - (i : ℝ)) * D))
    {sr : List (ℕ × ℝ)} (hm : 2 ≤ sr.length)
    (hgap : ∀ i (hi : i + 1 < sr.length), sr[i].1 + stride ≤ sr[i + 1].1)
    (hdirty : 2 * (sr.filter fun e => decide (ε_slow < |e.2 - trueRes e.1|)).length
      < sr.length / 2) :
    let half := sr.length / 2
    let err_s := (2 * ε_slow) / ((((sr.length - half) * stride : ℕ) : ℝ) * D) + C_W
    let slopes := halfWindowSlopes D sr
    slopes ≠ [] ∧ |medianOf slopes - s₀| ≤ err_s := by
  intro half err_s slopes
  have hhalf_pos : 0 < half := by dsimp only [half]; omega
  set left := sr.take half
  set right := sr.drop (sr.length - half)
  have hlen_l : left.length = half := by dsimp only [left]; rw [List.length_take]; omega
  have hlen_r : right.length = half := by dsimp only [right]; rw [List.length_drop]; omega
  have hgap_mult : ∀ i j (hi : i < sr.length) (hj : j < sr.length), i ≤ j →
      sr[i].1 + (j - i) * stride ≤ sr[j].1 := by
    intro i j
    induction j with
    | zero =>
        intro hi hj hij
        have hi0 : i = 0 := Nat.le_zero.mp hij
        subst hi0; simp
    | succ j ih =>
        intro hi hj hij
        rcases Nat.le_succ_iff_eq_or_le.mp hij with rfl | hle
        · simp
        · have h1 := ih hi (by omega) hle
          have h2 := hgap j hj
          have hsub : j + 1 - i = (j - i) + 1 := by omega
          rw [hsub, Nat.add_mul, one_mul]; linarith
  have hpair_lt : ∀ i (hi : i < half), (left[i]'(by omega)).1 + (sr.length - half) * stride
      ≤ (right[i]'(by omega)).1 := fun i hi => by
    have hl_eq : left[i]'(by omega) = sr[i]'(by omega) := List.getElem_take
    have hr_eq : right[i]'(by omega) = sr[sr.length - half + i]'(by omega) := List.getElem_drop
    rw [hl_eq, hr_eq]
    have h1 := hgap_mult i (sr.length - half + i) (by omega) (by omega) (by omega)
    simpa only [Nat.add_sub_cancel] using h1
  -- Since every pair in `left.zip right` has `b₁ < b₂`, `slopes` has length `half`!
  have hslopes_eq : slopes = (left.zip right).map fun ((b₁, r₁), (b₂, r₂)) =>
      clampSkew ((r₂ - r₁) / (((b₂ - b₁ : ℕ) : ℝ) * D)) := by
    unfold slopes halfWindowSlopes
    change ((left.zip right).filterMap _) = _
    rw [List.filterMap_eq_map_iff_forall_eq_some]
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    rw [List.length_zip, hlen_l, hlen_r, min_self] at hi
    rw [List.getElem_zip]
    have hlt : (left[i]'(by omega)).1 < (right[i]'(by omega)).1 := by
      have h1 := hpair_lt i hi
      have h2 : 0 < (sr.length - half) * stride := Nat.mul_pos (by omega) hstr
      omega
    simp only [hlt, ↓reduceIte]
  have hslopes_len : slopes.length = half := by
    rw [hslopes_eq, List.length_map, List.length_zip, hlen_l, hlen_r, min_self]
  have hslopes_ne : slopes ≠ [] := by intro h; rw [h] at hslopes_len; simp at hslopes_len; omega
  refine ⟨hslopes_ne, ?_⟩
  -- Count clean pairs via index set `Finset.range half`:
  let DirtyIdx : Finset ℕ := (Finset.range half).filter fun i =>
    if hi : i < half then
      ε_slow < |(left[i]'(by omega)).2 - trueRes ((left[i]'(by omega)).1)|
        ∨ ε_slow < |(right[i]'(by omega)).2 - trueRes ((right[i]'(by omega)).1)|
    else False
  have hDirty_le : DirtyIdx.card
      ≤ (sr.filter fun e => decide (ε_slow < |e.2 - trueRes e.1|)).length := by
    let D_l := (Finset.range half).filter fun i =>
      if hi : i < half then
        ε_slow < |(sr[i]'(by omega)).2 - trueRes ((sr[i]'(by omega)).1)|
      else False
    let D_r := (Finset.range half).filter fun i =>
      if hi : i < half then
        ε_slow < |(sr[sr.length - half + i]'(by omega)).2
          - trueRes ((sr[sr.length - half + i]'(by omega)).1)|
      else False
    have hsub : DirtyIdx ⊆ D_l ∪ D_r := fun i hi => by
      obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hi
      have hilt : i < half := Finset.mem_range.mp hr
      simp only [hilt, ↓reduceDIte] at hp
      have hl_eq : left[i]'(by omega) = sr[i]'(by omega) := List.getElem_take
      have hr_eq : right[i]'(by omega) = sr[sr.length - half + i]'(by omega) := List.getElem_drop
      rw [hl_eq, hr_eq] at hp
      rcases hp with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, by simp [hilt, h1]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, by simp [hilt, h2]⟩)
    -- Map `D_l` into `[0, half)` and `D_r` into `[sr.length - half, sr.length)` (disjoint!):
    let AllD := (Finset.range sr.length).filter fun j =>
      if hj : j < sr.length then ε_slow < |(sr[j]'hj).2 - trueRes ((sr[j]'hj).1)| else False
    have hlen_filter : AllD.card
        = (sr.filter fun e => decide (ε_slow < |e.2 - trueRes e.1|)).length := by
      simpa only [AllD, decide_eq_true_eq] using
        finset_filter_range_card_eq_list_filter_length sr
          (fun e => decide (ε_slow < |e.2 - trueRes e.1|))
    have hsub_l : D_l ⊆ AllD := fun i hi => by
      obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hi
      have hilt : i < half := Finset.mem_range.mp hr
      simp only [hilt, ↓reduceDIte] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simp [show i < sr.length by omega, hp]⟩
    have hsub_r : D_r.image (fun i => sr.length - half + i) ⊆ AllD := fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hi
      have hilt : i < half := Finset.mem_range.mp hr
      simp only [hilt, ↓reduceDIte] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simp [show sr.length - half + i < sr.length by omega, hp]⟩
    have hdisj : Disjoint D_l (D_r.image (fun i => sr.length - half + i)) := by
      rw [Finset.disjoint_left]
      intro i hi hmem
      obtain ⟨hr, _⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hmem
      have : i < half := Finset.mem_range.mp hr
      omega
    calc DirtyIdx.card ≤ (D_l ∪ D_r).card := Finset.card_le_card hsub
      _ ≤ D_l.card + D_r.card := Finset.card_union_le _ _
      _ = D_l.card + (D_r.image (fun i => sr.length - half + i)).card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by omega)]
      _ = (D_l ∪ D_r.image (fun i => sr.length - half + i)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ AllD.card := Finset.card_le_card (Finset.union_subset hsub_l hsub_r)
      _ = (sr.filter fun e => decide (ε_slow < |e.2 - trueRes e.1|)).length := hlen_filter
  -- Every index `i ∈ (Finset.range half) \ DirtyIdx` yields a slope in `[s₀ - err_s, s₀ + err_s]`:
  have hclean_in : ∀ i (hi : i < half), i ∉ DirtyIdx →
      s₀ - err_s ≤ slopes[i]'(by omega) ∧ slopes[i]'(by omega) ≤ s₀ + err_s := fun i hi hnot => by
    have hclean : |(left[i]'(by omega)).2 - trueRes ((left[i]'(by omega)).1)| ≤ ε_slow
        ∧ |(right[i]'(by omega)).2 - trueRes ((right[i]'(by omega)).1)| ≤ ε_slow := by
      have h1 : ¬ (ε_slow < |(left[i]'(by omega)).2 - trueRes ((left[i]'(by omega)).1)|
          ∨ ε_slow < |(right[i]'(by omega)).2 - trueRes ((right[i]'(by omega)).1)|) := fun hor =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by simp [hi, hor]⟩)
      push Not at h1; exact h1
    set b₁ := (left[i]'(by omega)).1; set r₁ := (left[i]'(by omega)).2
    set b₂ := (right[i]'(by omega)).1; set r₂ := (right[i]'(by omega)).2
    have hgap_i : (sr.length - half) * stride ≤ b₂ - b₁ := by have := hpair_lt i hi; omega
    have hb_le : b₁ ≤ b₂ := by have := hpair_lt i hi; omega
    have hden_ge : ((((sr.length - half) * stride : ℕ) : ℝ) * D)
        ≤ ((b₂ - b₁ : ℕ) : ℝ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hgap_i) hD.le
    have hden_min_pos : 0 < ((((sr.length - half) * stride : ℕ) : ℝ) * D) :=
      mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (by omega) hstr)) hD
    have hden_pos : 0 < ((b₂ - b₁ : ℕ) : ℝ) * D := lt_of_lt_of_le hden_min_pos hden_ge
    have hslope_i : slopes[i]'(by omega) = clampSkew ((r₂ - r₁) / (((b₂ - b₁ : ℕ) : ℝ) * D)) := by
      simp only [hslopes_eq, List.getElem_map, List.getElem_zip]; rfl
    rw [hslope_i]
    have hraw_err : |(r₂ - r₁) / (((b₂ - b₁ : ℕ) : ℝ) * D) - s₀| ≤ err_s := by
      have hsplit : (r₂ - r₁) / (((b₂ - b₁ : ℕ) : ℝ) * D) - s₀
          = ((r₂ - trueRes b₂) - (r₁ - trueRes b₁)
              + ((trueRes b₂ - trueRes b₁) - s₀ * (((b₂ : ℝ) - (b₁ : ℝ)) * D)))
            / (((b₂ - b₁ : ℕ) : ℝ) * D) := by
        have hsub_pos : (0 : ℝ) < (b₂ : ℝ) - (b₁ : ℝ) := by
          have : 0 < b₂ - b₁ := by
            have := Nat.mul_pos (show 0 < sr.length - half by omega) hstr; omega
          have h1 : (0 : ℝ) < ((b₂ - b₁ : ℕ) : ℝ) := Nat.cast_pos.mpr this
          rwa [Nat.cast_sub hb_le] at h1
        rw [Nat.cast_sub hb_le]
        field_simp [hsub_pos.ne', hD.ne']; ring
      rw [hsplit, abs_div, abs_of_pos hden_pos]
      have hnum : |(r₂ - trueRes b₂) - (r₁ - trueRes b₁)
            + ((trueRes b₂ - trueRes b₁) - s₀ * (((b₂ : ℝ) - (b₁ : ℝ)) * D))|
          ≤ 2 * ε_slow + C_W * (((b₂ - b₁ : ℕ) : ℝ) * D) := by
        have ha := haff b₁ b₂ hb_le
        have hsub_cast : ((b₂ - b₁ : ℕ) : ℝ) = (b₂ : ℝ) - (b₁ : ℝ) := Nat.cast_sub hb_le
        have ha' : |(trueRes b₂ - trueRes b₁) - s₀ * (((b₂ : ℝ) - (b₁ : ℝ)) * D)|
            ≤ C_W * (((b₂ - b₁ : ℕ) : ℝ) * D) := by rwa [hsub_cast]
        calc |(r₂ - trueRes b₂) - (r₁ - trueRes b₁)
              + ((trueRes b₂ - trueRes b₁) - s₀ * (((b₂ : ℝ) - (b₁ : ℝ)) * D))|
            ≤ |(r₂ - trueRes b₂) - (r₁ - trueRes b₁)|
              + |(trueRes b₂ - trueRes b₁) - s₀ * (((b₂ : ℝ) - (b₁ : ℝ)) * D)| := abs_add_le _ _
          _ ≤ (|r₂ - trueRes b₂| + |r₁ - trueRes b₁|) + C_W * (((b₂ - b₁ : ℕ) : ℝ) * D) :=
              add_le_add (abs_sub _ _) ha'
          _ ≤ (ε_slow + ε_slow) + C_W * (((b₂ - b₁ : ℕ) : ℝ) * D) :=
              add_le_add_left (add_le_add hclean.2 hclean.1) _
          _ = 2 * ε_slow + C_W * (((b₂ - b₁ : ℕ) : ℝ) * D) := by ring
      calc _ ≤ (2 * ε_slow + C_W * (((b₂ - b₁ : ℕ) : ℝ) * D)) / (((b₂ - b₁ : ℕ) : ℝ) * D) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ = (2 * ε_slow) / (((b₂ - b₁ : ℕ) : ℝ) * D) + C_W := by
            rw [add_div, mul_div_cancel_right₀ _ hden_pos.ne']
        _ ≤ (2 * ε_slow) / ((((sr.length - half) * stride : ℕ) : ℝ) * D) + C_W :=
            add_le_add_left (div_le_div_of_nonneg_left (show 0 ≤ 2 * ε_slow by linarith)
              hden_min_pos hden_ge) _
    have hcl := abs_le.mp ((abs_clampSkew_sub_le hs₀).trans hraw_err)
    exact ⟨by linarith [hcl.1], by linarith [hcl.2]⟩
  -- Apply `medianOf_mem_Icc_of_majority`:
  have hmaj : slopes.length / 2
      < (slopes.filter fun x => decide (s₀ - err_s ≤ x ∧ x ≤ s₀ + err_s)).length := by
    rw [← finset_filter_range_card_eq_list_filter_length slopes
      (fun x => decide (s₀ - err_s ≤ x ∧ x ≤ s₀ + err_s))]
    have hsub : (Finset.range half) \ DirtyIdx
        ⊆ (Finset.range slopes.length).filter fun j =>
          if hj : j < slopes.length then
            decide (s₀ - err_s ≤ slopes[j]'hj ∧ slopes[j]'hj ≤ s₀ + err_s) = true
          else False := fun i hi => by
      obtain ⟨hr, hnot⟩ := Finset.mem_sdiff.mp hi
      have hilt : i < half := Finset.mem_range.mp hr
      have hsl : i < slopes.length := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsl, by
        simp only [hsl, ↓reduceDIte, decide_eq_true_eq]
        exact hclean_in i hilt hnot⟩
    have hcard_sdiff : half - DirtyIdx.card ≤ ((Finset.range half) \ DirtyIdx).card := by
      have h1 := Finset.le_card_sdiff DirtyIdx (Finset.range half)
      simpa only [Finset.card_range] using h1
    have h2 := Finset.card_le_card hsub
    omega
  have hmed := medianOf_mem_Icc_of_majority hslopes_ne hmaj
  exact abs_le.mpr ⟨by linarith [hmed.1], by linarith [hmed.2]⟩

/-- **Tight `slowRing` device-filter read error (`unifiedSlowDevReadErr`):**
explicit symbolic error ceiling `ε_err + (err_s + C_W) * ((win + tailGap) * D)` with ZERO
`maxRelSkew` inflation! -/
def unifiedSlowDevReadErr (knobs : UnifiedKnobs ℝ) (D err_s C_W ε_err : ℝ) (tailGap : ℕ) : ℝ :=
  let win : ℕ := 2 * (knobs.devWinHalf : ℕ) + 1
  ε_err + (err_s + C_W) * (((win + tailGap : ℕ) : ℝ) * D)

/-- Core `deviceFilterWithSlow` tight origin + slope read-error lemma under `StaticClockOk`. -/
theorem deviceFilterWithSlow_slowRing_readErr (dep : Deployment H R) {z_w z_sk : ℝ}
    {x : Option (Fin R)} {p : UnifiedSpace H R}
    (hh : StaticClockHostOk z_w z_sk (PathSample.devHost dep x) p)
    (hd : StaticClockDevOk z_w z_sk x p)
    (hs₀_skew : Real.exp (2 * min maxClockLogRate (staticSkewCap z_sk)) - 1 ≤ maxRelSkew)
    {knobs : UnifiedKnobs ℝ} {stride b tailGap : ℕ} {D t₀ sOff tol ε_err ε_slow : ℝ}
    (hD : 0 < D) (hstr : 1 ≤ stride) (_hε_err : 0 ≤ ε_err) (hε_slow : 0 ≤ ε_slow)
    (hminA : 2 ≤ (knobs.slowMinAnchors : ℕ))
    {tcb safeRep : ℕ → ℝ} {slowRing : List (ℕ × ℝ)}
    (hnext_len : (knobs.slowMinAnchors : ℕ)
      ≤ (devSlowStep knobs.devSlowCap stride (2 * (knobs.devWinHalf : ℕ) + 1) tol D tcb safeRep
          b slowRing).length)
    (hnext_gap : ∀ i (hi : i + 1 < (devSlowStep knobs.devSlowCap stride
        (2 * (knobs.devWinHalf : ℕ) + 1) tol D tcb safeRep b slowRing).length),
      (devSlowStep knobs.devSlowCap stride (2 * (knobs.devWinHalf : ℕ) + 1) tol D tcb safeRep
          b slowRing)[i].1 + stride
        ≤ (devSlowStep knobs.devSlowCap stride (2 * (knobs.devWinHalf : ℕ) + 1) tol D tcb safeRep
            b slowRing)[i + 1].1)
    (hnext_dirty :
      let sr := devSlowStep knobs.devSlowCap stride (2 * (knobs.devWinHalf : ℕ) + 1)
        tol D tcb safeRep b slowRing
      let trueRes : ℕ → ℝ := fun j =>
        PathSample.hostReading (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x)
          (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ ((j : ℝ) * D + sOff))
        - (j : ℝ) * D
      2 * (sr.filter fun e => decide (ε_slow < |e.2 - trueRes e.1|)).length < sr.length / 2)
    (hmaj :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let trueRes : ℕ → ℝ := fun j =>
        PathSample.hostReading (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x)
          (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ ((j : ℝ) * D + sOff))
        - (j : ℝ) * D
      win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
        pauseGateAccepts win tol D tcb j = true
          ∧ |safeRep j - (j : ℝ) * D - trueRes j| ≤ ε_err).card)
    (htail :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      ∃ j ∈ Finset.Icc (b + 1 - min win (tailGap + 1)) b, pauseGateAccepts win tol D tcb j = true) :
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let ring := deviceRing (2 * win) tcb safeRep b
    let sr := devSlowStep knobs.devSlowCap stride win tol D tcb safeRep b slowRing
    let C_W := staticWanderSlopeCap z_w z_sk
    let err_s := (2 * ε_slow) / ((((sr.length - sr.length / 2) * stride : ℕ) : ℝ) * D) + C_W
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride tol D ring
        slowRing).1 = some e
      ∧ ∀ (nomT : ℝ), |nomT - (b : ℝ) * D| ≤ D →
          |e.origin + nomT + e.devSlope * (nomT - (e.refBlock : ℝ) * D)
            - PathSample.hostReading (extractHyper p.1) (extractDyn p.2)
                (PathSample.devHost dep x)
                (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ (nomT + sOff))|
          ≤ ε_err + (err_s + C_W) * (((win + tailGap : ℕ) : ℝ) * D + |nomT - (b : ℝ) * D|) := by
  intro win ring sr C_W err_s
  set θ := extractHyper p.1; set ω := extractDyn p.2; set h := PathSample.devHost dep x
  set ch := PathSample.hostReading θ ω h
  set s₀ := staticDevRelSlope dep p x
  set trueRes : ℕ → ℝ := fun j =>
    ch (PathSample.devTimeOf θ ω dep x t₀ ((j : ℝ) * D + sOff)) - (j : ℝ) * D
  have hwin_pos : 1 ≤ win := by dsimp only [win]; omega
  set accBlocks := ((ring.drop (ring.length - win)).map Prod.fst).filter
    (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
  set acc := accBlocks.map fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)
  have haccB : accBlocks = (lastBlocks win b).filter (pauseGateAccepts win tol D tcb) := by
    dsimp only [accBlocks, ring]
    rw [deviceRing_drop_map_fst win b tcb safeRep]
    exact List.filter_congr fun j hj => pauseGateAccepts_deviceRing_eq hj
  have hacc_mem_eq : ∀ j ∈ accBlocks, ringValue D Prod.snd ring j = safeRep j := fun j hj => by
    rw [haccB] at hj
    obtain ⟨h1, h2⟩ := (mem_lastBlocks_iff win b j).mp (List.mem_filter.mp hj).1
    exact ringValue_deviceRing_eq_slow D Prod.snd
      ((mem_lastBlocks_iff (2 * win) b j).mpr ⟨by omega, h2⟩)
  obtain ⟨j_tail, hj_tail_icc, hj_tail_acc⟩ := htail
  have hj_tail_mem : j_tail ∈ accBlocks := by
    rw [haccB, List.mem_filter]
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj_tail_icc
    exact ⟨(mem_lastBlocks_iff win b j_tail).mpr ⟨by omega, h2⟩, hj_tail_acc⟩
  have hacc_ne : acc ≠ [] := List.ne_nil_of_mem (List.mem_map_of_mem hj_tail_mem)
  have hbRef_last_raw : acc.getLast? = some (acc.getLast hacc_ne) :=
    List.getLast?_eq_some_getLast hacc_ne
  rcases hpair_ref : acc.getLast hacc_ne with ⟨bRef, rRef⟩
  have hbRef_last : acc.getLast? = some (bRef, rRef) := by rw [hbRef_last_raw, hpair_ref]
  have hbRef_mem_accB : bRef ∈ accBlocks := by
    have hmem := List.mem_of_getLast? hbRef_last
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem
    cases heq; exact hj
  have hbRef_ge_tail : j_tail ≤ bRef := by
    -- `accBlocks` is strictly increasing (sublist of `List.range'`), so its last is `≥ j_tail`:
    have hsorted : accBlocks.Pairwise (· < ·) := by
      rw [haccB]; exact (List.pairwise_lt_range').filter _
    have hlast_b : accBlocks.getLast? = some bRef := by
      have h1 : acc.getLast? = accBlocks.getLast?.map
          (fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)) := List.getLast?_map
      rw [hbRef_last] at h1
      cases hg : accBlocks.getLast? with
      | none => rw [hg] at h1; simp at h1
      | some b' => rw [hg] at h1; simp at h1; exact congrArg some h1.1.symm
    have hneB : accBlocks ≠ [] := List.ne_nil_of_mem hj_tail_mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj_tail_mem
    have hbRef_eq : bRef = accBlocks[accBlocks.length - 1]'(Nat.sub_lt
        (List.length_pos_of_ne_nil hneB) Nat.zero_lt_one) := by
      rw [List.getLast?_eq_some_getLast hneB] at hlast_b
      exact (Option.some.inj hlast_b).symm.trans (List.getLast_eq_getElem hneB)
    rw [hbRef_eq]
    by_cases heq_i : i = accBlocks.length - 1
    · subst heq_i; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsorted i (accBlocks.length - 1) hi _ (by omega)).le
  have hbRef_le_b : bRef ≤ b := by
    rw [haccB] at hbRef_mem_accB
    exact ((mem_lastBlocks_iff win b bRef).mp (List.mem_filter.mp hbRef_mem_accB).1).2
  have hbRef_gap : b - bRef ≤ tailGap := by
    have h1 := (Finset.mem_Icc.mp hj_tail_icc).1; omega
  -- Apply `halfWindowSlopes_median_err_of_dirty_lt` to `sr`:
  have haff_tr : ∀ i j, i ≤ j → |(trueRes j - trueRes i) - s₀ * (((j : ℝ) - (i : ℝ)) * D)|
      ≤ C_W * (((j : ℝ) - (i : ℝ)) * D) := fun i j hij => by
    have h1 := staticClockOk_devResidual_affine dep hh hd t₀
      ((i : ℝ) * D + sOff) ((j : ℝ) * D + sOff)
    have hdiff : ((j : ℝ) * D + sOff) - ((i : ℝ) * D + sOff) = ((j : ℝ) - (i : ℝ)) * D := by ring
    have hnn : 0 ≤ ((j : ℝ) - (i : ℝ)) * D :=
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)) hD.le
    rw [hdiff, abs_of_nonneg hnn] at h1
    have hsub_eq :
        (ch (PathSample.devTimeOf θ ω dep x t₀ ((j : ℝ) * D + sOff)) - ((j : ℝ) * D + sOff))
          - (ch (PathSample.devTimeOf θ ω dep x t₀ ((i : ℝ) * D + sOff)) - ((i : ℝ) * D + sOff))
        = trueRes j - trueRes i := by dsimp only [trueRes]; ring
    simpa only [ch, θ, ω, h, s₀, C_W, hsub_eq] using h1
  have hs₀_abs : |s₀| ≤ maxRelSkew := (staticDevRelSlope_abs_le dep hh hd).trans hs₀_skew
  obtain ⟨hslopes_ne, hslope_err⟩ := halfWindowSlopes_median_err_of_dirty_lt hD hstr hε_slow
    (staticWanderSlopeCap_nonneg z_w z_sk) hs₀_abs haff_tr
    (hminA.trans hnext_len) hnext_gap hnext_dirty
  -- Unfold `deviceFilterWithSlow`:
  set slopes := halfWindowSlopes D sr
  set slope := if slopes.isEmpty then (0 : ℝ) else medianOf slopes
  have hslope_eq : slope = medianOf slopes := by
    dsimp only [slope]; simp [List.isEmpty_eq_false_iff.mpr hslopes_ne]
  set origs := acc.map fun (j, r) => r - slope * (((j : ℝ) - (bRef : ℝ)) * D)
  refine ⟨⟨bRef, medianOf origs, slope⟩, ?_, ?_⟩
  · unfold deviceFilterWithSlow; dsimp only
    have h1 : (List.map (fun b => (b, ringValue D Prod.snd ring b - (b : ℝ) * D))
        (List.filter (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
          (List.map Prod.fst (List.drop (ring.length - win) ring)))) = acc := rfl
    have h2 : updateSlowRing knobs.devSlowCap stride slowRing acc = sr := rfl
    have hsr_len : (knobs.slowMinAnchors : ℕ) ≤ sr.length := hnext_len
    rw [h1, hbRef_last]; dsimp only
    rw [h2]; simp only [hsr_len, ↓reduceIte]; rfl
  · -- First bound `|medianOf origs - trueRes bRef| ≤ ε_err + (err_s + C_W) * (win * D)`:
    have horigs_ne : origs ≠ [] := by simp [origs, hacc_ne]
    set origErr := ε_err + (err_s + C_W) * ((win : ℝ) * D)
    have hclean_orig : ∀ j ∈ accBlocks, |safeRep j - (j : ℝ) * D - trueRes j| ≤ ε_err →
        trueRes bRef - origErr
          ≤ (ringValue D Prod.snd ring j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D)
        ∧ (ringValue D Prod.snd ring j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D)
          ≤ trueRes bRef + origErr := fun j hj hce => by
      rw [hacc_mem_eq j hj]
      have hj_le_bRef : j ≤ bRef := by
        have hsorted : accBlocks.Pairwise (· < ·) := by
          rw [haccB]; exact (List.pairwise_lt_range').filter _
        have hlast_b : accBlocks.getLast? = some bRef := by
          have h1 : acc.getLast? = accBlocks.getLast?.map
              (fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)) := List.getLast?_map
          rw [hbRef_last] at h1
          cases hg : accBlocks.getLast? with
          | none => rw [hg] at h1; simp at h1
          | some b' => rw [hg] at h1; simp at h1; exact congrArg some h1.1.symm
        have hneB : accBlocks ≠ [] := List.ne_nil_of_mem hj
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
        have hbRef_eq : bRef = accBlocks[accBlocks.length - 1]'(Nat.sub_lt
            (List.length_pos_of_ne_nil hneB) Nat.zero_lt_one) := by
          rw [List.getLast?_eq_some_getLast hneB] at hlast_b
          exact (Option.some.inj hlast_b).symm.trans (List.getLast_eq_getElem hneB)
        rw [hbRef_eq]
        by_cases heq_i : i = accBlocks.length - 1
        · subst heq_i; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hsorted i (accBlocks.length - 1) hi _ (by omega)).le
      have hj_lo : b + 1 - win ≤ j := by
        rw [haccB] at hj; exact ((mem_lastBlocks_iff win b j).mp (List.mem_filter.mp hj).1).1
      have hdist_le : ((bRef : ℝ) - (j : ℝ)) * D ≤ (win : ℝ) * D := by
        have : bRef - j ≤ win := by omega
        have h1 : ((bRef - j : ℕ) : ℝ) ≤ (win : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub hj_le_bRef] at h1
        exact mul_le_mul_of_nonneg_right h1 hD.le
      have hdist_nn : 0 ≤ ((bRef : ℝ) - (j : ℝ)) * D :=
        mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj_le_bRef)) hD.le
      have hsplit : (safeRep j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D) - trueRes bRef
          = (safeRep j - (j : ℝ) * D - trueRes j)
            - ((trueRes bRef - trueRes j) - s₀ * (((bRef : ℝ) - (j : ℝ)) * D))
            + (slope - s₀) * (((bRef : ℝ) - (j : ℝ)) * D) := by ring
      have herr_s_nn : 0 ≤ err_s := add_nonneg
        (div_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hD.le))
        (staticWanderSlopeCap_nonneg z_w z_sk)
      have habs : |(safeRep j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D) - trueRes bRef|
          ≤ origErr := by
        rw [hsplit]
        calc |(safeRep j - (j : ℝ) * D - trueRes j)
              - ((trueRes bRef - trueRes j) - s₀ * (((bRef : ℝ) - (j : ℝ)) * D))
              + (slope - s₀) * (((bRef : ℝ) - (j : ℝ)) * D)|
            ≤ |(safeRep j - (j : ℝ) * D - trueRes j)
                - ((trueRes bRef - trueRes j) - s₀ * (((bRef : ℝ) - (j : ℝ)) * D))|
              + |(slope - s₀) * (((bRef : ℝ) - (j : ℝ)) * D)| := abs_add_le _ _
          _ ≤ (|safeRep j - (j : ℝ) * D - trueRes j|
              + |(trueRes bRef - trueRes j) - s₀ * (((bRef : ℝ) - (j : ℝ)) * D)|)
              + |slope - s₀| * (((bRef : ℝ) - (j : ℝ)) * D) := by
                rw [abs_mul, abs_of_nonneg hdist_nn]
                exact add_le_add_left (abs_sub _ _) _
          _ ≤ (ε_err + C_W * (((bRef : ℝ) - (j : ℝ)) * D))
              + err_s * (((bRef : ℝ) - (j : ℝ)) * D) := by
                rw [hslope_eq]
                exact add_le_add (add_le_add hce (haff_tr j bRef hj_le_bRef))
                  (mul_le_mul_of_nonneg_right hslope_err hdist_nn)
          _ = ε_err + (err_s + C_W) * (((bRef : ℝ) - (j : ℝ)) * D) := by ring
          _ ≤ ε_err + (err_s + C_W) * ((win : ℝ) * D) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hdist_le
                (add_nonneg herr_s_nn (staticWanderSlopeCap_nonneg z_w z_sk))) _
      exact abs_le.mp habs |> fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
    have horigs_maj : origs.length / 2
        < (origs.filter fun v =>
            decide (trueRes bRef - origErr ≤ v ∧ v ≤ trueRes bRef + origErr)).length := by
      have hlen_o : origs.length = accBlocks.length := by simp [origs, acc]
      have hlen_le : accBlocks.length ≤ win := by
        rw [haccB]
        calc ((lastBlocks win b).filter _).length ≤ (lastBlocks win b).length :=
              List.length_filter_le _ _
          _ = b + 1 - (b + 1 - win) := by unfold lastBlocks; exact List.length_range'
          _ ≤ win := by omega
      -- Filter length on `origs` ≥ number of clean accepted blocks in `[b + 1 - win, b]`:
      have hfilt_ge : ((Finset.Icc (b + 1 - win) b).filter fun j =>
            pauseGateAccepts win tol D tcb j = true
              ∧ |safeRep j - (j : ℝ) * D - trueRes j| ≤ ε_err).card
          ≤ (origs.filter fun v =>
              decide (trueRes bRef - origErr ≤ v ∧ v ≤ trueRes bRef + origErr)).length := by
        let f : ℕ → ℝ := fun j =>
          (ringValue D Prod.snd ring j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D)
        have ho_eq : origs = accBlocks.map f := by
          dsimp only [origs, acc]; rw [List.map_map]; rfl
        rw [ho_eq, List.filter_map, List.length_map]
        have hnodup : accBlocks.Nodup := by
          rw [haccB]; exact (List.nodup_range').filter _
        rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
        refine Finset.card_le_card fun j hj => ?_
        obtain ⟨hj_icc, hj_acc, hj_ce⟩ := Finset.mem_filter.mp hj
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj_icc
        have hj_in : j ∈ accBlocks := by
          rw [haccB, List.mem_filter]
          exact ⟨(mem_lastBlocks_iff win b j).mpr ⟨h1, h2⟩, hj_acc⟩
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨hj_in, decide_eq_true_eq.mpr (hclean_orig j hj_in hj_ce)⟩
      dsimp only [win] at hfilt_ge hlen_le; omega
    have horig_err : |medianOf origs - trueRes bRef| ≤ origErr := by
      have hm := medianOf_mem_Icc_of_majority horigs_ne horigs_maj
      exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
    -- Extrapolate from `bRef * D` to `nomT`:
    intro nomT _
    have haff_nom := staticClockOk_devResidual_affine dep hh hd t₀
      ((bRef : ℝ) * D + sOff) (nomT + sOff)
    have hdiff_nom : (nomT + sOff) - ((bRef : ℝ) * D + sOff) = nomT - (bRef : ℝ) * D := by ring
    rw [hdiff_nom] at haff_nom
    have hsplit : medianOf origs + nomT + slope * (nomT - (bRef : ℝ) * D)
          - ch (PathSample.devTimeOf θ ω dep x t₀ (nomT + sOff))
        = (medianOf origs - trueRes bRef)
          - (((ch (PathSample.devTimeOf θ ω dep x t₀ (nomT + sOff)) - (nomT + sOff))
              - (ch (PathSample.devTimeOf θ ω dep x t₀ ((bRef : ℝ) * D + sOff))
                - ((bRef : ℝ) * D + sOff)))
            - s₀ * (nomT - (bRef : ℝ) * D))
          + (slope - s₀) * (nomT - (bRef : ℝ) * D) := by
      dsimp only [trueRes]; ring
    have hdist_nom : |nomT - (bRef : ℝ) * D| ≤ (tailGap : ℝ) * D + |nomT - (b : ℝ) * D| := by
      have h1 : nomT - (bRef : ℝ) * D = (nomT - (b : ℝ) * D) + ((b : ℝ) - (bRef : ℝ)) * D := by ring
      rw [h1]
      have hbg : ((b : ℝ) - (bRef : ℝ)) * D ≤ (tailGap : ℝ) * D := by
        have hcast : ((b - bRef : ℕ) : ℝ) ≤ (tailGap : ℝ) := by exact_mod_cast hbRef_gap
        rw [Nat.cast_sub hbRef_le_b] at hcast
        exact mul_le_mul_of_nonneg_right hcast hD.le
      have hnn : 0 ≤ ((b : ℝ) - (bRef : ℝ)) * D :=
        mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hbRef_le_b)) hD.le
      calc |(nomT - (b : ℝ) * D) + ((b : ℝ) - (bRef : ℝ)) * D|
          ≤ |nomT - (b : ℝ) * D| + |((b : ℝ) - (bRef : ℝ)) * D| := abs_add_le _ _
        _ = |nomT - (b : ℝ) * D| + ((b : ℝ) - (bRef : ℝ)) * D := by rw [abs_of_nonneg hnn]
        _ ≤ (tailGap : ℝ) * D + |nomT - (b : ℝ) * D| := by linarith
    have herr_s_nn : 0 ≤ err_s := add_nonneg
      (div_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hD.le))
      (staticWanderSlopeCap_nonneg z_w z_sk)
    set errNom := ((ch (PathSample.devTimeOf θ ω dep x t₀ (nomT + sOff)) - (nomT + sOff))
        - (ch (PathSample.devTimeOf θ ω dep x t₀ ((bRef : ℝ) * D + sOff))
          - ((bRef : ℝ) * D + sOff)))
      - s₀ * (nomT - (bRef : ℝ) * D)
    have haff_nom' : |errNom| ≤ C_W * |nomT - (bRef : ℝ) * D| := haff_nom
    rw [hsplit]
    calc |(medianOf origs - trueRes bRef) - errNom + (slope - s₀) * (nomT - (bRef : ℝ) * D)|
        ≤ |(medianOf origs - trueRes bRef) - errNom|
          + |(slope - s₀) * (nomT - (bRef : ℝ) * D)| := abs_add_le _ _
      _ ≤ (|medianOf origs - trueRes bRef| + |errNom|)
            + |slope - s₀| * |nomT - (bRef : ℝ) * D| := by
          rw [abs_mul]; exact add_le_add_left (abs_sub _ _) _
      _ ≤ (origErr + C_W * |nomT - (bRef : ℝ) * D|) + err_s * |nomT - (bRef : ℝ) * D| := by
          rw [hslope_eq]
          exact add_le_add (add_le_add horig_err haff_nom')
            (mul_le_mul_of_nonneg_right hslope_err (abs_nonneg _))
      _ = ε_err + (err_s + C_W) * ((win : ℝ) * D + |nomT - (bRef : ℝ) * D|) := by
          dsimp only [origErr]; ring
      _ ≤ ε_err + (err_s + C_W) * (((win + tailGap : ℕ) : ℝ) * D + |nomT - (b : ℝ) * D|) := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left ?_
            (add_nonneg herr_s_nn (staticWanderSlopeCap_nonneg z_w z_sk))) _
          push_cast; linarith

/-- Helper: under `StaticClockOk`, `devSafeReport` leaves a clean report untouched. -/
theorem devSafeReport_eq_of_staticClockOk (dep : Deployment H R) {z_w z_sk : ℝ}
    {x : Option (Fin R)} {p : UnifiedSpace H R}
    (hh : StaticClockHostOk z_w z_sk (PathSample.devHost dep x) p)
    (hd : StaticClockDevOk z_w z_sk x p)
    {cbJitterTol biasTol refOff t₀ sRep δ_d ε_err : ℝ}
    {tcb : Time}
    (hge : PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ (sRep - refOff) ≤ tcb)
    (hdel : tcb - PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ (sRep - refOff)
      ≤ δ_d)
    {repErr : ℝ} (herr : |repErr| ≤ ε_err)
    (hhi : ε_err + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * |refOff| ≤ biasTol)
    (hlo : Real.exp (staticKappaEff z_w z_sk) * δ_d
        + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * |refOff| + ε_err
      ≤ max cbJitterTol biasTol) :
    let θ := extractHyper p.1; let ω := extractDyn p.2; let h := PathSample.devHost dep x
    let now := PathSample.hostReading θ ω h tcb
    let adjRep := PathSample.hostReading θ ω h
      (PathSample.devTimeOf θ ω dep x t₀ sRep) + repErr
    devSafeReport cbJitterTol biasTol refOff now adjRep = adjRep := by
  intro θ ω h now adjRep
  set κ := staticKappaEff z_w z_sk
  set tReq := PathSample.devTimeOf θ ω dep x t₀ (sRep - refOff)
  set tOut := PathSample.devTimeOf θ ω dep x t₀ sRep
  have hκ0 : 0 ≤ κ := by
    have : 0 ≤ |PathSample.hostLogRateAt θ ω h 0| := abs_nonneg _
    linarith [(staticClockHostOk_logRate_bounds hh 0).2.2]
  have hcb_lo : 0 ≤ PathSample.hostReading θ ω h tcb - PathSample.hostReading θ ω h tReq := by
    have hsb := staticClockOk_hostReading_diff_bounds hh hge
    have hnn : 0 ≤ Real.exp (-κ) * (tcb - tReq) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hge)
    linarith [hsb.1]
  have hcb_hi : PathSample.hostReading θ ω h tcb - PathSample.hostReading θ ω h tReq
      ≤ Real.exp κ * δ_d :=
    (staticClockOk_hostReading_diff_bounds hh hge).2.trans
      (mul_le_mul_of_nonneg_left hdel (Real.exp_pos _).le)
  -- Bound `|(ch tOut - ch tReq) - refOff| ≤ (exp(2κ) - 1) * |refOff|`:
  have href_err : |(PathSample.hostReading θ ω h tOut - PathSample.hostReading θ ω h tReq) - refOff|
      ≤ (Real.exp (2 * κ) - 1) * |refOff| := by
    have he2 : Real.exp κ * Real.exp κ = Real.exp (2 * κ) := by rw [← Real.exp_add]; congr 1; ring
    have hem2 : Real.exp (-κ) * Real.exp (-κ) = Real.exp (-(2 * κ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2e : 2 ≤ Real.exp (2 * κ) + Real.exp (-(2 * κ)) := by
      have hp : 0 ≤ (Real.exp κ - Real.exp (-κ)) ^ 2 := sq_nonneg _
      have he : (Real.exp κ - Real.exp (-κ)) ^ 2 = Real.exp (2 * κ) - 2 + Real.exp (-(2 * κ)) := by
        have e3 : Real.exp κ * Real.exp (-κ) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      linarith
    rcases le_total 0 refOff with h0 | h0
    · have hle : sRep - refOff ≤ sRep := by linarith
      have hdt := staticClockOk_devTimeOf_sub_bounds dep hh hd t₀ hle
      have hdiff : sRep - (sRep - refOff) = refOff := by ring
      rw [hdiff] at hdt
      have ht_le : tReq ≤ tOut := by
        have : 0 ≤ Real.exp (-κ) * refOff := mul_nonneg (Real.exp_pos _).le h0
        linarith [hdt.1]
      have hdh := staticClockOk_hostReading_diff_bounds hh ht_le
      have hup : PathSample.hostReading θ ω h tOut - PathSample.hostReading θ ω h tReq
          ≤ Real.exp (2 * κ) * refOff := by
        calc _ ≤ Real.exp κ * (tOut - tReq) := hdh.2
          _ ≤ Real.exp κ * (Real.exp κ * refOff) :=
              mul_le_mul_of_nonneg_left hdt.2 (Real.exp_pos _).le
          _ = Real.exp (2 * κ) * refOff := by rw [← mul_assoc, he2]
      have hdn : Real.exp (-(2 * κ)) * refOff
          ≤ PathSample.hostReading θ ω h tOut - PathSample.hostReading θ ω h tReq := by
        calc Real.exp (-(2 * κ)) * refOff = Real.exp (-κ) * (Real.exp (-κ) * refOff) := by
              rw [← mul_assoc, hem2]
          _ ≤ Real.exp (-κ) * (tOut - tReq) :=
              mul_le_mul_of_nonneg_left hdt.1 (Real.exp_pos _).le
          _ ≤ _ := hdh.1
      rw [abs_of_nonneg h0, abs_le]
      constructor <;> nlinarith
    · have hle : sRep ≤ sRep - refOff := by linarith
      have hdt := staticClockOk_devTimeOf_sub_bounds dep hh hd t₀ hle
      have hdiff : (sRep - refOff) - sRep = -refOff := by ring
      rw [hdiff] at hdt
      have ht_le : tOut ≤ tReq := by
        have : 0 ≤ Real.exp (-κ) * (-refOff) := mul_nonneg (Real.exp_pos _).le (by linarith)
        linarith [hdt.1]
      have hdh := staticClockOk_hostReading_diff_bounds hh ht_le
      have hup : PathSample.hostReading θ ω h tReq - PathSample.hostReading θ ω h tOut
          ≤ Real.exp (2 * κ) * (-refOff) := by
        calc _ ≤ Real.exp κ * (tReq - tOut) := hdh.2
          _ ≤ Real.exp κ * (Real.exp κ * (-refOff)) :=
              mul_le_mul_of_nonneg_left hdt.2 (Real.exp_pos _).le
          _ = Real.exp (2 * κ) * (-refOff) := by rw [← mul_assoc, he2]
      have hdn : Real.exp (-(2 * κ)) * (-refOff)
          ≤ PathSample.hostReading θ ω h tReq - PathSample.hostReading θ ω h tOut := by
        calc Real.exp (-(2 * κ)) * (-refOff) = Real.exp (-κ) * (Real.exp (-κ) * (-refOff)) := by
              rw [← mul_assoc, hem2]
          _ ≤ Real.exp (-κ) * (tReq - tOut) :=
              mul_le_mul_of_nonneg_left hdt.1 (Real.exp_pos _).le
          _ ≤ _ := hdh.1
      rw [abs_of_nonpos h0, abs_le]
      constructor <;> nlinarith
  unfold devSafeReport; dsimp only
  have h1 : now + refOff - max cbJitterTol biasTol ≤ adjRep := by
    have := (abs_le.mp herr).1; have := (abs_le.mp href_err).1
    dsimp only [now, adjRep]; linarith
  have h2 : adjRep ≤ now + refOff + biasTol := by
    have := (abs_le.mp herr).2; have := (abs_le.mp href_err).2
    dsimp only [now, adjRep]; linarith
  exact ite_eq_left ⟨h1, h2⟩

end SlowRingSlopeAndReadErr

/-! ## Section 4: Pathwise strided Cox telescoping bounds -/

section StridedCoxTelescoping

/-- **Exact 1-step Cox backlog drain under `P ≤ v - u` and `P ≤ backlog X u`:**
`backlog X v ≤ backlog X u + (X v - X u) - P`. -/
theorem backlog_sub_le_inc_sub_of_ge {X : Time → ℝ} (hX : Monotone X)
    (hbl : ∀ s, GenerativeWorld.IsBacklog X s (backlog X s))
    {u v P : ℝ} (huv : u ≤ v) (hP_gap : P ≤ v - u) (hP_bl : P ≤ backlog X u) :
    backlog X v ≤ backlog X u + (X v - X u) - P := by
  rcases le_max_iff.mp (backlog_step_le_max hX hbl huv) with h1 | h2
  · linarith
  · linarith

/-- **Strided `hostPaused` dirty-anchor telescoping lemma (`strided_backlog_gt_card_mul_le`):**
if `t : Fin m → Time` is spaced by `t (i+1) - t i ≥ P` with `T_lo ≤ t 0` and `t (m-1) ≤ T_hi`,
and `P ≤ backlog X (t i)` for all `i : Fin m`, then `m * P ≤ backlog X T_lo + (X T_hi - X T_lo)`.
-/
theorem strided_backlog_ge_card_mul_le {X : Time → ℝ} (hX : Monotone X)
    (hbl : ∀ s, GenerativeWorld.IsBacklog X s (backlog X s))
    {P T_lo T_hi : ℝ} (hP : 0 ≤ P) (hT : T_lo ≤ T_hi) :
    ∀ {m : ℕ} (t : Fin m → Time),
      (∀ i, T_lo ≤ t i ∧ t i ≤ T_hi) →
      (∀ i (hi : i + 1 < m), P ≤ t ⟨i + 1, hi⟩ - t ⟨i, by omega⟩) →
      (∀ i, P ≤ backlog X (t i)) →
      (m : ℝ) * P ≤ backlog X T_lo + (X T_hi - X T_lo) := by
  intro m
  induction m with
  | zero =>
      intro _ _ _ _
      simp only [Nat.cast_zero, zero_mul]
      linarith [backlog_nonneg X T_lo, hX hT]
  | succ m ih =>
      intro t hbounds hgap hge
      -- Prove stronger invariant by induction on `k ≤ m`:
      have hinv : ∀ k (hk : k ≤ m),
          backlog X (t ⟨k, by omega⟩) + (k : ℝ) * P
            ≤ backlog X T_lo + (X (t ⟨k, by omega⟩) - X T_lo) := by
        intro k
        induction k with
        | zero =>
            intro _
            simp only [Nat.cast_zero, zero_mul, add_zero]
            have h0 := (hbounds ⟨0, Nat.succ_pos m⟩).1
            rcases le_max_iff.mp (backlog_step_le_max hX hbl h0) with h1 | h2
            · linarith
            · linarith [backlog_nonneg X T_lo]
        | succ k ihk =>
            intro hk
            have hprev := ihk (by omega)
            have hstep := backlog_sub_le_inc_sub_of_ge hX hbl
              (u := t ⟨k, by omega⟩) (v := t ⟨k + 1, by omega⟩)
              (by linarith [hgap k (by omega)]) (hgap k (by omega)) (hge ⟨k, by omega⟩)
            push_cast; linarith
      have hlast := hinv m le_rfl
      have hX_le : X (t ⟨m, Nat.lt_succ_self m⟩) ≤ X T_hi :=
        hX (hbounds ⟨m, Nat.lt_succ_self m⟩).2
      have hbl_last := hge ⟨m, Nat.lt_succ_self m⟩
      push_cast; linarith

/-- **Strided `devBiasEp` dirty-anchor telescoping lemma (`strided_backlog_pos_card_le`):**
if `backlog X T_lo = 0` and `t : Fin m → Time` lies in `[T_lo, T_hi]` with
`gap ≤ t (i + 1) - t i` (`0 < gap`), then the number of `i : Fin m` with `0 < backlog X (t i)` is
at most the number of intervals where `X` strictly increased PLUS `(X T_hi - X T_lo) / gap`! -/
theorem strided_backlog_pos_card_le {X : Time → ℝ} (hX : Monotone X)
    (hbl : ∀ s, GenerativeWorld.IsBacklog X s (backlog X s))
    {gap T_lo T_hi : ℝ} (hgap_pos : 0 < gap) (hT : T_lo ≤ T_hi)
    (hbl0 : backlog X T_lo ≤ 0) {m : ℕ} (t : Fin m → Time)
    (hbounds : ∀ i, T_lo ≤ t i ∧ t i ≤ T_hi)
    (hgap : ∀ i (hi : i + 1 < m), gap ≤ t ⟨i + 1, hi⟩ - t ⟨i, by omega⟩) :
    let prevT : Fin m → Time := fun i =>
      if i.val = 0 then T_lo else t ⟨i.val - 1, by omega⟩
    let njumps := (Finset.univ.filter fun i : Fin m => X (prevT i) < X (t i)).card
    let npos := (Finset.univ.filter fun i : Fin m => 0 < backlog X (t i)).card
    (npos : ℝ) ≤ (njumps : ℝ) + (X T_hi - X T_lo) / gap := by
  intro prevT njumps npos
  -- Count `Case B`: `0 < backlog X (t i)` AND `X (prevT i) = X (t i)`!
  -- Wait: if `i = 0`, `X T_lo = X (t 0)` and `backlog X T_lo ≤ 0` implies `backlog X (t 0) ≤ 0`!
  -- If `i > 0`, `X (t (i-1)) = X (t i)` and `0 < backlog X (t i)` implies
  -- `backlog X (t i) ≤ backlog X (t (i-1)) - gap`!
  let CaseB := Finset.univ.filter fun i : Fin m => 0 < backlog X (t i) ∧ ¬ (X (prevT i) < X (t i))
  have hsplit : npos ≤ njumps + CaseB.card := by
    have hsub : (Finset.univ.filter fun i : Fin m => 0 < backlog X (t i))
        ⊆ (Finset.univ.filter fun i : Fin m => X (prevT i) < X (t i)) ∪ CaseB := by
      intro i hi
      by_cases hj : X (prevT i) < X (t i)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2, hj⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Prove `CaseB.card * gap ≤ X T_hi - X T_lo` by telescoping `backlog X (t k)`:
  have hcaseB_le : (CaseB.card : ℝ) * gap ≤ X T_hi - X T_lo := by
    cases m with
    | zero => simp [CaseB]; linarith [hX hT]
    | succ m' =>
        have hstep_inv : ∀ k (hk : k ≤ m'),
            let cnt := (Finset.univ.filter fun i : Fin (m' + 1) =>
              i.val ≤ k ∧ 0 < backlog X (t i) ∧ ¬ (X (prevT i) < X (t i))).card
            backlog X (t ⟨k, by omega⟩) + (cnt : ℝ) * gap ≤ X (t ⟨k, by omega⟩) - X T_lo := by
          intro k
          induction k with
          | zero =>
              intro _
              dsimp only
              have h0_le : T_lo ≤ t ⟨0, Nat.succ_pos m'⟩ := (hbounds ⟨0, Nat.succ_pos m'⟩).1
              have hbl_0 : backlog X (t ⟨0, Nat.succ_pos m'⟩)
                  ≤ X (t ⟨0, Nat.succ_pos m'⟩) - X T_lo := by
                rcases le_max_iff.mp (backlog_step_le_max hX hbl h0_le) with h1 | h2
                · linarith
                · exact h2
              have hcnt0 : (Finset.univ.filter fun i : Fin (m' + 1) =>
                  i.val ≤ 0 ∧ 0 < backlog X (t i) ∧ ¬ (X (prevT i) < X (t i))).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro i _
                rintro ⟨hi0, hpos, hno⟩
                have hi_eq : i = ⟨0, Nat.succ_pos m'⟩ := Fin.ext (Nat.le_zero.mp hi0)
                subst hi_eq
                have hXeq : X (t ⟨0, Nat.succ_pos m'⟩) ≤ X T_lo :=
                  not_lt.mp (by simpa [prevT] using hno)
                linarith
              rw [hcnt0, Nat.cast_zero, zero_mul, add_zero]; exact hbl_0
          | succ k ihk =>
              intro hk
              dsimp only
              have hprev := ihk (by omega)
              set ik : Fin (m' + 1) := ⟨k + 1, by omega⟩
              set ip : Fin (m' + 1) := ⟨k, by omega⟩
              have hfilt_eq : (Finset.univ.filter fun i : Fin (m' + 1) =>
                    i.val ≤ k + 1 ∧ 0 < backlog X (t i) ∧ ¬ (X (prevT i) < X (t i))).card
                  = (Finset.univ.filter fun i : Fin (m' + 1) =>
                      i.val ≤ k ∧ 0 < backlog X (t i) ∧ ¬ (X (prevT i) < X (t i))).card
                    + if 0 < backlog X (t ik) ∧ ¬ (X (prevT ik) < X (t ik)) then 1 else 0 := by
                by_cases hcond : 0 < backlog X (t ik) ∧ ¬ (X (prevT ik) < X (t ik))
                · rw [ite_eq_left hcond]
                  have hins : (Finset.univ.filter fun i : Fin (m' + 1) =>
                        i.val ≤ k + 1 ∧ 0 < backlog X (t i) ∧ ¬ (X (prevT i) < X (t i)))
                      = insert ik (Finset.univ.filter fun i : Fin (m' + 1) =>
                        i.val ≤ k ∧ 0 < backlog X (t i) ∧ ¬ (X (prevT i) < X (t i))) := by
                    ext i
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                      Fin.ext_iff, ik]
                    constructor
                    · rintro ⟨h1, h2, h3⟩
                      rcases Nat.le_succ_iff_eq_or_le.mp h1 with heq | hle
                      · left; exact heq
                      · right; exact ⟨hle, h2, h3⟩
                    · rintro (heq | ⟨h1, h2, h3⟩)
                      · have : i = ik := Fin.ext heq; subst this; exact ⟨le_rfl, hcond.1, hcond.2⟩
                      · exact ⟨by omega, h2, h3⟩
                  have hnot : ik ∉ Finset.univ.filter (fun i : Fin (m' + 1) =>
                      i.val ≤ k ∧ 0 < backlog X (t i) ∧ ¬ (X (prevT i) < X (t i))) := by
                    simp [ik]
                  rw [hins, Finset.card_insert_of_notMem hnot]
                · rw [ite_eq_right hcond, add_zero]
                  congr 1; ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨h1, h2, h3⟩
                    rcases Nat.le_succ_iff_eq_or_le.mp h1 with heq | hle
                    · have : i = ik := Fin.ext heq; subst this; exact (hcond ⟨h2, h3⟩).elim
                    · exact ⟨hle, h2, h3⟩
                  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
              rw [hfilt_eq]
              have htk_le : t ip ≤ t ik := by linarith [hgap k (by omega)]
              by_cases hcond : 0 < backlog X (t ik) ∧ ¬ (X (prevT ik) < X (t ik))
              · rw [ite_eq_left hcond]
                have hXeq : X (t ik) = X (t ip) := le_antisymm
                  (not_lt.mp (by simpa [prevT, ik, ip] using hcond.2)) (hX htk_le)
                -- With `X (t ik) = X (t ip)` and `0 < backlog X (t ik)`, backlog drops by `gap`:
                have hbl_drop : backlog X (t ik) ≤ backlog X (t ip) - gap := by
                  rcases le_max_iff.mp (backlog_step_le_max hX hbl htk_le) with h1 | h2
                  · linarith [hgap k (by omega)]
                  · linarith [hcond.1]
                push_cast; linarith
              · rw [ite_eq_right hcond, add_zero]
                have hbl_step : backlog X (t ik) ≤ backlog X (t ip) + (X (t ik) - X (t ip)) := by
                  rcases le_max_iff.mp (backlog_step_le_max hX hbl htk_le) with h1 | h2
                  · linarith
                  · linarith [backlog_nonneg X (t ip)]
                linarith
        have hlast := hstep_inv m' le_rfl
        have hcnt_eq : (Finset.univ.filter fun i : Fin (m' + 1) =>
              i.val ≤ m' ∧ 0 < backlog X (t i) ∧ ¬ (X (prevT i) < X (t i))) = CaseB := by
          ext i; simp only [CaseB, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩
        rw [hcnt_eq] at hlast
        have hX_le : X (t ⟨m', Nat.lt_succ_self m'⟩) ≤ X T_hi :=
          hX (hbounds ⟨m', Nat.lt_succ_self m'⟩).2
        linarith [backlog_nonneg X (t ⟨m', Nat.lt_succ_self m'⟩)]
  have h1 : (npos : ℝ) ≤ (njumps : ℝ) + (CaseB.card : ℝ) := by exact_mod_cast hsplit
  have h2 : (CaseB.card : ℝ) ≤ (X T_hi - X T_lo) / gap := (le_div_iff₀ hgap_pos).mpr hcaseB_le
  linarith

/-- **3-line chunk `devBiasEp` lemma (`backlog_pos_on_Icc_imp`):**
if `backlog X t > 0` for some `t ∈ [T_lo, T_hi]`, then EITHER `backlog X T_lo > 0` OR
`X T_hi - X T_lo > 0`. -/
theorem backlog_pos_on_Icc_imp {X : Time → ℝ} (hX : Monotone X)
    (hbl : ∀ s, GenerativeWorld.IsBacklog X s (backlog X s))
    {T_lo T_hi t : Time} (hlo : T_lo ≤ t) (hhi : t ≤ T_hi) (hpos : 0 < backlog X t) :
    0 < backlog X T_lo ∨ 0 < X T_hi - X T_lo := by
  by_contra h; push Not at h
  have hXeq : X t ≤ X T_lo := (hX hhi).trans (by linarith [h.2])
  rcases le_max_iff.mp (backlog_step_le_max hX hbl hlo) with h1 | h2
  · linarith [h.1]
  · linarith

end StridedCoxTelescoping

end Unisono.Solutions.Adaptive.Unified
