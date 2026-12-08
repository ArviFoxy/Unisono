/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedLocalPlay
public import Unisono.Solutions.Adaptive.UnifiedRealisticSlices
public import Unisono.Solutions.Adaptive.UnifiedCondFloor
public import Unisono.Solutions.Adaptive.UnifiedRestarts

/-!
# 3-Way Cost Decomposition, Weight-Aware Level Optimality, and Realistic Baseline Barriers

Packages the headline non-vacuous optimality certificates and realistic `O(1σ–2.5σ)` positive-mass
baseline barriers on the **single** unified model `UnifiedWorld`:

1. **Explicit 3-way cost decomposition (`Section 1`):**
   - Decomposes `unifiedTightCeiling` and `unifiedLocalTightCeiling` cleanly into:
     - **Estimation** (`sync + tracking`),
     - **Level / Playout** (`latency + missed + discontinuities`), and
     - **Regulation** (`roughness`, via the anti-windup `unifiedTightRoughRate`),
   - Certifies concrete zero-hypothesis all-6-nonzero (`c = ⟨1, 1 / 5000, 1, 1, 1, 1⟩`) bounds on
     both single-speaker (`R = 1`) and two-speaker (`R = 2`, active `c.sync = 1`) `48 kHz` local
     deployments against the strictly positive Bayes oracle floor `unifiedNonGaugeFloor`, refuting
     `CodedSolution.silence` on the exact same `UnifiedOptimalWithin` certificate.
2. **Weight-aware 4-quadrant optimal level & low-latency mode (`Section 2`):**
   - `unifiedBaseTarget_tradeoff_minimizer`: proves that for `0 < c.tracking`, `unifiedBaseTarget`
     is the exact global minimizer of `L ↦ c.tracking * (L - tgtLat)² + c.latency * L` over `L ≥ 0`.
   - `unifiedBaseTarget_lowLatency_eq_zero`: proves that for `c.tracking = 0, 0 < c.latency`,
     `unifiedBaseTarget = 0` so `unifiedSolution` tracks empirical causal delivery latency instead
     of following `w.target`.
   - `targetFollowing_lowLatency_floor_ge`: proves a strictly positive integrated lower bound for
     every target-following solution when `c.tracking = 0, 0 < c.latency, 0 < c.missed`.
3. **Realistic `O(1σ–2.5σ)` positive-mass baseline barriers (`Section 3`):**
   - `realisticLocal_targetBlind_floor_numeric`: `TargetBlind` (`FixedDelay`) barrier on
     `realisticLocalBox` (`H = Unit, R = 1`, all coords in `[-2, 1]`, `0σ` switching `[-1, 1]`).
   - `realisticWifi_noArq_floor_package`: `UnifiedHandoverOnly` (`NoArq`) barrier on
     `realisticWifiBox` (`H = Fin 2, R = 1`, all coords in `[-1, 3/2]`, `0σ` switching `[-1, 1]`).
   - `realisticHybrid_star_floor_numeric`: `Star` barrier on `realisticHybridStarBox`
     (`H = Fin 3, R = 2`, all coords in `[-5/2, 5/2]`, `0σ` switching `[-1, 1]`), powered by the
     `36 / ν²` Hellinger–Fisher bound and `starSplitCutoffMean = 1` (`> 5,800×` sharper than
     `hybridPeerStarFloorLB`).
4. **Tight per-`θ` conditional roughness & all-6-nonzero conditional silence refutation
   (`Section 4`):**
   - Upgrades `UnifiedCondFloor` with the anti-windup per-`θ` roughness ceiling
     `unifiedCondTightRoughRate`, proving
     `unifiedSolution_cond_nonTrivial_local_tight_refutes_silence` against the strictly positive
     per-`θ` Bayes oracle floor `0 < unifiedCondRxFloor dep c θ < ⊤`.
5. **Tight finite-horizon Poisson-restart ceiling & all-6-nonzero silence separation
   (`Section 5`):**
   - Upgrades `UnifiedRestarts` with the anti-windup local tight ceiling and linear muted-sample
     bound (`unifiedSolution_local_tight_accruedCost_lintegral_le`,
     `unifiedSolution_local_tight_restartExpectedCost_le`,
     `unifiedSolution_local_tight_limsup_restartExpectedCost_le`).
   - Proves zero-hypothesis all-6-nonzero finite-horizon Poisson-restart separation strictly
     beating `CodedSolution.silence` on both single-speaker (`R = 1`) and two-speaker (`R = 2`,
     active `c.sync = 1`) `48 kHz` local deployments.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (pairOf refOrientation refOrientation_pairOf)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Explicit 3-Way Cost Decomposition (`Estimation`, `Level`, `Regulation`) -/

section ThreeWayDecomposition

/-- Estimation component (`sync + tracking`) of `unifiedTightCeiling`. -/
def unifiedEstCeiling (R : ℕ) (c : Weights) (L : ℝ) : ℝ≥0∞ :=
  (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
    + (c.tracking : ℝ≥0∞)
        * (ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment)

/-- Level / playout component (`latency + missed + discontinuities`) of `unifiedTightCeiling`. -/
def unifiedLevelCeiling (dep : Deployment H R) (c : Weights) (u μ L : ℝ) : ℝ≥0∞ :=
  let rOut := dep.rate * Real.exp maxClockLogRate
  (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.missed : ℝ≥0∞)
        * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u) * rOut)
          + ENNReal.ofReal 2 * ENNReal.ofReal (μ * rOut))
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal (μ * rOut)

/-- Regulation component (`roughness`) of `unifiedTightCeiling`. -/
def unifiedRegCeiling [Fintype H] [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (μ : ℝ) : ℝ≥0∞ :=
  (c.roughness : ℝ≥0∞)
    * ENNReal.ofReal (unifiedTightRoughRate dep lookahead c u adaptTime ermWindow μ)

theorem unifiedTightCeiling_eq_threeWay [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (μ : ℝ) :
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    unifiedTightCeiling dep lookahead c u adaptTime ermWindow μ
      = unifiedEstCeiling R c L
        + unifiedLevelCeiling dep c u μ L
        + unifiedRegCeiling dep lookahead c u adaptTime ermWindow μ := by
  unfold unifiedTightCeiling unifiedEstCeiling unifiedLevelCeiling unifiedRegCeiling
  ring

theorem unifiedLocalTightCeiling_eq_threeWay [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (μ : ℝ) :
    let L := unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow
    unifiedLocalTightCeiling dep lookahead c u adaptTime ermWindow μ
      = unifiedEstCeiling R c L
        + unifiedLevelCeiling dep c u μ L
        + unifiedRegCeiling dep lookahead c u adaptTime ermWindow μ := by
  unfold unifiedLocalTightCeiling unifiedEstCeiling unifiedLevelCeiling unifiedRegCeiling
  ring

theorem unifiedSolution_threeWay_local_all6_singleSpeaker :
    let dep := localAudioWitnessDep
    let lookahead : ℕ+ := ⟨1, by decide⟩
    let c := allSixLocalWeights
    let u : ℝ := 1 / 500
    let σ := unifiedSolution dep lookahead c u 1 1
    let L := unifiedLocalHardLatencyCap dep lookahead c u 1 1
    let U := unifiedLocalTightCeiling dep lookahead c u 1 1 (1 / 16)
    let F := unifiedNonGaugeFloor dep c u
    0 < F
      ∧ U = unifiedEstCeiling 1 c L
            + unifiedLevelCeiling dep c u (1 / 16) L
            + unifiedRegCeiling dep lookahead c u 1 1 (1 / 16)
      ∧ σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U
      ∧ σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
          < (CodedSolution.silence : CodedSolution Unit 1 Unit).leastExpectedCost
              unifiedMeasure (unifiedWorld dep) lookahead c
      ∧ UnifiedOptimalWithin dep lookahead c u (U - F) σ
      ∧ ¬ UnifiedOptimalWithin dep lookahead c u (U - F)
            (CodedSolution.silence : CodedSolution Unit 1 Unit) := by
  intro dep lookahead c u σ L U F
  obtain ⟨hbeat, hopt, hnsil⟩ := exists_local_all6_strictly_beats_and_refutes_silence
  have hFpos : 0 < F :=
    unifiedNonGaugeFloor_pos dep u (by decide) (by dsimp [c, allSixLocalWeights]; norm_num)
  have hC : LocalPlayContract dep lookahead u := by
    refine ⟨by decide, fun _ => rfl, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      ?_, ?_, by norm_num, by norm_num⟩ <;>
      (dsimp [dep, localAudioWitnessDep, lookahead]; norm_num)
  have hmute := unifiedSolution_local_muted_longRun_le (c := c) (adaptTime := 1) (ermWindow := 1)
    hC (by right; refine ⟨by dsimp [c, allSixLocalWeights]; norm_num, ?_⟩
           dsimp [c, allSixLocalWeights]; norm_num) zero_lt_one
  have hU : σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U :=
    unifiedSolution_avgExpectedCost_le_local_tight dep lookahead c hC.hu_nonneg
      (by dsimp [u]; norm_num) zero_lt_one 1 (by norm_num) hC.hlocal (by rwa [← mul_assoc])
  exact ⟨hFpos, unifiedLocalTightCeiling_eq_threeWay dep lookahead c u 1 1 (1 / 16),
    hU, hbeat, hopt, hnsil⟩

/-- **Zero-hypothesis 3-way cost decomposition and all-6-nonzero silence refutation (`R = 2`,
active `c.sync = 1`):** proves strictly positive Bayes oracle floor, explicit estimation + level +
regulation budget summing strictly below half of `CodedSolution.silence`'s cost, and formal
refutation of `Silence` on the exact same `UnifiedOptimalWithin` certificate. -/
theorem unifiedSolution_threeWay_local_all6_twoSpeaker :
    let dep := localTwoSpeakerWitnessDep
    let lookahead : ℕ+ := ⟨1, by decide⟩
    let c := allSixLocalWeights
    let u : ℝ := 1 / 500
    let σ := unifiedSolution dep lookahead c u 1 1
    let L := unifiedLocalHardLatencyCap dep lookahead c u 1 1
    let U := unifiedLocalTightCeiling dep lookahead c u 1 1 (1 / 16)
    let F := unifiedNonGaugeFloor dep c u
    0 < F
      ∧ U = unifiedEstCeiling 2 c L
            + unifiedLevelCeiling dep c u (1 / 16) L
            + unifiedRegCeiling dep lookahead c u 1 1 (1 / 16)
      ∧ σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U
      ∧ σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
          < (CodedSolution.silence : CodedSolution Unit 2 Unit).leastExpectedCost
              unifiedMeasure (unifiedWorld dep) lookahead c
      ∧ UnifiedOptimalWithin dep lookahead c u (U - F) σ
      ∧ ¬ UnifiedOptimalWithin dep lookahead c u (U - F)
            (CodedSolution.silence : CodedSolution Unit 2 Unit) := by
  intro dep lookahead c u σ L U F
  obtain ⟨hbeat, hopt, hnsil⟩ := exists_local_two_speaker_all6_refutes_silence
  have hFpos : 0 < F :=
    unifiedNonGaugeFloor_pos dep u (by decide) (by dsimp [c, allSixLocalWeights]; norm_num)
  have hC : LocalPlayContract dep lookahead u := by
    refine ⟨by decide, fun _ => rfl, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      ?_, ?_, by norm_num, by norm_num⟩ <;>
      (dsimp [dep, localTwoSpeakerWitnessDep, lookahead]; norm_num)
  have hmute := unifiedSolution_local_muted_longRun_le (c := c) (adaptTime := 1) (ermWindow := 1)
    hC (by right; refine ⟨by dsimp [c, allSixLocalWeights]; norm_num, ?_⟩
           dsimp [c, allSixLocalWeights]; norm_num) zero_lt_one
  have hU : σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c ≤ U :=
    unifiedSolution_avgExpectedCost_le_local_tight dep lookahead c hC.hu_nonneg
      (by dsimp [u]; norm_num) zero_lt_one 1 (by norm_num) hC.hlocal (by rwa [← mul_assoc])
  exact ⟨hFpos, unifiedLocalTightCeiling_eq_threeWay dep lookahead c u 1 1 (1 / 16),
    hU, hbeat, hopt, hnsil⟩

end ThreeWayDecomposition

/-! ## Section 2: Weight-Aware 4-Quadrant Optimal Level & Low-Latency Mode -/

section WeightAwareLevel

/-- **Exact quadratic-plus-linear level minimizer (`unifiedBaseTarget_tradeoff_minimizer`):**
whenever `0 < p.weights.tracking`, `unifiedBaseTarget p tgtLat` is the exact global minimizer of
`L ↦ p.weights.tracking * (L - tgtLat) ^ 2 + p.weights.latency * L` over `L ≥ 0`. -/
theorem unifiedBaseTarget_tradeoff_minimizer (p : ProtocolParams ℝ) (ht : 0 < p.weights.tracking)
    (tgtLat : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    p.weights.tracking * (unifiedBaseTarget p tgtLat - tgtLat) ^ 2
        + p.weights.latency * unifiedBaseTarget p tgtLat
      ≤ p.weights.tracking * (L - tgtLat) ^ 2 + p.weights.latency * L := by
  unfold unifiedBaseTarget
  rw [ite_eq_right ht.ne']
  set x0 : ℝ := tgtLat - p.weights.latency / (2 * p.weights.tracking)
  have hident : ∀ y : ℝ, p.weights.tracking * (y - tgtLat) ^ 2 + p.weights.latency * y
      = p.weights.tracking * (y - x0) ^ 2
          + (p.weights.tracking * (x0 - tgtLat) ^ 2 + p.weights.latency * x0) := fun y => by
    dsimp only [x0]; field_simp [ht.ne']; ring
  rw [hident (max 0 x0), hident L]
  have hsq : (max 0 x0 - x0) ^ 2 ≤ (L - x0) ^ 2 := by
    rcases le_total 0 x0 with hx0 | hx0
    · rw [max_eq_right hx0, sub_self, zero_pow (by norm_num)]; exact sq_nonneg _
    · rw [max_eq_left hx0, zero_sub, neg_sq]
      exact sq_le_sq' (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hsq ht.le]

/-- **Exact low-latency mode (`unifiedBaseTarget_lowLatency_eq_zero`):** whenever `c.tracking = 0`
and `0 < c.latency`, `unifiedBaseTarget` returns `0` identically so `unifiedSolution` tracks the
empirical causal delivery latency `st.excess r` rather than following `w.target`. -/
theorem unifiedBaseTarget_lowLatency_eq_zero [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) {c : Weights} (ht0 : c.tracking = 0) (hlpos : 0 < c.latency)
    (u adaptTime : ℝ) (ermWindow : ℕ) (tgtLat : ℝ) :
    unifiedBaseTarget (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base tgtLat
      = 0 := by
  unfold unifiedBaseTarget
  have hwT :
      (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.weights.tracking = 0 := by
    change (c.tracking : ℝ) = 0; simp [ht0]
  have hwL :
      (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.weights.latency ≠ 0 := by
    change (c.latency : ℝ) ≠ 0; exact_mod_cast hlpos.ne'
  rw [hwT, ite_eq_left rfl, ite_eq_right hwL]

/-- Explicit low-latency barrier for any target-following solution when `c.tracking = 0`. -/
def targetFollowingLowLatencyFloor (dep : Deployment H R) (c : Weights) (u : ℝ) : ℝ≥0∞ :=
  let latLo : ℝ := (1 / 20 : ℝ) * Real.exp (-(31 / 20 : ℝ))
  ENNReal.ofReal ((1 / 8 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
    * min ((c.latency : ℝ≥0∞) * ENNReal.ofReal latLo
            * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
          ((c.missed : ℝ≥0∞) / 7)

theorem targetFollowingLowLatencyFloor_pos (dep : Deployment H R) {c : Weights} {u : ℝ}
    (hl : 0 < c.latency) (hm : 0 < c.missed) (hu : u < 1) :
    0 < targetFollowingLowLatencyFloor dep c u := by
  unfold targetFollowingLowLatencyFloor
  have h1 : 0 < (1 / 8 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate := by
    have := dep.rate_pos; positivity
  have hlat : 0 < (1 / 20 : ℝ) * Real.exp (-(31 / 20 : ℝ)) := by positivity
  have h2 : 0 < (c.latency : ℝ≥0∞) * ENNReal.ofReal ((1 / 20 : ℝ) * Real.exp (-(31 / 20 : ℝ)))
      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate) :=
    ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.coe_pos.mpr hl).ne'
      (ENNReal.ofReal_pos.mpr hlat).ne').ne'
      (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) dep.rate_pos)).ne'
  have h3 : 0 < (c.missed : ℝ≥0∞) / 7 :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hm).ne' (by norm_num)
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1).ne' (lt_min h2 h3).ne'

/-- **Low-latency baseline barrier for target-following solutions:** any coded solution `τ` (even
target-aware!) whose played latency is always at least `w.target n` (ignoring `c.latency > 0` when
`c.tracking = 0`) must pay at least `targetFollowingLowLatencyFloor dep c u > 0` on `UnifiedWorld`.
In contrast, `unifiedBaseTarget_lowLatency_eq_zero` proves `unifiedSolution` sets its base target to
`0` whenever `c.tracking = 0 < c.latency`. -/
theorem targetFollowing_lowLatency_floor_ge [DecidableEq H] {Msg : Type} (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (hR : 0 < R)
    (τ : CodedSolution H R Msg)
    (hfollow : ∀ (p : UnifiedSpace H R) (r : Fin R) (n : ℕ) (l : ℝ),
      (unifiedWorld dep p).latency (τ.plays (unifiedWorld dep p) lookahead) r n = some l →
      (unifiedWorld dep p).target n ≤ l)
    (hm_acc : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T)
    (hstep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) :
    targetFollowingLowLatencyFloor dep c u
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  classical
  have hu_lt1 : u < 1 := by linarith
  set latLo : ℝ := (1 / 20 : ℝ) * Real.exp (-(31 / 20 : ℝ))
  set unitMin : ℝ≥0∞ := min
    ((c.latency : ℝ≥0∞) * ENNReal.ofReal latLo
      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
    ((c.missed : ℝ≥0∞) / 7)
  set coeffFull : ℝ := (1 / 4 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
  set coeffHalf : ℝ := (1 / 8 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
  have hcf_nn : 0 ≤ coeffFull := by
    have := dep.rate_pos; dsimp only [coeffFull]; positivity
  have hch_nn : 0 ≤ coeffHalf := by
    have := dep.rate_pos; dsimp only [coeffHalf]; positivity
  have hunit_ne_top : unitMin ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num)) (min_le_right _ _)
  set B : ℝ≥0∞ := ENNReal.ofReal coeffFull * unitMin
  have hB_ne_top : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hunit_ne_top
  have hhalf_ne_top : ENNReal.ofReal coeffHalf * unitMin ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hunit_ne_top
  -- Whenever `w.target m < latLo`, the active regime's Gaussian target base must lie in `Iio (-3)`.
  have hbad_imp : ∀ (p : UnifiedSpace H R) (m : ℕ),
      (unifiedWorld dep p).target m < latLo →
      p.1 (.targetRegimeParam 0
        (PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture m)))
        < (-3 : ℝ) := by
    intro p m hlt
    by_contra hge
    push Not at hge
    refine not_le_of_gt hlt ?_
    change latLo ≤ PathSample.targetLatencyAt (extractHyper p.1)
      ((unifiedWorld dep p).source.capture m)
    unfold PathSample.targetLatencyAt PathSample.logNorm
    set t := (unifiedWorld dep p).source.capture m
    rw [← Real.exp_add, show latLo = Real.exp (Real.log (1 / 20) - 31 / 20) by
      dsimp only [latLo]
      rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_neg, div_eq_mul_inv]; ring]
    refine Real.exp_le_exp.mpr ?_
    have hgp : -1 ≤ PathSample.targetGP (extractHyper p.1) t :=
      (abs_le.mp (abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ t)).1
    have hs0 := sigmoid_pos (extractHyper p.1 (.targetRegimeParam 1
      (PathSample.targetRegime (extractHyper p.1) t)))
    have hs1 := sigmoid_lt_one (extractHyper p.1 (.targetRegimeParam 1
      (PathSample.targetRegime (extractHyper p.1) t)))
    have hmul : -(1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * sigmoid (extractHyper p.1 (.targetRegimeParam 1
        (PathSample.targetRegime (extractHyper p.1) t)))
        * PathSample.targetGP (extractHyper p.1) t := by nlinarith
    have hge' : (-3 : ℝ) ≤ extractHyper p.1 (.targetRegimeParam 0
        (PathSample.targetRegime (extractHyper p.1) t)) := hge
    linarith
  -- Tail budget: `2 * exp κ * dep.rate * exp (-9 / 2) ≤ coeffHalf`.
  have htail_le : 2 * Real.exp maxClockLogRate * dep.rate * Real.exp (-(3 : ℝ) ^ 2 / 2)
      ≤ coeffHalf := by
    have he4 : (32 : ℝ) ≤ Real.exp 4 := by
      have h1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [h4]
      calc (32 : ℝ) ≤ (2.71 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    have hexp_ge : (32 : ℝ) ≤ Real.exp ((9 / 2 : ℝ) - 2 * maxClockLogRate) :=
      he4.trans (Real.exp_le_exp.mpr (by unfold maxClockLogRate; norm_num))
    have hprod : Real.exp (2 * maxClockLogRate) * Real.exp (-(3 : ℝ) ^ 2 / 2) ≤ 1 / 32 := by
      rw [← Real.exp_add, show 2 * maxClockLogRate + -(3 : ℝ) ^ 2 / 2
        = -((9 / 2 : ℝ) - 2 * maxClockLogRate) by ring, Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hmul : 16 * Real.exp (2 * maxClockLogRate) * Real.exp (-(3 : ℝ) ^ 2 / 2) ≤ 1 - u := by
      have h16 : 16 * (Real.exp (2 * maxClockLogRate) * Real.exp (-(3 : ℝ) ^ 2 / 2))
          ≤ 16 * (1 / 32) := by linarith
      linarith
    have he_eq : Real.exp maxClockLogRate * Real.exp maxClockLogRate
        = Real.exp (2 * maxClockLogRate) := by
      rw [← Real.exp_add]; congr 1; ring
    have hscale : (16 * Real.exp (2 * maxClockLogRate) * Real.exp (-(3 : ℝ) ^ 2 / 2))
          * ((1 / 8 : ℝ) * Real.exp (-maxClockLogRate) * dep.rate)
        ≤ (1 - u) * ((1 / 8 : ℝ) * Real.exp (-maxClockLogRate) * dep.rate) :=
      mul_le_mul_of_nonneg_right hmul
        (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) dep.rate_pos.le)
    have hlhs : (16 * Real.exp (2 * maxClockLogRate) * Real.exp (-(3 : ℝ) ^ 2 / 2))
          * ((1 / 8 : ℝ) * Real.exp (-maxClockLogRate) * dep.rate)
        = 2 * Real.exp maxClockLogRate * dep.rate * Real.exp (-(3 : ℝ) ^ 2 / 2) := by
      have h2 : Real.exp (2 * maxClockLogRate) * Real.exp (-maxClockLogRate)
          = Real.exp maxClockLogRate := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (2 * dep.rate * Real.exp (-(3 : ℝ) ^ 2 / 2)) * h2
    have hrhs : (1 - u) * ((1 / 8 : ℝ) * Real.exp (-maxClockLogRate) * dep.rate) = coeffHalf := by
      dsimp only [coeffHalf]; ring
    linarith
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT_tend : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hM₀_bound : ∀ M₀ : ℕ,
      unifiedMeasure (startGoodSet dep (M₀ : ℝ)) * (ENNReal.ofReal coeffHalf * unitMin)
        ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
    intro M₀
    let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
      min B ((unifiedWorld dep p).accruedCost
        (τ.plays (unifiedWorld dep p) lookahead) c (T n) / ENNReal.ofReal (T n))
    have hobs_bdd : ∀ n p, obs n p ≤ B := fun _ _ => min_le_left _ _
    have hobs_path : ∀ᵐ p ∂unifiedMeasure, ∀ n,
        obs n p ≤ (unifiedWorld dep p).accruedCost
          (τ.plays (unifiedWorld dep p) lookahead) c (T n) / ENNReal.ofReal (T n) :=
      ae_of_all _ fun _ _ => min_le_right _ _
    have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (P := unifiedMeasure)
      (world := unifiedWorld dep) (lookahead := lookahead) (c := c)
      hT_tend hB_ne_top hobs_bdd (fun _ _ => le_rfl) hobs_path
    have hevent : ∀ᶠ n : ℕ in atTop,
        unifiedMeasure (startGoodSet dep (M₀ : ℝ)) * (ENNReal.ofReal coeffHalf * unitMin)
          ≤ ∫⁻ p, obs n p ∂unifiedMeasure := by
      have hden1 : 0 < (1 - u) * Real.exp (-2 * maxClockLogRate) :=
        mul_pos (by linarith) (Real.exp_pos _)
      have hden2 : 0 < Real.exp maxClockLogRate * dep.rate :=
        mul_pos (Real.exp_pos _) dep.rate_pos
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge
        (max (16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate)))
             (2 / (Real.exp maxClockLogRate * dep.rate)))
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hT_ge1 : (1 : ℝ) ≤ T n := by dsimp only [T]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hT_pos : 0 < T n := lt_of_lt_of_le zero_lt_one hT_ge1
      have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hT_big : 16 * ((M₀ : ℝ) + 2 / dep.rate)
          ≤ (1 - u) * Real.exp (-2 * maxClockLogRate) * T n := by
        have h1 : 16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate))
            ≤ T n := by
          have := (le_max_left _ _).trans hN₀; dsimp only [T]; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hden1.le
        rwa [mul_div_cancel₀ _ hden1.ne'] at h2
      have hT_big2 : 2 ≤ Real.exp maxClockLogRate * dep.rate * T n := by
        have h1 : 2 / (Real.exp maxClockLogRate * dep.rate) ≤ T n := by
          have := (le_max_right _ _).trans hN₀; dsimp only [T]; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hden2.le
        rwa [mul_div_cancel₀ _ hden2.ne'] at h2
      set N := Nat.ceil (Real.exp maxClockLogRate * dep.rate * T n) + 1
      have hN_le : (N : ℝ) ≤ 2 * Real.exp maxClockLogRate * dep.rate * T n := by
        have hcl : (Nat.ceil (Real.exp maxClockLogRate * dep.rate * T n) : ℝ)
            < Real.exp maxClockLogRate * dep.rate * T n + 1 :=
          Nat.ceil_lt_add_one (by have := dep.rate_pos; positivity)
        dsimp only [N]; push_cast; linarith
      have hmp := measurePreserving_splitTargetEquiv (H := H) (R := R)
      have hmeas_obs : Measurable fun x : TargetBaseSpace H R × NonTargetSpace H R =>
          obs n (splitTargetEquiv.symm x) :=
        (measurable_const.min (((hm_acc (T n)).div_const _))).comp splitTargetEquiv.symm.measurable
      have hfub : ∫⁻ p, obs n p ∂unifiedMeasure
          = ∫⁻ rem, ∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem))
            ∂targetBaseMeasure ∂nonTargetMeasure := by
        have h1 := hmp.lintegral_comp (f := fun x => obs n (splitTargetEquiv.symm x)) hmeas_obs
        simp only [MeasurableEquiv.symm_apply_apply] at h1
        rw [h1, lintegral_prod_symm _ hmeas_obs.aemeasurable]
      have hstep_fib : ∀ᵐ rem ∂nonTargetMeasure, ∀ᵐ tb ∂targetBaseMeasure,
          τ.WithinStep (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))) lookahead u := by
        have hstep_prod : ∀ᵐ x ∂(targetBaseMeasure.prod nonTargetMeasure),
            τ.WithinStep (unifiedWorld dep (splitTargetEquiv.symm x)) lookahead u :=
          hmp.symm.quasiMeasurePreserving.ae hstep
        have hswap : ∀ᵐ y ∂(nonTargetMeasure.prod targetBaseMeasure),
            τ.WithinStep (unifiedWorld dep (splitTargetEquiv.symm (Prod.swap y))) lookahead u :=
          (Measure.measurePreserving_swap (μ := nonTargetMeasure)
            (ν := targetBaseMeasure)).quasiMeasurePreserving.ae hstep_prod
        exact Measure.ae_ae_of_ae_prod hswap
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
      have hsg_meas :
          nonTargetMeasure startGoodNT = unifiedMeasure (startGoodSet dep (M₀ : ℝ)) := by
        have hpre : splitTargetEquiv ⁻¹' (Set.univ ×ˢ startGoodNT) = startGoodSet dep (M₀ : ℝ) := by
          ext p; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
            startGoodNT, startGoodSet, Set.mem_ofPred_eq]; rfl
        rw [← hpre, hmp.measure_preimage (MeasurableSet.univ.prod hsg_m).nullMeasurableSet,
          Measure.prod_prod, measure_univ, one_mul]
      have hfiber : ∀ᵐ rem ∂nonTargetMeasure, rem ∈ startGoodNT →
          ENNReal.ofReal coeffHalf * unitMin
            ≤ ∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem)) ∂targetBaseMeasure := by
        filter_upwards [hstep_fib] with rem htb_step hrem_sg
        set p0 : UnifiedSpace H R := splitTargetEquiv.symm (zeroTargetBase, rem)
        set w0 := unifiedWorld dep p0
        let reg0 : ℕ → ℤ := fun m =>
          PathSample.targetRegime (extractHyper p0.1) (w0.source.capture m)
        let badInd : ℕ → TargetBaseSpace H R → ℝ≥0∞ := fun m tb =>
          if tb ⟨.targetRegimeParam 0 (reg0 m), trivial⟩ < (-3 : ℝ) then 1 else 0
        let badSum : TargetBaseSpace H R → ℝ≥0∞ := fun tb =>
          ∑ m ∈ Finset.range N, badInd m tb
        have hbadInd_m : ∀ m, Measurable (badInd m) := fun m => by
          dsimp only [badInd]
          exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const)
            measurable_const measurable_const
        have hbadSum_m : Measurable badSum := Finset.measurable_sum _ fun m _ => hbadInd_m m
        have hbadSum_int : ∫⁻ tb, badSum tb ∂targetBaseMeasure
            ≤ (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(3 : ℝ) ^ 2 / 2)) := by
          dsimp only [badSum]
          rw [lintegral_finsetSum _ fun m _ => hbadInd_m m]
          calc ∑ m ∈ Finset.range N, ∫⁻ tb, badInd m tb ∂targetBaseMeasure
              ≤ ∑ _m ∈ Finset.range N, ENNReal.ofReal (Real.exp (-(3 : ℝ) ^ 2 / 2)) := by
                refine Finset.sum_le_sum fun m _ => ?_
                let cm : {c : HyperCoord H R // isTargetBaseCoord c} :=
                  ⟨.targetRegimeParam 0 (reg0 m), trivial⟩
                have hmp_m : MeasurePreserving (fun tb : TargetBaseSpace H R => tb cm)
                    targetBaseMeasure (gaussianReal 0 1) :=
                  measurePreserving_eval_infinitePi
                    (fun c : {c : HyperCoord H R // isTargetBaseCoord c} => hyperCoordLaw c.1) cm
                have hind_eq : ∀ tb : TargetBaseSpace H R,
                    badInd m tb = (Set.Iio (-3 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) (tb cm) :=
                  fun tb => by simp [badInd, cm, Set.indicator]
                simp_rw [hind_eq]
                rw [hmp_m.lintegral_comp (measurable_const.indicator measurableSet_Iio),
                  lintegral_indicator_const measurableSet_Iio, one_mul]
                refine (gaussianReal_Iio_neg_le_exp (z := 3) (by norm_num)).trans_eq ?_
                congr 2; ring
            _ = (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(3 : ℝ) ^ 2 / 2)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        -- Pointwise on `tb` (`WithinStep u`): `B ≤ obs n (tb, rem) + unitMin * (badSum tb / T n)`.
        have hpt_ae : ∀ᵐ tb ∂targetBaseMeasure,
            B ≤ obs n (splitTargetEquiv.symm (tb, rem))
              + unitMin * (badSum tb / ENNReal.ofReal (T n)) := by
          filter_upwards [htb_step] with tb hst_tb
          set p := splitTargetEquiv.symm (tb, rem)
          set w := unifiedWorld dep p
          set plays := τ.plays w lookahead
          have hsim : SameExceptTarget w w0 :=
            unifiedWorld_sameExceptTarget dep tb zeroTargetBase rem
          have hreg_eq : ∀ m, PathSample.targetRegime (extractHyper p.1) (w.source.capture m)
              = reg0 m := fun m => by
            dsimp only [reg0]
            rw [hsim.source]
            unfold PathSample.targetRegime PathSample.targetSwRate
            have hnot : ∀ c : HyperCoord H R, ¬ isTargetBaseCoord c →
                extractHyper p.1 c = extractHyper p0.1 c := fun c hc => by
              unfold extractHyper
              change extractHyperCoord c
                    (if h : isTargetBaseCoord c then tb ⟨c, h⟩ else rem.1 ⟨c, h⟩)
                = extractHyperCoord c
                    (if h : isTargetBaseCoord c then zeroTargetBase ⟨c, h⟩ else rem.1 ⟨c, h⟩)
              rw [dite_eq_right hc, dite_eq_right hc]
            rw [hnot .swTargetCells (by simp [isTargetBaseCoord]),
              hnot .swTargetRateG (by simp [isTargetBaseCoord])]
          have hp_sg : p ∈ startGoodSet dep (M₀ : ℝ) := hrem_sg
          -- Bad frames subset bounded by `badSum tb`.
          let BadSet : Finset ℕ := (Finset.range N).filter fun m =>
            w.source.capture m < T n ∧ w.target m < latLo
          have hBad_le : (BadSet.card : ℝ≥0∞) ≤ badSum tb := by
            dsimp only [badSum, BadSet]
            rw [← Finset.sum_boole]
            refine Finset.sum_le_sum fun m _ => ?_
            dsimp only [badInd]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso
              have hlt := hbad_imp p m h1.2
              rw [hreg_eq m] at hlt
              exact h2 hlt
            · exact zero_le
            · exact le_rfl
          -- For every speaker `r`, `T n * coeffFull ≤ CovHi r + 7 * M r + BadSet`.
          have hper_spk : ∀ r : Fin R,
              ENNReal.ofReal (T n) * (ENNReal.ofReal coeffFull * unitMin)
                ≤ (c.latency : ℝ≥0∞) * ∑' m, (if w.source.capture m < T n then
                      w.latencyAt plays r m
                        * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
                  + (c.missed : ℝ≥0∞) * ∑' k, (if (w.speaker r).out k < T n then
                      (missedAt (plays r) k : ℝ≥0∞) else 0)
                  + unitMin * badSum tb := fun r => by
            set Cov := (Finset.range N).filter fun m =>
              w.source.capture m < T n ∧ (w.latency plays r m).isSome
            set CovHi := Cov.filter fun m => latLo ≤ w.target m
            set CovLo := Cov.filter fun m => ¬ (latLo ≤ w.target m)
            set K := speakerSampleCount dep p r (T n)
            set M := ∑ k ∈ Finset.range K, missedAt (plays r) k
            have hcov_bd := unifiedWorld_covered_add_missed_ge dep lookahead τ hu0 hu_lt1 p hst_tb
              r (Nat.cast_nonneg M₀) hp_sg hT_pos hT_big
            have hsplit_card : Cov.card ≤ CovHi.card + BadSet.card := by
              have hcov_sub : Cov ⊆ CovHi ∪ CovLo := fun m hm => by
                by_cases h : latLo ≤ w.target m
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h⟩)
              have hsub : CovLo ⊆ BadSet := fun m hm => by
                have hm1 := Finset.mem_filter.mp hm
                have hm2 := Finset.mem_filter.mp hm1.1
                exact Finset.mem_filter.mpr ⟨hm2.1, hm2.2.1, lt_of_not_ge hm1.2⟩
              exact (Finset.card_le_card hcov_sub).trans
                ((Finset.card_union_le _ _).trans
                  (Nat.add_le_add_left (Finset.card_le_card hsub) _))
            have hcov_enn : ENNReal.ofReal (T n) * ENNReal.ofReal coeffFull
                ≤ (CovHi.card : ℝ≥0∞) + 7 * (M : ℝ≥0∞) + badSum tb := by
              have h1 : ENNReal.ofReal (T n) * ENNReal.ofReal coeffFull
                  = ENNReal.ofReal (coeffFull * T n) := by
                rw [← ENNReal.ofReal_mul hT_pos.le]; congr 1; ring
              rw [h1]
              have hr : coeffFull * T n ≤ (CovHi.card : ℝ) + 7 * (M : ℝ) + (BadSet.card : ℝ) := by
                have hsc : (Cov.card : ℝ) ≤ (CovHi.card : ℝ) + (BadSet.card : ℝ) := by
                  exact_mod_cast hsplit_card
                dsimp only [coeffFull] at *
                linarith
              calc ENNReal.ofReal (coeffFull * T n)
                  ≤ ENNReal.ofReal ((CovHi.card : ℝ) + 7 * (M : ℝ) + (BadSet.card : ℝ)) :=
                    ENNReal.ofReal_le_ofReal hr
                _ = (CovHi.card : ℝ≥0∞) + 7 * (M : ℝ≥0∞) + (BadSet.card : ℝ≥0∞) := by
                    rw [ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg _),
                      ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity),
                      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
                      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
                _ ≤ (CovHi.card : ℝ≥0∞) + 7 * (M : ℝ≥0∞) + badSum tb :=
                    add_le_add le_rfl hBad_le
            have hlat_sum : (CovHi.card : ℝ≥0∞) * unitMin
                ≤ (c.latency : ℝ≥0∞) * ∑' m, (if w.source.capture m < T n then
                    w.latencyAt plays r m
                      * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0) := by
              calc (CovHi.card : ℝ≥0∞) * unitMin
                  ≤ (CovHi.card : ℝ≥0∞) * ((c.latency : ℝ≥0∞) * ENNReal.ofReal latLo
                      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)) :=
                    mul_le_mul_right (min_le_left _ _) _
                _ = (c.latency : ℝ≥0∞) * ∑ _m ∈ CovHi, (ENNReal.ofReal latLo
                      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ (c.latency : ℝ≥0∞) * ∑ m ∈ CovHi, (if w.source.capture m < T n then
                      w.latencyAt plays r m
                        * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m)
                      else 0) := by
                    refine mul_le_mul_right (Finset.sum_le_sum fun m hm => ?_) _
                    have hm1 := Finset.mem_filter.mp hm
                    have hm2 := Finset.mem_filter.mp hm1.1
                    rw [ite_eq_left hm2.2.1]
                    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hm2.2.2
                    have hlat_ge : ENNReal.ofReal latLo ≤ w.latencyAt plays r m := by
                      unfold World.latencyAt; rw [hl]
                      exact ENNReal.ofReal_le_ofReal (hm1.2.trans (hfollow p r m l hl))
                    have hdur_ge := (captureAt_succ_sub_bounds (extractHyper p.1) (extractDyn p.2)
                      (extractRegular _ _) dep m).1
                    exact mul_le_mul' hlat_ge (ENNReal.ofReal_le_ofReal hdur_ge)
                _ ≤ _ := mul_le_mul_right (sum_le_tsum _) _
            have hmis_sum : (7 * (M : ℝ≥0∞)) * unitMin
                ≤ (c.missed : ℝ≥0∞) * ∑' k, (if (w.speaker r).out k < T n then
                    (missedAt (plays r) k : ℝ≥0∞) else 0) := by
              calc (7 * (M : ℝ≥0∞)) * unitMin
                  ≤ (7 * (M : ℝ≥0∞)) * ((c.missed : ℝ≥0∞) / 7) :=
                    mul_le_mul_right (min_le_right _ _) _
                _ = (c.missed : ℝ≥0∞) * (M : ℝ≥0∞) := by
                    rw [mul_comm (7 : ℝ≥0∞) (M : ℝ≥0∞), mul_assoc,
                      ENNReal.mul_div_cancel (by norm_num) (by norm_num), mul_comm]
                _ ≤ _ := by
                    refine mul_le_mul_right ?_ _
                    dsimp only [M]; rw [Nat.cast_sum]
                    refine (Finset.sum_le_sum fun k hk => ?_).trans (sum_le_tsum _)
                    have hout_lt : (w.speaker r).out k < T n :=
                      not_le.mp (Nat.find_min (exists_out_ge dep p r (T n))
                        (Finset.mem_range.mp hk))
                    rw [ite_eq_left hout_lt]
            calc ENNReal.ofReal (T n) * (ENNReal.ofReal coeffFull * unitMin)
                = (ENNReal.ofReal (T n) * ENNReal.ofReal coeffFull) * unitMin := by ring
              _ ≤ ((CovHi.card : ℝ≥0∞) + 7 * (M : ℝ≥0∞) + badSum tb) * unitMin :=
                  mul_le_mul_left hcov_enn _
              _ = (CovHi.card : ℝ≥0∞) * unitMin + (7 * (M : ℝ≥0∞)) * unitMin
                    + unitMin * badSum tb := by ring
              _ ≤ _ := add_le_add (add_le_add hlat_sum hmis_sum) le_rfl
          -- Average `hper_spk` over `r : Fin R` and divide by `T n`.
          have htsum_sum : ∀ (s : Finset (Fin R)) (f : Fin R → ℕ → ℝ≥0∞),
              ∑' m, ∑ r ∈ s, f r m = ∑ r ∈ s, ∑' m, f r m := by
            intro s f; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [tsum_add, ih]
          have hlat_tot : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.latency : ℝ≥0∞)
                * ∑' m, (if w.source.capture m < T n then
                    w.latencyAt plays r m
                      * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
              = (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) (T n) := by
            unfold World.accruedFrames World.latencyCost
            rw [← ENNReal.tsum_mul_left]
            have hinner : ∀ m, (c.latency : ℝ≥0∞) * (if w.source.capture m < T n then
                  ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.latencyAt plays r m)
                    * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
                = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.latency : ℝ≥0∞) * (if w.source.capture m < T n then
                    w.latencyAt plays r m
                      * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0) := by
              intro m; split_ifs
              · rw [mul_assoc ((R : ℝ≥0∞)⁻¹), mul_left_comm (c.latency : ℝ≥0∞),
                  Finset.sum_mul, Finset.mul_sum]
              · simp
            simp_rw [hinner, ENNReal.tsum_mul_left]
            congr 1; rw [htsum_sum]
            exact Finset.sum_congr rfl fun r _ => ENNReal.tsum_mul_left.symm
          have hmis_tot : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞)
                * ∑' k, (if (w.speaker r).out k < T n then (missedAt (plays r) k : ℝ≥0∞) else 0)
              = (c.missed : ℝ≥0∞) * w.accruedOutputs
                  (fun r k => (missedAt (plays r) k : ℝ≥0∞)) (T n) := by
            unfold World.accruedOutputs
            rw [← Finset.mul_sum, mul_left_comm]
          have hcost_ge : ENNReal.ofReal (T n) * B
              ≤ w.accruedCost plays c (T n) + unitMin * badSum tb := by
            have havg : ∀ x : ℝ≥0∞, (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, x = x := fun x => by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top R),
                one_mul]
            have hacc_ge : (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) (T n)
                  + (c.missed : ℝ≥0∞) * w.accruedOutputs
                      (fun r k => (missedAt (plays r) k : ℝ≥0∞)) (T n)
                ≤ w.accruedCost plays c (T n) := by
              unfold World.accruedCost
              have h1 : (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) (T n)
                  ≤ (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) (T n)
                    + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) (T n)
                    + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) (T n) :=
                le_trans le_add_self (le_add_right le_rfl)
              have h2 : (c.missed : ℝ≥0∞) * w.accruedOutputs
                      (fun r k => (missedAt (plays r) k : ℝ≥0∞)) (T n)
                  ≤ (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) (T n)
                    + (c.missed : ℝ≥0∞) * w.accruedOutputs
                        (fun r k => (missedAt (plays r) k : ℝ≥0∞)) (T n)
                    + (c.discontinuities : ℝ≥0∞) * w.accruedOutputs
                        (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) (T n) :=
                le_trans le_add_self (le_add_right le_rfl)
              simpa [add_assoc] using add_le_add h1 h2
            calc ENNReal.ofReal (T n) * B
                = (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, (ENNReal.ofReal (T n) * B) := (havg _).symm
              _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                    ((c.latency : ℝ≥0∞) * ∑' m, (if w.source.capture m < T n then
                        w.latencyAt plays r m
                          * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
                    + (c.missed : ℝ≥0∞) * ∑' k, (if (w.speaker r).out k < T n then
                        (missedAt (plays r) k : ℝ≥0∞) else 0)
                    + unitMin * badSum tb) :=
                  mul_le_mul_right (Finset.sum_le_sum fun r _ => hper_spk r) _
              _ = (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) (T n)
                    + (c.missed : ℝ≥0∞) * w.accruedOutputs
                        (fun r k => (missedAt (plays r) k : ℝ≥0∞)) (T n)
                    + unitMin * badSum tb := by
                  simp only [Finset.sum_add_distrib, mul_add]
                  rw [hlat_tot, hmis_tot, havg]
              _ ≤ w.accruedCost plays c (T n) + unitMin * badSum tb := add_le_add hacc_ge le_rfl
          have hdiv_ge : B ≤ w.accruedCost plays c (T n) / ENNReal.ofReal (T n)
              + unitMin * (badSum tb / ENNReal.ofReal (T n)) := by
            rw [← mul_div_assoc, ← ENNReal.add_div,
              ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hT_pos).ne')
                (Or.inl ENNReal.ofReal_ne_top), mul_comm]
            exact hcost_ge
          dsimp only [obs]
          rcases le_total B (w.accruedCost plays c (T n) / ENNReal.ofReal (T n)) with hle | hle
          · rw [min_eq_left hle]; exact le_self_add
          · rw [min_eq_right hle]; exact hdiv_ge
        -- Integrate `hpt_ae` over `tb` and subtract the `≤ coeffHalf * unitMin` tail.
        have hbad_div_le : unitMin * ∫⁻ tb, badSum tb / ENNReal.ofReal (T n) ∂targetBaseMeasure
            ≤ ENNReal.ofReal coeffHalf * unitMin := by
          simp_rw [div_eq_mul_inv]
          rw [lintegral_mul_const _ hbadSum_m, ← div_eq_mul_inv, mul_comm unitMin]
          refine mul_le_mul_left ?_ unitMin
          calc (∫⁻ tb, badSum tb ∂targetBaseMeasure) / ENNReal.ofReal (T n)
              ≤ ((N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(3 : ℝ) ^ 2 / 2)))
                  / ENNReal.ofReal (T n) :=
                ENNReal.div_le_div_right hbadSum_int _
            _ = ENNReal.ofReal (((N : ℝ) / T n) * Real.exp (-(3 : ℝ) ^ 2 / 2)) := by
                rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
                  ← ENNReal.ofReal_div_of_pos hT_pos]
                congr 1; ring
            _ ≤ ENNReal.ofReal (2 * Real.exp maxClockLogRate * dep.rate
                  * Real.exp (-(3 : ℝ) ^ 2 / 2)) := by
                refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
                exact (div_le_iff₀ hT_pos).mpr hN_le
            _ ≤ ENNReal.ofReal coeffHalf := ENNReal.ofReal_le_ofReal htail_le
        have hsum_int : B ≤ (∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem)) ∂targetBaseMeasure)
            + ENNReal.ofReal coeffHalf * unitMin := by
          calc B = ∫⁻ _tb, B ∂targetBaseMeasure := by rw [lintegral_const, measure_univ, mul_one]
            _ ≤ ∫⁻ tb, (obs n (splitTargetEquiv.symm (tb, rem))
                  + unitMin * (badSum tb / ENNReal.ofReal (T n))) ∂targetBaseMeasure :=
                lintegral_mono_ae hpt_ae
            _ = (∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem)) ∂targetBaseMeasure)
                  + unitMin * ∫⁻ tb, badSum tb / ENNReal.ofReal (T n) ∂targetBaseMeasure := by
                rw [lintegral_add_right _ ((hbadSum_m.div_const _).const_mul _),
                  lintegral_const_mul' _ _ hunit_ne_top]
            _ ≤ _ := add_le_add le_rfl hbad_div_le
        have hB_eq :
            B = ENNReal.ofReal coeffHalf * unitMin + ENNReal.ofReal coeffHalf * unitMin := by
          dsimp only [B]
          rw [← add_mul, ← ENNReal.ofReal_add hch_nn hch_nn]
          congr 2; dsimp only [coeffFull, coeffHalf]; ring
        rw [hB_eq] at hsum_int
        exact ENNReal.le_of_add_le_add_right hhalf_ne_top hsum_int
      rw [hfub, ← hsg_meas]
      calc nonTargetMeasure startGoodNT * (ENNReal.ofReal coeffHalf * unitMin)
          = ∫⁻ _rem in startGoodNT, (ENNReal.ofReal coeffHalf * unitMin) ∂nonTargetMeasure := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ rem in startGoodNT,
              ∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem))
                ∂targetBaseMeasure ∂nonTargetMeasure := by
            refine setLIntegral_mono_ae' hsg_m ?_
            filter_upwards [hfiber] with rem hr hmem using hr hmem
        _ ≤ _ := setLIntegral_le_lintegral _ _
    exact (le_liminf_of_le (by isBoundedDefault) hevent).trans
      ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hrf)
  have hstart_lim :
      Tendsto (fun M₀ : ℕ => unifiedMeasure (startGoodSet dep (M₀ : ℝ))) atTop (𝓝 1) := by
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
    have hlim := MeasureTheory.tendsto_measure_iUnion_atTop (μ := unifiedMeasure) hmono
    rwa [hunion, measure_univ] at hlim
  have hlim := ENNReal.Tendsto.mul_const hstart_lim
    (b := ENNReal.ofReal coeffHalf * unitMin) (Or.inr hhalf_ne_top)
  rw [one_mul] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hM₀_bound)

end WeightAwareLevel

/-! ## Section 3: Realistic `O(1σ–2.5σ)` Positive-Mass Baseline Barriers -/

section RealisticBaselineBarriers

/-- **Realistic `O(1σ–2σ)` `TargetBlind` (`FixedDelay`) numeric barrier:**
on `realisticLocalBox` (`H = Unit, R = 1`, all coordinates in `[-2, 1]`, median `0σ` switching
`[-1, 1]`), EVERY `TargetBlind` solution `τ` pays at least `(40 / 10^7) * c.tracking`. -/
theorem realisticLocal_targetBlind_floor_numeric {Msg : Type} (dep : Deployment Unit 1)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 1000)
    (hcap : (c.tracking : ℝ) * (2 / 10 ^ 5 : ℝ) / dep.rate ≤ (c.missed : ℝ) / 7)
    (τ : CodedSolution Unit 1 Msg) (htb : TargetBlind τ)
    (hm_acc : ∀ T : Time, Measurable fun p : UnifiedSpace Unit 1 =>
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T)
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice realisticLocalBox),
      τ.WithinStep (unifiedWorld dep p) lookahead u) :
    0 < hyperMeasure (staticHyperSlice realisticLocalBox)
      ∧ ENNReal.ofReal ((40 / 10 ^ 7 : ℝ) * (c.tracking : ℝ))
          ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice realisticLocalBox))
              (unifiedWorld dep) lookahead c := by
  have hpos : 0 < hyperMeasure (staticHyperSlice realisticLocalBox) := by
    rw [hyperMeasure_staticHyperSlice measurableSet_realisticLocalBox]
    exact staticHyperMeasure_realisticLocalBox_pos
  have hu1 : u < 1 := by linarith
  have hmono_u : unifiedTargetBlindFloor dep c (1 / 1000) ≤ unifiedTargetBlindFloor dep c u := by
    unfold unifiedTargetBlindFloor
    rw [ite_eq_left ⟨Nat.one_pos, by norm_num⟩, ite_eq_left ⟨Nat.one_pos, hu1⟩]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h1 : 0 ≤ (1 / 4 : ℝ) * Real.exp (-maxClockLogRate) * dep.rate := by
      have := dep.rate_pos; positivity
    have h2 := mul_le_mul_of_nonneg_right (show (1 - 1 / 1000 : ℝ) ≤ 1 - u by linarith) h1
    linarith
  refine ⟨hpos,
    ((unifiedTargetBlindFloor_ge_numeric dep c Nat.one_pos hcap).trans hmono_u).trans ?_⟩
  exact slice_targetBlind_leastExpectedCost_ge dep τ lookahead c hu0 hu1 htb
    targetBaseIndependent_realisticLocalBox hpos hm_acc hstep

open scoped Classical in
/-- Coordinate set of `realisticHybridStarBox` (`realisticHybridCoords` + median-to-`+1σ`
`hostOffsetScaleG ∈ [0, 1]`). -/
def realisticHybridStarCoords : Finset (StaticHyperCoord (Fin 3) 2) :=
  realisticHybridCoords ∪
    { ⟨.hostOffsetScaleG 0, rfl⟩, ⟨.hostOffsetScaleG 1, rfl⟩, ⟨.hostOffsetScaleG 2, rfl⟩ }

/-- **Realistic `≤ 2.5σ` hybrid WAN/Wi-Fi + wired-LAN peer box (`H = Fin 3, R = 2`):**
every coordinate lies in `[-5/2, 5/2]` (switching rates in median `[-1, 1]`, `hostOffsetScaleG`
in `[0, 1]`), giving `baseRtt 0 1, 0 2 ≥ 28 ms`, `splitSpread 0 1, 0 2 ≥ 3 / 4`,
`baseRtt 1 2 ≤ 0.1 ms`, and `hostOffsetScale ≥ 1000`. -/
def realisticHybridStarBox : Set (StaticHyperSpace (Fin 3) 2) :=
  let z01 := pairOf (0 : Fin 3) 1 (by decide)
  let z02 := pairOf (0 : Fin 3) 2 (by decide)
  let lo : StaticHyperCoord (Fin 3) 2 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => 0
    | .xiHostNet h => if h = 0 then 2 else -(5 / 2)
    | .xiHostOs _ => -2
    | .xiPairRoute z => if z = z01 ∨ z = z02 then 2 else -(5 / 2)
    | .pairBaseRttG z => if z = z01 ∨ z = z02 then 2 else -(5 / 2)
    | .pairSplitSpreadG _ => 1
    | .devQuantStepG _ => -2
    | .swHostRateG _ => -1
    | .swLinkRateG _ _ => -1
    | .hostOffsetScaleG _ => 0
    | _ => 0
  let hi : StaticHyperCoord (Fin 3) 2 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => 1 / 2
    | .xiHostNet h => if h = 0 then 5 / 2 else -2
    | .xiHostOs _ => -1
    | .xiPairRoute z => if z = z01 ∨ z = z02 then 5 / 2 else -2
    | .pairBaseRttG z => if z = z01 ∨ z = z02 then 5 / 2 else -2
    | .pairSplitSpreadG _ => 2
    | .devQuantStepG _ => -1
    | .swHostRateG _ => 1
    | .swLinkRateG _ _ => 1
    | .hostOffsetScaleG _ => 1
    | _ => 1
  staticHyperBox realisticHybridStarCoords lo hi

theorem measurableSet_realisticHybridStarBox : MeasurableSet realisticHybridStarBox :=
  measurableSet_staticHyperBox _ _ _

theorem staticHyperMeasure_realisticHybridStarBox_pos :
    0 < staticHyperMeasure realisticHybridStarBox := by
  classical
  unfold realisticHybridStarBox
  refine staticHyperMeasure_staticHyperBox_pos _ _ _ fun c _ => ?_
  rcases c with ⟨c, _⟩
  cases c with
  | xiHostNet h => fin_cases h <;> dsimp only <;> norm_num
  | xiPairRoute z => dsimp only; split_ifs <;> norm_num
  | pairBaseRttG z => dsimp only; split_ifs <;> norm_num
  | _ => dsimp only; norm_num

/-- Closed-form `Star` lower bound on `realisticHybridStarBox` using the `36 / ν²` Hellinger–Fisher
bound and `starSplitCutoffMean = 1` (`> 5,800×` tighter than `hybridPeerStarFloorLB`). -/
def realisticHybridStarFloorLB (rate : ℝ) (c : Weights) (uMax : ℝ) : ℝ :=
  if (c.missed : ℝ) = 0 then 0
  else
    ((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax) * Real.exp (-4 * maxClockLogRate)
      / (16 * max (8 * (163267 : ℝ))
        (6 * ((c.sync : ℝ) + (c.tracking : ℝ))
          / ((c.missed : ℝ) * (rate * Real.exp (-maxClockLogRate)))))

theorem realisticHybridStarFloorLB_pos {rate : ℝ} {c : Weights} {uMax : ℝ}
    (_hr : 0 < rate) (hm : 0 < (c.missed : ℝ))
    (hs : 0 < (c.sync : ℝ) + (c.tracking : ℝ)) (hu : uMax < 1) :
    0 < realisticHybridStarFloorLB rate c uMax := by
  unfold realisticHybridStarFloorLB
  rw [ite_eq_right hm.ne']
  have h1 : (0 : ℝ) < 8 * 163267 := by norm_num
  have hden : 0 < 16 * max (8 * (163267 : ℝ))
      (6 * ((c.sync : ℝ) + (c.tracking : ℝ))
        / ((c.missed : ℝ) * (rate * Real.exp (-maxClockLogRate)))) :=
    mul_pos (by norm_num) (lt_of_lt_of_le h1 (le_max_left _ _))
  have hnum : 0 < ((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
      * Real.exp (-4 * maxClockLogRate) := by
    have : 0 < 1 - uMax := sub_pos.mpr hu; positivity
  exact div_pos hnum hden

private theorem realisticHybridStarBox_subset_hybrid :
    realisticHybridStarBox ⊆ realisticHybridBox := by
  classical
  intro θ_s hθ coord hc
  have hm := hθ coord (Finset.mem_union_left _ hc)
  rcases coord with ⟨c, hst⟩
  cases c with
  | hostOffsetScaleG h =>
      exfalso; simp [realisticHybridCoords, Subtype.ext_iff] at hc
  | _ => exact hm

private theorem realisticHybridStarBox_hostOffsetScale_ge {θ_s : StaticHyperSpace (Fin 3) 2}
    (hθ : θ_s ∈ realisticHybridStarBox) (h : Fin 3) :
    (1000 : ℝ) ≤ PathSample.hostOffsetScale (staticToHyper (extractStaticHyper θ_s)) h := by
  classical
  have hge0 : (0 : ℝ) ≤ (θ_s ⟨.hostOffsetScaleG h, rfl⟩ : ℝ) := by
    have hm : (⟨.hostOffsetScaleG h, rfl⟩ : StaticHyperCoord (Fin 3) 2)
        ∈ realisticHybridStarCoords := by
      fin_cases h <;> simp [realisticHybridStarCoords]
    exact (hθ ⟨.hostOffsetScaleG h, rfl⟩ hm).1
  have hval : staticToHyper (extractStaticHyper θ_s) (.hostOffsetScaleG h)
      = θ_s ⟨.hostOffsetScaleG h, rfl⟩ := by
    simp [staticToHyper, assembleHyper, mergePi, extractStaticHyper, extractHyperCoord, isDynHyper]
  unfold PathSample.hostOffsetScale PathSample.logNorm
  rw [hval]
  calc (1000 : ℝ) = Real.exp (Real.log 1000) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp (Real.log 1000 + (1 / 2) * θ_s ⟨.hostOffsetScaleG h, rfl⟩) :=
        Real.exp_le_exp.mpr (by linarith)

private theorem realisticHybridStarBox_rtt_spread {θ_s : StaticHyperSpace (Fin 3) 2}
    (hθ : θ_s ∈ realisticHybridStarBox) :
    let θ := staticToHyper (extractStaticHyper θ_s)
    (28 / 1000 : ℝ) ≤ PathSample.baseRtt θ 0 1
      ∧ (28 / 1000 : ℝ) ≤ PathSample.baseRtt θ 0 2
      ∧ (3 / 4 : ℝ) ≤ PathSample.splitSpread θ 0 1
      ∧ (3 / 4 : ℝ) ≤ PathSample.splitSpread θ 0 2 := by
  classical
  have hq_ne : ∃ _q : DynHyperSpace (Fin 3) 2 × DynSpace (Fin 3) 2, True := by
    by_contra h
    have hemp : (Set.univ : Set (DynHyperSpace (Fin 3) 2 × DynSpace (Fin 3) 2)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x _ => h ⟨x, trivial⟩
    have h1 : ((dynHyperMeasure (H := Fin 3) (R := 2)).prod
        (dynMeasure (H := Fin 3) (R := 2))) Set.univ = 1 := measure_univ
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨q0, _⟩ := hq_ne
  set θ := staticToHyper (extractStaticHyper θ_s)
  have hstatic_eq : ∀ c : HyperCoord (Fin 3) 2, ¬ isDynHyper c →
      θ c = extractHyper (assembleRaw θ_s q0).1 c := fun c hc => by
    simp only [θ, staticToHyper, assembleHyper, extractStaticHyper, extractHyper,
      extractHyperCoord, assembleRaw, mergePi]
    rw [dite_eq_right hc, dite_eq_right hc]
  obtain ⟨hr01', hr02', hs01', hs02', -, -, -, -⟩ :=
    realisticHybridBox_envelopes (realisticHybridStarBox_subset_hybrid hθ) q0
  have hxiNet_eq : ∀ h, PathSample.xiNet θ h
      = PathSample.xiNet (extractHyper (assembleRaw θ_s q0).1) h := fun h => by
    unfold PathSample.xiNet
    rw [hstatic_eq .xiGlobalNet (by simp [isDynHyper]),
      hstatic_eq (.xiHostNet h) (by simp [isDynHyper])]
  have hbaseRtt_eq : ∀ i j, PathSample.baseRtt θ i j
      = PathSample.baseRtt (extractHyper (assembleRaw θ_s q0).1) i j := fun i j => by
    unfold PathSample.baseRtt PathSample.xiPairNet
    split_ifs with h
    · rfl
    · dsimp only
      rw [hxiNet_eq, hxiNet_eq,
        hstatic_eq (.xiPairRoute _) (by simp [isDynHyper]),
        hstatic_eq (.pairBaseRttG _) (by simp [isDynHyper])]
  have hsplit_eq : ∀ i j, PathSample.splitSpread θ i j
      = PathSample.splitSpread (extractHyper (assembleRaw θ_s q0).1) i j := fun i j => by
    unfold PathSample.splitSpread PathSample.xiPairNet
    split_ifs with h
    · rfl
    · dsimp only
      rw [hxiNet_eq, hxiNet_eq,
        hstatic_eq (.xiPairRoute _) (by simp [isDynHyper]),
        hstatic_eq (.pairSplitSpreadG _) (by simp [isDynHyper])]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbaseRtt_eq]; exact hr01'
  · rw [hbaseRtt_eq]; exact hr02'
  · rw [hsplit_eq]; exact hs01'
  · rw [hsplit_eq]; exact hs02'

/-- **Realistic `≤ 2.5σ` `Star` lower bound (`realisticHybrid_star_floor_numeric`):**
on `realisticHybridStarBox` (`H = Fin 3, R = 2`, ALL coordinates in `[-5/2, 5/2]`, `0σ` switching
`[-1, 1]`), EVERY path-measurable `WithinStep uMax` `Star` coded solution `τ` pays at least
`ENNReal.ofReal (realisticHybridStarFloorLB dep.rate c uMax)`. -/
theorem realisticHybrid_star_floor_numeric {Msg : Type} (dep : Deployment (Fin 3) 2)
    (hsend : dep.sender = 0) (hh0 : dep.host 0 = 1) (hh1 : dep.host 1 = 2)
    (lookahead : ℕ+) (c : Weights) {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (τ : CodedSolution (Fin 3) 2 Msg) (hstar : τ.IsStar dep.sender)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace (Fin 3) 2 → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths (Fin 3) 2) (ω : DynPaths (Fin 3) 2) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice realisticHybridStarBox),
      τ.WithinStep (unifiedWorld dep p) lookahead uMax) :
    0 < hyperMeasure (staticHyperSlice realisticHybridStarBox)
      ∧ ENNReal.ofReal (realisticHybridStarFloorLB dep.rate c uMax)
          ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice realisticHybridStarBox))
              (unifiedWorld dep) lookahead c := by
  classical
  have hpos_star : 0 < hyperMeasure (staticHyperSlice realisticHybridStarBox) := by
    rw [hyperMeasure_staticHyperSlice measurableSet_realisticHybridStarBox]
    exact staticHyperMeasure_realisticHybridStarBox_pos
  refine ⟨hpos_star, ?_⟩
  refine staticSlice_star_leastExpectedCost_ge_of_forall dep (by omega) lookahead c hu0 hu1
    hybridPeerSyncShift (by rw [hsend]; rfl) measurableSet_realisticHybridStarBox
    staticHyperMeasure_realisticHybridStarBox_pos ?_ τ hstar hacc hstep
  intro θ_s hθ_star
  set θ := staticToHyper (extractStaticHyper θ_s)
  obtain ⟨hr01, hr02, hs01, hs02⟩ := realisticHybridStarBox_rtt_spread hθ_star
  have hsc : ∀ h : Fin 3, (1000 : ℝ) ≤ PathSample.hostOffsetScale θ h :=
    realisticHybridStarBox_hostOffsetScale_ge hθ_star
  by_cases hm0 : (c.missed : ℝ) = 0
  · simp [realisticHybridStarFloorLB, hm0, starGaugeAsymLongRunFloor]
  have hm_pos : 0 < (c.missed : ℝ) := lt_of_le_of_ne c.missed.coe_nonneg (Ne.symm hm0)
  have hu_ne : hybridPeerSyncShift 1 ≠ 0 := by simp [hybridPeerSyncShift]
  have hI_pos : 0 < starLaplacianInfo dep θ hybridPeerSyncShift :=
    starLaplacianInfo_pos_of_ne_zero dep θ hu_ne
  unfold realisticHybridStarFloorLB starGaugeAsymLongRunFloor
  rw [ite_eq_right hm0, ite_eq_right (not_or.mpr ⟨hm0, hI_pos.ne'⟩),
    starSplitCutoffMean_eq_one dep θ, one_mul]
  have hx : (fun r : Fin 2 => hybridPeerSyncShift (dep.host r)) = ![1, -1] := by
    ext r; fin_cases r <;> simp [hh0, hh1, hybridPeerSyncShift]
  have hvar : varFin (fun r : Fin 2 => hybridPeerSyncShift (dep.host r)) = 1 := by
    rw [hx]; unfold varFin meanFin; simp [Fin.sum_univ_two]
  have hsc_eq : shiftCost c (fun r => hybridPeerSyncShift (dep.host r))
      = (c.sync : ℝ) + (c.tracking : ℝ) := by
    unfold shiftCost; rw [hvar, hx]; simp [Fin.sum_univ_two]
  have hsum_ssc : ∑ r : Fin 2, speakerShiftCost c (fun r' => hybridPeerSyncShift (dep.host r')) r
      ≤ 4 * ((c.sync : ℝ) + (c.tracking : ℝ)) := by
    simp only [Fin.sum_univ_two, speakerShiftCost, hh0, hh1, hybridPeerSyncShift]
    linarith [c.tracking.coe_nonneg, c.sync.coe_nonneg]
  let z01 : HostPair (Fin 3) := pairOf (0 : Fin 3) 1 (by decide)
  let z02 : HostPair (Fin 3) := pairOf (0 : Fin 3) 2 (by decide)
  have hstarPairs : starPairs dep = {z01, z02} := by
    ext z
    simp only [starPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hsend]
    rcases z with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by intro h; subst h; exact hs (Sym2.mk_isDiag_iff.mpr rfl)
      fin_cases a <;> fin_cases b <;> simp_all [z01, z02, pairOf, Sym2.eq_swap]
  have hz01_ne_z02 : z01 ≠ z02 := by decide
  have hedge_ub : ∀ (h : Fin 3) (hne : (0 : Fin 3) ≠ h) (h1 : h = 1 ∨ h = 2),
      (28 / 1000 : ℝ) ≤ edgeRtt θ (pairOf 0 h hne)
      ∧ 3 / 4 ≤ edgeSpread θ (pairOf 0 h hne)
      ∧ (edgeShift θ hybridPeerSyncShift (pairOf 0 h hne)) ^ 2 ≤ 1 / (28 / 1000 : ℝ) ^ 2 := by
    intro h hne h1
    have hor := refOrientation_pairOf (0 : Fin 3) h hne
    have hrtt_sym : ∀ i j : Fin 3, PathSample.baseRtt θ i j = PathSample.baseRtt θ j i := by
      intro i j; by_cases hij : i = j
      · subst hij; rfl
      · unfold PathSample.baseRtt
        rw [dite_eq_right hij, dite_eq_right (Ne.symm hij)]
        have hp : pairOf i j hij = pairOf j i (Ne.symm hij) := by
          ext; simp [pairOf, Sym2.eq_swap]
        rw [hp, show PathSample.xiPairNet θ i j = PathSample.xiPairNet θ j i from max_comm _ _]
    have hsp_sym : ∀ i j : Fin 3, PathSample.splitSpread θ i j = PathSample.splitSpread θ j i := by
      intro i j; by_cases hij : i = j
      · subst hij; rfl
      · unfold PathSample.splitSpread
        rw [dite_eq_right hij, dite_eq_right (Ne.symm hij)]
        have hp : pairOf i j hij = pairOf j i (Ne.symm hij) := by
          ext; simp [pairOf, Sym2.eq_swap]
        rw [hp, show PathSample.xiPairNet θ i j = PathSample.xiPairNet θ j i from max_comm _ _]
    have hr_le : (28 / 1000 : ℝ) ≤ edgeRtt θ (pairOf 0 h hne) := by
      unfold edgeRtt; rcases hor with heq | heq <;> rw [heq]
      · rcases h1 with rfl | rfl <;> assumption
      · rw [hrtt_sym]; rcases h1 with rfl | rfl <;> assumption
    have hs_le : (3 / 4 : ℝ) ≤ edgeSpread θ (pairOf 0 h hne) := by
      unfold edgeSpread; rcases hor with heq | heq <;> rw [heq]
      · rcases h1 with rfl | rfl <;> assumption
      · rw [hsp_sym]; rcases h1 with rfl | rfl <;> assumption
    have hsh_sq : (edgeShift θ hybridPeerSyncShift (pairOf 0 h hne)) ^ 2
        ≤ 1 / (28 / 1000 : ℝ) ^ 2 := by
      unfold edgeShift
      have hnum : (hybridPeerSyncShift (refOrientation (Fin 3) (pairOf 0 h hne)).1.2
          - hybridPeerSyncShift (refOrientation (Fin 3) (pairOf 0 h hne)).1.1) ^ 2 = 1 := by
        rcases hor with heq | heq <;> rw [heq] <;> rcases h1 with rfl | rfl <;>
          simp [hybridPeerSyncShift]
      rw [div_pow, hnum, one_div, one_div]
      exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hr_le 2)
    exact ⟨hr_le, hs_le, hsh_sq⟩
  have hpair_term : ∀ (h : Fin 3) (hne : (0 : Fin 3) ≠ h) (h1 : h = 1 ∨ h = 2),
      (36 / (edgeSpread θ (pairOf 0 h hne)) ^ 2)
        * (edgeShift θ hybridPeerSyncShift (pairOf 0 h hne)) ^ 2 ≤ 81633 := by
    intro h hne h1
    obtain ⟨_, hs_le, hsh_sq⟩ := hedge_ub h hne h1
    have hcoef : 36 / (edgeSpread θ (pairOf 0 h hne)) ^ 2 ≤ 64 := by
      calc 36 / (edgeSpread θ (pairOf 0 h hne)) ^ 2
          ≤ 36 / (3 / 4 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              (pow_le_pow_left₀ (by norm_num) hs_le 2)
        _ = 64 := by norm_num
    calc (36 / (edgeSpread θ (pairOf 0 h hne)) ^ 2)
            * (edgeShift θ hybridPeerSyncShift (pairOf 0 h hne)) ^ 2
        ≤ 64 * (1 / (28 / 1000 : ℝ) ^ 2) :=
          mul_le_mul hcoef hsh_sq (sq_nonneg _) (by norm_num)
      _ ≤ 81633 := by norm_num
  have hI_le : starLaplacianInfo dep θ hybridPeerSyncShift ≤ 163267 := by
    unfold starLaplacianInfo
    rw [hstarPairs, Finset.sum_pair hz01_ne_z02]
    have ht1 := hpair_term 1 (by decide) (Or.inl rfl)
    have ht2 := hpair_term 2 (by decide) (Or.inr rfl)
    have he2 : Real.exp (2 * maxClockLogRate) ≤ 2 := by
      have h1 : Real.exp (2 * maxClockLogRate) ≤ Real.exp (1 / 2) :=
        Real.exp_le_exp.mpr (by unfold maxClockLogRate; norm_num)
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
      linarith
    have hhost : ∑ h : Fin 3,
        (Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ h) ^ 2))
          * (hybridPeerSyncShift h) ^ 2 ≤ 1 / 1000 := by
      rw [Fin.sum_univ_three]
      simp only [hybridPeerSyncShift, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add,
        one_pow, neg_sq, mul_one]
      have hsc1 : (1000 : ℝ) ^ 2 ≤ (PathSample.hostOffsetScale θ 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (hsc 1) 2
      have hsc2 : (1000 : ℝ) ^ 2 ≤ (PathSample.hostOffsetScale θ 2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (hsc 2) 2
      have h1 : Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ 1) ^ 2)
          ≤ 2 / (8 * 1000 ^ 2) :=
        div_le_div₀ (by norm_num) he2 (by positivity) (by linarith)
      have h2 : Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ 2) ^ 2)
          ≤ 2 / (8 * 1000 ^ 2) :=
        div_le_div₀ (by norm_num) he2 (by positivity) (by linarith)
      linarith
    have hdev : ∑ d : Fin 2, (1 / 800 : ℝ) * (hybridPeerSyncShift (dep.host d)) ^ 2 ≤ 1 / 400 := by
      rw [Fin.sum_univ_two, hh0, hh1]; simp [hybridPeerSyncShift]; norm_num
    linarith
  have hden_le : starGaugeLongRunDenom dep θ c hybridPeerSyncShift
      ≤ max (8 * (163267 : ℝ))
          (6 * ((c.sync : ℝ) + (c.tracking : ℝ))
            / ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))) := by
    unfold starGaugeLongRunDenom
    refine max_le_max (by linarith) ?_
    have hden_pos : 0 < (c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)) :=
      mul_pos hm_pos (mul_pos dep.rate_pos (Real.exp_pos _))
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    linarith
  have hden_pos : 0 < 16 * starGaugeLongRunDenom dep θ c hybridPeerSyncShift :=
    mul_pos (by norm_num) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  rw [hsc_eq]
  have hnum_nn : 0 ≤ ((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
      * Real.exp (-4 * maxClockLogRate) := by
    have : 0 ≤ (c.sync : ℝ) + (c.tracking : ℝ) := add_nonneg c.sync.coe_nonneg c.tracking.coe_nonneg
    have : 0 ≤ 1 - uMax := sub_nonneg.mpr hu1.le
    positivity
  exact div_le_div_of_nonneg_left hnum_nn hden_pos (by linarith)

/-- **Realistic `O(1σ–1.5σ)` Wi-Fi `UnifiedHandoverOnly` (`NoArq`) barrier package:**
pairs positive slice mass `0 < hyperMeasure (staticHyperSlice realisticWifiBox)` with the explicit
closed-form `NoArq` outage floor `realisticWifi_noArq_floor_numeric`. -/
theorem realisticWifi_noArq_floor_package (dep : Deployment (Fin 2) 1)
    (hs : dep.sender = 0) (hr : dep.host 0 = 1)
    {Msg : Type} (τ : CodedSolution (Fin 2) 1 Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hho : UnifiedHandoverOnly dep τ)
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice realisticWifiBox),
      τ.WithinStep (unifiedWorld dep p) lookahead u) :
    0 < hyperMeasure (staticHyperSlice realisticWifiBox)
      ∧ ENNReal.ofReal ((c.missed : ℝ) * dep.rate * (1 - u) * (23 / 10 ^ 11))
          ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice realisticWifiBox))
              (unifiedWorld dep) lookahead c := by
  refine ⟨?_, realisticWifi_noArq_floor_numeric dep hs hr τ lookahead c hu0 hu1 hho hstep⟩
  rw [hyperMeasure_staticHyperSlice measurableSet_realisticWifiBox]
  exact staticHyperMeasure_realisticWifiBox_pos

end RealisticBaselineBarriers

/-! ## Section 4: Tight Per-`θ` Conditional Roughness & Conditional Silence Refutation -/

section TightConditionalOptimality

/-- Per-hyperparameter tight anti-windup roughness rate for `unifiedSolution` given mute rate `μ`:
replaces the uniform `unifiedRoughCap` (~`2 × 10¹⁰`) on continuous triples with the `O(1)`
anti-windup LQR pace-change cap plus the exact per-`θ` oscillator-wander Lipschitz constant
`maxDevWanderLipSq dep (extractHyper θ)`. -/
def unifiedCondTightRoughRate [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (θ : HyperSpace H R) (μ : ℝ) : ℝ :=
  let rOut := dep.rate * Real.exp maxClockLogRate
  let cp := unifiedContPaceCap dep lookahead c u adaptTime ermWindow
  (2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2
    + 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
        * maxDevWanderLipSq dep (extractHyper θ) / dep.rate) * rOut
    + unifiedJumpRoughCap dep u * (μ * rOut)

/-- Physically tight per-`θ` conditional cost ceiling for `unifiedSolution` on general
deployments, parameterized by a per-`θ` mute rate `μ`. -/
def unifiedCondTightCeiling [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (θ : HyperSpace H R) (μ : ℝ) : ℝ≥0∞ :=
  let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞)
        * (ENNReal.ofReal (2 * L ^ 2)
          + ENNReal.ofReal 2 * ENNReal.ofReal (16 * unifiedTargetSqMoment
              * (1 + PathSample.targetSwRate (extractHyper θ)
                  * (Real.exp maxClockLogRate / dep.rate))))
    + (c.roughness : ℝ≥0∞)
        * ENNReal.ofReal (unifiedCondTightRoughRate dep lookahead c u adaptTime ermWindow θ μ)
    + (c.missed : ℝ≥0∞)
        * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u) * rOut)
          + ENNReal.ofReal 2 * ENNReal.ofReal (μ * rOut))
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal (μ * rOut)

/-- Physically tight per-`θ` conditional cost ceiling for `unifiedSolution` on local deployments
(`∀ r, dep.host r = dep.sender`), using `unifiedLocalHardLatencyCap`. -/
def unifiedCondLocalTightCeiling [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (θ : HyperSpace H R) (μ : ℝ) : ℝ≥0∞ :=
  let L := unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞)
        * (ENNReal.ofReal (2 * L ^ 2)
          + ENNReal.ofReal 2 * ENNReal.ofReal (16 * unifiedTargetSqMoment
              * (1 + PathSample.targetSwRate (extractHyper θ)
                  * (Real.exp maxClockLogRate / dep.rate))))
    + (c.roughness : ℝ≥0∞)
        * ENNReal.ofReal (unifiedCondTightRoughRate dep lookahead c u adaptTime ermWindow θ μ)
    + (c.missed : ℝ≥0∞)
        * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u) * rOut)
          + ENNReal.ofReal 2 * ENNReal.ofReal (μ * rOut))
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal (μ * rOut)

theorem unifiedCondTightCeiling_lt_top [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (θ : HyperSpace H R) (μ : ℝ) :
    unifiedCondTightCeiling dep lookahead c u adaptTime ermWindow θ μ < ⊤ := by
  unfold unifiedCondTightCeiling
  repeat' apply ENNReal.add_lt_top.mpr; constructor
  all_goals first
    | exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    | exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)

theorem unifiedCondLocalTightCeiling_lt_top [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (θ : HyperSpace H R) (μ : ℝ) :
    unifiedCondLocalTightCeiling dep lookahead c u adaptTime ermWindow θ μ < ⊤ := by
  unfold unifiedCondLocalTightCeiling
  repeat' apply ENNReal.add_lt_top.mpr; constructor
  all_goals first
    | exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    | exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)

private theorem unifiedCondTightCeiling_pos [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    {c : Weights} (hm : 0 < c.missed) {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ)
    (θ : HyperSpace H R) (μ : ℝ) :
    0 < unifiedCondTightCeiling dep lookahead c u adaptTime ermWindow θ μ := by
  unfold unifiedCondTightCeiling
  have hexp_gt1 : 1 < Real.exp (2 * maxClockLogRate) :=
    Real.one_lt_exp_iff.mpr (by unfold maxClockLogRate; norm_num)
  have hterm : 0 < (c.missed : ℝ≥0∞)
      * ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u)
          * (dep.rate * Real.exp maxClockLogRate)) := by
    refine ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hm.ne') (ENNReal.ofReal_pos.mpr ?_).ne'
    exact mul_pos (by linarith) (mul_pos dep.rate_pos (Real.exp_pos _))
  exact lt_of_lt_of_le hterm
    ((mul_le_mul_right (le_add_right le_rfl) _).trans (le_add_self.trans (le_add_right le_rfl)))

private theorem unifiedCondLocalTightCeiling_pos [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) {c : Weights} (hm : 0 < c.missed) {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ)
    (ermWindow : ℕ) (θ : HyperSpace H R) (μ : ℝ) :
    0 < unifiedCondLocalTightCeiling dep lookahead c u adaptTime ermWindow θ μ := by
  unfold unifiedCondLocalTightCeiling
  have hexp_gt1 : 1 < Real.exp (2 * maxClockLogRate) :=
    Real.one_lt_exp_iff.mpr (by unfold maxClockLogRate; norm_num)
  have hterm : 0 < (c.missed : ℝ≥0∞)
      * ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u)
          * (dep.rate * Real.exp maxClockLogRate)) := by
    refine ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hm.ne') (ENNReal.ofReal_pos.mpr ?_).ne'
    exact mul_pos (by linarith) (mul_pos dep.rate_pos (Real.exp_pos _))
  exact lt_of_lt_of_le hterm
    ((mul_le_mul_right (le_add_right le_rfl) _).trans (le_add_self.trans (le_add_right le_rfl)))

private theorem measurable_tsum_ennreal_aux {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) : Measurable fun x => ∑' n, f n x := by
  have heq : (fun x => ∑' n, f n x) = fun x => ⨆ s : Finset ℕ, ∑ n ∈ s, f n x :=
    funext fun _ => tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun n _ => hf n

private theorem measurable_cond_targetSq_aux [DecidableEq H] (dep : Deployment H R)
    (θ : HyperSpace H R) (T : Time) :
    Measurable fun ω : DynSpace H R =>
      (Sample.buildWorld θ ω dep).accruedFrames
        (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T := by
  have hm_all : Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T := by
    unfold World.accruedFrames
    refine measurable_tsum_ennreal_aux fun n => ?_
    refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).capture n)
      measurable_const) ?_ measurable_const
    exact (((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.mul
      ((((unifiedWorld_measurableWorld dep).capture (n + 1)).sub
        ((unifiedWorld_measurableWorld dep).capture n)).ennreal_ofReal)
  change Measurable ((fun p : UnifiedSpace H R =>
    (unifiedWorld dep p).accruedFrames
      (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T) ∘ fun ω => (θ, ω))
  exact hm_all.comp (measurable_const.prodMk measurable_id)

private theorem cond_longRun_outputs_le_aux [DecidableEq H] (dep : Deployment H R)
    (θ : HyperSpace H R) :
    let rOut := dep.rate * Real.exp maxClockLogRate
    let gOut : Time → DynSpace H R → ℝ≥0∞ := fun T ω =>
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (T
        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
    (∀ T, 0 ≤ T → ∀ ω, (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        ≤ gOut T ω)
    ∧ (∀ T, Measurable (gOut T))
    ∧ longRun (fun T => ∫⁻ ω : DynSpace H R, gOut T ω ∂dynMeasure) ≤ ENNReal.ofReal rOut := by
  intro rOut gOut
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hge : ∀ T, 0 ≤ T → ∀ ω,
      (Sample.buildWorld θ ω dep).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ≤ gOut T ω :=
    fun T hT ω => by
      unfold World.accruedOutputs; dsimp only [gOut]
      exact mul_le_mul_right (Finset.sum_le_sum fun r _ =>
        unifiedWorld_outCount_le dep (θ, ω) r hT) _
  have hm : ∀ T, Measurable (gOut T) := fun T => by
    dsimp only [gOut]
    refine (Finset.measurable_sum _ fun r _ => ?_).const_mul _
    change Measurable fun ω : DynSpace H R =>
      ENNReal.ofReal (rOut * (T + max 0 (-(10 * ω (.devStartG (dep.device r))))) + 1)
    fun_prop
  have hmono : Monotone fun T : Time => ∫⁻ ω : DynSpace H R, gOut T ω ∂dynMeasure :=
    fun T₁ T₂ h12 => lintegral_mono fun ω => by
      dsimp only [gOut]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal ?_) _
      have := hrOut_nn
      nlinarith [le_max_left (0 : ℝ) (-PathSample.devStartTime (extractDyn ω) (dep.device r))]
  have hlr : longRun (fun T => ∫⁻ ω : DynSpace H R, gOut T ω ∂dynMeasure)
      ≤ ENNReal.ofReal rOut := by
    refine longRun_le_of_nat_bound hmono (C := ENNReal.ofReal (11 * rOut + 1)) ENNReal.ofReal_ne_top
      fun N => ?_
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [gOut]
    have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    dsimp only [gOut]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
      lintegral_finsetSum _ fun r _ => by
        change Measurable fun ω : DynSpace H R =>
          ENNReal.ofReal (rOut * (((N : ℝ) + 1)
            + max 0 (-(10 * ω (.devStartG (dep.device r))))) + 1)
        fun_prop]
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, ENNReal.ofReal (rOut * (((N : ℝ) + 1)
            + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1) ∂dynMeasure
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
            (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
          gcongr with r _
          have hrew : ∀ ω : DynSpace H R,
              ENNReal.ofReal (rOut * (((N : ℝ) + 1)
                + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
              = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                + ENNReal.ofReal rOut * ENNReal.ofReal
                  (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := fun ω => by
            have h1 : rOut * (((N : ℝ) + 1)
                  + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
                = rOut * (N : ℝ) + (rOut + 1)
                  + rOut * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by
              ring
            rw [h1, ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
              ENNReal.ofReal_add (by positivity) (by linarith),
              ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_natCast]
          simp_rw [hrew]
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          calc ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
                  (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) ∂dynMeasure
              ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                  gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
            _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                  rw [add_assoc, ← ENNReal.ofReal_mul hrOut_nn,
                    ← ENNReal.ofReal_add (by linarith) (by linarith)]
                  congr 2; ring
      _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
  exact ⟨hge, hm, hlr⟩

private theorem cond_avgExpectedCost_le_tight_core [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) (L : ℝ) (_hL_nn : 0 ≤ L)
    (hsync : ∀ (p : UnifiedSpace H R) (n : ℕ),
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2))
    (hlat : ∀ (p : UnifiedSpace H R) (n : ℕ),
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal L)
    (htrk : ∀ (p : UnifiedSpace H R) (n : ℕ),
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n
        ≤ ENNReal.ofReal (2 * L ^ 2)
          + ENNReal.ofReal 2 * ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2))
    (S : Set (HyperSpace H R)) (μ : HyperSpace H R → ℝ) (hμ0 : ∀ θ ∈ S, 0 ≤ μ θ)
    (hmute : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      longRun (fun T => ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (Sample.buildWorld θ ω dep) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂dynMeasure)
      ≤ ENNReal.ofReal (μ θ * (dep.rate * Real.exp maxClockLogRate))) :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
          dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
        ≤ (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
          + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
          + (c.tracking : ℝ≥0∞)
              * (ENNReal.ofReal (2 * L ^ 2)
                + ENNReal.ofReal 2 * ENNReal.ofReal (16 * unifiedTargetSqMoment
                    * (1 + PathSample.targetSwRate (extractHyper θ)
                        * (Real.exp maxClockLogRate / dep.rate))))
          + (c.roughness : ℝ≥0∞)
              * ENNReal.ofReal (unifiedCondTightRoughRate dep lookahead c u adaptTime ermWindow θ
                  (μ θ))
          + (c.missed : ℝ≥0∞)
              * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u)
                    * (dep.rate * Real.exp maxClockLogRate))
                + ENNReal.ofReal 2 * ENNReal.ofReal (μ θ * (dep.rate * Real.exp maxClockLogRate)))
          + (c.discontinuities : ℝ≥0∞)
              * ENNReal.ofReal (μ θ * (dep.rate * Real.exp maxClockLogRate)) := by
  have hu1 : u < 1 := by linarith
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set rOut := dep.rate * Real.exp maxClockLogRate
  set Lh := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set cp := unifiedContPaceCap dep lookahead c u adaptTime ermWindow
  set cJ := unifiedJumpRoughCap dep u
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hα_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 + u := by linarith
  have hcJ_nn : 0 ≤ cJ := unifiedJumpRoughCap_nonneg dep u
  set c1 : ℝ := 2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2
  set c2 : ℝ := 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate
  have hc1_nn : 0 ≤ c1 := by have := dep.rate_pos; positivity
  have hc2_nn : 0 ≤ c2 := by have := dep.rate_pos; positivity
  set C0 : ℝ≥0∞ := ENNReal.ofReal (1 + rOut * (Lh + Real.exp maxClockLogRate / dep.rate))
  set B0 : ℝ≥0∞ := (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)
  set B1 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
  set B3 : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal cJ
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal 2 + (c.discontinuities : ℝ≥0∞)
  set B4 : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal (2 * cJ)
    + (c.missed : ℝ≥0∞) * C0 + (c.discontinuities : ℝ≥0∞)
  have hB0_top : B0 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have hB1_top : B1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hB3_top : B3 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩, ENNReal.coe_ne_top⟩
  have hB4_top : B4 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩, ENNReal.coe_ne_top⟩
  set fSpan : Time → ℝ≥0∞ := fun T => ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
  have hspan_lr : longRun fSpan ≤ 1 := by
    refine longRun_le_of_nat_bound (fun _ _ h => ENNReal.ofReal_le_ofReal (by linarith))
      (C := ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate)) ENNReal.ofReal_ne_top
      fun N => ?_
    have h1 : (N : ℝ) + 1 + Real.exp maxClockLogRate / dep.rate
        = (N : ℝ) + (1 + Real.exp maxClockLogRate / dep.rate) := by ring
    have h2 : 0 ≤ 1 + Real.exp maxClockLogRate / dep.rate := by
      have : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
        div_nonneg (Real.exp_pos _).le dep.rate_pos.le
      linarith
    rw [h1, ENNReal.ofReal_add (Nat.cast_nonneg _) h2, ENNReal.ofReal_natCast, one_mul]
  have hconst_zero : longRun (fun _ => B4) = 0 :=
    le_antisymm (longRun_le_of_nat_bound (fun _ _ _ => le_rfl) hB4_top fun _ => by simp) zero_le
  have hcont_of_some : ∀ (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) (x y : ℝ),
      σ.plays (unifiedWorld dep p) lookahead r k = some x →
      σ.plays (unifiedWorld dep p) lookahead r (k + 1) = some y →
      x < y ∧ y < x + 2 := fun p r k x y hx hy => by
    have hstep := unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow
      (unifiedWorld dep p) lookahead r hx hy
    have h := abs_le.mp hstep
    exact ⟨by linarith, by linarith⟩
  filter_upwards [ae_longRun_targetSq_le dep, hmute] with θ htgt_lr hmute_θ hθS
  have hmute_le := hmute_θ hθS
  have hμ_nn : 0 ≤ μ θ := hμ0 θ hθS
  set cr_θ : ℝ := c1 + c2 * maxDevWanderLipSq dep (extractHyper θ)
  have hcr_nn : 0 ≤ cr_θ :=
    add_nonneg hc1_nn (mul_nonneg hc2_nn (maxDevWanderLipSq_nonneg dep _))
  set B2 : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal cr_θ
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
  have hB2_top : B2 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  obtain ⟨hgOut_ge, hgOut_m, hgOut_lr⟩ := cond_longRun_outputs_le_aux dep θ
  set gOut : Time → DynSpace H R → ℝ≥0∞ := fun T ω =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (T
      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
  set fOut : Time → ℝ≥0∞ := fun T => ∫⁻ ω : DynSpace H R, gOut T ω ∂dynMeasure
  set fTgt : Time → ℝ≥0∞ := fun T => ∫⁻ ω : DynSpace H R,
    (Sample.buildWorld θ ω dep).accruedFrames
      (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T ∂dynMeasure
  set fMute : Time → ℝ≥0∞ := fun T => ∫⁻ ω : DynSpace H R,
    (Sample.buildWorld θ ω dep).accruedOutputs
      (fun r k => if σ.plays (Sample.buildWorld θ ω dep) lookahead r k = none
        then (1 : ℝ≥0∞) else 0) T ∂dynMeasure
  have hT_le : ∀ T : Time, 0 ≤ T →
      ∫⁻ ω : DynSpace H R, (Sample.buildWorld θ ω dep).accruedCost
          (σ.plays (Sample.buildWorld θ ω dep) lookahead) c T ∂dynMeasure
        ≤ B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T + B4 := fun T hT_nn => by
    have hpt : ∀ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedCost (σ.plays (Sample.buildWorld θ ω dep) lookahead) c T
          ≤ (((B0 * fSpan T + B1 * (Sample.buildWorld θ ω dep).accruedFrames
                (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T)
              + B2 * gOut T ω)
              + B3 * (Sample.buildWorld θ ω dep).accruedOutputs
                (fun r k => if σ.plays (Sample.buildWorld θ ω dep) lookahead r k = none
                  then (1 : ℝ≥0∞) else 0) T) + B4 := fun ω => by
      set w := unifiedWorld dep (θ, ω)
      set plays := σ.plays w lookahead
      have hspan : (∑' n, if w.source.capture n < T then
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) ≤ fSpan T :=
        unifiedWorld_frameSpan_le dep (θ, ω) T
      have hs_le : w.accruedFrames (w.syncCost plays) T
          ≤ ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) * fSpan T := by
        unfold World.accruedFrames
        calc (∑' n, if w.source.capture n < T then
                w.syncCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
              else 0)
            ≤ ∑' n, ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
                * (if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
              refine tsum_le_tsum fun n => ?_
              split_ifs
              · gcongr; exact hsync (θ, ω) n
              · simp
          _ = ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
                * (∑' n, if w.source.capture n < T then
                    ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) * fSpan T := by gcongr
      have hl_le : w.accruedFrames (w.latencyCost plays) T ≤ ENNReal.ofReal L * fSpan T := by
        unfold World.accruedFrames
        calc (∑' n, if w.source.capture n < T then
                w.latencyCost plays n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
              else 0)
            ≤ ∑' n, ENNReal.ofReal L * (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
              refine tsum_le_tsum fun n => ?_
              split_ifs
              · gcongr; exact hlat (θ, ω) n
              · simp
          _ = ENNReal.ofReal L * (∑' n, if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal L * fSpan T := by gcongr
      have ht_le : w.accruedFrames (w.trackingCost plays) T
          ≤ ENNReal.ofReal (2 * L ^ 2) * fSpan T
            + ENNReal.ofReal 2
              * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T := by
        unfold World.accruedFrames
        calc (∑' n, if w.source.capture n < T then
                w.trackingCost plays n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            ≤ ∑' n, (ENNReal.ofReal (2 * L ^ 2) * (if w.source.capture n < T then
                  ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal 2 * (if w.source.capture n < T then
                  ENNReal.ofReal ((w.target n) ^ 2)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) := by
              refine tsum_le_tsum fun n => ?_
              split_ifs
              · calc w.trackingCost plays n
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                      ≤ (ENNReal.ofReal (2 * L ^ 2)
                          + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2))
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                          gcongr; exact htrk (θ, ω) n
                    _ = _ := by rw [add_mul, mul_assoc]
              · simp
          _ = ENNReal.ofReal (2 * L ^ 2) * (∑' n, if w.source.capture n < T then
                  ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
              + ENNReal.ofReal 2 * (∑' n, if w.source.capture n < T then
                  ENNReal.ofReal ((w.target n) ^ 2)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
              rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          _ ≤ ENNReal.ofReal (2 * L ^ 2) * fSpan T
                + ENNReal.ofReal 2 * (∑' n, if w.source.capture n < T then
                  ENNReal.ofReal ((w.target n) ^ 2)
                    * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
              gcongr
      have hrough_le : w.accruedOutputs (w.roughnessCost plays) T
          ≤ ENNReal.ofReal cr_θ * gOut T ω
            + ENNReal.ofReal cJ * w.accruedOutputs
                (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
            + ENNReal.ofReal (2 * cJ) := by
        have hsplit := unifiedWorld_accruedOutputs_roughness_split_le dep (θ, ω) hu0 hu1
          (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
          (hcont_of_some (θ, ω)) (fun r k x hx => codedSolution_plays_nonneg σ w lookahead r k hx) T
        have hpc_le : w.accruedOutputs (paceChangeSq plays) T
            ≤ ENNReal.ofReal (cp ^ 2) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
          unfold World.accruedOutputs
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (cp ^ 2)), mul_assoc]
          gcongr; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
          rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k => ?_
          split_ifs
          · rw [mul_one]; unfold paceChangeSq
            cases hx : plays r k with
            | none => exact zero_le
            | some x =>
              cases hy : plays r (k + 1) with
              | none => exact zero_le
              | some y =>
                cases hz : plays r (k + 2) with
                | none => exact zero_le
                | some z =>
                  refine ENNReal.ofReal_le_ofReal ?_
                  rw [← sq_abs ((z - y) - (y - x))]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    (unifiedSolution_cont_paceChange_le dep lookahead c hu0 ha ermWindow (θ, ω) r
                      hx hy hz) 2
          · simp
        have hdisc := unifiedSolution_accruedOutputs_disc_le dep lookahead c hu0 hu1 adaptTime
          ermWindow (θ, ω) hT_nn
        have h1 : ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
              * w.accruedOutputs (paceChangeSq plays) T
            ≤ ENNReal.ofReal c1 * gOut T ω := by
          calc _ ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
                * (ENNReal.ofReal (cp ^ 2) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T) := by
                gcongr
            _ = ENNReal.ofReal c1 * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
                have hrp := dep.rate_pos; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            _ ≤ ENNReal.ofReal c1 * gOut T ω := by gcongr; exact hgOut_ge T hT_nn ω
        have h2 : ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
                * maxDevWanderLipSq dep (extractHyper θ) / dep.rate)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            ≤ ENNReal.ofReal (c2 * maxDevWanderLipSq dep (extractHyper θ)) * gOut T ω := by
          have heq : 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
                * maxDevWanderLipSq dep (extractHyper θ) / dep.rate
              = c2 * maxDevWanderLipSq dep (extractHyper θ) := by dsimp only [c2]; ring
          rw [heq]; gcongr; exact hgOut_ge T hT_nn ω
        have h3 : ENNReal.ofReal cJ
              * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1)
            ≤ ENNReal.ofReal cJ * w.accruedOutputs
                (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
              + ENNReal.ofReal (2 * cJ) := by
          have hst : w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1
              ≤ w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 2 := by
            calc _ ≤ (w.accruedOutputs (fun r k =>
                  if plays r k = none then (1 : ℝ≥0∞) else 0) T + 1)
                  + 1 := add_le_add hdisc le_rfl
              _ = _ := by rw [add_assoc]; norm_num
          calc _ ≤ ENNReal.ofReal cJ * (w.accruedOutputs
                  (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 2) := by gcongr
            _ = ENNReal.ofReal cJ * w.accruedOutputs
                  (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
                + ENNReal.ofReal (2 * cJ) := by
                  rw [mul_add, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
                    mul_comm (ENNReal.ofReal cJ) 2]
        calc w.accruedOutputs (w.roughnessCost plays) T
            ≤ _ := hsplit
          _ ≤ ENNReal.ofReal c1 * gOut T ω
              + ENNReal.ofReal (c2 * maxDevWanderLipSq dep (extractHyper θ)) * gOut T ω
              + (ENNReal.ofReal cJ * w.accruedOutputs
                  (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
                + ENNReal.ofReal (2 * cJ)) := add_le_add (add_le_add h1 h2) h3
          _ = ENNReal.ofReal cr_θ * gOut T ω
              + ENNReal.ofReal cJ * w.accruedOutputs
                  (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
              + ENNReal.ofReal (2 * cJ) := by
                rw [← add_mul, ← ENNReal.ofReal_add hc1_nn
                  (mul_nonneg hc2_nn (maxDevWanderLipSq_nonneg dep _))]
                ring
      have hmis_le : w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
          ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u) * gOut T ω
            + ENNReal.ofReal 2 * w.accruedOutputs
                (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + C0 := by
        calc w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
            ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
                * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
              + ENNReal.ofReal 2 * w.accruedOutputs
                  (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + C0 :=
              unifiedSolution_accruedOutputs_missed_le_tight dep lookahead c hu0 hu ha.le ermWindow
                (θ, ω) hT_nn
          _ ≤ _ := by gcongr; exact hgOut_ge T hT_nn ω
      have hdisc_le := unifiedSolution_accruedOutputs_disc_le dep lookahead c hu0 hu1 adaptTime
        ermWindow (θ, ω) hT_nn
      unfold World.accruedCost
      calc (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
            + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
            + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
            + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
            + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
            + (c.discontinuities : ℝ≥0∞)
                * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
          ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) * fSpan T)
            + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L * fSpan T)
            + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (2 * L ^ 2) * fSpan T
                + ENNReal.ofReal 2 * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T)
            + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal cr_θ * gOut T ω
                + ENNReal.ofReal cJ * w.accruedOutputs
                    (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
                + ENNReal.ofReal (2 * cJ))
            + (c.missed : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
                  * gOut T ω
                + ENNReal.ofReal 2 * w.accruedOutputs
                    (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + C0)
            + (c.discontinuities : ℝ≥0∞) * (w.accruedOutputs
                (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 1) := by gcongr
        _ = _ := by
            have hw_eq : w = Sample.buildWorld θ ω dep := rfl
            have hpl_eq : plays = σ.plays (Sample.buildWorld θ ω dep) lookahead := rfl
            rw [hw_eq, hpl_eq]
            dsimp only [B0, B1, B2, B3, B4]; ring
    have hm_tgt := measurable_cond_targetSq_aux dep θ T
    have hm01 : Measurable fun ω : DynSpace H R =>
        B0 * fSpan T + B1 * (Sample.buildWorld θ ω dep).accruedFrames
          (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T :=
      measurable_const.add (measurable_const.mul hm_tgt)
    have hm012 : Measurable fun ω : DynSpace H R =>
        (B0 * fSpan T + B1 * (Sample.buildWorld θ ω dep).accruedFrames
            (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T)
          + B2 * gOut T ω :=
      hm01.add (measurable_const.mul (hgOut_m T))
    calc ∫⁻ ω, (Sample.buildWorld θ ω dep).accruedCost
            (σ.plays (Sample.buildWorld θ ω dep) lookahead) c T ∂dynMeasure
        ≤ ∫⁻ ω, ((((B0 * fSpan T + B1 * (Sample.buildWorld θ ω dep).accruedFrames
              (fun n => ENNReal.ofReal (((Sample.buildWorld θ ω dep).target n) ^ 2)) T)
            + B2 * gOut T ω)
            + B3 * (Sample.buildWorld θ ω dep).accruedOutputs
              (fun r k => if σ.plays (Sample.buildWorld θ ω dep) lookahead r k = none
                then (1 : ℝ≥0∞) else 0) T) + B4) ∂dynMeasure := lintegral_mono hpt
      _ = B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T + B4 := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_add_left hm012, lintegral_add_left hm01,
              lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ hB1_top, lintegral_const_mul' _ _ hB2_top,
              lintegral_const_mul' _ _ hB3_top]
  have havg_le : σ.avgExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
      ≤ longRun (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T + B4) := by
    unfold CodedSolution.avgExpectedCost longRun
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
    exact ENNReal.div_le_div_right (hT_le T hT) _
  calc σ.avgExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
      ≤ longRun (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T + B4) := havg_le
    _ ≤ longRun (fun T => B0 * fSpan T) + longRun (fun T => B1 * fTgt T)
          + longRun (fun T => B2 * fOut T) + longRun (fun T => B3 * fMute T)
          + longRun (fun _ => B4) := by
          have h1 := longRun_add_le
            (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T + B3 * fMute T) (fun _ => B4)
          have h2 := longRun_add_le
            (fun T => B0 * fSpan T + B1 * fTgt T + B2 * fOut T) (fun T => B3 * fMute T)
          have h3 := longRun_add_le (fun T => B0 * fSpan T + B1 * fTgt T) (fun T => B2 * fOut T)
          have h4 := longRun_add_le (fun T => B0 * fSpan T) (fun T => B1 * fTgt T)
          exact h1.trans (add_le_add
            (h2.trans (add_le_add (h3.trans (add_le_add h4 le_rfl)) le_rfl)) le_rfl)
    _ ≤ B0 * longRun fSpan + B1 * longRun fTgt + B2 * longRun fOut + B3 * longRun fMute + 0 := by
          rw [hconst_zero]
          gcongr
          · exact longRun_const_mul_le hB0_top fSpan
          · exact longRun_const_mul_le hB1_top fTgt
          · exact longRun_const_mul_le hB2_top fOut
          · exact longRun_const_mul_le hB3_top fMute
    _ ≤ B0 * 1 + B1 * ENNReal.ofReal (16 * unifiedTargetSqMoment
          * (1 + PathSample.targetSwRate (extractHyper θ)
            * (Real.exp maxClockLogRate / dep.rate)))
        + B2 * ENNReal.ofReal rOut + B3 * ENNReal.ofReal (μ θ * rOut) + 0 := by
          gcongr
    _ = _ := by
          dsimp only [B0, B1, B2, B3]
          rw [mul_one, add_zero]
          have hrough_eq : ENNReal.ofReal cr_θ * ENNReal.ofReal rOut
                + ENNReal.ofReal cJ * ENNReal.ofReal (μ θ * rOut)
              = ENNReal.ofReal (unifiedCondTightRoughRate dep lookahead c u adaptTime ermWindow θ
                  (μ θ)) := by
            rw [← ENNReal.ofReal_mul hcr_nn, ← ENNReal.ofReal_mul hcJ_nn,
              ← ENNReal.ofReal_add (mul_nonneg hcr_nn hrOut_nn)
                (mul_nonneg hcJ_nn (mul_nonneg hμ_nn hrOut_nn))]
            congr 1; unfold unifiedCondTightRoughRate; dsimp only [cr_θ, c1, c2, cJ, cp, rOut]; ring
          have hmis_eq : ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
                * ENNReal.ofReal rOut
              = ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + u) * rOut) :=
            (ENNReal.ofReal_mul hα_nn).symm
          rw [← hrough_eq, ← hmis_eq]
          ring

/-- **Tight per-`θ` conditional cost bound for `unifiedSolution` (general deployments).** -/
theorem unifiedSolution_cond_avgExpectedCost_le_tight_ae [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) (S : Set (HyperSpace H R))
    (μ : HyperSpace H R → ℝ) (hμ0 : ∀ θ ∈ S, 0 ≤ μ θ)
    (hmute : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      longRun (fun T => ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (Sample.buildWorld θ ω dep) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂dynMeasure)
      ≤ ENNReal.ofReal (μ θ * (dep.rate * Real.exp maxClockLogRate))) :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
          dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
        ≤ unifiedCondTightCeiling dep lookahead c u adaptTime ermWindow θ (μ θ) :=
  cond_avgExpectedCost_le_tight_core dep lookahead c hu0 hu ha ermWindow
    (unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow)
    (unifiedHardLatencyCap_pos dep lookahead c u ha.le ermWindow).le
    (unifiedSolution_syncCost_le_tight dep lookahead c u ha.le ermWindow)
    (unifiedSolution_latencyCost_le dep lookahead c u ha.le ermWindow)
    (unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow)
    S μ hμ0 hmute

/-- **Tight per-`θ` conditional cost bound for `unifiedSolution` (local deployments).** -/
theorem unifiedSolution_cond_avgExpectedCost_le_local_tight_ae [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ)
    (hlocal : ∀ r : Fin R, dep.host r = dep.sender) (S : Set (HyperSpace H R))
    (μ : HyperSpace H R → ℝ) (hμ0 : ∀ θ ∈ S, 0 ≤ μ θ)
    (hmute : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      longRun (fun T => ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (Sample.buildWorld θ ω dep) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂dynMeasure)
      ≤ ENNReal.ofReal (μ θ * (dep.rate * Real.exp maxClockLogRate))) :
    ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
          dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
        ≤ unifiedCondLocalTightCeiling dep lookahead c u adaptTime ermWindow θ (μ θ) :=
  cond_avgExpectedCost_le_tight_core dep lookahead c hu0 hu ha ermWindow
    (unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow)
    (unifiedLocalHardLatencyCap_pos dep lookahead c u adaptTime ermWindow).le
    (unifiedSolution_local_syncCost_le_tight dep lookahead c u ha.le ermWindow hlocal)
    (unifiedSolution_local_latencyCost_le dep lookahead c u ha.le ermWindow hlocal)
    (unifiedSolution_local_trackingCost_le dep lookahead c u ha.le ermWindow hlocal)
    S μ hμ0 hmute

/-- **Tight per-`θ` conditional optimality & silence refutation against the strictly positive
per-`θ` Bayes oracle floor `0 < unifiedCondRxFloor dep c θ < ⊤` (local deployments):**
upgrades `unifiedSolution_cond_nonTrivial_optimal_posFloor_refutes_silence` with the anti-windup
`unifiedCondTightRoughRate`, `2 * muted` missed-sample bound, and exact `2 * (R - 1) / R` sync
bound so all 6 weights (including `c.roughness > 0`) stay physically tight. -/
theorem unifiedSolution_cond_nonTrivial_local_tight_refutes_silence [DecidableEq H] [Fintype H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) (hR : 0 < R) (hm : 0 < c.missed)
    (hlocal : ∀ r : Fin R, dep.host r = dep.sender)
    (S : Set (HyperSpace H R)) (hS_pos : 0 < hyperMeasure S)
    (μ : HyperSpace H R → ℝ) (hμ0 : ∀ θ ∈ S, 0 ≤ μ θ)
    (hmute : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      longRun (fun T => ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs
          (fun r k => if (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (Sample.buildWorld θ ω dep) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        ∂dynMeasure)
      ≤ ENNReal.ofReal (μ θ * (dep.rate * Real.exp maxClockLogRate)))
    (h2lt : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∈ S →
      2 * unifiedCondLocalTightCeiling dep lookahead c u adaptTime ermWindow θ (μ θ)
          - unifiedCondRxFloor dep c θ
        < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    let U : HyperSpace H R → ℝ≥0∞ :=
      fun θ => unifiedCondLocalTightCeiling dep lookahead c u adaptTime ermWindow θ (μ θ)
    let F := unifiedCondRxFloor dep c
    (∀ᵐ θ : HyperSpace H R ∂hyperMeasure, 0 < F θ ∧ F θ < ⊤ ∧ U θ - F θ < U θ)
      ∧ UnifiedConditionalOptimalWithin dep lookahead c u S (fun θ => U θ - F θ)
          (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ∧ ¬ UnifiedConditionalOptimalWithin dep lookahead c u S (fun θ => U θ - F θ)
          (CodedSolution.silence : CodedSolution H R Unit) := by
  intro U F
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  have hcmp := unifiedSolution_unifiedCompared dep lookahead c hu0 ha ermWindow
  have hU := unifiedSolution_cond_avgExpectedCost_le_local_tight_ae dep lookahead c hu0 hu ha
    ermWindow hlocal S μ hμ0 hmute
  have hpos_ae := unifiedCondRxFloor_pos_ae dep hR hm
  have hpos : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, 0 < F θ ∧ F θ < ⊤ ∧ U θ - F θ < U θ := by
    filter_upwards [hpos_ae] with θ hFpos
    have hFtop : F θ < ⊤ := unifiedCondRxFloor_lt_top dep c θ
    have hUpos : 0 < U θ :=
      unifiedCondLocalTightCeiling_pos dep lookahead hm hu0 adaptTime ermWindow θ (μ θ)
    have hUtop : U θ < ⊤ :=
      unifiedCondLocalTightCeiling_lt_top dep lookahead c u adaptTime ermWindow θ (μ θ)
    exact ⟨hFpos, hFtop, ENNReal.sub_lt_self hUtop.ne hUpos.ne' hFpos.ne'⟩
  have hopt : UnifiedConditionalOptimalWithin dep lookahead c u S (fun θ => U θ - F θ) σ :=
    unifiedConditionalOptimalWithin_of_bounds dep lookahead c u hcmp hU
      (fun _ τ _ => Eventually.of_forall fun θ _ =>
        unifiedCondRxFloor_le_leastExpectedCost dep lookahead c θ τ)
      (fun θ _ => le_add_tsub)
  refine ⟨hpos, hopt, fun hsil => ?_⟩
  have hle_ae := hsil.2 (Msg H R ℝ) σ hcmp
  have hcomb : ∀ᵐ θ : HyperSpace H R ∂hyperMeasure, θ ∉ S := by
    filter_upwards [hU, h2lt, hle_ae] with θ hU_θ h2lt_θ hle_θ hθS
    have hsf : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
        ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
            dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c :=
      (unified_cond_silence_leastExpectedCost_ge dep lookahead c hR θ).trans
        (CodedSolution.leastExpectedCost_le_avgExpectedCost _)
    have hσ_least : σ.leastExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep)
        lookahead c ≤ U θ :=
      (CodedSolution.leastExpectedCost_le_avgExpectedCost _).trans (hU_θ hθS)
    have hF_le_U : F θ ≤ U θ :=
      (unifiedCondRxFloor_le_leastExpectedCost dep lookahead c θ σ).trans hσ_least
    have hsum_eq : U θ + (U θ - F θ) = 2 * U θ - F θ := by
      have hU_top : U θ ≠ ⊤ :=
        (unifiedCondLocalTightCeiling_lt_top dep lookahead c u adaptTime ermWindow θ (μ θ)).ne
      have hF_top : F θ ≠ ⊤ := (unifiedCondRxFloor_lt_top dep c θ).ne
      have h2U_top : 2 * U θ ≠ ⊤ := ENNReal.mul_ne_top (by simp) hU_top
      have hUF_le : F θ ≤ 2 * U θ :=
        hF_le_U.trans (by rw [two_mul]; exact le_self_add)
      exact (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.add_ne_top.mpr ⟨hU_top, ENNReal.sub_ne_top hU_top⟩)
        (ENNReal.sub_ne_top h2U_top)).mp (by
        rw [ENNReal.toReal_add hU_top (ENNReal.sub_ne_top hU_top),
          ENNReal.toReal_sub_of_le hF_le_U hU_top,
          ENNReal.toReal_sub_of_le hUF_le h2U_top,
          ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
        ring)
    have h2 : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
        ≤ 2 * U θ - F θ :=
      calc ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
          ≤ (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost
              dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c := hsf
        _ ≤ σ.leastExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep)
              lookahead c + (U θ - F θ) := hle_θ hθS
        _ ≤ U θ + (U θ - F θ) := add_le_add hσ_least le_rfl
        _ = 2 * U θ - F θ := hsum_eq
    exact not_lt_of_ge h2 (h2lt_θ hθS)
  have hS_zero : hyperMeasure S = 0 := by
    have h := ae_iff.mp hcomb
    simpa only [not_not, Set.ofPred_mem_eq] using h
  exact hS_pos.ne' hS_zero

end TightConditionalOptimality

/-! ## Section 5: Tight Finite-Horizon Poisson-Restart Ceiling & Silence Separation -/

section TightLocalRestarts

private theorem sep_lintegral_finsetSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem sep_gOut_weighted_lintegral_le [DecidableEq H] (dep : Deployment H R)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) {T : Time} (hT : 0 ≤ T) :
    let rOut := dep.rate * Real.exp maxClockLogRate
    let gOut : DynSpace H R → ℝ≥0∞ := fun ω =>
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (T
        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
    let C12 : ℝ := c1 + c2 * ((R : ℝ) / 10 ^ 10)
    (∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ≤ gOut p.2)
    ∧ Measurable (fun p : UnifiedSpace H R =>
        (ENNReal.ofReal c1 + ENNReal.ofReal c2
          * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut p.2)
    ∧ ∫⁻ p : UnifiedSpace H R,
        (ENNReal.ofReal c1 + ENNReal.ofReal c2
          * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut p.2
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (C12 * rOut) * ENNReal.ofReal T
        + ENNReal.ofReal C12 * ENNReal.ofReal (10 * rOut + 1) := by
  intro rOut gOut C12
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hC12_nn : 0 ≤ C12 := add_nonneg hc1 (mul_nonneg hc2 (by positivity))
  have hgOut_m : Measurable gOut := by
    dsimp only [gOut]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (T
      + max 0 (-(10 * ω (.devStartG (dep.device r))))) + 1)
    fun_prop
  have hlip_m : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) := by
    unfold maxDevWanderLipSq devWanderLip hostWanderLip ownDevWanderLip
      PathSample.hostWanderAmp PathSample.hostWanderTime
      PathSample.devWanderAmp PathSample.devWanderTime PathSample.logNorm
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun r _ => ?_)
    have hmh : ∀ h : H, Measurable fun θ : HyperSpace H R =>
        ∑ k : Fin 2, 2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
          / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
            + (2 / 5) * θ (.hostWanderTimeG h k)) := fun h =>
      Finset.measurable_sum Finset.univ fun k _ => by fun_prop
    have hmd : ∀ x : Option (Fin R), Measurable fun θ : HyperSpace H R =>
        ∑ k : Fin 2, 2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
          / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
            + (2 / 5) * θ (.devWanderTimeG x k)) := fun x =>
      Finset.measurable_sum Finset.univ fun k _ => by fun_prop
    exact (((hmh _).add (hmd _)).add ((hmh _).add (hmd _))).pow_const 2
  have hm_prod : Measurable fun p : UnifiedSpace H R =>
      (ENNReal.ofReal c1 + ENNReal.ofReal c2
        * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut p.2 :=
    (measurable_const.add (measurable_const.mul (hlip_m.comp measurable_fst))).mul
      (hgOut_m.comp measurable_snd)
  have hge : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ≤ gOut p.2 := fun p => by
    by_cases hR : R = 0
    · subst hR; simp [World.accruedOutputs, gOut]
    · unfold World.accruedOutputs; dsimp only [gOut]; gcongr with r _
      exact unifiedWorld_outCount_le dep p r hT
  refine ⟨hge, hm_prod, ?_⟩
  by_cases hR : R = 0
  · subst hR; simp [gOut]
  · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
    have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hgOut_int : ∫⁻ ω : DynSpace H R, gOut ω ∂dynMeasure
        ≤ ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1) := by
      dsimp only [gOut]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
        sep_lintegral_finsetSum Finset.univ fun r _ => by
          change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (T
            + max 0 (-(10 * ω (.devStartG (dep.device r))))) + 1)
          fun_prop]
      have hper : ∀ r : Fin R,
          ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (T
            + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1) ∂dynMeasure
          ≤ ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1) := fun r => by
        have hrew : ∀ ω : DynSpace H R,
            ENNReal.ofReal (rOut * (T
              + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
            = ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal 1
              + ENNReal.ofReal rOut * ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := fun ω => by
          have h1 : rOut * (T
                + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
              = rOut * T + 1
                + rOut * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by ring
          rw [h1, ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
            ENNReal.ofReal_add (mul_nonneg hrOut_nn hT) zero_le_one,
            ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn]
        simp_rw [hrew]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal 1
              + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) ∂dynMeasure
            ≤ ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal 1
              + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
          _ = ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1) := by
                have hm : ENNReal.ofReal rOut * ENNReal.ofReal 10 = ENNReal.ofReal (10 * rOut) := by
                  rw [← ENNReal.ofReal_mul hrOut_nn]; congr 1; ring
                rw [add_assoc, hm, ← ENNReal.ofReal_add zero_le_one (by linarith)]
                congr 2; ring
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, _ ∂dynMeasure
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
              (ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1)) := by
              gcongr with r _; exact hper r
        _ = ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
    have hθ_int : ∫⁻ θ : HyperSpace H R,
          (ENNReal.ofReal c1 + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) ∂hyperMeasure
        ≤ ENNReal.ofReal C12 := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ∫⁻ θ, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂hyperMeasure
          ≤ ENNReal.ofReal c1 + ENNReal.ofReal c2 * ENNReal.ofReal ((R : ℝ) / 10 ^ 10) := by
              gcongr; exact lintegral_maxDevWanderLipSq_le dep
        _ = ENNReal.ofReal C12 := by
              rw [← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_add hc1 (by positivity)]
    unfold unifiedMeasure
    rw [MeasureTheory.lintegral_prod _ hm_prod.aemeasurable]
    have hfac : ∀ θ : HyperSpace H R,
        ∫⁻ ω : DynSpace H R,
            (ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) * gOut ω ∂dynMeasure
          ≤ (ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
            * (ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1)) := by
      intro θ
      rw [lintegral_const_mul' _ _ (ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)]
      gcongr
    calc ∫⁻ θ, ∫⁻ ω, _ ∂dynMeasure ∂hyperMeasure
        ≤ ∫⁻ θ, (ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
            * (ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1))
            ∂hyperMeasure := lintegral_mono hfac
      _ = (∫⁻ θ, (ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) ∂hyperMeasure)
            * (ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1)) :=
          lintegral_mul_const _ (measurable_const.add (measurable_const.mul hlip_m))
      _ ≤ ENNReal.ofReal C12
            * (ENNReal.ofReal rOut * ENNReal.ofReal T + ENNReal.ofReal (10 * rOut + 1)) := by
          gcongr
      _ = ENNReal.ofReal (C12 * rOut) * ENNReal.ofReal T
            + ENNReal.ofReal C12 * ENNReal.ofReal (10 * rOut + 1) := by
          rw [mul_add, ← mul_assoc, ENNReal.ofReal_mul hC12_nn]

/-- **Tight finite-horizon linear expected accrued cost bound for `unifiedSolution` on local
`UnifiedWorld`:** uses the anti-windup roughness ceiling, exact pair-count sync bound, tight
`2 * muted` missed-sample bound, and linear muted-sample expectation (`1 / 16` rate) to prove
`∫⁻ p, accruedCost T ≤ B + unifiedLocalTightCeiling ... (1 / 16) * T` for a finite transient
`B < ⊤` independent of `T`. -/
theorem unifiedSolution_local_tight_accruedCost_lintegral_le [Fintype H] [DecidableEq H]
    {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u adaptTime : ℝ} {ermWindow : ℕ}
    (hC : LocalPlayContract dep lookahead u) (hw : LocalWeightOk c) (ha : 0 < adaptTime) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ T : Time, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedCost
          ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
            (unifiedWorld dep p) lookahead) c T
        ∂unifiedMeasure
      ≤ B + unifiedLocalTightCeiling dep lookahead c u adaptTime ermWindow (1 / 16)
          * ENNReal.ofReal T := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set L := unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow
  set Lg := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set rOut := dep.rate * Real.exp maxClockLogRate
  set s0 := Real.exp maxClockLogRate / dep.rate
  set cp := unifiedContPaceCap dep lookahead c u adaptTime ermWindow
  set c1 : ℝ := 2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2
  set c2 : ℝ := 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate
  set cJ : ℝ := unifiedJumpRoughCap dep u
  set C12 : ℝ := c1 + c2 * ((R : ℝ) / 10 ^ 10)
  set α : ℝ := Real.exp (2 * maxClockLogRate) - 1 + u
  set Cmiss : ℝ := 1 + rOut * (Lg + s0)
  have hu0 : 0 ≤ u := hC.hu_nonneg
  have hu2 : u ≤ 1 / 2 := by linarith [hC.hu_le]
  have hu1 : u < 1 := by linarith [hC.hu_le]
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hs0_nn : 0 ≤ s0 := div_nonneg (Real.exp_pos _).le dep.rate_pos.le
  have hc1_nn : 0 ≤ c1 := by have hrp := dep.rate_pos; dsimp only [c1]; positivity
  have hc2_nn : 0 ≤ c2 := by have hrp := dep.rate_pos; dsimp only [c2]; positivity
  have hC12_nn : 0 ≤ C12 := add_nonneg hc1_nn (mul_nonneg hc2_nn (by positivity))
  have hcJ_nn : 0 ≤ cJ := by
    dsimp only [cJ]; unfold unifiedJumpRoughCap
    exact mul_nonneg (mul_nonneg (sq_nonneg _) dep.rate_pos.le) (Real.exp_pos _).le
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
  obtain ⟨Cmute, hCmute_top, hmute_int⟩ :=
    unifiedSolution_local_muted_lintegral_le (c := c) (ermWindow := ermWindow) hC hw ha
  set Amute : ℝ≥0∞ := (c.roughness : ℝ≥0∞) * ENNReal.ofReal cJ
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal 2 + (c.discontinuities : ℝ≥0∞)
  have hAmute_ne : Amute ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩, ENNReal.coe_ne_top⟩
  set B : ℝ≥0∞ :=
    ((c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
      + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
      + (c.tracking : ℝ≥0∞)
          * (ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment))
      * ENNReal.ofReal s0
    + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal C12 * ENNReal.ofReal (10 * rOut + 1)
        + ENNReal.ofReal (2 * cJ))
    + (c.missed : ℝ≥0∞) * (ENNReal.ofReal α * ENNReal.ofReal (10 * rOut + 1)
        + ENNReal.ofReal Cmiss)
    + (c.discontinuities : ℝ≥0∞)
    + Amute * Cmute
  have hB_top : B < ⊤ := by
    dsimp only [B]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, ENNReal.coe_lt_top⟩,
      ENNReal.mul_lt_top hAmute_ne.lt_top hCmute_top⟩
    · refine ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩)
        ENNReal.ofReal_lt_top
      · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
      · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
      · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
          (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
          ENNReal.ofReal_lt_top⟩)
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
          ENNReal.ofReal_lt_top⟩)
  refine ⟨B, hB_top, fun T hT => ?_⟩
  set gOut : DynSpace H R → ℝ≥0∞ := fun ω =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (T
      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
  obtain ⟨hgOut_ge, hm_roughW, hint_roughW⟩ := sep_gOut_weighted_lintegral_le dep hc1_nn hc2_nn hT
  obtain ⟨_, hm_missW, hint_missW⟩ := sep_gOut_weighted_lintegral_le dep hα_nn le_rfl hT
  have hmissW_simp : (fun p : UnifiedSpace H R =>
        (ENNReal.ofReal α + ENNReal.ofReal 0
          * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut p.2)
      = fun p : UnifiedSpace H R => ENNReal.ofReal α * gOut p.2 :=
    funext fun p => by simp
  have hm_tgt : Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T := by
    unfold World.accruedFrames
    have hts : (fun p : UnifiedSpace H R =>
          ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
            ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)
              * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                - (unifiedWorld dep p).source.capture n) else 0)
        = fun p => ⨆ s : Finset ℕ, ∑ n ∈ s,
            if (unifiedWorld dep p).source.capture n < T then
              ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)
                * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
                  - (unifiedWorld dep p).source.capture n) else 0 :=
      funext fun _ => tsum_eq_iSup_sum
    rw [hts]
    refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
    refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).capture n)
      measurable_const) ?_ measurable_const
    exact (((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.mul
      ((((unifiedWorld_measurableWorld dep).capture (n + 1)).sub
        ((unifiedWorld_measurableWorld dep).capture n)).ennreal_ofReal)
  set A0 : ℝ≥0∞ :=
    ((c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
      + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
      + (c.tracking : ℝ≥0∞) * ENNReal.ofReal (2 * L ^ 2)) * ENNReal.ofReal (T + s0)
    + (c.roughness : ℝ≥0∞) * ENNReal.ofReal (2 * cJ)
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal Cmiss
    + (c.discontinuities : ℝ≥0∞)
  set A1 : ℝ≥0∞ := (c.tracking : ℝ≥0∞) * ENNReal.ofReal 2
  set Fleft : UnifiedSpace H R → ℝ≥0∞ := fun p =>
    A0
    + A1 * (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T
    + (c.roughness : ℝ≥0∞) * ((ENNReal.ofReal c1 + ENNReal.ofReal c2
        * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut p.2)
    + (c.missed : ℝ≥0∞) * (ENNReal.ofReal α * gOut p.2)
  have hm_Fleft : Measurable Fleft := by
    dsimp only [Fleft]
    have hm_m : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal α * gOut p.2 := by
      dsimp only [gOut] at hmissW_simp ⊢
      rwa [hmissW_simp] at hm_missW
    exact (((measurable_const.add (measurable_const.mul hm_tgt)).add
      (measurable_const.mul hm_roughW)).add (measurable_const.mul hm_m))
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
      ≤ Fleft p + Amute * (unifiedWorld dep p).accruedOutputs
          (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
            then (1 : ℝ≥0∞) else 0) T := by
    intro p; set w := unifiedWorld dep p; set plays := σ.plays w lookahead
    have hsync : w.accruedFrames (w.syncCost plays) T
        ≤ ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) * ENNReal.ofReal (T + s0) := by
      unfold World.accruedFrames
      calc ∑' n, (if w.source.capture n < T then w.syncCost plays n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          ≤ ∑' n, ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
              * (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              tsum_le_tsum fun n => by
                split_ifs
                · gcongr
                  exact unifiedSolution_local_syncCost_le_tight dep lookahead c u ha.le ermWindow
                    hC.hlocal p n
                · simp
        _ = ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2)
              * ∑' n, (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              ENNReal.tsum_mul_left
        _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
    have hlat : w.accruedFrames (w.latencyCost plays) T
        ≤ ENNReal.ofReal L * ENNReal.ofReal (T + s0) := by
      unfold World.accruedFrames
      calc ∑' n, (if w.source.capture n < T then w.latencyCost plays n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          ≤ ∑' n, ENNReal.ofReal L * (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              tsum_le_tsum fun n => by
                split_ifs
                · gcongr
                  exact unifiedSolution_local_latencyCost_le dep lookahead c u ha.le ermWindow
                    hC.hlocal p n
                · simp
        _ = ENNReal.ofReal L * ∑' n, (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              ENNReal.tsum_mul_left
        _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
    have htrk : w.accruedFrames (w.trackingCost plays) T
        ≤ ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (T + s0)
          + ENNReal.ofReal 2 * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T := by
      unfold World.accruedFrames
      calc ∑' n, (if w.source.capture n < T then w.trackingCost plays n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          ≤ ∑' n, (ENNReal.ofReal (2 * L ^ 2) * (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
              + ENNReal.ofReal 2 * (if w.source.capture n < T then
                ENNReal.ofReal ((w.target n) ^ 2)
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)) :=
              tsum_le_tsum fun n => by
                split_ifs
                · calc w.trackingCost plays n
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                      ≤ (ENNReal.ofReal (2 * L ^ 2)
                          + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2))
                        * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
                          gcongr
                          exact unifiedSolution_local_trackingCost_le dep lookahead c u ha.le
                            ermWindow hC.hlocal p n
                    _ = _ := by rw [add_mul, mul_assoc]
                · simp
        _ = ENNReal.ofReal (2 * L ^ 2) * ∑' n, (if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal 2 * ∑' n, (if w.source.capture n < T then
                ENNReal.ofReal ((w.target n) ^ 2)
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
              rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
    have hdisc := unifiedSolution_accruedOutputs_disc_le dep lookahead c hu0 hu1 adaptTime
      ermWindow p hT
    have hrough : w.accruedOutputs (w.roughnessCost plays) T
        ≤ (ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut p.2
          + ENNReal.ofReal cJ * w.accruedOutputs
              (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
          + ENNReal.ofReal (2 * cJ) := by
      have hcont : ∀ (r : Fin R) (k : ℕ) (x y : ℝ),
          plays r k = some x → plays r (k + 1) = some y → x < y ∧ y < x + 2 :=
        fun r k x y hx hy => by
          have h := abs_le.mp (unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow
            w lookahead r hx hy)
          exact ⟨by linarith, by linarith⟩
      have hsplit := unifiedWorld_accruedOutputs_roughness_split_le dep p hu0 hu1
        (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
        hcont (fun r k x hx => codedSolution_plays_nonneg σ w lookahead r k hx) T
      have hpc_le : w.accruedOutputs (paceChangeSq plays) T
          ≤ ENNReal.ofReal (cp ^ 2) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
        unfold World.accruedOutputs
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (cp ^ 2)), mul_assoc]
        gcongr; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k => ?_
        split_ifs
        · rw [mul_one]; unfold paceChangeSq
          cases hx : plays r k with
          | none => exact zero_le
          | some x =>
              cases hy : plays r (k + 1) with
              | none => exact zero_le
              | some y =>
                  cases hz : plays r (k + 2) with
                  | none => exact zero_le
                  | some z =>
                      refine ENNReal.ofReal_le_ofReal ?_
                      rw [← sq_abs ((z - y) - (y - x))]
                      exact pow_le_pow_left₀ (abs_nonneg _)
                        (unifiedSolution_cont_paceChange_le dep lookahead c hu0 ha ermWindow p r
                          hx hy hz) 2
        · simp
      have h1 : ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
            * w.accruedOutputs (paceChangeSq plays) T ≤ ENNReal.ofReal c1 * gOut p.2 := by
        calc _ ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
              * (ENNReal.ofReal (cp ^ 2) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T) := by gcongr
          _ = ENNReal.ofReal c1 * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
              have hrp := dep.rate_pos
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal c1 * gOut p.2 := by gcongr; exact hgOut_ge p
      have h2 : ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
              * maxDevWanderLipSq dep (extractHyper p.1) / dep.rate)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
          ≤ ENNReal.ofReal c2 * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * gOut p.2 := by
        have heq : 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
              * maxDevWanderLipSq dep (extractHyper p.1) / dep.rate
            = c2 * maxDevWanderLipSq dep (extractHyper p.1) := by dsimp only [c2]; ring
        rw [heq, ENNReal.ofReal_mul hc2_nn]; gcongr; exact hgOut_ge p
      have h3 : ENNReal.ofReal cJ
            * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1)
          ≤ ENNReal.ofReal cJ * w.accruedOutputs
              (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
            + ENNReal.ofReal (2 * cJ) := by
        have hd2 : w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1
            ≤ w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 2 := by
          calc _ ≤ (w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 1)
                + 1 := add_le_add hdisc le_rfl
            _ = _ := by rw [add_assoc]; norm_num
        calc _ ≤ ENNReal.ofReal cJ * (w.accruedOutputs
                (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 2) := by gcongr
          _ = ENNReal.ofReal cJ * w.accruedOutputs
                (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
              + ENNReal.ofReal (2 * cJ) := by
              rw [mul_add, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
                mul_comm (ENNReal.ofReal cJ) 2]
      calc w.accruedOutputs (w.roughnessCost plays) T
          ≤ _ := hsplit
        _ ≤ ENNReal.ofReal c1 * gOut p.2
            + ENNReal.ofReal c2 * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
              * gOut p.2
            + (ENNReal.ofReal cJ * w.accruedOutputs
                (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
              + ENNReal.ofReal (2 * cJ)) := add_le_add (add_le_add h1 h2) h3
        _ = _ := by ring
    have hmiss : w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        ≤ ENNReal.ofReal α * gOut p.2
          + ENNReal.ofReal 2 * w.accruedOutputs
              (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
          + ENNReal.ofReal Cmiss :=
      (unifiedSolution_accruedOutputs_missed_le_tight dep lookahead c hu0 hu2 ha.le ermWindow p
        hT).trans (by gcongr; exact hgOut_ge p)
    unfold World.accruedCost
    calc (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
          + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
          + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
          + (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays) T
          + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
          + (c.discontinuities : ℝ≥0∞)
              * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
        ≤ (c.sync : ℝ≥0∞)
            * (ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) * ENNReal.ofReal (T + s0))
          + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L * ENNReal.ofReal (T + s0))
          + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (T + s0)
              + ENNReal.ofReal 2 * w.accruedFrames (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T)
          + (c.roughness : ℝ≥0∞) * ((ENNReal.ofReal c1 + ENNReal.ofReal c2
                * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut p.2
              + ENNReal.ofReal cJ * w.accruedOutputs
                  (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
              + ENNReal.ofReal (2 * cJ))
          + (c.missed : ℝ≥0∞) * (ENNReal.ofReal α * gOut p.2
              + ENNReal.ofReal 2 * w.accruedOutputs
                  (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
              + ENNReal.ofReal Cmiss)
          + (c.discontinuities : ℝ≥0∞) * (w.accruedOutputs
              (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 1) := by gcongr
      _ = Fleft p + Amute * w.accruedOutputs
            (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T := by
          dsimp only [Fleft, A0, A1, Amute]; ring
  have hmissW_int : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal α * gOut p.2 ∂unifiedMeasure
      ≤ ENNReal.ofReal (α * rOut) * ENNReal.ofReal T
        + ENNReal.ofReal α * ENNReal.ofReal (10 * rOut + 1) := by
    dsimp only [gOut] at hmissW_simp ⊢
    rw [hmissW_simp] at hint_missW
    simpa only [zero_mul, add_zero] using hint_missW
  have hA1_ne : A1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hm01 : Measurable fun p : UnifiedSpace H R =>
      A0 + A1 * (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T :=
    measurable_const.add (measurable_const.mul hm_tgt)
  have hm012 : Measurable fun p : UnifiedSpace H R =>
      A0 + A1 * (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T
        + (c.roughness : ℝ≥0∞) * ((ENNReal.ofReal c1 + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut p.2) :=
    hm01.add (measurable_const.mul hm_roughW)
  have hrough_eq : ENNReal.ofReal (C12 * rOut)
        + ENNReal.ofReal cJ * ENNReal.ofReal ((1 / 16 : ℝ) * rOut)
      = ENNReal.ofReal (unifiedTightRoughRate dep lookahead c u adaptTime ermWindow (1 / 16)) := by
    rw [← ENNReal.ofReal_mul hcJ_nn,
      ← ENNReal.ofReal_add (mul_nonneg hC12_nn hrOut_nn)
        (mul_nonneg hcJ_nn (mul_nonneg (by norm_num) hrOut_nn))]
    congr 1; unfold unifiedTightRoughRate; dsimp only [C12, c1, c2, cJ, cp, rOut]; ring
  have hspan_add : ENNReal.ofReal (T + s0) = ENNReal.ofReal T + ENNReal.ofReal s0 :=
    ENNReal.ofReal_add hT hs0_nn
  calc ∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
          ∂unifiedMeasure
      ≤ ∫⁻ p, (Fleft p + Amute * (unifiedWorld dep p).accruedOutputs
          (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
            then (1 : ℝ≥0∞) else 0) T) ∂unifiedMeasure := lintegral_mono hpt
    _ = (∫⁻ p, Fleft p ∂unifiedMeasure)
          + Amute * ∫⁻ p, (unifiedWorld dep p).accruedOutputs
              (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                then (1 : ℝ≥0∞) else 0) T ∂unifiedMeasure := by
          rw [lintegral_add_left hm_Fleft, lintegral_const_mul' _ _ hAmute_ne]
    _ = A0 + A1 * ∫⁻ p, (unifiedWorld dep p).accruedFrames
            (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T ∂unifiedMeasure
          + (c.roughness : ℝ≥0∞) * ∫⁻ p, ((ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut p.2)
              ∂unifiedMeasure
          + (c.missed : ℝ≥0∞) * ∫⁻ p, (ENNReal.ofReal α * gOut p.2) ∂unifiedMeasure
          + Amute * ∫⁻ p, (unifiedWorld dep p).accruedOutputs
              (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none
                then (1 : ℝ≥0∞) else 0) T ∂unifiedMeasure := by
          dsimp only [Fleft]
          rw [lintegral_add_left hm012, lintegral_add_left hm01,
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ hA1_ne,
            lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ A0 + A1 * (ENNReal.ofReal unifiedTargetSqMoment * ENNReal.ofReal (T + s0))
          + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (C12 * rOut) * ENNReal.ofReal T
              + ENNReal.ofReal C12 * ENNReal.ofReal (10 * rOut + 1))
          + (c.missed : ℝ≥0∞) * (ENNReal.ofReal (α * rOut) * ENNReal.ofReal T
              + ENNReal.ofReal α * ENNReal.ofReal (10 * rOut + 1))
          + Amute * (ENNReal.ofReal ((1 / 16 : ℝ) * rOut) * ENNReal.ofReal T + Cmute) := by
          refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) ?_
          · exact mul_le_mul_right (unifiedWorld_accruedFrames_target_sq_lintegral_le dep T) _
          · exact mul_le_mul_right hint_roughW _
          · exact mul_le_mul_right hmissW_int _
          · exact mul_le_mul_right (hmute_int T hT) _
    _ = B + unifiedLocalTightCeiling dep lookahead c u adaptTime ermWindow (1 / 16)
          * ENNReal.ofReal T := by
          unfold unifiedLocalTightCeiling
          dsimp only [B, A0, A1, Amute]
          rw [← hrough_eq, hspan_add]
          dsimp only [L, rOut, s0, α]
          ring

/-- **Tight Poisson-restart expected cost bound for `unifiedSolution` on local `UnifiedWorld`:**
for every restart rate `lam > 0`, `codedRestartExpectedCost ≤ unifiedLocalTightCeiling ... (1 / 16)
+ lam * B` for a finite startup transient `B < ⊤`. -/
theorem unifiedSolution_local_tight_restartExpectedCost_le [Fintype H] [DecidableEq H]
    {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u adaptTime : ℝ} {ermWindow : ℕ}
    (hC : LocalPlayContract dep lookahead u) (hw : LocalWeightOk c) (ha : 0 < adaptTime) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {lam : ℝ}, 0 < lam →
      codedRestartExpectedCost dep lookahead c lam
          (unifiedSolution dep lookahead c u adaptTime ermWindow)
        ≤ unifiedLocalTightCeiling dep lookahead c u adaptTime ermWindow (1 / 16)
          + ENNReal.ofReal lam * B := by
  obtain ⟨B, hB_top, hlin⟩ := unifiedSolution_local_tight_accruedCost_lintegral_le hC hw ha
  exact ⟨B, hB_top, fun hlam =>
    codedRestartExpectedCost_le_of_expected_bound dep lookahead c hlam
      (unifiedSolution dep lookahead c u adaptTime ermWindow)
      (unifiedSolution_unifiedCompared dep lookahead c hC.hu_nonneg ha ermWindow)
      fun _ ht => hlin _ ht.le⟩

/-- **Tight small-restart-rate limit (`lam → 0⁺`) on local `UnifiedWorld`:** as the Poisson
restart rate vanishes, `codedRestartExpectedCost` converges to at most
`unifiedLocalTightCeiling ... (1 / 16)`. -/
theorem unifiedSolution_local_tight_limsup_restartExpectedCost_le [Fintype H] [DecidableEq H]
    {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u adaptTime : ℝ} {ermWindow : ℕ}
    (hC : LocalPlayContract dep lookahead u) (hw : LocalWeightOk c) (ha : 0 < adaptTime) :
    Filter.limsup
      (fun lam : ℝ => codedRestartExpectedCost dep lookahead c lam
        (unifiedSolution dep lookahead c u adaptTime ermWindow))
      (nhdsWithin 0 (Set.Ioi 0))
      ≤ unifiedLocalTightCeiling dep lookahead c u adaptTime ermWindow (1 / 16) := by
  set C := unifiedLocalTightCeiling dep lookahead c u adaptTime ermWindow (1 / 16)
  obtain ⟨B, hB_top, hrest⟩ := unifiedSolution_local_tight_restartExpectedCost_le hC hw ha
  have hbound : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      codedRestartExpectedCost dep lookahead c lam
        (unifiedSolution dep lookahead c u adaptTime ermWindow)
      ≤ C + ENNReal.ofReal lam * B := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact hrest hlam
  have htend : Tendsto (fun lam : ℝ => C + ENNReal.ofReal lam * B)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds C) := by
    have hmul : Tendsto (fun lam : ℝ => ENNReal.ofReal lam * B) (nhds (0 : ℝ)) (nhds (0 * B)) := by
      have h0 : Tendsto (fun lam : ℝ => ENNReal.ofReal lam) (nhds (0 : ℝ)) (nhds 0) := by
        simpa [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto (0 : ℝ)
      exact ENNReal.Tendsto.mul_const h0 (Or.inr hB_top.ne)
    rw [zero_mul] at hmul
    have hadd : Tendsto (fun lam : ℝ => C + ENNReal.ofReal lam * B)
        (nhds (0 : ℝ)) (nhds (C + 0)) := tendsto_const_nhds.add hmul
    rw [add_zero] at hadd
    exact hadd.mono_left nhdsWithin_le_nhds
  calc Filter.limsup
        (fun lam : ℝ => codedRestartExpectedCost dep lookahead c lam
          (unifiedSolution dep lookahead c u adaptTime ermWindow))
        (nhdsWithin 0 (Set.Ioi 0))
      ≤ Filter.limsup (fun lam : ℝ => C + ENNReal.ofReal lam * B)
          (nhdsWithin 0 (Set.Ioi 0)) := Filter.limsup_le_limsup hbound
    _ = C := htend.limsup_eq

/-- **Finite-horizon Poisson-restart separation strictly beating `CodedSolution.silence` on local
`UnifiedWorld`:** whenever `unifiedLocalTightCeiling ... (1 / 16)` lies below the exact `Silence`
floor `c.missed * dep.rate * exp (-maxClockLogRate)`, there is an explicit positive restart rate
threshold `lam₀ > 0` below which `unifiedSolution` strictly beats `CodedSolution.silence` under
finite-horizon Poisson restarts. -/
theorem unifiedSolution_local_restart_strictly_beats_silence [Fintype H] [DecidableEq H]
    {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u adaptTime : ℝ} {ermWindow : ℕ}
    (hC : LocalPlayContract dep lookahead u) (hw : LocalWeightOk c) (ha : 0 < adaptTime)
    (hstrict : unifiedLocalTightCeiling dep lookahead c u adaptTime ermWindow (1 / 16)
      < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      codedRestartExpectedCost dep lookahead c lam
          (unifiedSolution dep lookahead c u adaptTime ermWindow)
        < codedRestartExpectedCost dep lookahead c lam
            (CodedSolution.silence : CodedSolution H R Unit) := by
  set U := unifiedLocalTightCeiling dep lookahead c u adaptTime ermWindow (1 / 16)
  set S := ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))
  obtain ⟨B, hB_top, hrest⟩ := unifiedSolution_local_tight_restartExpectedCost_le hC hw ha
  have hS_ne : S ≠ ⊤ := ENNReal.ofReal_ne_top
  have hU_ne : U ≠ ⊤ := ne_top_of_lt (hstrict.trans hS_ne.lt_top)
  have hU_lt_S : U.toReal < S.toReal := (ENNReal.toReal_lt_toReal hU_ne hS_ne).mpr hstrict
  set lam₀ : ℝ := (S.toReal - U.toReal) / (2 * (B.toReal + 1))
  have hden_pos : 0 < 2 * (B.toReal + 1) := by linarith [ENNReal.toReal_nonneg (a := B)]
  have hlam₀_pos : 0 < lam₀ := div_pos (sub_pos.mpr hU_lt_S) hden_pos
  refine ⟨lam₀, hlam₀_pos, fun {lam} hlam hlam_le => ?_⟩
  have hlt_S : U + ENNReal.ofReal lam * B < S := by
    have hmul_ne : ENNReal.ofReal lam * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_top.ne
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨hU_ne, hmul_ne⟩) hS_ne,
      ENNReal.toReal_add hU_ne hmul_ne, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]
    have hlamB : lam * B.toReal ≤ (S.toReal - U.toReal) / 2 := by
      have h1 : lam * B.toReal ≤ lam₀ * (B.toReal + 1) := by
        have hB1 : B.toReal ≤ B.toReal + 1 := by linarith
        exact mul_le_mul hlam_le hB1 ENNReal.toReal_nonneg hlam₀_pos.le
      have h2 : lam₀ * (B.toReal + 1) = (S.toReal - U.toReal) / 2 := by
        dsimp only [lam₀]; field_simp [show B.toReal + 1 ≠ 0 by linarith]
      linarith
    linarith
  exact lt_of_le_of_lt (hrest hlam)
    (lt_of_lt_of_le hlt_S (unified_silence_restartExpectedCost_ge dep lookahead c hC.hR hlam))

/-- **Zero-hypothesis all-6-nonzero finite-horizon Poisson-restart separation (`R = 1`):**
on `localAudioWitnessDep` with ALL 6 objective weights strictly positive
(`c = ⟨1, 1 / 5000, 1, 1, 1, 1⟩`), `unifiedSolution` strictly beats `CodedSolution.silence` under
finite-horizon Poisson restarts for every restart rate `0 < lam ≤ lam₀`. -/
theorem exists_local_all6_restart_strictly_beats_silence_singleSpeaker :
    let dep := localAudioWitnessDep
    let lookahead : ℕ+ := ⟨1, by decide⟩
    let c := allSixLocalWeights
    let u : ℝ := 1 / 500
    let σ := unifiedSolution dep lookahead c u 1 1
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      codedRestartExpectedCost dep lookahead c lam σ
        < codedRestartExpectedCost dep lookahead c lam
            (CodedSolution.silence : CodedSolution Unit 1 Unit) := by
  intro dep lookahead c u σ
  have hC : LocalPlayContract dep lookahead u := by
    refine ⟨by decide, fun _ => rfl, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      ?_, ?_, by norm_num, by norm_num⟩ <;> (dsimp [dep, localAudioWitnessDep, lookahead]; norm_num)
  have h2 := unifiedLocalTightCeiling_all6_lt_half_silence dep (by decide) (by decide) rfl
    (fun _ => rfl) (fun _ => rfl) rfl
  have h1 : unifiedLocalTightCeiling dep lookahead c u 1 1 (1 / 16)
      < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) :=
    lt_of_le_of_lt (by rw [two_mul]; exact le_self_add) h2
  exact unifiedSolution_local_restart_strictly_beats_silence hC allSixLocalWeights_ok zero_lt_one h1

/-- **Zero-hypothesis all-6-nonzero finite-horizon Poisson-restart separation (`R = 2`, active
`c.sync = 1`):** on `localTwoSpeakerWitnessDep` with ALL 6 objective weights strictly positive
(`c = ⟨1, 1 / 5000, 1, 1, 1, 1⟩`), `unifiedSolution` strictly beats `CodedSolution.silence` under
finite-horizon Poisson restarts for every restart rate `0 < lam ≤ lam₀`. -/
theorem exists_local_all6_restart_strictly_beats_silence_twoSpeaker :
    let dep := localTwoSpeakerWitnessDep
    let lookahead : ℕ+ := ⟨1, by decide⟩
    let c := allSixLocalWeights
    let u : ℝ := 1 / 500
    let σ := unifiedSolution dep lookahead c u 1 1
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      codedRestartExpectedCost dep lookahead c lam σ
        < codedRestartExpectedCost dep lookahead c lam
            (CodedSolution.silence : CodedSolution Unit 2 Unit) := by
  intro dep lookahead c u σ
  have hC : LocalPlayContract dep lookahead u := by
    refine ⟨by decide, fun _ => rfl, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      ?_, ?_, by norm_num, by norm_num⟩ <;>
      (dsimp [dep, localTwoSpeakerWitnessDep, lookahead]; norm_num)
  have h2 := unifiedLocalTightCeiling_all6_lt_half_silence dep (by decide) (by decide) rfl
    (fun _ => rfl) (fun _ => rfl) rfl
  have h1 : unifiedLocalTightCeiling dep lookahead c u 1 1 (1 / 16)
      < ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) :=
    lt_of_le_of_lt (by rw [two_mul]; exact le_self_add) h2
  exact unifiedSolution_local_restart_strictly_beats_silence hC allSixLocalWeights_ok zero_lt_one h1

end TightLocalRestarts

end Unisono.Solutions.Adaptive.Unified
