/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightDevClosedLoop
public import Unisono.Solutions.Adaptive.UnifiedTightSyncWin
public import Unisono.Solutions.Adaptive.UnifiedTightMoments
public import Unisono.Solutions.Adaptive.UnifiedTightDecomp
public import Unisono.Solutions.Adaptive.UnifiedTightResume

/-!
# Propagation delay and the synchronization decision

The physical RTT ceiling bounds two contributions in opposite directions.
Above it every output is missed. Below it the static split contributes only
its truncated second moment, even if playback depends on the split. Neither
statement assumes that packets arrive or that an eligible receiver plays.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (komatsuTail komatsuCdfHi lintegral_unified_fst)

variable {H : Type} {R : ℕ}

private theorem fraction_real (n : ℤ) (d : ℕ) :
    (sQ n d : ℝ) = (n : ℝ) / (d : ℝ) := rfl

private theorem gaussianRatio_real (c x : ℝ) :
    gaussianRatio Real.pi c x =
      Real.sqrt (2 / Real.pi) * Real.exp (-(x ^ 2 / 2)) / (x + Real.sqrt (x ^ 2 + c)) := by
  unfold gaussianRatio
  rw [pow_two, show (sQ 2 1 : ℝ) = 2 by norm_num [fraction_real]]
  rfl

private theorem le_real (x y : ℝ) : (AlgScalar.le x y = true) ↔ x ≤ y :=
  ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

private theorem normalTailUpper_real (x : ℝ) :
    normalTailUpper Real.pi x = komatsuTail x := by
  unfold normalTailUpper komatsuTail
  simp only [le_real, gaussianRatio_real, fraction_real, Int.cast_ofNat, Nat.cast_one, div_one]
  rfl

private theorem normalCdfUpper_real (x : ℝ) :
    normalCdfUpper Real.pi x = komatsuCdfHi x := by
  unfold normalCdfUpper komatsuCdfHi
  simp only [le_real, gaussianRatio_real, normalTailUpper_real, fraction_real, Int.cast_ofNat,
    Nat.cast_one, div_one]
  rfl

private theorem rttZ_real (b : ℝ) :
    rttZ b = Real.log (1000 * b) / Real.sqrt baseRttLogVar := by
  unfold rttZ rttLogVariance baseRttLogVar
  simp only [fraction_real, Int.cast_ofNat, Nat.cast_ofNat, Nat.cast_one, div_one]
  rfl

private theorem forcedMuteProbUpper_real (b : ℝ) :
    forcedMuteProbUpper Real.pi b = fpBaseRttKomatsu b := by
  unfold forcedMuteProbUpper fpBaseRttKomatsu
  simp only [le_real, normalTailUpper_real, rttZ_real, fraction_real, Int.cast_ofNat,
    Nat.cast_one, div_one]
  rfl

private theorem staticOffsetSqUpper_real (b : ℝ) (hb : 0 < b) :
    staticOffsetSqUpper Real.pi b = (81 / 1600) * fpBaseRttTruncSq b := by
  have h : AlgScalar.le b s0 = false := decide_eq_false (not_le.mpr hb)
  unfold staticOffsetSqUpper fpBaseRttTruncSq
  simp only [h, Bool.false_eq_true, not_le.mpr hb, ↓reduceIte, normalCdfUpper_real, rttZ_real]
  unfold rttLogVariance baseRttLogVar
  rw [pow_two b, show (10 : ℝ) ^ 6 = 1000000 by norm_num]
  simp only [fraction_real, Int.cast_ofNat, Nat.cast_ofNat, Nat.cast_one, div_one]
  rfl

/-- The native evaluator uses the same budget, clock correction and reply lag
as the closed-window invariant. -/
theorem baseRttCeiling_real (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) :
    baseRttCeiling (tightParamsOfDeployment dep la c kn).syncBudget kn.maxReplyLag =
      syncBaseRttGate dep la c kn := by
  unfold baseRttCeiling syncBaseRttGate
  rw [maxClockLogRateK_eq]
  norm_num [fraction_real]
  rfl

variable [DecidableEq H]

theorem tightInGate_iff_rtt (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (r : Fin R) (θ : HyperSpace H R) :
    tightInGate dep la c kn r θ ↔ dep.host r = dep.sender ∨
      PathSample.baseRtt (extractHyper θ) dep.sender (dep.host r) ≤ syncBaseRttGate dep la c kn := by
  unfold tightInGate tightRttFloorH syncBaseRttGate
  rw [Real.exp_neg, sub_le_iff_le_add, inv_mul_le_iff₀ (Real.exp_pos _)]

/-- Paths above the propagation ceiling contribute their actual missedAt
charge at every output. The indicator is zero on all other paths. -/
def forcedMiss (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℝ≥0∞ :=
  if tightInGate dep la c kn r p.1 then 0 else
    (missedAt ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la r) k : ℝ≥0∞)

private theorem forcedMiss_eq (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (r : Fin R) (k : ℕ) :
    (fun p => forcedMiss dep la c kn p r k) =
      fun p : UnifiedSpace H R => {θ | ¬ tightInGate dep la c kn r θ}.indicator
        (fun _ => (1 : ℝ≥0∞)) p.1 := by
  funext p
  unfold forcedMiss
  by_cases hg : tightInGate dep la c kn r p.1
  · rw [ite_eq_left hg, Set.indicator_of_notMem (not_not.mpr hg)]
  · rw [ite_eq_right hg, unifiedTightSolution_missedAt_eq_one_of_not_inGate dep la c kn p r hg,
      Set.indicator_of_mem hg]
    simp

/-- Full-prior long-run contribution to the missed-sample objective. This
excludes transient loss of sync on paths inside the physical ceiling. -/
theorem longRun_forcedMiss_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs (forcedMiss dep la c kn p) T ∂unifiedMeasure) ≤
      ENNReal.ofReal (forcedMuteProbUpper Real.pi (syncBaseRttGate dep la c kn)) *
        ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) := by
  have hm (r : Fin R) : Measurable ({θ | ¬ tightInGate dep la c kn r θ}.indicator
      (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_tightInGate dep la c kn r).compl
  refine longRun_accruedOutputs_le_of_tail_uniform dep ?_ ENNReal.one_ne_top ?_ 0 ?_
  · intro r k
    rw [forcedMiss_eq]
    exact (hm r).comp measurable_fst
  · intro p r k
    rw [congrFun (forcedMiss_eq dep la c kn r k) p]
    exact Set.indicator_le_self _ _ _
  · intro r k _
    rw [forcedMiss_eq, lintegral_unified_fst (hm r), forcedMuteProbUpper_real]
    refine le_trans (lintegral_indicator_one (μ := hyperMeasure)
      (measurableSet_tightInGate dep la c kn r).compl).le ?_
    refine (measure_mono ?_).trans (unified_baseRtt_gt_prob_komatsu_le dep.sender (dep.host r)
      (syncBaseRttGate_pos dep la c hk))
    intro θ h
    exact lt_of_not_ge fun hle => h ((tightInGate_iff_rtt dep la c kn r θ).mpr (.inr hle))

/-- Static propagation asymmetry charged only to frames that actually have
a play time. This component excludes NIC and queue delays and clock drift. -/
def playedStaticSq (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (r : Fin R) (p : UnifiedSpace H R) (n : ℕ) : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  if w.playTime ((unifiedTightSolution dep la c kn).plays w la) r n = none then 0
  else ENNReal.ofReal (((PathSample.baseSplit (extractHyper p.1) (extractDyn p.2)
    dep.sender (dep.host r) - 1 / 2) *
      PathSample.baseRtt (extractHyper p.1) dep.sender (dep.host r)) ^ 2)

/-- The propagation ceiling is independent of the directional innovation.
Use it as an envelope before integrating. Conditioning on successful plays
instead would introduce selection bias. -/
theorem longRun_playedStaticSq_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (r : Fin R) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames (playedStaticSq dep la c kn r p) T ∂unifiedMeasure) ≤
      ENNReal.ofReal (staticOffsetSqUpper Real.pi (syncBaseRttGate dep la c kn)) := by
  let B := syncBaseRttGate dep la c kn
  let Z := {p : UnifiedSpace H R |
    PathSample.baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ B}.indicator
      (fun p => ENNReal.ofReal (((PathSample.baseSplit (extractHyper p.1) (extractDyn p.2)
        dep.sender (dep.host r) - 1 / 2) *
          PathSample.baseRtt (extractHyper p.1) dep.sender (dep.host r)) ^ 2))
  have hZ : ∫⁻ p, Z p ∂unifiedMeasure ≤ ENNReal.ofReal (staticOffsetSqUpper Real.pi B) := by
    rw [staticOffsetSqUpper_real B (syncBaseRttGate_pos dep la c hk)]
    exact (unified_staticAsym_sq_trunc_lintegral_le dep.sender (dep.host r) B).trans
      (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hpt (p : UnifiedSpace H R) (n : ℕ) : playedStaticSq dep la c kn r p n ≤ Z p := by
    by_cases h : dep.host r = dep.sender
    · simp [playedStaticSq, h, PathSample.baseSplit]
    by_cases hg : tightInGate dep la c kn r p.1
    · have hle := ((tightInGate_iff_rtt dep la c kn r p.1).mp hg).resolve_left h
      dsimp only [Z, playedStaticSq]
      rw [Set.indicator_of_mem hle]
      split
      · exact zero_le
      · exact le_rfl
    · dsimp only [playedStaticSq]
      rw [ite_eq_left (unifiedTightSolution_playTime_none_of_not_inGate dep la c kn p r hg n)]
      exact zero_le
  refine le_trans ?_ ((longRun_accruedFrames_const_le dep
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ)).trans hZ)
  refine Filter.limsup_le_limsup (Eventually.of_forall fun T =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  unfold World.accruedFrames
  refine tsum_le_tsum fun n => ?_
  split
  · exact mul_le_mul_of_nonneg_right (hpt p n) zero_le
  · exact le_rfl

/-- Missed-sample cap remaining after charging the propagation tail.
The indicator only partitions the integrand. The law stays unchanged. -/
def inGateMissCap (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℝ≥0∞ :=
  if tightInGate dep la c kn r p.1 then
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la r
    (if f k = none then (1 : ℝ≥0∞) else 0) + extraCapAt dep w r f k
  else 0

private theorem forcedMiss_measurable (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (T : Time) :
    Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs (forcedMiss dep la c kn p) T := by
  let P := fun (p : UnifiedSpace H R) (r : Fin R) (_ : ℕ) =>
    ¬ tightInGate dep la c kn r p.1
  have he : forcedMiss dep la c kn = fun p r k => if P p r k then 1 else 0 := by
    funext p r k
    rw [congrFun (forcedMiss_eq dep la c kn r k) p]
    by_cases hg : tightInGate dep la c kn r p.1 <;> simp [P, hg]
  rw [he]
  exact Unisono.Solutions.Adaptive.Unified.measurable_accruedOutputs_indicator dep P
    (fun r _ => measurable_fst (measurableSet_tightInGate dep la c kn r).compl) T

private theorem accrued_missed_le_forced_add (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (T : Time) :
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la
    w.accruedOutputs (fun r k => missedAt (f r) k) T ≤
      w.accruedOutputs (forcedMiss dep la c kn p) T +
      w.accruedOutputs (inGateMissCap dep la c kn p) T := by
  intro w f
  unfold World.accruedOutputs
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
  rw [← tsum_add]
  refine tsum_le_tsum fun k => ?_
  by_cases ht : (w.speaker r).out k < T
  · simp only [ht, ↓reduceIte, forcedMiss, inGateMissCap]
    by_cases hg : tightInGate dep la c kn r p.1
    · simp only [hg, ↓reduceIte, zero_add]
      have h := unifiedTightSolution_missedAt_le_resume dep la c hk p r k
      dsimp only at h
      exact_mod_cast h
    · simp only [hg, ↓reduceIte, add_zero]
      exact le_rfl
  · simp [ht]

/-- The forced-mute term is a parameter-only charge. All remaining silence
and whole-frame resume losses are integrated over the original full prior.
No drift or resume cost is charged to a permanently silent speaker. -/
theorem unifiedTightSolution_longRun_missed_le_forced_add (dep : Deployment H R)
    (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤
      ENNReal.ofReal (forcedMuteProbUpper Real.pi (syncBaseRttGate dep la c kn)) *
        ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) +
      longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs (inGateMissCap dep la c kn p) T ∂unifiedMeasure) := by
  refine le_trans ?_ ((Unisono.Solutions.Adaptive.Unified.longRun_add_le _ _).trans
    (add_le_add (longRun_forcedMiss_le dep la c hk) le_rfl))
  unfold tightOutputRate longRun
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_left (forcedMiss_measurable dep la c kn T)]
  exact lintegral_mono fun p => accrued_missed_le_forced_add dep la c hk p T

end Unisono.Solutions.Tight
