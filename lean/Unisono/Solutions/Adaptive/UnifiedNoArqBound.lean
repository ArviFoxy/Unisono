/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedBaselineBounds
public import Unisono.Solutions.Adaptive.UnifiedBaselines
public import Unisono.Spec.Models.UnifiedWorldLower
public import Unisono.Spec.Models.UnifiedWorldGauge

/-!
# Pure-`c.missed` Long-Run `UnifiedWorld` Lower Bound for Handover-Only (`NoArq`) Baselines

Upgrades the single-block outage barrier of `UnifiedBaselines` into an unconditional long-run
`leastExpectedCost` lower bound on `UnifiedWorld` for every handover-only (`UnifiedHandoverOnly`)
coded solution (including `FixedDelay.solution` for arbitrary `copies` and arbitrary fixed latency
`L`), driven strictly by the **`c.missed` term alone** (strictly positive even when
`c.latency = 0` and `c.tracking = 0`):

1. **Exact time-shift stationarity & strict positivity of link outage-at-release (`Section 1`):**
   - `linkOutageAtM`: measurable right-continuous version of the link-`(i, j)` outage-at-release
     event `{q | 0 < backlog (outage q i j) (t + backlog (linkPaused q i j) t)}` on `PathSpace`.
   - `condPathMeasure_linkOutageAtM_eq`: exact time-shift invariance for every static
     hyperparameter draw `θ_s` and every `t : Time` via `UnifiedWorldGauge.mp_shiftCondPathsM`.
   - `noArqOutageProb` & `noArqOutageProb_pos`: strict positivity `0 < noArqOutageProb i j`
     by conditioning out `DynCoord.outageCells i j 0 0`.
   - `unifiedMeasure_startGood_inter_noArqBlockHitM`: exact product factorization for every
     capture block `b : ℕ` and startup cutoff `M₀ : ℝ`.
2. **Deterministic outage-blocks-to-missed-samples inequality (`Section 2`):**
   - `noArq_outage_blocks_le_missed`: for any handover-only `WithinStep u` (`0 ≤ u < 1`) coded
     solution on `startGoodSet dep M₀`, `((B_c : ℝ) / 16) * OutBlks.card ≤ M` for large `T`.
3. **Unconditional pure-`c.missed` long-run lower bound (`Section 3`):**
   - `unifiedNoArqMissedFloor`, `unifiedNoArqMissedFloor_pos`, and
     `unified_noArq_outage_missed_lower_bound`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub
  Tame backlog isBacklog_backlog valueAfter valueAfter_eq measurable_valueAfter
  backlogM measurable_backlogM_comp backlogM_eq backlogM_shift)
open Unisono.Spec.StreamingWorld (fifoMax backlog_nonneg)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Exact time-shift stationarity and positivity of link outage-at-release -/

section OutageStationarity

/-- Measurable (`valueAfter` + `regimeCumIntensityM`) version of `switchedCoxRaw`. -/
def noArqSwitchedCoxRawM (sw : Time → ℝ) (lamSw : ℝ) (rate₁ rate₂ : ℤ → Time → ℝ)
    (mean₁ mean₂ : ℤ → ℝ) (path₁ path₂ : ℤ → Time → ℝ) (t : Time) : ℝ :=
  ∑ m ∈ Finset.Icc (min 0 (regimeIdxM sw lamSw t)) (max 0 (regimeIdxM sw lamSw t)),
    (mean₁ m * valueAfter (path₁ m) (regimeCumIntensityM sw lamSw rate₁ m t)
      + mean₂ m * valueAfter (path₂ m) (regimeCumIntensityM sw lamSw rate₂ m t))

private def hostPausedRawM (q : PathSpace H R) (h : H) : Time → ℝ :=
  noArqSwitchedCoxRawM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h)
    (hostPauseRateM q.1 h 0) (hostPauseRateM q.1 h 1)
    (PathSample.hostPauseMean₁ q.1 h) (PathSample.hostPauseMean₂ q.1 h)
    (fun m => q.2 (.hostPauseCells h 0 m)) (fun m => q.2 (.hostPauseCells h 1 m))

def noArqLinkPausedRawM (q : PathSpace H R) (i j : H) : Time → ℝ :=
  noArqSwitchedCoxRawM (q.1 (.swLinkCells i j)) (PathSample.linkSwRate q.1 i j)
    (linkPauseRateM q.1 i j 0) (linkPauseRateM q.1 i j 1)
    (PathSample.linkPauseMean₁ q.1 i j) (PathSample.linkPauseMean₂ q.1 i j)
    (fun m => q.2 (.linkPauseCells i j 0 m)) (fun m => q.2 (.linkPauseCells i j 1 m))

def noArqOutageRawM (q : PathSpace H R) (i j : H) : Time → ℝ :=
  noArqSwitchedCoxRawM (q.1 (.swLinkCells i j)) (PathSample.linkSwRate q.1 i j)
    (outageRateM q.1 i j 0) (outageRateM q.1 i j 1)
    (PathSample.outageMean₁ q.1 i j) (PathSample.outageMean₂ q.1 i j)
    (fun m => q.2 (.outageCells i j 0 m)) (fun m => q.2 (.outageCells i j 1 m))

/-- Measurable link-`(i, j)` outage-at-release event at true departure time `t` on `PathSpace`. -/
def linkOutageAtM (i j : H) (t : Time) : Set (PathSpace H R) :=
  {q | 0 < backlogM (noArqOutageRawM q i j) (t + backlogM (noArqLinkPausedRawM q i j) t)}

/-- Unconditional stationary probability that a packet leaving the sender at any fixed true time
meets an active burst outage on directed link `(i, j)` upon link release. -/
def noArqOutageProb (i j : H) : ℝ≥0∞ :=
  pathMeasure (linkOutageAtM (H := H) (R := R) i j 0)

/-- Event on `UnifiedSpace H R` that capture block `b` hits an active burst outage on
`(dep.sender, dep.host r)` at its link release time. -/
def noArqBlockHit [DecidableEq H] (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    Set (UnifiedSpace H R) :=
  {p | 0 < backlog (PathSample.outage (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r))
      (PathSample.released (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)
        ((unifiedWorld dep p).source.handed b))}

private theorem measurable_intervalIntegral_prod' {α : Type*} [MeasurableSpace α]
    {f : α → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (a b : ℝ) :
    Measurable fun x => ∫ u in a..b, f x u := by
  rcases le_total a b with hab | hba
  · have hEq : (fun x => ∫ u in a..b, f x u) = fun x => ∫ u in Set.Ioc a b, f x u :=
      funext fun x => intervalIntegral.integral_of_le hab
    rw [hEq]; exact (hf.stronglyMeasurable.integral_prod_right).measurable
  · have hEq : (fun x => ∫ u in a..b, f x u) = fun x => -(∫ u in Set.Ioc b a, f x u) :=
      funext fun x => intervalIntegral.integral_of_ge hba
    rw [hEq]; exact (hf.stronglyMeasurable.integral_prod_right).measurable.neg

private theorem measurable_valueAfter_of' {α : Type*} [MeasurableSpace α]
    {X : α → Time → ℝ} {t : α → ℝ}
    (hX : @Measurable α (Time → ℝ) _ MeasurableSpace.pi X) (ht : Measurable t) :
    Measurable fun a => valueAfter (X a) (t a) :=
  measurable_valueAfter.comp (hX.prodMk ht)

private theorem measurable_logNorm' (μ σ : ℝ) : Measurable (PathSample.logNorm μ σ) := by
  unfold PathSample.logNorm; fun_prop

private theorem measurable_xiNet' (h : H) :
    Measurable fun θ : HyperPaths H R => PathSample.xiNet θ h := by
  unfold PathSample.xiNet
  exact (measurable_const.mul (measurable_pi_apply (HyperCoord.xiGlobalNet (H := H) (R := R)))).add
    (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostNet h)))

private theorem measurable_xiPairNet' (i j : H) :
    Measurable fun θ : HyperPaths H R => PathSample.xiPairNet θ i j :=
  (measurable_xiNet' i).max (measurable_xiNet' j)

private theorem measurable_softmaxLoad' {α : Type*} [MeasurableSpace α] {a : α → Fin 2 → ℝ}
    (ha : ∀ j, Measurable fun x => a x j) (k : Fin 2) :
    Measurable fun x => softmaxLoad (a x) k := by
  unfold softmaxLoad
  exact (Real.continuous_exp.measurable.comp (ha k)).div
    (measurable_const.add (Finset.measurable_sum _ fun j _ =>
      Real.continuous_exp.measurable.comp (ha j)))

private theorem measurable_twoPhaseRate' {α : Type*} [MeasurableSpace α]
    {w m1 m2 bl : α → ℝ} (hw : Measurable w) (hm1 : Measurable m1) (hm2 : Measurable m2)
    (hbl : Measurable bl) (ph : Fin 2) :
    Measurable fun x =>
      (if ph = 0 then w x else 1 - w x) * bl x / (w x * m1 x + (1 - w x) * m2 x) := by
  have hnum : Measurable fun x => (if ph = 0 then w x else 1 - w x) * bl x := by
    by_cases h : ph = 0
    · simp only [h, ↓reduceIte]; exact hw.mul hbl
    · simp only [h, ↓reduceIte]; exact (measurable_const.sub hw).mul hbl
  exact hnum.div ((hw.mul hm1).add ((measurable_const.sub hw).mul hm2))

private theorem measurable_hostGPM' (h : H) (idx : Fin 4) :
    Measurable fun p : HyperPaths H R × ℝ => hostGPM p.1 h idx p.2 := by
  unfold hostGPM
  have hgp : @Measurable (HyperPaths H R × ℝ) (Time → ℝ) _ MeasurableSpace.pi
      (fun p => p.1 (.hostModGP h idx)) :=
    (measurable_pi_apply (HyperCoord.hostModGP h idx)).comp measurable_fst
  have hτ : Measurable fun p : HyperPaths H R × ℝ =>
      PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.hostModTimeG h idx)) :=
    (measurable_logNorm' _ _).comp
      ((measurable_pi_apply (HyperCoord.hostModTimeG h idx)).comp measurable_fst)
  exact measurable_valueAfter_of' hgp (measurable_snd.div hτ)

private theorem measurable_linkGPM' (i j : H) (idx : Fin 7) :
    Measurable fun p : HyperPaths H R × ℝ => linkGPM p.1 i j idx p.2 := by
  unfold linkGPM
  have hgp : @Measurable (HyperPaths H R × ℝ) (Time → ℝ) _ MeasurableSpace.pi
      (fun p => p.1 (.linkModGP i j idx)) :=
    (measurable_pi_apply (HyperCoord.linkModGP i j idx)).comp measurable_fst
  have hτ : Measurable fun p : HyperPaths H R × ℝ =>
      PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.linkModTimeG i j idx)) :=
    (measurable_logNorm' _ _).comp
      ((measurable_pi_apply (HyperCoord.linkModTimeG i j idx)).comp measurable_fst)
  exact measurable_valueAfter_of' hgp (measurable_snd.div hτ)

private theorem measurable_hostPauseRateM' (h : H) (ph : Fin 2) (m : ℤ) :
    Measurable fun p : HyperPaths H R × ℝ => hostPauseRateM p.1 h ph m p.2 := by
  have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiOs p.1 h :=
    (measurable_pi_apply (HyperCoord.xiHostOs h)).comp measurable_fst
  have hbl : Measurable fun p : HyperPaths H R × ℝ => hostBlockLoadM p.1 h m p.2 0 := by
    unfold hostBlockLoadM
    refine measurable_const.mul (measurable_softmaxLoad' (fun j => ?_) 0)
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      have hb : Measurable fun p : HyperPaths H R × ℝ => p.1 (.hostRegimeParam h 0 m) :=
        (measurable_pi_apply _).comp measurable_fst
      have hc : Measurable fun p : HyperPaths H R × ℝ =>
          sigmoid ((1 / 2) * p.1 (.hostRegimeParam h 1 m)) :=
        measurable_sigmoid.comp (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst))
      have hd := StreamingWorld.continuous_tanh.measurable.comp (measurable_hostGPM' (R := R) h 0)
      exact ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul hb)).add
        (hc.mul hd)
    · simp only [hj, ↓reduceIte]
      have hn : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiNet p.1 h :=
        (measurable_xiNet' h).comp measurable_fst
      have hb : Measurable fun p : HyperPaths H R × ℝ => p.1 (.hostRegimeParam h 2 m) :=
        (measurable_pi_apply _).comp measurable_fst
      have hc : Measurable fun p : HyperPaths H R × ℝ =>
          sigmoid ((1 / 2) * p.1 (.hostRegimeParam h 3 m)) :=
        measurable_sigmoid.comp (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst))
      have hd := StreamingWorld.continuous_tanh.measurable.comp (measurable_hostGPM' (R := R) h 1)
      exact ((measurable_const.add (measurable_const.mul hn)).add (measurable_const.mul hb)).add
        (hc.mul hd)
  refine measurable_twoPhaseRate' ?_ ?_ ?_ hbl ph
  · exact measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.hostRegimeParam h 6 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 4 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostRegimeParam h 5 m)).comp measurable_fst)))

private theorem measurable_linkBlockLoadM' (i j : H) (m : ℤ) (k : Fin 2) :
    Measurable fun p : HyperPaths H R × ℝ => linkBlockLoadM p.1 i j m p.2 k := by
  unfold linkBlockLoadM
  refine measurable_const.mul (measurable_softmaxLoad' (fun l => ?_) k)
  have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiPairNet p.1 i j :=
    (measurable_xiPairNet' i j).comp measurable_fst
  by_cases hl : l = 0
  · simp only [hl, ↓reduceIte]
    have hb : Measurable fun p : HyperPaths H R × ℝ => p.1 (.linkRegimeParam i j 0 m) :=
      (measurable_pi_apply _).comp measurable_fst
    have hc : Measurable fun p : HyperPaths H R × ℝ =>
        sigmoid ((1 / 2) * p.1 (.linkRegimeParam i j 1 m)) :=
      measurable_sigmoid.comp (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst))
    have hd := StreamingWorld.continuous_tanh.measurable.comp (measurable_linkGPM' (R := R) i j 0)
    exact ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul hb)).add
      (hc.mul hd)
  · simp only [hl, ↓reduceIte]
    have hb : Measurable fun p : HyperPaths H R × ℝ => p.1 (.linkRegimeParam i j 2 m) :=
      (measurable_pi_apply _).comp measurable_fst
    have hc : Measurable fun p : HyperPaths H R × ℝ =>
        sigmoid ((1 / 2) * p.1 (.linkRegimeParam i j 3 m)) :=
      measurable_sigmoid.comp (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst))
    have hd := StreamingWorld.continuous_tanh.measurable.comp (measurable_linkGPM' (R := R) i j 1)
    exact ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul hb)).add
      (hc.mul hd)

private theorem measurable_linkPauseRateM' (i j : H) (ph : Fin 2) (m : ℤ) :
    Measurable fun p : HyperPaths H R × ℝ => linkPauseRateM p.1 i j ph m p.2 := by
  have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiPairNet p.1 i j :=
    (measurable_xiPairNet' i j).comp measurable_fst
  refine measurable_twoPhaseRate' ?_ ?_ ?_ (measurable_linkBlockLoadM' i j m 0) ph
  · exact measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 6 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 4 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 5 m)).comp measurable_fst)))

private theorem measurable_outageRateM' (i j : H) (ph : Fin 2) (m : ℤ) :
    Measurable fun p : HyperPaths H R × ℝ => outageRateM p.1 i j ph m p.2 := by
  have ha : Measurable fun p : HyperPaths H R × ℝ => PathSample.xiPairNet p.1 i j :=
    (measurable_xiPairNet' i j).comp measurable_fst
  refine measurable_twoPhaseRate' ?_ ?_ ?_ (measurable_linkBlockLoadM' i j m 1) ph
  · exact measurable_sigmoid.comp
      ((measurable_const.sub (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 9 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 7 m)).comp measurable_fst)))
  · exact Real.continuous_exp.measurable.comp
      ((measurable_const.add (measurable_const.mul ha)).add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkRegimeParam i j 8 m)).comp measurable_fst)))

private theorem meas_swHost' (h : H) :
    @Measurable (HyperPaths H R) (Time → ℝ) _ MeasurableSpace.pi (fun θ => θ (.swHostCells h)) :=
  measurable_pi_apply (HyperCoord.swHostCells h)

private theorem meas_swLink' (i j : H) :
    @Measurable (HyperPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun θ => θ (.swLinkCells i j)) :=
  measurable_pi_apply (HyperCoord.swLinkCells i j)

private theorem meas_hostPauseCells' (h : H) (ph : Fin 2) (m : ℤ) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.hostPauseCells h ph m)) :=
  measurable_pi_apply (DynCoord.hostPauseCells h ph m)

private theorem meas_linkPauseCells' (i j : H) (ph : Fin 2) (m : ℤ) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.linkPauseCells i j ph m)) :=
  measurable_pi_apply (DynCoord.linkPauseCells i j ph m)

private theorem meas_outageCells' (i j : H) (ph : Fin 2) (m : ℤ) :
    @Measurable (DynPaths H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun ω => ω (.outageCells i j ph m)) :=
  measurable_pi_apply (DynCoord.outageCells i j ph m)

private theorem measurable_hostPauseMean₁' (h : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.hostPauseMean₁ θ h m := by
  unfold PathSample.hostPauseMean₁ PathSample.logNorm PathSample.xiOs
  have h1 : Measurable fun θ : HyperPaths H R => θ (.xiHostOs h) :=
    measurable_pi_apply (HyperCoord.xiHostOs h)
  have h2 : Measurable fun θ : HyperPaths H R => θ (.hostRegimeParam h 4 m) :=
    measurable_pi_apply (HyperCoord.hostRegimeParam h 4 m)
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.add (measurable_const.mul h1)).add (measurable_const.mul h2))

private theorem measurable_hostPauseMean₂' (h : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.hostPauseMean₂ θ h m := by
  unfold PathSample.hostPauseMean₂ PathSample.logNorm PathSample.xiOs
  have h1 : Measurable fun θ : HyperPaths H R => θ (.xiHostOs h) :=
    measurable_pi_apply (HyperCoord.xiHostOs h)
  have h2 : Measurable fun θ : HyperPaths H R => θ (.hostRegimeParam h 5 m) :=
    measurable_pi_apply (HyperCoord.hostRegimeParam h 5 m)
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.add (measurable_const.mul h1)).add (measurable_const.mul h2))

private theorem measurable_linkPauseMean₁' (i j : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.linkPauseMean₁ θ i j m := by
  unfold PathSample.linkPauseMean₁ PathSample.logNorm
  have h2 : Measurable fun θ : HyperPaths H R => θ (.linkRegimeParam i j 4 m) :=
    measurable_pi_apply (HyperCoord.linkRegimeParam i j 4 m)
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.add (measurable_const.mul (measurable_xiPairNet' i j))).add
      (measurable_const.mul h2))

private theorem measurable_linkPauseMean₂' (i j : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.linkPauseMean₂ θ i j m := by
  unfold PathSample.linkPauseMean₂ PathSample.logNorm
  have h2 : Measurable fun θ : HyperPaths H R => θ (.linkRegimeParam i j 5 m) :=
    measurable_pi_apply (HyperCoord.linkRegimeParam i j 5 m)
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.add (measurable_const.mul (measurable_xiPairNet' i j))).add
      (measurable_const.mul h2))

private theorem measurable_outageMean₁' (i j : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.outageMean₁ θ i j m := by
  unfold PathSample.outageMean₁ PathSample.logNorm
  have h2 : Measurable fun θ : HyperPaths H R => θ (.linkRegimeParam i j 7 m) :=
    measurable_pi_apply (HyperCoord.linkRegimeParam i j 7 m)
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.add (measurable_const.mul (measurable_xiPairNet' i j))).add
      (measurable_const.mul h2))

private theorem measurable_outageMean₂' (i j : H) (m : ℤ) :
    Measurable fun θ : HyperPaths H R => PathSample.outageMean₂ θ i j m := by
  unfold PathSample.outageMean₂ PathSample.logNorm
  have h2 : Measurable fun θ : HyperPaths H R => θ (.linkRegimeParam i j 8 m) :=
    measurable_pi_apply (HyperCoord.linkRegimeParam i j 8 m)
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.add (measurable_const.mul (measurable_xiPairNet' i j))).add
      (measurable_const.mul h2))

private theorem measurable_regimeCumIntensityM_gen {α : Type*} [MeasurableSpace α]
    {sw : α → Time → ℝ} {lamSw : α → ℝ} {rate : α → ℤ → Time → ℝ}
    (hsw : @Measurable α (Time → ℝ) _ MeasurableSpace.pi sw) (hlam : Measurable lamSw)
    (hr : ∀ m, Measurable fun p : α × ℝ => rate p.1 m p.2) (m : ℤ) (t : Time) :
    Measurable fun a : α => regimeCumIntensityM (sw a) (lamSw a) (rate a) m t := by
  unfold regimeCumIntensityM
  refine measurable_intervalIntegral_prod' ?_ 0 t
  have hreg : Measurable fun p : α × ℝ => regimeIdxM (sw p.1) (lamSw p.1) p.2 :=
    Int.measurable_floor.comp <| measurable_valueAfter_of'
      (hsw.comp (measurable_fst : Measurable fun p : α × ℝ => p.1))
      ((hlam.comp measurable_fst).mul measurable_snd)
  exact Measurable.ite (hreg (measurableSet_singleton m)) (hr m) measurable_const

private theorem measurable_switchedCoxRawM_gen {α : Type*} [MeasurableSpace α]
    (sw : α → Time → ℝ) (lamSw : α → ℝ) (rate₁ rate₂ : α → ℤ → Time → ℝ)
    (mean₁ mean₂ : α → ℤ → ℝ) (path₁ path₂ : α → ℤ → Time → ℝ)
    (hsw : @Measurable α (Time → ℝ) _ MeasurableSpace.pi sw) (hlam : Measurable lamSw)
    (hr₁ : ∀ m, Measurable fun p : α × ℝ => rate₁ p.1 m p.2)
    (hr₂ : ∀ m, Measurable fun p : α × ℝ => rate₂ p.1 m p.2)
    (hm₁ : ∀ m, Measurable fun a => mean₁ a m) (hm₂ : ∀ m, Measurable fun a => mean₂ a m)
    (hp₁ : ∀ m, @Measurable α (Time → ℝ) _ MeasurableSpace.pi fun a => path₁ a m)
    (hp₂ : ∀ m, @Measurable α (Time → ℝ) _ MeasurableSpace.pi fun a => path₂ a m) :
    @Measurable α (Time → ℝ) _ MeasurableSpace.pi fun a =>
      noArqSwitchedCoxRawM (sw a) (lamSw a) (rate₁ a) (rate₂ a)
        (mean₁ a) (mean₂ a) (path₁ a) (path₂ a) := by
  refine measurable_pi_iff.mpr fun t => ?_
  unfold noArqSwitchedCoxRawM
  have hterm : ∀ m : ℤ, Measurable fun a : α =>
      mean₁ a m * valueAfter (path₁ a m) (regimeCumIntensityM (sw a) (lamSw a) (rate₁ a) m t)
        + mean₂ a m * valueAfter (path₂ a m)
            (regimeCumIntensityM (sw a) (lamSw a) (rate₂ a) m t) := by
    intro m
    have hc₁ : Measurable fun a : α => regimeCumIntensityM (sw a) (lamSw a) (rate₁ a) m t :=
      measurable_regimeCumIntensityM_gen hsw hlam hr₁ m t
    have hc₂ : Measurable fun a : α => regimeCumIntensityM (sw a) (lamSw a) (rate₂ a) m t :=
      measurable_regimeCumIntensityM_gen hsw hlam hr₂ m t
    have hv₁ : Measurable fun a : α =>
        valueAfter (path₁ a m) (regimeCumIntensityM (sw a) (lamSw a) (rate₁ a) m t) :=
      measurable_valueAfter_of' (hp₁ m) hc₁
    have hv₂ : Measurable fun a : α =>
        valueAfter (path₂ a m) (regimeCumIntensityM (sw a) (lamSw a) (rate₂ a) m t) :=
      measurable_valueAfter_of' (hp₂ m) hc₂
    exact ((hm₁ m).mul hv₁).add ((hm₂ m).mul hv₂)
  let F : ℤ × α → ℝ := fun p =>
    ∑ m ∈ Finset.Icc (min 0 p.1) (max 0 p.1),
      (mean₁ p.2 m * valueAfter (path₁ p.2 m)
          (regimeCumIntensityM (sw p.2) (lamSw p.2) (rate₁ p.2) m t)
        + mean₂ p.2 m * valueAfter (path₂ p.2 m)
            (regimeCumIntensityM (sw p.2) (lamSw p.2) (rate₂ p.2) m t))
  have hsum : Measurable F :=
    measurable_from_prod_countable_right fun k =>
      Finset.measurable_sum (Finset.Icc (min 0 k) (max 0 k)) fun m _ => hterm m
  have hsw_val : Measurable fun a : α => valueAfter (sw a) (lamSw a * t) :=
    measurable_valueAfter_of' hsw (hlam.mul measurable_const)
  have hidx : Measurable fun a : α => regimeIdxM (sw a) (lamSw a) t :=
    Int.measurable_floor.comp hsw_val
  have heq : (fun a : α =>
        ∑ m ∈ Finset.Icc (min 0 (regimeIdxM (sw a) (lamSw a) t))
            (max 0 (regimeIdxM (sw a) (lamSw a) t)),
          (mean₁ a m * valueAfter (path₁ a m)
              (regimeCumIntensityM (sw a) (lamSw a) (rate₁ a) m t)
            + mean₂ a m * valueAfter (path₂ a m)
                (regimeCumIntensityM (sw a) (lamSw a) (rate₂ a) m t)))
      = F ∘ fun a => (regimeIdxM (sw a) (lamSw a) t, a) := rfl
  rw [heq]
  exact hsum.comp (hidx.prodMk measurable_id)

private theorem measurable_hostPausedRawM (h : H) :
    @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi fun q => hostPausedRawM q h := by
  have hsw : @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.1 (.swHostCells h)) := (meas_swHost' h).comp measurable_fst
  have hlam₀ : Measurable fun θ : HyperPaths H R => PathSample.hostSwRate θ h :=
    (measurable_logNorm' _ _).comp (measurable_pi_apply (HyperCoord.swHostRateG h))
  have hlam : Measurable fun q : PathSpace H R => PathSample.hostSwRate q.1 h :=
    hlam₀.comp measurable_fst
  have hproj : Measurable fun p : PathSpace H R × ℝ => (p.1.1, p.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hr₀ : ∀ m, Measurable fun p : PathSpace H R × ℝ => hostPauseRateM p.1.1 h 0 m p.2 :=
    fun m => by have h' := (measurable_hostPauseRateM' h 0 m).comp hproj; exact h'
  have hr₁ : ∀ m, Measurable fun p : PathSpace H R × ℝ => hostPauseRateM p.1.1 h 1 m p.2 :=
    fun m => by have h' := (measurable_hostPauseRateM' h 1 m).comp hproj; exact h'
  have hfst : Measurable fun q : PathSpace H R => q.1 := measurable_fst
  have hm₀ : ∀ m, Measurable fun q : PathSpace H R => PathSample.hostPauseMean₁ q.1 h m :=
    fun m => by have h' := (measurable_hostPauseMean₁' h m).comp hfst; exact h'
  have hm₁ : ∀ m, Measurable fun q : PathSpace H R => PathSample.hostPauseMean₂ q.1 h m :=
    fun m => by have h' := (measurable_hostPauseMean₂' h m).comp hfst; exact h'
  have hp₀ : ∀ m, @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.2 (.hostPauseCells h 0 m)) :=
    fun m => (meas_hostPauseCells' h 0 m).comp measurable_snd
  have hp₁ : ∀ m, @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.2 (.hostPauseCells h 1 m)) :=
    fun m => (meas_hostPauseCells' h 1 m).comp measurable_snd
  have hres := measurable_switchedCoxRawM_gen
    (fun q : PathSpace H R => q.1 (.swHostCells h))
    (fun q : PathSpace H R => PathSample.hostSwRate q.1 h)
    (fun q : PathSpace H R => hostPauseRateM q.1 h 0)
    (fun q : PathSpace H R => hostPauseRateM q.1 h 1)
    (fun q : PathSpace H R => PathSample.hostPauseMean₁ q.1 h)
    (fun q : PathSpace H R => PathSample.hostPauseMean₂ q.1 h)
    (fun q : PathSpace H R => fun m => q.2 (.hostPauseCells h 0 m))
    (fun q : PathSpace H R => fun m => q.2 (.hostPauseCells h 1 m))
    hsw hlam hr₀ hr₁ hm₀ hm₁ hp₀ hp₁
  exact hres

private theorem measurable_noArqLinkPausedRawM (i j : H) :
    @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi fun q =>
      noArqLinkPausedRawM q i j := by
  have hsw : @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.1 (.swLinkCells i j)) := (meas_swLink' i j).comp measurable_fst
  have hlam₀ : Measurable fun θ : HyperPaths H R => PathSample.linkSwRate θ i j :=
    (measurable_logNorm' _ _).comp (measurable_pi_apply (HyperCoord.swLinkRateG i j))
  have hlam : Measurable fun q : PathSpace H R => PathSample.linkSwRate q.1 i j :=
    hlam₀.comp measurable_fst
  have hproj : Measurable fun p : PathSpace H R × ℝ => (p.1.1, p.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hr₀ : ∀ m, Measurable fun p : PathSpace H R × ℝ => linkPauseRateM p.1.1 i j 0 m p.2 :=
    fun m => by have h' := (measurable_linkPauseRateM' i j 0 m).comp hproj; exact h'
  have hr₁ : ∀ m, Measurable fun p : PathSpace H R × ℝ => linkPauseRateM p.1.1 i j 1 m p.2 :=
    fun m => by have h' := (measurable_linkPauseRateM' i j 1 m).comp hproj; exact h'
  have hfst : Measurable fun q : PathSpace H R => q.1 := measurable_fst
  have hm₀ : ∀ m, Measurable fun q : PathSpace H R => PathSample.linkPauseMean₁ q.1 i j m :=
    fun m => by have h' := (measurable_linkPauseMean₁' i j m).comp hfst; exact h'
  have hm₁ : ∀ m, Measurable fun q : PathSpace H R => PathSample.linkPauseMean₂ q.1 i j m :=
    fun m => by have h' := (measurable_linkPauseMean₂' i j m).comp hfst; exact h'
  have hp₀ : ∀ m, @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.2 (.linkPauseCells i j 0 m)) :=
    fun m => (meas_linkPauseCells' i j 0 m).comp measurable_snd
  have hp₁ : ∀ m, @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.2 (.linkPauseCells i j 1 m)) :=
    fun m => (meas_linkPauseCells' i j 1 m).comp measurable_snd
  have hres := measurable_switchedCoxRawM_gen
    (fun q : PathSpace H R => q.1 (.swLinkCells i j))
    (fun q : PathSpace H R => PathSample.linkSwRate q.1 i j)
    (fun q : PathSpace H R => linkPauseRateM q.1 i j 0)
    (fun q : PathSpace H R => linkPauseRateM q.1 i j 1)
    (fun q : PathSpace H R => PathSample.linkPauseMean₁ q.1 i j)
    (fun q : PathSpace H R => PathSample.linkPauseMean₂ q.1 i j)
    (fun q : PathSpace H R => fun m => q.2 (.linkPauseCells i j 0 m))
    (fun q : PathSpace H R => fun m => q.2 (.linkPauseCells i j 1 m))
    hsw hlam hr₀ hr₁ hm₀ hm₁ hp₀ hp₁
  exact hres

private theorem measurable_noArqOutageRawM (i j : H) :
    @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi fun q => noArqOutageRawM q i j := by
  have hsw : @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.1 (.swLinkCells i j)) := (meas_swLink' i j).comp measurable_fst
  have hlam₀ : Measurable fun θ : HyperPaths H R => PathSample.linkSwRate θ i j :=
    (measurable_logNorm' _ _).comp (measurable_pi_apply (HyperCoord.swLinkRateG i j))
  have hlam : Measurable fun q : PathSpace H R => PathSample.linkSwRate q.1 i j :=
    hlam₀.comp measurable_fst
  have hproj : Measurable fun p : PathSpace H R × ℝ => (p.1.1, p.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hr₀ : ∀ m, Measurable fun p : PathSpace H R × ℝ => outageRateM p.1.1 i j 0 m p.2 :=
    fun m => by have h' := (measurable_outageRateM' i j 0 m).comp hproj; exact h'
  have hr₁ : ∀ m, Measurable fun p : PathSpace H R × ℝ => outageRateM p.1.1 i j 1 m p.2 :=
    fun m => by have h' := (measurable_outageRateM' i j 1 m).comp hproj; exact h'
  have hfst : Measurable fun q : PathSpace H R => q.1 := measurable_fst
  have hm₀ : ∀ m, Measurable fun q : PathSpace H R => PathSample.outageMean₁ q.1 i j m :=
    fun m => by have h' := (measurable_outageMean₁' i j m).comp hfst; exact h'
  have hm₁ : ∀ m, Measurable fun q : PathSpace H R => PathSample.outageMean₂ q.1 i j m :=
    fun m => by have h' := (measurable_outageMean₂' i j m).comp hfst; exact h'
  have hp₀ : ∀ m, @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.2 (.outageCells i j 0 m)) :=
    fun m => (meas_outageCells' i j 0 m).comp measurable_snd
  have hp₁ : ∀ m, @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.2 (.outageCells i j 1 m)) :=
    fun m => (meas_outageCells' i j 1 m).comp measurable_snd
  have hres := measurable_switchedCoxRawM_gen
    (fun q : PathSpace H R => q.1 (.swLinkCells i j))
    (fun q : PathSpace H R => PathSample.linkSwRate q.1 i j)
    (fun q : PathSpace H R => outageRateM q.1 i j 0)
    (fun q : PathSpace H R => outageRateM q.1 i j 1)
    (fun q : PathSpace H R => PathSample.outageMean₁ q.1 i j)
    (fun q : PathSpace H R => PathSample.outageMean₂ q.1 i j)
    (fun q : PathSpace H R => fun m => q.2 (.outageCells i j 0 m))
    (fun q : PathSpace H R => fun m => q.2 (.outageCells i j 1 m))
    hsw hlam hr₀ hr₁ hm₀ hm₁ hp₀ hp₁
  exact hres

theorem measurableSet_linkOutageAtM_uncurry (i j : H) :
    MeasurableSet {p : PathSpace H R × Time | p.1 ∈ linkOutageAtM i j p.2} := by
  have hlp : Measurable fun p : PathSpace H R × Time =>
      backlogM (noArqLinkPausedRawM p.1 i j) p.2 :=
    measurable_backlogM_comp
      ((measurable_noArqLinkPausedRawM i j).comp measurable_fst) measurable_snd
  have hout : Measurable fun p : PathSpace H R × Time =>
      backlogM (noArqOutageRawM p.1 i j) (p.2 + backlogM (noArqLinkPausedRawM p.1 i j) p.2) :=
    measurable_backlogM_comp ((measurable_noArqOutageRawM i j).comp measurable_fst)
      (measurable_snd.add hlp)
  exact measurableSet_lt measurable_const hout

theorem measurableSet_linkOutageAtM (i j : H) (t : Time) :
    MeasurableSet (linkOutageAtM (H := H) (R := R) i j t) := by
  have h : (fun q : PathSpace H R => (q, t)) ⁻¹'
      {p : PathSpace H R × Time | p.1 ∈ linkOutageAtM i j p.2} = linkOutageAtM i j t := rfl
  rw [← h]
  exact (measurableSet_linkOutageAtM_uncurry i j).preimage (measurable_id.prodMk measurable_const)

private theorem continuousWithinAt_Ici_add_const {f : Time → ℝ} (c : ℝ)
    (hf : ∀ t, ContinuousWithinAt f (Set.Ici t) t) (t : Time) :
    ContinuousWithinAt (fun u => f (u + c)) (Set.Ici t) t :=
  (hf (t + c)).comp (f := fun u : ℝ => u + c)
    ((continuous_id.add continuous_const).continuousWithinAt (s := Set.Ici t) (x := t))
    (fun _ hu => by simp only [Set.mem_Ici] at hu ⊢; linarith)

private theorem continuousWithinAt_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {A : Set ℝ} {t : ℝ} (hf : ∀ i ∈ s, ContinuousWithinAt (f i) A t) :
    ContinuousWithinAt (fun u => ∑ i ∈ s, f i u) A t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | insert a s ha ih =>
    have heq : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u :=
      funext fun u => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Lipschitz continuity of `regimeCumIntensity` under bounded continuous nonnegative rates. -/
private theorem regimeCumIntensity_continuous {sw : Time → ℝ} (hm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw) {rate : ℤ → Time → ℝ} (m : ℤ) {M : ℝ}
    (hcont : Continuous (rate m)) (hnn : ∀ u, 0 ≤ rate m u) (hbdd : ∀ u, rate m u ≤ M) :
    Continuous (regimeCumIntensity sw lamSw rate m) := by
  have hMnn : 0 ≤ M := (hnn 0).trans (hbdd 0)
  have hlip : LipschitzWith (Real.toNNReal M) (regimeCumIntensity sw lamSw rate m) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u t
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M hMnn,
      regimeCumIntensity_sub hm hlam m hcont hnn hbdd t u]
    have hbd : ∀ v ∈ Set.uIoc t u,
        ‖if regimeIdx sw lamSw v = m then rate m v else 0‖ ≤ M := fun v _ => by
      split_ifs
      · rw [Real.norm_of_nonneg (hnn v)]; exact hbdd v
      · simpa using hMnn
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
  exact hlip.continuous

/-- Right-continuity of `switchedCoxRaw` whenever the underlying jump paths are right-continuous. -/
private theorem switchedCoxRaw_rightContinuous {sw : Time → ℝ} (h0 : sw 0 = 0) (hm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw) {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ}
    {M₁ M₂ : ℤ → ℝ} (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    (hrc₁ : ∀ m u, ContinuousWithinAt (path₁ m) (Set.Ici u) u)
    (hrc₂ : ∀ m u, ContinuousWithinAt (path₂ m) (Set.Ici u) u) (t : Time) :
    ContinuousWithinAt (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂)
      (Set.Ici t) t := by
  let S : Finset ℤ :=
    Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw (t + 1)))
  let g : Time → ℝ := fun u =>
    ∑ m ∈ S, (mean₁ m * path₁ m (regimeCumIntensity sw lamSw rate₁ m u)
      + mean₂ m * path₂ m (regimeCumIntensity sw lamSw rate₂ m u))
  have hcomp : ∀ (rate : ℤ → Time → ℝ) (M : ℤ → ℝ) (path : ℤ → Time → ℝ) (m : ℤ),
      Continuous (rate m) → (∀ u, 0 ≤ rate m u) → (∀ u, rate m u ≤ M m) →
      (∀ u, ContinuousWithinAt (path m) (Set.Ici u) u) →
      ContinuousWithinAt (fun u => path m (regimeCumIntensity sw lamSw rate m u))
        (Set.Ici t) t := by
    intro rate M path m hc hn hb hrc
    have hIc := (regimeCumIntensity_continuous hm hlam m hc hn hb).continuousWithinAt
      (s := Set.Ici t) (x := t)
    have hmap : Set.MapsTo (regimeCumIntensity sw lamSw rate m) (Set.Ici t)
        (Set.Ici (regimeCumIntensity sw lamSw rate m t)) := fun _ hu =>
      regimeCumIntensity_mono hm hlam m hc hn hb hu
    exact (hrc _).comp (f := regimeCumIntensity sw lamSw rate m) hIc hmap
  have hg_rc : ContinuousWithinAt g (Set.Ici t) t :=
    continuousWithinAt_finset_sum' S fun m _ =>
      (continuousWithinAt_const.mul
        (hcomp rate₁ M₁ path₁ m (hcont₁ m) (hnn₁ m) (hbdd₁ m) (hrc₁ m))).add
      (continuousWithinAt_const.mul
        (hcomp rate₂ M₂ path₂ m (hcont₂ m) (hnn₂ m) (hbdd₂ m) (hrc₂ m)))
  refine hg_rc.congr_of_eventuallyEq ?_ ?_
  · refine Filter.mem_of_superset (Icc_mem_nhdsGE (by linarith : t < t + 1)) fun u hu => ?_
    refine switchedCoxRaw_eq_sum h0 hm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0 fun m hmS => ?_
    simp only [Finset.mem_Icc, S] at hmS ⊢
    exact ⟨(min_le_min_left 0 (regimeIdx_mono hm hlam hu.1)).trans hmS.1,
      hmS.2.trans (max_le_max_left 0 (regimeIdx_mono hm hlam hu.2))⟩
  · refine switchedCoxRaw_eq_sum h0 hm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0 fun m hmS => ?_
    simp only [Finset.mem_Icc, S] at hmS ⊢
    exact ⟨hmS.1, hmS.2.trans (max_le_max_left 0 (regimeIdx_mono hm hlam (by linarith)))⟩

private theorem linkPausedRaw_eq_rate (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) :
    linkPausedRaw θ ω i j = switchedCoxRaw (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
      (linkPauseRate θ i j 0) (linkPauseRate θ i j 1)
      (PathSample.linkPauseMean₁ θ i j) (PathSample.linkPauseMean₂ θ i j)
      (fun m => ω (.linkPauseCells i j 0 m)) (fun m => ω (.linkPauseCells i j 1 m)) := by
  funext t
  unfold linkPausedRaw
  have h0 : (fun m u => PathSample.linkPauseWeight θ i j m * PathSample.linkBlockLoad θ i j m u 0
      / (PathSample.linkPauseWeight θ i j m * PathSample.linkPauseMean₁ θ i j m
        + (1 - PathSample.linkPauseWeight θ i j m) * PathSample.linkPauseMean₂ θ i j m))
      = linkPauseRate θ i j 0 := funext fun m => funext fun u => by simp [linkPauseRate]
  have h1 : (fun m u => (1 - PathSample.linkPauseWeight θ i j m)
        * PathSample.linkBlockLoad θ i j m u 0
      / (PathSample.linkPauseWeight θ i j m * PathSample.linkPauseMean₁ θ i j m
        + (1 - PathSample.linkPauseWeight θ i j m) * PathSample.linkPauseMean₂ θ i j m))
      = linkPauseRate θ i j 1 := funext fun m => funext fun u => by simp [linkPauseRate]
  rw [h0, h1]

private theorem outageRaw_eq_rate (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) :
    outageRaw θ ω i j = switchedCoxRaw (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
      (outRateG θ i j 0) (outRateG θ i j 1)
      (PathSample.outageMean₁ θ i j) (PathSample.outageMean₂ θ i j)
      (fun m => ω (.outageCells i j 0 m)) (fun m => ω (.outageCells i j 1 m)) := by
  funext t
  unfold outageRaw
  have h0 : (fun m u => PathSample.outageWeight θ i j m * PathSample.linkBlockLoad θ i j m u 1
      / (PathSample.outageWeight θ i j m * PathSample.outageMean₁ θ i j m
        + (1 - PathSample.outageWeight θ i j m) * PathSample.outageMean₂ θ i j m))
      = outRateG θ i j 0 := funext fun m => funext fun u => by simp [outRateG]
  have h1 : (fun m u => (1 - PathSample.outageWeight θ i j m)
        * PathSample.linkBlockLoad θ i j m u 1
      / (PathSample.outageWeight θ i j m * PathSample.outageMean₁ θ i j m
        + (1 - PathSample.outageWeight θ i j m) * PathSample.outageMean₂ θ i j m))
      = outRateG θ i j 1 := funext fun m => funext fun u => by simp [outRateG]
  rw [h0, h1]

private theorem hostPausedRawM_eq_raw {θ : HyperPaths H R} {ω : DynPaths H R}
    (hrc : PathsRightCont θ ω) (h : H) :
    hostPausedRawM (θ, ω) h = hostPausedRaw θ ω h := by
  funext t
  unfold hostPausedRawM hostPausedRaw noArqSwitchedCoxRawM switchedCoxRaw
  have hrh : ∀ u, regimeIdxM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) u
      = regimeIdx (θ (.swHostCells h)) (PathSample.hostSwRate θ h) u := fun u => by
    unfold regimeIdxM regimeIdx; rw [valueAfter_eq (hrc.swHost_rc h _)]
  have hgph : ∀ idx u, hostGPM θ h idx u = PathSample.hostGP θ h idx u := fun idx u =>
    valueAfter_eq (hrc.hostMod_rc h idx _)
  have hr0 : hostPauseRateM θ h 0 = fun m u =>
      PathSample.hostPauseWeight θ h m * PathSample.hostBlockLoad θ h m u 0
        / (PathSample.hostPauseWeight θ h m * PathSample.hostPauseMean₁ θ h m
          + (1 - PathSample.hostPauseWeight θ h m) * PathSample.hostPauseMean₂ θ h m) := by
    funext m u; unfold hostPauseRateM hostBlockLoadM PathSample.hostBlockLoad
    simp only [Fin.isValue, ↓reduceIte, hgph]
  have hr1 : hostPauseRateM θ h 1 = fun m u =>
      (1 - PathSample.hostPauseWeight θ h m) * PathSample.hostBlockLoad θ h m u 0
        / (PathSample.hostPauseWeight θ h m * PathSample.hostPauseMean₁ θ h m
          + (1 - PathSample.hostPauseWeight θ h m) * PathSample.hostPauseMean₂ θ h m) := by
    funext m u; unfold hostPauseRateM hostBlockLoadM PathSample.hostBlockLoad
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hgph]
  simp only [hrh, regimeCumIntensityM, hr0, hr1, valueAfter_eq (hrc.hostPause_rc h _ _ _)]
  rfl

private theorem noArqLinkPausedRawM_eq_raw {θ : HyperPaths H R} {ω : DynPaths H R}
    (hrc : PathsRightCont θ ω) (i j : H) :
    noArqLinkPausedRawM (θ, ω) i j = linkPausedRaw θ ω i j := by
  funext t
  rw [linkPausedRaw_eq_rate]
  unfold noArqLinkPausedRawM noArqSwitchedCoxRawM switchedCoxRaw
  have hrl : ∀ u, regimeIdxM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u
      = regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u := fun u => by
    unfold regimeIdxM regimeIdx; rw [valueAfter_eq (hrc.swLink_rc i j _)]
  have hgpl : ∀ idx u, linkGPM θ i j idx u = PathSample.linkGP θ i j idx u := fun idx u =>
    valueAfter_eq (hrc.linkMod_rc i j idx _)
  have hr : ∀ ph, linkPauseRateM θ i j ph = linkPauseRate θ i j ph := fun ph => by
    funext m u; unfold linkPauseRateM linkPauseRate linkBlockLoadM PathSample.linkBlockLoad
    simp only [hgpl]
  simp only [hrl, regimeCumIntensityM, hr, valueAfter_eq (hrc.linkPause_rc i j _ _ _)]
  rfl

private theorem outageRateM_eq_raw {θ : HyperPaths H R} {ω : DynPaths H R}
    (hrc : PathsRightCont θ ω) (i j : H) (ph : Fin 2) :
    outageRateM θ i j ph = outRateG θ i j ph := by
  have hgpl : ∀ idx u, linkGPM θ i j idx u = PathSample.linkGP θ i j idx u := fun idx u =>
    valueAfter_eq (hrc.linkMod_rc i j idx _)
  funext m u; unfold outageRateM outRateG linkBlockLoadM PathSample.linkBlockLoad
  simp only [hgpl]

private theorem noArqOutageRawM_eq_raw {θ : HyperPaths H R} {ω : DynPaths H R}
    (hrc : PathsRightCont θ ω) (i j : H) :
    noArqOutageRawM (θ, ω) i j = outageRaw θ ω i j := by
  funext t
  rw [outageRaw_eq_rate]
  unfold noArqOutageRawM noArqSwitchedCoxRawM switchedCoxRaw
  have hrl : ∀ u, regimeIdxM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u
      = regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u := fun u => by
    unfold regimeIdxM regimeIdx; rw [valueAfter_eq (hrc.swLink_rc i j _)]
  simp only [hrl, regimeCumIntensityM, outageRateM_eq_raw hrc,
    valueAfter_eq (hrc.outage_rc i j _ _ _)]
  rfl

private theorem hostPausedRaw_rightContinuous {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (hrc : PathsRightCont θ ω) (h : H) (t : Time) :
    ContinuousWithinAt (hostPausedRaw θ ω h) (Set.Ici t) t :=
  switchedCoxRaw_rightContinuous (hreg.swHost_zero h) (hreg.swHost_mono h)
    (PathSample.logNorm_pos _ _ _).le
    (M₁ := fun m => (hostPauseRate_props hreg h 0 m).2.2.choose)
    (M₂ := fun m => (hostPauseRate_props hreg h 1 m).2.2.choose)
    (fun m => (hostPauseRate_props hreg h 0 m).1) (fun m => (hostPauseRate_props hreg h 1 m).1)
    (fun m => (hostPauseRate_props hreg h 0 m).2.1) (fun m => (hostPauseRate_props hreg h 1 m).2.1)
    (fun m => (hostPauseRate_props hreg h 0 m).2.2.choose_spec)
    (fun m => (hostPauseRate_props hreg h 1 m).2.2.choose_spec)
    (fun m => hreg.hostPause_zero h 0 m) (fun m => hreg.hostPause_zero h 1 m)
    (fun m => hrc.hostPause_rc h 0 m) (fun m => hrc.hostPause_rc h 1 m) t

private theorem linkPausedRaw_rightContinuous {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (hrc : PathsRightCont θ ω) (i j : H) (t : Time) :
    ContinuousWithinAt (linkPausedRaw θ ω i j) (Set.Ici t) t :=
  switchedCoxRaw_rightContinuous (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le
    (M₁ := fun m => (linkPauseRate_props hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (linkPauseRate_props hreg i j 1 m).2.2.choose)
    (fun m => (linkPauseRate_props hreg i j 0 m).1) (fun m => (linkPauseRate_props hreg i j 1 m).1)
    (fun m => (linkPauseRate_props hreg i j 0 m).2.1)
    (fun m => (linkPauseRate_props hreg i j 1 m).2.1)
    (fun m => (linkPauseRate_props hreg i j 0 m).2.2.choose_spec)
    (fun m => (linkPauseRate_props hreg i j 1 m).2.2.choose_spec)
    (fun m => hreg.linkPause_zero i j 0 m) (fun m => hreg.linkPause_zero i j 1 m)
    (fun m => hrc.linkPause_rc i j 0 m) (fun m => hrc.linkPause_rc i j 1 m) t

private theorem outageRaw_rightContinuous {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (hrc : PathsRightCont θ ω) (i j : H) (t : Time) :
    ContinuousWithinAt (outageRaw θ ω i j) (Set.Ici t) t :=
  switchedCoxRaw_rightContinuous (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le
    (M₁ := fun m => (outageRate_props hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (outageRate_props hreg i j 1 m).2.2.choose)
    (fun m => (outageRate_props hreg i j 0 m).1) (fun m => (outageRate_props hreg i j 1 m).1)
    (fun m => (outageRate_props hreg i j 0 m).2.1) (fun m => (outageRate_props hreg i j 1 m).2.1)
    (fun m => (outageRate_props hreg i j 0 m).2.2.choose_spec)
    (fun m => (outageRate_props hreg i j 1 m).2.2.choose_spec)
    (fun m => hreg.outage_zero i j 0 m) (fun m => hreg.outage_zero i j 1 m)
    (fun m => hrc.outage_rc i j 0 m) (fun m => hrc.outage_rc i j 1 m) t

private theorem hostPausedRaw_monotone {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (h : H) : Monotone (hostPausedRaw θ ω h) :=
  switchedCoxRaw_monotone (hreg.swHost_zero h) (hreg.swHost_mono h)
    (PathSample.logNorm_pos _ _ _).le
    (M₁ := fun m => (hostPauseRate_props hreg h 0 m).2.2.choose)
    (M₂ := fun m => (hostPauseRate_props hreg h 1 m).2.2.choose)
    (fun m => (hostPauseRate_props hreg h 0 m).1) (fun m => (hostPauseRate_props hreg h 1 m).1)
    (fun m => (hostPauseRate_props hreg h 0 m).2.1) (fun m => (hostPauseRate_props hreg h 1 m).2.1)
    (fun m => (hostPauseRate_props hreg h 0 m).2.2.choose_spec)
    (fun m => (hostPauseRate_props hreg h 1 m).2.2.choose_spec)
    (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.hostPause_zero h 0 m) (fun m => hreg.hostPause_zero h 1 m)
    (fun m => hreg.hostPause_mono h 0 m) (fun m => hreg.hostPause_mono h 1 m)

private theorem linkPausedRaw_monotone {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (i j : H) : Monotone (linkPausedRaw θ ω i j) :=
  switchedCoxRaw_monotone (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le
    (M₁ := fun m => (linkPauseRate_props hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (linkPauseRate_props hreg i j 1 m).2.2.choose)
    (fun m => (linkPauseRate_props hreg i j 0 m).1) (fun m => (linkPauseRate_props hreg i j 1 m).1)
    (fun m => (linkPauseRate_props hreg i j 0 m).2.1)
    (fun m => (linkPauseRate_props hreg i j 1 m).2.1)
    (fun m => (linkPauseRate_props hreg i j 0 m).2.2.choose_spec)
    (fun m => (linkPauseRate_props hreg i j 1 m).2.2.choose_spec)
    (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.linkPause_zero i j 0 m) (fun m => hreg.linkPause_zero i j 1 m)
    (fun m => hreg.linkPause_mono i j 0 m) (fun m => hreg.linkPause_mono i j 1 m)

private theorem outageRaw_monotone' {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (i j : H) : Monotone (outageRaw θ ω i j) :=
  switchedCoxRaw_monotone (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le
    (M₁ := fun m => (outageRate_props hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (outageRate_props hreg i j 1 m).2.2.choose)
    (fun m => (outageRate_props hreg i j 0 m).1) (fun m => (outageRate_props hreg i j 1 m).1)
    (fun m => (outageRate_props hreg i j 0 m).2.1) (fun m => (outageRate_props hreg i j 1 m).2.1)
    (fun m => (outageRate_props hreg i j 0 m).2.2.choose_spec)
    (fun m => (outageRate_props hreg i j 1 m).2.2.choose_spec)
    (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun m => hreg.outage_zero i j 0 m) (fun m => hreg.outage_zero i j 1 m)
    (fun m => hreg.outage_mono i j 0 m) (fun m => hreg.outage_mono i j 1 m)

private theorem shiftPaths_rightCont {θ : HyperPaths H R} {ω : DynPaths H R}
    (hrc : PathsRightCont θ ω) (dep : Deployment H R) (Δ : H → ℝ) :
    PathsRightCont (shiftHyperPaths dep Δ θ) (shiftDynPaths dep Δ θ ω) where
  swHost_rc h t := (continuousWithinAt_Ici_add_const _ (hrc.swHost_rc h) t).sub
    continuousWithinAt_const
  swLink_rc i j t := (continuousWithinAt_Ici_add_const _ (hrc.swLink_rc i j) t).sub
    continuousWithinAt_const
  hostMod_rc h idx t := continuousWithinAt_Ici_add_const _ (hrc.hostMod_rc h idx) t
  linkMod_rc i j idx t := continuousWithinAt_Ici_add_const _ (hrc.linkMod_rc i j idx) t
  devMod_rc x idx t := continuousWithinAt_Ici_add_const _ (hrc.devMod_rc x idx) t
  hostWander_rc h k t := continuousWithinAt_Ici_add_const _ (hrc.hostWander_rc h k) t
  devWander_rc x k t := continuousWithinAt_Ici_add_const _ (hrc.devWander_rc x k) t
  devReport_rc x t := continuousWithinAt_Ici_add_const _ (hrc.devReport_rc x) t
  txJit_rc h t := (continuousWithinAt_Ici_add_const _ (hrc.txJit_rc h) t).sub
    continuousWithinAt_const
  rxJit_rc h t := (continuousWithinAt_Ici_add_const _ (hrc.rxJit_rc h) t).sub
    continuousWithinAt_const
  ownJit_rc i j t := (continuousWithinAt_Ici_add_const _ (hrc.ownJit_rc i j) t).sub
    continuousWithinAt_const
  routeJmp_rc i j t := (continuousWithinAt_Ici_add_const _ (hrc.routeJmp_rc i j) t).sub
    continuousWithinAt_const
  hostPause_rc h ph _ t := (continuousWithinAt_Ici_add_const _ (hrc.hostPause_rc h ph _) t).sub
    continuousWithinAt_const
  hostStorm_rc h ph _ t := (continuousWithinAt_Ici_add_const _ (hrc.hostStorm_rc h ph _) t).sub
    continuousWithinAt_const
  linkPause_rc i j ph _ t := (continuousWithinAt_Ici_add_const _ (hrc.linkPause_rc i j ph _) t).sub
    continuousWithinAt_const
  outage_rc i j ph _ t := (continuousWithinAt_Ici_add_const _ (hrc.outage_rc i j ph _) t).sub
    continuousWithinAt_const
  stormLoss_rc i j ph _ t := (continuousWithinAt_Ici_add_const _ (hrc.stormLoss_rc i j ph _) t).sub
    continuousWithinAt_const
  devBias_rc x ph _ t := (continuousWithinAt_Ici_add_const _ (hrc.devBias_rc x ph _) t).sub
    continuousWithinAt_const
  macHol_rc i j ph _ t := (continuousWithinAt_Ici_add_const _ (hrc.macHol_rc i j ph _) t).sub
    continuousWithinAt_const

private theorem linkBlockLoad_shiftHyper (dep : Deployment H R) (Δ : H → ℝ)
    (θ : HyperPaths H R) (i j : H) (m : ℤ) (u : Time) (k : Fin 2) :
    PathSample.linkBlockLoad (shiftHyperPaths dep Δ θ) i j m u k
      = PathSample.linkBlockLoad θ i j (m + linkSwIdx θ Δ i j) (u - Δ i) k := by
  have hgp : ∀ idx, PathSample.linkGP (shiftHyperPaths dep Δ θ) i j idx u
      = PathSample.linkGP θ i j idx (u - Δ i) := fun idx => by
    unfold PathSample.linkGP
    have hmt : shiftHyperPaths dep Δ θ (.linkModTimeG i j idx) = θ (.linkModTimeG i j idx) := rfl
    exact congrArg (θ (.linkModGP i j idx)) (by rw [hmt]; ring)
  unfold PathSample.linkBlockLoad PathSample.xiPairNet PathSample.xiNet
  simp only [hgp]; rfl

private theorem linkPausedRaw_shift {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (i j : H) (t : Time)
    {k₀ : ℤ} (hk₀ : θ (.swLinkCells i j) (PathSample.linkSwRate θ i j * t) = (k₀ : ℝ)) (u : Time) :
    linkPausedRaw (shiftHyperPaths dep (fun _ => -t) θ)
        (shiftDynPaths dep (fun _ => -t) θ ω) i j u
      = linkPausedRaw θ ω i j (u + t) - linkPausedRaw θ ω i j t := by
  let Δ : H → ℝ := fun _ => -t
  have hk₀' : θ (.swLinkCells i j) (-(PathSample.linkSwRate θ i j * Δ i)) = (k₀ : ℝ) := by
    simpa [Δ] using hk₀
  have hk_idx : linkSwIdx θ Δ i j = k₀ := by unfold linkSwIdx; rw [hk₀', Int.floor_intCast]
  have h1 := switchedCoxRaw_shift (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le hk₀'
    (rate₁ := linkPauseRate θ i j 0) (rate₂ := linkPauseRate θ i j 1)
    (mean₁ := PathSample.linkPauseMean₁ θ i j) (mean₂ := PathSample.linkPauseMean₂ θ i j)
    (M₁ := fun m => (linkPauseRate_props hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (linkPauseRate_props hreg i j 1 m).2.2.choose)
    (fun m => (linkPauseRate_props hreg i j 0 m).1) (fun m => (linkPauseRate_props hreg i j 1 m).1)
    (fun m => (linkPauseRate_props hreg i j 0 m).2.1)
    (fun m => (linkPauseRate_props hreg i j 1 m).2.1)
    (fun m => (linkPauseRate_props hreg i j 0 m).2.2.choose_spec)
    (fun m => (linkPauseRate_props hreg i j 1 m).2.2.choose_spec)
    (fun m => hreg.linkPause_zero i j 0 m) (fun m => hreg.linkPause_zero i j 1 m) u
  rw [linkPausedRaw_eq_rate, linkPausedRaw_eq_rate]
  have hm1 : PathSample.linkPauseMean₁ (shiftHyperPaths dep Δ θ) i j
      = fun m => PathSample.linkPauseMean₁ θ i j (m + k₀) := funext fun m => by rw [← hk_idx]; rfl
  have hm2 : PathSample.linkPauseMean₂ (shiftHyperPaths dep Δ θ) i j
      = fun m => PathSample.linkPauseMean₂ θ i j (m + k₀) := funext fun m => by rw [← hk_idx]; rfl
  have hw : PathSample.linkPauseWeight (shiftHyperPaths dep Δ θ) i j
      = fun m => PathSample.linkPauseWeight θ i j (m + k₀) := funext fun m => by rw [← hk_idx]; rfl
  have hr : ∀ ph, linkPauseRate (shiftHyperPaths dep Δ θ) i j ph
      = fun m v => linkPauseRate θ i j ph (m + k₀) (v - Δ i) := fun ph => by
    funext m v; unfold linkPauseRate; rw [hw, hm1, hm2, linkBlockLoad_shiftHyper, hk_idx]
  have hp : ∀ ph, (fun m => shiftDynPaths dep Δ θ ω (.linkPauseCells i j ph m))
      = fun m v => ω (.linkPauseCells i j ph (m + k₀))
          (v + regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (linkPauseRate θ i j ph) (m + k₀) (-Δ i))
        - ω (.linkPauseCells i j ph (m + k₀))
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (linkPauseRate θ i j ph) (m + k₀) (-Δ i)) := fun ph =>
    funext fun m => funext fun v => by rw [← hk_idx]; rfl
  have hsw : (shiftHyperPaths dep Δ θ) (.swLinkCells i j)
      = fun v => θ (.swLinkCells i j) (v + -(PathSample.linkSwRate θ i j * Δ i))
        - θ (.swLinkCells i j) (-(PathSample.linkSwRate θ i j * Δ i)) := rfl
  have hlam : PathSample.linkSwRate (shiftHyperPaths dep Δ θ) i j
      = PathSample.linkSwRate θ i j := rfl
  rw [hsw, hlam, hr 0, hr 1, hm1, hm2, hp 0, hp 1]
  have hut : u - Δ i = u + t := by dsimp only [Δ]; ring
  have hnt : -Δ i = t := by dsimp only [Δ]; ring
  rw [← hut, ← hnt]
  exact h1

private theorem outageRaw_shift {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (i j : H) (t : Time)
    {k₀ : ℤ} (hk₀ : θ (.swLinkCells i j) (PathSample.linkSwRate θ i j * t) = (k₀ : ℝ)) (u : Time) :
    outageRaw (shiftHyperPaths dep (fun _ => -t) θ)
        (shiftDynPaths dep (fun _ => -t) θ ω) i j u
      = outageRaw θ ω i j (u + t) - outageRaw θ ω i j t := by
  let Δ : H → ℝ := fun _ => -t
  have hk₀' : θ (.swLinkCells i j) (-(PathSample.linkSwRate θ i j * Δ i)) = (k₀ : ℝ) := by
    simpa [Δ] using hk₀
  have hk_idx : linkSwIdx θ Δ i j = k₀ := by unfold linkSwIdx; rw [hk₀', Int.floor_intCast]
  have h1 := switchedCoxRaw_shift (hreg.swLink_zero i j) (hreg.swLink_mono i j)
    (PathSample.logNorm_pos _ _ _).le hk₀'
    (rate₁ := outRateG θ i j 0) (rate₂ := outRateG θ i j 1)
    (mean₁ := PathSample.outageMean₁ θ i j) (mean₂ := PathSample.outageMean₂ θ i j)
    (M₁ := fun m => (outageRate_props hreg i j 0 m).2.2.choose)
    (M₂ := fun m => (outageRate_props hreg i j 1 m).2.2.choose)
    (fun m => (outageRate_props hreg i j 0 m).1) (fun m => (outageRate_props hreg i j 1 m).1)
    (fun m => (outageRate_props hreg i j 0 m).2.1) (fun m => (outageRate_props hreg i j 1 m).2.1)
    (fun m => (outageRate_props hreg i j 0 m).2.2.choose_spec)
    (fun m => (outageRate_props hreg i j 1 m).2.2.choose_spec)
    (fun m => hreg.outage_zero i j 0 m) (fun m => hreg.outage_zero i j 1 m) u
  rw [outageRaw_eq_rate, outageRaw_eq_rate]
  have hm1 : PathSample.outageMean₁ (shiftHyperPaths dep Δ θ) i j
      = fun m => PathSample.outageMean₁ θ i j (m + k₀) := funext fun m => by rw [← hk_idx]; rfl
  have hm2 : PathSample.outageMean₂ (shiftHyperPaths dep Δ θ) i j
      = fun m => PathSample.outageMean₂ θ i j (m + k₀) := funext fun m => by rw [← hk_idx]; rfl
  have hw : PathSample.outageWeight (shiftHyperPaths dep Δ θ) i j
      = fun m => PathSample.outageWeight θ i j (m + k₀) := funext fun m => by rw [← hk_idx]; rfl
  have hr : ∀ ph, outRateG (shiftHyperPaths dep Δ θ) i j ph
      = fun m v => outRateG θ i j ph (m + k₀) (v - Δ i) := fun ph => by
    funext m v; unfold outRateG; rw [hw, hm1, hm2, linkBlockLoad_shiftHyper, hk_idx]
  have hp : ∀ ph, (fun m => shiftDynPaths dep Δ θ ω (.outageCells i j ph m))
      = fun m v => ω (.outageCells i j ph (m + k₀))
          (v + regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (outRateG θ i j ph) (m + k₀) (-Δ i))
        - ω (.outageCells i j ph (m + k₀))
          (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
            (outRateG θ i j ph) (m + k₀) (-Δ i)) := fun ph =>
    funext fun m => funext fun v => by rw [← hk_idx]; rfl
  have hsw : (shiftHyperPaths dep Δ θ) (.swLinkCells i j)
      = fun v => θ (.swLinkCells i j) (v + -(PathSample.linkSwRate θ i j * Δ i))
        - θ (.swLinkCells i j) (-(PathSample.linkSwRate θ i j * Δ i)) := rfl
  have hlam : PathSample.linkSwRate (shiftHyperPaths dep Δ θ) i j
      = PathSample.linkSwRate θ i j := rfl
  rw [hsw, hlam, hr 0, hr 1, hm1, hm2, hp 0, hp 1]
  have hut : u - Δ i = u + t := by dsimp only [Δ]; ring
  have hnt : -Δ i = t := by dsimp only [Δ]; ring
  rw [← hut, ← hnt]
  exact h1

/-- Exact shift equivalence of `linkOutageAtM` on right-continuous regular paths whenever the
link switching counter takes an integer value at `linkSwRate * t`. -/
private theorem shiftPathsM_mem_linkOutageAtM_iff {θ : HyperPaths H R} {ω : DynPaths H R}
    (hreg : PathsRegular θ ω) (hrc : PathsRightCont θ ω) (dep : Deployment H R)
    (i j : H) (t : Time)
    (hint : ∃ k₀ : ℤ, θ (.swLinkCells i j) (PathSample.linkSwRate θ i j * t) = (k₀ : ℝ)) :
    shiftPathsM dep (fun _ => -t) (θ, ω) ∈ linkOutageAtM i j 0 ↔ (θ, ω) ∈ linkOutageAtM i j t := by
  obtain ⟨k₀, hk₀⟩ := hint
  rw [shiftPathsM_eq_shiftPaths hrc dep (fun _ => -t)]
  set θ' := shiftHyperPaths dep (fun _ => -t) θ
  set ω' := shiftDynPaths dep (fun _ => -t) θ ω
  have hrc' : PathsRightCont θ' ω' := shiftPaths_rightCont hrc dep (fun _ => -t)
  have hlp_sh := linkPausedRaw_shift hreg dep i j t hk₀
  have hout_sh := outageRaw_shift hreg dep i j t hk₀
  have hrc_lp := linkPausedRaw_rightContinuous hreg hrc i j
  have hrc_out := outageRaw_rightContinuous hreg hrc i j
  have hrc_lp' : ∀ u, ContinuousWithinAt (linkPausedRaw θ' ω' i j) (Set.Ici u) u := fun u => by
    rw [show linkPausedRaw θ' ω' i j = fun v => linkPausedRaw θ ω i j (v + t)
      - linkPausedRaw θ ω i j t from funext hlp_sh]
    exact (continuousWithinAt_Ici_add_const t hrc_lp u).sub continuousWithinAt_const
  have hrc_out' : ∀ u, ContinuousWithinAt (outageRaw θ' ω' i j) (Set.Ici u) u := fun u => by
    rw [show outageRaw θ' ω' i j = fun v => outageRaw θ ω i j (v + t)
      - outageRaw θ ω i j t from funext hout_sh]
    exact (continuousWithinAt_Ici_add_const t hrc_out u).sub continuousWithinAt_const
  simp only [linkOutageAtM, Set.mem_ofPred_eq, noArqLinkPausedRawM_eq_raw hrc',
    noArqLinkPausedRawM_eq_raw hrc, noArqOutageRawM_eq_raw hrc', noArqOutageRawM_eq_raw hrc]
  have hbl_lp := backlogM_shift hrc_lp hrc_lp' hlp_sh 0
  rw [zero_add] at hbl_lp
  have hbl_out := backlogM_shift hrc_out hrc_out' hout_sh (backlogM (linkPausedRaw θ ω i j) t)
  rw [hbl_lp, zero_add, hbl_out, add_comm]

private theorem ae_int_pausedPath_dirac_one (u : Time) :
    ∀ᵐ c ∂cellsLaw 1 (Measure.dirac (1 : ℝ)), ∃ k : ℤ, pausedPath c u = (k : ℝ) := by
  have h0 : Measure.dirac (1 : ℝ) (Set.Iic 0) = 0 := by simp
  have hep : StreamingWorld.IsEpisodePath 1 (Measure.dirac 1)
      (fun s (ω : Cells) => pausedPath ω s) (cellsLaw 1 (Measure.dirac 1)) :=
    { zero := pausedPath_zero
      monotone := pausedPath_monotone
      rightContinuous := pausedPath_rightContinuous
      increments := GenerativeWorld.hasIndepIncrements_pausedPath 1 _ h0
      law := fun s t hst => by
        simpa using GenerativeWorld.hasLaw_pausedPath_sub 1 _ h0 hst }
  exact hep.ae_int_at_dirac_one u

/-- **Exact time-shift invariance of `linkOutageAtM` given ANY static hyperparameter draw `θ_s`:**
for every `t : Time`, shifting all dynamic coordinates by `-t` preserves `condPathMeasure` and
identifies `linkOutageAtM i j t` with `linkOutageAtM i j 0`. -/
theorem condPathMeasure_linkOutageAtM_eq (dep : Deployment H R) (i j : H) (t : Time)
    (θ_s : StaticHyperSpace H R) :
    condPathMeasure {q | assemblePaths (extractStaticHyper θ_s) q ∈ linkOutageAtM i j t}
      = condPathMeasure {q | assemblePaths (extractStaticHyper θ_s) q ∈ linkOutageAtM i j 0} := by
  let Δ : H → ℝ := fun _ => -t
  let θ_sp := extractStaticHyper θ_s
  have hmp_sh := mp_shiftCondPathsM dep Δ θ_sp
  have hS0 : MeasurableSet {q : DynHyperPaths H R × DynPaths H R |
      assemblePaths θ_sp q ∈ linkOutageAtM i j 0} :=
    (measurableSet_linkOutageAtM i j 0).preimage
      (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id))
  have hSt : MeasurableSet {q : DynHyperPaths H R × DynPaths H R |
      assemblePaths θ_sp q ∈ linkOutageAtM i j t} :=
    (measurableSet_linkOutageAtM i j t).preimage
      (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id))
  have hmp_ex : MeasurePreserving (extractCond (H := H) (R := R)) condMeasure condPathMeasure :=
    ⟨measurable_extractCond, map_extractCond_eq⟩
  rw [← hmp_sh.measure_preimage hS0.nullMeasurableSet,
    ← hmp_ex.measure_preimage hSt.nullMeasurableSet,
    ← hmp_ex.measure_preimage (hS0.preimage hmp_sh.measurable).nullMeasurableSet]
  refine measure_congr ?_
  have hmp_sw : MeasurePreserving (fun q : DynHyperSpace H R × DynSpace H R =>
      q.1 ⟨.swLinkCells i j, rfl⟩) condMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) :=
    (measurePreserving_eval_infinitePi (fun c : DynHyperCoord H R => hyperCoordLaw c.1)
      ⟨.swLinkCells i j, rfl⟩).comp MeasureTheory.measurePreserving_fst
  let lam := PathSample.logNorm (Real.log (1 / 300)) 1 (θ_s ⟨.swLinkRateG i j, rfl⟩)
  have hae := hmp_sw.quasiMeasurePreserving.ae (ae_int_pausedPath_dirac_one (lam * t))
  filter_upwards [hae] with q hq
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [assemblePaths_shiftCondPathsM, ← extractPaths_assembleRaw θ_s q]
  have hrate : PathSample.linkSwRate (extractHyper (assembleRaw θ_s q).1) i j = lam := rfl
  have hint : ∃ k₀ : ℤ, extractHyper (assembleRaw θ_s q).1 (.swLinkCells i j)
      (PathSample.linkSwRate (extractHyper (assembleRaw θ_s q).1) i j * t) = (k₀ : ℝ) := by
    rw [hrate]; exact hq
  exact (shiftPathsM_mem_linkOutageAtM_iff
    (extractRegular (assembleRaw θ_s q).1 (assembleRaw θ_s q).2)
    (extractRightCont (assembleRaw θ_s q).1 (assembleRaw θ_s q).2) dep i j t hint).symm

private theorem pauseLaw_dirac_one_zero_ge' (c : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ pauseLaw c (Measure.dirac (1 : ℝ)) {0} := by
  unfold pauseLaw
  rw [Measure.sum_apply _ (measurableSet_singleton 0)]
  refine le_trans ?_ (le_tsum (f := fun n : ℕ =>
    (poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n) {0}) 0)
  rw [smul_apply, smul_eq_mul, sumLaw, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ)),
    mul_one, poissonMeasure_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, le_refl]

private theorem pauseLaw_unitExp_Ioi_ge' (c : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal ((c : ℝ) * Real.exp (-(c : ℝ) - a)) ≤ pauseLaw c unitExp (Set.Ioi a) := by
  unfold pauseLaw
  rw [Measure.sum_apply _ measurableSet_Ioi]
  refine le_trans ?_ (le_tsum (f := fun n : ℕ =>
    (poissonMeasure c {n} • sumLaw unitExp n) (Set.Ioi a)) 1)
  have hsum1 : sumLaw unitExp 1 = unitExp := by simp [sumLaw]
  have hIoi : unitExp (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
    have hcompl : Set.Ioi a = (Set.Iic a)ᶜ := by ext x; simp
    rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic]
    have hIic : unitExp (Set.Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
      unfold unitExp expMeasure gammaMeasure
      rw [withDensity_apply _ measurableSet_Iic]
      have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one a
      simp only [ha, ↓reduceIte, one_mul] at h; exact h
    rw [hIic, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    congr 1; ring
  rw [smul_apply, hsum1, smul_eq_mul, poissonMeasure_singleton, hIoi,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [show -(c : ℝ) - a = -(c : ℝ) + (-a) by ring, Real.exp_add]; ring

private theorem unitExp_Iic_zero' : unitExp (Set.Iic 0) = 0 := by
  unfold unitExp expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Iic]
  have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one 0
  simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self,
    ENNReal.ofReal_zero] at h
  exact h

/-- Strictly positive probability that link `(i, j)` stays in regime `0` throughout `[-1, 0]`. -/
private theorem hyperMeasure_linkSw_zero_pos (i j : H) :
    0 < hyperMeasure {θ : HyperSpace H R |
      pausedPath (θ (.swLinkCells i j)) (-PathSample.linkSwRate (extractHyper θ) i j) = 0} := by
  classical
  let P : HyperCoord H R → Prop := fun c => c = .swLinkCells i j
  let e := splitPiEquiv P (HyperCoord.Val (H := H) (R := R))
  have hmp := measurePreserving_splitPiEquiv P (hyperCoordLaw (H := H) (R := R))
  let cSw : {c : HyperCoord H R // P c} := ⟨.swLinkCells i j, rfl⟩
  let S : Set (HyperSpace H R) :=
    {θ | pausedPath (θ (.swLinkCells i j)) (-PathSample.linkSwRate (extractHyper θ) i j) = 0}
  have hSm : MeasurableSet S := by
    have hlam : Measurable fun θ : HyperSpace H R => -PathSample.linkSwRate (extractHyper θ) i j :=
      ((measurable_logNorm' _ _).comp (measurable_pi_apply (HyperCoord.swLinkRateG i j))).neg
    have hpp : Measurable fun θ : HyperSpace H R =>
        pausedPath (θ (.swLinkCells i j)) (-PathSample.linkSwRate (extractHyper θ) i j) := by
      have h1 : (fun θ : HyperSpace H R =>
            pausedPath (θ (.swLinkCells i j)) (-PathSample.linkSwRate (extractHyper θ) i j))
          = (fun q : (Time → ℝ) × ℝ => valueAfter q.1 q.2) ∘
              fun θ => (pausedPath (θ (.swLinkCells i j)),
                -PathSample.linkSwRate (extractHyper θ) i j) :=
        funext fun θ => (valueAfter_eq (pausedPath_rightContinuous _ _)).symm
      rw [h1]
      exact measurable_valueAfter.comp
        (((measurable_pi_iff.mpr measurable_pausedPath).comp
          (measurable_pi_apply (HyperCoord.swLinkCells i j))).prodMk hlam)
    exact hpp (measurableSet_singleton 0)
  have hpre : e ⁻¹' (e.symm ⁻¹' S) = S := by ext θ; simp
  change 0 < (Measure.infinitePi hyperCoordLaw) S
  rw [← hpre, hmp.measure_preimage (hSm.preimage e.symm.measurable).nullMeasurableSet,
    Measure.prod_apply_symm (hSm.preimage e.symm.measurable),
    lintegral_pos_iff_support (measurable_measure_prodMk_right (hSm.preimage e.symm.measurable))]
  have hsupp : Function.support (fun x =>
      (Measure.infinitePi fun c : {c : HyperCoord H R // P c} => hyperCoordLaw c.1)
        ((fun y => (y, x)) ⁻¹' (e.symm ⁻¹' S))) = Set.univ := by
    ext x; simp only [Function.mem_support, Set.mem_univ, iff_true]
    have hne : (HyperCoord.swLinkRateG (H := H) (R := R) i j) ≠ .swLinkCells i j := by
      intro h; cases h
    set lam := PathSample.logNorm (Real.log (1 / 300)) 1 (x ⟨.swLinkRateG i j, hne⟩)
    have hlam_pos : 0 < lam := PathSample.logNorm_pos _ _ _
    have hmp_ev : MeasurePreserving
        (fun y : (c : {c : HyperCoord H R // P c}) → c.1.Val => y cSw)
        (Measure.infinitePi fun c : {c : HyperCoord H R // P c} => hyperCoordLaw c.1)
        (cellsLaw 1 (Measure.dirac (1 : ℝ))) := measurePreserving_eval_infinitePi _ cSw
    have hF0 : Measure.dirac (1 : ℝ) (Set.Iic 0) = 0 := by simp
    have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) hF0
      (s := -lam) (t := 0) (neg_nonpos.mpr hlam_pos.le)
    have hsub : (fun c : Cells => pausedPath c 0 - pausedPath c (-lam))
        = fun c => -pausedPath c (-lam) := funext fun c => by rw [pausedPath_zero, zero_sub]
    rw [hsub, NNReal.coe_one, one_mul, zero_sub, neg_neg] at hlaw
    have hmp_sub : MeasurePreserving (fun c : Cells => -pausedPath c (-lam))
        (cellsLaw 1 (Measure.dirac (1 : ℝ)))
        (pauseLaw (Real.toNNReal lam) (Measure.dirac (1 : ℝ))) :=
      ⟨(measurable_pausedPath (-lam)).neg, hlaw.map_eq⟩
    have hpre0 : ((fun c : Cells => -pausedPath c (-lam))
          ∘ (fun y : (c : {c : HyperCoord H R // P c}) → c.1.Val => y cSw)) ⁻¹' {0}
        = (fun y => (y, x)) ⁻¹' (e.symm ⁻¹' S) := by
      ext y
      have hr : PathSample.linkSwRate (extractHyper (e.symm (y, x))) i j = lam := by
        unfold PathSample.linkSwRate
        change PathSample.logNorm (Real.log (1 / 300)) 1
          (if h : P (.swLinkRateG i j) then y ⟨_, h⟩ else x ⟨_, h⟩) = lam
        rw [dite_eq_right hne]
      have hc : (e.symm (y, x)) (.swLinkCells i j) = y cSw := by
        change (if h : P (.swLinkCells i j) then y ⟨_, h⟩ else x ⟨_, h⟩) = y cSw
        exact dite_eq_left rfl
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, neg_eq_zero, S,
        Set.mem_ofPred_eq, hr, hc]
    rw [← hpre0,
      (hmp_sub.comp hmp_ev).measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      (pauseLaw_dirac_one_zero_ge' _)).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

private def outageJumpEvent0 (i j : H) : Set (UnifiedSpace H R) :=
  {p | max 0 (backlogM (noArqLinkPausedRawM (extractPaths p) i j) 0) + 1
      < PathSample.outageMean₁ (extractHyper p.1) i j 0
        * (-pausedPath (p.2 (.outageCells i j 0 0))
            (regimeCumIntensityM (extractHyper p.1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper p.1) i j)
              (outageRateM (extractHyper p.1) i j 0) 0 (-1)))}

private theorem measurableSet_outageJumpEvent0 (i j : H) :
    MeasurableSet (outageJumpEvent0 (H := H) (R := R) i j) := by
  have hs₀ : Measurable fun p : UnifiedSpace H R =>
      backlogM (noArqLinkPausedRawM (extractPaths p) i j) 0 :=
    measurable_backlogM_comp ((measurable_noArqLinkPausedRawM i j).comp measurable_extractPaths)
      measurable_const
  have hI_hyp : Measurable fun θ : HyperPaths H R =>
      regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (outageRateM θ i j 0) 0 (-1) :=
    measurable_regimeCumIntensityM_gen (sw := fun θ : HyperPaths H R => θ (.swLinkCells i j))
      (lamSw := fun θ => PathSample.linkSwRate θ i j) (rate := fun θ => outageRateM θ i j 0)
      (meas_swLink' i j)
      ((measurable_logNorm' _ _).comp (measurable_pi_apply (HyperCoord.swLinkRateG i j)))
      (measurable_outageRateM' i j 0) 0 (-1)
  have hI : Measurable fun p : UnifiedSpace H R =>
      regimeCumIntensityM (extractHyper p.1 (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper p.1) i j)
        (outageRateM (extractHyper p.1) i j 0) 0 (-1) :=
    hI_hyp.comp (measurable_extractHyper'.comp measurable_fst)
  have hd₁ : Measurable fun p : UnifiedSpace H R =>
      PathSample.outageMean₁ (extractHyper p.1) i j 0 :=
    (measurable_outageMean₁' i j 0).comp (measurable_extractHyper'.comp measurable_fst)
  have hpath : @Measurable (UnifiedSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun p => pausedPath (p.2 (.outageCells i j 0 0))) :=
    (measurable_pi_iff.mpr measurable_pausedPath).comp
      ((measurable_pi_apply (DynCoord.outageCells i j 0 0)).comp measurable_snd)
  have hpp : Measurable fun p : UnifiedSpace H R =>
      pausedPath (p.2 (.outageCells i j 0 0))
        (regimeCumIntensityM (extractHyper p.1 (.swLinkCells i j))
          (PathSample.linkSwRate (extractHyper p.1) i j)
          (outageRateM (extractHyper p.1) i j 0) 0 (-1)) := by
    have h1 : (fun p : UnifiedSpace H R => pausedPath (p.2 (.outageCells i j 0 0))
          (regimeCumIntensityM (extractHyper p.1 (.swLinkCells i j))
            (PathSample.linkSwRate (extractHyper p.1) i j)
            (outageRateM (extractHyper p.1) i j 0) 0 (-1)))
        = fun p => valueAfter (pausedPath (p.2 (.outageCells i j 0 0)))
            (regimeCumIntensityM (extractHyper p.1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper p.1) i j)
              (outageRateM (extractHyper p.1) i j 0) 0 (-1)) :=
      funext fun p => (valueAfter_eq (pausedPath_rightContinuous _ _)).symm
    rw [h1]
    exact measurable_valueAfter_of' hpath hI
  exact measurableSet_lt ((measurable_const.max hs₀).add measurable_const) (hd₁.mul hpp.neg)

private theorem outageCumIntensity_neg_pos (θ_raw : HyperSpace H R) (ω_raw : DynSpace H R)
    (i j : H)
    (hsw0 : pausedPath (θ_raw (.swLinkCells i j))
      (-PathSample.linkSwRate (extractHyper θ_raw) i j) = 0) :
    0 < -regimeCumIntensityM (extractHyper θ_raw (.swLinkCells i j))
      (PathSample.linkSwRate (extractHyper θ_raw) i j)
      (outageRateM (extractHyper θ_raw) i j 0) 0 (-1) := by
  set θ := extractHyper θ_raw
  have hreg := extractRegular θ_raw ω_raw
  have hrc := extractRightCont θ_raw ω_raw
  have hr : outageRateM θ i j 0 = outRateG θ i j 0 := outageRateM_eq_raw hrc i j 0
  have hrg : ∀ u, regimeIdxM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u
      = regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u := fun u => by
    unfold regimeIdxM regimeIdx; rw [valueAfter_eq (hrc.swLink_rc i j _)]
  have hI_raw : -regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (outageRateM θ i j 0) 0 (-1)
      = -regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (outRateG θ i j 0) 0 (-1) := by
    unfold regimeCumIntensityM regimeCumIntensity; simp only [hr, hrg]
  rw [hI_raw]
  unfold regimeCumIntensity
  rw [← intervalIntegral.integral_symm]
  have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 0,
      (if regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u = 0
        then outRateG θ i j 0 0 u else 0) = outRateG θ i j 0 0 u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hlam_nn : 0 ≤ PathSample.linkSwRate θ i j := (PathSample.logNorm_pos _ _ _).le
    have h1 := hreg.swLink_mono i j (show -PathSample.linkSwRate θ i j
      ≤ PathSample.linkSwRate θ i j * u by nlinarith [hu.1])
    have h2 := hreg.swLink_mono i j (show PathSample.linkSwRate θ i j * u ≤ 0 by nlinarith [hu.2])
    have h0 : θ (.swLinkCells i j) (PathSample.linkSwRate θ i j * u) = 0 := by
      have hs0 : θ (.swLinkCells i j) (-PathSample.linkSwRate θ i j) = 0 := hsw0
      linarith [hreg.swLink_zero i j]
    have hreg0 : regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u = 0 := by
      unfold regimeIdx; rw [h0]; simp
    rw [ite_eq_left hreg0]
  rw [intervalIntegral.integral_congr hcongr]
  have hpos_r : ∀ u, 0 < outRateG θ i j 0 0 u := fun u => by
    unfold outRateG PathSample.linkBlockLoad
    simp only [Fin.isValue, ↓reduceIte]
    have hw0 := sigmoid_pos (3 / 2 - 1 / 3 * PathSample.xiPairNet θ i j
      + 1 / 2 * θ (.linkRegimeParam i j 9 0))
    have hw1 := sigmoid_lt_one (3 / 2 - 1 / 3 * PathSample.xiPairNet θ i j
      + 1 / 2 * θ (.linkRegimeParam i j 9 0))
    have hμ : 0 < PathSample.outageWeight θ i j 0 * PathSample.outageMean₁ θ i j 0
        + (1 - PathSample.outageWeight θ i j 0) * PathSample.outageMean₂ θ i j 0 := by
      have := PathSample.logNorm_pos (Real.log (30 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
        (2 / 5) (θ (.linkRegimeParam i j 7 0))
      have := PathSample.logNorm_pos (Real.log (220 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
        (2 / 5) (θ (.linkRegimeParam i j 8 0))
      unfold PathSample.outageWeight PathSample.outageMean₁ PathSample.outageMean₂
      nlinarith
    exact div_pos (mul_pos hw0 (mul_pos (by norm_num) (softmaxLoad_pos _ _))) hμ
  exact intervalIntegral.integral_pos (by norm_num)
    (outageRate_props hreg i j 0 0).1.continuousOn (fun u _ => (hpos_r u).le)
    ⟨0, by norm_num, hpos_r 0⟩

private theorem unifiedMeasure_outageJumpEvent0_pos (i j : H) :
    0 < unifiedMeasure (outageJumpEvent0 (H := H) (R := R) i j) := by
  classical
  let P : DynCoord H R → Prop := fun c => c = .outageCells i j 0 0
  let eD := splitPiEquiv P (DynCoord.Val (H := H) (R := R))
  let φ : UnifiedSpace H R ≃ᵐ
      (HyperSpace H R × ((c : {c : DynCoord H R // ¬ P c}) → c.1.Val))
        × ((c : {c : DynCoord H R // P c}) → c.1.Val) :=
    ((MeasurableEquiv.refl (HyperSpace H R)).prodCongr
      (eD.trans MeasurableEquiv.prodComm)).trans (MeasurableEquiv.prodAssoc ..).symm
  let μP : Measure ((c : {c : DynCoord H R // P c}) → c.1.Val) :=
    Measure.infinitePi fun c => dynCoordLaw c.1
  let μN : Measure ((c : {c : DynCoord H R // ¬ P c}) → c.1.Val) :=
    Measure.infinitePi fun c => dynCoordLaw c.1
  have _ : IsProbabilityMeasure μP := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure μN := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have hmp_φ : MeasurePreserving φ unifiedMeasure ((hyperMeasure.prod μN).prod μP) :=
    (MeasureTheory.measurePreserving_prodAssoc hyperMeasure μN μP).symm.comp
      ((MeasurePreserving.id (hyperMeasure (H := H) (R := R))).prod
        ((Measure.measurePreserving_swap (μ := μP) (ν := μN)).comp
          (measurePreserving_splitPiEquiv P (dynCoordLaw (H := H) (R := R)))))
  have hAm := (measurableSet_outageJumpEvent0 (H := H) (R := R) i j).preimage φ.symm.measurable
  have hpreA : φ ⁻¹' (φ.symm ⁻¹' outageJumpEvent0 i j) = outageJumpEvent0 i j := by ext p; simp
  rw [← hpreA, hmp_φ.measure_preimage hAm.nullMeasurableSet, Measure.prod_apply hAm,
    lintegral_pos_iff_support (measurable_measure_prodMk_left hAm)]
  let G : Set (HyperSpace H R) :=
    {θ | pausedPath (θ (.swLinkCells i j)) (-PathSample.linkSwRate (extractHyper θ) i j) = 0}
  have hG_pos : 0 < (hyperMeasure.prod μN) (G ×ˢ Set.univ) := by
    rw [Measure.prod_prod, measure_univ, mul_one]; exact hyperMeasure_linkSw_zero_pos i j
  refine lt_of_lt_of_le hG_pos (measure_mono fun x hx => ?_)
  show μP (Prod.mk x ⁻¹' (φ.symm ⁻¹' outageJumpEvent0 i j)) ≠ 0
  let cOut : {c : DynCoord H R // P c} := ⟨.outageCells i j 0 0, rfl⟩
  have hneP : Nonempty ((c : {c : DynCoord H R // P c}) → c.1.Val) :=
    ⟨fun c => by rw [c.2]; exact Classical.arbitrary Cells⟩
  let p₀ : UnifiedSpace H R := φ.symm (x, Classical.arbitrary _)
  have hlp_eq : ∀ y, noArqLinkPausedRawM (extractPaths (φ.symm (x, y))) i j
      = noArqLinkPausedRawM (extractPaths p₀) i j := fun y => by
    funext t
    have hcell : ∀ ph m, (φ.symm (x, y)).2 (.linkPauseCells i j ph m)
        = p₀.2 (.linkPauseCells i j ph m) := fun ph m => by
      have hne : ¬ P (.linkPauseCells i j ph m) := by intro h; cases h
      change (if h : P (.linkPauseCells i j ph m) then y ⟨_, h⟩ else x.2 ⟨_, h⟩)
        = (if h : P (.linkPauseCells i j ph m) then _ else x.2 ⟨_, h⟩)
      rw [dite_eq_right hne, dite_eq_right hne]
    unfold noArqLinkPausedRawM noArqSwitchedCoxRawM
    simp only [extractPaths, extractDyn, extractDynCoord, hcell]; rfl
  set I₁ := -regimeCumIntensityM (extractHyper x.1 (.swLinkCells i j))
    (PathSample.linkSwRate (extractHyper x.1) i j) (outageRateM (extractHyper x.1) i j 0) 0 (-1)
  have hI₁_pos : 0 < I₁ := outageCumIntensity_neg_pos x.1 p₀.2 i j hx.1
  set d₁ := PathSample.outageMean₁ (extractHyper x.1) i j 0
  have hd₁_pos : 0 < d₁ := PathSample.logNorm_pos _ _ _
  set s₀ := backlogM (noArqLinkPausedRawM (extractPaths p₀) i j) 0
  set thr := (max 0 s₀ + 1) / d₁
  have hthr_nn : 0 ≤ thr := div_nonneg (by linarith [le_max_left 0 s₀]) hd₁_pos.le
  have hmp_ev : MeasurePreserving
      (fun y : (c : {c : DynCoord H R // P c}) → c.1.Val => y cOut) μP (cellsLaw 1 unitExp) :=
    measurePreserving_eval_infinitePi _ cOut
  have hlaw : HasLaw (fun c : Cells => pausedPath c 0 - pausedPath c (-I₁))
      (pauseLaw (Real.toNNReal I₁) unitExp) (cellsLaw 1 unitExp) := by
    have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero'
      (s := -I₁) (t := 0) (neg_nonpos.mpr hI₁_pos.le)
    have harg : Real.toNNReal ((1 : ℝ≥0) * (0 - (-I₁))) = Real.toNNReal I₁ := by congr 1; simp
    rwa [harg] at h
  have hmp_sub : MeasurePreserving (fun c : Cells => -pausedPath c (-I₁))
      (cellsLaw 1 unitExp) (pauseLaw (Real.toNNReal I₁) unitExp) :=
    ⟨(measurable_pausedPath (-I₁)).neg, by
      have hsub : (fun c : Cells => pausedPath c 0 - pausedPath c (-I₁))
          = fun c => -pausedPath c (-I₁) := funext fun c => by rw [pausedPath_zero, zero_sub]
      rw [← hsub]; exact hlaw.map_eq⟩
  have hpre_sl : ((fun c : Cells => -pausedPath c (-I₁))
        ∘ (fun y : (c : {c : DynCoord H R // P c}) → c.1.Val => y cOut)) ⁻¹' Set.Ioi thr
      = Prod.mk x ⁻¹' (φ.symm ⁻¹' outageJumpEvent0 i j) := by
    ext y
    have hcy : (φ.symm (x, y)).2 (.outageCells i j 0 0) = y cOut := by
      change (if h : P (.outageCells i j 0 0) then y ⟨_, h⟩ else x.2 ⟨_, h⟩) = y cOut
      exact dite_eq_left rfl
    have hIeq : -I₁ = regimeCumIntensityM (extractHyper x.1 (.swLinkCells i j))
        (PathSample.linkSwRate (extractHyper x.1) i j)
        (outageRateM (extractHyper x.1) i j 0) 0 (-1) := neg_neg _
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Ioi, outageJumpEvent0,
      Set.mem_ofPred_eq, hlp_eq, hcy, thr]
    rw [div_lt_iff₀' hd₁_pos, hIeq]
    rfl
  rw [← hpre_sl, (hmp_sub.comp hmp_ev).measure_preimage measurableSet_Ioi.nullMeasurableSet]
  have hc_pos : 0 < (Real.toNNReal I₁ : ℝ) := by rw [Real.coe_toNNReal _ hI₁_pos.le]; exact hI₁_pos
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hc_pos (Real.exp_pos _)))
    (pauseLaw_unitExp_Ioi_ge' _ hthr_nn)).ne'

private theorem outageJumpEvent0_subset (i j : H) (p : UnifiedSpace H R)
    (hpA : p ∈ outageJumpEvent0 i j)
    (htlp : Tame (linkPausedRaw (extractHyper p.1) (extractDyn p.2) i j))
    (htout : Tame (outageRaw (extractHyper p.1) (extractDyn p.2) i j)) :
    extractPaths p ∈ linkOutageAtM i j 0 := by
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  have hreg := extractRegular p.1 p.2
  have hrc := extractRightCont p.1 p.2
  have hml := linkPausedRaw_monotone hreg i j
  have hmo := outageRaw_monotone' hreg i j
  have hrcl := linkPausedRaw_rightContinuous hreg hrc i j
  have hrco := outageRaw_rightContinuous hreg hrc i j
  set s₀ := backlogM (noArqLinkPausedRawM (extractPaths p) i j) 0
  have hs₀_eq : s₀ = backlog (linkPausedRaw θ ω i j) 0 := by
    dsimp only [s₀]; rw [extractPaths, noArqLinkPausedRawM_eq_raw hrc]
    exact backlogM_eq hml hrcl (isBacklog_backlog htlp hml 0)
  have hs₀_nn : 0 ≤ s₀ := by rw [hs₀_eq]; exact backlog_nonneg _ _
  have hbl_eq : backlogM (noArqOutageRawM (extractPaths p) i j) (0 + s₀)
      = backlog (outageRaw θ ω i j) s₀ := by
    rw [zero_add, extractPaths, noArqOutageRawM_eq_raw hrc]
    exact backlogM_eq hmo hrco (isBacklog_backlog htout hmo s₀)
  show 0 < backlogM (noArqOutageRawM (extractPaths p) i j) (0 + s₀)
  rw [hbl_eq]
  have hbl := (isBacklog_backlog htout hmo s₀).1 ⟨-1, by linarith, rfl⟩
  have hmono0 : outageRaw θ ω i j 0 ≤ outageRaw θ ω i j s₀ := hmo hs₀_nn
  have hraw0 : outageRaw θ ω i j 0 = 0 :=
    switchedCoxRaw_zero _ _ _ _ _ (fun m => hreg.outage_zero i j 0 m)
      (fun m => hreg.outage_zero i j 1 m)
  have hI_eq : regimeCumIntensityM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
        (outageRateM θ i j 0) 0 (-1)
      = regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (outRateG θ i j 0) 0 (-1) := by
    have hr : outageRateM θ i j 0 = outRateG θ i j 0 := outageRateM_eq_raw hrc i j 0
    have hrg : ∀ u, regimeIdxM (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u
        = regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) u := fun u => by
      unfold regimeIdxM regimeIdx; rw [valueAfter_eq (hrc.swLink_rc i j _)]
    unfold regimeCumIntensityM regimeCumIntensity; simp only [hr, hrg]
  have hraw_ge : PathSample.outageMean₁ θ i j 0
      * (-ω (.outageCells i j 0 0) (regimeCumIntensity (θ (.swLinkCells i j))
          (PathSample.linkSwRate θ i j) (outRateG θ i j 0) 0 (-1)))
      ≤ -outageRaw θ ω i j (-1) := by
    rw [outageRaw_eq_rate]
    unfold switchedCoxRaw
    rw [← Finset.sum_neg_distrib]
    have h0mem : (0 : ℤ) ∈ Finset.Icc
        (min 0 (regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) (-1)))
        (max 0 (regimeIdx (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j) (-1))) :=
      Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩
    have hph_le : ∀ (ph : Fin 2) (m : ℤ),
        ω (.outageCells i j ph m) (regimeCumIntensity (θ (.swLinkCells i j))
          (PathSample.linkSwRate θ i j) (outRateG θ i j ph) m (-1)) ≤ 0 := fun ph m => by
      have hIle : regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (outRateG θ i j ph) m (-1) ≤ 0 := by
        rw [← regimeCumIntensity_zero (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (outRateG θ i j ph) m]
        exact regimeCumIntensity_mono (hreg.swLink_mono i j) (PathSample.logNorm_pos _ _ _).le m
          (outageRate_props hreg i j ph m).1 (outageRate_props hreg i j ph m).2.1
          (outageRate_props hreg i j ph m).2.2.choose_spec (by norm_num)
      rw [← hreg.outage_zero i j ph m]; exact hreg.outage_mono i j ph m hIle
    have hterm_nn : ∀ m : ℤ, 0 ≤ -(PathSample.outageMean₁ θ i j m
          * ω (.outageCells i j 0 m) (regimeCumIntensity (θ (.swLinkCells i j))
              (PathSample.linkSwRate θ i j) (outRateG θ i j 0) m (-1))
        + PathSample.outageMean₂ θ i j m
          * ω (.outageCells i j 1 m) (regimeCumIntensity (θ (.swLinkCells i j))
              (PathSample.linkSwRate θ i j) (outRateG θ i j 1) m (-1))) := fun m => by
      have := hph_le 0 m; have := hph_le 1 m
      have := PathSample.logNorm_pos (Real.log (30 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
        (2 / 5) (θ (.linkRegimeParam i j 7 m))
      have := PathSample.logNorm_pos (Real.log (220 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
        (2 / 5) (θ (.linkRegimeParam i j 8 m))
      unfold PathSample.outageMean₁ PathSample.outageMean₂; nlinarith
    have hsingle := Finset.single_le_sum (fun m _ => hterm_nn m) h0mem
    have h2_nn : 0 ≤ -(PathSample.outageMean₂ θ i j 0 * ω (.outageCells i j 1 0)
        (regimeCumIntensity (θ (.swLinkCells i j)) (PathSample.linkSwRate θ i j)
          (outRateG θ i j 1) 0 (-1))) := by
      have := hph_le 1 0
      have := PathSample.logNorm_pos (Real.log (220 / 1000) + 2 / 5 * PathSample.xiPairNet θ i j)
        (2 / 5) (θ (.linkRegimeParam i j 8 0))
      unfold PathSample.outageMean₂; nlinarith
    linarith
  have hA' : s₀ + 1 < PathSample.outageMean₁ θ i j 0
      * (-ω (.outageCells i j 0 0) (regimeCumIntensity (θ (.swLinkCells i j))
          (PathSample.linkSwRate θ i j) (outRateG θ i j 0) 0 (-1))) := by
    have h := hpA
    dsimp only [outageJumpEvent0, Set.mem_ofPred_eq] at h
    rw [max_eq_right hs₀_nn, hI_eq] at h
    exact h
  linarith

/-- **Strict positivity of the stationary link outage-at-release probability:**
`0 < noArqOutageProb i j` for every directed link `(i, j)`. -/
theorem noArqOutageProb_pos (i j : H) : 0 < noArqOutageProb (H := H) (R := R) i j := by
  unfold noArqOutageProb
  have hmp_ex : MeasurePreserving (extractPaths (H := H) (R := R)) unifiedMeasure pathMeasure :=
    ⟨measurable_extractPaths, map_extractPaths_eq⟩
  rw [← hmp_ex.measure_preimage (measurableSet_linkOutageAtM i j 0).nullMeasurableSet]
  let Tset : Set (UnifiedSpace H R) :=
    {p | Tame (linkPausedRaw (extractHyper p.1) (extractDyn p.2) i j)
      ∧ Tame (outageRaw (extractHyper p.1) (extractDyn p.2) i j)}
  have hnull : unifiedMeasure Tsetᶜ = 0 :=
    ae_iff.mp ((linkPausedRaw_ae_tame i j).and (outageRaw_ae_tame i j))
  let A := outageJumpEvent0 (H := H) (R := R) i j
  have hA_le : unifiedMeasure A ≤ unifiedMeasure (A ∩ Tset) := by
    have hcov : A ⊆ (A ∩ Tset) ∪ Tsetᶜ := fun p hp => by
      by_cases ht : p ∈ Tset
      · exact Or.inl ⟨hp, ht⟩
      · exact Or.inr ht
    calc unifiedMeasure A
        ≤ unifiedMeasure ((A ∩ Tset) ∪ Tsetᶜ) := measure_mono hcov
      _ ≤ unifiedMeasure (A ∩ Tset) + unifiedMeasure Tsetᶜ := measure_union_le _ _
      _ = unifiedMeasure (A ∩ Tset) := by rw [hnull, add_zero]
  exact lt_of_lt_of_le (lt_of_lt_of_le (unifiedMeasure_outageJumpEvent0_pos i j) hA_le)
    (measure_mono fun p ⟨hpA, ht1, ht2⟩ => outageJumpEvent0_subset i j p hpA ht1 ht2)

/-- Measurable departure time `leaves dep.sender (source.handed b)` on `UnifiedSpace H R`. -/
private def leavesM (dep : Deployment H R) (b : ℕ) (p : UnifiedSpace H R) : Time :=
  let pre := PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b
  let hp := hostPausedRawM (extractPaths p) dep.sender
  let handed := pre + backlogM hp pre
  handed + backlogM hp handed

/-- Measurable version of `noArqBlockHit` agreeing a.s. with `noArqBlockHit`. -/
private def noArqBlockHitM (dep : Deployment H R) (r : Fin R) (b : ℕ) : Set (UnifiedSpace H R) :=
  {p | extractPaths p ∈ linkOutageAtM dep.sender (dep.host r) (leavesM dep b p)}

private theorem measurable_fifoMax {α : Type*} [MeasurableSpace α] {g : ℕ → α → Time}
    (hg : ∀ b, Measurable (g b)) (b : ℕ) : Measurable fun a => fifoMax (fun b' => g b' a) b := by
  unfold fifoMax
  induction b with
  | zero => simpa using hg 0
  | succ k ih =>
      have heq : (fun a => (Finset.range (k + 1 + 1)).sup'
            (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (k + 1))) (fun b' => g b' a))
          = fun a => max ((Finset.range (k + 1)).sup'
              (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) (fun b' => g b' a))
              (g (k + 1) a) :=
        funext fun a => le_antisymm
          (Finset.sup'_le _ _ fun b' hb' => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hb') with hlt | rfl
            · exact le_max_of_le_left (Finset.le_sup' (fun b => g b a) (Finset.mem_range.mpr hlt))
            · exact le_max_right _ _)
          (max_le
            (Finset.sup'_le _ _ fun b' hb' => Finset.le_sup' (fun b => g b a)
              (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hb'))))
            (Finset.le_sup' (fun b => g b a) (Finset.mem_range.mpr (Nat.lt_succ_self _))))
      rw [heq]; exact ih.max (hg (k + 1))

private theorem measurable_capturePrePause (dep : Deployment H R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b := by
  have hstep : ∀ b' : ℕ, Measurable fun p : UnifiedSpace H R =>
      let lastCap := PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
        ((b' + 1) * dep.devBlockSize none - 1)
      lastCap + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none b' lastCap := by
    intro b'
    have hcap := measurable_captureAt dep ((b' + 1) * dep.devBlockSize none - 1)
    refine hcap.add ?_
    unfold PathSample.devCbJitter PathSample.devHost PathSample.hostRegime PathSample.hostSwRate
      regimeIdx
    have hsw : Measurable fun p : UnifiedSpace H R =>
        (extractHyper p.1) (.swHostCells dep.sender)
          (PathSample.logNorm (Real.log (1 / 300)) 1 (extractHyper p.1 (.swHostRateG dep.sender))
            * PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                ((b' + 1) * dep.devBlockSize none - 1)) := by
      have h1 : (fun p : UnifiedSpace H R =>
            (extractHyper p.1) (.swHostCells dep.sender)
              (PathSample.logNorm (Real.log (1 / 300)) 1
                  (extractHyper p.1 (.swHostRateG dep.sender))
                * PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                    ((b' + 1) * dep.devBlockSize none - 1)))
          = fun p => valueAfter (extractHyper p.1 (.swHostCells dep.sender))
              (PathSample.logNorm (Real.log (1 / 300)) 1
                  (extractHyper p.1 (.swHostRateG dep.sender))
                * PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                    ((b' + 1) * dep.devBlockSize none - 1)) :=
        funext fun p => (valueAfter_eq ((extractRightCont p.1 p.2).swHost_rc dep.sender _)).symm
      rw [h1]
      exact measurable_valueAfter_of'
        ((meas_swHost' dep.sender).comp (measurable_extractHyper'.comp measurable_fst))
        (((measurable_logNorm' _ _).comp ((measurable_pi_apply
          (HyperCoord.swHostRateG dep.sender)).comp measurable_fst)).mul hcap)
    have hreg := Int.measurable_floor.comp hsw
    have hrp : ∀ idx : Fin 8, Measurable fun p : UnifiedSpace H R =>
        extractHyper p.1 (.devRegimeParam none idx ⌊(extractHyper p.1) (.swHostCells dep.sender)
          (PathSample.logNorm (Real.log (1 / 300)) 1 (extractHyper p.1 (.swHostRateG dep.sender))
            * PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                ((b' + 1) * dep.devBlockSize none - 1))⌋) := fun idx =>
      (measurable_from_prod_countable_right (f := fun q : ℤ × UnifiedSpace H R =>
          q.2.1 (.devRegimeParam none idx q.1)) fun m =>
        (measurable_pi_apply (HyperCoord.devRegimeParam none idx m)).comp measurable_fst).comp
        (hreg.prodMk measurable_id)
    have hgp : Measurable fun p : UnifiedSpace H R =>
        PathSample.devGP (extractHyper p.1) none 0
          (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
            ((b' + 1) * dep.devBlockSize none - 1)) := by
      have h1 : (fun p : UnifiedSpace H R =>
            PathSample.devGP (extractHyper p.1) none 0
              (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                ((b' + 1) * dep.devBlockSize none - 1)))
          = fun p => valueAfter (extractHyper p.1 (.devModGP none 0))
              (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                ((b' + 1) * dep.devBlockSize none - 1)
                / PathSample.logNorm (Real.log 120) (3 / 5)
                    (extractHyper p.1 (.devModTimeG none 0))) :=
        funext fun p => (valueAfter_eq ((extractRightCont p.1 p.2).devMod_rc none 0 _)).symm
      rw [h1]
      have hdev : @Measurable (HyperPaths H R) (Time → ℝ) _ MeasurableSpace.pi
          (fun θ => θ (.devModGP none 0)) := measurable_pi_apply (HyperCoord.devModGP none 0)
      exact measurable_valueAfter_of'
        (hdev.comp (measurable_extractHyper'.comp measurable_fst))
        (hcap.div ((measurable_logNorm' _ _).comp
          ((measurable_pi_apply (HyperCoord.devModTimeG none 0)).comp measurable_fst)))
    have hsc : Measurable fun p : UnifiedSpace H R =>
        PathSample.logNorm (Real.log (1 / 10000) + (1 / 2) * PathSample.xiOs (extractHyper p.1)
            dep.sender) (2 / 5) (extractHyper p.1 (.devRegimeParam none 0
          ⌊(extractHyper p.1) (.swHostCells dep.sender)
            (PathSample.logNorm (Real.log (1 / 300)) 1 (extractHyper p.1 (.swHostRateG dep.sender))
              * PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                  ((b' + 1) * dep.devBlockSize none - 1))⌋)) :=
      Real.continuous_exp.measurable.comp
        ((measurable_const.add (measurable_const.mul
          ((measurable_pi_apply (HyperCoord.xiHostOs dep.sender)).comp measurable_fst))).add
          (measurable_const.mul (hrp 0)))
    have hvol : Measurable fun p : UnifiedSpace H R =>
        sigmoid (-1 / 2 + (1 / 2) * extractHyper p.1 (.devRegimeParam none 1
          ⌊(extractHyper p.1) (.swHostCells dep.sender)
            (PathSample.logNorm (Real.log (1 / 300)) 1 (extractHyper p.1 (.swHostRateG dep.sender))
              * PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                  ((b' + 1) * dep.devBlockSize none - 1))⌋)) :=
      measurable_sigmoid.comp (measurable_const.add (measurable_const.mul (hrp 1)))
    have hexp : Measurable fun p : UnifiedSpace H R => max 0 (extractDyn p.2 (.devCbExp none b')) :=
      measurable_const.max ((measurable_pi_apply (DynCoord.devCbExp none b')).comp measurable_snd)
    exact (hsc.mul (Real.continuous_exp.measurable.comp
      (hvol.mul (StreamingWorld.continuous_tanh.measurable.comp hgp)))).mul hexp
  exact measurable_fifoMax hstep b

private theorem measurable_leavesM (dep : Deployment H R) (b : ℕ) :
    Measurable (leavesM dep b) := by
  unfold leavesM
  have hpre := measurable_capturePrePause dep b
  have hhp : @Measurable (UnifiedSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun p => hostPausedRawM (extractPaths p) dep.sender) :=
    (measurable_hostPausedRawM dep.sender).comp measurable_extractPaths
  have hhand := hpre.add (measurable_backlogM_comp hhp hpre)
  exact hhand.add (measurable_backlogM_comp hhp hhand)

private theorem measurableSet_noArqBlockHitM (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    MeasurableSet (noArqBlockHitM dep r b) := by
  have h : (fun p : UnifiedSpace H R => (extractPaths p, leavesM dep b p)) ⁻¹'
      {q : PathSpace H R × Time | q.1 ∈ linkOutageAtM dep.sender (dep.host r) q.2}
      = noArqBlockHitM dep r b := rfl
  rw [← h]
  exact (measurableSet_linkOutageAtM_uncurry dep.sender (dep.host r)).preimage
    (measurable_extractPaths.prodMk (measurable_leavesM dep b))

private theorem mem_noArqBlockHitM_iff [DecidableEq H] (dep : Deployment H R) (r : Fin R) (b : ℕ)
    (p : UnifiedSpace H R)
    (htH : Tame (hostPausedRaw (extractHyper p.1) (extractDyn p.2) dep.sender))
    (htL : Tame (linkPausedRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)))
    (htO : Tame (outageRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r))) :
    p ∈ noArqBlockHitM dep r b ↔ p ∈ noArqBlockHit dep r b := by
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  have hreg := extractRegular p.1 p.2
  have hrc := extractRightCont p.1 p.2
  have hmH := hostPausedRaw_monotone hreg dep.sender
  have hmL := linkPausedRaw_monotone hreg dep.sender (dep.host r)
  have hmO := outageRaw_monotone' hreg dep.sender (dep.host r)
  have hrcH := hostPausedRaw_rightContinuous hreg hrc dep.sender
  have hrcL := linkPausedRaw_rightContinuous hreg hrc dep.sender (dep.host r)
  have hrcO := outageRaw_rightContinuous hreg hrc dep.sender (dep.host r)
  have heqH : PathSample.hostPaused θ ω dep.sender = hostPausedRaw θ ω dep.sender :=
    switchedCox_eq_raw htH hmH
  have heqL : PathSample.linkPaused θ ω dep.sender (dep.host r)
      = linkPausedRaw θ ω dep.sender (dep.host r) := switchedCox_eq_raw htL hmL
  have heqO : PathSample.outage θ ω dep.sender (dep.host r)
      = outageRaw θ ω dep.sender (dep.host r) := switchedCox_eq_raw htO hmO
  have hlv : leavesM dep b p
      = PathSample.leaves θ ω dep.sender ((unifiedWorld dep p).source.handed b) := by
    unfold leavesM PathSample.leaves extractPaths
    change _ + backlogM (hostPausedRawM (θ, ω) dep.sender)
        (PathSample.capturePrePause θ ω dep b
          + backlogM (hostPausedRawM (θ, ω) dep.sender) (PathSample.capturePrePause θ ω dep b))
      = GenerativeWorld.handledAt (PathSample.hostPaused θ ω dep.sender)
          (PathSample.capturePrePause θ ω dep b)
        + backlog (PathSample.hostPaused θ ω dep.sender)
          (GenerativeWorld.handledAt (PathSample.hostPaused θ ω dep.sender)
            (PathSample.capturePrePause θ ω dep b))
    rw [hostPausedRawM_eq_raw hrc, heqH]
    unfold GenerativeWorld.handledAt
    rw [backlogM_eq hmH hrcH (isBacklog_backlog htH hmH _),
      backlogM_eq hmH hrcH (isBacklog_backlog htH hmH _)]
  have hrel : leavesM dep b p
        + backlogM (noArqLinkPausedRawM (extractPaths p) dep.sender (dep.host r))
          (leavesM dep b p)
      = PathSample.released θ ω dep.sender (dep.host r) ((unifiedWorld dep p).source.handed b) := by
    unfold PathSample.released
    rw [hlv, extractPaths, noArqLinkPausedRawM_eq_raw hrc, heqL,
      backlogM_eq hmL hrcL (isBacklog_backlog htL hmL _)]
  simp only [noArqBlockHitM, linkOutageAtM, noArqBlockHit, Set.mem_ofPred_eq]
  rw [hrel, extractPaths, noArqOutageRawM_eq_raw hrc, heqO,
    backlogM_eq hmO hrcO (isBacklog_backlog htO hmO _)]

private def isLinkDynHyper (i j : H) (c : DynHyperCoord H R) : Prop :=
  c.1 = .swLinkCells i j
    ∨ (∃ idx m, c.1 = .linkRegimeParam i j idx m)
    ∨ (∃ idx, c.1 = .linkModGP i j idx)

private def isLinkDyn (i j : H) (c : DynCoord H R) : Prop :=
  (∃ ph m, c = .linkPauseCells i j ph m) ∨ (∃ ph m, c = .outageCells i j ph m)

private def prodSwap23' {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] :
    (α × β) × (γ × δ) ≃ᵐ (β × δ) × (α × γ) where
  toFun p := ((p.1.2, p.2.2), (p.1.1, p.2.1))
  invFun q := ((q.2.1, q.1.1), (q.2.2, q.1.2))
  left_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  measurable_toFun :=
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))

private theorem mp_prodSwap23' {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μ₃] [SigmaFinite μ₄] :
    MeasurePreserving (prodSwap23' (α := α) (β := β) (γ := γ) (δ := δ))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₂.prod μ₄).prod (μ₁.prod μ₃)) := by
  refine ⟨prodSwap23'.measurable, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
  rw [Measure.map_apply prodSwap23'.measurable (hs.prod ht)]
  refine (Measure.prod_apply (prodSwap23'.measurable (hs.prod ht))).trans ?_
  have hinner : ∀ x : α × β, (μ₃.prod μ₄) (Prod.mk x ⁻¹' (prodSwap23' ⁻¹' (s ×ˢ t)))
      = μ₃ ((fun c => (x.1, c)) ⁻¹' t) * μ₄ ((fun d => (x.2, d)) ⁻¹' s) := fun x => by
    have hset : Prod.mk x ⁻¹' (prodSwap23' ⁻¹' (s ×ˢ t))
        = ((fun c => (x.1, c)) ⁻¹' t) ×ˢ ((fun d => (x.2, d)) ⁻¹' s) := by
      ext ⟨c, d⟩; simp [prodSwap23', and_comm]
    rw [hset, Measure.prod_prod]
  simp_rw [hinner]
  have hmeas_f : Measurable fun x : α × β =>
      μ₃ ((fun c => (x.1, c)) ⁻¹' t) * μ₄ ((fun d => (x.2, d)) ⁻¹' s) :=
    ((measurable_measure_prodMk_left ht).comp measurable_fst).mul
      ((measurable_measure_prodMk_left hs).comp measurable_snd)
  rw [MeasureTheory.lintegral_prod _ hmeas_f.aemeasurable]
  simp_rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs),
    lintegral_mul_const _ (measurable_measure_prodMk_left ht), ← Measure.prod_apply ht,
    ← Measure.prod_apply hs]
  ring

private theorem leavesM_eq_of_eq_nonLink (dep : Deployment H R) (i j : H) (b : ℕ)
    {p₁ p₂ : UnifiedSpace H R}
    (hH : ∀ c : HyperCoord H R, (∀ hc : isDynHyper c = true, ¬ isLinkDynHyper i j ⟨c, hc⟩) →
      p₁.1 c = p₂.1 c)
    (hD : ∀ c : DynCoord H R, ¬ isLinkDyn i j c → p₁.2 c = p₂.2 c) :
    leavesM dep b p₁ = leavesM dep b p₂ := by
  have hnotH : ∀ c : HyperCoord H R, (∀ hc : isDynHyper c = true, ¬ isLinkDynHyper i j ⟨c, hc⟩) →
      extractHyper p₁.1 c = extractHyper p₂.1 c := fun c hc => by unfold extractHyper; rw [hH c hc]
  have hnotD : ∀ c : DynCoord H R, ¬ isLinkDyn i j c → extractDyn p₁.2 c = extractDyn p₂.2 c :=
    fun c hc => by unfold extractDyn; rw [hD c hc]
  have hdevLR : PathSample.devLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dep none
      = PathSample.devLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dep none := by
    funext t
    unfold PathSample.devLogRateAt PathSample.rawHostLogRateAt PathSample.ownDevLogRateAt
      PathSample.hostSkewScale PathSample.hostWanderAmp PathSample.hostWanderTime
      PathSample.devSkewScale PathSample.devWanderAmp PathSample.devWanderTime
    dsimp only
    rw [hnotH (.devHostCouplingG none) (fun hc => by simp [isDynHyper] at hc),
      hnotH (.hostSkewScaleG _) (fun hc => by simp [isDynHyper] at hc),
      hnotH (.devSkewScaleG none) (fun hc => by simp [isDynHyper] at hc),
      hnotD (.hostLogRateG _) (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h),
      hnotD (.devLogRateG none) (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h)]
    congr 2; congr 1
    · congr 1; refine Finset.sum_congr rfl fun k _ => by
        rw [hnotH (.hostWanderAmpG _ k) (fun hc => by simp [isDynHyper] at hc),
          hnotH (.hostWanderTimeG _ k) (fun hc => by simp [isDynHyper] at hc),
          hnotD (.hostWanderGP _ k) (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h)]
    · congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => by
        rw [hnotH (.devWanderAmpG none k) (fun hc => by simp [isDynHyper] at hc),
          hnotH (.devWanderTimeG none k) (fun hc => by simp [isDynHyper] at hc),
          hnotD (.devWanderGP none k) (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h)]
  have hcap : ∀ n, PathSample.captureAt (extractHyper p₁.1) (extractDyn p₁.2) dep n
      = PathSample.captureAt (extractHyper p₂.1) (extractDyn p₂.2) dep n := fun n => by
    unfold PathSample.captureAt PathSample.devTimeOf; rw [hdevLR]
  have hpre : PathSample.capturePrePause (extractHyper p₁.1) (extractDyn p₁.2) dep b
      = PathSample.capturePrePause (extractHyper p₂.1) (extractDyn p₂.2) dep b := by
    unfold PathSample.capturePrePause
    refine congrArg (fun f => fifoMax f b) (funext fun b' => ?_)
    dsimp only; rw [hcap]; congr 1
    unfold PathSample.devCbJitter PathSample.hostRegime PathSample.hostSwRate PathSample.xiOs
      PathSample.devGP
    dsimp only
    have hdevRP : ∀ idx m, extractHyper p₁.1 (.devRegimeParam none idx m)
        = extractHyper p₂.1 (.devRegimeParam none idx m) := fun idx m =>
      hnotH _ (by intro _; rintro (h | ⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h)
    rw [hnotH (.swHostCells _) (by intro _; rintro (h | ⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h),
      hnotH (.swHostRateG _) (fun hc => by simp [isDynHyper] at hc),
      hnotH (.xiHostOs _) (fun hc => by simp [isDynHyper] at hc),
      hnotH (.devModTimeG none 0) (fun hc => by simp [isDynHyper] at hc),
      hnotH (.devModGP none 0) (by intro _; rintro (h | ⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h),
      hdevRP 0, hdevRP 1,
      hnotD (.devCbExp none b') (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h)]
  have hhp : hostPausedRawM (extractPaths p₁) dep.sender
      = hostPausedRawM (extractPaths p₂) dep.sender := by
    have hsw : extractHyper p₁.1 (.swHostCells dep.sender)
        = extractHyper p₂.1 (.swHostCells dep.sender) :=
      hnotH _ (by intro _; rintro (h | ⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h)
    have hsr : PathSample.hostSwRate (extractHyper p₁.1) dep.sender
        = PathSample.hostSwRate (extractHyper p₂.1) dep.sender := by
      unfold PathSample.hostSwRate; rw [hnotH _ (fun hc => by simp [isDynHyper] at hc)]
    have hMT : ∀ idx, extractHyper p₁.1 (.hostModTimeG dep.sender idx)
        = extractHyper p₂.1 (.hostModTimeG dep.sender idx) := fun idx =>
      hnotH _ (fun hc => by simp [isDynHyper] at hc)
    have hMG : ∀ idx, extractHyper p₁.1 (.hostModGP dep.sender idx)
        = extractHyper p₂.1 (.hostModGP dep.sender idx) := fun idx =>
      hnotH _ (by intro _; rintro (h | ⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h)
    have hRP : ∀ idx m, extractHyper p₁.1 (.hostRegimeParam dep.sender idx m)
        = extractHyper p₂.1 (.hostRegimeParam dep.sender idx m) := fun idx m =>
      hnotH _ (by intro _; rintro (h | ⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h)
    have hC : ∀ ph m, extractDyn p₁.2 (.hostPauseCells dep.sender ph m)
        = extractDyn p₂.2 (.hostPauseCells dep.sender ph m) := fun ph m =>
      hnotD _ (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h)
    have hOs : PathSample.xiOs (extractHyper p₁.1) dep.sender
        = PathSample.xiOs (extractHyper p₂.1) dep.sender :=
      hnotH _ (fun hc => by simp [isDynHyper] at hc)
    have hNet : PathSample.xiNet (extractHyper p₁.1) dep.sender
        = PathSample.xiNet (extractHyper p₂.1) dep.sender := by
      unfold PathSample.xiNet
      rw [hnotH .xiGlobalNet (fun hc => by simp [isDynHyper] at hc),
        hnotH (.xiHostNet dep.sender) (fun hc => by simp [isDynHyper] at hc)]
    have hM1 : PathSample.hostPauseMean₁ (extractHyper p₁.1) dep.sender
        = PathSample.hostPauseMean₁ (extractHyper p₂.1) dep.sender := by
      funext m; unfold PathSample.hostPauseMean₁; rw [hOs, hRP]
    have hM2 : PathSample.hostPauseMean₂ (extractHyper p₁.1) dep.sender
        = PathSample.hostPauseMean₂ (extractHyper p₂.1) dep.sender := by
      funext m; unfold PathSample.hostPauseMean₂; rw [hOs, hRP]
    have hR : ∀ ph, hostPauseRateM (extractHyper p₁.1) dep.sender ph
        = hostPauseRateM (extractHyper p₂.1) dep.sender ph := fun ph => by
      funext m u
      unfold hostPauseRateM hostBlockLoadM hostGPM PathSample.hostPauseWeight
      simp only [hM1, hM2, hOs, hNet, hMT, hMG, hRP]
    funext t
    unfold hostPausedRawM noArqSwitchedCoxRawM extractPaths
    simp only [hsw, hsr, hR, hM1, hM2, hC]
  unfold leavesM; rw [hpre, hhp]

private theorem linkOutageAtM_iff_of_eq_link (i j : H) (t : Time) {p₁ p₂ : UnifiedSpace H R}
    (hH : ∀ c : HyperCoord H R, (isDynHyper c = false ∨ ∃ hc, isLinkDynHyper i j ⟨c, hc⟩) →
      p₁.1 c = p₂.1 c)
    (hD : ∀ c : DynCoord H R, isLinkDyn i j c → p₁.2 c = p₂.2 c) :
    extractPaths p₁ ∈ linkOutageAtM i j t ↔ extractPaths p₂ ∈ linkOutageAtM i j t := by
  have heH : ∀ c : HyperCoord H R, (isDynHyper c = false ∨ ∃ hc, isLinkDynHyper i j ⟨c, hc⟩) →
      extractHyper p₁.1 c = extractHyper p₂.1 c := fun c hc => by unfold extractHyper; rw [hH c hc]
  have heD : ∀ c : DynCoord H R, isLinkDyn i j c → extractDyn p₁.2 c = extractDyn p₂.2 c :=
    fun c hc => by unfold extractDyn; rw [hD c hc]
  have hsw : extractHyper p₁.1 (.swLinkCells i j) = extractHyper p₂.1 (.swLinkCells i j) :=
    heH _ (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hsr : PathSample.linkSwRate (extractHyper p₁.1) i j
      = PathSample.linkSwRate (extractHyper p₂.1) i j := by
    unfold PathSample.linkSwRate; rw [heH _ (Or.inl rfl)]
  have hPN : PathSample.xiPairNet (extractHyper p₁.1) i j
      = PathSample.xiPairNet (extractHyper p₂.1) i j := by
    unfold PathSample.xiPairNet PathSample.xiNet
    rw [heH .xiGlobalNet (Or.inl rfl), heH (.xiHostNet i) (Or.inl rfl),
      heH (.xiHostNet j) (Or.inl rfl)]
  have hMT : ∀ idx, extractHyper p₁.1 (.linkModTimeG i j idx)
      = extractHyper p₂.1 (.linkModTimeG i j idx) := fun idx => heH _ (Or.inl rfl)
  have hMG : ∀ idx, extractHyper p₁.1 (.linkModGP i j idx)
      = extractHyper p₂.1 (.linkModGP i j idx) := fun idx =>
    heH _ (Or.inr ⟨rfl, Or.inr (Or.inr ⟨idx, rfl⟩)⟩)
  have hRP : ∀ idx m, extractHyper p₁.1 (.linkRegimeParam i j idx m)
      = extractHyper p₂.1 (.linkRegimeParam i j idx m) := fun idx m =>
    heH _ (Or.inr ⟨rfl, Or.inr (Or.inl ⟨idx, m, rfl⟩)⟩)
  have hLPc : ∀ ph m, extractDyn p₁.2 (.linkPauseCells i j ph m)
      = extractDyn p₂.2 (.linkPauseCells i j ph m) := fun ph m => heD _ (Or.inl ⟨ph, m, rfl⟩)
  have hOTc : ∀ ph m, extractDyn p₁.2 (.outageCells i j ph m)
      = extractDyn p₂.2 (.outageCells i j ph m) := fun ph m => heD _ (Or.inr ⟨ph, m, rfl⟩)
  have hLPM1 : PathSample.linkPauseMean₁ (extractHyper p₁.1) i j
      = PathSample.linkPauseMean₁ (extractHyper p₂.1) i j := by
    funext m; unfold PathSample.linkPauseMean₁; rw [hPN, hRP]
  have hLPM2 : PathSample.linkPauseMean₂ (extractHyper p₁.1) i j
      = PathSample.linkPauseMean₂ (extractHyper p₂.1) i j := by
    funext m; unfold PathSample.linkPauseMean₂; rw [hPN, hRP]
  have hOM1 : PathSample.outageMean₁ (extractHyper p₁.1) i j
      = PathSample.outageMean₁ (extractHyper p₂.1) i j := by
    funext m; unfold PathSample.outageMean₁; rw [hPN, hRP]
  have hOM2 : PathSample.outageMean₂ (extractHyper p₁.1) i j
      = PathSample.outageMean₂ (extractHyper p₂.1) i j := by
    funext m; unfold PathSample.outageMean₂; rw [hPN, hRP]
  have hLPR : ∀ ph, linkPauseRateM (extractHyper p₁.1) i j ph
      = linkPauseRateM (extractHyper p₂.1) i j ph := fun ph => by
    funext m u; unfold linkPauseRateM linkBlockLoadM linkGPM PathSample.linkPauseWeight
    simp only [hLPM1, hLPM2, hPN, hMT, hMG, hRP]
  have hOR : ∀ ph, outageRateM (extractHyper p₁.1) i j ph
      = outageRateM (extractHyper p₂.1) i j ph := fun ph => by
    funext m u; unfold outageRateM linkBlockLoadM linkGPM PathSample.outageWeight
    simp only [hOM1, hOM2, hPN, hMT, hMG, hRP]
  have hlp : noArqLinkPausedRawM (extractPaths p₁) i j
      = noArqLinkPausedRawM (extractPaths p₂) i j := by
    funext s; unfold noArqLinkPausedRawM noArqSwitchedCoxRawM extractPaths
    simp only [hsw, hsr, hLPR, hLPM1, hLPM2, hLPc]
  have hout : noArqOutageRawM (extractPaths p₁) i j = noArqOutageRawM (extractPaths p₂) i j := by
    funext s; unfold noArqOutageRawM noArqSwitchedCoxRawM extractPaths
    simp only [hsw, hsr, hOR, hOM1, hOM2, hOTc]
  simp only [linkOutageAtM, Set.mem_ofPred_eq, hlp, hout]

private theorem condMeasure_startGood_inter_noArqBlockHitM (dep : Deployment H R)
    (M₀ : ℝ) (r : Fin R) (b : ℕ) (θ_s : StaticHyperSpace H R) :
    condMeasure {q | assembleRaw θ_s q ∈ startGoodSet dep M₀ ∩ noArqBlockHitM dep r b}
      = unifiedMeasure (startGoodSet dep M₀)
        * condPathMeasure {q | assemblePaths (extractStaticHyper θ_s) q
            ∈ linkOutageAtM dep.sender (dep.host r) 0} := by
  classical
  set i := dep.sender
  set j := dep.host r
  let P₁ : DynHyperCoord H R → Prop := isLinkDynHyper i j
  let P₂ : DynCoord H R → Prop := isLinkDyn i j
  let e₁ := splitPiEquiv P₁ (fun c : DynHyperCoord H R => c.1.Val)
  let e₂ := splitPiEquiv P₂ (DynCoord.Val (H := H) (R := R))
  let φ := (e₁.prodCongr e₂).trans prodSwap23'
  let μH₁ := Measure.infinitePi fun c : {c : DynHyperCoord H R // P₁ c} => hyperCoordLaw c.1.1
  let μH₂ := Measure.infinitePi fun c : {c : DynHyperCoord H R // ¬ P₁ c} => hyperCoordLaw c.1.1
  let μD₁ := Measure.infinitePi fun c : {c : DynCoord H R // P₂ c} => dynCoordLaw c.1
  let μD₂ := Measure.infinitePi fun c : {c : DynCoord H R // ¬ P₂ c} => dynCoordLaw c.1
  have _ : IsProbabilityMeasure μH₁ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure μH₂ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure μD₁ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have _ : IsProbabilityMeasure μD₂ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have hmp_φ : MeasurePreserving φ condMeasure ((μH₂.prod μD₂).prod (μH₁.prod μD₁)) :=
    (mp_prodSwap23' μH₁ μH₂ μD₁ μD₂).comp
      ((measurePreserving_splitPiEquiv P₁ _).prod (measurePreserving_splitPiEquiv P₂ _))
  have hsymm_H_not : ∀ u v (c : DynHyperCoord H R) (hc : ¬ P₁ c),
      (φ.symm (u, v)).1 c = u.1 ⟨c, hc⟩ := fun u v c hc => dite_eq_right hc
  have hsymm_H_yes : ∀ u v (c : DynHyperCoord H R) (hc : P₁ c),
      (φ.symm (u, v)).1 c = v.1 ⟨c, hc⟩ := fun u v c hc => dite_eq_left hc
  have hsymm_D_not : ∀ u v (c : DynCoord H R) (hc : ¬ P₂ c),
      (φ.symm (u, v)).2 c = u.2 ⟨c, hc⟩ := fun u v c hc => dite_eq_right hc
  have hsymm_D_yes : ∀ u v (c : DynCoord H R) (hc : P₂ c),
      (φ.symm (u, v)).2 c = v.2 ⟨c, hc⟩ := fun u v c hc => dite_eq_left hc
  have hnon_eq : ∀ u v₁ v₂,
      (assembleRaw θ_s (φ.symm (u, v₁)) ∈ startGoodSet dep M₀
        ↔ assembleRaw θ_s (φ.symm (u, v₂)) ∈ startGoodSet dep M₀)
      ∧ leavesM dep b (assembleRaw θ_s (φ.symm (u, v₁)))
          = leavesM dep b (assembleRaw θ_s (φ.symm (u, v₂))) := by
    intro u v₁ v₂
    have hH : ∀ c : HyperCoord H R, (∀ hc : isDynHyper c = true, ¬ P₁ ⟨c, hc⟩) →
        (assembleRaw θ_s (φ.symm (u, v₁))).1 c = (assembleRaw θ_s (φ.symm (u, v₂))).1 c := by
      intro c hc; unfold assembleRaw mergePi; dsimp only
      split_ifs with h
      · rw [hsymm_H_not u v₁ ⟨c, h⟩ (hc h), hsymm_H_not u v₂ ⟨c, h⟩ (hc h)]
      · rfl
    have hD : ∀ c : DynCoord H R, ¬ P₂ c →
        (assembleRaw θ_s (φ.symm (u, v₁))).2 c = (assembleRaw θ_s (φ.symm (u, v₂))).2 c :=
      fun c hc => by
        unfold assembleRaw; dsimp only
        rw [hsymm_D_not u v₁ c hc, hsymm_D_not u v₂ c hc]
    refine ⟨?_, leavesM_eq_of_eq_nonLink dep i j b hH hD⟩
    simp only [startGoodSet, Set.mem_ofPred_eq, PathSample.devStartTime]
    have hst : ∀ d : Fin R, extractDyn (assembleRaw θ_s (φ.symm (u, v₁))).2 (.devStartG d)
        = extractDyn (assembleRaw θ_s (φ.symm (u, v₂))).2 (.devStartG d) := fun d => by
      unfold extractDyn
      rw [hD (.devStartG d) (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h)]
    simp_rw [hst]
  have hlink_eq : ∀ u₁ u₂ v t,
      extractPaths (assembleRaw θ_s (φ.symm (u₁, v))) ∈ linkOutageAtM i j t
        ↔ extractPaths (assembleRaw θ_s (φ.symm (u₂, v))) ∈ linkOutageAtM i j t := by
    intro u₁ u₂ v t
    refine linkOutageAtM_iff_of_eq_link i j t ?_ ?_
    · intro c hc; unfold assembleRaw mergePi; dsimp only
      rcases hc with hfalse | ⟨htrue, hp⟩
      · simp [hfalse]
      · rw [dite_eq_left htrue, dite_eq_left htrue,
          hsymm_H_yes u₁ v ⟨c, htrue⟩ hp, hsymm_H_yes u₂ v ⟨c, htrue⟩ hp]
    · intro c hc; unfold assembleRaw; dsimp only
      rw [hsymm_D_yes u₁ v c hc, hsymm_D_yes u₂ v c hc]
  let E_cond : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | assembleRaw θ_s q ∈ startGoodSet dep M₀ ∩ noArqBlockHitM dep r b}
  have hE_m : MeasurableSet E_cond :=
    ((measurableSet_startGoodSet dep M₀).inter (measurableSet_noArqBlockHitM dep r b)).preimage
      (measurable_assembleRaw.comp (measurable_const.prodMk measurable_id))
  have hpreE : φ ⁻¹' (φ.symm ⁻¹' E_cond) = E_cond := by ext q; simp
  change condMeasure E_cond = _
  rw [← hpreE, hmp_φ.measure_preimage (hE_m.preimage φ.symm.measurable).nullMeasurableSet,
    Measure.prod_apply (hE_m.preimage φ.symm.measurable)]
  have hneV : Nonempty (((c : {c : DynHyperCoord H R // P₁ c}) → c.1.1.Val)
      × ((c : {c : DynCoord H R // P₂ c}) → c.1.Val)) := by
    by_contra h
    have h0 : (μH₁.prod μD₁) Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty]
    rw [measure_univ] at h0; exact one_ne_zero h0
  let v₀ := Classical.arbitrary (((c : {c : DynHyperCoord H R // P₁ c}) → c.1.1.Val)
    × ((c : {c : DynCoord H R // P₂ c}) → c.1.Val))
  let SG_u : Set (((c : {c : DynHyperCoord H R // ¬ P₁ c}) → c.1.1.Val)
      × ((c : {c : DynCoord H R // ¬ P₂ c}) → c.1.Val)) :=
    {u | assembleRaw θ_s (φ.symm (u, v₀)) ∈ startGoodSet dep M₀}
  have hSG_m : MeasurableSet SG_u :=
    (measurableSet_startGoodSet dep M₀).preimage
      (measurable_assembleRaw.comp (measurable_const.prodMk
        (φ.symm.measurable.comp (measurable_id.prodMk measurable_const))))
  have hslice : ∀ u, (μH₁.prod μD₁) (Prod.mk u ⁻¹' (φ.symm ⁻¹' E_cond))
      = SG_u.indicator (fun _ =>
          condPathMeasure {q | assemblePaths (extractStaticHyper θ_s) q ∈ linkOutageAtM i j 0})
          u := by
    intro u
    by_cases hu : u ∈ SG_u
    · rw [Set.indicator_of_mem hu]
      set t₀ := leavesM dep b (assembleRaw θ_s (φ.symm (u, v₀)))
      have hsec_eq : Prod.mk u ⁻¹' (φ.symm ⁻¹' E_cond)
          = {v | extractPaths (assembleRaw θ_s (φ.symm (u, v))) ∈ linkOutageAtM i j t₀} := by
        ext v
        simp only [Set.mem_preimage, E_cond, Set.mem_inter_iff, noArqBlockHitM, Set.mem_ofPred_eq]
        rw [(hnon_eq u v v₀).1, (hnon_eq u v v₀).2]
        exact and_iff_right hu
      rw [hsec_eq]
      let Lt : Set (DynHyperSpace H R × DynSpace H R) :=
        {q | extractPaths (assembleRaw θ_s q) ∈ linkOutageAtM i j t₀}
      have hpre_Lt : φ ⁻¹' (Set.univ ×ˢ {v | extractPaths (assembleRaw θ_s (φ.symm (u, v)))
          ∈ linkOutageAtM i j t₀}) = Lt := by
        ext q
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq, Lt]
        have h2 := hlink_eq u (φ q).1 (φ q).2 t₀
        rwa [Prod.mk.eta, φ.symm_apply_apply] at h2
      have hVm : MeasurableSet {v | extractPaths (assembleRaw θ_s (φ.symm (u, v)))
          ∈ linkOutageAtM i j t₀} :=
        (measurableSet_linkOutageAtM i j t₀).preimage
          (measurable_extractPaths.comp (measurable_assembleRaw.comp
            (measurable_const.prodMk (φ.symm.measurable.comp
              (measurable_const.prodMk measurable_id)))))
      rw [show (μH₁.prod μD₁) {v | extractPaths (assembleRaw θ_s (φ.symm (u, v)))
            ∈ linkOutageAtM i j t₀} = condMeasure Lt by
          rw [← hpre_Lt, hmp_φ.measure_preimage (MeasurableSet.univ.prod hVm).nullMeasurableSet,
            Measure.prod_prod, measure_univ, one_mul]]
      have hmp_ex : MeasurePreserving (extractCond (H := H) (R := R))
          condMeasure condPathMeasure := ⟨measurable_extractCond, map_extractCond_eq⟩
      have hLt_pre : extractCond ⁻¹' {q | assemblePaths (extractStaticHyper θ_s) q
          ∈ linkOutageAtM i j t₀} = Lt := by ext q; simp [Lt, extractPaths_assembleRaw]
      have hPm : MeasurableSet {q | assemblePaths (extractStaticHyper θ_s) q
          ∈ linkOutageAtM i j t₀} :=
        (measurableSet_linkOutageAtM i j t₀).preimage
          (measurable_assemblePaths.comp (measurable_const.prodMk measurable_id))
      rw [← hLt_pre, hmp_ex.measure_preimage hPm.nullMeasurableSet]
      exact condPathMeasure_linkOutageAtM_eq dep i j t₀ θ_s
    · rw [Set.indicator_of_notMem hu]
      have hemp : Prod.mk u ⁻¹' (φ.symm ⁻¹' E_cond) = ∅ := by
        ext v
        simp only [Set.mem_preimage, E_cond, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro h; exact hu ((hnon_eq u v v₀).1.mp h.1)
      rw [hemp, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator_const hSG_m, mul_comm]
  congr 1
  have hpre_SG : φ ⁻¹' (SG_u ×ˢ Set.univ) = {q | assembleRaw θ_s q ∈ startGoodSet dep M₀} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, SG_u, Set.mem_ofPred_eq]
    have h1 := (hnon_eq (φ q).1 (φ q).2 v₀).1
    rw [Prod.mk.eta, φ.symm_apply_apply] at h1
    exact h1.symm
  rw [show (μH₂.prod μD₂) SG_u = condMeasure {q | assembleRaw θ_s q ∈ startGoodSet dep M₀} by
    rw [← hpre_SG, hmp_φ.measure_preimage (hSG_m.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, measure_univ, mul_one]]
  let SG_d : Set (DynSpace H R) :=
    {ω | ∀ r : Fin R, PathSample.devStartTime (extractDyn ω) (dep.device r) ≤ M₀}
  have h1 : {q : DynHyperSpace H R × DynSpace H R | assembleRaw θ_s q ∈ startGoodSet dep M₀}
      = Set.univ ×ˢ SG_d := by ext ⟨_, _⟩; simp [SG_d, startGoodSet, assembleRaw]
  have h2 : startGoodSet dep M₀ = Set.univ ×ˢ SG_d := by ext ⟨_, _⟩; simp [SG_d, startGoodSet]
  rw [h1, h2, condMeasure, unifiedMeasure]
  simp only [Measure.prod_prod, measure_univ, one_mul]

/-- **Exact factorization for every capture block `b : ℕ` and startup cutoff `M₀ : ℝ`:**
`unifiedMeasure (startGoodSet dep M₀ ∩ noArqBlockHitM dep r b)`
`= unifiedMeasure (startGoodSet dep M₀) * noArqOutageProb dep.sender (dep.host r)`. -/
private theorem unifiedMeasure_startGood_inter_noArqBlockHitM (dep : Deployment H R)
    (M₀ : ℝ) (r : Fin R) (b : ℕ) :
    unifiedMeasure (startGoodSet dep M₀ ∩ noArqBlockHitM dep r b)
      = unifiedMeasure (startGoodSet dep M₀) * noArqOutageProb (H := H) (R := R)
          dep.sender (dep.host r) := by
  have hS_m : MeasurableSet (startGoodSet dep M₀ ∩ noArqBlockHitM dep r b) :=
    (measurableSet_startGoodSet dep M₀).inter (measurableSet_noArqBlockHitM dep r b)
  have hmp_ass : MeasurePreserving
      (fun x : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) => assembleRaw x.1 x.2)
      (staticHyperMeasure.prod condMeasure) unifiedMeasure :=
    ⟨measurable_assembleRaw, map_assembleRaw_eq⟩
  rw [← hmp_ass.measure_preimage hS_m.nullMeasurableSet,
    Measure.prod_apply (hS_m.preimage measurable_assembleRaw)]
  have hcond : ∀ θ_s : StaticHyperSpace H R,
      condMeasure (Prod.mk θ_s ⁻¹'
          ((fun x : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
              assembleRaw x.1 x.2) ⁻¹' (startGoodSet dep M₀ ∩ noArqBlockHitM dep r b)))
        = unifiedMeasure (startGoodSet dep M₀)
          * condPathMeasure {q | assemblePaths (extractStaticHyper θ_s) q
              ∈ linkOutageAtM dep.sender (dep.host r) 0} :=
    condMeasure_startGood_inter_noArqBlockHitM dep M₀ r b
  simp_rw [hcond]
  have hpre_m : MeasurableSet ((fun p : StaticHyperPaths H R × (DynHyperPaths H R × DynPaths H R) =>
      assemblePaths p.1 p.2) ⁻¹' linkOutageAtM dep.sender (dep.host r) 0) :=
    (measurableSet_linkOutageAtM dep.sender (dep.host r) 0).preimage measurable_assemblePaths
  have hmeas_c : Measurable fun θ_s : StaticHyperSpace H R =>
      condPathMeasure {q | assemblePaths (extractStaticHyper θ_s) q
        ∈ linkOutageAtM dep.sender (dep.host r) 0} :=
    (measurable_measure_prodMk_left hpre_m).comp measurable_extractStaticHyper
  rw [lintegral_const_mul _ hmeas_c]
  congr 1
  have hmp_st : MeasurePreserving (extractStaticHyper (H := H) (R := R))
      staticHyperMeasure staticHyperPathMeasure :=
    ⟨measurable_extractStaticHyper, map_extractStaticHyper_eq⟩
  change ∫⁻ θ_s, (fun θ_sp => condPathMeasure (Prod.mk θ_sp ⁻¹'
      ((fun p : StaticHyperPaths H R × (DynHyperPaths H R × DynPaths H R) =>
        assemblePaths p.1 p.2) ⁻¹' linkOutageAtM dep.sender (dep.host r) 0)))
      (extractStaticHyper θ_s) ∂staticHyperMeasure = _
  rw [hmp_st.lintegral_comp (measurable_measure_prodMk_left hpre_m), ← Measure.prod_apply hpre_m]
  have hmp_p : MeasurePreserving
      (fun p : StaticHyperPaths H R × (DynHyperPaths H R × DynPaths H R) => assemblePaths p.1 p.2)
      (staticHyperPathMeasure.prod condPathMeasure) pathMeasure :=
    ⟨measurable_assemblePaths, map_assemblePaths_eq⟩
  exact hmp_p.measure_preimage
    (measurableSet_linkOutageAtM dep.sender (dep.host r) 0).nullMeasurableSet

end OutageStationarity

/-! ## Section 2: Deterministic outage-blocks-to-missed-samples inequality -/

section DeterministicNoArq

/-- Lower bound on the covered block span `((B_hi - B_lo) : ℝ) * (B_c / 16)` for large `T`. -/
private theorem noArq_block_span_ge (B_c : ℕ) (hBc : 1 ≤ B_c) {L T : ℝ}
    (hT_blk : 16 * (B_c : ℝ) ≤ L * T) :
    let B_lo := ⌊(1 / 8 : ℝ) * L * T⌋₊ / B_c + 1
    let B_hi := ⌊(5 / 8 : ℝ) * L * T⌋₊ / B_c
    B_lo ≤ B_hi ∧ (1 / 64 : ℝ) * L * T ≤ ((B_hi - B_lo : ℕ) : ℝ) * ((B_c : ℝ) / 16) := by
  intro B_lo B_hi
  have hBc1 : (1 : ℝ) ≤ (B_c : ℝ) := by exact_mod_cast hBc
  have hNlo_le : (⌊(1 / 8 : ℝ) * L * T⌋₊ : ℝ) ≤ (1 / 8 : ℝ) * L * T :=
    Nat.floor_le (by linarith)
  have hNhi_gt : (5 / 8 : ℝ) * L * T - 1 < (⌊(5 / 8 : ℝ) * L * T⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((5 / 8 : ℝ) * L * T)]
  have hBlo_le : (B_lo : ℝ) * (B_c : ℝ) ≤ (1 / 8 : ℝ) * L * T + (B_c : ℝ) := by
    have hdivr : ((⌊(1 / 8 : ℝ) * L * T⌋₊ / B_c : ℕ) : ℝ) * (B_c : ℝ)
        ≤ (⌊(1 / 8 : ℝ) * L * T⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self _ _
    dsimp only [B_lo]; push_cast; linarith
  have hBhi_gt : (5 / 8 : ℝ) * L * T - 1 - (B_c : ℝ) < (B_hi : ℝ) * (B_c : ℝ) := by
    have hmod : ⌊(5 / 8 : ℝ) * L * T⌋₊ < (⌊(5 / 8 : ℝ) * L * T⌋₊ / B_c + 1) * B_c := by
      have h1 := Nat.div_add_mod ⌊(5 / 8 : ℝ) * L * T⌋₊ B_c
      have h2 := Nat.mod_lt ⌊(5 / 8 : ℝ) * L * T⌋₊ (by omega : 0 < B_c)
      have h3 : (⌊(5 / 8 : ℝ) * L * T⌋₊ / B_c + 1) * B_c
          = B_c * (⌊(5 / 8 : ℝ) * L * T⌋₊ / B_c) + B_c := by ring
      omega
    have hmodr : (⌊(5 / 8 : ℝ) * L * T⌋₊ : ℝ) < ((B_hi : ℝ) + 1) * (B_c : ℝ) := by
      dsimp only [B_hi]; exact_mod_cast hmod
    linarith
  have hdiff_gt : (1 / 4 : ℝ) * L * T < ((B_hi : ℝ) - (B_lo : ℝ)) * (B_c : ℝ) := by nlinarith
  have hle : B_lo ≤ B_hi := by
    by_contra hlt; push Not at hlt
    have hlt_r : (B_hi : ℝ) < (B_lo : ℝ) := by exact_mod_cast hlt
    have : ((B_hi : ℝ) - (B_lo : ℝ)) * (B_c : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨hle, ?_⟩
  rw [Nat.cast_sub hle]; linarith

/-- **Deterministic outage-blocks-to-missed-samples inequality:**
for ANY handover-only (`UnifiedHandoverOnly dep τ`) coded solution satisfying `WithinStep u`
(`0 ≤ u < 1`), ANY remote speaker `r` (`dep.host r ≠ dep.sender`), ANY `p ∈ startGoodSet dep M₀`,
ANY sufficiently large horizon `T`, and ANY finite set `OutBlks ⊆ Ico B_lo B_hi` of capture blocks
hitting an active link outage (`∀ b ∈ OutBlks, p ∈ noArqBlockHit dep r b`),
`((B_c : ℝ) / 16) * (OutBlks.card : ℝ) ≤ (M : ℝ)`. -/
theorem noArq_outage_blocks_le_missed [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    {Msg : Type} (τ : CodedSolution H R Msg) (hho : UnifiedHandoverOnly dep τ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (p : UnifiedSpace H R)
    (hstep : τ.WithinStep (unifiedWorld dep p) lookahead u)
    (r : Fin R) (hr : dep.host r ≠ dep.sender) {M₀ T : ℝ} (hM₀ : 0 ≤ M₀)
    (hstart : p ∈ startGoodSet dep M₀) (hT : 0 < T)
    (hT_big : 16 * (M₀ + 2 / dep.rate) ≤ (1 - u) * Real.exp (-2 * maxClockLogRate) * T)
    (OutBlks : Finset ℕ)
    (hOut_sub : OutBlks ⊆ Finset.Ico
      (⌊(1 / 8 : ℝ) * ((1 - u) * Real.exp (-maxClockLogRate) * dep.rate) * T⌋₊
          / dep.devBlockSize none + 1)
      (⌊(5 / 8 : ℝ) * ((1 - u) * Real.exp (-maxClockLogRate) * dep.rate) * T⌋₊
          / dep.devBlockSize none))
    (hOut_hit : ∀ b ∈ OutBlks, p ∈ noArqBlockHit dep r b) :
    ((dep.devBlockSize none : ℝ) / 16) * (OutBlks.card : ℝ)
      ≤ ((∑ k ∈ Finset.range (speakerSampleCount dep p r T),
          missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℕ) : ℝ) := by
  set L : ℝ := (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
  set B_c : ℕ := dep.devBlockSize none
  set B_lo : ℕ := ⌊(1 / 8 : ℝ) * L * T⌋₊ / B_c + 1
  set B_hi : ℕ := ⌊(5 / 8 : ℝ) * L * T⌋₊ / B_c
  set w := unifiedWorld dep p
  set plays := τ.plays w lookahead
  set K := speakerSampleCount dep p r T
  set M := ∑ k ∈ Finset.range K, missedAt (plays r) k
  have hBc_pos : 0 < B_c := dep.devBlockSize_pos none
  have hL_pos : 0 < L := mul_pos (mul_pos (sub_pos.mpr hu1) (Real.exp_pos _)) dep.rate_pos
  have hreg := extractRegular p.1 p.2
  have hLT_pos : 0 < L * T := mul_pos hL_pos hT
  -- Case A: `M ≥ (1 / 24) * L * T`.
  by_cases hM_big : (1 / 24 : ℝ) * L * T ≤ (M : ℝ)
  · have hC_le : OutBlks.card ≤ B_hi :=
      ((Finset.card_le_card hOut_sub).trans (by rw [Nat.card_Ico])).trans (Nat.sub_le _ _)
    have hBC_le : B_c * OutBlks.card ≤ ⌊(5 / 8 : ℝ) * L * T⌋₊ :=
      (Nat.mul_le_mul_left B_c hC_le).trans (by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
    have hBC_r : (B_c : ℝ) * (OutBlks.card : ℝ) ≤ (5 / 8 : ℝ) * L * T :=
      (by exact_mod_cast hBC_le : (B_c : ℝ) * (OutBlks.card : ℝ)
          ≤ (⌊(5 / 8 : ℝ) * L * T⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    linarith
  -- Case B: `M < (1 / 24) * L * T`.
  push Not at hM_big
  have hK_lo : Real.exp (-maxClockLogRate) * dep.rate * (T - M₀) - 1 ≤ (K : ℝ) := by
    have hb := (speakerSampleCount_bounds dep p r hT).1
    have hs : max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ M₀ :=
      max_le hM₀ (hstart r)
    have hmul := mul_le_mul_of_nonneg_left (show T - M₀
        ≤ T - max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r)) by linarith)
      (mul_nonneg (Real.exp_pos (-maxClockLogRate)).le dep.rate_pos.le)
    linarith
  have hex1 : Real.exp (-2 * maxClockLogRate) ≤ Real.exp (-maxClockLogRate) :=
    Real.exp_le_exp.mpr (by linarith [maxClockLogRate_pos])
  have hle1 : Real.exp (-maxClockLogRate) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [maxClockLogRate_pos])
  have hM0_small : M₀ ≤ (1 / 16 : ℝ) * T := by
    have hpos : 0 < 2 / dep.rate := div_pos two_pos dep.rate_pos
    have h1u : (1 - u) * Real.exp (-2 * maxClockLogRate) ≤ 1 :=
      (mul_le_mul (by linarith) (hex1.trans hle1) (Real.exp_pos _).le zero_le_one).trans
        (by norm_num)
    nlinarith
  have h32 : 32 ≤ Real.exp (-maxClockLogRate) * dep.rate * T := by
    have h1 : 32 / dep.rate ≤ Real.exp (-maxClockLogRate) * T := by
      have h1u : (1 - u) * Real.exp (-2 * maxClockLogRate) * T
          ≤ 1 * Real.exp (-maxClockLogRate) * T :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) hex1 (Real.exp_pos _).le zero_le_one) hT.le
      have h32' : 32 / dep.rate = 16 * (2 / dep.rate) := by ring
      linarith
    have hr : dep.rate * (32 / dep.rate) = 32 := mul_div_cancel₀ _ dep.rate_pos.ne'
    calc (32 : ℝ) = dep.rate * (32 / dep.rate) := hr.symm
      _ ≤ dep.rate * (Real.exp (-maxClockLogRate) * T) :=
        mul_le_mul_of_nonneg_left h1 dep.rate_pos.le
      _ = Real.exp (-maxClockLogRate) * dep.rate * T := by ring
  have hK_ge1 : 1 ≤ K := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (show (15 / 16 : ℝ) * T ≤ T - M₀ by linarith)
        (mul_nonneg (Real.exp_pos (-maxClockLogRate)).le dep.rate_pos.le)
      linarith
    exact_mod_cast hK1
  have hK_rate_lo : (3 / 4 : ℝ) * L * T ≤ (1 - u) * ((K - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hK_ge1, Nat.cast_one]
    have hM0_r : Real.exp (-maxClockLogRate) * dep.rate * M₀
        ≤ (1 / 16 : ℝ) * Real.exp (-maxClockLogRate) * dep.rate * T := by
      have := mul_le_mul_of_nonneg_left hM0_small
        (mul_nonneg (Real.exp_pos (-maxClockLogRate)).le dep.rate_pos.le)
      linarith
    have hdist : Real.exp (-maxClockLogRate) * dep.rate * (T - M₀)
        = Real.exp (-maxClockLogRate) * dep.rate * T
          - Real.exp (-maxClockLogRate) * dep.rate * M₀ := by ring
    have hmul := mul_le_mul_of_nonneg_left
      (show (3 / 4 : ℝ) * Real.exp (-maxClockLogRate) * dep.rate * T ≤ (K : ℝ) - 1 by linarith)
      (sub_nonneg.mpr hu1.le)
    dsimp only [L]; linarith
  have hstep_r : ∀ m a b, plays r m = some a → plays r (m + 1) = some b →
      a < b → b < a + 2 → |b - a - 1| ≤ u := fun m a b ha hb h1 h2 => hstep r m a b ha hb h1 h2
  have hnn_r : ∀ k x, plays r k = some x → 0 ≤ x := fun k x hx =>
    (codedSolution_plays_capture_lt_out τ w lookahead r k hx).1
  rcases withinStep_played_range_bounds hu0 hu1 hstep_r hnn_r K with hM_eq | ⟨k₀, k_s, x₀, x_s,
      _, _, hx₀, _, hk₀_le_M, hadv, huncov⟩
  · exfalso
    have hM_eq' : (M : ℝ) = (K : ℝ) := by exact_mod_cast hM_eq
    have hK_ge : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    have h1u : (1 - u) * ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) :=
      (mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 by linarith) (Nat.cast_nonneg _)).trans
        (by rw [one_mul]; exact hK_ge)
    linarith
  · have hcap_x0 : w.source.capture ⌊x₀⌋.toNat < (w.speaker r).out k₀ :=
      (codedSolution_plays_capture_lt_out τ w lookahead r k₀ hx₀).2
    have hout_k0 :
        (w.speaker r).out k₀ ≤ M₀ + Real.exp maxClockLogRate * ((k₀ : ℝ) / dep.rate) := by
      have hb := (outAt_sub_bounds (extractHyper p.1) (extractDyn p.2) hreg dep r k₀).2
      have hs : PathSample.devStartTime (extractDyn p.2) (dep.device r) ≤ M₀ := hstart r
      change PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k₀ ≤ _
      linarith
    have hcap_x0_lo : Real.exp (-maxClockLogRate) * ((⌊x₀⌋.toNat : ℝ) / dep.rate)
        ≤ w.source.capture ⌊x₀⌋.toNat := by
      have h1 := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) hreg dep none 0
        (div_nonneg (Nat.cast_nonneg ⌊x₀⌋.toNat) dep.rate_pos.le)).1
      have h0 := devTimeOf_zero (extractHyper p.1) (extractDyn p.2) hreg dep none 0
      simpa [h0, w, unifiedWorld, Sample.buildWorld, PathSample.buildWorld, PathSample.captureAt]
        using h1
    have hx0_le : x₀ ≤ Real.exp maxClockLogRate * dep.rate * M₀
        + Real.exp (2 * maxClockLogRate) * (k₀ : ℝ) + 1 := by
      have hfl : x₀ < (⌊x₀⌋.toNat : ℝ) + 1 := by
        have hcast : ((⌊x₀⌋.toNat : ℕ) : ℝ) = (⌊x₀⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hnn_r k₀ x₀ hx₀))
        rw [hcast]; exact Int.lt_floor_add_one x₀
      have h2 := mul_le_mul_of_nonneg_left (hcap_x0_lo.trans (hcap_x0.le.trans hout_k0))
        (mul_nonneg (Real.exp_pos maxClockLogRate).le dep.rate_pos.le)
      have hmul_exp : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add]; simp
      have h2e : Real.exp maxClockLogRate * Real.exp maxClockLogRate
          = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_add]; congr 1; ring
      have hlhs : Real.exp maxClockLogRate * dep.rate
            * (Real.exp (-maxClockLogRate) * ((⌊x₀⌋.toNat : ℝ) / dep.rate))
          = (⌊x₀⌋.toNat : ℝ) := by
        field_simp [dep.rate_pos.ne']; linear_combination (⌊x₀⌋.toNat : ℝ) * hmul_exp
      have hrhs : Real.exp maxClockLogRate * dep.rate
            * (M₀ + Real.exp maxClockLogRate * ((k₀ : ℝ) / dep.rate))
          = Real.exp maxClockLogRate * dep.rate * M₀
            + Real.exp (2 * maxClockLogRate) * (k₀ : ℝ) := by
        field_simp [dep.rate_pos.ne']; linear_combination (k₀ : ℝ) * h2e
      linarith
    have hM0_scaled : Real.exp maxClockLogRate * dep.rate * M₀ + 2 ≤ (1 / 16 : ℝ) * L * T := by
      have hmul := mul_le_mul_of_nonneg_left hT_big
        (mul_nonneg (Real.exp_pos maxClockLogRate).le dep.rate_pos.le)
      have hexp_simp : Real.exp maxClockLogRate * Real.exp (-2 * maxClockLogRate)
          = Real.exp (-maxClockLogRate) := by rw [← Real.exp_add]; congr 1; ring
      have hrhs : Real.exp maxClockLogRate * dep.rate
            * ((1 - u) * Real.exp (-2 * maxClockLogRate) * T) = L * T := by
        dsimp only [L]
        calc _ = (1 - u) * (Real.exp maxClockLogRate * Real.exp (-2 * maxClockLogRate))
              * dep.rate * T := by ring
          _ = _ := by rw [hexp_simp]
      have h2 : 2 ≤ Real.exp maxClockLogRate * dep.rate * (2 / dep.rate) := by
        have hr : dep.rate * (2 / dep.rate) = 2 := mul_div_cancel₀ _ dep.rate_pos.ne'
        have he : 1 ≤ Real.exp maxClockLogRate := Real.one_le_exp maxClockLogRate_pos.le
        calc (2 : ℝ) = 1 * 2 := (one_mul 2).symm
          _ ≤ Real.exp maxClockLogRate * 2 := by linarith
          _ = Real.exp maxClockLogRate * (dep.rate * (2 / dep.rate)) := by rw [hr]
          _ = _ := by ring
      linarith
    have h2k_le : Real.exp (2 * maxClockLogRate) ≤ 5 / 4 := by
      have h1 : 2 * maxClockLogRate = 1 / 1000 := by unfold maxClockLogRate; norm_num
      rw [h1]
      have hneg : 1 - (1 / 1000 : ℝ) ≤ Real.exp (-(1 / 1000 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 1000 : ℝ))]
      have hmul : Real.exp (1 / 1000 : ℝ) * (999 / 1000 : ℝ) ≤ 1 := by
        calc _ ≤ Real.exp (1 / 1000 : ℝ) * Real.exp (-(1 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      linarith
    have hk0_term : Real.exp (2 * maxClockLogRate) * (k₀ : ℝ) ≤ (5 / 96 : ℝ) * L * T := by
      have hk0r : (k₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk₀_le_M
      have h1 : Real.exp (2 * maxClockLogRate) * (k₀ : ℝ) ≤ (5 / 4 : ℝ) * (M : ℝ) :=
        mul_le_mul h2k_le hk0r (Nat.cast_nonneg _) (by norm_num)
      linarith
    have hx0_le_Blo : x₀ ≤ ((B_lo * B_c : ℕ) : ℝ) := by
      have hNlo_lt : ⌊(1 / 8 : ℝ) * L * T⌋₊ < B_lo * B_c := by
        dsimp only [B_lo]
        have h1 := Nat.div_add_mod ⌊(1 / 8 : ℝ) * L * T⌋₊ B_c
        have h2 := Nat.mod_lt ⌊(1 / 8 : ℝ) * L * T⌋₊ hBc_pos
        have h3 : (⌊(1 / 8 : ℝ) * L * T⌋₊ / B_c + 1) * B_c
            = B_c * (⌊(1 / 8 : ℝ) * L * T⌋₊ / B_c) + B_c := by ring
        omega
      have hNlo_gt : (1 / 8 : ℝ) * L * T - 1 < (⌊(1 / 8 : ℝ) * L * T⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((1 / 8 : ℝ) * L * T)]
      have hNlo_r : (⌊(1 / 8 : ℝ) * L * T⌋₊ : ℝ) < ((B_lo * B_c : ℕ) : ℝ) := by
        exact_mod_cast hNlo_lt
      linarith
    have hBhi_lt_xs : ((B_hi * B_c : ℕ) : ℝ) < x_s := by
      have hBhi_r : ((B_hi * B_c : ℕ) : ℝ) ≤ (5 / 8 : ℝ) * L * T :=
        (by exact_mod_cast Nat.div_mul_le_self ⌊(5 / 8 : ℝ) * L * T⌋₊ B_c :
            ((B_hi * B_c : ℕ) : ℝ) ≤ (⌊(5 / 8 : ℝ) * L * T⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      linarith
    let S : Finset ℕ := OutBlks.biUnion fun b => Finset.Ico (b * B_c) ((b + 1) * B_c)
    have hS_disj : Set.PairwiseDisjoint (OutBlks : Set ℕ)
        (fun b => Finset.Ico (b * B_c) ((b + 1) * B_c)) := by
      intro b₁ _ b₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Ico] at h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (b₁ + 1) * B_c ≤ b₂ * B_c := Nat.mul_le_mul_right B_c hlt; omega
      · have : (b₂ + 1) * B_c ≤ b₁ * B_c := Nat.mul_le_mul_right B_c hgt; omega
    have hS_card : S.card = OutBlks.card * B_c := by
      rw [Finset.card_biUnion hS_disj]
      have h1 : ∀ b ∈ OutBlks, (Finset.Ico (b * B_c) ((b + 1) * B_c)).card = B_c := fun b _ => by
        rw [Nat.card_Ico]
        have : (b + 1) * B_c = b * B_c + B_c := by ring
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    have hS_uncov : ∀ n ∈ S, ¬ ∃ k < K, Covers (plays r) k n := by
      classical
      intro n hn ⟨k, _, hcov⟩
      obtain ⟨b, hb, hnIco⟩ := Finset.mem_biUnion.mp hn
      have hout := hOut_hit b hb
      have hn_blk : n ∈ w.source.block b := by
        simp only [Finset.mem_Ico] at hnIco
        simp only [CaptureDevice.block, List.mem_range']
        have hfirst : w.source.first b = b * B_c := rfl
        have hnext : w.source.first (b + 1) = (b + 1) * B_c := rfl
        rw [hfirst, hnext]
        refine ⟨n - b * B_c, ?_, by omega⟩
        have : (b + 1) * B_c = b * B_c + B_c := by ring
        omega
      have hnone := noArq_block_never_played_of_outage dep lookahead hho p b r hr hout hn_blk
      unfold World.playTime Spec.playTime at hnone
      have hex : ∃ k', Covers (plays r) k' n := ⟨k, hcov⟩
      rw [dite_eq_left hex] at hnone
      obtain ⟨x, y, hx, hy, _⟩ := Nat.find_spec hex
      dsimp only [plays, w] at hx hy
      rw [hx, hy] at hnone
      cases hnone
    have hS_filt : (S.filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < x_s) = S := by
      rw [Finset.filter_eq_self]
      intro n hn
      obtain ⟨b, hb, hnIco⟩ := Finset.mem_biUnion.mp hn
      have hbIco := Finset.mem_Ico.mp (hOut_sub hb)
      have ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hnIco
      have hlo_n : B_lo * B_c ≤ n := (Nat.mul_le_mul_right B_c hbIco.1).trans hn1
      have hhi_n : n < B_hi * B_c :=
        hn2.trans_le (Nat.mul_le_mul_right B_c (Nat.succ_le_of_lt hbIco.2))
      exact ⟨hx0_le_Blo.trans (by exact_mod_cast hlo_n),
        (by exact_mod_cast hhi_n : (n : ℝ) < ((B_hi * B_c : ℕ) : ℝ)).trans hBhi_lt_xs⟩
    have h3M : OutBlks.card * B_c ≤ 3 * M := by
      have h := huncov S hS_uncov
      rwa [hS_filt, hS_card] at h
    have h3Mr : (B_c : ℝ) * (OutBlks.card : ℝ) ≤ 3 * (M : ℝ) := by
      have : (OutBlks.card : ℝ) * (B_c : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast h3M
      linarith
    linarith

end DeterministicNoArq

/-! ## Section 3: Pure-`c.missed` long-run `leastExpectedCost` lower bound -/

section MainNoArqBound

/-- **Explicit pure-`c.missed` outage floor for ANY handover-only (`NoArq`) coded solution** on
`UnifiedWorld`: speaker-averaged rate of permanently lost frames from link burst outages at
handover release, scaled ONLY by `c.missed` (strictly positive even when `c.latency = 0` and
`c.tracking = 0`). -/
def unifiedNoArqMissedFloor [DecidableEq H] (dep : Deployment H R) (c : Weights) (u : ℝ) :
    ℝ≥0∞ :=
  if u < 1 then
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if dep.host r ≠ dep.sender then
        (c.missed : ℝ≥0∞)
          * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
          * noArqOutageProb (H := H) (R := R) dep.sender (dep.host r)
      else 0
  else 0

/-- Strict positivity of `unifiedNoArqMissedFloor` whenever at least one speaker is remote,
`0 < c.missed`, and `u < 1` (requiring NO assumption on `c.latency` or `c.tracking`). -/
theorem unifiedNoArqMissedFloor_pos [DecidableEq H] (dep : Deployment H R) {c : Weights} {u : ℝ}
    (hrem : ∃ r : Fin R, dep.host r ≠ dep.sender) (hm : 0 < c.missed) (hu1 : u < 1) :
    0 < unifiedNoArqMissedFloor dep c u := by
  obtain ⟨r₀, hr₀⟩ := hrem
  unfold unifiedNoArqMissedFloor
  rw [ite_eq_left hu1]
  have hterm : 0 < (c.missed : ℝ≥0∞)
      * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
      * noArqOutageProb (H := H) (R := R) dep.sender (dep.host r₀) := by
    have hcoeff : 0 < (1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate := by
      have := dep.rate_pos; positivity
    exact ENNReal.mul_pos
      (ENNReal.mul_pos (ENNReal.coe_pos.mpr hm).ne' (ENNReal.ofReal_pos.mpr hcoeff).ne').ne'
      (noArqOutageProb_pos dep.sender (dep.host r₀)).ne'
  let f : Fin R → ℝ≥0∞ := fun r =>
    if dep.host r ≠ dep.sender then
      (c.missed : ℝ≥0∞)
        * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
        * noArqOutageProb (H := H) (R := R) dep.sender (dep.host r)
    else 0
  have hsum : 0 < ∑ r : Fin R, f r := by
    refine lt_of_lt_of_le hterm ?_
    calc _ = f r₀ := (ite_eq_left hr₀).symm
      _ ≤ ∑ r : Fin R, f r :=
        Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ r₀)
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top R)) hsum.ne'

private def noArqBlockCountM (dep : Deployment H R) (u T : ℝ) (r : Fin R)
    (p : UnifiedSpace H R) : ℕ := by
  classical
  let L := (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
  let B_c := dep.devBlockSize none
  exact ((Finset.Ico (⌊(1 / 8 : ℝ) * L * T⌋₊ / B_c + 1) (⌊(5 / 8 : ℝ) * L * T⌋₊ / B_c)).filter
    fun b => p ∈ noArqBlockHitM dep r b).card

private def noArqLowerR [DecidableEq H] (dep : Deployment H R) (c : Weights) (u T : ℝ)
    (r : Fin R) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if dep.host r ≠ dep.sender then
    (c.missed : ℝ≥0∞) * ENNReal.ofReal ((dep.devBlockSize none : ℝ) / 16)
      * (noArqBlockCountM dep u T r p : ℝ≥0∞) / ENNReal.ofReal T
  else 0

private def noArqObs [DecidableEq H] (dep : Deployment H R) (c : Weights) (u M₀ T : ℝ)
    (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (startGoodSet dep M₀).indicator
    (fun q => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, noArqLowerR dep c u T r q) p

private theorem noArqBlockCountM_le (dep : Deployment H R) (u T : ℝ) (r : Fin R)
    (p : UnifiedSpace H R) :
    noArqBlockCountM dep u T r p
      ≤ ⌊(5 / 8 : ℝ) * ((1 - u) * Real.exp (-maxClockLogRate) * dep.rate) * T⌋₊
        / dep.devBlockSize none := by
  classical
  unfold noArqBlockCountM
  exact ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico])).trans (Nat.sub_le _ _)

private theorem noArqObs_le_bound [DecidableEq H] (dep : Deployment H R) (hR : 0 < R)
    (c : Weights) {u M₀ T : ℝ} (hu1 : u < 1) (hT : 0 < T) (p : UnifiedSpace H R) :
    noArqObs dep c u M₀ T p
      ≤ (c.missed : ℝ≥0∞)
        * ENNReal.ofReal ((5 / 128 : ℝ) * ((1 - u) * Real.exp (-maxClockLogRate) * dep.rate)) := by
  set L := (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
  set B_c := dep.devBlockSize none
  set B := (c.missed : ℝ≥0∞) * ENNReal.ofReal ((5 / 128 : ℝ) * L)
  have hL_pos : 0 < L := mul_pos (mul_pos (sub_pos.mpr hu1) (Real.exp_pos _)) dep.rate_pos
  unfold noArqObs
  by_cases hp : p ∈ startGoodSet dep M₀
  · rw [Set.indicator_of_mem hp]
    have hr_le : ∀ r : Fin R, noArqLowerR dep c u T r p ≤ B := fun r => by
      unfold noArqLowerR
      split_ifs
      · have hC_le : noArqBlockCountM dep u T r p ≤ ⌊(5 / 8 : ℝ) * L * T⌋₊ / B_c :=
          noArqBlockCountM_le dep u T r p
        have hBC_le : B_c * noArqBlockCountM dep u T r p ≤ ⌊(5 / 8 : ℝ) * L * T⌋₊ :=
          (Nat.mul_le_mul_left B_c hC_le).trans (by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
        have hBC_r : ((B_c : ℝ) / 16) * (noArqBlockCountM dep u T r p : ℝ)
            ≤ (5 / 128 : ℝ) * L * T := by
          have h1 : (B_c : ℝ) * (noArqBlockCountM dep u T r p : ℝ) ≤ (5 / 8 : ℝ) * L * T :=
            (by exact_mod_cast hBC_le :
                (B_c : ℝ) * (noArqBlockCountM dep u T r p : ℝ)
                  ≤ (⌊(5 / 8 : ℝ) * L * T⌋₊ : ℝ)).trans
              (Nat.floor_le (by positivity))
          linarith
        rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hT).ne')
          (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
        dsimp only [B]; rw [mul_assoc]
        refine mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hBC_r
      · exact zero_le
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, noArqLowerR dep c u T r p
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, B :=
          mul_le_mul_right (Finset.sum_le_sum fun r _ => hr_le r) _
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top R),
            one_mul]
  · rw [Set.indicator_of_notMem hp]; exact zero_le

private theorem noArqObs_le_part [DecidableEq H] (dep : Deployment H R) {Msg : Type}
    (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u M₀ T : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hho : UnifiedHandoverOnly dep τ) (hM₀ : 0 ≤ M₀) (hT : 0 < T)
    (hT_big : 16 * (M₀ + 2 / dep.rate) ≤ (1 - u) * Real.exp (-2 * maxClockLogRate) * T)
    (p : UnifiedSpace H R) (hsp : τ.WithinStep (unifiedWorld dep p) lookahead u)
    (htH : Tame (hostPausedRaw (extractHyper p.1) (extractDyn p.2) dep.sender))
    (htL : ∀ r : Fin R,
      Tame (linkPausedRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)))
    (htO : ∀ r : Fin R,
      Tame (outageRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r))) :
    noArqObs dep c u M₀ T p
      ≤ ((c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs
          (fun r k => (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T)
        / ENNReal.ofReal T := by
  classical
  set L := (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
  set B_c := dep.devBlockSize none
  unfold noArqObs
  by_cases hsg : p ∈ startGoodSet dep M₀
  · rw [Set.indicator_of_mem hsg]
    have hpart_ge : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if dep.host r ≠ dep.sender then
          (c.missed : ℝ≥0∞) * ENNReal.ofReal ((B_c : ℝ) / 16)
            * (noArqBlockCountM dep u T r p : ℝ≥0∞)
        else 0)
        ≤ (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs
            (fun r k => (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T := by
      unfold World.accruedOutputs
      conv_rhs => rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      split_ifs with hr
      · rw [mul_assoc]
        refine mul_le_mul_right ?_ _
        let OutBlks := (Finset.Ico (⌊(1 / 8 : ℝ) * L * T⌋₊ / B_c + 1)
          (⌊(5 / 8 : ℝ) * L * T⌋₊ / B_c)).filter fun b => p ∈ noArqBlockHitM dep r b
        have hcnt : noArqBlockCountM dep u T r p = OutBlks.card := by
          unfold noArqBlockCountM; congr 1
        have hdet := noArq_outage_blocks_le_missed dep lookahead τ hho hu0 hu1 p hsp r hr
          hM₀ hsg hT hT_big OutBlks (Finset.filter_subset _ _)
          (fun b hb => (mem_noArqBlockHitM_iff dep r b p htH (htL r) (htO r)).mp
            (Finset.mem_filter.mp hb).2)
        rw [hcnt, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine (ENNReal.ofReal_le_ofReal hdet).trans ?_
        rw [ENNReal.ofReal_natCast, Nat.cast_sum]
        refine (Finset.sum_le_sum fun k hk => ?_).trans (sum_le_tsum _)
        have hout_lt : ((unifiedWorld dep p).speaker r).out k < T :=
          not_le.mp (Nat.find_min (exists_out_ge dep p r T) (Finset.mem_range.mp hk))
        rw [ite_eq_left hout_lt]
      · exact zero_le
    have hrew : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, noArqLowerR dep c u T r p
        = ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            if dep.host r ≠ dep.sender then
              (c.missed : ℝ≥0∞) * ENNReal.ofReal ((B_c : ℝ) / 16)
                * (noArqBlockCountM dep u T r p : ℝ≥0∞)
            else 0) / ENNReal.ofReal T := by
      rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      unfold noArqLowerR; split_ifs <;> simp [div_eq_mul_inv, B_c]
    rw [hrew]; exact ENNReal.div_le_div_right hpart_ge _
  · rw [Set.indicator_of_notMem hsg]; exact zero_le

private theorem noArqBlockCountM_eq_sum (dep : Deployment H R) (u T : ℝ) (r : Fin R)
    (p : UnifiedSpace H R) :
    let L := (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
    let B_c := dep.devBlockSize none
    (noArqBlockCountM dep u T r p : ℝ≥0∞)
      = ∑ b ∈ Finset.Ico (⌊(1 / 8 : ℝ) * L * T⌋₊ / B_c + 1) (⌊(5 / 8 : ℝ) * L * T⌋₊ / B_c),
          (noArqBlockHitM dep r b).indicator (fun _ => (1 : ℝ≥0∞)) p := by
  classical
  dsimp only
  unfold noArqBlockCountM
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : p ∈ noArqBlockHitM dep r b <;> simp [h]

private theorem measurable_noArqBlockCountM (dep : Deployment H R) (u T : ℝ) (r : Fin R) :
    Measurable fun p : UnifiedSpace H R => (noArqBlockCountM dep u T r p : ℝ≥0∞) := by
  simp_rw [noArqBlockCountM_eq_sum dep u T r]
  exact Finset.measurable_sum _ fun b _ =>
    measurable_const.indicator (measurableSet_noArqBlockHitM dep r b)

private theorem noArqBlockCountM_lintegral (dep : Deployment H R) (u M₀ T : ℝ) (r : Fin R) :
    let L := (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
    let B_c := dep.devBlockSize none
    ∫⁻ p in startGoodSet dep M₀, (noArqBlockCountM dep u T r p : ℝ≥0∞) ∂unifiedMeasure
      = ((⌊(5 / 8 : ℝ) * L * T⌋₊ / B_c - (⌊(1 / 8 : ℝ) * L * T⌋₊ / B_c + 1) : ℕ) : ℝ≥0∞)
        * (unifiedMeasure (startGoodSet dep M₀)
          * noArqOutageProb (H := H) (R := R) dep.sender (dep.host r)) := by
  dsimp only
  simp_rw [noArqBlockCountM_eq_sum dep u T r]
  rw [lintegral_finsetSum _ fun b _ =>
      measurable_const.indicator (measurableSet_noArqBlockHitM dep r b)]
  have heach : ∀ b ∈ Finset.Ico
        (⌊(1 / 8 : ℝ) * ((1 - u) * Real.exp (-maxClockLogRate) * dep.rate) * T⌋₊
            / dep.devBlockSize none + 1)
        (⌊(5 / 8 : ℝ) * ((1 - u) * Real.exp (-maxClockLogRate) * dep.rate) * T⌋₊
            / dep.devBlockSize none),
      ∫⁻ p in startGoodSet dep M₀,
          (noArqBlockHitM dep r b).indicator (fun _ => (1 : ℝ≥0∞)) p ∂unifiedMeasure
        = unifiedMeasure (startGoodSet dep M₀)
          * noArqOutageProb (H := H) (R := R) dep.sender (dep.host r) := fun b _ => by
    rw [lintegral_indicator_const (measurableSet_noArqBlockHitM dep r b), one_mul,
      Measure.restrict_apply (measurableSet_noArqBlockHitM dep r b), Set.inter_comm]
    exact unifiedMeasure_startGood_inter_noArqBlockHitM dep M₀ r b
  rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

private theorem noArqObs_lintegral_ge [DecidableEq H] (dep : Deployment H R) (c : Weights)
    {u M₀ T : ℝ} (hu1 : u < 1) (hT : 0 < T)
    (hTblk : 16 * (dep.devBlockSize none : ℝ)
      ≤ (1 - u) * Real.exp (-maxClockLogRate) * dep.rate * T) :
    unifiedMeasure (startGoodSet dep M₀) * unifiedNoArqMissedFloor dep c u
      ≤ ∫⁻ p, noArqObs dep c u M₀ T p ∂unifiedMeasure := by
  set L := (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
  set B_c := dep.devBlockSize none
  have hL_pos : 0 < L := mul_pos (mul_pos (sub_pos.mpr hu1) (Real.exp_pos _)) dep.rate_pos
  have hspan := noArq_block_span_ge B_c (dep.devBlockSize_pos none) hTblk
  have hmeas_lr : ∀ r : Fin R, Measurable (noArqLowerR dep c u T r) := fun r => by
    unfold noArqLowerR; split_ifs
    · exact ((measurable_noArqBlockCountM dep u T r).const_mul _).div_const _
    · exact measurable_const
  unfold noArqObs
  rw [lintegral_indicator (measurableSet_startGoodSet dep M₀),
    lintegral_const_mul _ (Finset.measurable_sum _ fun r _ => hmeas_lr r),
    lintegral_finsetSum _ fun r _ => hmeas_lr r]
  unfold unifiedNoArqMissedFloor
  rw [ite_eq_left hu1, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
  unfold noArqLowerR
  split_ifs with hr
  · conv_rhs =>
      arg 2; ext p; rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ ((measurable_noArqBlockCountM dep u T r).const_mul _),
      lintegral_const_mul _ (measurable_noArqBlockCountM dep u T r),
      noArqBlockCountM_lintegral dep u M₀ T r]
    set B_lo := ⌊(1 / 8 : ℝ) * L * T⌋₊ / B_c + 1
    set B_hi := ⌊(5 / 8 : ℝ) * L * T⌋₊ / B_c
    have hratio : ENNReal.ofReal ((1 / 64 : ℝ) * L)
        ≤ ENNReal.ofReal ((B_c : ℝ) / 16) * ((B_hi - B_lo : ℕ) : ℝ≥0∞)
          * (ENNReal.ofReal T)⁻¹ := by
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr hT).ne') (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hspan.2])
    rw [show (1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
      = (1 / 64 : ℝ) * L by dsimp only [L]; ring]
    calc unifiedMeasure (startGoodSet dep M₀)
          * ((c.missed : ℝ≥0∞) * ENNReal.ofReal ((1 / 64 : ℝ) * L)
            * noArqOutageProb (H := H) (R := R) dep.sender (dep.host r))
        = unifiedMeasure (startGoodSet dep M₀) * (c.missed : ℝ≥0∞)
            * noArqOutageProb (H := H) (R := R) dep.sender (dep.host r)
            * ENNReal.ofReal ((1 / 64 : ℝ) * L) := by ring
      _ ≤ unifiedMeasure (startGoodSet dep M₀) * (c.missed : ℝ≥0∞)
            * noArqOutageProb (H := H) (R := R) dep.sender (dep.host r)
            * (ENNReal.ofReal ((B_c : ℝ) / 16) * ((B_hi - B_lo : ℕ) : ℝ≥0∞)
              * (ENNReal.ofReal T)⁻¹) := mul_le_mul_right hratio _
      _ = (c.missed : ℝ≥0∞) * ENNReal.ofReal ((B_c : ℝ) / 16)
            * (((B_hi - B_lo : ℕ) : ℝ≥0∞)
              * (unifiedMeasure (startGoodSet dep M₀)
                * noArqOutageProb (H := H) (R := R) dep.sender (dep.host r)))
            * (ENNReal.ofReal T)⁻¹ := by ring
  · simp

private theorem ae_tame_all_links (dep : Deployment H R) :
    ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure,
      Tame (hostPausedRaw (extractHyper p.1) (extractDyn p.2) dep.sender)
      ∧ (∀ r : Fin R,
          Tame (linkPausedRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)))
      ∧ (∀ r : Fin R,
          Tame (outageRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r))) :=
  (hostPausedRaw_ae_tame dep.sender).and
    ((ae_all_iff.mpr fun r => linkPausedRaw_ae_tame dep.sender (dep.host r)).and
      (ae_all_iff.mpr fun r => outageRaw_ae_tame dep.sender (dep.host r)))

private theorem unified_noArq_outage_missed_lower_bound_M0 [DecidableEq H] (dep : Deployment H R)
    (hR : 0 < R) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hho : UnifiedHandoverOnly dep τ)
    (hstep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) (M₀ : ℕ) :
    unifiedMeasure (startGoodSet dep (M₀ : ℝ)) * unifiedNoArqMissedFloor dep c u
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  set L : ℝ := (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
  set B_c : ℕ := dep.devBlockSize none
  have hL_pos : 0 < L := mul_pos (mul_pos (sub_pos.mpr hu1) (Real.exp_pos _)) dep.rate_pos
  set B : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal ((5 / 128 : ℝ) * L)
  have hB_ne_top : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  set T₀ : ℝ := max 1 (max
    (16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate)))
    (16 * (B_c : ℝ) / L))
  let T : ℕ → ℝ := fun n => (n : ℝ) + T₀
  have hT_tend : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ T₀ tendsto_natCast_atTop_atTop
  have hT_props : ∀ n : ℕ, 0 < T n
      ∧ 16 * ((M₀ : ℝ) + 2 / dep.rate) ≤ (1 - u) * Real.exp (-2 * maxClockLogRate) * T n
      ∧ 16 * (B_c : ℝ) ≤ L * T n := fun n => by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hT1 : 1 ≤ T n := by
      have := le_max_left 1 (max
        (16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate)))
        (16 * (B_c : ℝ) / L))
      dsimp only [T, T₀]; linarith
    have hden : 0 < (1 - u) * Real.exp (-2 * maxClockLogRate) :=
      mul_pos (sub_pos.mpr hu1) (Real.exp_pos _)
    have hT2 : 16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate))
        ≤ T n := by
      have h0 : 16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate))
          ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
      dsimp only [T]; linarith
    have hT3 : 16 * (B_c : ℝ) / L ≤ T n := by
      have h0 : 16 * (B_c : ℝ) / L ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
      dsimp only [T]; linarith
    refine ⟨lt_of_lt_of_le zero_lt_one hT1, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hT2 hden.le
      rwa [mul_div_cancel₀ _ hden.ne'] at hmul
    · have hmul := mul_le_mul_of_nonneg_left hT3 hL_pos.le
      rwa [mul_div_cancel₀ _ hL_pos.ne'] at hmul
  let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p => noArqObs dep c u (M₀ : ℝ) (T n) p
  let part : UnifiedSpace H R → Time → ℝ≥0∞ := fun p t =>
    (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs
      (fun r k => (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) t
  have hpart : ∀ p t, part p t ≤ (unifiedWorld dep p).accruedCost
      (τ.plays (unifiedWorld dep p) lookahead) c t := fun _ _ => by
    unfold part World.accruedCost; exact le_add_right le_add_self
  have hobs_bdd : ∀ n p, obs n p ≤ B := fun n p =>
    noArqObs_le_bound dep hR c hu1 (hT_props n).1 p
  have hobs_path : ∀ᵐ p ∂unifiedMeasure, ∀ n,
      obs n p ≤ part p (T n) / ENNReal.ofReal (T n) := by
    filter_upwards [hstep, ae_tame_all_links dep] with p hsp ⟨htH, htL, htO⟩ n
    exact noArqObs_le_part dep τ lookahead c hu0 hu1 hho (Nat.cast_nonneg M₀)
      (hT_props n).1 (hT_props n).2.1 p hsp htH htL htO
  have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (P := unifiedMeasure)
    (world := unifiedWorld dep) (lookahead := lookahead) (c := c) (obs := obs) (part := part)
    hT_tend hB_ne_top hobs_bdd hpart hobs_path
  have hint_ge : ∀ n : ℕ,
      unifiedMeasure (startGoodSet dep (M₀ : ℝ)) * unifiedNoArqMissedFloor dep c u
        ≤ ∫⁻ p, obs n p ∂unifiedMeasure := fun n =>
    noArqObs_lintegral_ge dep c hu1 (hT_props n).1 (hT_props n).2.2
  exact (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hint_ge)).trans
    ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hrf)

/-- **`NoArq` (handover-only) pure-`c.missed` long-run `leastExpectedCost` lower bound on
`UnifiedWorld`:** EVERY handover-only coded solution `τ` (`UnifiedHandoverOnly dep τ`, including
`FixedDelay.solution` for ANY `copies : ℕ` and ANY fixed latency `L : ℝ`) with a.s. `WithinStep u`
(`0 ≤ u < 1`) incurs at least `unifiedNoArqMissedFloor dep c u` from the **`c.missed` term alone**
(strictly positive whenever `∃ r, dep.host r ≠ dep.sender` and `0 < c.missed`, even when
`c.latency = 0` and `c.tracking = 0`). -/
theorem unified_noArq_outage_missed_lower_bound [DecidableEq H] (dep : Deployment H R)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hho : UnifiedHandoverOnly dep τ)
    (hmeas : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T)
    (hstep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) :
    unifiedNoArqMissedFloor dep c u
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  have _ := hmeas
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedNoArqMissedFloor]
  have hfloor_ne_top : unifiedNoArqMissedFloor dep c u ≠ ⊤ := by
    unfold unifiedNoArqMissedFloor
    rw [ite_eq_left hu1]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
      (ENNReal.sum_ne_top.mpr fun r _ => ?_)
    split_ifs
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
        (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
    · exact ENNReal.zero_ne_top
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
    (b := unifiedNoArqMissedFloor dep c u) (Or.inr hfloor_ne_top)
  rw [one_mul] at hlim
  exact le_of_tendsto hlim
    (Eventually.of_forall (unified_noArq_outage_missed_lower_bound_M0 dep hR τ lookahead c hu0 hu1
      hho hstep))

/-- Direct specialization to `FixedDelay.solution`: EVERY `FixedDelay` parameterization
(`∀ L copies period slew`) with `p.sender = dep.sender`, measurable accrued cost, and a.s.
`WithinStep u` (`0 ≤ u < 1`) incurs at least `unifiedNoArqMissedFloor dep c u` from `c.missed`
alone (even when `c.latency = 0` and `c.tracking = 0`). -/
theorem unified_fixedDelay_noArq_missed_lower_bound [DecidableEq H] (dep : Deployment H R)
    (p : FixedDelay.Params H) (hps : p.sender = dep.sender) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmeas : ∀ T : Time, Measurable fun x : UnifiedSpace H R =>
      (unifiedWorld dep x).accruedCost
        ((FixedDelay.solution p).toCoded.plays (unifiedWorld dep x) lookahead) c T)
    (hstep : ∀ᵐ x ∂unifiedMeasure,
      (FixedDelay.solution p).toCoded.WithinStep (unifiedWorld dep x) lookahead u) :
    unifiedNoArqMissedFloor dep c u
      ≤ (FixedDelay.solution p).toCoded.leastExpectedCost unifiedMeasure (unifiedWorld dep)
          lookahead c :=
  unified_noArq_outage_missed_lower_bound dep (FixedDelay.solution p).toCoded lookahead c hu0 hu1
    (fixedDelay_unifiedHandoverOnly dep p hps) hmeas hstep

/-- Conditional-on-static-hyperparameter stationary link outage-at-release probability. -/
def condNoArqOutageProb (i j : H) (θ_s : StaticHyperSpace H R) : ℝ≥0∞ :=
  condPathMeasure {q | assemblePaths (extractStaticHyper θ_s) q ∈ linkOutageAtM i j 0}

/-- Static-hyperparameter slice `NoArq` missed-sample lower bound on `UnifiedWorld`:
holds for EVERY measurable `E_s ⊆ StaticHyperSpace H R` with `0 < staticHyperMeasure E_s`
and EVERY `UnifiedHandoverOnly dep τ` coded solution `τ`! -/
theorem staticSlice_noArq_outage_missed_lower_bound [DecidableEq H] (dep : Deployment H R)
    {E_s : Set (StaticHyperSpace H R)} (hE_s : MeasurableSet E_s)
    (hpos : 0 < staticHyperMeasure E_s)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hho : UnifiedHandoverOnly dep τ)
    (hstep : ∀ᵐ p ∂(Measure.map
        (fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) => assembleRaw a.1 a.2)
        (((staticHyperMeasure E_s)⁻¹ • staticHyperMeasure.restrict E_s).prod condMeasure)),
      τ.WithinStep (unifiedWorld dep p) lookahead u) :
    let μ_s := (staticHyperMeasure E_s)⁻¹ • staticHyperMeasure.restrict E_s
    let P_s := Measure.map
      (fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) => assembleRaw a.1 a.2)
      (μ_s.prod condMeasure)
    ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if dep.host r ≠ dep.sender then
          (c.missed : ℝ≥0∞)
            * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
            * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s ∂μ_s
        else 0)
      ≤ τ.leastExpectedCost P_s (unifiedWorld dep) lookahead c := by
  dsimp only
  set μ_s : Measure (StaticHyperSpace H R) :=
    (staticHyperMeasure E_s)⁻¹ • staticHyperMeasure.restrict E_s
  set P_s : Measure (UnifiedSpace H R) :=
    Measure.map (fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
      assembleRaw a.1 a.2) (μ_s.prod condMeasure)
  have hprob_s : IsProbabilityMeasure μ_s := ⟨by
    dsimp only [μ_s]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)⟩
  have hprob_Ps : IsProbabilityMeasure P_s := ⟨by
    dsimp only [P_s]
    rw [Measure.map_apply measurable_assembleRaw MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  set floor : ℝ≥0∞ := (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
    if dep.host r ≠ dep.sender then
      (c.missed : ℝ≥0∞)
        * ENNReal.ofReal ((1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
        * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s ∂μ_s
    else 0
  have hfloor_ne_top : floor ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne'))
      (ENNReal.sum_ne_top.mpr fun r _ => ?_)
    split_ifs
    · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) ?_
      have hle1 : ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s ∂μ_s ≤ 1 := by
        calc _ ≤ ∫⁻ _θ_s, (1 : ℝ≥0∞) ∂μ_s := lintegral_mono fun _ => prob_le_one
          _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    · exact ENNReal.zero_ne_top
  -- `P_s` is dominated by `(staticHyperMeasure E_s)⁻¹ • unifiedMeasure`, transferring tameness.
  have hae_tame : ∀ᵐ p ∂P_s,
      Tame (hostPausedRaw (extractHyper p.1) (extractDyn p.2) dep.sender)
      ∧ (∀ r : Fin R,
          Tame (linkPausedRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)))
      ∧ (∀ r : Fin R,
          Tame (outageRaw (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r))) := by
    have hPs_le : ∀ S : Set (UnifiedSpace H R),
        P_s S ≤ (staticHyperMeasure E_s)⁻¹ * unifiedMeasure S := fun S => by
      have hprod_le : μ_s.prod (condMeasure (H := H) (R := R))
          ≤ (staticHyperMeasure E_s)⁻¹
              • staticHyperMeasure.prod (condMeasure (H := H) (R := R)) := by
        have h1 : μ_s.prod (condMeasure (H := H) (R := R))
            = (staticHyperMeasure E_s)⁻¹ • (staticHyperMeasure.restrict E_s).prod
                (condMeasure (H := H) (R := R)) := by
          ext B hB
          rw [smul_apply, smul_eq_mul, Measure.prod_apply hB, Measure.prod_apply hB,
            lintegral_smul_measure, smul_eq_mul]
        rw [h1]
        refine Measure.le_iff'.mpr fun A => ?_
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_right
          (Measure.le_iff'.mp (Measure.prod_mono Measure.restrict_le_self le_rfl) A) _
      have hmap_le : P_s ≤ (staticHyperMeasure E_s)⁻¹ • unifiedMeasure :=
        Measure.le_iff.mpr fun A hA => by
          rw [Measure.map_apply measurable_assembleRaw hA, smul_apply, smul_eq_mul,
            ← map_assembleRaw_eq, Measure.map_apply measurable_assembleRaw hA]
          have h := Measure.le_iff'.mp hprod_le
            ((fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
              assembleRaw a.1 a.2) ⁻¹' A)
          simpa only [smul_apply, smul_eq_mul] using h
      simpa only [smul_apply, smul_eq_mul] using Measure.le_iff'.mp hmap_le S
    have hnull := ae_iff.mp (ae_tame_all_links dep)
    rw [ae_iff]
    exact le_antisymm ((hPs_le _).trans (by rw [hnull, mul_zero])) zero_le
  -- Exact slice factorization for `startGoodSet dep M₀ ∩ noArqBlockHitM dep r b`:
  have hfact : ∀ (M₀ : ℝ) (r : Fin R) (b : ℕ),
      P_s (startGoodSet dep M₀ ∩ noArqBlockHitM dep r b)
        = unifiedMeasure (startGoodSet dep M₀)
          * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s ∂μ_s := fun M₀ r b => by
    have hSm : MeasurableSet (startGoodSet dep M₀ ∩ noArqBlockHitM dep r b) :=
      (measurableSet_startGoodSet dep M₀).inter (measurableSet_noArqBlockHitM dep r b)
    rw [Measure.map_apply measurable_assembleRaw hSm,
      Measure.prod_apply (hSm.preimage measurable_assembleRaw)]
    have hsec : ∀ θ_s : StaticHyperSpace H R,
        condMeasure (Prod.mk θ_s ⁻¹'
            ((fun a : StaticHyperSpace H R × (DynHyperSpace H R × DynSpace H R) =>
              assembleRaw a.1 a.2) ⁻¹' (startGoodSet dep M₀ ∩ noArqBlockHitM dep r b)))
          = unifiedMeasure (startGoodSet dep M₀)
            * condNoArqOutageProb dep.sender (dep.host r) θ_s := fun θ_s =>
      condMeasure_startGood_inter_noArqBlockHitM dep M₀ r b θ_s
    simp_rw [hsec]
    rw [lintegral_const_mul' _ _ (measure_ne_top _ _)]
  have hM0_bound : ∀ M₀ : ℕ,
      unifiedMeasure (startGoodSet dep (M₀ : ℝ)) * floor
        ≤ τ.leastExpectedCost P_s (unifiedWorld dep) lookahead c := fun M₀ => by
    set L : ℝ := (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
    set B_c : ℕ := dep.devBlockSize none
    have hL_pos : 0 < L := mul_pos (mul_pos (sub_pos.mpr hu1) (Real.exp_pos _)) dep.rate_pos
    set B : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ENNReal.ofReal ((5 / 128 : ℝ) * L)
    have hB_ne_top : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    set T₀ : ℝ := max 1 (max
      (16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate)))
      (16 * (B_c : ℝ) / L))
    let T : ℕ → ℝ := fun n => (n : ℝ) + T₀
    have hT_tend : Tendsto T atTop atTop :=
      tendsto_atTop_add_const_right _ T₀ tendsto_natCast_atTop_atTop
    have hT_props : ∀ n : ℕ, 0 < T n
        ∧ 16 * ((M₀ : ℝ) + 2 / dep.rate) ≤ (1 - u) * Real.exp (-2 * maxClockLogRate) * T n
        ∧ 16 * (B_c : ℝ) ≤ L * T n := fun n => by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hT1 : 1 ≤ T n := by
        have := le_max_left 1 (max
          (16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate)))
          (16 * (B_c : ℝ) / L))
        dsimp only [T, T₀]; linarith
      have hden : 0 < (1 - u) * Real.exp (-2 * maxClockLogRate) :=
        mul_pos (sub_pos.mpr hu1) (Real.exp_pos _)
      have hT2 : 16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate))
          ≤ T n := by
        have h0 : 16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate))
            ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
        dsimp only [T]; linarith
      have hT3 : 16 * (B_c : ℝ) / L ≤ T n := by
        have h0 : 16 * (B_c : ℝ) / L ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
        dsimp only [T]; linarith
      refine ⟨lt_of_lt_of_le zero_lt_one hT1, ?_, ?_⟩
      · have hmul := mul_le_mul_of_nonneg_left hT2 hden.le
        rwa [mul_div_cancel₀ _ hden.ne'] at hmul
      · have hmul := mul_le_mul_of_nonneg_left hT3 hL_pos.le
        rwa [mul_div_cancel₀ _ hL_pos.ne'] at hmul
    let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p => noArqObs dep c u (M₀ : ℝ) (T n) p
    let part : UnifiedSpace H R → Time → ℝ≥0∞ := fun p t =>
      (c.missed : ℝ≥0∞) * (unifiedWorld dep p).accruedOutputs
        (fun r k => (missedAt (τ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) t
    have hpart : ∀ p t, part p t ≤ (unifiedWorld dep p).accruedCost
        (τ.plays (unifiedWorld dep p) lookahead) c t := fun _ _ => by
      unfold part World.accruedCost; exact le_add_right le_add_self
    have hobs_bdd : ∀ n p, obs n p ≤ B := fun n p =>
      noArqObs_le_bound dep hR c hu1 (hT_props n).1 p
    have hobs_path : ∀ᵐ p ∂P_s, ∀ n,
        obs n p ≤ part p (T n) / ENNReal.ofReal (T n) := by
      filter_upwards [hstep, hae_tame] with p hsp ⟨htH, htL, htO⟩ n
      exact noArqObs_le_part dep τ lookahead c hu0 hu1 hho (Nat.cast_nonneg M₀)
        (hT_props n).1 (hT_props n).2.1 p hsp htH htL htO
    have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (P := P_s)
      (world := unifiedWorld dep) (lookahead := lookahead) (c := c) (obs := obs) (part := part)
      hT_tend hB_ne_top hobs_bdd hpart hobs_path
    have hint_ge : ∀ n : ℕ, unifiedMeasure (startGoodSet dep (M₀ : ℝ)) * floor
        ≤ ∫⁻ p, obs n p ∂P_s := fun n => by
      have hspan := noArq_block_span_ge B_c (dep.devBlockSize_pos none) (hT_props n).2.2
      have hmeas_lr : ∀ r : Fin R, Measurable (noArqLowerR dep c u (T n) r) := fun r => by
        unfold noArqLowerR; split_ifs
        · exact ((measurable_noArqBlockCountM dep u (T n) r).const_mul _).div_const _
        · exact measurable_const
      dsimp only [obs, noArqObs, floor]
      rw [lintegral_indicator (measurableSet_startGoodSet dep (M₀ : ℝ)),
        lintegral_const_mul _ (Finset.measurable_sum _ fun r _ => hmeas_lr r),
        lintegral_finsetSum _ fun r _ => hmeas_lr r, mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      unfold noArqLowerR
      split_ifs with hr
      · conv_rhs => arg 2; ext p; rw [div_eq_mul_inv]
        rw [lintegral_mul_const _ ((measurable_noArqBlockCountM dep u (T n) r).const_mul _),
          lintegral_const_mul _ (measurable_noArqBlockCountM dep u (T n) r)]
        have hcnt_int : ∫⁻ p in startGoodSet dep (M₀ : ℝ),
              (noArqBlockCountM dep u (T n) r p : ℝ≥0∞) ∂P_s
            = ((⌊(5 / 8 : ℝ) * L * T n⌋₊ / B_c - (⌊(1 / 8 : ℝ) * L * T n⌋₊ / B_c + 1) : ℕ)
                : ℝ≥0∞)
              * (unifiedMeasure (startGoodSet dep (M₀ : ℝ))
                * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s ∂μ_s) := by
          simp_rw [noArqBlockCountM_eq_sum dep u (T n) r]
          rw [lintegral_finsetSum _ fun b _ =>
              measurable_const.indicator (measurableSet_noArqBlockHitM dep r b)]
          have heach : ∀ b ∈ Finset.Ico (⌊(1 / 8 : ℝ) * L * T n⌋₊ / B_c + 1)
                (⌊(5 / 8 : ℝ) * L * T n⌋₊ / B_c),
              ∫⁻ p in startGoodSet dep (M₀ : ℝ),
                (noArqBlockHitM dep r b).indicator (fun _ => (1 : ℝ≥0∞)) p ∂P_s
              = unifiedMeasure (startGoodSet dep (M₀ : ℝ))
                * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s ∂μ_s := fun b _ => by
            rw [lintegral_indicator_const (measurableSet_noArqBlockHitM dep r b), one_mul,
              Measure.restrict_apply (measurableSet_noArqBlockHitM dep r b), Set.inter_comm]
            exact hfact (M₀ : ℝ) r b
          rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [hcnt_int]
        set B_lo := ⌊(1 / 8 : ℝ) * L * T n⌋₊ / B_c + 1
        set B_hi := ⌊(5 / 8 : ℝ) * L * T n⌋₊ / B_c
        have hratio : ENNReal.ofReal ((1 / 64 : ℝ) * L)
            ≤ ENNReal.ofReal ((B_c : ℝ) / 16) * ((B_hi - B_lo : ℕ) : ℝ≥0∞)
              * (ENNReal.ofReal (T n))⁻¹ := by
          rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
            (Or.inl (ENNReal.ofReal_pos.mpr (hT_props n).1).ne') (Or.inl ENNReal.ofReal_ne_top),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith [hspan.2])
        rw [show (1 / 64 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate
          = (1 / 64 : ℝ) * L by dsimp only [L]; ring]
        calc unifiedMeasure (startGoodSet dep (M₀ : ℝ))
              * ((c.missed : ℝ≥0∞) * ENNReal.ofReal ((1 / 64 : ℝ) * L)
                * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s ∂μ_s)
            = unifiedMeasure (startGoodSet dep (M₀ : ℝ)) * (c.missed : ℝ≥0∞)
                * (∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s ∂μ_s)
                * ENNReal.ofReal ((1 / 64 : ℝ) * L) := by ring
          _ ≤ unifiedMeasure (startGoodSet dep (M₀ : ℝ)) * (c.missed : ℝ≥0∞)
                * (∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s ∂μ_s)
                * (ENNReal.ofReal ((B_c : ℝ) / 16) * ((B_hi - B_lo : ℕ) : ℝ≥0∞)
                  * (ENNReal.ofReal (T n))⁻¹) := mul_le_mul_right hratio _
          _ = (c.missed : ℝ≥0∞) * ENNReal.ofReal ((B_c : ℝ) / 16)
                * (((B_hi - B_lo : ℕ) : ℝ≥0∞)
                  * (unifiedMeasure (startGoodSet dep (M₀ : ℝ))
                    * ∫⁻ θ_s, condNoArqOutageProb dep.sender (dep.host r) θ_s ∂μ_s))
                * (ENNReal.ofReal (T n))⁻¹ := by ring
      · simp
    exact (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hint_ge)).trans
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
  have hlim := ENNReal.Tendsto.mul_const hstart_lim (b := floor) (Or.inr hfloor_ne_top)
  rw [one_mul] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hM0_bound)

end MainNoArqBound

end Unisono.Solutions.Adaptive.Unified
