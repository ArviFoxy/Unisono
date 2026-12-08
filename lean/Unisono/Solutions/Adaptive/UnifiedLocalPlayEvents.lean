/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTailBound
public import Unisono.Solutions.Adaptive.UnifiedLocalPlayProb

/-!
# Local-Speaker Playout Good-Event Probability Bounds

Part 3 of the unconditional closed-loop local-speaker playout and `< 1 / 16` mute-rate proof on
`UnifiedWorld`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}


section EventBoundsPart1

open Unisono.Spec.GenerativeWorld (Cells pausedPath pausedPath_rightContinuous Tame backlog
  handledAt handledAt_mono le_handledAt valueAfter valueAfter_eq)
open Unisono.Spec.StreamingWorld (fifoMax backlog_nonneg)

private theorem dMin_le_spk_step {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (p : UnifiedSpace H R) {b₁ b₂ : ℕ}
    (h12 : b₁ ≤ b₂) :
    ((b₂ - b₁ : ℕ) : ℝ) * zToR dMinZ
      ≤ PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b₂
        - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b₁ := by
  set Bs := dep.devBlockSize (some (dep.device r))
  have hle : ((b₁ * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r
      ≤ ((b₂ * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r := by
    have hmul : ((b₁ * Bs : ℕ) : ℝ) ≤ ((b₂ * Bs : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right Bs h12
    linarith [div_le_div_of_nonneg_right hmul dep.rate_pos.le]
  have hsub := (devTimeOf_sub_le_ge (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r)) hle).1
  have hdiff : (((b₂ * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
      - (((b₁ * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
      = ((b₂ - b₁ : ℕ) : ℝ) * ((Bs : ℝ) / dep.rate) := by
    rw [Nat.cast_sub h12]; push_cast; ring
  have hdMin : zToR dMinZ ≤ Real.exp (-maxClockLogRate) * ((Bs : ℝ) / dep.rate) := by
    have hlo : zToR dLoZ ≤ (Bs : ℝ) / dep.rate := by
      rw [show zToR dLoZ = 33 / 10000 by unfold zToR dLoZ zScale; norm_num]; exact hC.houtDur_lo r
    exact (zMulLo_le emkZ dLoZ).trans (mul_le_mul exp_emk_bounds.1 hlo
      (by unfold zToR dLoZ zScale; norm_num) (Real.exp_pos _).le)
  rw [hdiff] at hsub
  have hm := mul_le_mul_of_nonneg_left hdMin (Nat.cast_nonneg (b₂ - b₁))
  exact (by linarith : ((b₂ - b₁ : ℕ) : ℝ) * zToR dMinZ ≤ _).trans hsub

private theorem isClockStart_eq_clock [DecidableEq H] (dep : Deployment H R)
    (x : HyperSub H R isClockStartH true × DynSub H R isClockStartD true)
    (y₁ y₂ : HyperSub H R isClockStartH false × DynSub H R isClockStartD false) :
    let p₁ := mergeUnified isClockStartH isClockStartD (x, y₁)
    let p₂ := mergeUnified isClockStartH isClockStartD (x, y₂)
    (∀ h t, PathSample.hostLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) h t
        = PathSample.hostLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) h t)
      ∧ (∀ dx t, PathSample.devLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dep dx t
          = PathSample.devLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dep dx t)
      ∧ (∀ d, PathSample.devStartTime (extractDyn p₁.2) d
          = PathSample.devStartTime (extractDyn p₂.2) d)
      ∧ (∀ n, PathSample.captureAt (extractHyper p₁.1) (extractDyn p₁.2) dep n
          = PathSample.captureAt (extractHyper p₂.1) (extractDyn p₂.2) dep n)
      ∧ (∀ r k, PathSample.outAt (extractHyper p₁.1) (extractDyn p₁.2) dep r k
          = PathSample.outAt (extractHyper p₂.1) (extractDyn p₂.2) dep r k)
      ∧ (∀ r b, PathSample.requestAt (extractHyper p₁.1) (extractDyn p₁.2) dep r b
          = PathSample.requestAt (extractHyper p₂.1) (extractDyn p₂.2) dep r b)
      ∧ (∀ r b, capIdx0 dep r p₁ b = capIdx0 dep r p₂ b)
      ∧ (∀ r, mStart dep r p₁ = mStart dep r p₂) := by
  intro p₁ p₂
  have hH : ∀ c : HyperCoord H R, isClockStartH c = true → p₁.1 c = p₂.1 c := fun c hc => by
    simp [p₁, p₂, mergeUnified, mergePi, hc]
  have hD : ∀ c : DynCoord H R, isClockStartD c = true → p₁.2 c = p₂.2 c := fun c hc => by
    simp [p₁, p₂, mergeUnified, mergePi, hc]
  have hraw : ∀ h t, PathSample.rawHostLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) h t
      = PathSample.rawHostLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) h t := fun h t => by
    unfold PathSample.rawHostLogRateAt PathSample.hostSkewScale PathSample.hostWanderAmp
      PathSample.hostWanderTime
    simp only [extractHyper, extractDyn, extractHyperCoord, extractDynCoord, id_eq]
    exact congrArg₂ (· + ·) (by rw [hH (.hostSkewScaleG h) rfl, hD (.hostLogRateG h) rfl])
      (Finset.sum_congr rfl fun k _ => by
        rw [hH (.hostWanderAmpG h k) rfl, hH (.hostWanderTimeG h k) rfl,
          hD (.hostWanderGP h k) rfl])
  have hown : ∀ dx t, PathSample.ownDevLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dx t
      = PathSample.ownDevLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dx t := fun dx t => by
    unfold PathSample.ownDevLogRateAt PathSample.devSkewScale PathSample.devWanderAmp
      PathSample.devWanderTime
    simp only [extractHyper, extractDyn, extractHyperCoord, extractDynCoord, id_eq]
    exact congrArg₂ (· + ·) (by rw [hH (.devSkewScaleG dx) rfl, hD (.devLogRateG dx) rfl])
      (Finset.sum_congr rfl fun k _ => by
        rw [hH (.devWanderAmpG dx k) rfl, hH (.devWanderTimeG dx k) rfl,
          hD (.devWanderGP dx k) rfl])
  have hhlr : ∀ h t, PathSample.hostLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) h t
      = PathSample.hostLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) h t := fun h t => by
    unfold PathSample.hostLogRateAt; rw [hraw]
  have hdlr : ∀ dx t, PathSample.devLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dep dx t
      = PathSample.devLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dep dx t := fun dx t => by
    unfold PathSample.devLogRateAt
    have hc : extractHyper p₁.1 (.devHostCouplingG dx)
        = extractHyper p₂.1 (.devHostCouplingG dx) := by
      simp only [extractHyper, extractHyperCoord, id_eq]; exact hH _ rfl
    rw [hc, hraw, hown]
  have hst : ∀ d, PathSample.devStartTime (extractDyn p₁.2) d
      = PathSample.devStartTime (extractDyn p₂.2) d := fun d => by
    unfold PathSample.devStartTime; simp only [extractDyn, extractDynCoord, id_eq]
    rw [hD (.devStartG d) rfl]
  have hdt : ∀ dx t0 a, PathSample.devTimeOf (extractHyper p₁.1) (extractDyn p₁.2) dep dx t0 a
      = PathSample.devTimeOf (extractHyper p₂.1) (extractDyn p₂.2) dep dx t0 a := fun dx t0 a => by
    unfold PathSample.devTimeOf
    rw [show PathSample.devLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dep dx
      = PathSample.devLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dep dx from funext (hdlr dx)]
  have hcap : ∀ n, PathSample.captureAt (extractHyper p₁.1) (extractDyn p₁.2) dep n
      = PathSample.captureAt (extractHyper p₂.1) (extractDyn p₂.2) dep n := fun n => hdt none 0 _
  have hout : ∀ r k, PathSample.outAt (extractHyper p₁.1) (extractDyn p₁.2) dep r k
      = PathSample.outAt (extractHyper p₂.1) (extractDyn p₂.2) dep r k := fun r k => by
    unfold PathSample.outAt; rw [hst, hdt]
  have hreq : ∀ r b, PathSample.requestAt (extractHyper p₁.1) (extractDyn p₁.2) dep r b
      = PathSample.requestAt (extractHyper p₂.1) (extractDyn p₂.2) dep r b := fun r b => by
    unfold PathSample.requestAt; rw [hst, hdt]
  have hc0 : ∀ r b, capIdx0 dep r p₁ b = capIdx0 dep r p₂ b := fun r b => by
    unfold capIdx0
    exact congrArg (· - 1) (Nat.find_congr' (by intro c; rw [hreq, hcap]))
  have hmS : ∀ r, mStart dep r p₁ = mStart dep r p₂ := fun r => by
    unfold mStart; rw [hst]
  exact ⟨hhlr, hdlr, hst, hcap, hout, hreq, hc0, hmS⟩

private theorem isClockStart_indep_dist [DecidableEq H] (dep : Deployment H R)
    (x₁ x₂ : HyperSub H R isClockStartH true × DynSub H R isClockStartD true)
    (y : HyperSub H R isClockStartH false × DynSub H R isClockStartD false) :
    let p₁ := mergeUnified isClockStartH isClockStartD (x₁, y)
    let p₂ := mergeUnified isClockStartH isClockStartD (x₂, y)
    (∀ h u, lp_hostPausedRawM (extractPaths p₁) h u = lp_hostPausedRawM (extractPaths p₂) h u)
      ∧ (∀ dx b t, PathSample.devCbJitter (extractHyper p₁.1) (extractDyn p₁.2) dep dx b t
          = PathSample.devCbJitter (extractHyper p₂.1) (extractDyn p₂.2) dep dx b t)
      ∧ (∀ h t, PathSample.hostRegime (extractHyper p₁.1) h t
          = PathSample.hostRegime (extractHyper p₂.1) h t)
      ∧ (∀ h, PathSample.xiOs (extractHyper p₁.1) h = PathSample.xiOs (extractHyper p₂.1) h)
      ∧ (∀ dx i m, extractHyper p₁.1 (.devRegimeParam dx i m)
          = extractHyper p₂.1 (.devRegimeParam dx i m))
      ∧ (∀ dx, extractHyper p₁.1 (.devQuantStepG dx) = extractHyper p₂.1 (.devQuantStepG dx))
      ∧ (∀ t, PathSample.targetLatencyAt (extractHyper p₁.1) t
          = PathSample.targetLatencyAt (extractHyper p₂.1) t) := by
  intro p₁ p₂
  have hH : ∀ c : HyperCoord H R, isClockStartH c = false → p₁.1 c = p₂.1 c := fun c hc => by
    simp [p₁, p₂, mergeUnified, mergePi, hc]
  have hD : ∀ c : DynCoord H R, isClockStartD c = false → p₁.2 c = p₂.2 c := fun c hc => by
    simp [p₁, p₂, mergeUnified, mergePi, hc]
  have hreg : ∀ h t, PathSample.hostRegime (extractHyper p₁.1) h t
      = PathSample.hostRegime (extractHyper p₂.1) h t := fun h t => by
    unfold PathSample.hostRegime PathSample.hostSwRate
    simp only [extractHyper, extractHyperCoord, id_eq]
    rw [hH (.swHostCells h) rfl, hH (.swHostRateG h) rfl]
  have hxi : ∀ h, PathSample.xiOs (extractHyper p₁.1) h = PathSample.xiOs (extractHyper p₂.1) h :=
      fun h => by
    unfold PathSample.xiOs; simp only [extractHyper, extractHyperCoord, id_eq]; exact hH _ rfl
  have hdp : ∀ dx i m, extractHyper p₁.1 (.devRegimeParam dx i m)
      = extractHyper p₂.1 (.devRegimeParam dx i m) := fun dx i m => by
    simp only [extractHyper, extractHyperCoord, id_eq]; exact hH _ rfl
  have hqs : ∀ dx, extractHyper p₁.1 (.devQuantStepG dx) = extractHyper p₂.1 (.devQuantStepG dx) :=
      fun dx => by
    simp only [extractHyper, extractHyperCoord, id_eq]; exact hH _ rfl
  have hhp : ∀ h u, lp_hostPausedRawM (extractPaths p₁) h u
      = lp_hostPausedRawM (extractPaths p₂) h u :=
      fun h u => by
    rw [hostPausedRawM_extract, hostPausedRawM_extract]
    unfold hostPausedRaw switchedCoxRaw
    have hsw : extractHyper p₁.1 (.swHostCells h) = extractHyper p₂.1 (.swHostCells h) := by
      simp only [extractHyper, extractHyperCoord]; rw [hH (.swHostCells h) rfl]
    have hsr : PathSample.hostSwRate (extractHyper p₁.1) h
        = PathSample.hostSwRate (extractHyper p₂.1) h := by
      unfold PathSample.hostSwRate; simp only [extractHyper, extractHyperCoord, id_eq]
      exact congrArg _ (hH (.swHostRateG h) rfl)
    have hpm1 : ∀ k, PathSample.hostPauseMean₁ (extractHyper p₁.1) h k
        = PathSample.hostPauseMean₁ (extractHyper p₂.1) h k := fun k => by
      unfold PathSample.hostPauseMean₁ PathSample.xiOs
      simp only [extractHyper, extractHyperCoord, id_eq]
      rw [hH (.xiHostOs h) rfl, hH (.hostRegimeParam h 4 k) rfl]
    have hpm2 : ∀ k, PathSample.hostPauseMean₂ (extractHyper p₁.1) h k
        = PathSample.hostPauseMean₂ (extractHyper p₂.1) h k := fun k => by
      unfold PathSample.hostPauseMean₂ PathSample.xiOs
      simp only [extractHyper, extractHyperCoord, id_eq]
      rw [hH (.xiHostOs h) rfl, hH (.hostRegimeParam h 5 k) rfl]
    have hpw : ∀ k, PathSample.hostPauseWeight (extractHyper p₁.1) h k
        = PathSample.hostPauseWeight (extractHyper p₂.1) h k := fun k => by
      unfold PathSample.hostPauseWeight; simp only [extractHyper, extractHyperCoord, id_eq]
      rw [hH (.hostRegimeParam h 6 k) rfl]
    have hbl : ∀ k v, PathSample.hostBlockLoad (extractHyper p₁.1) h k v 0
        = PathSample.hostBlockLoad (extractHyper p₂.1) h k v 0 := fun k v => by
      unfold PathSample.hostBlockLoad PathSample.hostGP PathSample.xiOs PathSample.xiNet
      simp only [extractHyper, extractHyperCoord, id_eq]
      rw [hH (.xiHostOs h) rfl, hH .xiGlobalNet rfl, hH (.xiHostNet h) rfl,
        hH (.hostModGP h 0) rfl, hH (.hostModTimeG h 0) rfl,
        hH (.hostModGP h 1) rfl, hH (.hostModTimeG h 1) rfl,
        hH (.hostRegimeParam h 0 k) rfl, hH (.hostRegimeParam h 1 k) rfl,
        hH (.hostRegimeParam h 2 k) rfl, hH (.hostRegimeParam h 3 k) rfl]
    have hc : ∀ ph k, extractDyn p₁.2 (.hostPauseCells h ph k)
        = extractDyn p₂.2 (.hostPauseCells h ph k) := fun ph k => by
      simp only [extractDyn, extractDynCoord]; rw [hD (.hostPauseCells h ph k) rfl]
    simp only [hsw, hsr, hpm1, hpm2, hpw, hbl, hc]
  have hcb : ∀ dx b t, PathSample.devCbJitter (extractHyper p₁.1) (extractDyn p₁.2) dep dx b t
      = PathSample.devCbJitter (extractHyper p₂.1) (extractDyn p₂.2) dep dx b t := fun dx b t => by
    unfold PathSample.devCbJitter PathSample.devGP; dsimp only
    rw [hreg, hxi, hdp, hdp]
    simp only [extractHyper, extractDyn, extractHyperCoord, extractDynCoord, id_eq]
    rw [hH (.devModGP dx 0) rfl, hH (.devModTimeG dx 0) rfl, hD (.devCbExp dx b) rfl]
  have htgt : ∀ t, PathSample.targetLatencyAt (extractHyper p₁.1) t
      = PathSample.targetLatencyAt (extractHyper p₂.1) t := fun t => by
    unfold PathSample.targetLatencyAt PathSample.targetRegime PathSample.targetSwRate
      PathSample.targetGP
    dsimp only; simp only [extractHyper, extractHyperCoord, id_eq]
    rw [hH .swTargetCells rfl, hH .swTargetRateG rfl, hH .targetModTimeG rfl, hH .targetModGP rfl]
    set m := regimeIdx (pausedPath (p₂.1 .swTargetCells))
      (PathSample.logNorm (Real.log (1 / 600)) 1 (p₂.1 .swTargetRateG)) t
    rw [hH (.targetRegimeParam 0 m) rfl, hH (.targetRegimeParam 1 m) rfl]
  exact ⟨hhp, hcb, hreg, hxi, hdp, hqs, htgt⟩

def wbPosM (h : H) (p : UnifiedSpace H R) (t : Time) : Prop :=
  ∃ M₀ : ℕ, 0 < wbE (fun u => valueAfter (lp_hostPausedRawM (extractPaths p) h) u) M₀ t

private theorem measurableSet_wbPosM [DecidableEq H] (h : H) {T : UnifiedSpace H R → Time}
    (hT : Measurable T) :
    MeasurableSet {p : UnifiedSpace H R | wbPosM h p (T p)} := by
  have hm_hp : @Measurable (UnifiedSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun p => lp_hostPausedRawM (extractPaths p) h) :=
    measurable_pi_iff.mpr fun u => (lp_measurable_hostPausedRawM h u).comp measurable_extract
  have hset : {p : UnifiedSpace H R | wbPosM h p (T p)}
      = ⋃ M₀ : ℕ, {p | 0
          < wbE (fun u => valueAfter (lp_hostPausedRawM (extractPaths p) h) u) M₀ (T p)} := by
    ext p; simp [wbPosM]
  rw [hset]; refine MeasurableSet.iUnion fun M₀ => measurableSet_lt measurable_const ?_
  unfold wbE; refine Measurable.iSup fun q : ℚ => ?_
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (M₀ : ℝ)
  · simp only [hq, and_self, ↓reduceIte]
    exact ENNReal.measurable_ofReal.comp
      (((lp_measurable_valueAfter_of hm_hp hT).sub
        (lp_measurable_valueAfter_of hm_hp (hT.sub measurable_const))).sub measurable_const)
  · simp only [hq, ↓reduceIte]; exact measurable_const

private theorem wbPosM_ae_iff [DecidableEq H] (h : H) :
    ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure, ∀ t : Time,
      (0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) t)
        ↔ wbPosM h p t := by
  filter_upwards [hostPaused_ae_eq_raw h] with p hraw t
  have hm : Monotone (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) := by
    unfold PathSample.hostPaused; exact switchedCox_monotone ..
  have ht : Tame (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) := by
    unfold PathSample.hostPaused; exact switchedCox_tame ..
  have hfn : (fun u => valueAfter (lp_hostPausedRawM (extractPaths p) h) u)
      = PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h := funext fun u => by
    rw [hraw, show lp_hostPausedRawM (extractPaths p) h
      = hostPausedRaw (extractHyper p.1) (extractDyn p.2) h from
      funext fun v => hostPausedRawM_extract p h v,
        valueAfter_eq (lp_hostPausedRaw_rightContinuous p h u)]
  rw [wbPosM, hfn, wbE_pos_iff_backlog_pos hm ht t]

private theorem measurable_devCbJitter_comp (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ)
    {T : UnifiedSpace H R → Time} (hT : Measurable T) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (T p) := by
  set h := PathSample.devHost dep x
  have hm_tanh : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hsw_cells : Measurable fun θ : HyperSpace H R => (θ (.swHostCells h) : Cells) :=
    measurable_pi_apply (HyperCoord.swHostCells h)
  have hsw_rate : Measurable fun θ : HyperSpace H R => (θ (.swHostRateG h) : ℝ) :=
    measurable_pi_apply (HyperCoord.swHostRateG h)
  have hm_reg : Measurable fun p : UnifiedSpace H R =>
      PathSample.hostRegime (extractHyper p.1) h (T p) := by
    have heq : (fun p : UnifiedSpace H R => PathSample.hostRegime (extractHyper p.1) h (T p))
        = fun p => regimeIdx (pausedPath (p.1 (.swHostCells h)))
            (PathSample.logNorm (Real.log (1 / 300)) 1 (p.1 (.swHostRateG h))) (T p) :=
      funext fun p => by
        simp only [PathSample.hostRegime, PathSample.hostSwRate, extractHyper, extractHyperCoord,
          id_eq]
    rw [heq]
    exact (measurable_regimeIdx_uncurry
      (sw := fun θ : HyperSpace H R => pausedPath (θ (.swHostCells h)))
      (lamSw := fun θ => PathSample.logNorm (Real.log (1 / 300)) 1 (θ (.swHostRateG h)))
      (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp hsw_cells)
      (fun _ u => pausedPath_rightContinuous _ u)
      ((lp_measurable_logNorm _ _).comp hsw_rate)).comp (measurable_fst.prodMk hT)
  have hmod_gp : Measurable fun p : UnifiedSpace H R => (p.1 (.devModGP x 0) : ℝ≥0 → ℝ) :=
    (measurable_pi_apply (HyperCoord.devModGP x 0)).comp measurable_fst
  have hmod_tm : Measurable fun p : UnifiedSpace H R => (p.1 (.devModTimeG x 0) : ℝ) :=
    (measurable_pi_apply (HyperCoord.devModTimeG x 0)).comp measurable_fst
  have hm_gp : Measurable fun p : UnifiedSpace H R =>
      PathSample.devGP (extractHyper p.1) x 0 (T p) := by
    have heq : (fun p : UnifiedSpace H R => PathSample.devGP (extractHyper p.1) x 0 (T p))
        = (fun q : (ℝ≥0 → ℝ) × ℝ => stationaryPath 1 1 q.1 q.2) ∘
          fun p : UnifiedSpace H R => (p.1 (.devModGP x 0),
            T p / PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.devModTimeG x 0))) :=
      funext fun p => by simp only [Function.comp_def, PathSample.devGP, extractHyper,
        extractHyperCoord, id_eq]
    rw [heq]
    exact (measurable_stationaryPath_uncurry 1 1).comp
      (hmod_gp.prodMk (hT.div ((lp_measurable_logNorm _ _).comp hmod_tm)))
  have hxi_m : Measurable fun p : UnifiedSpace H R => (p.1 (.xiHostOs h) : ℝ) :=
    (measurable_pi_apply (HyperCoord.xiHostOs h)).comp measurable_fst
  have hm_exp : Measurable fun p : UnifiedSpace H R => max 0 (p.2 (.devCbExp x b) : ℝ) :=
    measurable_const.max ((measurable_pi_apply (DynCoord.devCbExp x b)).comp measurable_snd)
  have hm_m : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
      PathSample.logNorm (Real.log (1 / 10000) + (1 / 2) * (p.1 (.xiHostOs h) : ℝ)) (2 / 5)
          (p.1 (.devRegimeParam x 0 m))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (p.1 (.devRegimeParam x 1 m) : ℝ))
            * Real.tanh (PathSample.devGP (extractHyper p.1) x 0 (T p)))
        * max 0 (p.2 (.devCbExp x b) : ℝ) := fun m => by
    have hp0 : Measurable fun p : UnifiedSpace H R => (p.1 (.devRegimeParam x 0 m) : ℝ) :=
      (measurable_pi_apply (HyperCoord.devRegimeParam x 0 m)).comp measurable_fst
    have hp1 : Measurable fun p : UnifiedSpace H R => (p.1 (.devRegimeParam x 1 m) : ℝ) :=
      (measurable_pi_apply (HyperCoord.devRegimeParam x 1 m)).comp measurable_fst
    exact ((Real.continuous_exp.measurable.comp
        ((measurable_const.add (measurable_const.mul hxi_m)).add (measurable_const.mul hp0))).mul
      (Real.continuous_exp.measurable.comp
        ((continuous_sigmoid.measurable.comp (measurable_const.add (measurable_const.mul hp1))).mul
          (hm_tanh.comp hm_gp)))).mul hm_exp
  have hxi : ∀ θ : HyperSpace H R, PathSample.xiOs (extractHyper θ) h = θ (.xiHostOs h) :=
    fun _ => rfl
  have h0 : ∀ (θ : HyperSpace H R) (m : ℤ),
      extractHyper θ (.devRegimeParam x 0 m) = θ (.devRegimeParam x 0 m) := fun _ _ => rfl
  have h1 : ∀ (θ : HyperSpace H R) (m : ℤ),
      extractHyper θ (.devRegimeParam x 1 m) = θ (.devRegimeParam x 1 m) := fun _ _ => rfl
  have he : ∀ ω : DynSpace H R, extractDyn ω (.devCbExp x b) = ω (.devCbExp x b) := fun _ => rfl
  have hcomp : (fun p : UnifiedSpace H R =>
        PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep x b (T p))
      = (fun q : ℤ × UnifiedSpace H R =>
          PathSample.logNorm (Real.log (1 / 10000) + (1 / 2) * (q.2.1 (.xiHostOs h) : ℝ)) (2 / 5)
              (q.2.1 (.devRegimeParam x 0 q.1))
            * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (q.2.1 (.devRegimeParam x 1 q.1) : ℝ))
                * Real.tanh (PathSample.devGP (extractHyper q.2.1) x 0 (T q.2)))
            * max 0 (q.2.2 (.devCbExp x b) : ℝ))
        ∘ fun p => (PathSample.hostRegime (extractHyper p.1) h (T p), p) := by
    funext p; dsimp only [Function.comp_def]; unfold PathSample.devCbJitter; dsimp only
    rw [show PathSample.devHost dep x = h from rfl, hxi, h0, h1, he]
  rw [hcomp]
  exact (measurable_from_prod_countable_right hm_m).comp (hm_reg.prodMk measurable_id)

private theorem measurable_fifoMax_fn {f : ℕ → UnifiedSpace H R → ℝ}
    (hf : ∀ i, Measurable (f i)) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => fifoMax (fun i => f i p) b := by
  have hstep : ∀ (g : ℕ → ℝ) (n : ℕ), fifoMax g (n + 1) = max (fifoMax g n) (g (n + 1)) :=
    fun g n =>
    le_antisymm (fifoMax_le_iff.mpr fun i hi => by
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact le_max_right _ _
        · exact le_trans (fifoMax_le_iff.mp le_rfl i (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _))
      (max_le (fifoMax_le_iff.mpr fun i hi => fifoMax_le_iff.mp le_rfl i (Nat.le_succ_of_le hi))
        (fifoMax_le_iff.mp le_rfl (n + 1) le_rfl))
  induction b with
  | zero =>
      have h0 : (fun p => fifoMax (fun i => f i p) 0) = f 0 := funext fun p => by simp [fifoMax]
      rw [h0]; exact hf 0
  | succ b ih =>
      have hs : (fun p => fifoMax (fun i => f i p) (b + 1))
          = fun p => max (fifoMax (fun i => f i p) b) (f (b + 1) p) := funext fun p => hstep _ b
      rw [hs]; exact ih.max (hf (b + 1))

private theorem measurable_speakerPrePause (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b :=
  measurable_fifoMax_fn (fun i => (measurable_requestAt dep r i).add
    (measurable_devCbJitter_comp dep (some (dep.device r)) i (measurable_requestAt dep r i))) b

private theorem measurable_capturePrePause (dep : Deployment H R) (c : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep c :=
  measurable_fifoMax_fn (fun i => (measurable_captureAt dep ((i + 1) * dep.devBlockSize none
    - 1)).add
    (measurable_devCbJitter_comp dep none i
      (measurable_captureAt dep ((i + 1) * dep.devBlockSize none - 1)))) c

private theorem measurable_spkFifo (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => spkFifo dep r p b :=
  (measurable_speakerPrePause dep r b).sub (measurable_requestAt dep r b)

private theorem measurable_capFifo (dep : Deployment H R) (c : ℕ) :
    Measurable fun p : UnifiedSpace H R => capFifo dep p c :=
  (measurable_capturePrePause dep c).sub
    (measurable_captureAt dep ((c + 1) * dep.devBlockSize none - 1))

private theorem measurable_capIdx0 [DecidableEq H] (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => capIdx0 dep r p b := by
  have hle_meas : ∀ k : ℕ, MeasurableSet {p : UnifiedSpace H R | capIdx0 dep r p b ≤ k} :=
      fun k => by
    have heq : {p : UnifiedSpace H R | capIdx0 dep r p b ≤ k}
        = {p | PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b - zToR dCapZ
            ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                ((k + 2) * dep.devBlockSize none - 1)} := by
      ext p; simp only [Set.mem_ofPred_eq, capIdx0]
      constructor
      · intro hle
        have hfind : Nat.find (exists_cap_ge dep p
            (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b - zToR dCapZ)) ≤ k
              + 1 := by omega
        have hsp := Nat.find_spec (exists_cap_ge dep p
          (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b - zToR dCapZ))
        exact hsp.trans ((PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
          (extractRegular p.1 p.2) dep).monotone
          (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1))
      · intro hge
        have hfind : Nat.find (exists_cap_ge dep p
            (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b - zToR dCapZ)) ≤ k
              + 1 :=
          Nat.find_min' _ hge
        omega
    rw [heq]
    exact measurableSet_le ((measurable_requestAt dep r b).sub measurable_const)
      (measurable_captureAt dep ((k + 2) * dep.devBlockSize none - 1))
  intro s _
  rw [show (fun p : UnifiedSpace H R => capIdx0 dep r p b) ⁻¹' s
    = ⋃ n ∈ s, (fun p : UnifiedSpace H R => capIdx0 dep r p b) ⁻¹' {n} by ext p; simp]
  refine MeasurableSet.biUnion s.to_countable fun n _ => ?_
  cases n with
  | zero =>
      have heq : (fun p : UnifiedSpace H R => capIdx0 dep r p b) ⁻¹' {0}
          = {p | capIdx0 dep r p b ≤ 0} := by ext p; simp
      rw [heq]; exact hle_meas 0
  | succ k =>
      have heq : (fun p : UnifiedSpace H R => capIdx0 dep r p b) ⁻¹' {k + 1}
          = {p | capIdx0 dep r p b ≤ k + 1} \ {p | capIdx0 dep r p b ≤ k} := by
        ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
          Set.mem_ofPred_eq]; omega
      rw [heq]; exact (hle_meas (k + 1)).diff (hle_meas k)

private theorem measurable_mStart [DecidableEq H] (dep : Deployment H R) (r : Fin R) :
    Measurable fun p : UnifiedSpace H R => mStart dep r p := by
  have hm_ceil : Measurable (Nat.ceil : ℝ → ℕ) := by
    intro s _
    rw [show (Nat.ceil : ℝ → ℕ) ⁻¹' s = ⋃ n ∈ s, (Nat.ceil : ℝ → ℕ) ⁻¹' {n} by ext x; simp]
    refine MeasurableSet.biUnion s.to_countable fun n _ => ?_
    have hle : ∀ k : ℕ, MeasurableSet {x : ℝ | Nat.ceil x ≤ k} := fun k => by
      have : {x : ℝ | Nat.ceil x ≤ k} = Set.Iic (k : ℝ) := by ext x; exact Nat.ceil_le
      rw [this]; exact measurableSet_Iic
    cases n with
    | zero =>
        rw [show (Nat.ceil : ℝ → ℕ) ⁻¹' {0} = {x : ℝ | Nat.ceil x ≤ 0} by ext x; simp]
        exact hle 0
    | succ k =>
        rw [show (Nat.ceil : ℝ → ℕ) ⁻¹' {k + 1}
            = {x : ℝ | Nat.ceil x ≤ k + 1} \ {x : ℝ | Nat.ceil x ≤ k} by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
            Set.mem_ofPred_eq]; omega]
        exact (hle (k + 1)).diff (hle k)
  refine measurable_const.add (hm_ceil.comp ?_)
  have hds : Measurable fun p : UnifiedSpace H R =>
      PathSample.devStartTime (extractDyn p.2) (dep.device r) := by
    have heq : (fun p : UnifiedSpace H R => PathSample.devStartTime (extractDyn p.2) (dep.device r))
        = fun p => 10 * (p.2 (.devStartG (dep.device r)) : ℝ) := funext fun p => by
      simp only [PathSample.devStartTime, extractDyn, extractDynCoord, id_eq]
    rw [heq]
    exact measurable_const.mul
      ((measurable_pi_apply (DynCoord.devStartG (dep.device r))).comp measurable_snd)
  exact measurable_const.mul (measurable_const.max hds.neg)

private theorem measurable_nat_comp {α : Type*} [MeasurableSpace α] {f : ℕ → UnifiedSpace H R → α}
    (hf : ∀ c, Measurable (f c)) {k : UnifiedSpace H R → ℕ} (hk : Measurable k) :
    Measurable fun p : UnifiedSpace H R => f (k p) p := by
  have hcomp : (fun p : UnifiedSpace H R => f (k p) p)
    = (fun q : ℕ × UnifiedSpace H R => f q.1 q.2) ∘
      fun p => (k p, p) := rfl
  rw [hcomp]; exact (measurable_from_prod_countable_right hf).comp (hk.prodMk measurable_id)

theorem prob_not_ClkOk_le {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) :
    unifiedMeasure {p : UnifiedSpace H R | ¬ ClkOk dep r p} ≤ ENNReal.ofReal (zToR pClkZ) :=
  prob_not_clkOk_raw_le hC.hlocal r

private theorem prob_spkFifo_gt_le [DecidableEq H] {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (b : ℕ) {d : ℤ} (hd : 0 < d) :
    unifiedMeasure {p : UnifiedSpace H R | zToR d < spkFifo dep r p b}
      ≤ ENNReal.ofReal (zToR (pFifoZ d)) := by
  refine measure_of_isClockStart_slice
    (measurableSet_lt measurable_const (measurable_spkFifo dep r b))
    (fun p i => PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i)
    (fun x y₁ y₂ => funext fun i => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.1 r i)
    (fun s => ∀ {i j : ℕ}, i ≤ j → ((j - i : ℕ) : ℝ) * zToR dMinZ ≤ s j - s i)
    (fun s => {p | zToR d < fifoMax (fun i => s i + PathSample.devCbJitter (extractHyper p.1)
      (extractDyn p.2) dep (some (dep.device r)) i (s i)) b - s b})
    (fun s _ => measurableSet_lt measurable_const
      ((measurable_fifoMax_fn (fun i => measurable_const.add
        (measurable_devCbJitter_det dep (some (dep.device r)) i (s i))) b).sub measurable_const))
    (fun s _ x₁ x₂ y => by
      simp only [Set.mem_ofPred_eq]
      have hfm : fifoMax (fun i => s i + PathSample.devCbJitter
            (extractHyper (mergeUnified isClockStartH isClockStartD (x₁, y)).1)
            (extractDyn (mergeUnified isClockStartH isClockStartD (x₁,
              y)).2) dep (some (dep.device r)) i (s i)) b
          = fifoMax (fun i => s i + PathSample.devCbJitter
            (extractHyper (mergeUnified isClockStartH isClockStartD (x₂, y)).1)
            (extractDyn (mergeUnified isClockStartH isClockStartD (x₂,
                y)).2) dep (some (dep.device r)) i (s i)) b := by
        unfold fifoMax; exact Finset.sup'_congr _ rfl fun i _ => by
          rw [(isClockStart_indep_dist dep x₁ x₂ y).2.1 (some (dep.device r)) i (s i)]
      rw [hfm])
    (fun p hp => ⟨fun h12 => dMin_le_spk_step hC r p h12, hp⟩)
    (fun s hs => prob_fifo_gt_det dep (some (dep.device r)) s hs b hd)

private theorem prob_spkBl_pos_le [DecidableEq H] {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (b : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R | 0 < spkBl dep r p b} ≤ ENNReal.ofReal (zToR elBlZ) := by
  have hae : ({p : UnifiedSpace H R | 0 < spkBl dep r p b} : Set _)
      =ᵐ[unifiedMeasure]
        {p | wbPosM dep.sender p
        (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b)} :=
    (wbPosM_ae_iff dep.sender).mono fun p hp => hp _
  rw [measure_congr hae]
  refine measure_of_isClockStart_slice
    (measurableSet_wbPosM dep.sender (measurable_speakerPrePause dep r b))
    (fun p i => PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i)
    (fun x y₁ y₂ => funext fun i => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.1 r i)
    (fun s => ∀ {i j : ℕ}, i ≤ j → ((j - i : ℕ) : ℝ) * zToR dMinZ ≤ s j - s i)
    (fun s => {p | wbPosM dep.sender p (fifoMax (fun i => s i
      + PathSample.devCbJitter (extractHyper p.1)
      (extractDyn p.2) dep (some (dep.device r)) i (s i)) b)})
    (fun s _ => measurableSet_wbPosM dep.sender (measurable_fifoMax_fn (fun i =>
      measurable_const.add (measurable_devCbJitter_det dep (some (dep.device r)) i (s i))) b))
    (fun s _ x₁ x₂ y => by
      simp only [Set.mem_ofPred_eq, wbPosM]
      have hfn : lp_hostPausedRawM (extractPaths (mergeUnified isClockStartH isClockStartD (x₁,
        y))) dep.sender
          = lp_hostPausedRawM (extractPaths (mergeUnified isClockStartH isClockStartD (x₂,
            y))) dep.sender :=
        funext fun u => (isClockStart_indep_dist dep x₁ x₂ y).1 dep.sender u
      have hfm : fifoMax (fun i => s i + PathSample.devCbJitter
            (extractHyper (mergeUnified isClockStartH isClockStartD (x₁, y)).1)
            (extractDyn (mergeUnified isClockStartH isClockStartD (x₁,
              y)).2) dep (some (dep.device r)) i (s i)) b
          = fifoMax (fun i => s i + PathSample.devCbJitter
            (extractHyper (mergeUnified isClockStartH isClockStartD (x₂, y)).1)
            (extractDyn (mergeUnified isClockStartH isClockStartD (x₂,
                y)).2) dep (some (dep.device r)) i (s i)) b := by
        unfold fifoMax; exact Finset.sup'_congr _ rfl fun i _ => by
          rw [(isClockStart_indep_dist dep x₁ x₂ y).2.1 (some (dep.device r)) i (s i)]
      rw [hfn, hfm])
    (fun p hp => ⟨fun h12 => dMin_le_spk_step hC r p h12, hp⟩)
    (fun s hs => by
      have hae' : ({p : UnifiedSpace H R | wbPosM dep.sender p (fifoMax (fun i => s i
            + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) i
              (s i)) b)} : Set _)
          =ᵐ[unifiedMeasure] {p | 0
            < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
            (PathSample.devHost dep (some (dep.device r))))
            (fifoMax (fun i => s i + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
              dep (some (dep.device r)) i (s i)) b)} :=
        (wbPosM_ae_iff dep.sender).mono fun p hp => by
          rw [local_host_eq_sender hC (PathSample.devHost dep (some (dep.device r)))]
          exact (hp _).symm
      rw [measure_congr hae']
      exact prob_bl_pos_det dep (some (dep.device r)) s hs b)

private theorem prob_capFifo_gt_of_idx [DecidableEq H] {dep : Deployment H R} {lookahead : ℕ+}
    {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) {idx : UnifiedSpace H R → ℕ}
    (hidx_m : Measurable idx)
    (hidx_cs : ∀ x y₁ y₂, idx (mergeUnified isClockStartH isClockStartD (x, y₁))
      = idx (mergeUnified isClockStartH isClockStartD (x, y₂)))
    {d : ℤ} (hd : 0 < d) :
    unifiedMeasure {p : UnifiedSpace H R | zToR d < capFifo dep p (idx p)}
      ≤ ENNReal.ofReal (zToR (pFifoZ d)) := by
  refine measure_of_isClockStart_slice
    (measurableSet_lt measurable_const (measurable_nat_comp (measurable_capFifo dep) hidx_m))
    (fun p => (fun i => PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
      ((i + 1) * dep.devBlockSize none - 1), idx p))
    (fun x y₁ y₂ => Prod.ext (funext fun i =>
      (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _) (hidx_cs x y₁ y₂))
    (fun q => ∀ {i j : ℕ}, i ≤ j → ((j - i : ℕ) : ℝ) * zToR dMinZ ≤ q.1 j - q.1 i)
    (fun q => {p | zToR d < fifoMax (fun i => q.1 i + PathSample.devCbJitter (extractHyper p.1)
      (extractDyn p.2) dep none i (q.1 i)) q.2 - q.1 q.2})
    (fun q _ => measurableSet_lt measurable_const
      ((measurable_fifoMax_fn (fun i => measurable_const.add
        (measurable_devCbJitter_det dep none i (q.1 i))) q.2).sub measurable_const))
    (fun q _ x₁ x₂ y => by
      simp only [Set.mem_ofPred_eq]
      have hfm : fifoMax (fun i => q.1 i + PathSample.devCbJitter
            (extractHyper (mergeUnified isClockStartH isClockStartD (x₁, y)).1)
            (extractDyn (mergeUnified isClockStartH isClockStartD (x₁,
              y)).2) dep none i (q.1 i)) q.2
          = fifoMax (fun i => q.1 i + PathSample.devCbJitter
            (extractHyper (mergeUnified isClockStartH isClockStartD (x₂, y)).1)
            (extractDyn (mergeUnified isClockStartH isClockStartD (x₂,
                y)).2) dep none i (q.1 i)) q.2 := by
        unfold fifoMax; exact Finset.sup'_congr _ rfl fun i _ => by
          rw [(isClockStart_indep_dist dep x₁ x₂ y).2.1 none i (q.1 i)]
      rw [hfm])
    (fun p hp => ⟨fun h12 => dMin_le_cap_step hC p h12, hp⟩)
    (fun q hq => prob_fifo_gt_det dep none q.1 hq q.2 hd)

private theorem prob_capBl_pos_of_idx [DecidableEq H] {dep : Deployment H R} {lookahead : ℕ+}
    {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) {idx : UnifiedSpace H R → ℕ}
    (hidx_m : Measurable idx)
    (hidx_cs : ∀ x y₁ y₂, idx (mergeUnified isClockStartH isClockStartD (x, y₁))
      = idx (mergeUnified isClockStartH isClockStartD (x, y₂))) :
    unifiedMeasure {p : UnifiedSpace H R | 0 < capBl dep p (idx p)}
      ≤ ENNReal.ofReal (zToR elBlZ) := by
  have hae : ({p : UnifiedSpace H R | 0 < capBl dep p (idx p)} : Set _)
      =ᵐ[unifiedMeasure]
        {p | wbPosM dep.sender p
        (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep (idx p))} :=
    (wbPosM_ae_iff dep.sender).mono fun p hp => hp _
  rw [measure_congr hae]
  refine measure_of_isClockStart_slice
    (measurableSet_wbPosM dep.sender (measurable_nat_comp (measurable_capturePrePause dep) hidx_m))
    (fun p => (fun i => PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
      ((i + 1) * dep.devBlockSize none - 1), idx p))
    (fun x y₁ y₂ => Prod.ext (funext fun i =>
      (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _) (hidx_cs x y₁ y₂))
    (fun q => ∀ {i j : ℕ}, i ≤ j → ((j - i : ℕ) : ℝ) * zToR dMinZ ≤ q.1 j - q.1 i)
    (fun q => {p | wbPosM dep.sender p (fifoMax (fun i => q.1 i
      + PathSample.devCbJitter (extractHyper p.1)
      (extractDyn p.2) dep none i (q.1 i)) q.2)})
    (fun q _ => measurableSet_wbPosM dep.sender (measurable_fifoMax_fn (fun i =>
      measurable_const.add (measurable_devCbJitter_det dep none i (q.1 i))) q.2))
    (fun q _ x₁ x₂ y => by
      simp only [Set.mem_ofPred_eq, wbPosM]
      have hfn : lp_hostPausedRawM (extractPaths (mergeUnified isClockStartH isClockStartD (x₁,
        y))) dep.sender
          = lp_hostPausedRawM (extractPaths (mergeUnified isClockStartH isClockStartD (x₂,
            y))) dep.sender :=
        funext fun u => (isClockStart_indep_dist dep x₁ x₂ y).1 dep.sender u
      have hfm : fifoMax (fun i => q.1 i + PathSample.devCbJitter
            (extractHyper (mergeUnified isClockStartH isClockStartD (x₁, y)).1)
            (extractDyn (mergeUnified isClockStartH isClockStartD (x₁,
              y)).2) dep none i (q.1 i)) q.2
          = fifoMax (fun i => q.1 i + PathSample.devCbJitter
            (extractHyper (mergeUnified isClockStartH isClockStartD (x₂, y)).1)
            (extractDyn (mergeUnified isClockStartH isClockStartD (x₂,
                y)).2) dep none i (q.1 i)) q.2 := by
        unfold fifoMax; exact Finset.sup'_congr _ rfl fun i _ => by
          rw [(isClockStart_indep_dist dep x₁ x₂ y).2.1 none i (q.1 i)]
      rw [hfn, hfm])
    (fun p hp => ⟨fun h12 => dMin_le_cap_step hC p h12, hp⟩)
    (fun q hq => by
      have hae' : ({p : UnifiedSpace H R | wbPosM dep.sender p (fifoMax (fun i => q.1 i
            + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) q.2)}
              : Set _)
          =ᵐ[unifiedMeasure] {p | 0
            < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
            (PathSample.devHost dep none))
            (fifoMax (fun i => q.1 i + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
              dep none i (q.1 i)) q.2)} :=
        (wbPosM_ae_iff dep.sender).mono fun p hp => by
          rw [local_host_eq_sender hC (PathSample.devHost dep none)]; exact (hp _).symm
      rw [measure_congr hae']
      exact prob_bl_pos_det dep none q.1 hq q.2)

theorem prob_not_NoXrun_le [DecidableEq H] {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (b : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R | ¬ NoXrun dep r p b}
      ≤ ENNReal.ofReal (zToR (pFifoZ dCbSpkZ)) + ENNReal.ofReal (zToR elBlZ) := by
  have hsub : {p : UnifiedSpace H R | ¬ NoXrun dep r p b}
      ⊆ {p | zToR dCbSpkZ < spkFifo dep r p b} ∪ {p | 0 < spkBl dep r p b} := fun p hp => by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    exact hp ⟨hnot.1, le_antisymm hnot.2 (backlog_nonneg _ _)⟩
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add (prob_spkFifo_gt_le hC r b (by decide +kernel)) (prob_spkBl_pos_le hC r b))

theorem prob_not_CapFrontier_le [DecidableEq H] {dep : Deployment H R} {lookahead : ℕ+}
    {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (b : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R | ¬ CapFrontier dep r p b}
      ≤ ENNReal.ofReal (zToR (pFifoZ dCapZ)) + ENNReal.ofReal (zToR elBlZ) := by
  have hsub : {p : UnifiedSpace H R | ¬ CapFrontier dep r p b}
      ⊆ {p | zToR dCapZ < capFifo dep p (capIdx0 dep r p b)} ∪ {p | 0
          < capBl dep p (capIdx0 dep r p b)} := fun p hp => by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    exact hp ⟨hnot.1, le_antisymm hnot.2 (backlog_nonneg _ _)⟩
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add
      (prob_capFifo_gt_of_idx hC (measurable_capIdx0 dep r b)
        (fun x y₁ y₂ => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r b) (by decide +kernel))
      (prob_capBl_pos_of_idx hC (measurable_capIdx0 dep r b)
        (fun x y₁ y₂ => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r b)))

theorem prob_not_SpkSwOk_le [DecidableEq H] {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (m : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R | ¬ SpkSwOk dep r p m}
      ≤ ENNReal.ofReal (zToR pSpkSwZ) := by
  have hsub : {p : UnifiedSpace H R | ¬ SpkSwOk dep r p m}
      ⊆ {p | zToR (dMinZ + dCbSpkZ) < spkFifo dep r p (20 * m + 19)}
        ∪ {p | 0 < spkBl dep r p (20 * m + 19)} := fun p hp => by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    exact hp ⟨hnot.1, le_antisymm hnot.2 (backlog_nonneg _ _)⟩
  have h1 := ((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add (prob_spkFifo_gt_le hC r (20 * m + 19) (by decide +kernel))
      (prob_spkBl_pos_le hC r (20 * m + 19)))
  refine h1.trans_eq ?_
  have hn1 : 0 ≤ zToR (pFifoZ (dMinZ + dCbSpkZ)) :=
    div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ pFifoZ (dMinZ
      + dCbSpkZ))) zScale_pos_real.le
  have hn2 : 0 ≤ zToR elBlZ :=
    div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ elBlZ)) zScale_pos_real.le
  rw [← ENNReal.ofReal_add hn1 hn2]
  congr 1; unfold pSpkSwZ zToR; push_cast; ring

private theorem prob_card_ge_le {S : Finset ℕ} {B : ℕ → Set (UnifiedSpace H R)}
    [∀ p, DecidablePred (fun j => p ∈ B j)]
    (hB_m : ∀ j ∈ S, MeasurableSet (B j)) {K : ℕ} (hK : 0 < K) {q : ℝ≥0∞}
    (hq : ∀ j ∈ S, unifiedMeasure (B j) ≤ q) :
    unifiedMeasure {p : UnifiedSpace H R | K ≤ (S.filter fun j => p ∈ B j).card}
      ≤ (S.card : ℝ≥0∞) * q / (K : ℝ≥0∞) := by
  let f : UnifiedSpace H R → ℝ≥0∞ := fun p => ∑ j ∈ S, (B j).indicator 1 p
  have hm_f : Measurable f := Finset.measurable_sum S fun j hj =>
    measurable_const.indicator (hB_m j hj)
  have hf_eq : ∀ p, f p = ((S.filter fun j => p ∈ B j).card : ℝ≥0∞) := fun p => by
    dsimp only [f]
    simp only [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by by_cases h : p ∈ B j <;> simp [h]
  have hsub : {p : UnifiedSpace H R | K ≤ (S.filter fun j => p ∈ B j).card}
      ⊆ {p | (K : ℝ≥0∞) ≤ f p} := fun p hp => by
    change (K : ℝ≥0∞) ≤ f p; rw [hf_eq p]; exact_mod_cast hp
  have hmk := mul_meas_ge_le_lintegral₀ (μ := unifiedMeasure) hm_f.aemeasurable (K : ℝ≥0∞)
  have hint : ∫⁻ p, f p ∂unifiedMeasure ≤ (S.card : ℝ≥0∞) * q := by
    calc ∫⁻ p, f p ∂unifiedMeasure
        = ∑ j ∈ S, ∫⁻ p, (B j).indicator 1 p ∂unifiedMeasure :=
          lp_lintegral_finset_sum S fun j hj => measurable_const.indicator (hB_m j hj)
      _ = ∑ j ∈ S, unifiedMeasure (B j) := Finset.sum_congr rfl fun j hj =>
          lintegral_indicator_one (hB_m j hj)
      _ ≤ ∑ _j ∈ S, q := Finset.sum_le_sum hq
      _ = (S.card : ℝ≥0∞) * q := by rw [Finset.sum_const, nsmul_eq_mul]
  have hprod : (K : ℝ≥0∞) * unifiedMeasure {p | K ≤ (S.filter fun j => p ∈ B j).card}
      ≤ (S.card : ℝ≥0∞) * q :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (hmk.trans hint)
  exact (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hK.ne'))
    (Or.inl (ENNReal.natCast_ne_top K))).mpr (by rw [mul_comm]; exact hprod)

open Classical in
theorem prob_not_SpkWinOk_CapWinOk_le [DecidableEq H] {dep : Deployment H R}
    {lookahead : ℕ+} {u : ℝ} (hC : LocalPlayContract dep lookahead u) (r : Fin R) (m : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R | ¬ SpkWinOk dep r p m ∨ ¬ CapWinOk dep r p m}
      ≤ ENNReal.ofReal (zToR pWinZ) + ENNReal.ofReal (zToR pAncZ) := by
  have hspk_win : ∀ (lo hi K N : ℕ) (d : ℤ), 0 < d → 0 < K → (Finset.Icc lo hi).card ≤ N →
      unifiedMeasure {p : UnifiedSpace H R |
        K ≤ ((Finset.Icc lo hi).filter fun j => zToR d < spkFifo dep r p j ∨ 0
          < spkBl dep r p j).card}
      ≤ (N : ℝ≥0∞) * (ENNReal.ofReal (zToR (pFifoZ d))
          + ENNReal.ofReal (zToR elBlZ)) / (K : ℝ≥0∞) := by
    intro lo hi K N d hd hK hN
    let B : ℕ → Set (UnifiedSpace H R) := fun j =>
      {p | zToR d < spkFifo dep r p j}
        ∪
        {p | wbPosM dep.sender p
        (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r j)}
    have hae : ({p : UnifiedSpace H R |
          K ≤ ((Finset.Icc lo hi).filter fun j => zToR d < spkFifo dep r p j ∨ 0
            < spkBl dep r p j).card} : Set _)
        =ᵐ[unifiedMeasure] {p | K ≤ ((Finset.Icc lo hi).filter fun j => p ∈ B j).card} :=
      (wbPosM_ae_iff dep.sender).mono fun p hp => by
        change (K ≤ ((Finset.Icc lo hi).filter _).card) ↔ (K ≤ ((Finset.Icc lo hi).filter _).card)
        have hf : ((Finset.Icc lo hi).filter fun j => zToR d < spkFifo dep r p j ∨ 0
          < spkBl dep r p j)
            = ((Finset.Icc lo hi).filter fun j => p ∈ B j) := by
          ext j; simp only [Finset.mem_filter, B, Set.mem_union, Set.mem_ofPred_eq, spkBl, hp]
        rw [hf]
    rw [measure_congr hae]
    have hB_m : ∀ j ∈ Finset.Icc lo hi, MeasurableSet (B j) := fun j _ =>
      (measurableSet_lt measurable_const (measurable_spkFifo dep r j)).union
        (measurableSet_wbPosM dep.sender (measurable_speakerPrePause dep r j))
    have hB_le : ∀ j ∈ Finset.Icc lo hi, unifiedMeasure (B j)
        ≤ ENNReal.ofReal (zToR (pFifoZ d)) + ENNReal.ofReal (zToR elBlZ) := fun j _ => by
      refine (measure_union_le _ _).trans (add_le_add (prob_spkFifo_gt_le hC r j hd) ?_)
      have hae_j : ({p : UnifiedSpace H R | wbPosM dep.sender p
            (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r j)} : Set _)
          =ᵐ[unifiedMeasure] {p | 0 < spkBl dep r p j} :=
        (wbPosM_ae_iff dep.sender).mono fun p hp => (hp _).symm
      rw [measure_congr hae_j]; exact prob_spkBl_pos_le hC r j
    exact (prob_card_ge_le hB_m hK hB_le).trans
      (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) zero_le) _)
  have hcap_win : ∀ (off K N : ℕ) (d : ℤ), 0 < d → 0 < K → off + 24 ≤ N →
      unifiedMeasure {p : UnifiedSpace H R |
        let c0 := capIdx0 dep r p (20 * m)
        K ≤ ((Finset.Icc (c0 - off) (c0 + 23)).filter fun j => zToR d < capFifo dep p j ∨ 0
          < capBl dep p j).card}
      ≤ (N : ℝ≥0∞) * (ENNReal.ofReal (zToR (pFifoZ d))
          + ENNReal.ofReal (zToR elBlZ)) / (K : ℝ≥0∞) := by
    intro off K N d hd hK hN
    let B : ℕ → Set (UnifiedSpace H R) := fun j =>
      {p | zToR d < capFifo dep p j}
        ∪
        {p | wbPosM dep.sender p
        (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep j)}
    have hae : ({p : UnifiedSpace H R |
          let c0 := capIdx0 dep r p (20 * m)
          K ≤ ((Finset.Icc (c0 - off) (c0 + 23)).filter fun j => zToR d < capFifo dep p j ∨ 0
            < capBl dep p j).card} : Set _)
        =ᵐ[unifiedMeasure] {p | K ≤ ((Finset.Icc (capIdx0 dep r p (20 * m) - off)
          (capIdx0 dep r p (20 * m) + 23)).filter fun j => p ∈ B j).card} :=
      (wbPosM_ae_iff dep.sender).mono fun p hp => by
        change (K ≤ ((Finset.Icc _ _).filter _).card) ↔ (K ≤ ((Finset.Icc _ _).filter _).card)
        have hf : ((Finset.Icc (capIdx0 dep r p (20 * m) - off) (capIdx0 dep r p (20 * m)
          + 23)).filter
              fun j => zToR d < capFifo dep p j ∨ 0 < capBl dep p j)
            = ((Finset.Icc (capIdx0 dep r p (20 * m) - off) (capIdx0 dep r p (20 * m) + 23)).filter
              fun j => p ∈ B j) := by
          ext j; simp only [Finset.mem_filter, B, Set.mem_union, Set.mem_ofPred_eq, capBl, hp]
        rw [hf]
    rw [measure_congr hae]
    have hE_meas : MeasurableSet {p : UnifiedSpace H R |
        K ≤ ((Finset.Icc (capIdx0 dep r p (20 * m) - off) (capIdx0 dep r p (20 * m)
            + 23)).filter fun j => p ∈ B j).card} := by
      have hm_card : ∀ c : ℕ, Measurable fun p : UnifiedSpace H R =>
          ((Finset.Icc (c - off) (c + 23)).filter fun j => p ∈ B j).card := fun c => by
        have heq : (fun p : UnifiedSpace H R => ((Finset.Icc (c - off) (c + 23)).filter fun j =>
          p ∈ B j).card)
            = fun p => ∑ j ∈ Finset.Icc (c - off) (c + 23), if p ∈ B j then 1 else 0 :=
                funext fun p => by
          rw [Finset.card_filter]
        rw [heq]
        refine Finset.measurable_sum _ fun j _ =>
          Measurable.ite ?_ measurable_const measurable_const
        exact (measurableSet_lt measurable_const (measurable_capFifo dep j)).union
          (measurableSet_wbPosM dep.sender (measurable_capturePrePause dep j))
      exact measurableSet_le measurable_const
        (measurable_nat_comp hm_card (measurable_capIdx0 dep r (20 * m)))
    refine measure_of_isClockStart_slice hE_meas
      (fun p => (fun i => PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
        ((i + 1) * dep.devBlockSize none - 1), capIdx0 dep r p (20 * m)))
      (fun x y₁ y₂ => Prod.ext (funext fun i => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _)
        ((isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r (20 * m)))
      (fun q => ∀ {i j : ℕ}, i ≤ j → ((j - i : ℕ) : ℝ) * zToR dMinZ ≤ q.1 j - q.1 i)
      (fun q => {p | K ≤ ((Finset.Icc (q.2 - off) (q.2 + 23)).filter fun j =>
        zToR d < fifoMax (fun i => q.1 i
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) j - q.1 j
        ∨ wbPosM dep.sender p (fifoMax (fun i => q.1 i
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i))
          j)).card})
      (fun q _ => by
        have hm_j : ∀ j : ℕ, MeasurableSet {p : UnifiedSpace H R |
            zToR d < fifoMax (fun i => q.1 i
              + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) j
              - q.1 j
            ∨ wbPosM dep.sender p (fifoMax (fun i => q.1 i
              + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) j)}
              := fun j =>
          (measurableSet_lt measurable_const ((measurable_fifoMax_fn (fun i => measurable_const.add
            (measurable_devCbJitter_det dep none i (q.1 i))) j).sub measurable_const)).union
          (measurableSet_wbPosM dep.sender (measurable_fifoMax_fn (fun i => measurable_const.add
            (measurable_devCbJitter_det dep none i (q.1 i))) j))
        have heq : (fun p : UnifiedSpace H R => ((Finset.Icc (q.2 - off) (q.2 + 23)).filter fun j =>
              zToR d < fifoMax (fun i => q.1 i
                + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) j
                - q.1 j
              ∨ wbPosM dep.sender p (fifoMax (fun i => q.1 i
                + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i))
                j)).card)
            = fun p => ∑ j ∈ Finset.Icc (q.2 - off) (q.2 + 23),
              if p ∈ {p' : UnifiedSpace H R | zToR d
                < fifoMax (fun i => q.1 i
                + PathSample.devCbJitter (extractHyper p'.1) (extractDyn p'.2) dep none i (q.1 i)) j
                - q.1 j
                ∨ wbPosM dep.sender p' (fifoMax (fun i => q.1 i
                  + PathSample.devCbJitter (extractHyper p'.1) (extractDyn p'.2) dep none i (q.1 i))
                  j)} then 1 else 0 :=
          funext fun p => by rw [Finset.card_filter]; rfl
        exact measurableSet_le measurable_const (by
          rw [heq]
          exact Finset.measurable_sum _ fun j _ =>
            Measurable.ite (hm_j j) measurable_const measurable_const))
      (fun q _ x₁ x₂ y => by
        simp only [Set.mem_ofPred_eq]
        have hf : ((Finset.Icc (q.2 - off) (q.2 + 23)).filter fun j =>
              zToR d < fifoMax (fun i => q.1 i + PathSample.devCbJitter
                (extractHyper (mergeUnified isClockStartH isClockStartD (x₁, y)).1)
                (extractDyn (mergeUnified isClockStartH isClockStartD (x₁,
                  y)).2) dep none i (q.1 i)) j - q.1 j
              ∨ wbPosM dep.sender (mergeUnified isClockStartH isClockStartD (x₁, y))
                (fifoMax (fun i => q.1 i + PathSample.devCbJitter
                  (extractHyper (mergeUnified isClockStartH isClockStartD (x₁, y)).1)
                  (extractDyn (mergeUnified isClockStartH isClockStartD (x₁,
                    y)).2) dep none i (q.1 i)) j))
            = ((Finset.Icc (q.2 - off) (q.2 + 23)).filter fun j =>
              zToR d < fifoMax (fun i => q.1 i + PathSample.devCbJitter
                (extractHyper (mergeUnified isClockStartH isClockStartD (x₂, y)).1)
                (extractDyn (mergeUnified isClockStartH isClockStartD (x₂,
                  y)).2) dep none i (q.1 i)) j - q.1 j
              ∨ wbPosM dep.sender (mergeUnified isClockStartH isClockStartD (x₂, y))
                (fifoMax (fun i => q.1 i + PathSample.devCbJitter
                  (extractHyper (mergeUnified isClockStartH isClockStartD (x₂, y)).1)
                  (extractDyn (mergeUnified isClockStartH isClockStartD (x₂,
                      y)).2) dep none i (q.1 i)) j)) := by
          ext j; simp only [Finset.mem_filter]
          have hfn : lp_hostPausedRawM (extractPaths (mergeUnified isClockStartH isClockStartD (x₁,
            y))) dep.sender
              = lp_hostPausedRawM (extractPaths (mergeUnified isClockStartH isClockStartD (x₂,
                y))) dep.sender :=
            funext fun u => (isClockStart_indep_dist dep x₁ x₂ y).1 dep.sender u
          have hfm : fifoMax (fun i => q.1 i + PathSample.devCbJitter
                (extractHyper (mergeUnified isClockStartH isClockStartD (x₁, y)).1)
                (extractDyn (mergeUnified isClockStartH isClockStartD (x₁,
                  y)).2) dep none i (q.1 i)) j
              = fifoMax (fun i => q.1 i + PathSample.devCbJitter
                (extractHyper (mergeUnified isClockStartH isClockStartD (x₂, y)).1)
                (extractDyn (mergeUnified isClockStartH isClockStartD (x₂,
                    y)).2) dep none i (q.1 i)) j := by
            unfold fifoMax; exact Finset.sup'_congr _ rfl fun i _ => by
              rw [(isClockStart_indep_dist dep x₁ x₂ y).2.1 none i (q.1 i)]
          simp only [wbPosM, hfn, hfm]
        rw [hf])
      (fun p hp => ⟨fun h12 => dMin_le_cap_step hC p h12, hp⟩)
      (fun q hq => by
        let Bj : ℕ → Set (UnifiedSpace H R) := fun j =>
          {p | zToR d
            < fifoMax (fun i => q.1 i
            + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) j
            - q.1 j}
          ∪ {p | wbPosM dep.sender p (fifoMax (fun i => q.1 i
            + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) j)}
        have hcard : (Finset.Icc (q.2 - off) (q.2 + 23)).card ≤ N := by rw [Nat.card_Icc]; omega
        have heq_s : {p : UnifiedSpace H R | K
          ≤ ((Finset.Icc (q.2 - off) (q.2 + 23)).filter fun j =>
              zToR d < fifoMax (fun i => q.1 i
                + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) j
                - q.1 j
              ∨ wbPosM dep.sender p (fifoMax (fun i => q.1 i
                + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i))
                j)).card}
            = {p | K ≤ ((Finset.Icc (q.2 - off) (q.2 + 23)).filter fun j => p ∈ Bj j).card} := by
          ext p; simp only [Set.mem_ofPred_eq]
          have hf : ((Finset.Icc (q.2 - off) (q.2 + 23)).filter fun j =>
              zToR d < fifoMax (fun i => q.1 i
                + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) j
                - q.1 j
              ∨ wbPosM dep.sender p (fifoMax (fun i => q.1 i
                + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) j))
              = ((Finset.Icc (q.2 - off) (q.2 + 23)).filter fun j => p ∈ Bj j) := by
            ext j; simp only [Finset.mem_filter, Bj, Set.mem_union, Set.mem_ofPred_eq]
          rw [hf]
        rw [heq_s]
        refine (prob_card_ge_le (S := Finset.Icc (q.2 - off) (q.2 + 23)) (B := Bj)
          (fun j _ => (measurableSet_lt measurable_const ((measurable_fifoMax_fn (fun i =>
              measurable_const.add (measurable_devCbJitter_det dep none i (q.1 i))) j).sub
                measurable_const)).union
            (measurableSet_wbPosM dep.sender (measurable_fifoMax_fn (fun i =>
              measurable_const.add (measurable_devCbJitter_det dep none i (q.1 i))) j)))
          hK (q := ENNReal.ofReal (zToR (pFifoZ d)) + ENNReal.ofReal (zToR elBlZ)) fun j _ =>
            (measure_union_le _ _).trans
              (add_le_add (prob_fifo_gt_det dep none q.1 hq j hd) ?_)).trans
          (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le) _)
        · have hae' : ({p : UnifiedSpace H R | wbPosM dep.sender p (fifoMax (fun i => q.1 i
                + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) j)}
                  : Set _)
              =ᵐ[unifiedMeasure] {p | 0
                < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
                (PathSample.devHost dep none))
                (fifoMax (fun i => q.1 i
                  + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2)
                  dep none i (q.1 i)) j)} :=
            (wbPosM_ae_iff dep.sender).mono fun p hp => by
              rw [local_host_eq_sender hC (PathSample.devHost dep none)]; exact (hp _).symm
          rw [measure_congr hae']; exact prob_bl_pos_det dep none q.1 hq j)
  have hsub : {p : UnifiedSpace H R | ¬ SpkWinOk dep r p m ∨ ¬ CapWinOk dep r p m}
      ⊆ ({p | 95 ≤ ((Finset.Icc (20 * m - 130) (20 * m + 19)).filter fun j =>
              zToR d1Z < spkFifo dep r p j ∨ 0 < spkBl dep r p j).card}
          ∪ {p | 95
            ≤ ((Finset.Icc (capIdx0 dep r p (20 * m) - 133) (capIdx0 dep r p (20 * m)
            + 23)).filter fun j =>
              zToR d1Z < capFifo dep p j ∨ 0 < capBl dep p j).card})
        ∪ ({p | 132 ≤ ((Finset.Icc (20 * m - 261) (20 * m + 19)).filter fun i =>
              zToR d2Z < spkFifo dep r p i ∨ 0 < spkBl dep r p i).card}
          ∪ {p | 132
            ≤ ((Finset.Icc (capIdx0 dep r p (20 * m) - 264) (capIdx0 dep r p (20 * m)
            + 23)).filter fun i =>
              zToR d2Z < capFifo dep p i ∨ 0 < capBl dep p i).card}) := fun p hp => by
    rcases hp with hs | hc
    · unfold SpkWinOk at hs; push Not at hs
      by_cases h1 : 95 ≤ ((Finset.Icc (20 * m - 130) (20 * m + 19)).filter fun j =>
          zToR d1Z < spkFifo dep r p j ∨ 0 < spkBl dep r p j).card
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl (hs (by omega)))
    · unfold CapWinOk at hc; dsimp only at hc; push Not at hc
      by_cases h1 : 95
        ≤ ((Finset.Icc (capIdx0 dep r p (20 * m) - 133) (capIdx0 dep r p (20 * m)
        + 23)).filter fun j =>
          zToR d1Z < capFifo dep p j ∨ 0 < capBl dep p j).card
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr (hc (by omega)))
  have hcomb : ∀ (M K : ℕ) (d res : ℤ), 0 < K → 0 ≤ pFifoZ d → 0 ≤ elBlZ →
      2 * (M : ℤ) * (pFifoZ d + elBlZ) ≤ res * (K : ℤ) →
      (M : ℝ≥0∞) * (ENNReal.ofReal (zToR (pFifoZ d)) + ENNReal.ofReal (zToR elBlZ)) / (K : ℝ≥0∞)
        + (M : ℝ≥0∞) * (ENNReal.ofReal (zToR (pFifoZ d)) + ENNReal.ofReal (zToR elBlZ)) / (K : ℝ≥0∞)
      ≤ ENNReal.ofReal (zToR res) := fun M K d res hK hpF hel hq => by
    have hpF_nn : 0 ≤ zToR (pFifoZ d) := div_nonneg (by exact_mod_cast hpF) zScale_pos_real.le
    have hel_nn : 0 ≤ zToR elBlZ := div_nonneg (by exact_mod_cast hel) zScale_pos_real.le
    rw [← ENNReal.ofReal_add hpF_nn hel_nn, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_natCast K,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg M), ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hK),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hqR : (2 * (M : ℝ) * ((pFifoZ d : ℝ) + (elBlZ : ℝ))) ≤ (res : ℝ)
      * (K : ℝ) := by exact_mod_cast hq
    unfold zToR
    have hlhs : (M : ℝ) * ((pFifoZ d : ℝ) / (zScale : ℝ) + (elBlZ : ℝ) / (zScale : ℝ)) / (K : ℝ)
          + (M : ℝ) * ((pFifoZ d : ℝ) / (zScale : ℝ) + (elBlZ : ℝ) / (zScale : ℝ)) / (K : ℝ)
        = (2 * (M : ℝ) * ((pFifoZ d : ℝ) + (elBlZ : ℝ))) / (K : ℝ) / (zScale : ℝ) := by ring
    rw [hlhs]; refine div_le_div_of_nonneg_right ?_ zScale_pos_real.le
    rw [div_le_iff₀ (by exact_mod_cast hK : (0 : ℝ) < (K : ℝ))]; exact hqR
  have h1s :=
    hspk_win (20 * m - 130) (20 * m
    + 19) 95 157 d1Z (by decide +kernel) (by decide) (by rw [Nat.card_Icc]; omega)
  have h1c := hcap_win 133 95 157 d1Z (by decide +kernel) (by decide) (by omega)
  have h2s :=
    hspk_win (20 * m - 261) (20 * m
    + 19) 132 288 d2Z (by decide +kernel) (by decide) (by rw [Nat.card_Icc]; omega)
  have h2c := hcap_win 264 132 288 d2Z (by decide +kernel) (by decide) (by omega)
  have hw1 := (add_le_add h1s h1c).trans (hcomb 157 95 d1Z pWinZ (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel))
  have hw2 := (add_le_add h2s h2c).trans (hcomb 288 132 d2Z pAncZ (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel))
  exact ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (measure_union_le _ _)))).trans (add_le_add hw1 hw2)

theorem prob_not_CapWinIntact_le [DecidableEq H] {dep : Deployment H R}
    {lookahead : ℕ+} {u : ℝ} (hC : LocalPlayContract dep lookahead u) (r : Fin R) (m : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R | mStart dep r p ≤ m ∧ ¬ CapWinIntact dep r p m}
      ≤ ENNReal.ofReal (zToR (elZ + pCapDropCbZ)) := by
  set Bc := dep.devBlockSize none
  have hbuf : 5715 ≤ dep.captureBuffer := by
    have h1 := hC.hcapBuf; have h2 := hC.hcapDur_hi
    have h3 : (20 : ℝ) ≤ (dep.captureBuffer : ℝ) * (7 / 2000) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have h4 : (5714 : ℝ) < (dep.captureBuffer : ℝ) := by linarith
    have h5 : 5714 < dep.captureBuffer := by exact_mod_cast h4
    omega
  have hsub_ev : {p : UnifiedSpace H R | mStart dep r p ≤ m ∧ ¬ CapWinIntact dep r p m}
      ⊆ {p | mStart dep r p ≤ m
        ∧ (0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
            (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
              ((capIdx0 dep r p (20 * m) + 24) * Bc - 1) + 1)
          ∨ ∃ c ∈ Finset.Icc (capIdx0 dep r p (20 * m) - 3400) (capIdx0 dep r p (20 * m) + 23),
              1 < capFifo dep p c)} := fun p ⟨hm, hnot⟩ => by
    refine ⟨hm, ?_⟩; by_contra hall; push Not at hall
    obtain ⟨hbl0, hcb1⟩ := hall
    set c0 := capIdx0 dep r p (20 * m)
    have hc0_lo : 3400 ≤ c0 := (capIdx_props hC r p hm (le_refl _) (by omega)).2.1
    apply hnot; intro c hc
    have hcm := Finset.mem_Icc.mp hc
    have hpre_le : PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep c
        ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c0 + 24) * Bc - 1)
            + 1 := by
      have h1 := hcb1 c hc; unfold capFifo at h1
      have hmono := (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep).monotone
        (Nat.sub_le_sub_right (Nat.mul_le_mul_right Bc (by omega : c + 1 ≤ c0 + 24)) 1)
      linarith
    have hhand_le : handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
          (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep c)
        ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c0 + 24) * Bc - 1)
            + 1 := by
      have hX_t : Tame (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender) := by
        unfold PathSample.hostPaused; exact switchedCox_tame ..
      have hX_m : Monotone (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
          := by
        unfold PathSample.hostPaused; exact switchedCox_monotone ..
      have hhm := handledAt_mono hX_t hX_m hpre_le
      have hbl_eq : backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
          (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c0 + 24) * Bc - 1) + 1)
            = 0 :=
        le_antisymm hbl0 (backlog_nonneg _ _)
      have hheq : handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
          (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c0 + 24) * Bc - 1) + 1)
          = PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c0 + 24) * Bc - 1)
              + 1 := by
        unfold handledAt; rw [hbl_eq, add_zero]
      linarith
    have hgap : (1 : ℝ)
      < PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c + dep.captureBuffer) * Bc)
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c0 + 24) * Bc - 1) := by
      have hidx : (c0 + 24) * Bc - 1 ≤ (c + dep.captureBuffer) * Bc :=
        le_trans (Nat.sub_le _ 1) (Nat.mul_le_mul_right Bc (by omega))
      have hsub : Real.exp (-maxClockLogRate)
            * (((((c + dep.captureBuffer) * Bc : ℕ) : ℝ) - (((c0 + 24) * Bc
              - 1 : ℕ) : ℝ)) / dep.rate)
          ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c + dep.captureBuffer)
            * Bc)
            - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c0 + 24) * Bc - 1) :=
        (unifiedWorld_capture_sub_bounds dep p (m := (c0 + 24) * Bc - 1)
          (n := (c + dep.captureBuffer) * Bc) hidx).1
      have hdiff : (2291 : ℝ) * ((Bc : ℝ) / dep.rate)
          ≤ ((((c + dep.captureBuffer) * Bc : ℕ) : ℝ)
              - (((c0 + 24) * Bc - 1 : ℕ) : ℝ)) / dep.rate := by
        rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ dep.rate_pos.le
        have h1 : 1 ≤ (c0 + 24) * Bc := Nat.mul_pos (by omega) (dep.devBlockSize_pos none)
        rw [Nat.cast_sub h1]; push_cast
        have hcge : (c0 + 24 + 2291 : ℝ) ≤ (c : ℝ) + (dep.captureBuffer : ℝ) := by
          exact_mod_cast (show c0 + 24 + 2291 ≤ c + dep.captureBuffer by omega)
        have hBc_nn : (0 : ℝ) ≤ (Bc : ℝ) := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hcge hBc_nn
        linarith
      have hdMin : (329834 / 100000000 : ℝ) ≤ Real.exp (-maxClockLogRate)
          * ((Bc : ℝ) / dep.rate) := by
        have hlo : zToR dLoZ ≤ (Bc : ℝ) / dep.rate := by
          rw [show zToR dLoZ = 33 / 10000 by unfold zToR dLoZ zScale; norm_num]; exact hC.hcapDur_lo
        have hd := (zMulLo_le emkZ dLoZ).trans (mul_le_mul exp_emk_bounds.1 hlo
          (by unfold zToR dLoZ zScale; norm_num) (Real.exp_pos _).le)
        have hdm : zToR dMinZ = 329834 / 100000000 := by
          rw [certChecks.2.2.2.2.2.1]; unfold zToR zScale; norm_num
        rwa [← hdm]
      have h2 := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (-maxClockLogRate)).le
      nlinarith
    have hlt : handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
        (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep c)
        < PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c + dep.captureBuffer)
          * Bc) := by linarith
    change decide (_ < _) = true; exact decide_eq_true hlt
  have h1 : unifiedMeasure {p : UnifiedSpace H R |
        0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
          (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
            ((capIdx0 dep r p (20 * m) + 24) * Bc - 1) + 1)}
      ≤ ENNReal.ofReal (zToR elZ) := by
    let T_end : UnifiedSpace H R → Time := fun p =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((capIdx0 dep r p (20 * m) + 24)
        * Bc - 1) + 1
    have hT_m : Measurable T_end :=
      (measurable_nat_comp (fun c => measurable_captureAt dep ((c + 24) * Bc - 1))
        (measurable_capIdx0 dep r (20 * m))).add measurable_const
    have hae : ({p : UnifiedSpace H R | 0
      < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
          (T_end p)} : Set _) =ᵐ[unifiedMeasure] {p | wbPosM dep.sender p (T_end p)} :=
      (wbPosM_ae_iff dep.sender).mono fun p hp => hp (T_end p)
    rw [measure_congr hae]
    refine measure_of_isClockStart_slice (measurableSet_wbPosM dep.sender hT_m) T_end
      (fun x y₁ y₂ => by
        dsimp only [T_end]
        rw [(isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r (20 * m),
          (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _])
      (fun _ => True) (fun t => {p | wbPosM dep.sender p t})
      (fun t _ => measurableSet_wbPosM dep.sender measurable_const)
      (fun t _ x₁ x₂ y => by
        simp only [Set.mem_ofPred_eq, wbPosM]
        rw [show lp_hostPausedRawM (extractPaths (mergeUnified isClockStartH isClockStartD (x₁,
          y))) dep.sender
          = lp_hostPausedRawM (extractPaths (mergeUnified isClockStartH isClockStartD (x₂,
            y))) dep.sender from
          funext fun u => (isClockStart_indep_dist dep x₁ x₂ y).1 dep.sender u])
      (fun _ hp => ⟨trivial, hp⟩)
      (fun t _ => by
        have hae' : ({p : UnifiedSpace H R | wbPosM dep.sender p t} : Set _)
            =ᵐ[unifiedMeasure] {p | 0
              < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender) t} :=
          (wbPosM_ae_iff dep.sender).mono fun p hp => (hp t).symm
        rw [measure_congr hae']; exact prob_hostPaused_backlog_pos_det dep dep.sender t)
  have h2 : unifiedMeasure {p : UnifiedSpace H R |
        ∃ c ∈ Finset.Icc (capIdx0 dep r p (20 * m) - 3400) (capIdx0 dep r p (20 * m) + 23),
          1 < capFifo dep p c}
      ≤ ENNReal.ofReal (zToR pCapDropCbZ) := by
    have hE_m : MeasurableSet {p : UnifiedSpace H R |
        ∃ c ∈ Finset.Icc (capIdx0 dep r p (20 * m) - 3400) (capIdx0 dep r p (20 * m) + 23), 1
            < capFifo dep p c} := by
      have heq : {p : UnifiedSpace H R |
            ∃ c ∈ Finset.Icc (capIdx0 dep r p (20 * m) - 3400) (capIdx0 dep r p (20 * m) + 23), 1
              < capFifo dep p c}
          = ⋃ c0 : ℕ, ({p | capIdx0 dep r p (20 * m) = c0}
              ∩ ⋃ c ∈ Finset.Icc (c0 - 3400) (c0 + 23), {p | 1 < capFifo dep p c}) := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun ⟨c, hc, h1⟩ => ⟨capIdx0 dep r p (20 * m), rfl, c, hc, h1⟩,
          fun ⟨c0, h0, c, hc, h1⟩ => ⟨c, h0 ▸ hc, h1⟩⟩
      rw [heq]
      exact MeasurableSet.iUnion fun c0 =>
        ((measurableSet_singleton c0).preimage (measurable_capIdx0 dep r (20 * m))).inter
          (Finset.measurableSet_biUnion _ fun c _ =>
            measurableSet_lt measurable_const (measurable_capFifo dep c))
    refine measure_of_isClockStart_slice hE_m
      (fun p => (fun i => PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
        ((i + 1) * Bc - 1), capIdx0 dep r p (20 * m)))
      (fun x y₁ y₂ => Prod.ext (funext fun i => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _)
        ((isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r (20 * m)))
      (fun q => ∀ {i j : ℕ}, i ≤ j → ((j - i : ℕ) : ℝ) * zToR dMinZ ≤ q.1 j - q.1 i)
      (fun q => ⋃ c ∈ Finset.Icc (q.2 - 3400) (q.2 + 23),
        {p | 1
          < fifoMax (fun i => q.1 i
          + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none i (q.1 i)) c
          - q.1 c})
      (fun q _ => Finset.measurableSet_biUnion _ fun c _ =>
        measurableSet_lt measurable_const ((measurable_fifoMax_fn (fun i => measurable_const.add
          (measurable_devCbJitter_det dep none i (q.1 i))) c).sub measurable_const))
      (fun q _ x₁ x₂ y => by
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine exists_congr fun c => exists_congr fun _ => ?_
        have hfm : fifoMax (fun i => q.1 i + PathSample.devCbJitter
              (extractHyper (mergeUnified isClockStartH isClockStartD (x₁, y)).1)
              (extractDyn (mergeUnified isClockStartH isClockStartD (x₁,
                y)).2) dep none i (q.1 i)) c
            = fifoMax (fun i => q.1 i + PathSample.devCbJitter
              (extractHyper (mergeUnified isClockStartH isClockStartD (x₂, y)).1)
              (extractDyn (mergeUnified isClockStartH isClockStartD (x₂,
                  y)).2) dep none i (q.1 i)) c := by
          unfold fifoMax; exact Finset.sup'_congr _ rfl fun i _ => by
            rw [(isClockStart_indep_dist dep x₁ x₂ y).2.1 none i (q.1 i)]
        rw [hfm])
      (fun p ⟨c, hc, h1⟩ => ⟨fun h12 => dMin_le_cap_step hC p h12, Set.mem_biUnion hc h1⟩)
      (fun q hq => by
        have hcard : (Finset.Icc (q.2 - 3400) (q.2 + 23)).card ≤ 3424 := by rw [Nat.card_Icc]; omega
        calc unifiedMeasure (⋃ c ∈ Finset.Icc (q.2 - 3400) (q.2 + 23), _)
            ≤ ∑ c ∈ Finset.Icc (q.2 - 3400) (q.2 + 23),
                ENNReal.ofReal (2 * (c4Z : ℝ) / (3 * (dMinZ : ℝ) * (zScale : ℝ))) :=
              (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun c _ =>
                prob_fifo_gt_one_det dep none q.1 hq c)
          _ = ((Finset.Icc (q.2 - 3400) (q.2 + 23)).card : ℝ≥0∞)
                * ENNReal.ofReal (2 * (c4Z : ℝ) / (3 * (dMinZ : ℝ) * (zScale : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal (zToR pCapDropCbZ) := by
              have hc4 : (0 : ℤ) < c4Z := by decide +kernel
              have hdM : (0 : ℤ) < dMinZ := by rw [certChecks.2.2.2.2.2.1]; decide
              refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le).trans ?_
              rw [← ENNReal.ofReal_natCast 3424, ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hq_int : 3424 * 2 * c4Z ≤ pCapDropCbZ * (3 * dMinZ) := by
                unfold pCapDropCbZ
                have hdiv := Int.mul_ediv_add_emod (3424 * 2 * c4Z + 3 * dMinZ - 1) (3 * dMinZ)
                have hmod := Int.emod_lt_of_pos (3424 * 2 * c4Z + 3 * dMinZ - 1) (by omega : 0 < 3
                  * dMinZ)
                linarith
              have hqR : (3424 : ℝ) * 2 * (c4Z : ℝ) ≤ (pCapDropCbZ : ℝ) * (3
                * (dMinZ : ℝ)) := by exact_mod_cast hq_int
              unfold zToR
              have hlhs : ((3424 : ℕ) : ℝ) * (2 * (c4Z : ℝ) / (3 * (dMinZ : ℝ) * (zScale : ℝ)))
                  = ((3424 : ℝ) * 2 * (c4Z : ℝ)) / (3
                    * (dMinZ : ℝ)) / (zScale : ℝ) := by push_cast; ring
              rw [hlhs]; refine div_le_div_of_nonneg_right ?_ zScale_pos_real.le
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (dMinZ : ℝ))]; exact hqR)
  have hsub2 : {p : UnifiedSpace H R | mStart dep r p ≤ m ∧ ¬ CapWinIntact dep r p m}
      ⊆ {p | 0 < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
            (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
              ((capIdx0 dep r p (20 * m) + 24) * Bc - 1) + 1)}
        ∪ {p | ∃ c ∈ Finset.Icc (capIdx0 dep r p (20 * m) - 3400) (capIdx0 dep r p (20 * m) + 23),
            1 < capFifo dep p c} := fun p hp => (hsub_ev hp).2
  refine ((measure_mono hsub2).trans ((measure_union_le _ _).trans (add_le_add h1 h2))).trans_eq ?_
  have hn1 : 0 ≤ zToR elZ :=
    div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ elZ)) zScale_pos_real.le
  have hn2 : 0 ≤ zToR pCapDropCbZ :=
    div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ pCapDropCbZ)) zScale_pos_real.le
  rw [← ENNReal.ofReal_add hn1 hn2]
  congr 1; unfold zToR; push_cast; ring

end EventBoundsPart1

section EventBoundsPart2

open Unisono.Spec.GenerativeWorld
    (Cells cellsLaw pausedPath pausedPath_monotone pausedPath_rightContinuous)

def isHostSwH [DecidableEq H] (h : H) : HyperCoord H R → Bool
  | .swHostCells h' => decide (h' = h)
  | .swHostRateG h' => decide (h' = h)
  | _ => false

private theorem prob_exists_hostRegime_le [DecidableEq H] (h : H) {t0 t1 : Time} (h01 : t0 ≤ t1)
    {E : ℤ → Set (UnifiedSpace H R)} (hE_m : ∀ k, MeasurableSet (E k))
    (hE_ind : ∀ k x₁ x₂ y, mergeUnified (isHostSwH h) (fun _ => false) (x₁, y) ∈ E k
      ↔ mergeUnified (isHostSwH h) (fun _ => false) (x₂, y) ∈ E k)
    {b : ℝ} (hb : 0 ≤ b) (hE_le : ∀ k, unifiedMeasure (E k) ≤ ENNReal.ofReal b) :
    unifiedMeasure {p : UnifiedSpace H R |
        ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h t0)
          (PathSample.hostRegime (extractHyper p.1) h t1), p ∈ E k}
      ≤ ENNReal.ofReal ((1 + (t1 - t0) * (1 / 300) * Real.exp (1 / 2)) * b) := by
  have hm_reg : ∀ t : Time, Measurable fun p : UnifiedSpace H R =>
      PathSample.hostRegime (extractHyper p.1) h t := fun t => by
    have hsw_c : Measurable fun θ : HyperSpace H R => (θ (.swHostCells h) : Cells) :=
      measurable_pi_apply (HyperCoord.swHostCells h)
    have hsw_r : Measurable fun θ : HyperSpace H R => (θ (.swHostRateG h) : ℝ) :=
      measurable_pi_apply (HyperCoord.swHostRateG h)
    have heq : (fun p : UnifiedSpace H R => PathSample.hostRegime (extractHyper p.1) h t)
        = fun p => regimeIdx (pausedPath (p.1 (.swHostCells h)))
            (PathSample.logNorm (Real.log (1 / 300)) 1 (p.1 (.swHostRateG h))) t :=
      funext fun p => by
        simp only [PathSample.hostRegime, PathSample.hostSwRate, extractHyper, extractHyperCoord,
          id_eq]
    rw [heq]
    exact (measurable_regimeIdx_uncurry
      (sw := fun θ : HyperSpace H R => pausedPath (θ (.swHostCells h)))
      (lamSw := fun θ => PathSample.logNorm (Real.log (1 / 300)) 1 (θ (.swHostRateG h)))
      (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp hsw_c)
      (fun _ u => pausedPath_rightContinuous _ u)
      ((lp_measurable_logNorm _ _).comp hsw_r)).comp (measurable_fst.prodMk measurable_const)
  have hm_set : MeasurableSet {p : UnifiedSpace H R |
      ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h t0)
        (PathSample.hostRegime (extractHyper p.1) h t1), p ∈ E k} := by
    have heq : {p : UnifiedSpace H R |
          ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h t0)
            (PathSample.hostRegime (extractHyper p.1) h t1), p ∈ E k}
        = ⋃ k : ℤ, ({p | PathSample.hostRegime (extractHyper p.1) h t0 ≤ k}
            ∩ {p | k ≤ PathSample.hostRegime (extractHyper p.1) h t1} ∩ E k) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Icc]
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      ((measurableSet_le (hm_reg t0) measurable_const).inter
        (measurableSet_le measurable_const (hm_reg t1))).inter (hE_m k)
  set P := isHostSwH (R := R) h; set Q : DynCoord H R → Bool := fun _ => false
  rw [measure_unified_split P Q hm_set]
  have hconst_E : ∀ k (x : HyperSub H R P true × DynSub H R Q true),
      unifiedSubMeasure P Q false {y | mergeUnified P Q (x, y) ∈ E k} = unifiedMeasure (E k) :=
          fun k x => by
    rw [measure_unified_split P Q (hE_m k)]
    have hsame : ∀ x', {y | mergeUnified P Q (x', y) ∈ E k} = {y | mergeUnified P Q (x, y) ∈ E k} :=
        fun x' => by
      ext y; exact hE_ind k x' x y
    simp_rw [hsame]; rw [lintegral_const, measure_univ, mul_one]
  set cc : {c : HyperCoord H R // P c = true} := ⟨.swHostCells h, by simp [P, isHostSwH]⟩
  set cr : {c : HyperCoord H R // P c = true} := ⟨.swHostRateG h, by simp [P, isHostSwH]⟩
  have hslice : ∀ u : HyperSub H R P true × DynSub H R Q true,
      unifiedSubMeasure P Q false {y | mergeUnified P Q (u, y) ∈ {p |
        ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h t0)
          (PathSample.hostRegime (extractHyper p.1) h t1), p ∈ E k}}
      ≤ ENNReal.ofReal b * ENNReal.ofReal (1 + ((regimeIdx (pausedPath (u.1 cc))
          (PathSample.logNorm (Real.log (1 / 300)) 1 (u.1 cr)) t1
        - regimeIdx (pausedPath (u.1 cc))
          (PathSample.logNorm (Real.log (1 / 300)) 1 (u.1 cr)) t0 : ℤ) : ℝ)) := fun u => by
    set lam := PathSample.logNorm (Real.log (1 / 300)) 1 (u.1 cr : ℝ)
    set m0 := regimeIdx (pausedPath (u.1 cc)) lam t0
    set m1 := regimeIdx (pausedPath (u.1 cc)) lam t1
    have hreg_u : ∀ y t, PathSample.hostRegime (extractHyper (mergeUnified P Q (u, y)).1) h t
        = regimeIdx (pausedPath (u.1 cc)) lam t := fun y t => by
      unfold PathSample.hostRegime PathSample.hostSwRate
      simp only [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isHostSwH,
        decide_true, ↓reduceDIte, id_eq, cc, cr, lam]
    have hm01 : m0 ≤ m1 := Int.floor_mono (pausedPath_monotone (u.1 cc)
      (mul_le_mul_of_nonneg_left h01 (PathSample.logNorm_pos _ _ _).le))
    have hsub : {y | mergeUnified P Q (u, y) ∈ {p |
          ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) h t0)
            (PathSample.hostRegime (extractHyper p.1) h t1), p ∈ E k}}
        ⊆ ⋃ k ∈ Finset.Icc m0 m1, {y | mergeUnified P Q (u, y) ∈ E k} := fun y hy => by
      simp only [Set.mem_ofPred_eq, hreg_u] at hy; obtain ⟨k, hk, hEk⟩ := hy
      exact Set.mem_biUnion hk hEk
    calc unifiedSubMeasure P Q false _
        ≤ ∑ k ∈ Finset.Icc m0 m1, unifiedSubMeasure P Q false {y | mergeUnified P Q (u, y) ∈ E k} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _k ∈ Finset.Icc m0 m1, ENNReal.ofReal b := Finset.sum_le_sum fun k _ => by
          rw [hconst_E k u]; exact hE_le k
      _ = ((Finset.Icc m0 m1).card : ℝ≥0∞) * ENNReal.ofReal b := by rw [Finset.sum_const,
        nsmul_eq_mul]
      _ = ENNReal.ofReal b * ENNReal.ofReal (1 + ((m1 - m0 : ℤ) : ℝ)) := by
          rw [mul_comm, ← ENNReal.ofReal_natCast, Int.card_Icc]
          congr 2; have : ((m1 + 1 - m0).toNat : ℤ) = m1 + 1 - m0 := Int.toNat_of_nonneg (by omega)
          have hR : (((m1 + 1 - m0).toNat : ℕ) : ℝ)
            = ((m1 + 1 - m0 : ℤ) : ℝ) := by exact_mod_cast this
          rw [hR]; push_cast; ring
  have hlaw_cr : HasLaw (fun u : HyperSub H R P true × DynSub H R Q true => (u.1 cr : ℝ))
      (gaussianReal 0 1) (unifiedSubMeasure P Q true) :=
    hasLaw_hyperSub_eval (.swHostRateG h) (by unfold P isHostSwH; simp)
  have hlaw_cc : HasLaw (fun u : HyperSub H R P true × DynSub H R Q true => (u.1 cc : Cells))
      (cellsLaw 1 (Measure.dirac 1)) (unifiedSubMeasure P Q true) :=
    hasLaw_hyperSub_eval (.swHostCells h) (by unfold P isHostSwH; simp)
  have hne : cc ≠ cr := fun he => by have := congrArg Subtype.val he; cases this
  have hlaw_pair : HasLaw (fun u : HyperSub H R P true × DynSub H R Q true =>
    ((u.1 cr : ℝ), (u.1 cc : Cells)))
      ((gaussianReal 0 1).prod (cellsLaw 1 (Measure.dirac 1))) (unifiedSubMeasure P Q true) := by
    refine ⟨hlaw_cr.aemeasurable.prodMk hlaw_cc.aemeasurable, ?_⟩
    have hindH := indepFun_infinitePi_ne (fun c : {c // P c = true} => hyperCoordLaw c.1) hne.symm
    have hind : IndepFun (fun u : HyperSub H R P true × DynSub H R Q true => (u.1 cr : ℝ))
        (fun u => (u.1 cc : Cells)) (unifiedSubMeasure P Q true) := by
      have h1 := (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_pi_apply cr).aemeasurable (measurable_pi_apply cc).aemeasurable).mp hindH
      rw [indepFun_iff_map_prod_eq_prod_map_map hlaw_cr.aemeasurable hlaw_cc.aemeasurable]
      have hm1 : Measure.map (fun u : HyperSub H R P true × DynSub H R Q true =>
        ((u.1 cr : ℝ), (u.1 cc : Cells)))
            (unifiedSubMeasure P Q true)
          = Measure.map (fun x : HyperSub H R P true =>
              ((x cr : ℝ), (x cc : Cells))) (hyperSubMeasure P true) := by
        have : (fun u : HyperSub H R P true × DynSub H R Q true => ((u.1 cr : ℝ), (u.1 cc : Cells)))
            = (fun x : HyperSub H R P true => ((x cr : ℝ), (x cc : Cells))) ∘ Prod.fst := rfl
        unfold unifiedSubMeasure
        rw [this,
          ← Measure.map_map ((measurable_pi_apply cr).prodMk (measurable_pi_apply cc))
          measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul]
      rw [hm1, hlaw_cr.map_eq, hlaw_cc.map_eq]; unfold hyperSubMeasure
      rw [h1, (hasLaw_infinitePi_eval (fun c : {c // P c = true} => hyperCoordLaw c.1) cr).map_eq,
        (hasLaw_infinitePi_eval (fun c : {c // P c = true} => hyperCoordLaw c.1) cc).map_eq]; rfl
    exact
      ((indepFun_iff_map_prod_eq_prod_map_map hlaw_cr.aemeasurable hlaw_cc.aemeasurable).mp
      hind).trans
      (by rw [hlaw_cr.map_eq, hlaw_cc.map_eq])
  let G : ℝ × Cells → ℝ≥0∞ := fun q => ENNReal.ofReal (1 + ((regimeIdx (pausedPath q.2)
    (PathSample.logNorm (Real.log (1 / 300)) 1 q.1) t1
    - regimeIdx (pausedPath q.2) (PathSample.logNorm (Real.log (1 / 300)) 1 q.1) t0 : ℤ) : ℝ))
  have hmG : Measurable G := by
    have hm_r : ∀ t : Time, Measurable fun q : ℝ × Cells =>
        regimeIdx (pausedPath q.2) (PathSample.logNorm (Real.log (1 / 300)) 1 q.1) t := fun t =>
      (measurable_regimeIdx_uncurry (sw := fun q : ℝ × Cells => pausedPath q.2)
        (lamSw := fun q => PathSample.logNorm (Real.log (1 / 300)) 1 q.1)
        (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp measurable_snd)
        (fun _ u => pausedPath_rightContinuous _ u)
        ((lp_measurable_logNorm _ _).comp measurable_fst)).comp
          (measurable_id.prodMk measurable_const)
    exact ENNReal.measurable_ofReal.comp (measurable_const.add
      ((Measurable.of_discrete (f := Int.cast (R := ℝ))).comp ((hm_r t1).sub (hm_r t0))))
  have hmap :=
    lintegral_map' (μ := unifiedSubMeasure P Q true) hmG.aemeasurable hlaw_pair.aemeasurable
  rw [hlaw_pair.map_eq] at hmap
  have hIntG : ∫⁻ q, G q ∂((gaussianReal 0 1).prod (cellsLaw 1 (Measure.dirac 1)))
      = ENNReal.ofReal (1 + (t1 - t0) * (1 / 300) * Real.exp (1 / 2)) := by
    rw [MeasureTheory.lintegral_prod G hmG.aemeasurable]
    have hinner : ∀ g : ℝ, ∫⁻ c, G (g, c) ∂cellsLaw 1 (Measure.dirac 1)
        = 1 + ENNReal.ofReal (PathSample.logNorm (Real.log (1 / 300)) 1 g * (t1 - t0)) :=
            fun g => by
      have hlam := (PathSample.logNorm_pos (Real.log (1 / 300)) 1 g).le
      have hpt : ∀ c : Cells, G (g, c) = 1 + ENNReal.ofReal ((regimeIdx (pausedPath c)
            (PathSample.logNorm (Real.log (1 / 300)) 1 g) t1
          - regimeIdx (pausedPath c) (PathSample.logNorm (Real.log (1 / 300)) 1 g) t0 : ℤ) : ℝ) :=
              fun c => by
        have hnn : 0 ≤ ((regimeIdx (pausedPath c) (PathSample.logNorm (Real.log (1 / 300)) 1 g) t1
            - regimeIdx (pausedPath c) (PathSample.logNorm (Real.log (1 / 300)) 1 g) t0 : ℤ) : ℝ)
                := by
          have : regimeIdx (pausedPath c) (PathSample.logNorm (Real.log (1 / 300)) 1 g) t0
              ≤ regimeIdx (pausedPath c) (PathSample.logNorm (Real.log (1 / 300)) 1 g) t1 :=
            Int.floor_mono (pausedPath_monotone c (mul_le_mul_of_nonneg_left h01 hlam))
          exact_mod_cast Int.sub_nonneg.mpr this
        dsimp only [G]; rw [ENNReal.ofReal_add zero_le_one hnn, ENNReal.ofReal_one]
      simp_rw [hpt]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_regimeIdx_sub_eq hlam h01]
    simp_rw [hinner]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hlog : ∀ g : ℝ, PathSample.logNorm (Real.log (1 / 300)) 1 g * (t1 - t0)
        = ((t1 - t0) * (1 / 300)) * Real.exp (1 * g) := fun g => by
      unfold PathSample.logNorm; rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
    have hdt_nn : (0 : ℝ) ≤ (t1 - t0) * (1 / 300) := by linarith
    simp_rw [hlog, ENNReal.ofReal_mul hdt_nn]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint : Integrable (fun g : ℝ => Real.exp (1 * g)) (gaussianReal 0 1) := by
      refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
        ?_⟩
      rw [HasFiniteIntegral]
      have : (fun g : ℝ => ‖Real.exp (1 * g)‖ₑ) = fun g =>
        ENNReal.ofReal ((PathSample.logNorm 0 1 g) ^ 1) :=
        funext fun g => by
          rw [Real.eNorm_eq_ofReal (Real.exp_pos (1 * g)).le]
          simp only [PathSample.logNorm, pow_one, zero_add]
      rw [this]; exact logNorm_lintegral_pow_lt_top 0 1 1
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
      integral_exp_mul_gaussianReal 1,
        ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h01) (by norm_num)),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    congr 1; norm_num
  calc ∫⁻ u, unifiedSubMeasure P Q false _ ∂unifiedSubMeasure P Q true
      ≤ ∫⁻ u, ENNReal.ofReal b * G ((u.1 cr : ℝ), (u.1 cc : Cells)) ∂unifiedSubMeasure P Q true :=
        lintegral_mono hslice
    _ = ENNReal.ofReal b * ∫⁻ q, G q ∂((gaussianReal 0 1).prod (cellsLaw 1 (Measure.dirac 1))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmap]
    _ = ENNReal.ofReal ((1 + (t1 - t0) * (1 / 300) * Real.exp (1 / 2)) * b) := by
        rw [hIntG, ← ENNReal.ofReal_mul hb, mul_comm]

private theorem swFactor_le (dt : ℝ) (hdt : dt ≤ 5463 / 10000) :
    1 + dt * (1 / 300) * Real.exp (1 / 2) ≤ zToR (zScale + 400000) := by
  have he12 : Real.exp (1 / 2 : ℝ) ≤ zToR (zExpHi (zScale / 2)) := by
    have h := zExpHi_ge (x := zScale / 2) (by unfold zScale; decide)
    rwa [show zToR (zScale / 2) = 1 / 2 by unfold zToR zScale; norm_num] at h
  have he_num : zToR (zExpHi (zScale / 2)) ≤ 165 / 100 := by
    have h : zExpHi (zScale / 2) ≤ 165000000 := by decide +kernel
    unfold zToR zScale; have : (zExpHi (100000000 / 2) : ℝ) ≤ 165000000 := by exact_mod_cast h
    linarith
  have h1 : 1 + dt * (1 / 300) * Real.exp (1 / 2) ≤ 1 + (5463 / 10000) * (1 / 300)
      * (165 / 100) := by
    have : dt * (1 / 300) * Real.exp (1 / 2) ≤ (5463 / 10000) * (1 / 300) * (165 / 100) := by
      rcases le_total dt 0 with h0 | h0
      · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 (by norm_num))
          (Real.exp_pos _).le).trans (by norm_num)
      · exact mul_le_mul (mul_le_mul_of_nonneg_right hdt (by norm_num)) (he12.trans he_num)
          (Real.exp_pos _).le (by positivity)
    linarith
  have hz : zToR (zScale + 400000) = 1 + 400000 / 100000000 := by unfold zToR zScale; norm_num
  linarith

private theorem prob_pb_one_le [DecidableEq H] (dep : Deployment H R) (dx : Option (Fin R))
    {t0 t1 : Time} (h01 : t0 ≤ t1) (hspan : t1 - t0 ≤ 5463 / 10000) :
    unifiedMeasure {p : UnifiedSpace H R |
      ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender t0)
        (PathSample.hostRegime (extractHyper p.1) dep.sender t1),
        231 / 100 < (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
          + (2 / 5) * (extractHyper p.1) (.devRegimeParam dx 6 k)}
    ≤ ENNReal.ofReal (zToR (zScale + 400000)
        * zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100))) := by
  let E : ℤ → Set (UnifiedSpace H R) := fun k =>
    {p | 231 / 100 < (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
      + (2 / 5) * (extractHyper p.1) (.devRegimeParam dx 6 k)}
  have hE_m : ∀ k, MeasurableSet (E k) := fun k => by
    have hxi : Measurable fun p : UnifiedSpace H R =>
        PathSample.xiOs (extractHyper p.1) dep.sender := by
      have : (fun p : UnifiedSpace H R => PathSample.xiOs (extractHyper p.1) dep.sender)
          = fun p => (p.1 (.xiHostOs dep.sender) : ℝ) := funext fun _ => rfl
      rw [this]; exact (measurable_pi_apply (HyperCoord.xiHostOs dep.sender)).comp measurable_fst
    have hdp : Measurable fun p : UnifiedSpace H R =>
        ((extractHyper p.1) (.devRegimeParam dx 6 k) : ℝ) := by
      have : (fun p : UnifiedSpace H R => ((extractHyper p.1) (.devRegimeParam dx 6 k) : ℝ))
          = fun p => (p.1 (.devRegimeParam dx 6 k) : ℝ) := funext fun _ => rfl
      rw [this]; exact (measurable_pi_apply (HyperCoord.devRegimeParam dx 6 k)).comp measurable_fst
    exact measurableSet_lt measurable_const
      ((measurable_const.mul hxi).add (measurable_const.mul hdp))
  have hE_ind : ∀ k x₁ x₂ y, mergeUnified (isHostSwH dep.sender) (fun _ => false) (x₁, y) ∈ E k
      ↔ mergeUnified (isHostSwH dep.sender) (fun _ => false) (x₂, y) ∈ E k := fun k x₁ x₂ y => by
    simp only [E, Set.mem_ofPred_eq, PathSample.xiOs, extractHyper, extractHyperCoord, mergeUnified,
      mergePi, isHostSwH, Bool.false_eq_true, ↓reduceDIte, id_eq]
  have hE_le : ∀ k, unifiedMeasure (E k)
      ≤ ENNReal.ofReal (zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100))) := fun k => by
    have hmX : Measurable fun θ : HyperSpace H R => (θ (.xiHostOs dep.sender) : ℝ) :=
      measurable_pi_apply (HyperCoord.xiHostOs dep.sender)
    have hmY : Measurable fun θ : HyperSpace H R => (θ (.devRegimeParam dx 6 k) : ℝ) :=
      measurable_pi_apply (HyperCoord.devRegimeParam dx 6 k)
    have hX : HasLaw (fun p : UnifiedSpace H R => PathSample.xiOs (extractHyper p.1) dep.sender)
        (gaussianReal 0 1) unifiedMeasure := by
      have heq : (fun p : UnifiedSpace H R => PathSample.xiOs (extractHyper p.1) dep.sender)
          = (fun θ : HyperSpace H R => (θ (.xiHostOs dep.sender) : ℝ)) ∘ Prod.fst := rfl
      refine ⟨(hmX.comp measurable_fst).aemeasurable, ?_⟩
      unfold unifiedMeasure
      rw [heq, ← Measure.map_map hmX measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      exact (hasLaw_infinitePi_eval hyperCoordLaw (.xiHostOs dep.sender)).map_eq
    have hY : HasLaw (fun p : UnifiedSpace H R => ((extractHyper p.1) (.devRegimeParam dx 6 k) : ℝ))
        (gaussianReal 0 1) unifiedMeasure := by
      have heq : (fun p : UnifiedSpace H R => ((extractHyper p.1) (.devRegimeParam dx 6 k) : ℝ))
          = (fun θ : HyperSpace H R => (θ (.devRegimeParam dx 6 k) : ℝ)) ∘ Prod.fst := rfl
      refine ⟨(hmY.comp measurable_fst).aemeasurable, ?_⟩
      unfold unifiedMeasure
      rw [heq, ← Measure.map_map hmY measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      exact (hasLaw_infinitePi_eval hyperCoordLaw (.devRegimeParam dx 6 k)).map_eq
    have hind : IndepFun (fun p : UnifiedSpace H R => PathSample.xiOs (extractHyper p.1) dep.sender)
        (fun p => ((extractHyper p.1) (.devRegimeParam dx 6 k) : ℝ)) unifiedMeasure := by
      have h1 := indepFun_infinitePi_ne hyperCoordLaw
        (show HyperCoord.xiHostOs dep.sender ≠ HyperCoord.devRegimeParam dx 6 k by intro h; cases h)
      rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq,
        hY.map_eq]
      have hm : Measure.map (fun p : UnifiedSpace H R =>
            (PathSample.xiOs (extractHyper p.1) dep.sender,
              ((extractHyper p.1) (.devRegimeParam dx 6 k) : ℝ)))
            unifiedMeasure
          = Measure.map (fun θ : HyperSpace H R =>
            ((θ (.xiHostOs dep.sender) : ℝ), (θ (.devRegimeParam dx 6 k) : ℝ))) hyperMeasure := by
        have heq : (fun p : UnifiedSpace H R =>
              (PathSample.xiOs (extractHyper p.1) dep.sender,
                ((extractHyper p.1) (.devRegimeParam dx 6 k) : ℝ)))
            = (fun θ : HyperSpace H R =>
              ((θ (.xiHostOs dep.sender) : ℝ), (θ (.devRegimeParam dx 6 k) : ℝ))) ∘ Prod.fst := rfl
        unfold unifiedMeasure
        rw [heq, ← Measure.map_map (hmX.prodMk hmY) measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
      rw [hm]; unfold hyperMeasure
      rw [(indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable).mp h1,
        (hasLaw_infinitePi_eval hyperCoordLaw (.xiHostOs dep.sender)).map_eq,
        (hasLaw_infinitePi_eval hyperCoordLaw (.devRegimeParam dx 6 k)).map_eq]; rfl
    have hprob :=
      prob_gaussian_linear_gt hX hY hind (a := 3 / 5) (b := 2 / 5) (by norm_num) (231 / 100)
    have hcut : zToR (zDivLo (231 * (zScale / 100)) 72111100)
        ≤ (231 / 100 : ℝ) / Real.sqrt ((3 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2) := by
      have hsq : Real.sqrt ((3 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2) ≤ zToR 72111100 := by
        have h1 : (3 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2
          ≤ (zToR 72111100) ^ 2 := by unfold zToR zScale; norm_num
        exact (Real.sqrt_le_sqrt h1).trans (Real.sqrt_sq (by unfold zToR zScale; norm_num)).le
      calc zToR (zDivLo (231 * (zScale / 100)) 72111100)
          ≤ zToR (231 * (zScale / 100)) / zToR 72111100 := zDivLo_le _ (by decide)
        _ = (231 / 100 : ℝ) / zToR 72111100 := by congr 1; unfold zToR zScale; norm_num
        _ ≤ (231 / 100 : ℝ) / Real.sqrt ((3 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hsq
    exact hprob.le.trans
      ((measure_mono (Set.Ioi_subset_Ioi hcut)).trans (gaussianReal_Ioi_le_zGtailHi _))
  have hgt_nn : 0 ≤ zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100)) :=
    div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
  exact (prob_exists_hostRegime_le dep.sender h01 hE_m hE_ind hgt_nn hE_le).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (swFactor_le (t1 - t0) hspan) hgt_nn))

private theorem measurableSet_pb_ev [DecidableEq H] (dep : Deployment H R) (dx : Option (Fin R))
    {T0 T1 : UnifiedSpace H R → Time} (hT0 : Measurable T0) (hT1 : Measurable T1) :
    MeasurableSet {p : UnifiedSpace H R |
      ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (T0 p))
        (PathSample.hostRegime (extractHyper p.1) dep.sender (T1 p)),
        231 / 100 < (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
          + (2 / 5) * (extractHyper p.1) (.devRegimeParam dx 6 k)} := by
  have hm_reg_comp : ∀ {T : UnifiedSpace H R → Time}, Measurable T →
      Measurable fun p : UnifiedSpace H R =>
          PathSample.hostRegime (extractHyper p.1) dep.sender (T p) := fun {T} hT => by
    have hsw_c : Measurable fun θ : HyperSpace H R => (θ (.swHostCells dep.sender) : Cells) :=
      measurable_pi_apply (HyperCoord.swHostCells dep.sender)
    have hsw_r : Measurable fun θ : HyperSpace H R => (θ (.swHostRateG dep.sender) : ℝ) :=
      measurable_pi_apply (HyperCoord.swHostRateG dep.sender)
    have heq : (fun p : UnifiedSpace H R =>
      PathSample.hostRegime (extractHyper p.1) dep.sender (T p))
        = fun p => regimeIdx (pausedPath (p.1 (.swHostCells dep.sender)))
            (PathSample.logNorm (Real.log (1 / 300)) 1 (p.1 (.swHostRateG dep.sender))) (T p) :=
      funext fun p => by
        simp only [PathSample.hostRegime, PathSample.hostSwRate, extractHyper, extractHyperCoord,
          id_eq]
    rw [heq]
    exact (measurable_regimeIdx_uncurry (sw :=
      fun θ : HyperSpace H R => pausedPath (θ (.swHostCells dep.sender)))
      (lamSw := fun θ => PathSample.logNorm (Real.log (1 / 300)) 1 (θ (.swHostRateG dep.sender)))
      (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp hsw_c)
      (fun _ u => pausedPath_rightContinuous _ u)
      ((lp_measurable_logNorm _ _).comp hsw_r)).comp (measurable_fst.prodMk hT)
  have heq : {p : UnifiedSpace H R |
        ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (T0 p))
          (PathSample.hostRegime (extractHyper p.1) dep.sender (T1 p)),
          231 / 100 < (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
            + (2 / 5) * (extractHyper p.1) (.devRegimeParam dx 6 k)}
      = ⋃ k : ℤ, ({p | PathSample.hostRegime (extractHyper p.1) dep.sender (T0 p) ≤ k}
          ∩ {p | k ≤ PathSample.hostRegime (extractHyper p.1) dep.sender (T1 p)}
          ∩ {p | 231 / 100 < (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
            + (2 / 5) * (extractHyper p.1) (.devRegimeParam dx 6 k)}) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Icc]
  rw [heq]; refine MeasurableSet.iUnion fun k =>
    ((measurableSet_le (hm_reg_comp hT0) measurable_const).inter
      (measurableSet_le measurable_const (hm_reg_comp hT1))).inter ?_
  have hxi : Measurable fun p : UnifiedSpace H R =>
      PathSample.xiOs (extractHyper p.1) dep.sender := by
    have : (fun p : UnifiedSpace H R => PathSample.xiOs (extractHyper p.1) dep.sender)
        = fun p => (p.1 (.xiHostOs dep.sender) : ℝ) := funext fun _ => rfl
    rw [this]; exact (measurable_pi_apply (HyperCoord.xiHostOs dep.sender)).comp measurable_fst
  have hdp : Measurable fun p : UnifiedSpace H R =>
      ((extractHyper p.1) (.devRegimeParam dx 6 k) : ℝ) := by
    have : (fun p : UnifiedSpace H R => ((extractHyper p.1) (.devRegimeParam dx 6 k) : ℝ))
        = fun p => (p.1 (.devRegimeParam dx 6 k) : ℝ) := funext fun _ => rfl
    rw [this]; exact (measurable_pi_apply (HyperCoord.devRegimeParam dx 6 k)).comp measurable_fst
  exact measurableSet_lt measurable_const
    ((measurable_const.mul hxi).add (measurable_const.mul hdp))

private theorem prob_pb_slice_le [DecidableEq H] (dep : Deployment H R) (dx : Option (Fin R))
    (T0 T1 : UnifiedSpace H R → Time) (hT0 : Measurable T0) (hT1 : Measurable T1)
    (hT0_cs : ∀ x y₁ y₂, T0 (mergeUnified isClockStartH isClockStartD (x, y₁))
      = T0 (mergeUnified isClockStartH isClockStartD (x, y₂)))
    (hT1_cs : ∀ x y₁ y₂, T1 (mergeUnified isClockStartH isClockStartD (x, y₁))
      = T1 (mergeUnified isClockStartH isClockStartD (x, y₂)))
    (hspan : ∀ p, T0 p ≤ T1 p ∧ T1 p - T0 p ≤ 5463 / 10000) :
    unifiedMeasure {p : UnifiedSpace H R |
      ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (T0 p))
        (PathSample.hostRegime (extractHyper p.1) dep.sender (T1 p)),
        231 / 100 < (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
          + (2 / 5) * (extractHyper p.1) (.devRegimeParam dx 6 k)}
    ≤ ENNReal.ofReal (zToR (zScale + 400000)
      * zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100))) :=
  measure_of_isClockStart_slice (measurableSet_pb_ev dep dx hT0 hT1)
    (fun p => (T0 p, T1 p))
    (fun x y₁ y₂ => Prod.ext (hT0_cs x y₁ y₂) (hT1_cs x y₁ y₂))
    (fun q => q.1 ≤ q.2 ∧ q.2 - q.1 ≤ 5463 / 10000)
    (fun q => {p | ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender q.1)
      (PathSample.hostRegime (extractHyper p.1) dep.sender q.2),
      231 / 100 < (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
        + (2 / 5) * (extractHyper p.1) (.devRegimeParam dx 6 k)})
    (fun q _ => measurableSet_pb_ev dep dx measurable_const measurable_const)
    (fun q _ x₁ x₂ y => by
      simp only [Set.mem_ofPred_eq, (isClockStart_indep_dist dep x₁ x₂ y).2.2.1,
        (isClockStart_indep_dist dep x₁ x₂ y).2.2.2.1,
          (isClockStart_indep_dist dep x₁ x₂ y).2.2.2.2.1])
    (fun p hp => ⟨hspan p, hp⟩)
    (fun q hq => prob_pb_one_le dep dx hq.1 hq.2)

theorem prob_not_PbOk_le [DecidableEq H] {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (m : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R | ¬ PbOk dep r p m} ≤ ENNReal.ofReal (zToR pPbZ) := by
  set Bs := dep.devBlockSize (some (dep.device r)); set Bc := dep.devBlockSize none
  let Ts0 : UnifiedSpace H R → Time :=
    fun p => PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r ((20 * m - 130) * Bs)
  let Ts1 : UnifiedSpace H R → Time :=
    fun p => PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r ((20 * m + 19) * Bs)
  let Tc0 : UnifiedSpace H R → Time :=
    fun p =>
    PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((capIdx0 dep r p (20 * m) - 133)
    * Bc)
  let Tc1 : UnifiedSpace H R → Time :=
    fun p =>
    PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((capIdx0 dep r p (20 * m) + 23)
    * Bc)
  have hspan_s : ∀ p : UnifiedSpace H R, Ts0 p ≤ Ts1 p ∧ Ts1 p - Ts0 p ≤ 5463 / 10000 := fun p => by
    have hle : ((20 * m - 130) * Bs : ℕ) ≤ (20 * m + 19) * Bs := Nat.mul_le_mul_right Bs (by omega)
    have hleR : (((20 * m - 130) * Bs : ℕ) : ℝ) ≤ (((20 * m + 19) * Bs : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    have hsub := devTimeOf_sub_le_ge (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r))
      (div_le_div_of_nonneg_right hleR dep.rate_pos.le)
    refine ⟨by
      have h1 : Real.exp (-maxClockLogRate)
          * ((((20 * m + 19) * Bs : ℕ) : ℝ) / dep.rate - (((20 * m - 130) * Bs : ℕ) : ℝ) / dep.rate)
          ≤ Ts1 p - Ts0 p := hsub.1
      have hnn : (0 : ℝ) ≤ Real.exp (-maxClockLogRate)
          * ((((20 * m + 19) * Bs : ℕ) : ℝ) / dep.rate
            - (((20 * m - 130) * Bs : ℕ) : ℝ) / dep.rate) :=
        mul_nonneg (Real.exp_pos (-maxClockLogRate)).le
          (sub_nonneg.mpr (div_le_div_of_nonneg_right hleR dep.rate_pos.le))
      linarith only [h1, hnn], ?_⟩
    have hdiff : (((20 * m + 19) * Bs : ℕ) : ℝ) / dep.rate
      - (((20 * m - 130) * Bs : ℕ) : ℝ) / dep.rate
        ≤ 149 * (7 / 2000) := by
      rw [← sub_div, ← Nat.cast_sub hle, ← Nat.sub_mul, Nat.cast_mul, mul_div_assoc]
      have h1 : ((20 * m + 19 - (20 * m - 130) : ℕ) : ℝ) ≤ 149 := by exact_mod_cast (show 20 * m
        + 19 - (20 * m - 130) ≤ 149 by omega)
      exact mul_le_mul h1 (hC.houtDur_hi r) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
        (by norm_num)
    have hek : Real.exp maxClockLogRate ≤ 100050039 / 100000000 := by
      have := exp_emk_bounds.2.1; rw [certChecks.2.2.2.1] at this; unfold zToR zScale at this
      linarith only [this]
    have h2 : Ts1 p - Ts0 p ≤ 100050039 / 100000000 * (149 * (7 / 2000)) :=
      hsub.2.trans
        (mul_le_mul hek hdiff (sub_nonneg.mpr (div_le_div_of_nonneg_right hleR dep.rate_pos.le))
        (by norm_num))
    linarith only [h2]
  have hspan_c : ∀ p : UnifiedSpace H R, Tc0 p ≤ Tc1 p ∧ Tc1 p - Tc0 p ≤ 5463 / 10000 := fun p => by
    set c0 := capIdx0 dep r p (20 * m)
    have hle : (c0 - 133) * Bc ≤ (c0 + 23) * Bc := Nat.mul_le_mul_right Bc (by omega)
    have hleR : (((c0 - 133) * Bc : ℕ) : ℝ) ≤ (((c0 + 23) * Bc : ℕ) : ℝ) := Nat.cast_le.mpr hle
    have hsub := devTimeOf_sub_le_ge (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep none 0 (div_le_div_of_nonneg_right hleR dep.rate_pos.le)
    refine ⟨by
      have h1 : Real.exp (-maxClockLogRate)
          * ((((c0 + 23) * Bc : ℕ) : ℝ) / dep.rate - (((c0 - 133) * Bc : ℕ) : ℝ) / dep.rate)
          ≤ Tc1 p - Tc0 p := hsub.1
      have hnn : (0 : ℝ) ≤ Real.exp (-maxClockLogRate)
          * ((((c0 + 23) * Bc : ℕ) : ℝ) / dep.rate - (((c0 - 133) * Bc : ℕ) : ℝ) / dep.rate) :=
        mul_nonneg (Real.exp_pos (-maxClockLogRate)).le
          (sub_nonneg.mpr (div_le_div_of_nonneg_right hleR dep.rate_pos.le))
      linarith only [h1, hnn], ?_⟩
    have hdiff : (((c0 + 23) * Bc : ℕ) : ℝ) / dep.rate - (((c0 - 133) * Bc : ℕ) : ℝ) / dep.rate
        ≤ 156 * (7 / 2000) := by
      rw [← sub_div, ← Nat.cast_sub hle, ← Nat.sub_mul, Nat.cast_mul, mul_div_assoc]
      have h1 : ((c0 + 23 - (c0 - 133) : ℕ) : ℝ) ≤ 156 := by exact_mod_cast (show c0 + 23
        - (c0 - 133) ≤ 156 by omega)
      exact mul_le_mul h1 hC.hcapDur_hi (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
        (by norm_num)
    have hek : Real.exp maxClockLogRate ≤ 100050039 / 100000000 := by
      have := exp_emk_bounds.2.1; rw [certChecks.2.2.2.1] at this; unfold zToR zScale at this
      linarith only [this]
    have h2 : Tc1 p - Tc0 p ≤ 100050039 / 100000000 * (156 * (7 / 2000)) :=
      hsub.2.trans
        (mul_le_mul hek hdiff (sub_nonneg.mpr (div_le_div_of_nonneg_right hleR dep.rate_pos.le))
        (by norm_num))
    linarith only [h2]
  have hsub : {p : UnifiedSpace H R | ¬ PbOk dep r p m}
      ⊆ {p | ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (Ts0 p))
            (PathSample.hostRegime (extractHyper p.1) dep.sender (Ts1 p)),
            231 / 100 < (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
              + (2 / 5) * (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6 k)}
        ∪ {p | ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (Tc0 p))
            (PathSample.hostRegime (extractHyper p.1) dep.sender (Tc1 p)),
            231 / 100 < (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
              + (2 / 5) * (extractHyper p.1) (.devRegimeParam none 6 k)} := fun p hp => by
    unfold PbOk at hp; dsimp only at hp; push Not at hp
    by_cases h1 : ∀ j ∈ Finset.Icc (20 * m - 130) (20 * m + 19),
        (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
          + (2 / 5) * (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6
              (PathSample.hostRegime (extractHyper p.1) dep.sender
                (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * Bs)))) ≤ 231 / 100
    · obtain ⟨j, hj, hgt⟩ := hp h1; right
      have hjm := Finset.mem_Icc.mp hj
      have hreg_mono : ∀ {a b : Time}, a ≤ b → PathSample.hostRegime (extractHyper p.1) dep.sender a
          ≤ PathSample.hostRegime (extractHyper p.1) dep.sender b := fun hab =>
        Int.floor_mono ((extractRegular p.1 p.2).swHost_mono dep.sender
          (mul_le_mul_of_nonneg_left hab (PathSample.logNorm_pos _ _ _).le))
      have ht_lo := (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep).monotone (Nat.mul_le_mul_right Bc hjm.1)
      have ht_hi := (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep).monotone (Nat.mul_le_mul_right Bc hjm.2)
      exact ⟨_, Finset.mem_Icc.mpr ⟨hreg_mono ht_lo, hreg_mono ht_hi⟩, hgt⟩
    · push Not at h1; obtain ⟨j, hj, hgt⟩ := h1; left
      have hjm := Finset.mem_Icc.mp hj
      have hreg_mono : ∀ {a b : Time}, a ≤ b → PathSample.hostRegime (extractHyper p.1) dep.sender a
          ≤ PathSample.hostRegime (extractHyper p.1) dep.sender b := fun hab =>
        Int.floor_mono ((extractRegular p.1 p.2).swHost_mono dep.sender
          (mul_le_mul_of_nonneg_left hab (PathSample.logNorm_pos _ _ _).le))
      have ht_lo := (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep r).monotone (Nat.mul_le_mul_right Bs hjm.1)
      have ht_hi := (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep r).monotone (Nat.mul_le_mul_right Bs hjm.2)
      exact ⟨_, Finset.mem_Icc.mpr ⟨hreg_mono ht_lo, hreg_mono ht_hi⟩, hgt⟩
  have hP1 :=
    prob_pb_slice_le dep (some (dep.device r)) Ts0 Ts1 (measurable_outAt dep r _)
    (measurable_outAt dep r _)
    (fun x y₁ y₂ => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.1 r _)
    (fun x y₁ y₂ => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.1 r _) hspan_s
  have hP2 := prob_pb_slice_le dep none Tc0 Tc1
    (measurable_nat_comp (fun c => measurable_captureAt dep ((c - 133)
      * Bc)) (measurable_capIdx0 dep r (20 * m)))
    (measurable_nat_comp (fun c => measurable_captureAt dep ((c + 23)
      * Bc)) (measurable_capIdx0 dep r (20 * m)))
    (fun x y₁ y₂ => by dsimp only [Tc0]; rw [(isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r (20
      * m),
      (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _])
    (fun x y₁ y₂ => by dsimp only [Tc1]; rw [(isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r (20
      * m),
      (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _]) hspan_c
  have hgt_nn : 0 ≤ zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100)) :=
    div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
  have hfac_nn : 0 ≤ zToR (zScale + 400000) := by unfold zToR zScale; norm_num
  refine ((measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hP1 hP2))).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hfac_nn hgt_nn) (mul_nonneg hfac_nn hgt_nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  have heq : zToR (zScale + 400000) * zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100))
        + zToR (zScale + 400000) * zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100))
      = zToR (2 * (zScale + 400000))
          * zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100)) := by
    rw [show zToR (2 * (zScale + 400000)) = 2
      * zToR (zScale + 400000) by unfold zToR zScale; norm_num]; ring
  rw [heq]; unfold pPbZ; exact zMulHi_ge _ _

end EventBoundsPart2

section EventBoundsTgt

open Unisono.Spec.GenerativeWorld
    (Cells cellsLaw pausedPath pausedPath_monotone pausedPath_rightContinuous)
open Unisono.Spec.StreamingWorld (smoothBand)

theorem zToR_add (a b : ℤ) : zToR (a + b) = zToR a + zToR b := by
  unfold zToR; rw [Int.cast_add, add_div]
private theorem zToR_neg (a : ℤ) : zToR (-a) = -zToR a := by
  unfold zToR; rw [Int.cast_neg, neg_div]
theorem zToR_mul_int (k a : ℤ) : zToR (k * a) = (k : ℝ) * zToR a := by
  unfold zToR; rw [Int.cast_mul, mul_div_assoc]

def pLoTgtZ (L : ℤ) : ℤ :=
  let l20 := zLogHi (20 * L)
  let b0 := zGtailHi (zDivLo (-(l20 + lipMarginZ)) (7 * zScale / 20))
  let bInf := zGtailHi (zDivLo (-(l20 + lipMarginZ + zScale / 2)) (7 * zScale / 20))
  let fG (g : ℤ) : ℤ :=
    zGtailHi (zDivLo (-(l20 + lipMarginZ + (zSigmoidHi g + 1) / 2)) (7 * zScale / 20))
  (b0 + zAbelPos fG cutsG1Z bInf + 1) / 2

def isTgtOutH : HyperCoord H R → Bool
  | .swTargetCells | .swTargetRateG | .targetModTimeG => true
  | _ => false

private theorem gaussianReal_Iio_neg (a : ℝ) :
    gaussianReal 0 1 (Set.Iio (-a)) = gaussianReal 0 1 (Set.Ioi a) := by
  have h1 := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1); rw [neg_zero] at h1
  conv_lhs => rw [← h1]
  rw [Measure.map_apply measurable_neg measurableSet_Iio]
  congr 1; ext x; simp

private theorem tgtCuts_check :
    ∀ c ∈ (0 :: cutsQZ), 0 ≤ c ∧ c / 2 ≤ 16 * zScale
      ∧ 0 < 20 * (lBaseZ + (zExpHi (c / 2) + 1999) / 2000)
      ∧ 20 * (lBaseZ + (zExpHi (c / 2) + 1999) / 2000) ≤ zExpLo (8 * zScale)
      ∧ let L := lBaseZ + (zExpHi (c / 2) + 1999) / 2000
        let l20 := zLogHi (20 * L)
        zGtailHi (zDivLo (-(l20 + lipMarginZ)) (7 * zScale / 20))
          ≤ zAbelPos (fun g => zGtailHi (zDivLo (-(l20 + lipMarginZ + (zSigmoidHi g + 1) / 2))
            (7 * zScale / 20))) cutsG1Z
            (zGtailHi (zDivLo (-(l20 + lipMarginZ + zScale / 2)) (7 * zScale / 20))) := by
  decide +kernel

private theorem pLoTgtZ_nonneg (L : ℤ) : 0 ≤ pLoTgtZ L := by
  unfold pLoTgtZ
  have h1 := zGtailHi_nonneg (zDivLo (-(zLogHi (20 * L) + lipMarginZ)) (7 * zScale / 20))
  have h2 := zAbelPos_nonneg
    (f :=
      fun g =>
      zGtailHi (zDivLo (-(zLogHi (20 * L) + lipMarginZ + (zSigmoidHi g + 1) / 2)) (7
      * zScale / 20)))
    (cuts := cutsG1Z) (M :=
      zGtailHi (zDivLo (-(zLogHi (20 * L) + lipMarginZ + zScale / 2)) (7 * zScale / 20)))
    (fun _ => zGtailHi_nonneg _) (zGtailHi_nonneg _)
  exact Int.ediv_nonneg (by linarith) (by norm_num)

private theorem prob_tgt_lo_inner {τ : ℝ} (hτ : 0 < τ) (t0 : Time)
    (hm_sb : Measurable fun w : ℝ≥0 → ℝ => scaledBand 1 τ (stationaryPath 1 1 w) t0)
    {c : ℤ} (hc : c ∈ (0 :: cutsQZ)) {M : ℝ} (hMc : M ≤ zToR c) :
    (((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (stationaryLaw 1 1)))
      {z : ℝ × (ℝ × (ℝ≥0 → ℝ)) |
        4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * z.1
          + (1 / 2) * sigmoid z.2.1 * scaledBand 1 τ (stationaryPath 1 1 z.2.2) t0
            - zToR lipMarginZ)
          < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)}).toReal
    ≤ zToR (pLoTgtZ (lBaseZ + (zExpHi (c / 2) + 1999) / 2000)) := by
  set μ3 := (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (stationaryLaw 1 1))
  obtain ⟨hc0, hc16, h20L_pos, h20L_hi, hb0_le_A⟩ := tgtCuts_check c hc
  set L : ℤ := lBaseZ + (zExpHi (c / 2) + 1999) / 2000
  set l20 : ℤ := zLogHi (20 * L)
  set b0 : ℤ := zGtailHi (zDivLo (-(l20 + lipMarginZ)) (7 * zScale / 20))
  set bInf : ℤ := zGtailHi (zDivLo (-(l20 + lipMarginZ + zScale / 2)) (7 * zScale / 20))
  set fG : ℤ → ℤ :=
    fun g => zGtailHi (zDivLo (-(l20 + lipMarginZ + (zSigmoidHi g + 1) / 2)) (7 * zScale / 20))
  have hM4 : ¬ (4 < M) := by
    have hc4 : c ≤ 4 * zScale := by
      have : ∀ x ∈ (0 :: cutsQZ), x ≤ 4 * zScale := by decide +kernel
      exact this c hc
    have : zToR c ≤ 4 := by
      unfold zToR; rw [div_le_iff₀ zScale_pos_real]; exact_mod_cast hc4
    linarith
  have hL_ge : zToR lBaseZ + (1 / 2000) * Real.exp (M / 2) ≤ zToR L := by
    have h1 : M / 2 ≤ zToR (c / 2) := by
      have hc_even : zToR c / 2 = zToR (c / 2) := by
        have hev : ∀ x ∈ (0 :: cutsQZ), 2 * (x / 2) = x := by decide +kernel
        unfold zToR; rw [div_div, mul_comm (zScale : ℝ) 2, ← div_div]
        have h2 : (2 : ℝ) * ((c / 2 : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast hev c hc
        have hdiv : (c : ℝ) / 2 = ((c / 2 : ℤ) : ℝ) := by linarith
        rw [hdiv]
      linarith
    have h2 : Real.exp (M / 2) ≤ zToR (zExpHi (c / 2)) :=
      (Real.exp_le_exp.mpr h1).trans (zExpHi_ge hc16)
    have h3 : zToR (zExpHi (c / 2)) / 2000 ≤ zToR ((zExpHi (c / 2) + 1999) / 2000) := by
      have hq : zExpHi (c / 2) ≤ 2000 * ((zExpHi (c / 2) + 1999) / 2000) := by omega
      have hqR : (zExpHi (c / 2) : ℝ) ≤ 2000
        * (((zExpHi (c / 2) + 1999) / 2000 : ℤ) : ℝ) := by exact_mod_cast hq
      unfold zToR; rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith) zScale_pos_real.le
    have hL_eq : zToR L = zToR lBaseZ + zToR ((zExpHi (c / 2) + 1999) / 2000) := zToR_add _ _
    linarith only [h2, h3, hL_eq]
  have hlog20 : Real.log (20 * zToR L) ≤ zToR l20 := by
    have h1 := zLogHi_ge h20L_pos h20L_hi
    rwa [zToR_mul_int 20 L, show ((20 : ℤ) : ℝ) = 20 by norm_num] at h1
  have hL_pos : 0 < zToR L := by
    have : 0 < zToR (20 * L) := div_pos (by exact_mod_cast h20L_pos) zScale_pos_real
    rw [zToR_mul_int 20 L, show ((20 : ℤ) : ℝ) = 20 by norm_num] at this; linarith only [this]
  have hslice_3 : μ3 {z : ℝ × (ℝ × (ℝ≥0 → ℝ)) |
        4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * z.1
          + (1 / 2) * sigmoid z.2.1 * scaledBand 1 τ (stationaryPath 1 1 z.2.2) t0
            - zToR lipMarginZ)
          < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)}
      ≤ ENNReal.ofReal (zToR (pLoTgtZ L)) := by
    let E3 : Set (ℝ × (ℝ × (ℝ≥0 → ℝ))) :=
      {z | (1 / 20 : ℝ) * Real.exp ((7 / 20) * z.1
        + (1 / 2) * sigmoid z.2.1 * scaledBand 1 τ (stationaryPath 1 1 z.2.2) t0 - zToR lipMarginZ)
          < zToR L}
    have hm_E3 : MeasurableSet E3 :=
      measurableSet_lt (measurable_const.mul (Real.continuous_exp.measurable.comp
      (((measurable_const.mul measurable_fst).add
        ((measurable_const.mul (continuous_sigmoid.measurable.comp
        (measurable_fst.comp measurable_snd))).mul
          (hm_sb.comp (measurable_snd.comp measurable_snd)))).sub
        measurable_const))) measurable_const
    have hsub3 : {z : ℝ × (ℝ × (ℝ≥0 → ℝ)) |
          4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * z.1
            + (1 / 2) * sigmoid z.2.1 * scaledBand 1 τ (stationaryPath 1 1 z.2.2) t0
              - zToR lipMarginZ)
            < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)} ⊆ E3 := fun z hz => by
      rcases hz with h | h; exact absurd h hM4; exact lt_of_lt_of_le h hL_ge
    refine (measure_mono hsub3).trans ?_
    rw [Measure.prod_apply_symm hm_E3]
    have hZ0 : ∀ q : ℝ × (ℝ≥0 → ℝ),
        gaussianReal 0 1 {z0 | (z0, q) ∈ E3}
        ≤ if 0 ≤ scaledBand 1 τ (stationaryPath 1 1 q.2) t0 then ENNReal.ofReal (zToR b0)
          else gaussianReal 0 1 (Set.Ioi (-(zToR l20 + zToR lipMarginZ + (1 / 2)
              * sigmoid q.1) / (7 / 20))) := fun q => by
      set Gv := scaledBand 1 τ (stationaryPath 1 1 q.2) t0
      set amp := (1 / 2 : ℝ) * sigmoid q.1
      have hamp0 : 0 ≤ amp := mul_nonneg (by norm_num) (sigmoid_pos _).le
      have hpre0 : {z0 : ℝ | (z0, q) ∈ E3}
          = Set.Iio ((Real.log (20 * zToR L) + zToR lipMarginZ - amp * Gv) / (7 / 20)) := by
        ext z0; simp only [E3, Set.mem_ofPred_eq, Set.mem_Iio]
        rw [show (1 / 20 : ℝ) * Real.exp ((7 / 20) * z0 + amp * Gv - zToR lipMarginZ) < zToR L
          ↔ Real.exp ((7 / 20) * z0 + amp * Gv - zToR lipMarginZ) < 20 * zToR L by
            constructor <;> intro h <;> linarith only [h]]
        rw [← Real.lt_log_iff_exp_lt (by linarith only [hL_pos])]
        constructor <;> intro h <;> linarith only [h]
      rw [hpre0, show (Real.log (20 * zToR L) + zToR lipMarginZ - amp * Gv) / (7 / 20)
          = -(-(Real.log (20 * zToR L) + zToR lipMarginZ - amp * Gv) / (7 / 20)) by ring,
        gaussianReal_Iio_neg]
      split_ifs with hGv
      · have hcut : zToR (zDivLo (-(l20 + lipMarginZ)) (7 * zScale / 20))
            ≤ -(Real.log (20 * zToR L) + zToR lipMarginZ - amp * Gv) / (7 / 20) := by
          have h1 := zDivLo_le (-(l20 + lipMarginZ)) (show 0 < 7
            * zScale / 20 by unfold zScale; decide)
          rw [zToR_neg, zToR_add, show zToR (7 * zScale / 20)
            = 7 / 20 by unfold zToR zScale; norm_num] at h1
          have h2 : -(zToR l20 + zToR lipMarginZ) ≤ -(Real.log (20 * zToR L) + zToR lipMarginZ - amp
              * Gv) := by
            linarith only [hlog20, mul_nonneg hamp0 hGv]
          exact h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))
        exact (measure_mono (Set.Ioi_subset_Ioi hcut)).trans (gaussianReal_Ioi_le_zGtailHi _)
      · have hGv_ge : -1 ≤ Gv := (abs_le.mp (abs_scaledBand_le zero_le_one hτ _ _)).1
        have hcut : -(zToR l20 + zToR lipMarginZ + amp) / (7 / 20)
            ≤ -(Real.log (20 * zToR L) + zToR lipMarginZ - amp * Gv) / (7 / 20) :=
          div_le_div_of_nonneg_right (by nlinarith only [hlog20, hamp0, hGv_ge]) (by norm_num)
        exact measure_mono (Set.Ioi_subset_Ioi hcut)
    have hIntZ1 : ∫⁻ g : ℝ,
      gaussianReal 0 1 (Set.Ioi (-(zToR l20 + zToR lipMarginZ + (1 / 2) * sigmoid g) / (7 / 20)))
          ∂gaussianReal 0 1
        ≤ ENNReal.ofReal (zToR (zAbelPos fG cutsG1Z bInf)) := by
      let h1 : ℝ → ℝ := fun g =>
        (gaussianReal 0 1 (Set.Ioi (-(zToR l20 + zToR lipMarginZ + (1 / 2)
          * sigmoid g) / (7 / 20)))).toReal
      have heq1 : (fun g : ℝ => gaussianReal 0 1 (Set.Ioi (-(zToR l20 + zToR lipMarginZ + (1 / 2)
        * sigmoid g) / (7 / 20))))
          = fun g => ENNReal.ofReal (h1 g) :=
        funext fun g => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [heq1]
      have hpt_g : ∀ c ∈ (0 :: cutsG1Z), ∀ g ≤ zToR c, h1 g ≤ zToR (fG c) := fun c hc g hg => by
        have hsig : (1 / 2 : ℝ) * sigmoid g ≤ zToR ((zSigmoidHi c + 1) / 2) := by
          have hs1 : sigmoid g ≤ sigmoid (zToR c) := lp_sigmoid_mono hg
          have hs2 : sigmoid (zToR c) ≤ zToR (zSigmoidHi c) := zSigmoidHi_ge c
          have hs3 : zToR (zSigmoidHi c) / 2 ≤ zToR ((zSigmoidHi c + 1) / 2) := by
            have hq : zSigmoidHi c ≤ 2 * ((zSigmoidHi c + 1) / 2) := by omega
            have hqR : (zSigmoidHi c : ℝ) ≤ 2
              * (((zSigmoidHi c + 1) / 2 : ℤ) : ℝ) := by exact_mod_cast hq
            unfold zToR; rw [div_right_comm]
            exact div_le_div_of_nonneg_right (by linarith only [hqR]) zScale_pos_real.le
          linarith only [hs1, hs2, hs3]
        have hcut : zToR (zDivLo (-(l20 + lipMarginZ + (zSigmoidHi c + 1) / 2)) (7 * zScale / 20))
            ≤ -(zToR l20 + zToR lipMarginZ + (1 / 2) * sigmoid g) / (7 / 20) := by
          have hdiv := zDivLo_le (-(l20 + lipMarginZ + (zSigmoidHi c + 1) / 2))
            (show 0 < 7 * zScale / 20 by unfold zScale; decide)
          rw [zToR_neg, zToR_add, zToR_add, show zToR (7 * zScale / 20)
            = 7 / 20 by unfold zToR zScale; norm_num] at hdiv
          exact hdiv.trans (div_le_div_of_nonneg_right (by linarith only [hsig]) (by norm_num))
        have hm := (measure_mono (Set.Ioi_subset_Ioi hcut)).trans (gaussianReal_Ioi_le_zGtailHi _)
        have hnn : 0 ≤ zToR (fG c) :=
          div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans
          (by rw [ENNReal.toReal_ofReal hnn])
      have hM_g : ∀ g : ℝ, h1 g ≤ zToR bInf := fun g => by
        have hcut : zToR (zDivLo (-(l20 + lipMarginZ + zScale / 2)) (7 * zScale / 20))
            ≤ -(zToR l20 + zToR lipMarginZ + (1 / 2) * sigmoid g) / (7 / 20) := by
          have hdiv := zDivLo_le (-(l20 + lipMarginZ + zScale / 2))
            (show 0 < 7 * zScale / 20 by unfold zScale; decide)
          rw [zToR_neg, zToR_add, zToR_add,
            show zToR (zScale / 2) = 1 / 2 by unfold zToR zScale; norm_num,
            show zToR (7 * zScale / 20) = 7 / 20 by unfold zToR zScale; norm_num] at hdiv
          have hs := sigmoid_lt_one g
          exact hdiv.trans (div_le_div_of_nonneg_right (by linarith only [hs]) (by norm_num))
        have hm := (measure_mono (Set.Ioi_subset_Ioi hcut)).trans (gaussianReal_Ioi_le_zGtailHi _)
        have hnn : 0 ≤ zToR bInf :=
          div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans
          (by rw [ENNReal.toReal_ofReal hnn])
      exact lintegral_gaussian_le_zAbelPos (by decide +kernel) (by decide +kernel)
        (fun _ => zGtailHi_nonneg _)
        (fun g hg => hpt_g 0 List.mem_cons_self g (by rwa [show zToR 0 = 0 by unfold zToR; simp]))
        (fun c hc => hpt_g c (List.mem_cons_of_mem _ hc)) hM_g
    have hm_rhs : Measurable fun q : ℝ × (ℝ≥0 → ℝ) =>
        if 0 ≤ scaledBand 1 τ (stationaryPath 1 1 q.2) t0 then ENNReal.ofReal (zToR b0)
        else gaussianReal 0 1 (Set.Ioi (-(zToR l20 + zToR lipMarginZ + (1 / 2)
            * sigmoid q.1) / (7 / 20))) := by
      have hmono_g : Monotone fun g : ℝ =>
          gaussianReal 0 1 (Set.Ioi (-(zToR l20 + zToR lipMarginZ + (1 / 2)
            * sigmoid g) / (7 / 20))) :=
        fun a b hab => measure_mono (Set.Ioi_subset_Ioi (div_le_div_of_nonneg_right
          (by linarith only [lp_sigmoid_mono hab]) (by norm_num)))
      exact Measurable.ite (measurableSet_le measurable_const (hm_sb.comp measurable_snd))
        measurable_const (hmono_g.measurable.comp measurable_fst)
    set A : ℤ := zAbelPos fG cutsG1Z bInf
    have hA_nn : 0 ≤ zToR A :=
      div_nonneg (by exact_mod_cast zAbelPos_nonneg (fun _ =>
      zGtailHi_nonneg _) (zGtailHi_nonneg _)) zScale_pos_real.le
    have hb0_nn : 0 ≤ zToR b0 := div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
    have hb0_le_AR : zToR b0 ≤ zToR A :=
      div_le_div_of_nonneg_right (by exact_mod_cast hb0_le_A) zScale_pos_real.le
    set pNeg := stationaryLaw 1 1 {w | scaledBand 1 τ (stationaryPath 1 1 w) t0 < 0}
    have hpNeg_le : pNeg ≤ 1 / 2 := stationaryLaw_scaledBand_neg_le_half hτ t0
    have hpPos_eq : stationaryLaw 1 1 {w | 0 ≤ scaledBand 1 τ (stationaryPath 1 1 w) t0} = 1
        - pNeg := by
      have hcompl : {w | 0 ≤ scaledBand 1 τ (stationaryPath 1 1 w) t0}
          = ({w | scaledBand 1 τ (stationaryPath 1 1 w) t0 < 0})ᶜ := by ext w; simp
      rw [hcompl, prob_compl_eq_one_sub (measurableSet_lt hm_sb measurable_const)]
    calc ∫⁻ q, gaussianReal 0 1 {z0 | (z0, q) ∈ E3} ∂((gaussianReal 0 1).prod (stationaryLaw 1 1))
        ≤ ∫⁻ q, (if 0 ≤ scaledBand 1 τ (stationaryPath 1 1 q.2) t0 then ENNReal.ofReal (zToR b0)
            else gaussianReal 0 1 (Set.Ioi (-(zToR l20 + zToR lipMarginZ + (1 / 2)
              * sigmoid q.1) / (7 / 20))))
            ∂((gaussianReal 0 1).prod (stationaryLaw 1 1)) := lintegral_mono hZ0
      _ = ∫⁻ w, ∫⁻ g, (if 0 ≤ scaledBand 1 τ (stationaryPath 1 1 w) t0 then ENNReal.ofReal (zToR b0)
            else gaussianReal 0 1 (Set.Ioi (-(zToR l20 + zToR lipMarginZ + (1 / 2)
              * sigmoid g) / (7 / 20))))
            ∂gaussianReal 0 1 ∂stationaryLaw 1 1 := by
          rw [MeasureTheory.lintegral_prod _ hm_rhs.aemeasurable,
            MeasureTheory.lintegral_lintegral_swap hm_rhs.aemeasurable]
      _ ≤ ∫⁻ w, (if 0 ≤ scaledBand 1 τ (stationaryPath 1 1 w) t0 then ENNReal.ofReal (zToR b0)
            else ENNReal.ofReal (zToR A)) ∂stationaryLaw 1 1 := lintegral_mono fun w => by
          split_ifs
          · rw [lintegral_const, measure_univ, mul_one]
          · exact hIntZ1
      _ = ENNReal.ofReal (zToR b0) * (1 - pNeg) + ENNReal.ofReal (zToR A) * pNeg := by
          have hsp : (fun w : ℝ≥0 → ℝ => if 0
            ≤ scaledBand 1 τ (stationaryPath 1 1 w) t0 then ENNReal.ofReal (zToR b0)
                else ENNReal.ofReal (zToR A))
              = fun w => {w | 0
                ≤ scaledBand 1 τ (stationaryPath 1 1 w) t0}.indicator (fun _ =>
                ENNReal.ofReal (zToR b0)) w
                + {w | scaledBand 1 τ (stationaryPath 1 1 w) t0
                    < 0}.indicator (fun _ => ENNReal.ofReal (zToR A)) w := by
            funext w; by_cases h : 0 ≤ scaledBand 1 τ (stationaryPath 1 1 w) t0
            · simp [h, not_lt.mpr h]
            · simp [h, lt_of_not_ge h]
          rw [hsp,
            lintegral_add_left
            (measurable_const.indicator (measurableSet_le measurable_const hm_sb)),
            lintegral_indicator_const (measurableSet_le measurable_const hm_sb),
            lintegral_indicator_const (measurableSet_lt hm_sb measurable_const), hpPos_eq]
      _ ≤ ENNReal.ofReal (zToR (pLoTgtZ L)) := by
          have hp_fin : pNeg ≠ ⊤ := (hpNeg_le.trans_lt (by norm_num)).ne
          have hpR_le : pNeg.toReal ≤ 1 / 2 :=
            (ENNReal.toReal_mono (by norm_num) hpNeg_le).trans_eq (by
              rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) from ennreal_ofReal_half.symm,
                ENNReal.toReal_ofReal (by norm_num)])
          have h1p : 1 - pNeg = ENNReal.ofReal (1 - pNeg.toReal) := by
            rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
              ENNReal.ofReal_toReal hp_fin]
          rw [h1p, ← ENNReal.ofReal_toReal hp_fin, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul hb0_nn, ← ENNReal.ofReal_mul hA_nn,
            ← ENNReal.ofReal_add (mul_nonneg hb0_nn (by linarith only [hpR_le]))
              (mul_nonneg hA_nn ENNReal.toReal_nonneg)]
          refine ENNReal.ofReal_le_ofReal ?_
          have havg : zToR b0 * (1 - pNeg.toReal) + zToR A * pNeg.toReal ≤ (zToR b0
              + zToR A) / 2 := by
            nlinarith only [hb0_le_AR, hpR_le]
          have hceil : (zToR b0 + zToR A) / 2 ≤ zToR ((b0 + A + 1) / 2) := by
            have hq : b0 + A ≤ 2 * ((b0 + A + 1) / 2) := by omega
            have hqR : ((b0 + A : ℤ) : ℝ) ≤ 2 * (((b0 + A + 1) / 2 : ℤ) : ℝ) := by exact_mod_cast hq
            rw [← zToR_add]; unfold zToR; rw [div_right_comm]
            exact div_le_div_of_nonneg_right (by linarith only [hqR]) zScale_pos_real.le
          have hdef : pLoTgtZ L = (b0 + A + 1) / 2 := rfl
          rw [hdef]; exact havg.trans hceil
  have hp_nn : 0 ≤ zToR (pLoTgtZ L) :=
    div_nonneg (by exact_mod_cast pLoTgtZ_nonneg L) zScale_pos_real.le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hslice_3).trans
    (by rw [ENNReal.toReal_ofReal hp_nn])

private theorem prob_tgt_lo_le [DecidableEq H] (dep : Deployment H R) (r : Fin R) (t0 : Time) :
    unifiedMeasure {p : UnifiedSpace H R | let θ := extractHyper p.1
      let m0 := PathSample.targetRegime θ t0
      let M := max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r))))
      4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * θ (.targetRegimeParam 0 m0)
          + (1 / 2) * sigmoid (θ (.targetRegimeParam 1 m0)) * PathSample.targetGP θ t0
            - zToR lipMarginZ)
        < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)}
    ≤ ENNReal.ofReal (zToR (zAbelMax2 (fun m => pLoTgtZ (lBaseZ + (zExpHi (m / 2)
        + 1999) / 2000)) cutsQZ zScale)) := by
  let Elo : Set (UnifiedSpace H R) := {p | let θ := extractHyper p.1
    let m0 := PathSample.targetRegime θ t0
    let M := max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r))))
    4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * θ (.targetRegimeParam 0 m0)
        + (1 / 2) * sigmoid (θ (.targetRegimeParam 1 m0)) * PathSample.targetGP θ t0
          - zToR lipMarginZ)
      < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)}
  set P := isTgtOutH (H := H) (R := R); set Q : DynCoord H R → Bool := fun _ => false
  change unifiedMeasure Elo ≤ _
  have hm_reg0 : Measurable fun p : UnifiedSpace H R =>
      PathSample.targetRegime (extractHyper p.1) t0 := by
    have hc : Measurable fun θ : HyperSpace H R => (θ .swTargetCells : Cells) :=
      measurable_pi_apply _
    have hr : Measurable fun θ : HyperSpace H R => (θ .swTargetRateG : ℝ) := measurable_pi_apply _
    have heq : (fun p : UnifiedSpace H R => PathSample.targetRegime (extractHyper p.1) t0)
        = fun p => regimeIdx (pausedPath (p.1 .swTargetCells))
            (PathSample.logNorm (Real.log (1 / 600)) 1 (p.1 .swTargetRateG)) t0 :=
      funext fun p => by
        simp only [PathSample.targetRegime, PathSample.targetSwRate, extractHyper,
          extractHyperCoord, id_eq]
    rw [heq]
    exact (measurable_regimeIdx_uncurry (sw :=
      fun θ : HyperSpace H R => pausedPath (θ .swTargetCells))
      (lamSw := fun θ => PathSample.logNorm (Real.log (1 / 600)) 1 (θ .swTargetRateG))
      (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp hc)
      (fun _ u => pausedPath_rightContinuous _ u)
      ((lp_measurable_logNorm _ _).comp hr)).comp (measurable_fst.prodMk measurable_const)
  have hm_tgp : Measurable fun p : UnifiedSpace H R =>
      PathSample.targetGP (extractHyper p.1) t0 := by
    have hmt : Measurable fun p : UnifiedSpace H R =>
        PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ) :=
      (lp_measurable_logNorm _ _).comp
        ((measurable_pi_apply (HyperCoord.targetModTimeG (H := H) (R := R))).comp measurable_fst)
    have hm_tanh : Measurable Real.tanh := by
      have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
      rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
    have hgp : Measurable fun p : UnifiedSpace H R => (p.1 .targetModGP : ℝ≥0 → ℝ) :=
      (measurable_pi_apply (HyperCoord.targetModGP (H := H) (R := R))).comp measurable_fst
    have heq : (fun p : UnifiedSpace H R => PathSample.targetGP (extractHyper p.1) t0)
        = fun p => (1 / PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ))
            * ∫ u in (t0 - PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ))..t0,
                Real.tanh (stationaryPath 1 1 (p.1 .targetModGP)
                  (u / PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ))) :=
                      funext fun p => by
      unfold PathSample.targetGP scaledBand smoothBand; dsimp only
      simp only [extractHyper, extractHyperCoord, id_eq]
    rw [heq]; refine (measurable_const.div hmt).mul ?_
    have hjoint : Measurable fun q : UnifiedSpace H R × ℝ =>
        Real.tanh (stationaryPath 1 1 (q.1.1 .targetModGP)
          (q.2 / PathSample.logNorm (Real.log 180) (3 / 5) (q.1.1 .targetModTimeG : ℝ))) :=
      hm_tanh.comp ((measurable_stationaryPath_uncurry 1 1).comp
        ((hgp.comp measurable_fst).prodMk (measurable_snd.div (hmt.comp measurable_fst))))
    have hIoc : ∀ {lo hi : UnifiedSpace H R → ℝ}, Measurable lo → Measurable hi →
        Measurable fun p => ∫ u in Set.Ioc (lo p) (hi p),
          Real.tanh (stationaryPath 1 1 (p.1 .targetModGP)
            (u / PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ))) :=
                fun {lo hi} hlo hhi => by
      let g : UnifiedSpace H R × ℝ → ℝ := fun q =>
        if lo q.1 < q.2 ∧ q.2 ≤ hi q.1 then
          Real.tanh (stationaryPath 1 1 (q.1.1 .targetModGP)
            (q.2 / PathSample.logNorm (Real.log 180) (3 / 5) (q.1.1 .targetModTimeG : ℝ))) else 0
      have hg : Measurable g := Measurable.ite
        ((measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hhi.comp measurable_fst))) hjoint measurable_const
      have heq' : (fun p => ∫ u in Set.Ioc (lo p) (hi p),
            Real.tanh (stationaryPath 1 1 (p.1 .targetModGP)
              (u / PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ))))
          = fun p => ∫ u, g (p, u) ∂volume := funext fun p => by
        rw [← integral_indicator measurableSet_Ioc]; congr 1; funext u
        by_cases hu : u ∈ Set.Ioc (lo p) (hi p)
        · rw [Set.indicator_of_mem hu]; exact (ite_eq_left hu).symm
        · rw [Set.indicator_of_notMem hu]; exact (ite_eq_right hu).symm
      rw [heq']; exact hg.stronglyMeasurable.integral_prod_right'.measurable
    exact (hIoc (measurable_const.sub hmt) measurable_const).sub
      (hIoc measurable_const (measurable_const.sub hmt))
  have hm_M : Measurable fun p : UnifiedSpace H R =>
      max ((extractHyper p.1) (.devQuantStepG none))
        ((extractHyper p.1) (.devQuantStepG (some (dep.device r)))) :=
    ((measurable_pi_apply (HyperCoord.devQuantStepG (H := H) (R :=
      R) none)).comp measurable_fst).max
      ((measurable_pi_apply (HyperCoord.devQuantStepG (H := H) (R :=
        R) (some (dep.device r)))).comp measurable_fst)
  have hm_Elo : MeasurableSet Elo := by
    have heq : Elo = {p | 4
      < max ((extractHyper p.1) (.devQuantStepG none))
      ((extractHyper p.1) (.devQuantStepG (some (dep.device r))))}
        ∪ ⋃ m : ℤ, ({p | PathSample.targetRegime (extractHyper p.1) t0 = m}
          ∩ {p | (1 / 20 : ℝ) * Real.exp ((7 / 20) * (p.1 (.targetRegimeParam 0 m) : ℝ)
              + (1 / 2) * sigmoid (p.1 (.targetRegimeParam 1 m) : ℝ)
                * PathSample.targetGP (extractHyper p.1) t0
              - zToR lipMarginZ)
            < zToR lBaseZ + (1 / 2000) * Real.exp (max ((extractHyper p.1) (.devQuantStepG none))
                ((extractHyper p.1) (.devQuantStepG (some (dep.device r)))) / 2)}) := by
      ext p; simp only [Elo, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr ⟨_, rfl, h⟩
      · rintro (h | ⟨m, rfl, h⟩); exact Or.inl h; exact Or.inr h
    rw [heq]; refine (measurableSet_lt measurable_const hm_M).union (MeasurableSet.iUnion fun m =>
      ((measurableSet_singleton m).preimage hm_reg0).inter (measurableSet_lt ?_ ?_))
    · exact measurable_const.mul (Real.continuous_exp.measurable.comp
        (((measurable_const.mul
          ((measurable_pi_apply (HyperCoord.targetRegimeParam 0 m)).comp measurable_fst)).add
          ((measurable_const.mul (continuous_sigmoid.measurable.comp
            ((measurable_pi_apply (HyperCoord.targetRegimeParam 1 m)).comp measurable_fst))).mul
              hm_tgp)).sub
          measurable_const))
    · exact measurable_const.add
        (measurable_const.mul (Real.continuous_exp.measurable.comp (hm_M.div_const 2)))
  rw [measure_unified_split P Q hm_Elo]
  have hsl : ∀ u : HyperSub H R P true × DynSub H R Q true,
      unifiedSubMeasure P Q false {y | mergeUnified P Q (u, y) ∈ Elo}
      ≤ ENNReal.ofReal (zToR (zAbelMax2 (fun m => pLoTgtZ (lBaseZ + (zExpHi (m / 2)
          + 1999) / 2000)) cutsQZ zScale)) := fun u => by
    set m0 := regimeIdx (pausedPath (u.1 ⟨.swTargetCells, rfl⟩))
      (PathSample.logNorm (Real.log (1 / 600)) 1 (u.1 ⟨.swTargetRateG, rfl⟩)) t0
    set τ := PathSample.logNorm (Real.log 180) (3 / 5) (u.1 ⟨.targetModTimeG, rfl⟩)
    have hτ : 0 < τ := PathSample.logNorm_pos _ _ _
    set cC : {c : HyperCoord H R // P c = false} := ⟨.devQuantStepG none, rfl⟩
    set cS : {c : HyperCoord H R // P c = false} := ⟨.devQuantStepG (some (dep.device r)), rfl⟩
    set c0 : {c : HyperCoord H R // P c = false} := ⟨.targetRegimeParam 0 m0, rfl⟩
    set c1 : {c : HyperCoord H R // P c = false} := ⟨.targetRegimeParam 1 m0, rfl⟩
    set cW : {c : HyperCoord H R // P c = false} := ⟨.targetModGP, rfl⟩
    have hmem_iff : ∀ y : HyperSub H R P false × DynSub H R Q false,
        mergeUnified P Q (u, y) ∈ Elo ↔
        (4 < max (y.1 cC : ℝ) (y.1 cS : ℝ)
          ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * (y.1 c0 : ℝ)
              + (1 / 2) * sigmoid (y.1 c1 : ℝ) * scaledBand 1 τ (stationaryPath 1 1 (y.1 cW)) t0
              - zToR lipMarginZ)
            < zToR lBaseZ + (1 / 2000) * Real.exp (max (y.1 cC : ℝ) (y.1 cS : ℝ) / 2)) :=
                fun y => by
      have hm_eq : PathSample.targetRegime (extractHyper (mergeUnified P Q (u, y)).1) t0 = m0 := by
        unfold PathSample.targetRegime PathSample.targetSwRate
        simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isTgtOutH, m0]
      have htgp_eq : PathSample.targetGP (extractHyper (mergeUnified P Q (u, y)).1) t0
          = scaledBand 1 τ (stationaryPath 1 1 (y.1 cW)) t0 := by
        unfold PathSample.targetGP
        simp only [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isTgtOutH,
          Bool.false_eq_true, ↓reduceDIte, id_eq, τ, cW]
      change (4 < _ ∨ _) ↔ _
      rw [hm_eq, htgp_eq]
      simp only [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isTgtOutH,
        Bool.false_eq_true, ↓reduceDIte, id_eq, cC, cS, c0, c1]
    let μP := fun c : {c // P c = false} => hyperCoordLaw c.1
    have hind_all := iIndepFun_infinitePi (P := μP) (X := fun _ => id) (fun _ => measurable_id)
    have hne_CS : cC ≠ cS := fun he => by have := congrArg Subtype.val he; simp [cC, cS] at this
    have hne_01 : c0 ≠ c1 := fun he => by have := congrArg Subtype.val he; simp [c0, c1] at this
    have hne_1W : c1 ≠ cW := fun he => by have := congrArg Subtype.val he; cases this
    have hlawC : HasLaw (fun yH : HyperSub H R P false =>
      (yH cC : ℝ)) (gaussianReal 0 1) (hyperSubMeasure P false) :=
      hasLaw_infinitePi_eval μP cC
    have hlawS : HasLaw (fun yH : HyperSub H R P false =>
      (yH cS : ℝ)) (gaussianReal 0 1) (hyperSubMeasure P false) :=
      hasLaw_infinitePi_eval μP cS
    have hlaw0 : HasLaw (fun yH : HyperSub H R P false =>
      (yH c0 : ℝ)) (gaussianReal 0 1) (hyperSubMeasure P false) :=
      hasLaw_infinitePi_eval μP c0
    have hlaw1 : HasLaw (fun yH : HyperSub H R P false =>
      (yH c1 : ℝ)) (gaussianReal 0 1) (hyperSubMeasure P false) :=
      hasLaw_infinitePi_eval μP c1
    have hlawW : HasLaw (fun yH : HyperSub H R P false => (yH cW : ℝ≥0
      → ℝ)) (stationaryLaw 1 1) (hyperSubMeasure P false) :=
      hasLaw_infinitePi_eval μP cW
    have hlawCS : HasLaw (fun yH : HyperSub H R P false => ((yH cC : ℝ), (yH cS : ℝ)))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) (hyperSubMeasure P false) :=
      ⟨hlawC.aemeasurable.prodMk hlawS.aemeasurable, by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hlawC.aemeasurable hlawS.aemeasurable).mp
          (hind_all.indepFun hne_CS),
          hlawC.map_eq, hlawS.map_eq]⟩
    have hlaw1W : HasLaw (fun yH : HyperSub H R P false => ((yH c1 : ℝ), (yH cW : ℝ≥0 → ℝ)))
        ((gaussianReal 0 1).prod (stationaryLaw 1 1)) (hyperSubMeasure P false) :=
      ⟨hlaw1.aemeasurable.prodMk hlawW.aemeasurable, by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hlaw1.aemeasurable hlawW.aemeasurable).mp
          (hind_all.indepFun hne_1W),
          hlaw1.map_eq, hlawW.map_eq]⟩
    have hd0 : Disjoint ({c0} : Set {c // P c = false}) {c1, cW} :=
      Set.disjoint_singleton_left.mpr fun h => by
        rcases h with h | h; exact hne_01 h; have := congrArg Subtype.val h; cases this
    have hlaw01W : HasLaw (fun yH : HyperSub H R P false => ((yH c0 : ℝ), ((yH c1 : ℝ), (yH cW : ℝ≥0
      → ℝ))))
        ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (stationaryLaw 1 1)))
          (hyperSubMeasure P false) :=
      ⟨hlaw0.aemeasurable.prodMk hlaw1W.aemeasurable, by
        have hset := iIndepFun.indepFun_set₀ hd0 hind_all fun i =>
          (measurable_pi_apply i).aemeasurable
        have hm0 : Measurable fun f : (i : ({c0} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨c0, Set.mem_singleton c0⟩ : ℝ) := measurable_pi_apply _
        have hm1 : Measurable fun f : (i : ({c1, cW} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨c1, Or.inl rfl⟩ : ℝ) := measurable_pi_apply _
        have hmW : Measurable fun f : (i : ({c1, cW} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨cW, Or.inr rfl⟩ : ℝ≥0 → ℝ) := measurable_pi_apply _
        have hind : IndepFun (fun yH : HyperSub H R P false => (yH c0 : ℝ))
            (fun yH => ((yH c1 : ℝ), (yH cW : ℝ≥0 → ℝ))) (hyperSubMeasure P false) :=
          hset.comp hm0 (hm1.prodMk hmW)
        exact
          ((indepFun_iff_map_prod_eq_prod_map_map hlaw0.aemeasurable hlaw1W.aemeasurable).mp
          hind).trans
          (by rw [hlaw0.map_eq, hlaw1W.map_eq])⟩
    have hdCS : Disjoint ({cC, cS} : Set {c // P c = false}) {c0, c1, cW} :=
      Set.disjoint_left.mpr fun a ha hb => by
        rcases ha with rfl | rfl <;> rcases hb with h | h | h <;>
          (have := congrArg Subtype.val h; simp [cC, cS, c0, c1, cW] at this)
    have hlaw5 : HasLaw (fun yH : HyperSub H R P false =>
          (((yH cC : ℝ), (yH cS : ℝ)), ((yH c0 : ℝ), ((yH c1 : ℝ), (yH cW : ℝ≥0 → ℝ)))))
        (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
          ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (stationaryLaw 1 1))))
        (hyperSubMeasure P false) :=
      ⟨hlawCS.aemeasurable.prodMk hlaw01W.aemeasurable, by
        have hset := iIndepFun.indepFun_set₀ hdCS hind_all fun i =>
          (measurable_pi_apply i).aemeasurable
        have hmC : Measurable fun f : (i : ({cC, cS} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨cC, Or.inl rfl⟩ : ℝ) := measurable_pi_apply _
        have hmS : Measurable fun f : (i : ({cC, cS} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨cS, Or.inr rfl⟩ : ℝ) := measurable_pi_apply _
        have hm0 : Measurable fun f : (i : ({c0, c1, cW} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨c0, Or.inl rfl⟩ : ℝ) := measurable_pi_apply _
        have hm1 : Measurable fun f : (i : ({c0, c1, cW} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨c1, Or.inr (Or.inl rfl)⟩ : ℝ) := measurable_pi_apply _
        have hmW : Measurable fun f : (i : ({c0, c1, cW} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨cW, Or.inr (Or.inr rfl)⟩ : ℝ≥0 → ℝ) := measurable_pi_apply _
        have hind : IndepFun (fun yH : HyperSub H R P false => ((yH cC : ℝ), (yH cS : ℝ)))
            (fun yH => ((yH c0 : ℝ), ((yH c1 : ℝ), (yH cW : ℝ≥0 → ℝ)))) (hyperSubMeasure P false) :=
          hset.comp (hmC.prodMk hmS) (hm0.prodMk (hm1.prodMk hmW))
        exact
          ((indepFun_iff_map_prod_eq_prod_map_map hlawCS.aemeasurable hlaw01W.aemeasurable).mp
          hind).trans
          (by rw [hlawCS.map_eq, hlaw01W.map_eq])⟩
    have hm_sb : Measurable fun w : ℝ≥0 → ℝ => scaledBand 1 τ (stationaryPath 1 1 w) t0 := by
      have hm_tanh : Measurable Real.tanh := by
        have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
        rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
      have heq : (fun w : ℝ≥0 → ℝ => scaledBand 1 τ (stationaryPath 1 1 w) t0)
          = fun w => (1 / τ) * ∫ s in (t0 - τ)..t0, Real.tanh (stationaryPath 1 1 w (s / τ)) :=
              funext fun w => by
        unfold scaledBand smoothBand; simp only [one_div]
      rw [heq]; refine measurable_const.mul ?_
      have hjoint : Measurable fun q : (ℝ≥0 → ℝ) × ℝ =>
        Real.tanh (stationaryPath 1 1 q.1 (q.2 / τ)) :=
        hm_tanh.comp ((measurable_stationaryPath_uncurry 1 1).comp
          (measurable_fst.prodMk (measurable_snd.div_const τ)))
      have hIoc : ∀ a b : ℝ, Measurable fun w : ℝ≥0 → ℝ =>
          ∫ s in Set.Ioc a b, Real.tanh (stationaryPath 1 1 w (s / τ)) := fun a b => by
        let g : (ℝ≥0 → ℝ) × ℝ → ℝ := fun q => if a < q.2 ∧ q.2
          ≤ b then Real.tanh (stationaryPath 1 1 q.1 (q.2 / τ)) else 0
        have hg : Measurable g :=
          Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)) hjoint measurable_const
        have heq' : (fun w => ∫ s in Set.Ioc a b, Real.tanh (stationaryPath 1 1 w (s / τ)))
            = fun w => ∫ s, g (w, s) ∂volume := funext fun w => by
          rw [← integral_indicator measurableSet_Ioc]; congr 1; funext s
          by_cases hs : s ∈ Set.Ioc a b
          · rw [Set.indicator_of_mem hs]; exact (ite_eq_left hs).symm
          · rw [Set.indicator_of_notMem hs]; exact (ite_eq_right hs).symm
        rw [heq']; exact hg.stronglyMeasurable.integral_prod_right'.measurable
      exact (hIoc (t0 - τ) t0).sub (hIoc t0 (t0 - τ))
    let S5 : Set ((ℝ × ℝ) × (ℝ × (ℝ × (ℝ≥0 → ℝ)))) :=
      {q | 4 < max q.1.1 q.1.2 ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * q.2.1
          + (1 / 2) * sigmoid q.2.2.1 * scaledBand 1 τ (stationaryPath 1 1 q.2.2.2) t0
            - zToR lipMarginZ)
        < zToR lBaseZ + (1 / 2000) * Real.exp (max q.1.1 q.1.2 / 2)}
    have hm_S5 : MeasurableSet S5 :=
      (measurableSet_lt measurable_const
        ((measurable_fst.comp measurable_fst).max (measurable_snd.comp measurable_fst))).union
        (measurableSet_lt (measurable_const.mul (Real.continuous_exp.measurable.comp
          (((measurable_const.mul (measurable_fst.comp measurable_snd)).add
            ((measurable_const.mul (continuous_sigmoid.measurable.comp
              (measurable_fst.comp (measurable_snd.comp measurable_snd)))).mul
              (hm_sb.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).sub
                measurable_const)))
          (measurable_const.add (measurable_const.mul (Real.continuous_exp.measurable.comp
            (((measurable_fst.comp measurable_fst).max
              (measurable_snd.comp measurable_fst)).div_const 2)))))
    have hdropD : unifiedSubMeasure P Q false {y | mergeUnified P Q (u, y) ∈ Elo}
        = ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
            ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (stationaryLaw 1 1))) S5 := by
      have hpre : {y : HyperSub H R P false × DynSub H R Q false | mergeUnified P Q (u, y) ∈ Elo}
          = ((fun yH : HyperSub H R P false =>
            (((yH cC : ℝ), (yH cS : ℝ)), ((yH c0 : ℝ), ((yH c1 : ℝ), (yH cW : ℝ≥0 → ℝ)))))
              ⁻¹' S5) ×ˢ Set.univ := by
        ext ⟨yH, yD⟩
        simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage, Set.mem_univ, and_true,
          hmem_iff, S5]; rfl
      unfold unifiedSubMeasure; rw [hpre, Measure.prod_prod, measure_univ, mul_one,
        ← Measure.map_apply_of_aemeasurable hlaw5.aemeasurable hm_S5, hlaw5.map_eq]
    rw [hdropD, Measure.prod_apply hm_S5]
    set μ3 := (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (stationaryLaw 1 1))
    let hM : ℝ → ℝ := fun M => (μ3 {z : ℝ × (ℝ × (ℝ≥0 → ℝ)) |
      4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * z.1
        + (1 / 2) * sigmoid z.2.1 * scaledBand 1 τ (stationaryPath 1 1 z.2.2) t0 - zToR lipMarginZ)
        < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)}).toReal
    have hM_mono : Monotone hM :=
        fun a b hab => ENNReal.toReal_mono (measure_ne_top μ3 _) (measure_mono fun z hz => by
      rcases hz with h | h
      · exact Or.inl (lt_of_lt_of_le h hab)
      · exact Or.inr (lt_of_lt_of_le h (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hab (by norm_num : (0 : ℝ) ≤ 2)))
          (by norm_num : (0 : ℝ) ≤ 1 / 2000)))))
    have hM_le1 : ∀ M, hM M ≤ zToR zScale := fun M => by
      rw [show zToR zScale = 1 by unfold zToR; exact div_self zScale_pos_real.ne']
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    have hM_cut : ∀ c ∈ (0 :: cutsQZ), ∀ M ≤ zToR c,
        hM M ≤ zToR (pLoTgtZ (lBaseZ + (zExpHi (c / 2) + 1999) / 2000)) :=
      fun c hc M hMc => prob_tgt_lo_inner hτ t0 hm_sb hc hMc
    have hpt_M : ∀ q : ℝ × ℝ, μ3 (Prod.mk q ⁻¹' S5) = ENNReal.ofReal (hM (max q.1 q.2)) := fun q =>
      (ENNReal.ofReal_toReal (measure_ne_top μ3 _)).symm
    simp_rw [hpt_M]
    exact lintegral_max2_le_zAbelMax2 hM_mono.measurable (by decide +kernel) (by decide +kernel)
      (fun m => pLoTgtZ_nonneg _)
      (fun x hx => hM_cut 0 List.mem_cons_self x (by rwa [show zToR 0 = 0 by unfold zToR; simp]))
      (fun c hc => hM_cut c (List.mem_cons_of_mem _ hc)) hM_le1
  calc ∫⁻ u, _ ∂unifiedSubMeasure P Q true
      ≤ ∫⁻ _,
        ENNReal.ofReal (zToR (zAbelMax2 (fun m => pLoTgtZ (lBaseZ + (zExpHi (m / 2)
        + 1999) / 2000)) cutsQZ zScale))
        ∂unifiedSubMeasure P Q true := lintegral_mono hsl
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

private theorem prob_not_TgtOk_det [DecidableEq H] (dep : Deployment H R) (r : Fin R)
    {t0 t1 : Time} (h01 : t0 ≤ t1) (hspan : t1 - t0 ≤ zToR lSupZ)
    (c0 : ℕ) (s : ℕ → Time)
    (hs_in : ∀ c ∈ Finset.Icc (c0 - 3) (c0 + 23), t0 ≤ s c ∧ s c ≤ t1) :
    unifiedMeasure {p : UnifiedSpace H R |
        let θ := extractHyper p.1
        let qCap := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG none))
        let qSpk :=
          PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
          (θ (.devQuantStepG (some (dep.device r))))
        ¬ (max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r)))) ≤ 4
          ∧ ∀ c ∈ Finset.Icc (c0 - 3) (c0 + 23),
              zToR lBaseZ + (qCap + qSpk) / 2 ≤ PathSample.targetLatencyAt θ (s c)
                ∧ PathSample.targetLatencyAt θ (s c) ≤ 475 / 1000)}
      ≤ ENNReal.ofReal (zToR pTgtZ) := by
  let Esw : Set (UnifiedSpace H R) :=
    {p | PathSample.targetRegime (extractHyper p.1) t0 ≠ PathSample.targetRegime (extractHyper p.1)
      t1}
  let Etau : Set (UnifiedSpace H R) := {p | (extractHyper p.1) .targetModTimeG < -7 / 2}
  let Ehi : Set (UnifiedSpace H R) :=
    {p | 5
      < (extractHyper p.1) (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper p.1) t0))}
  let Elo : Set (UnifiedSpace H R) :=
    {p | let θ := extractHyper p.1
      let m0 := PathSample.targetRegime θ t0
      let M := max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r))))
      4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * θ (.targetRegimeParam 0 m0)
          + (1 / 2) * sigmoid (θ (.targetRegimeParam 1 m0)) * PathSample.targetGP θ t0
            - zToR lipMarginZ)
        < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)}
  set Ebad : Set (UnifiedSpace H R) := {p : UnifiedSpace H R |
    let θ := extractHyper p.1
    let qCap := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG none))
    let qSpk :=
      PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG (some (dep.device r))))
    ¬ (max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r)))) ≤ 4
      ∧ ∀ c ∈ Finset.Icc (c0 - 3) (c0 + 23),
          zToR lBaseZ + (qCap + qSpk) / 2 ≤ PathSample.targetLatencyAt θ (s c)
            ∧ PathSample.targetLatencyAt θ (s c) ≤ 475 / 1000)}
  have hsub : Ebad ⊆ Elo ∪ ((Esw ∪ Etau) ∪ Ehi) := by
    intro p hp; by_contra hnot
    simp only [Set.mem_union, not_or, Esw, Etau, Ehi, Elo, Set.mem_ofPred_eq, not_ne_iff,
      not_lt] at hnot
    obtain ⟨⟨hM4, hlo⟩, ⟨hsw, htau⟩, hhi⟩ := hnot
    apply hp; refine ⟨hM4, fun c hc => ?_⟩
    set θ := extractHyper p.1; set m0 := PathSample.targetRegime θ t0
    have hreg_c : PathSample.targetRegime θ (s c) = m0 := by
      have hm1 : m0 ≤ PathSample.targetRegime θ (s c) := Int.floor_mono
        ((extractRegular p.1 p.2).swTarget_mono
          (mul_le_mul_of_nonneg_left (hs_in c hc).1 (PathSample.logNorm_pos _ _ _).le))
      have hm2 : PathSample.targetRegime θ (s c) ≤ PathSample.targetRegime θ t1 := Int.floor_mono
        ((extractRegular p.1 p.2).swTarget_mono
          (mul_le_mul_of_nonneg_left (hs_in c hc).2 (PathSample.logNorm_pos _ _ _).le))
      omega
    have hτ_ge20 : (20 : ℝ) ≤ PathSample.logNorm (Real.log 180) (3 / 5) (θ .targetModTimeG) := by
      unfold PathSample.logNorm
      rw [Real.exp_add, Real.exp_log (by norm_num)]
      have h1 : Real.exp (-(21 / 10 : ℝ)) ≤ Real.exp ((3 / 5) * θ .targetModTimeG) :=
        Real.exp_le_exp.mpr (by linarith)
      have he21 : Real.exp (21 / 10 : ℝ) ≤ 9 := by
        have h := zExpHi_ge (x := 21 * (zScale / 10)) (by unfold zScale; decide)
        have hle : zExpHi (21 * (zScale / 10)) ≤ 9 * zScale := by decide +kernel
        rw [show zToR (21 * (zScale / 10)) = 21 / 10 by unfold zToR zScale; norm_num] at h
        have hleR : zToR (zExpHi (21 * (zScale / 10))) ≤ 9 := by
          unfold zToR; rw [div_le_iff₀ zScale_pos_real]; exact_mod_cast hle
        linarith
      have h2 : (1 / 9 : ℝ) ≤ Real.exp (-(21 / 10 : ℝ)) := by
        rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) he21
      nlinarith
    have hgp_diff : |PathSample.targetGP θ (s c) - PathSample.targetGP θ t0| ≤ zToR lSupZ / 10 := by
      unfold PathSample.targetGP
      have hlip := abs_scaledBand_sub_le zero_le_one
        (PathSample.logNorm_pos (Real.log 180) (3 / 5) (θ .targetModTimeG))
        (extractRegular p.1 p.2).targetMod_cont t0 (s c)
      have habs : |s c - t0| ≤ zToR lSupZ := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hs_in c hc).1)]; linarith [(hs_in c hc).2]
      have h2τ : 2 * 1 / PathSample.logNorm (Real.log 180) (3 / 5) (θ .targetModTimeG)
          ≤ 1 / 10 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      exact hlip.trans ((mul_le_mul h2τ habs (abs_nonneg _) (by norm_num)).trans_eq (by ring))
    have hamp_bd : 0 ≤ (1 / 2 : ℝ) * sigmoid (θ (.targetRegimeParam 1 m0))
        ∧ (1 / 2 : ℝ) * sigmoid (θ (.targetRegimeParam 1 m0)) ≤ 1 / 2 :=
      ⟨mul_nonneg (by norm_num) (sigmoid_pos _).le, by
        linarith [sigmoid_lt_one (θ (.targetRegimeParam 1 m0))]⟩
    have hlipM : zToR lSupZ / 20 ≤ zToR lipMarginZ := by
      have h1 : lSupZ ≤ 20 * lipMarginZ := by unfold lipMarginZ; omega
      have h1R : (lSupZ : ℝ) ≤ 20 * (lipMarginZ : ℝ) := by exact_mod_cast h1
      unfold zToR; rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith) zScale_pos_real.le
    have hq_le : (PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG none))
          + PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
            (θ (.devQuantStepG (some (dep.device r))))) / 2
        ≤ (1 / 2000)
            * Real.exp
            (max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r)))) / 2) := by
      unfold PathSample.logNorm
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
      have h1 : Real.exp ((1 / 2) * θ (.devQuantStepG none))
          ≤ Real.exp (max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r)))) / 2)
            :=
        Real.exp_le_exp.mpr (by
          linarith
            [le_max_left (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r))))])
      have h2 : Real.exp ((1 / 2) * θ (.devQuantStepG (some (dep.device r))))
          ≤ Real.exp (max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r)))) / 2)
            :=
        Real.exp_le_exp.mpr (by
          linarith
            [le_max_right (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r))))])
      linarith
    have htgt_eq : PathSample.targetLatencyAt θ (s c)
        = (1 / 20 : ℝ) * Real.exp ((7 / 20) * θ (.targetRegimeParam 0 m0)
          + (1 / 2) * sigmoid (θ (.targetRegimeParam 1 m0)) * PathSample.targetGP θ (s c)) := by
      unfold PathSample.targetLatencyAt PathSample.logNorm; dsimp only
      rw [hreg_c, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]; ring
    constructor
    · have hexp_ge : (1 / 20 : ℝ) * Real.exp ((7 / 20) * θ (.targetRegimeParam 0 m0)
            + (1 / 2) * sigmoid (θ (.targetRegimeParam 1 m0)) * PathSample.targetGP θ t0
              - zToR lipMarginZ)
          ≤ PathSample.targetLatencyAt θ (s c) := by
        rw [htgt_eq]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hdiff_lo : -(zToR lSupZ / 10) ≤ PathSample.targetGP θ (s c)
          - PathSample.targetGP θ t0 :=
          (abs_le.mp hgp_diff).1
        nlinarith [hamp_bd.1, hamp_bd.2, hlipM]
      linarith
    · rw [htgt_eq]
      have hgp_le1 : PathSample.targetGP θ (s c) ≤ 1 := by
        unfold PathSample.targetGP
        exact (abs_le.mp (abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ _)).2
      have harg_le : (7 / 20) * θ (.targetRegimeParam 0 m0)
          + (1 / 2) * sigmoid (θ (.targetRegimeParam 1 m0)) * PathSample.targetGP θ (s c)
              ≤ 9 / 4 := by
        nlinarith [hhi, hamp_bd.1, hamp_bd.2, hgp_le1]
      have he94 : Real.exp (9 / 4 : ℝ) ≤ 95 / 10 := by
        have hbd := Real.exp_bound (x := (9 / 16 : ℝ)) (n := 5) (by norm_num) (by decide)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_ofNat] at hbd
        have he1 : Real.exp (9 / 16 : ℝ) ≤ 17552 / 10000 := by
          have := (abs_le.mp hbd).2; norm_num at this; linarith
        have hpow : Real.exp (9 / 4 : ℝ) = (Real.exp (9 / 16 : ℝ)) ^ 4 := by
          rw [← Real.exp_natCast_mul]; congr 1; norm_num
        rw [hpow]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 4).trans (by norm_num)
      have h1 :=
        mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr harg_le).trans he94) (by norm_num : (0 : ℝ)
        ≤ 1 / 20)
      linarith
  have hP_sw : unifiedMeasure Esw
      ≤ ENNReal.ofReal (zToR (zDivHi (zMulHi (zExpHi (zScale / 2)) lSupZ) (600 * zScale))) := by
    let F : UnifiedSpace H R → ℝ≥0∞ :=
      fun p => ENNReal.ofReal ((PathSample.targetRegime (extractHyper p.1) t1
      - PathSample.targetRegime (extractHyper p.1) t0 : ℤ) : ℝ)
    have hsub_mk : Esw ⊆ {p | (1 : ℝ≥0∞) ≤ F p} := fun p hp => by
      have hm : PathSample.targetRegime (extractHyper p.1) t0
        ≤ PathSample.targetRegime (extractHyper p.1) t1 :=
        Int.floor_mono
          ((extractRegular p.1 p.2).swTarget_mono
          (mul_le_mul_of_nonneg_left h01 (PathSample.logNorm_pos _ _ _).le))
      have hlt : PathSample.targetRegime (extractHyper p.1) t0
        < PathSample.targetRegime (extractHyper p.1) t1 :=
        lt_of_le_of_ne hm hp
      have h1 : (1 : ℝ) ≤ ((PathSample.targetRegime (extractHyper p.1) t1
          - PathSample.targetRegime (extractHyper p.1) t0 : ℤ) : ℝ) := by exact_mod_cast
            (show (1 : ℤ) ≤ _ by omega)
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
    let G : ℝ × Cells → ℝ≥0∞ := fun q => ENNReal.ofReal ((regimeIdx (pausedPath q.2)
      (PathSample.logNorm (Real.log (1 / 600)) 1 q.1) t1
      - regimeIdx (pausedPath q.2) (PathSample.logNorm (Real.log (1 / 600)) 1 q.1) t0 : ℤ) : ℝ)
    have hmG : Measurable G := by
      have hm_r : ∀ t : Time, Measurable fun q : ℝ × Cells =>
          regimeIdx (pausedPath q.2) (PathSample.logNorm (Real.log (1 / 600)) 1 q.1) t := fun t =>
        (measurable_regimeIdx_uncurry (sw := fun q : ℝ × Cells => pausedPath q.2)
          (lamSw := fun q => PathSample.logNorm (Real.log (1 / 600)) 1 q.1)
          (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp measurable_snd)
          (fun _ u => pausedPath_rightContinuous _ u)
          ((lp_measurable_logNorm _ _).comp measurable_fst)).comp
            (measurable_id.prodMk measurable_const)
      exact ENNReal.measurable_ofReal.comp
        ((Measurable.of_discrete (f := Int.cast (R := ℝ))).comp ((hm_r t1).sub (hm_r t0)))
    have hlaw_pair : HasLaw (fun p : UnifiedSpace H R =>
      ((p.1 .swTargetRateG : ℝ), (p.1 .swTargetCells : Cells)))
        ((gaussianReal 0 1).prod (cellsLaw 1 (Measure.dirac 1))) unifiedMeasure := by
      have h1 := hasLaw_infinitePi_eval hyperCoordLaw (HyperCoord.swTargetRateG (H := H) (R := R))
      have h2 := hasLaw_infinitePi_eval hyperCoordLaw (HyperCoord.swTargetCells (H := H) (R := R))
      have hind := indepFun_infinitePi_ne hyperCoordLaw
        (show (HyperCoord.swTargetRateG (H := H) (R :=
          R)) ≠ HyperCoord.swTargetCells by intro h; cases h)
      have hm1 : Measurable fun θ : HyperSpace H R => (θ .swTargetRateG : ℝ) :=
        measurable_pi_apply _
      have hm2 : Measurable fun θ : HyperSpace H R => (θ .swTargetCells : Cells) :=
        measurable_pi_apply _
      refine ⟨((hm1.prodMk hm2).comp measurable_fst).aemeasurable, ?_⟩
      have heq : (fun p : UnifiedSpace H R =>
        ((p.1 .swTargetRateG : ℝ), (p.1 .swTargetCells : Cells)))
          = (fun θ : HyperSpace H R =>
            ((θ .swTargetRateG : ℝ), (θ .swTargetCells : Cells))) ∘ Prod.fst := rfl
      unfold unifiedMeasure
      rw [heq, ← Measure.map_map (hm1.prodMk hm2) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
      unfold hyperMeasure
      rw [(indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mp hind,
        h1.map_eq, h2.map_eq]
      rfl
    have hF_eq : F = G ∘ fun p : UnifiedSpace H R =>
      ((p.1 .swTargetRateG : ℝ), (p.1 .swTargetCells : Cells)) :=
      funext fun p => by
        dsimp only [F, G, Function.comp_def, PathSample.targetRegime, PathSample.targetSwRate]
        simp only [extractHyper, extractHyperCoord, id_eq]
    have hmk := mul_meas_ge_le_lintegral₀ (μ := unifiedMeasure) (hmG.comp (by
      have hm1 : Measurable fun p : UnifiedSpace H R => (p.1 .swTargetRateG : ℝ) :=
        (measurable_pi_apply _).comp measurable_fst
      have hm2 : Measurable fun p : UnifiedSpace H R => (p.1 .swTargetCells : Cells) :=
        (measurable_pi_apply _).comp measurable_fst
      exact hm1.prodMk hm2)).aemeasurable (1 : ℝ≥0∞)
    rw [one_mul, ← hF_eq] at hmk
    have hmap := lintegral_map' (μ := unifiedMeasure) hmG.aemeasurable hlaw_pair.aemeasurable
    rw [hlaw_pair.map_eq] at hmap
    have hIntG : ∫⁻ q, G q ∂((gaussianReal 0 1).prod (cellsLaw 1 (Measure.dirac 1)))
        = ENNReal.ofReal ((t1 - t0) * (1 / 600) * Real.exp (1 / 2)) := by
      rw [MeasureTheory.lintegral_prod G hmG.aemeasurable]; dsimp only [G]
      simp_rw [fun g =>
        lintegral_regimeIdx_sub_eq (PathSample.logNorm_pos (Real.log (1 / 600)) 1 g).le h01]
      have hlog : ∀ g : ℝ, PathSample.logNorm (Real.log (1 / 600)) 1 g * (t1 - t0)
          = ((t1 - t0) * (1 / 600)) * Real.exp (1 * g) := fun g => by
        unfold PathSample.logNorm; rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
      have hdt_nn : (0 : ℝ) ≤ (t1 - t0) * (1 / 600) := by linarith
      simp_rw [hlog, ENNReal.ofReal_mul hdt_nn]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint : Integrable (fun g : ℝ => Real.exp (1 * g)) (gaussianReal 0 1) := by
        refine
          ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have : (fun g : ℝ => ‖Real.exp (1 * g)‖ₑ) = fun g =>
          ENNReal.ofReal ((PathSample.logNorm 0 1 g) ^ 1) :=
          funext fun g => by
            rw [Real.eNorm_eq_ofReal (Real.exp_pos (1 * g)).le]; simp [PathSample.logNorm]
        rw [this]; exact logNorm_lintegral_pow_lt_top 0 1 1
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
        integral_exp_mul_gaussianReal 1, show (1 : ℝ) ^ 2 / 2 = 1 / 2 by norm_num,
        ← ENNReal.ofReal_mul hdt_nn]
    have hbd : (t1 - t0) * (1 / 600) * Real.exp (1 / 2)
        ≤ zToR (zDivHi (zMulHi (zExpHi (zScale / 2)) lSupZ) (600 * zScale)) := by
      have he12 : Real.exp (1 / 2 : ℝ) ≤ zToR (zExpHi (zScale / 2)) := by
        have h := zExpHi_ge (x := zScale / 2) (by unfold zScale; decide)
        rwa [show zToR (zScale / 2) = 1 / 2 by unfold zToR zScale; norm_num] at h
      have hprod : Real.exp (1 / 2) * (t1 - t0) ≤ zToR (zMulHi (zExpHi (zScale / 2)) lSupZ) :=
        (mul_le_mul he12 hspan (sub_nonneg.mpr h01)
          (le_trans (Real.exp_pos _).le he12)).trans (zMulHi_ge _ _)
      have hdiv := zDivHi_ge (zMulHi (zExpHi (zScale / 2)) lSupZ) (show 0 < 600
        * zScale by unfold zScale; decide)
      rw [show zToR (600 * zScale)
        = 600 by unfold zToR; push_cast; field_simp [zScale_pos_real.ne']] at hdiv
      calc (t1 - t0) * (1 / 600) * Real.exp (1 / 2) = (Real.exp (1 / 2)
        * (t1 - t0)) / 600 := by ring
        _ ≤ zToR (zMulHi (zExpHi (zScale / 2)) lSupZ) / 600 :=
          div_le_div_of_nonneg_right hprod (by norm_num)
        _ ≤ _ := hdiv
    calc unifiedMeasure Esw ≤ unifiedMeasure {p | 1 ≤ F p} := measure_mono hsub_mk
      _ ≤ ∫⁻ p, F p ∂unifiedMeasure := hmk
      _ = ENNReal.ofReal ((t1 - t0) * (1 / 600)
        * Real.exp (1 / 2)) := by rw [hF_eq]; exact hmap.symm.trans hIntG
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbd
  have hP_tau : unifiedMeasure Etau ≤ ENNReal.ofReal (zToR (zGtailHi (7 * zScale / 2))) := by
    have hm : Measurable fun p : UnifiedSpace H R => (p.1 .targetModTimeG : ℝ) :=
      (measurable_pi_apply (HyperCoord.targetModTimeG (H := H) (R := R))).comp measurable_fst
    have hlaw : unifiedMeasure.map (fun p : UnifiedSpace H R => (p.1 .targetModTimeG : ℝ))
        = gaussianReal 0 1 := by
      have : (fun p : UnifiedSpace H R => (p.1 .targetModTimeG : ℝ))
          = (fun θ : HyperSpace H R => (θ .targetModTimeG : ℝ)) ∘ Prod.fst := rfl
      unfold unifiedMeasure
      rw [this, ← Measure.map_map (measurable_pi_apply _) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
      exact (hasLaw_infinitePi_eval hyperCoordLaw (HyperCoord.targetModTimeG (H := H) (R :=
        R))).map_eq
    have heq : Etau
        = (fun p : UnifiedSpace H R => (p.1 .targetModTimeG : ℝ)) ⁻¹' Set.Iio (-(7 / 2 : ℝ)) := by
      ext p; simp only [Etau, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, extractHyper,
        extractHyperCoord, id_eq]; norm_num
    rw [heq, ← Measure.map_apply hm measurableSet_Iio, hlaw, gaussianReal_Iio_neg,
      show (7 / 2 : ℝ) = zToR (7 * zScale / 2) by unfold zToR zScale; norm_num]
    exact gaussianReal_Ioi_le_zGtailHi _
  set P := isTgtOutH (H := H) (R := R); set Q : DynCoord H R → Bool := fun _ => false
  have hP_hi : unifiedMeasure Ehi ≤ ENNReal.ofReal (zToR (zGtailHi (5 * zScale))) := by
    have hm_reg0 : Measurable fun p : UnifiedSpace H R =>
        PathSample.targetRegime (extractHyper p.1) t0 := by
      have hc : Measurable fun θ : HyperSpace H R => (θ .swTargetCells : Cells) :=
        measurable_pi_apply _
      have hr : Measurable fun θ : HyperSpace H R => (θ .swTargetRateG : ℝ) := measurable_pi_apply _
      have heq : (fun p : UnifiedSpace H R => PathSample.targetRegime (extractHyper p.1) t0)
          = fun p => regimeIdx (pausedPath (p.1 .swTargetCells))
              (PathSample.logNorm (Real.log (1 / 600)) 1 (p.1 .swTargetRateG)) t0 :=
        funext fun p => by
          simp only [PathSample.targetRegime, PathSample.targetSwRate, extractHyper,
            extractHyperCoord, id_eq]
      rw [heq]
      exact (measurable_regimeIdx_uncurry (sw :=
        fun θ : HyperSpace H R => pausedPath (θ .swTargetCells))
        (lamSw := fun θ => PathSample.logNorm (Real.log (1 / 600)) 1 (θ .swTargetRateG))
        (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp hc)
        (fun _ u => pausedPath_rightContinuous _ u)
        ((lp_measurable_logNorm _ _).comp hr)).comp (measurable_fst.prodMk measurable_const)
    have hm_hi : MeasurableSet Ehi := by
      have heq : Ehi
        = ⋃ m : ℤ, ({p : UnifiedSpace H R | PathSample.targetRegime (extractHyper p.1) t0 = m}
          ∩ {p | 5 < (p.1 (.targetRegimeParam 0 m) : ℝ)}) := by
        ext p; simp only [Ehi, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun h => ⟨PathSample.targetRegime (extractHyper p.1) t0, rfl, h⟩,
          fun ⟨m, hm, h⟩ => by rw [hm]; exact h⟩
      rw [heq]; exact MeasurableSet.iUnion fun m =>
        ((measurableSet_singleton m).preimage hm_reg0).inter
          (measurableSet_lt measurable_const
            ((measurable_pi_apply (HyperCoord.targetRegimeParam 0 m)).comp measurable_fst))
    rw [measure_unified_split P Q hm_hi]
    have hsl : ∀ u : HyperSub H R P true × DynSub H R Q true,
        unifiedSubMeasure P Q false {y | mergeUnified P Q (u, y) ∈ Ehi}
        ≤ ENNReal.ofReal (zToR (zGtailHi (5 * zScale))) := fun u => by
      set m0 := regimeIdx (pausedPath (u.1 ⟨.swTargetCells, rfl⟩))
        (PathSample.logNorm (Real.log (1 / 600)) 1 (u.1 ⟨.swTargetRateG, rfl⟩)) t0
      set c0 : {c : HyperCoord H R // P c = false} := ⟨.targetRegimeParam 0 m0, rfl⟩
      have hpre : {y : HyperSub H R P false × DynSub H R Q false | mergeUnified P Q (u, y) ∈ Ehi}
          = ((fun yH : HyperSub H R P false => (yH c0 : ℝ)) ∘ Prod.fst) ⁻¹' Set.Ioi (zToR (5
              * zScale)) := by
        ext y; simp only [Ehi, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, Function.comp_def,
          show zToR (5 * zScale) = 5 by unfold zToR zScale; norm_num]
        have hm_eq : PathSample.targetRegime (extractHyper (mergeUnified P Q (u, y)).1) t0
            = m0 := by
          unfold PathSample.targetRegime PathSample.targetSwRate
          simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isTgtOutH, m0]
        rw [hm_eq]; simp only [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isTgtOutH,
          Bool.false_eq_true, ↓reduceDIte, id_eq, c0]
      have hlaw := hasLaw_hyperSub_eval (P := P) (Q := Q) (b := false) (.targetRegimeParam 0 m0) rfl
      rw [hpre,
        ← Measure.map_apply ((measurable_pi_apply c0).comp measurable_fst) measurableSet_Ioi]
      exact (congrArg (fun μ => μ (Set.Ioi (zToR (5 * zScale)))) hlaw.map_eq).trans_le
        (gaussianReal_Ioi_le_zGtailHi _)
    calc ∫⁻ u, _ ∂unifiedSubMeasure P Q true ≤ ∫⁻ _, ENNReal.ofReal (zToR (zGtailHi (5 * zScale)))
          ∂unifiedSubMeasure P Q true := lintegral_mono hsl
      _ = ENNReal.ofReal (zToR (zGtailHi (5 * zScale))) := by rw [lintegral_const, measure_univ,
        mul_one]
  have hP_lo := prob_tgt_lo_le dep r t0
  refine ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))))).trans ?_
  refine (add_le_add hP_lo (add_le_add (add_le_add hP_sw hP_tau) hP_hi)).trans_eq ?_
  have hn1 : 0
    ≤ zToR (zAbelMax2 (fun m => pLoTgtZ (lBaseZ + (zExpHi (m / 2) + 1999) / 2000)) cutsQZ zScale) :=
    div_nonneg (by exact_mod_cast (by decide +kernel :
      (0 : ℤ)
        ≤ zAbelMax2 (fun m => pLoTgtZ (lBaseZ + (zExpHi (m / 2)
        + 1999) / 2000)) cutsQZ zScale)) zScale_pos_real.le
  have hn2 : 0 ≤ zToR (zDivHi (zMulHi (zExpHi (zScale / 2)) lSupZ) (600 * zScale)) :=
    div_nonneg (by exact_mod_cast (by decide +kernel :
      (0 : ℤ) ≤ zDivHi (zMulHi (zExpHi (zScale / 2)) lSupZ) (600 * zScale))) zScale_pos_real.le
  have hn3 : 0 ≤ zToR (zGtailHi (7 * zScale / 2)) :=
    div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
  have hn4 : 0 ≤ zToR (zGtailHi (5 * zScale)) :=
    div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
  rw [← ENNReal.ofReal_add hn2 hn3, ← ENNReal.ofReal_add (add_nonneg hn2 hn3) hn4,
    ← ENNReal.ofReal_add hn1 (add_nonneg (add_nonneg hn2 hn3) hn4)]
  congr 1
  have hdef : pTgtZ
    = zAbelMax2 (fun m => pLoTgtZ (lBaseZ + (zExpHi (m / 2) + 1999) / 2000)) cutsQZ zScale
      + (zDivHi (zMulHi (zExpHi (zScale / 2)) lSupZ) (600 * zScale) + zGtailHi (7 * zScale / 2))
      + zGtailHi (5 * zScale) := rfl
  rw [hdef, zToR_add, zToR_add, zToR_add]; ring

theorem prob_not_TgtOk_le [DecidableEq H] {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (m : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R | mStart dep r p ≤ m ∧ ¬ TgtOk dep r p m}
      ≤ ENNReal.ofReal (zToR pTgtZ) := by
  set Bc := dep.devBlockSize none
  have hm_tgt_at : ∀ c : ℕ, Measurable fun p : UnifiedSpace H R =>
      PathSample.targetLatencyAt (extractHyper p.1)
        (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (c * Bc)) := fun c =>
    (unifiedWorld_measurableWorld dep).target (c * Bc)
  have hm_tgt_det : ∀ t : Time, Measurable fun p : UnifiedSpace H R =>
      PathSample.targetLatencyAt (extractHyper p.1) t := fun t => by
    have hm_reg : Measurable fun p : UnifiedSpace H R =>
        PathSample.targetRegime (extractHyper p.1) t := by
      have hc : Measurable fun θ : HyperSpace H R => (θ .swTargetCells : Cells) :=
        measurable_pi_apply _
      have hr : Measurable fun θ : HyperSpace H R => (θ .swTargetRateG : ℝ) := measurable_pi_apply _
      have heq : (fun p : UnifiedSpace H R => PathSample.targetRegime (extractHyper p.1) t)
          = fun p => regimeIdx (pausedPath (p.1 .swTargetCells))
              (PathSample.logNorm (Real.log (1 / 600)) 1 (p.1 .swTargetRateG)) t :=
        funext fun p => by simp only [PathSample.targetRegime, PathSample.targetSwRate,
          extractHyper, extractHyperCoord, id_eq]
      rw [heq]
      exact (measurable_regimeIdx_uncurry (sw :=
        fun θ : HyperSpace H R => pausedPath (θ .swTargetCells))
        (lamSw := fun θ => PathSample.logNorm (Real.log (1 / 600)) 1 (θ .swTargetRateG))
        (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp hc)
        (fun _ u => pausedPath_rightContinuous _ u)
        ((lp_measurable_logNorm _ _).comp hr)).comp (measurable_fst.prodMk measurable_const)
    have hm_tgp : Measurable fun p : UnifiedSpace H R =>
        PathSample.targetGP (extractHyper p.1) t := by
      have hmt : Measurable fun p : UnifiedSpace H R =>
          PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ) :=
        (lp_measurable_logNorm _ _).comp ((measurable_pi_apply (HyperCoord.targetModTimeG (H :=
          H) (R := R))).comp measurable_fst)
      have hm_tanh : Measurable Real.tanh := by
        have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
        rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
      have hgp : Measurable fun p : UnifiedSpace H R => (p.1 .targetModGP : ℝ≥0 → ℝ) :=
        (measurable_pi_apply (HyperCoord.targetModGP (H := H) (R := R))).comp measurable_fst
      have heq : (fun p : UnifiedSpace H R => PathSample.targetGP (extractHyper p.1) t)
          = fun p => (1 / PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ))
              * ∫ u in (t - PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ))..t,
                  Real.tanh (stationaryPath 1 1 (p.1 .targetModGP)
                    (u / PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ))) :=
                        funext fun p => by
        unfold PathSample.targetGP scaledBand Unisono.Spec.StreamingWorld.smoothBand; dsimp only
        simp only [extractHyper, extractHyperCoord, id_eq]
      rw [heq]; refine (measurable_const.div hmt).mul ?_
      have hjoint : Measurable fun q : UnifiedSpace H R × ℝ =>
          Real.tanh (stationaryPath 1 1 (q.1.1 .targetModGP)
            (q.2 / PathSample.logNorm (Real.log 180) (3 / 5) (q.1.1 .targetModTimeG : ℝ))) :=
        hm_tanh.comp ((measurable_stationaryPath_uncurry 1 1).comp
          ((hgp.comp measurable_fst).prodMk (measurable_snd.div (hmt.comp measurable_fst))))
      have hIoc : ∀ {lo hi : UnifiedSpace H R → ℝ}, Measurable lo → Measurable hi →
          Measurable fun p => ∫ u in Set.Ioc (lo p) (hi p),
            Real.tanh (stationaryPath 1 1 (p.1 .targetModGP)
              (u / PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ))) :=
                  fun {lo hi} hlo hhi => by
        let g : UnifiedSpace H R × ℝ → ℝ := fun q =>
          if lo q.1 < q.2 ∧ q.2 ≤ hi q.1 then
            Real.tanh (stationaryPath 1 1 (q.1.1 .targetModGP)
              (q.2 / PathSample.logNorm (Real.log 180) (3 / 5) (q.1.1 .targetModTimeG : ℝ))) else 0
        have hg : Measurable g := Measurable.ite
          ((measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
            (measurableSet_le measurable_snd (hhi.comp measurable_fst))) hjoint measurable_const
        have heq' : (fun p => ∫ u in Set.Ioc (lo p) (hi p),
              Real.tanh (stationaryPath 1 1 (p.1 .targetModGP)
                (u / PathSample.logNorm (Real.log 180) (3 / 5) (p.1 .targetModTimeG : ℝ))))
            = fun p => ∫ u, g (p, u) ∂volume := funext fun p => by
          rw [← integral_indicator measurableSet_Ioc]; congr 1; funext u
          by_cases hu : u ∈ Set.Ioc (lo p) (hi p)
          · rw [Set.indicator_of_mem hu]; exact (ite_eq_left hu).symm
          · rw [Set.indicator_of_notMem hu]; exact (ite_eq_right hu).symm
        rw [heq']; exact hg.stronglyMeasurable.integral_prod_right'.measurable
      exact (hIoc (measurable_const.sub hmt) measurable_const).sub
        (hIoc measurable_const (measurable_const.sub hmt))
    have hm_m : ∀ k : ℤ, Measurable fun p : UnifiedSpace H R =>
        PathSample.logNorm (Real.log (1 / 20)) (7 / 20) (p.1 (.targetRegimeParam 0 k) : ℝ)
          * Real.exp ((1 / 2) * sigmoid (p.1 (.targetRegimeParam 1 k) : ℝ)
            * PathSample.targetGP (extractHyper p.1) t) :=
      fun k => ((lp_measurable_logNorm _ _).comp ((measurable_pi_apply _).comp measurable_fst)).mul
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul
            (continuous_sigmoid.measurable.comp ((measurable_pi_apply _).comp measurable_fst))).mul
            hm_tgp))
    have hcomp : (fun p : UnifiedSpace H R => PathSample.targetLatencyAt (extractHyper p.1) t)
        = (fun q : ℤ × UnifiedSpace H R =>
            PathSample.logNorm (Real.log (1 / 20)) (7 / 20) (q.2.1 (.targetRegimeParam 0 q.1) : ℝ)
              * Real.exp ((1 / 2) * sigmoid (q.2.1 (.targetRegimeParam 1 q.1) : ℝ)
                * PathSample.targetGP (extractHyper q.2.1) t))
          ∘ fun p => (PathSample.targetRegime (extractHyper p.1) t, p) := funext fun p => by
      dsimp only [Function.comp_def]; unfold PathSample.targetLatencyAt; dsimp only
      simp only [extractHyper, extractHyperCoord, id_eq]
    rw [hcomp]; exact (measurable_from_prod_countable_right hm_m).comp (hm_reg.prodMk measurable_id)
  have hm_qC : Measurable fun p : UnifiedSpace H R =>
    ((extractHyper p.1) (.devQuantStepG none) : ℝ) :=
    (measurable_pi_apply (HyperCoord.devQuantStepG (H := H) (R := R) none)).comp measurable_fst
  have hm_qS : Measurable fun p : UnifiedSpace H R =>
    ((extractHyper p.1) (.devQuantStepG (some (dep.device r))) : ℝ) :=
    (measurable_pi_apply (HyperCoord.devQuantStepG (H := H) (R :=
      R) (some (dep.device r)))).comp measurable_fst
  have hm_qavg : Measurable fun p : UnifiedSpace H R =>
      zToR lBaseZ
        +
        (PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) ((extractHyper p.1) (.devQuantStepG none))
        + PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
          ((extractHyper p.1) (.devQuantStepG (some (dep.device r))))) / 2 :=
    measurable_const.add
      ((((lp_measurable_logNorm _ _).comp hm_qC).add
        ((lp_measurable_logNorm _ _).comp hm_qS)).div_const 2)
  have hE_meas : MeasurableSet {p : UnifiedSpace H R | mStart dep r p ≤ m ∧ ¬ TgtOk dep r p m} := by
    have hTgt_m : MeasurableSet {p : UnifiedSpace H R | TgtOk dep r p m} := by
      have heq : {p : UnifiedSpace H R | TgtOk dep r p m}
          = {p | max ((extractHyper p.1) (.devQuantStepG none))
            ((extractHyper p.1) (.devQuantStepG (some (dep.device r)))) ≤ 4}
            ∩ ⋃ c0 : ℕ, ({p | capIdx0 dep r p (20 * m) = c0}
              ∩ ⋂ c ∈ Finset.Icc (c0 - 3) (c0 + 23),
                ({p | zToR lBaseZ
                  +
                  (PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
                  ((extractHyper p.1) (.devQuantStepG none))
                    + PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
                      ((extractHyper p.1) (.devQuantStepG (some (dep.device r))))) / 2
                    ≤ PathSample.targetLatencyAt (extractHyper p.1)
                        (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (c * Bc))}
                ∩ {p | PathSample.targetLatencyAt (extractHyper p.1)
                        (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (c * Bc))
                            ≤ 475 / 1000})) := by
        ext p; simp only [TgtOk, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
          Set.mem_iInter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, capIdx0 dep r p (20 * m), rfl, h2⟩,
          fun ⟨h1, c0, hc0, h2⟩ => ⟨h1, hc0 ▸ h2⟩⟩
      rw [heq]
      exact (measurableSet_le (hm_qC.max hm_qS) measurable_const).inter
        (MeasurableSet.iUnion fun c0 =>
          ((measurableSet_singleton c0).preimage (measurable_capIdx0 dep r (20 * m))).inter
          (Finset.measurableSet_biInter _ fun c _ =>
            (measurableSet_le hm_qavg (hm_tgt_at c)).inter
              (measurableSet_le (hm_tgt_at c) measurable_const)))
    exact (measurableSet_le (measurable_mStart dep r) measurable_const).inter hTgt_m.compl
  refine measure_of_isClockStart_slice hE_meas
    (fun p => (fun c => PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (c
      * Bc), capIdx0 dep r p (20 * m)))
    (fun x y₁ y₂ => Prod.ext (funext fun c => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _)
      ((isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r (20 * m)))
    (fun q => 3400 ≤ q.2 ∧ q.1 (q.2 - 3) ≤ q.1 (q.2 + 23) ∧ q.1 (q.2 + 23) - q.1 (q.2 - 3)
      ≤ zToR lSupZ
      ∧ ∀ c ∈ Finset.Icc (q.2 - 3) (q.2 + 23), q.1 (q.2 - 3) ≤ q.1 c ∧ q.1 c ≤ q.1 (q.2 + 23))
    (fun q => {p | let θ := extractHyper p.1
      let qCap := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG none))
      let qSpk :=
        PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG (some (dep.device r))))
      ¬ (max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r)))) ≤ 4
        ∧ ∀ c ∈ Finset.Icc (q.2 - 3) (q.2 + 23),
            zToR lBaseZ + (qCap + qSpk) / 2 ≤ PathSample.targetLatencyAt θ (q.1 c)
              ∧ PathSample.targetLatencyAt θ (q.1 c) ≤ 475 / 1000)})
    (fun q _ => by
      have heq : {p : UnifiedSpace H R | let θ := extractHyper p.1
          let qCap := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG none))
          let qSpk :=
            PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
            (θ (.devQuantStepG (some (dep.device r))))
          ¬ (max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r)))) ≤ 4
            ∧ ∀ c ∈ Finset.Icc (q.2 - 3) (q.2 + 23),
                zToR lBaseZ + (qCap + qSpk) / 2 ≤ PathSample.targetLatencyAt θ (q.1 c)
                  ∧ PathSample.targetLatencyAt θ (q.1 c) ≤ 475 / 1000)}
          = ({p | max ((extractHyper p.1) (.devQuantStepG none))
            ((extractHyper p.1) (.devQuantStepG (some (dep.device r)))) ≤ 4}
            ∩ ⋂ c ∈ Finset.Icc (q.2 - 3) (q.2 + 23),
                ({p | zToR lBaseZ
                  +
                  (PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
                  ((extractHyper p.1) (.devQuantStepG none))
                    + PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
                      ((extractHyper p.1) (.devQuantStepG (some (dep.device r))))) / 2
                    ≤ PathSample.targetLatencyAt (extractHyper p.1) (q.1 c)}
                ∩ {p | PathSample.targetLatencyAt (extractHyper p.1) (q.1 c) ≤ 475 / 1000}))ᶜ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter]
      rw [heq]
      exact ((measurableSet_le (hm_qC.max hm_qS) measurable_const).inter
        (Finset.measurableSet_biInter _ fun c _ =>
          (measurableSet_le hm_qavg (hm_tgt_det (q.1 c))).inter
            (measurableSet_le (hm_tgt_det (q.1 c)) measurable_const))).compl)
    (fun q _ x₁ x₂ y => by
      simp only [Set.mem_ofPred_eq, (isClockStart_indep_dist dep x₁ x₂ y).2.2.2.2.2.1,
        (isClockStart_indep_dist dep x₁ x₂ y).2.2.2.2.2.2])
    (fun p ⟨hm, hnot⟩ => by
      set c0 := capIdx0 dep r p (20 * m)
      have hc0_lo : 3400 ≤ c0 := (capIdx_props hC r p hm (le_refl _) (by omega)).2.1
      have hmono : ∀ {a b : ℕ}, a ≤ b
        → PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (a * Bc)
          ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (b * Bc) := fun hab =>
        (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
          (extractRegular p.1 p.2) dep).monotone
          (Nat.mul_le_mul_right Bc hab)
      have hspan : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c0 + 23) * Bc)
          - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((c0 - 3) * Bc)
              ≤ zToR lSupZ := by
        have hle : (c0 - 3) * Bc ≤ (c0 + 23) * Bc := Nat.mul_le_mul_right Bc (by omega)
        have hsub :=
          (unifiedWorld_capture_sub_bounds dep p (m := (c0 - 3) * Bc) (n := (c0 + 23) * Bc) hle).2
        have hdiff : ((((c0 + 23) * Bc : ℕ) : ℝ) - (((c0 - 3) * Bc : ℕ) : ℝ)) / dep.rate
            ≤ zToR (26 * dHiZ) := by
          rw [← Nat.cast_sub hle, ← Nat.sub_mul, show c0 + 23 - (c0 - 3)
            = 26 by omega, Nat.cast_mul, mul_div_assoc]
          have hd : (Bc : ℝ) / dep.rate ≤ zToR dHiZ := by
            rw [show zToR dHiZ = 7 / 2000 by unfold zToR dHiZ zScale; norm_num]; exact hC.hcapDur_hi
          have h26 : (26 : ℝ) * zToR dHiZ = zToR (26 * dHiZ) := by unfold zToR; push_cast; ring
          linarith [mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 26)]
        have h2 := mul_le_mul exp_emk_bounds.2.1 hdiff
          (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)) dep.rate_pos.le)
          (le_trans (Real.exp_pos _).le exp_emk_bounds.2.1)
        exact (hsub.trans h2).trans (by rw [mul_comm]; exact zMulHi_ge (26 * dHiZ) ekZ)
      exact ⟨⟨hc0_lo, hmono (by omega), hspan, fun c hc =>
        ⟨hmono (Finset.mem_Icc.mp hc).1, hmono (Finset.mem_Icc.mp hc).2⟩⟩, hnot⟩)
    (fun q hq => prob_not_TgtOk_det dep r hq.2.1 hq.2.2.1 q.2 q.1 hq.2.2.2)

end EventBoundsTgt

section EventBoundsBlockSafe

open Unisono.Spec.GenerativeWorld (Cells pausedPath pausedPath_monotone pausedPath_rightContinuous)

private theorem measurable_decide' {α : Type*} [MeasurableSpace α] {P : α → Prop} [DecidablePred P]
    (hP : MeasurableSet {x | P x}) : Measurable fun x => decide (P x) := by
  have : (fun x => decide (P x)) = fun x => if P x then true else false := funext fun x => by
    by_cases h : P x <;> simp [h]
  rw [this]; exact Measurable.ite hP measurable_const measurable_const

private theorem measurable_finset_inf' {α : Type*} [MeasurableSpace α] {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x => s.inf' hs fun i => f i x := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
      by_cases hne : s.Nonempty
      · have heq : (fun x => (Finset.cons a s ha).inf' hs fun i => f i x)
            = fun x => min (f a x) (s.inf' hne fun i => f i x) := funext fun x => by
          rw [Finset.inf'_cons hne]
        rw [heq]; exact (hf a (Finset.mem_cons_self a s)).min
          (ih hne fun i hi => hf i (Finset.mem_cons_of_mem hi))
      · have hs_emp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst hs_emp
        have heq : (fun x => (Finset.cons a ∅ ha).inf' hs fun i => f i x) = f a :=
            funext fun x => by
          simp
        rw [heq]; exact hf a (Finset.mem_cons_self a ∅)

private theorem accBlocksOf_eq_filter_last (D : ℝ) (tcb : ℕ → ℝ) (b : ℕ) :
    accBlocksOf D tcb b
      = ((lastBlocks 262 b).drop ((lastBlocks 262 b).length - 131)).filter
          (pauseGateAccepts 131 (gateTol physRateBound 131 D) D
            (ringValue D Prod.fst (deviceRing 262 tcb (fun _ => 0) b))) := by
  unfold accBlocksOf deviceRing; dsimp only
  rw [← List.map_drop, List.map_map, List.length_map]
  simp only [Function.comp_def, List.map_id']

private theorem accBlocksOf_nodup_and_mem (D : ℝ) (tcb : ℕ → ℝ) (b : ℕ) :
    (accBlocksOf D tcb b).Nodup ∧ ∀ j ∈ accBlocksOf D tcb b, b - 130 ≤ j ∧ j ≤ b := by
  rw [accBlocksOf_eq_filter_last]
  have hnd : ((lastBlocks 262 b).drop ((lastBlocks 262 b).length - 131)).Nodup := by
    unfold lastBlocks; rw [List.length_range', List.drop_range']; exact List.nodup_range'
  refine ⟨hnd.filter _, fun j hj => ?_⟩
  have h1 := (List.mem_filter.mp hj).1
  unfold lastBlocks at h1; rw [List.length_range', List.drop_range', List.mem_range'_1] at h1
  omega

private theorem measurable_pauseGate_ring (D : ℝ) {tcb : UnifiedSpace H R → ℕ → ℝ}
    (htcb : ∀ i, Measurable fun p => tcb p i) (b j : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      pauseGateAccepts 131 (gateTol physRateBound 131 D) D
        (ringValue D Prod.fst (deviceRing 262 (tcb p) (fun _ => 0) b)) j := by
  have hm_rv : ∀ k : ℕ, Measurable fun p : UnifiedSpace H R =>
      ringValue D Prod.fst (deviceRing 262 (tcb p) (fun _ => 0) b) k := fun k => by
    have hcomp : ∀ p, ringValue D Prod.fst (deviceRing 262 (tcb p) (fun _ => 0) b) k
        = match (lastBlocks 262 b).find? (fun i => decide (i = k)) with
          | some i => tcb p i
          | none => match (lastBlocks 262 b).head? with
            | some i => tcb p i + ((k : ℝ) - (i : ℝ)) * D
            | none => (k : ℝ) * D := fun p => by
      unfold ringValue deviceRing; rw [List.find?_map, List.head?_map]
      have hfn : (fun e : ℕ × ℝ × ℝ => decide (e.1 = k)) ∘ (fun i => (i, tcb p i, (0 : ℝ)))
          = fun i => decide (i = k) := rfl
      rw [hfn]
      cases (lastBlocks 262 b).find? (fun i => decide (i = k)) with
      | some i => rfl
      | none =>
          simp only [Option.map_none]
          cases (lastBlocks 262 b).head? <;> rfl
    simp_rw [hcomp]
    cases (lastBlocks 262 b).find? (fun i => decide (i = k)) with
    | some i => exact htcb i
    | none =>
        cases (lastBlocks 262 b).head? with
        | some i => exact (htcb i).add measurable_const
        | none => exact measurable_const
  unfold pauseGateAccepts slidingMinEnv
  exact measurable_decide' (measurableSet_le
    (((hm_rv j).sub measurable_const).sub
      (measurable_finset_inf' _ fun k _ => (hm_rv k).sub measurable_const))
    measurable_const)

private theorem measurable_hNAt [DecidableEq H] (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => hNAt dep r p b := by
  have hle_m : ∀ k : ℕ, MeasurableSet {p : UnifiedSpace H R | hNAt dep r p b ≤ k} := fun k => by
    have heq : {p : UnifiedSpace H R | hNAt dep r p b ≤ k}
        = ⋃ c ∈ Finset.range (k + 1),
            {p | ((unifiedWorld dep p).speaker r).asked b
                < (unifiedWorld dep p).source.handed c} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, hNAt]
      constructor
      · intro h; exact ⟨Nat.find (exists_handed_gt dep r p b), by omega,
          Nat.find_spec (exists_handed_gt dep r p b)⟩
      · rintro ⟨c, hc, hlt⟩; exact (Nat.find_min' (exists_handed_gt dep r p b) hlt).trans (by omega)
    rw [heq]; exact Finset.measurableSet_biUnion _ fun c _ =>
      measurableSet_lt ((unifiedWorld_measurableWorld dep).asked r b)
        ((unifiedWorld_measurableWorld dep).handed c)
  intro s _
  rw [show (fun p : UnifiedSpace H R => hNAt dep r p b) ⁻¹' s
    = ⋃ n ∈ s, (fun p => hNAt dep r p b) ⁻¹' {n} by ext p; simp]
  refine MeasurableSet.biUnion s.to_countable fun n _ => ?_
  cases n with
  | zero => rw [show _ ⁻¹' {0} = {p | hNAt dep r p b ≤ 0} by ext p; simp]; exact hle_m 0
  | succ k =>
      rw [show _ ⁻¹' {k + 1} = {p | hNAt dep r p b ≤ k + 1} \ {p | hNAt dep r p b ≤ k} by
        ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
          Set.mem_ofPred_eq]; omega]
      exact (hle_m (k + 1)).diff (hle_m k)

private theorem measurable_bRefAt [DecidableEq H] (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => bRefAt dep r p b := by
  have hm_n : ∀ n : ℕ, Measurable fun p : UnifiedSpace H R =>
      ((List.range n).filter fun c => (unifiedWorld dep p).source.kept c).getLast?.getD 0 :=
          fun n => by
    have hm_list : ∀ l : List ℕ, Measurable fun p : UnifiedSpace H R =>
        (l.filter fun c => (unifiedWorld dep p).source.kept c).getLast?.getD 0 := fun l => by
      induction l with
      | nil => exact measurable_const
      | cons a tl ih =>
          have heq : (fun p : UnifiedSpace H R =>
                ((a :: tl).filter fun c => (unifiedWorld dep p).source.kept c).getLast?.getD 0)
              = fun p => if (tl.filter fun c => (unifiedWorld dep p).source.kept c) = [] then
                  if (unifiedWorld dep p).source.kept a then a else 0
                else (tl.filter fun c => (unifiedWorld dep p).source.kept c).getLast?.getD 0 :=
                    funext fun p => by
            simp only [List.filter_cons]
            cases htl : tl.filter (fun c => (unifiedWorld dep p).source.kept c) with
            | nil => cases (unifiedWorld dep p).source.kept a <;> simp
            | cons x xs => cases (unifiedWorld dep p).source.kept a <;> simp
          rw [heq]
          have hnil : MeasurableSet {p : UnifiedSpace H R |
              (tl.filter fun c => (unifiedWorld dep p).source.kept c) = []} := by
            have : {p : UnifiedSpace H R | (tl.filter fun c => (unifiedWorld dep p).source.kept c)
              = []}
                = ⋂ c ∈ tl.toFinset, {p | (unifiedWorld dep p).source.kept c = false} := by
              ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter, List.mem_toFinset,
                List.filter_eq_nil_iff]
              exact ⟨fun h c hc => Bool.eq_false_iff.mpr (h c hc),
                fun h c hc => by rw [h c hc]; decide⟩
            rw [this]; exact Finset.measurableSet_biInter _ fun c _ =>
              (measurableSet_singleton false).preimage
                ((unifiedWorld_measurableWorld dep).source_kept c)
          exact Measurable.ite hnil (Measurable.ite
            ((measurableSet_singleton true).preimage
              ((unifiedWorld_measurableWorld dep).source_kept a))
            measurable_const measurable_const) ih
    exact hm_list (List.range n)
  exact measurable_nat_comp hm_n (measurable_hNAt dep r b)

def isGpH (x : Option (Fin R)) : HyperCoord H R → Bool
  | .devRegimeParam x' i _ => !(decide (x' = x) && (decide (i = 2) || decide (i = 3)))
  | .devModGP x' i => !(decide (x' = x) && decide (i = 1))
  | _ => true

def isGpD (x : Option (Fin R)) : DynCoord H R → Bool
  | .devReportGP x' => !decide (x' = x)
  | _ => true

def isOutUD (x : Option (Fin R)) : DynCoord H R → Bool
  | .devOutU x' _ => !decide (x' = x)
  | _ => true

private theorem prob_devGpErr_one_le [DecidableEq H] (dep : Deployment H R) (x : Option (Fin R))
    (t : Time) {epsZ : ℤ} (heps : 0 < epsZ)
    (u : HyperSub H R (isGpH x) true × DynSub H R (isGpD x) true) :
    let P := isGpH (H := H) x; let Q := isGpD (H := H) x
    unifiedSubMeasure P Q false {y | zToR epsZ
      < devGpErrAt (extractHyper (mergeUnified P Q (u, y)).1)
      (extractDyn (mergeUnified P Q (u, y)).2) dep x t} ≤ ENNReal.ofReal (zToR (pGpOneZ epsZ))
    ∧ unifiedSubMeasure P Q false {y | devGpErrAt (extractHyper (mergeUnified P Q (u, y)).1)
      (extractDyn (mergeUnified P Q (u, y)).2) dep x t < -zToR epsZ}
          ≤ ENNReal.ofReal (zToR (pGpOneZ epsZ)) := by
  intro P Q
  set h := PathSample.devHost dep x
  set sw : Time → ℝ := pausedPath (u.1 ⟨.swHostCells h, rfl⟩)
  set lam : ℝ := PathSample.logNorm (Real.log (1 / 300)) 1 (u.1 ⟨.swHostRateG h, rfl⟩)
  set τ : ℝ := PathSample.logNorm (Real.log 120) (3 / 5) (u.1 ⟨.devModTimeG x 1, rfl⟩)
  set rT : ℝ := PathSample.logNorm (Real.log 2) (3 / 5) (u.1 ⟨.devReportTimeG x, rfl⟩)
  set m0 : ℤ := regimeIdx sw lam t
  set c2 : {c : HyperCoord H R // P c = false} := ⟨.devRegimeParam x 2 m0, by simp [P, isGpH]⟩
  set c3 : {c : HyperCoord H R // P c = false} := ⟨.devRegimeParam x 3 m0, by simp [P, isGpH]⟩
  set cw : {c : HyperCoord H R // P c = false} := ⟨.devModGP x 1, by simp [P, isGpH]⟩
  set cg : {c : DynCoord H R // Q c = false} := ⟨.devReportGP x, by simp [Q, isGpD]⟩
  have hpt : ∀ y : HyperSub H R P false × DynSub H R Q false,
      devGpErrAt (extractHyper (mergeUnified P Q (u, y)).1) (extractDyn (mergeUnified P Q (u,
        y)).2) dep x t
      = ((1 / 10000 : ℝ) * Real.exp ((2 / 5) * (y.1 c2 : ℝ))
          * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (y.1 c3 : ℝ))
              * Real.tanh (stationaryPath 1 1 (y.1 cw : ℝ≥0 → ℝ) (t / τ))))
        * stationaryPath 1 1 (y.2 cg : ℝ≥0 → ℝ) (t / rT) := fun y => by
    unfold devGpErrAt PathSample.hostRegime PathSample.hostSwRate PathSample.devGP; dsimp only
    have hsw : (extractHyper (mergeUnified P Q (u, y)).1) (.swHostCells h) = sw := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH, sw]
    have hlr : (extractHyper (mergeUnified P Q (u, y)).1) (.swHostRateG h)
        = u.1 ⟨.swHostRateG h, rfl⟩ := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH]
    have hm_eq : regimeIdx ((extractHyper (mergeUnified P Q (u, y)).1) (.swHostCells h))
        (PathSample.logNorm (Real.log (1 / 300)) 1
          ((extractHyper (mergeUnified P Q (u, y)).1) (.swHostRateG h))) t = m0 := by rw [hsw, hlr]
    rw [show PathSample.devHost dep x = h from rfl, hm_eq]
    have hτ' : (extractHyper (mergeUnified P Q (u, y)).1) (.devModTimeG x 1)
        = u.1 ⟨.devModTimeG x 1, rfl⟩ := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH]
    have hr' : (extractHyper (mergeUnified P Q (u, y)).1) (.devReportTimeG x)
        = u.1 ⟨.devReportTimeG x, rfl⟩ := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH]
    have hc2 : (extractHyper (mergeUnified P Q (u, y)).1) (.devRegimeParam x 2 m0) = y.1 c2 := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH, c2]
    have hc3 : (extractHyper (mergeUnified P Q (u, y)).1) (.devRegimeParam x 3 m0) = y.1 c3 := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH, c3]
    have hcw : (extractHyper (mergeUnified P Q (u, y)).1) (.devModGP x 1)
        = stationaryPath 1 1 (y.1 cw : ℝ≥0 → ℝ) := by
      simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH, cw]
    have hcg : (extractDyn (mergeUnified P Q (u, y)).2) (.devReportGP x)
        = stationaryPath 1 1 (y.2 cg : ℝ≥0 → ℝ) := by
      simp [extractDyn, extractDynCoord, mergeUnified, mergePi, Q, isGpD, cg]
    rw [hτ', hr', hc2, hc3, hcw, hcg]
    have hln : PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (y.1 c2 : ℝ)
        = (1 / 10000 : ℝ) * Real.exp ((2 / 5) * (y.1 c2 : ℝ)) := by
      unfold PathSample.logNorm; rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [hln]
  have hbound_pos_neg : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      unifiedSubMeasure P Q false {y | zToR epsZ < sgn * devGpErrAt
        (extractHyper (mergeUnified P Q (u, y)).1) (extractDyn (mergeUnified P Q (u, y)).2) dep x t}
      ≤ ENNReal.ofReal (zToR (pGpOneZ epsZ)) := fun sgn hsgn => by
    have hm_tanh : Measurable Real.tanh := by
      have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
      rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
    have hm_c2 : Measurable fun yH : HyperSub H R P false => (yH c2 : ℝ) := measurable_pi_apply c2
    have hm_c3 : Measurable fun yH : HyperSub H R P false => (yH c3 : ℝ) := measurable_pi_apply c3
    have hm_cw : Measurable fun yH : HyperSub H R P false => (yH cw : ℝ≥0 → ℝ) :=
      measurable_pi_apply cw
    have hm_cg : Measurable fun yD : DynSub H R Q false => (yD cg : ℝ≥0 → ℝ) :=
      measurable_pi_apply cg
    have hm_set : MeasurableSet {y : HyperSub H R P false × DynSub H R Q false |
        zToR epsZ < sgn * devGpErrAt (extractHyper (mergeUnified P Q (u, y)).1)
          (extractDyn (mergeUnified P Q (u, y)).2) dep x t} := by
      simp_rw [hpt]
      exact measurableSet_lt measurable_const (measurable_const.mul
        (((measurable_const.mul
          (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hm_c2.comp measurable_fst)))).mul
          (Real.continuous_exp.measurable.comp ((continuous_sigmoid.measurable.comp
            (measurable_const.add (measurable_const.mul (hm_c3.comp measurable_fst)))).mul
            (hm_tanh.comp
              ((measurable_stationaryPath_apply 1 1 (t / τ)).comp
              (hm_cw.comp measurable_fst)))))).mul
          ((measurable_stationaryPath_apply 1 1 (t / rT)).comp (hm_cg.comp measurable_snd))))
    unfold unifiedSubMeasure; rw [Measure.prod_apply hm_set]
    have hD_eq : ∀ yH : HyperSub H R P false,
        dynSubMeasure Q false (Prod.mk yH ⁻¹' {y | zToR epsZ < sgn * devGpErrAt
          (extractHyper (mergeUnified P Q (u, y)).1) (extractDyn (mergeUnified P Q (u,
            y)).2) dep x t})
        = gaussianReal 0 1 (Set.Ioi (zToR epsZ / ((1 / 10000 : ℝ) * Real.exp ((2 / 5) * (yH c2 : ℝ))
            * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c3 : ℝ))
                * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))))) := fun yH => by
      set A := (1 / 10000 : ℝ) * Real.exp ((2 / 5) * (yH c2 : ℝ))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c3 : ℝ))
            * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))
      have hA : 0 < A := by positivity
      have hlawG : (dynSubMeasure Q false).map ((fun w => stationaryPath 1 1 w (t / rT))
            ∘ fun yD : DynSub H R Q false => (yD cg : ℝ≥0 → ℝ))
          = gaussianReal 0 1 := by
        unfold dynSubMeasure
        rw [← Measure.map_map (measurable_stationaryPath_apply 1 1 (t / rT)) hm_cg,
          (hasLaw_infinitePi_eval (fun j : {j // Q j = false} => dynCoordLaw j.1) cg).map_eq]
        exact (stationaryPath_eval_hasLaw (t / rT)).map_eq
      rcases hsgn with rfl | rfl
      · have hpre : Prod.mk yH ⁻¹' {y | zToR epsZ < 1
          * devGpErrAt (extractHyper (mergeUnified P Q (u, y)).1)
              (extractDyn (mergeUnified P Q (u, y)).2) dep x t}
            = ((fun w => stationaryPath 1 1 w (t / rT)) ∘ fun yD : DynSub H R Q false =>
              (yD cg : ℝ≥0 → ℝ))
                ⁻¹' Set.Ioi (zToR epsZ / A) := by
          ext yD
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, Function.comp_def,
            hpt (yH, yD), one_mul]
          change zToR epsZ < A * _ ↔ _
          exact (div_lt_iff₀' hA).symm
        rw [hpre,
          ← Measure.map_apply ((measurable_stationaryPath_apply 1 1 (t / rT)).comp hm_cg)
          measurableSet_Ioi, hlawG]
      · have hpre : Prod.mk yH ⁻¹' {y | zToR epsZ < -1
          * devGpErrAt (extractHyper (mergeUnified P Q (u, y)).1)
              (extractDyn (mergeUnified P Q (u, y)).2) dep x t}
            = ((fun w => stationaryPath 1 1 w (t / rT)) ∘ fun yD : DynSub H R Q false =>
              (yD cg : ℝ≥0 → ℝ))
                ⁻¹' Set.Iio (-(zToR epsZ / A)) := by
          ext yD
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iio, Function.comp_def,
            hpt (yH, yD)]
          change zToR epsZ < -1 * (A * _) ↔ _
          have : -(zToR epsZ / A) = (-zToR epsZ) / A := by ring
          rw [this, lt_div_iff₀' hA]; constructor <;> intro h <;> linarith
        rw [hpre,
          ← Measure.map_apply ((measurable_stationaryPath_apply 1 1 (t / rT)).comp hm_cg)
          measurableSet_Iio,
          hlawG, gaussianReal_Iio_neg]
    simp_rw [hD_eq]
    let μP := fun c : {c // P c = false} => hyperCoordLaw c.1
    have hind_all := iIndepFun_infinitePi (P := μP) (X := fun _ => id) (fun _ => measurable_id)
    have hne23 : c2 ≠ c3 := fun he => by have := congrArg Subtype.val he; simp [c2, c3] at this
    have hne2w : c2 ≠ cw := fun he => by have := congrArg Subtype.val he; cases this
    have hne3w : c3 ≠ cw := fun he => by have := congrArg Subtype.val he; cases this
    have hlaw2 : HasLaw (fun yH : HyperSub H R P false =>
      (yH c2 : ℝ)) (gaussianReal 0 1) (hyperSubMeasure P false) :=
      hasLaw_infinitePi_eval μP c2
    have hlaw3 : HasLaw (fun yH : HyperSub H R P false =>
      (yH c3 : ℝ)) (gaussianReal 0 1) (hyperSubMeasure P false) :=
      hasLaw_infinitePi_eval μP c3
    have hlaww : HasLaw (fun yH : HyperSub H R P false => stationaryPath 1 1 (yH cw : ℝ≥0
      → ℝ) (t / τ))
        (gaussianReal 0 1) (hyperSubMeasure P false) := by
      refine ⟨((measurable_stationaryPath_apply 1 1 (t / τ)).comp hm_cw).aemeasurable, ?_⟩
      change (Measure.infinitePi μP).map ((fun y => stationaryPath 1 1 y (t / τ)) ∘ fun yH => yH cw)
        = _
      rw [← Measure.map_map (measurable_stationaryPath_apply 1 1 (t / τ)) hm_cw,
        (hasLaw_infinitePi_eval μP cw).map_eq]
      exact (stationaryPath_eval_hasLaw (t / τ)).map_eq
    have hlaw3w : HasLaw (fun yH : HyperSub H R P false =>
      ((yH c3 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) (hyperSubMeasure P false) :=
      ⟨hlaw3.aemeasurable.prodMk hlaww.aemeasurable, by
        have hind3w :=
          (hind_all.indepFun hne3w).comp measurable_id (measurable_stationaryPath_apply 1 1 (t / τ))
        exact
          ((indepFun_iff_map_prod_eq_prod_map_map hlaw3.aemeasurable hlaww.aemeasurable).mp
          hind3w).trans
          (by rw [hlaw3.map_eq, hlaww.map_eq])⟩
    have hdisj : Disjoint ({c2} : Set {c // P c = false}) {c3, cw} :=
      Set.disjoint_singleton_left.mpr fun hm => by
        rcases hm with h | h; exact hne23 h; exact hne2w h
    have hlaw_all : HasLaw (fun yH : HyperSub H R P false =>
          ((yH c2 : ℝ), ((yH c3 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ))))
        ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))
          (hyperSubMeasure P false) :=
      ⟨hlaw2.aemeasurable.prodMk hlaw3w.aemeasurable, by
        have hset := iIndepFun.indepFun_set₀ hdisj hind_all fun i =>
          (measurable_pi_apply i).aemeasurable
        have hm_s2 : Measurable fun f : (i : ({c2} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨c2, Set.mem_singleton c2⟩ : ℝ) := measurable_pi_apply _
        have hm_s3 : Measurable fun f : (i : ({c3, cw} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨c3, Or.inl rfl⟩ : ℝ) := measurable_pi_apply _
        have hm_sw : Measurable fun f : (i : ({c3, cw} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨cw, Or.inr rfl⟩ : ℝ≥0 → ℝ) := measurable_pi_apply _
        have hind2 : IndepFun (fun yH : HyperSub H R P false => (yH c2 : ℝ))
            (fun yH => ((yH c3 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0
              → ℝ) (t / τ))) (hyperSubMeasure P false) :=
          hset.comp hm_s2 (hm_s3.prodMk ((measurable_stationaryPath_apply 1 1 (t / τ)).comp hm_sw))
        exact
          ((indepFun_iff_map_prod_eq_prod_map_map hlaw2.aemeasurable hlaw3w.aemeasurable).mp
          hind2).trans
          (by rw [hlaw2.map_eq, hlaw3w.map_eq])⟩
    let G : ℝ × ℝ × ℝ → ℝ≥0∞ := fun q => gaussianReal 0 1 (Set.Ioi (zToR epsZ
      / ((1 / 10000 : ℝ) * Real.exp ((2 / 5) * q.1)
        * Real.exp (sigmoid (-1 / 2 + q.2.1 / 2) * Real.tanh q.2.2))))
    have hmG : Measurable G := by
      have hant : Antitone fun a : ℝ => gaussianReal 0 1 (Set.Ioi a) :=
        fun _ _ hab => measure_mono (Set.Ioi_subset_Ioi hab)
      exact hant.measurable.comp (measurable_const.div
        ((measurable_const.mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))).mul
          (Real.continuous_exp.measurable.comp ((continuous_sigmoid.measurable.comp
            (measurable_const.add ((measurable_fst.comp measurable_snd).div_const 2))).mul
            (hm_tanh.comp (measurable_snd.comp measurable_snd))))))
    have hmap :=
      lintegral_map' (μ := hyperSubMeasure P false) hmG.aemeasurable hlaw_all.aemeasurable
    rw [hlaw_all.map_eq] at hmap
    have hG_int : ∫⁻ yH,
      gaussianReal 0 1 (Set.Ioi (zToR epsZ / ((1 / 10000 : ℝ) * Real.exp ((2 / 5) * (yH c2 : ℝ))
            * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c3 : ℝ))
                * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0
                  → ℝ) (t / τ)))))) ∂hyperSubMeasure P false
        = ∫⁻ q : ℝ × ℝ, ∫⁻ z : ℝ, G (z,
            q) ∂gaussianReal 0 1 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      have heq : (fun yH : HyperSub H R P false => gaussianReal 0 1 (Set.Ioi (zToR epsZ
            / ((1 / 10000 : ℝ) * Real.exp ((2 / 5) * (yH c2 : ℝ))
              * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (yH c3 : ℝ))
                * Real.tanh (stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ)))))))
          = fun yH =>
              G ((yH c2 : ℝ), ((yH c3 : ℝ), stationaryPath 1 1 (yH cw : ℝ≥0 → ℝ) (t / τ))) := by
        funext yH; dsimp only [G]; congr 5; ring_nf
      rw [heq, ← hmap, MeasureTheory.lintegral_prod G hmG.aemeasurable,
        MeasureTheory.lintegral_lintegral_swap hmG.aemeasurable]
    rw [hG_int]
    have heps_pos : 0 < zToR epsZ := div_pos (by exact_mod_cast heps) zScale_pos_real
    let hInner : ℝ → ℝ := fun v =>
      (∫⁻ z,
        gaussianReal 0 1 (Set.Ioi (zToR epsZ / ((1 / 10000 : ℝ) * max 1 v * Real.exp ((2 / 5)
        * z))))
        ∂gaussianReal 0 1).toReal
    have hfin_v : ∀ v : ℝ, ∫⁻ z,
      gaussianReal 0 1 (Set.Ioi (zToR epsZ / ((1 / 10000 : ℝ) * max 1 v * Real.exp ((2 / 5) * z))))
          ∂gaussianReal 0 1 ≠ ⊤ := fun v => by
      have hle1 : ∫⁻ z,
        gaussianReal 0 1 (Set.Ioi (zToR epsZ / ((1 / 10000 : ℝ) * max 1 v * Real.exp ((2 / 5)
        * z))))
            ∂gaussianReal 0 1 ≤ (1 : ℝ≥0∞) :=
        (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun _ => prob_le_one).trans_eq
          (by rw [lintegral_const, measure_univ, mul_one])
      exact (hle1.trans_lt ENNReal.one_lt_top).ne
    have hInner_mono : Monotone hInner := fun a b hab =>
      (ENNReal.toReal_le_toReal (hfin_v a) (hfin_v b)).mpr
      (lintegral_mono fun z =>
        measure_mono (Set.Ioi_subset_Ioi (div_le_div_of_nonneg_left heps_pos.le
        (mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 a)))
          (Real.exp_pos _))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (max_le_max_left 1 hab) (by norm_num)) (Real.exp_pos _).le))))
    have hInner_le : ∀ v : ℤ, zScale ≤ v → v ≤ eHiZ →
        hInner (zToR v) ≤ zToR (zAbelPos (fun z =>
          zGtailHi (zDivLo epsZ (zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2
              * z / 5))))) cutsZZ (zScale / 2)) := by
      intro v hv1 _
      have hv_ge1 : 1 ≤ zToR v := by
        unfold zToR; rw [le_div_iff₀ zScale_pos_real, one_mul]; exact_mod_cast hv1
      have hcuts_ok : ∀ c ∈ (0 :: cutsZZ), 0 ≤ c ∧ 2 * c / 5 ≤ 16 * zScale ∧ 5 * (2 * c / 5) = 2 * c
          ∧ 0 < zExpHi (2 * c / 5) := by decide +kernel
      have hpt_z : ∀ c ∈ (0 :: cutsZZ), ∀ g ≤ zToR c,
          (gaussianReal 0 1 (Set.Ioi (zToR epsZ / ((1 / 10000 : ℝ) * max 1 (zToR v)
            * Real.exp ((2 / 5) * g))))).toReal
          ≤ zToR (zGtailHi (zDivLo epsZ (zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2
              * c / 5))))) := by
        intro c hc g hg
        obtain ⟨_, h16, hdiv5, hexp_pos⟩ := hcuts_ok c hc
        have hm1_pos : 0 < zMulHi (zScale / 10000) v := by
          have h1 : zScale ≤ (zScale / 10000) * v := by
            have : (10000 : ℤ) ≤ zScale / 10000 := by unfold zScale; decide
            nlinarith [hv1, zScale_pos_int]
          unfold zMulHi; unfold zScale at h1 ⊢; omega
        have hmul_pos : 0 < zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2 * c / 5)) := by
          set K := zMulHi (zScale / 10000) v; set E := zExpHi (2 * c / 5)
          have h1 : 1 ≤ K * E := by nlinarith [hm1_pos, hexp_pos]
          unfold zMulHi; unfold zScale; omega
        have harg : (2 / 5 : ℝ) * g ≤ zToR (2 * c / 5) := by
          have h5 : (5 : ℝ) * ((2 * c / 5 : ℤ) : ℝ) = 2 * (c : ℝ) := by exact_mod_cast hdiv5
          have h2c : zToR (2 * c / 5) = (2 / 5 : ℝ) * zToR c := by
            unfold zToR; rw [show ((2 * c / 5 : ℤ) : ℝ) = (2 / 5 : ℝ) * (c : ℝ) by linarith]; ring
          linarith
        have hden : (1 / 10000 : ℝ) * max 1 (zToR v) * Real.exp ((2 / 5) * g)
            ≤ zToR (zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2 * c / 5))) := by
          rw [max_eq_right hv_ge1]
          have h1 : (1 / 10000 : ℝ) * zToR v ≤ zToR (zMulHi (zScale / 10000) v) := by
            rw [show (1 / 10000 : ℝ) = zToR (zScale / 10000) by unfold zToR zScale; norm_num]
            exact zMulHi_ge _ _
          exact (mul_le_mul h1 ((Real.exp_le_exp.mpr harg).trans (zExpHi_ge h16))
            (Real.exp_pos _).le (le_trans (by positivity) h1)).trans (zMulHi_ge _ _)
        have hcut : zToR (zDivLo epsZ (zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2 * c / 5))))
            ≤ zToR epsZ / ((1 / 10000 : ℝ) * max 1 (zToR v) * Real.exp ((2 / 5) * g)) :=
          (zDivLo_le epsZ hmul_pos).trans (div_le_div_of_nonneg_left heps_pos.le
            (mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)))
              (Real.exp_pos _)) hden)
        have hmeas :=
          (measure_mono (Set.Ioi_subset_Ioi hcut)).trans (gaussianReal_Ioi_le_zGtailHi _)
        have hnn : 0
          ≤ zToR (zGtailHi (zDivLo epsZ (zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2
          * c / 5))))) :=
          div_nonneg (by
            exact_mod_cast zGtailHi_nonneg
              (zDivLo epsZ (zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2 * c / 5)))))
            zScale_pos_real.le
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas).trans
          (by rw [ENNReal.toReal_ofReal hnn])
      have hlint : ∫⁻ z,
        gaussianReal 0 1 (Set.Ioi (zToR epsZ / ((1 / 10000 : ℝ) * max 1 (zToR v) * Real.exp ((2 / 5)
        * z))))
            ∂gaussianReal 0 1
          ≤ ENNReal.ofReal (zToR (zAbelPos (fun z =>
              zGtailHi (zDivLo epsZ (zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2
                  * z / 5))))) cutsZZ (zScale / 2))) := by
        have heq : (fun z => gaussianReal 0 1 (Set.Ioi (zToR epsZ / ((1 / 10000 : ℝ)
          * max 1 (zToR v) * Real.exp ((2 / 5) * z)))))
            = fun z =>
              ENNReal.ofReal (gaussianReal 0 1 (Set.Ioi (zToR epsZ / ((1 / 10000 : ℝ)
              * max 1 (zToR v) * Real.exp ((2 / 5) * z))))).toReal :=
          funext fun z => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        rw [heq]
        exact lintegral_gaussian_le_zAbelPos (by decide +kernel) (by decide +kernel)
          (fun _ => zGtailHi_nonneg _)
          (fun g hg => hpt_z 0 List.mem_cons_self g (by rwa [show zToR 0 = 0 by unfold zToR; simp]))
          (fun c hc => hpt_z c (List.mem_cons_of_mem _ hc))
          (fun g => by
            have hle : gaussianReal 0 1 (Set.Ioi (zToR epsZ / ((1 / 10000 : ℝ) * max 1 (zToR v)
              * Real.exp ((2 / 5) * g))))
                ≤ 1 / 2 := (measure_mono (Set.Ioi_subset_Ioi (div_nonneg heps_pos.le (by
                  exact mul_nonneg
                    (mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left 1 _)))
                    (Real.exp_pos _).le)))).trans_eq
              gaussianReal_Ioi_zero
            rw [show zToR (zScale / 2) = 1 / 2 by unfold zToR zScale; norm_num]
            exact (ENNReal.toReal_mono (by norm_num) hle).trans_eq (by
              rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) from ennreal_ofReal_half.symm,
                ENNReal.toReal_ofReal (by norm_num)]))
      have hnn : 0 ≤ zToR (zAbelPos (fun z =>
            zGtailHi (zDivLo epsZ (zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2
              * z / 5))))) cutsZZ (zScale / 2)) :=
        div_nonneg (by exact_mod_cast (zAbelPos_nonneg (f := fun z =>
          zGtailHi (zDivLo epsZ (zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2 * z / 5)))))
          (fun _ => zGtailHi_nonneg _) (by unfold zScale; decide))) zScale_pos_real.le
      exact ((ENNReal.toReal_le_toReal (hfin_v _) ENNReal.ofReal_ne_top).mpr hlint).trans
        (by rw [ENNReal.toReal_ofReal hnn])
    have hV_le : ∀ q : ℝ × ℝ, ∫⁻ z, G (z, q) ∂gaussianReal 0 1
        ≤ ENNReal.ofReal (hInner (Real.exp (sigmoid (-1 / 2 + q.1 / 2) * Real.tanh q.2))) :=
            fun q => by
      dsimp only [G, hInner]
      refine (lintegral_mono fun z =>
        measure_mono (Set.Ioi_subset_Ioi (div_le_div_of_nonneg_left heps_pos.le
        (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.exp_pos _)) ?_))).trans_eq
        (ENNReal.ofReal_toReal (hfin_v (Real.exp (sigmoid (-1 / 2 + q.1 / 2)
          * Real.tanh q.2)))).symm
      have h1 : (1 / 10000 : ℝ) * Real.exp ((2 / 5) * z) * Real.exp (sigmoid (-1 / 2 + q.1 / 2)
        * Real.tanh q.2)
          = (1 / 10000 : ℝ) * Real.exp (sigmoid (-1 / 2 + q.1 / 2) * Real.tanh q.2)
            * Real.exp ((2 / 5) * z) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by norm_num))
        (Real.exp_pos _).le
    exact (lintegral_mono hV_le).trans (lintegral_evalVolZ hInner_mono
      (fun _ => zAbelPos_nonneg (fun _ => zGtailHi_nonneg _) (by unfold zScale; decide)) hInner_le)
  exact ⟨by simpa only [one_mul] using hbound_pos_neg 1 (Or.inl rfl),
    by simpa only [neg_one_mul, lt_neg] using hbound_pos_neg (-1) (Or.inr rfl)⟩

private theorem prob_devGpErr_bad_le [DecidableEq H] (dep : Deployment H R) (x : Option (Fin R))
    {gpLoZ gpHiZ : ℤ} (hlo : 0 < gpLoZ) (hhi : 0 < gpHiZ)
    (tNom : ℕ → UnifiedSpace H R → Time) (_htNom_m : ∀ j, Measurable (tNom j))
    (htNom_ind : ∀ j u y₁ y₂, tNom j (mergeUnified (isGpH x) (isGpD x) (u, y₁))
      = tNom j (mergeUnified (isGpH x) (isGpD x) (u, y₂)))
    (acc : UnifiedSpace H R → List ℕ)
    (hacc_ind : ∀ u y₁ y₂, acc (mergeUnified (isGpH x) (isGpD x) (u, y₁))
      = acc (mergeUnified (isGpH x) (isGpD x) (u, y₂)))
    (hE_meas : MeasurableSet {p : UnifiedSpace H R |
      36 ≤ (acc p).length ∧ (acc p).length ≤ 9 * ((acc p).filter fun j =>
        decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x (tNom j p) < -zToR gpLoZ
          ∨ zToR gpHiZ
            < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x (tNom j p))).length}) :
    unifiedMeasure {p : UnifiedSpace H R |
        36 ≤ (acc p).length ∧ (acc p).length ≤ 9 * ((acc p).filter fun j =>
          decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x (tNom j p) < -zToR gpLoZ
            ∨ zToR gpHiZ < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x (tNom j p))).length}
      ≤ ENNReal.ofReal (9 * (zToR (pGpOneZ gpLoZ) + zToR (pGpOneZ gpHiZ))) := by
  set P := isGpH (H := H) x; set Q := isGpD (H := H) x
  rw [measure_unified_split P Q hE_meas]
  have hne_y : Nonempty (HyperSub H R P false × DynSub H R Q false) :=
    ⟨(fun c => by cases hc : c.1 <;> first | exact (0 : ℝ) | exact (fun _ => 0),
      fun c => by cases hc : c.1 <;> first | exact (0 : ℝ) | exact (fun _ => 0))⟩
  obtain ⟨y0⟩ := hne_y
  have hsl : ∀ u : HyperSub H R P true × DynSub H R Q true,
      unifiedSubMeasure P Q false {y | mergeUnified P Q (u, y) ∈ {p |
        36 ≤ (acc p).length ∧ (acc p).length ≤ 9 * ((acc p).filter fun j =>
          decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x (tNom j p) < -zToR gpLoZ
            ∨ zToR gpHiZ
              < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x (tNom j p))).length}}
      ≤ ENNReal.ofReal (9 * (zToR (pGpOneZ gpLoZ) + zToR (pGpOneZ gpHiZ))) := fun u => by
    set L := acc (mergeUnified P Q (u, y0))
    by_cases hL36 : 36 ≤ L.length
    · have hLpos : 0 < L.length := by omega
      let bad : ℕ → Set (HyperSub H R P false × DynSub H R Q false) := fun j =>
        {y | devGpErrAt (extractHyper (mergeUnified P Q (u, y)).1) (extractDyn (mergeUnified P Q (u,
          y)).2)
            dep x (tNom j (mergeUnified P Q (u, y0))) < -zToR gpLoZ
          ∨ zToR gpHiZ < devGpErrAt (extractHyper (mergeUnified P Q (u, y)).1)
            (extractDyn (mergeUnified P Q (u, y)).2) dep x (tNom j (mergeUnified P Q (u, y0)))}
      have hbad_m : ∀ j, MeasurableSet (bad j) := fun j => by
        have hm_g : Measurable fun y : HyperSub H R P false × DynSub H R Q false =>
            devGpErrAt (extractHyper (mergeUnified P Q (u, y)).1) (extractDyn (mergeUnified P Q (u,
              y)).2)
              dep x (tNom j (mergeUnified P Q (u, y0))) := by
          set t := tNom j (mergeUnified P Q (u, y0))
          set h := PathSample.devHost dep x
          set m0 := regimeIdx (pausedPath (u.1 ⟨.swHostCells h, rfl⟩))
            (PathSample.logNorm (Real.log (1 / 300)) 1 (u.1 ⟨.swHostRateG h, rfl⟩)) t
          set τ := PathSample.logNorm (Real.log 120) (3 / 5) (u.1 ⟨.devModTimeG x 1, rfl⟩)
          set rT := PathSample.logNorm (Real.log 2) (3 / 5) (u.1 ⟨.devReportTimeG x, rfl⟩)
          set c2 : {c : HyperCoord H R // P c = false} :=
            ⟨.devRegimeParam x 2 m0, by simp [P, isGpH]⟩
          set c3 : {c : HyperCoord H R // P c = false} :=
            ⟨.devRegimeParam x 3 m0, by simp [P, isGpH]⟩
          set cw : {c : HyperCoord H R // P c = false} := ⟨.devModGP x 1, by simp [P, isGpH]⟩
          set cg : {c : DynCoord H R // Q c = false} := ⟨.devReportGP x, by simp [Q, isGpD]⟩
          have heq : (fun y : HyperSub H R P false × DynSub H R Q false =>
                devGpErrAt (extractHyper (mergeUnified P Q (u,
                  y)).1) (extractDyn (mergeUnified P Q (u, y)).2) dep x t)
              = fun y => ((1 / 10000 : ℝ) * Real.exp ((2 / 5) * (y.1 c2 : ℝ))
                * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (y.1 c3 : ℝ))
                  * Real.tanh (stationaryPath 1 1 (y.1 cw : ℝ≥0 → ℝ) (t / τ))))
                * stationaryPath 1 1 (y.2 cg : ℝ≥0 → ℝ) (t / rT) := funext fun y => by
            unfold devGpErrAt PathSample.hostRegime PathSample.hostSwRate PathSample.devGP
            dsimp only
            have hsw : (extractHyper (mergeUnified P Q (u, y)).1) (.swHostCells h)
                = pausedPath (u.1 ⟨.swHostCells h, rfl⟩) := by
              simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH]
            have hlr : (extractHyper (mergeUnified P Q (u, y)).1) (.swHostRateG h)
                = u.1 ⟨.swHostRateG h, rfl⟩ := by
              simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH]
            have hm_eq : regimeIdx ((extractHyper (mergeUnified P Q (u, y)).1) (.swHostCells h))
                (PathSample.logNorm (Real.log (1 / 300)) 1
                  ((extractHyper (mergeUnified P Q (u, y)).1) (.swHostRateG h))) t
                    = m0 := by rw [hsw, hlr]
            rw [show PathSample.devHost dep x = h from rfl, hm_eq]
            have hτ' : (extractHyper (mergeUnified P Q (u, y)).1) (.devModTimeG x 1)
                = u.1 ⟨.devModTimeG x 1, rfl⟩ := by
              simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH]
            have hr' : (extractHyper (mergeUnified P Q (u, y)).1) (.devReportTimeG x)
                = u.1 ⟨.devReportTimeG x, rfl⟩ := by
              simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH]
            have hc2 : (extractHyper (mergeUnified P Q (u, y)).1) (.devRegimeParam x 2 m0)
                = y.1 c2 := by
              simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH, c2]
            have hc3 : (extractHyper (mergeUnified P Q (u, y)).1) (.devRegimeParam x 3 m0)
                = y.1 c3 := by
              simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH, c3]
            have hcw : (extractHyper (mergeUnified P Q (u, y)).1) (.devModGP x 1)
                = stationaryPath 1 1 (y.1 cw : ℝ≥0 → ℝ) := by
              simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isGpH, cw]
            have hcg : (extractDyn (mergeUnified P Q (u, y)).2) (.devReportGP x)
                = stationaryPath 1 1 (y.2 cg : ℝ≥0 → ℝ) := by
              simp [extractDyn, extractDynCoord, mergeUnified, mergePi, Q, isGpD, cg]
            rw [hτ', hr', hc2, hc3, hcw, hcg]
            have hln : PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (y.1 c2 : ℝ)
                = (1 / 10000 : ℝ) * Real.exp ((2 / 5) * (y.1 c2 : ℝ)) := by
              unfold PathSample.logNorm; rw [Real.exp_add, Real.exp_log (by norm_num)]
            rw [hln]
          rw [heq]
          have hm_tanh : Measurable Real.tanh := by
            have : Real.tanh = fun z => Real.sinh z / Real.cosh z :=
              funext Real.tanh_eq_sinh_div_cosh
            rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
          exact ((measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul
              ((measurable_pi_apply c2).comp measurable_fst)))).mul
            (Real.continuous_exp.measurable.comp ((continuous_sigmoid.measurable.comp
              (measurable_const.add
                (measurable_const.mul ((measurable_pi_apply c3).comp measurable_fst)))).mul
              (hm_tanh.comp
                ((measurable_stationaryPath_apply 1 1 (t / τ)).comp
                ((measurable_pi_apply cw).comp measurable_fst)))))).mul
            ((measurable_stationaryPath_apply 1 1 (t / rT)).comp
              ((measurable_pi_apply cg).comp measurable_snd))
        exact (measurableSet_lt hm_g measurable_const).union
          (measurableSet_lt measurable_const hm_g)
      let f : HyperSub H R P false × DynSub H R Q false → ℝ≥0∞ := fun y =>
        ∑ k : Fin L.length, (bad (L.get k)).indicator (fun _ => (1 : ℝ≥0∞)) y
      have hm_f : Measurable f := Finset.measurable_sum Finset.univ fun k _ =>
        measurable_const.indicator (hbad_m (L.get k))
      have hf_eq : ∀ y, ((L.filter fun j => decide (y ∈ bad j)).length : ℝ≥0∞) = f y := fun y => by
        dsimp only [f]
        have hlen : ∀ l : List ℕ, ((l.filter fun j => decide (y ∈ bad j)).length : ℝ≥0∞)
            = ∑ k : Fin l.length, (bad (l.get k)).indicator (fun _ => (1 : ℝ≥0∞)) y := fun l => by
          induction l with
          | nil => simp
          | cons a tl ih =>
              simp only [List.length_cons, List.filter_cons]
              rw [Fin.sum_univ_succ]
              simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
                Fin.val_succ, List.getElem_cons_succ]
              simp only [List.get_eq_getElem] at ih
              by_cases ha : y ∈ bad a
              · simp only [decide_eq_true_eq.mpr ha, ↓reduceIte, List.length_cons, Nat.cast_add,
                  Nat.cast_one,
                  Set.indicator_of_mem ha]; rw [← ih]; ring
              · simp only [decide_eq_false ha, Set.indicator_of_notMem ha, zero_add]; exact ih
        exact hlen L
      have hsub : {y | mergeUnified P Q (u, y) ∈ {p | 36 ≤ (acc p).length ∧ (acc p).length ≤ 9
        * ((acc p).filter fun j =>
            decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x (tNom j p) < -zToR gpLoZ
              ∨ zToR gpHiZ
                < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x (tNom j p))).length}}
          ⊆ {y | (L.length : ℝ≥0∞) ≤ 9 * f y} := fun y hy => by
        simp only [Set.mem_ofPred_eq, hacc_ind u y y0] at hy
        have hfilt : (L.filter fun j =>
          decide (devGpErrAt (extractHyper (mergeUnified P Q (u, y)).1)
              (extractDyn (mergeUnified P Q (u, y)).2) dep x (tNom j (mergeUnified P Q (u, y)))
                < -zToR gpLoZ
            ∨ zToR gpHiZ < devGpErrAt (extractHyper (mergeUnified P Q (u, y)).1)
              (extractDyn (mergeUnified P Q (u, y)).2) dep x (tNom j (mergeUnified P Q (u, y)))))
            = L.filter fun j => decide (y ∈ bad j) := by
          refine List.filter_congr fun j _ => ?_; simp only [bad, Set.mem_ofPred_eq,
            htNom_ind j u y y0]
        rw [hfilt] at hy; rw [Set.mem_ofPred_eq, ← hf_eq y]; exact_mod_cast hy.2
      have hmk :=
        mul_meas_ge_le_lintegral₀ (μ := unifiedSubMeasure P Q false) ((measurable_const (a :=
        (9 : ℝ≥0∞))).mul hm_f).aemeasurable (L.length : ℝ≥0∞)
      have hbad_le : ∀ j, unifiedSubMeasure P Q false (bad j)
          ≤ ENNReal.ofReal (zToR (pGpOneZ gpLoZ)) + ENNReal.ofReal (zToR (pGpOneZ gpHiZ)) :=
            fun j =>
        (measure_union_le _ _).trans (add_le_add
          (prob_devGpErr_one_le dep x (tNom j (mergeUnified P Q (u, y0))) hlo u).2
          (prob_devGpErr_one_le dep x (tNom j (mergeUnified P Q (u, y0))) hhi u).1)
      have hint : ∫⁻ y, 9 * f y ∂unifiedSubMeasure P Q false
          ≤ (L.length : ℝ≥0∞) * ENNReal.ofReal (9
              * (zToR (pGpOneZ gpLoZ) + zToR (pGpOneZ gpHiZ))) := by
        have hp_nn : ∀ z : ℤ, 0 ≤ zToR (pGpOneZ z) := fun z => div_nonneg (by
          have h0 : 0 ≤ pGpOneZ z := by
            unfold pGpOneZ evalVolZ
            have hf : ∀ v, 0 ≤ zAbelPos (fun z' =>
                zGtailHi (zDivLo z (zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2
                  * z' / 5))))) cutsZZ (zScale / 2) :=
              fun _ => zAbelPos_nonneg (fun _ => zGtailHi_nonneg _) (by unfold zScale; decide)
            have h1 := hf zScale
            have h2 := zAbelPos_nonneg (f := fun g => zAbelPos (fun z' => zGtailHi (zDivLo z
              (zMulHi (zMulHi (zScale / 10000) (zExpHi (zSigmoidHi (-(zScale / 2)
                + g / 2)))) (zExpHi (2 * z' / 5)))))
              cutsZZ (zScale / 2)) (cuts := cutsG1Z) (M := zAbelPos (fun z' => zGtailHi (zDivLo z
              (zMulHi (zMulHi (zScale / 10000) eHiZ) (zExpHi (2 * z' / 5))))) cutsZZ (zScale / 2))
              (fun _ => hf _) (hf eHiZ)
            exact Int.ediv_nonneg (by linarith) (by norm_num)
          exact_mod_cast h0) zScale_pos_real.le
        rw [lintegral_const_mul' _ _ (by norm_num)]
        calc 9 * ∫⁻ y, f y ∂unifiedSubMeasure P Q false
            = 9 * ∑ k : Fin L.length, unifiedSubMeasure P Q false (bad (L.get k)) := by
              congr 1
              rw [lp_lintegral_finset_sum Finset.univ fun k _ =>
                measurable_const.indicator (hbad_m _)]
              exact Finset.sum_congr rfl fun k _ => lintegral_indicator_one (hbad_m _)
          _ ≤ 9 * ∑ _k : Fin L.length, (ENNReal.ofReal (zToR (pGpOneZ gpLoZ))
            + ENNReal.ofReal (zToR (pGpOneZ gpHiZ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hbad_le _) zero_le
          _ = (L.length : ℝ≥0∞) * ENNReal.ofReal (9
              * (zToR (pGpOneZ gpLoZ) + zToR (pGpOneZ gpHiZ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_add (hp_nn gpLoZ) (hp_nn gpHiZ),
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
              ring
      have hprod : (L.length : ℝ≥0∞) * unifiedSubMeasure P Q false _
          ≤ (L.length : ℝ≥0∞) * ENNReal.ofReal (9
            * (zToR (pGpOneZ gpLoZ) + zToR (pGpOneZ gpHiZ))) :=
        (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (hmk.trans hint)
      exact
        (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr hLpos.ne')
          (ENNReal.natCast_ne_top L.length)).mp (by
            rw [mul_comm, mul_comm _ (L.length : ℝ≥0∞)]; exact hprod)
    · have hemp : {y | mergeUnified P Q (u, y) ∈ {p | 36 ≤ (acc p).length ∧ (acc p).length ≤ 9
          * ((acc p).filter fun j =>
          decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x (tNom j p) < -zToR gpLoZ
          ∨ zToR gpHiZ < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x (tNom j p))).length}}
          = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hacc_ind u y y0]
        intro h; exact hL36 h.1
      rw [hemp, measure_empty]; exact zero_le
  calc ∫⁻ u, _ ∂unifiedSubMeasure P Q true
      ≤ ∫⁻ _, ENNReal.ofReal (9
        * (zToR (pGpOneZ gpLoZ) + zToR (pGpOneZ gpHiZ))) ∂unifiedSubMeasure P Q true :=
        lintegral_mono hsl
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

private theorem prob_devOut_bad_le [DecidableEq H] (dep : Deployment H R) (x : Option (Fin R))
    (tNom : ℕ → UnifiedSpace H R → Time)
    (htNom_ind : ∀ j u y₁ y₂, tNom j (mergeUnified (fun _ => true) (isOutUD x) (u, y₁))
      = tNom j (mergeUnified (fun _ => true) (isOutUD x) (u, y₂)))
    (acc : UnifiedSpace H R → List ℕ) (hacc_nd : ∀ p, (acc p).Nodup)
    (hacc_ind : ∀ u y₁ y₂, acc (mergeUnified (fun _ => true) (isOutUD x) (u, y₁))
      = acc (mergeUnified (fun _ => true) (isOutUD x) (u, y₂)))
    (hE_meas : MeasurableSet {p : UnifiedSpace H R |
      36 ≤ (acc p).length ∧ (∀ j ∈ acc p, devOutProbAt (extractHyper p.1) dep x (tNom j p)
        ≤ 11 / 100)
        ∧ 14 * (acc p).length ≤ 36 * ((acc p).filter fun j =>
          decide (extractDyn p.2 (.devOutU x j)
            < devOutProbAt (extractHyper p.1) dep x (tNom j p))).length}) :
    unifiedMeasure {p : UnifiedSpace H R |
        36 ≤ (acc p).length ∧ (∀ j ∈ acc p, devOutProbAt (extractHyper p.1) dep x (tNom j p)
          ≤ 11 / 100)
          ∧ 14 * (acc p).length ≤ 36 * ((acc p).filter fun j =>
            decide (extractDyn p.2 (.devOutU x j)
              < devOutProbAt (extractHyper p.1) dep x (tNom j p))).length}
      ≤ ENNReal.ofReal (9100 / (zScale : ℝ)) := by
  set P : HyperCoord H R → Bool := fun _ => true; set Q := isOutUD (H := H) x
  rw [measure_unified_split P Q hE_meas]
  have hne_y : Nonempty (HyperSub H R P false × DynSub H R Q false) :=
    ⟨(fun c =>
      absurd c.2 (by simp [P]),
      fun c => by cases hc : c.1 <;> first | exact (0 : ℝ) | exact (fun _ => 0))⟩
  obtain ⟨y0⟩ := hne_y
  have hsl : ∀ u : HyperSub H R P true × DynSub H R Q true,
      unifiedSubMeasure P Q false {y | mergeUnified P Q (u, y) ∈ {p |
        36 ≤ (acc p).length ∧ (∀ j ∈ acc p, devOutProbAt (extractHyper p.1) dep x (tNom j p)
          ≤ 11 / 100)
          ∧ 14 * (acc p).length ≤ 36 * ((acc p).filter fun j =>
            decide (extractDyn p.2 (.devOutU x j)
              < devOutProbAt (extractHyper p.1) dep x (tNom j p))).length}}
      ≤ ENNReal.ofReal (9100 / (zScale : ℝ)) := fun u => by
    set L := acc (mergeUnified P Q (u, y0))
    have hL_nd : L.Nodup := hacc_nd _
    have hH_const : ∀ y₁ y₂, (mergeUnified P Q (u, y₁)).1 = (mergeUnified P Q (u, y₂)).1 :=
      fun y₁ y₂ =>
      funext fun c => by simp [mergeUnified, mergePi, P]
    by_cases hcond : 36 ≤ L.length ∧ ∀ j ∈ L,
        devOutProbAt (extractHyper (mergeUnified P Q (u, y0)).1) dep x (tNom j (mergeUnified P Q (u,
          y0))) ≤ 11 / 100
    · set S := L.toFinset
      have hScard : S.card = L.length := List.toFinset_card_of_nodup hL_nd
      have hS36 : 36 ≤ S.card := by omega
      let E : ℕ → Set (DynSub H R Q false) := fun j =>
        {yD | (yD ⟨.devOutU x j, by simp [Q, isOutUD]⟩ : ℝ) < 11 / 100}
      have hE_m : ∀ j, MeasurableSet (E j) := fun j =>
        measurableSet_lt (measurable_pi_apply (⟨.devOutU x j, by simp [Q, isOutUD]⟩ : {c // Q c
          = false})) measurable_const
      have hind_D : iIndepFun (fun j (yD : DynSub H R Q false) => (E j).indicator (fun _ =>
        (1 : ℝ)) yD)
          (dynSubMeasure Q false) := by
        have hpi := iIndepFun_infinitePi (P := fun c : {c // Q c = false} => dynCoordLaw c.1)
          (X := fun _ => id) (fun _ => measurable_id)
        have hpre :=
          hpi.precomp (g :=
          fun j : ℕ => (⟨.devOutU x j, by simp [Q, isOutUD]⟩ : {c // Q c = false}))
          (fun a b h => by have := congrArg Subtype.val h; exact (DynCoord.devOutU.inj this).2)
        exact hpre.comp (fun j (v : ℝ) => (Set.Iio (11 / 100 : ℝ)).indicator (fun _ => (1 : ℝ)) v)
          (fun _ => measurable_const.indicator measurableSet_Iio)
      have hE_p : ∀ j ∈ S, dynSubMeasure Q false (E j) ≤ ENNReal.ofReal (11 / 100) := fun j _ => by
        set cj : {c : DynCoord H R // Q c = false} := ⟨.devOutU x j, by simp [Q, isOutUD]⟩
        have hpre : E j = (fun yD : DynSub H R Q false => (yD cj : ℝ)) ⁻¹' Set.Iio (11 / 100) := rfl
        unfold dynSubMeasure
        rw [hpre, ← Measure.map_apply (measurable_pi_apply cj) measurableSet_Iio,
          (hasLaw_infinitePi_eval (fun c : {c // Q c = false} => dynCoordLaw c.1) cj).map_eq]
        change unitUniform (Set.Iio (11 / 100)) ≤ ENNReal.ofReal (11 / 100)
        unfold unitUniform
        rw [cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, inv_one,
          one_mul]
        have hsub' : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio (11 / 100) ⊆ Set.Ioo (0 : ℝ) (11 / 100) :=
          fun z ⟨h1, h2⟩ => ⟨h1.1, h2⟩
        exact (measure_mono hsub').trans (by rw [Real.volume_Ioo, sub_zero])
      have hsub_D : {y : HyperSub H R P false × DynSub H R Q false |
            mergeUnified P Q (u, y) ∈ {p | 36 ≤ (acc p).length
              ∧ (∀ j ∈ acc p, devOutProbAt (extractHyper p.1) dep x (tNom j p) ≤ 11 / 100)
              ∧ 14 * (acc p).length ≤ 36 * ((acc p).filter fun j =>
                decide (extractDyn p.2 (.devOutU x j)
                  < devOutProbAt (extractHyper p.1) dep x (tNom j p))).length}}
          ⊆ Set.univ ×ˢ {yD : DynSub H R Q false | (14 / 36 : ℝ) * (S.card : ℝ)
              ≤ ∑ j ∈ S, (E j).indicator (fun _ => (1 : ℝ)) yD} := fun ⟨yH, yD⟩ hy => by
        refine ⟨trivial, ?_⟩
        simp only [Set.mem_ofPred_eq, hacc_ind u (yH, yD) y0] at hy
        set F :=
          L.filter fun j => decide (extractDyn (mergeUnified P Q (u, (yH, yD))).2 (.devOutU x j)
              < devOutProbAt (extractHyper (mergeUnified P Q (u, (yH, yD))).1) dep x
                  (tNom j (mergeUnified P Q (u, (yH, yD)))))
        have hsum_ge : (F.length : ℝ) ≤ ∑ j ∈ S, (E j).indicator (fun _ => (1 : ℝ)) yD := by
          have hsub_f : F.toFinset ⊆ S.filter fun j => yD ∈ E j := fun j hj => by
            rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hj
            rw [Finset.mem_filter]; refine ⟨List.mem_toFinset.mpr hj.1, ?_⟩
            have hlt := lt_of_lt_of_le hj.2 (hy.2.1 j hj.1)
            simpa [E, extractDyn, extractDynCoord, mergeUnified, mergePi, Q, isOutUD] using hlt
          have h1 : F.length ≤ (S.filter fun j => yD ∈ E j).card := by
            rw [← List.toFinset_card_of_nodup (hL_nd.filter _)]; exact Finset.card_le_card hsub_f
          have h2 : ((S.filter fun j => yD ∈ E j).card : ℝ)
              = ∑ j ∈ S, (E j).indicator (fun _ => (1 : ℝ)) yD := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ => by by_cases hj : yD ∈ E j <;> simp [hj]
          exact (Nat.cast_le.mpr h1).trans_eq h2
        have hlenR : (14 : ℝ) * (S.card : ℝ) ≤ 36 * (F.length : ℝ) := by
          rw [hScard]; exact_mod_cast hy.2.2
        change (14 / 36 : ℝ) * (S.card : ℝ) ≤ ∑ j ∈ S, (E j).indicator (fun _ => (1 : ℝ)) yD
        linarith
      have hch := indep_bernoulli_tail_le (P := dynSubMeasure Q false) S hE_m hind_D
        (p := 11 / 100) (q := 14 / 36) (t := 3 / 2) (by norm_num) hE_p (by norm_num)
      have hbase_le : Real.exp (-(3 / 2 : ℝ) * (14 / 36)) * (1 - 11 / 100 + 11 / 100
        * Real.exp (3 / 2))
          ≤ (77205755 : ℝ) / (zScale : ℝ) := by
        have he1 : Real.exp (-(3 / 2 : ℝ) * (14 / 36))
            ≤ zToR (zExpNegHi ((3 * zScale / 2 * 14) / 36)) := by
          have h1 : zToR ((3 * zScale / 2 * 14) / 36) ≤ (3 / 2 : ℝ) * (14 / 36) := by
            unfold zToR zScale; norm_num
          exact (Real.exp_le_exp.mpr (by linarith)).trans (zExpNegHi_ge (by unfold zScale; decide))
        have he2 : Real.exp (3 / 2 : ℝ) ≤ zToR (zExpHi (3 * zScale / 2)) := by
          have h := zExpHi_ge (x := 3 * zScale / 2) (by unfold zScale; decide)
          rwa [show zToR (3 * zScale / 2) = 3 / 2 by unfold zToR zScale; norm_num] at h
        have hfac : 1 - 11 / 100 + 11 / 100 * Real.exp (3 / 2)
            ≤ zToR (zScale - 11 * zScale / 100
                + zMulHi (11 * zScale / 100) (zExpHi (3 * zScale / 2))) := by
          have hm : (11 / 100 : ℝ) * Real.exp (3 / 2)
            ≤ zToR (zMulHi (11 * zScale / 100) (zExpHi (3 * zScale / 2))) :=
            (mul_le_mul_of_nonneg_left he2 (by norm_num)).trans (by
              rw [show (11 / 100 : ℝ) = zToR (11 * zScale / 100) by unfold zToR zScale; norm_num]
              exact zMulHi_ge _ _)
          have hsub' : zToR (zScale - 11 * zScale / 100
            + zMulHi (11 * zScale / 100) (zExpHi (3 * zScale / 2)))
              = (1 - 11 / 100) + zToR (zMulHi (11 * zScale / 100) (zExpHi (3 * zScale / 2))) := by
            unfold zToR zScale; push_cast; ring
          linarith
        have hprod := (mul_le_mul he1 hfac (by positivity)
          (le_trans (Real.exp_pos _).le he1)).trans (zMulHi_ge _ _)
        have hc := certChecks.2.2.1
        have hcR : zToR (zMulHi (zExpNegHi ((3 * zScale / 2 * 14) / 36))
              (zScale - 11 * zScale / 100 + zMulHi (11 * zScale / 100) (zExpHi (3 * zScale / 2))))
            ≤ (77205755 : ℝ) / (zScale : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hc) zScale_pos_real.le
        exact hprod.trans hcR
      have hpow_le : Real.exp (-(3 / 2 : ℝ) * (14 / 36) * (S.card : ℝ))
            * (1 - 11 / 100 + 11 / 100 * Real.exp (3 / 2)) ^ S.card
          ≤ 9100 / (zScale : ℝ) := by
        have hrew : Real.exp (-(3 / 2 : ℝ) * (14 / 36) * (S.card : ℝ))
              * (1 - 11 / 100 + 11 / 100 * Real.exp (3 / 2)) ^ S.card
            = (Real.exp (-(3 / 2 : ℝ) * (14 / 36))
                * (1 - 11 / 100 + 11 / 100 * Real.exp (3 / 2))) ^ S.card := by
          rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
        rw [hrew]
        have hlt1 : (77205755 : ℝ) / (zScale : ℝ) ≤ 1 := by unfold zScale; norm_num
        have hnn7 : (0 : ℝ) ≤ (77205755 : ℝ) / (zScale : ℝ) :=
          div_nonneg (by norm_num) zScale_pos_real.le
        exact (pow_le_pow_left₀ (by positivity) hbase_le S.card).trans
          ((pow_le_pow_of_le_one hnn7 hlt1 hS36).trans chPow36_le)
      calc unifiedSubMeasure P Q false _
          ≤ unifiedSubMeasure P Q false (Set.univ ×ˢ {yD | (14 / 36 : ℝ) * (S.card : ℝ)
              ≤ ∑ j ∈ S, (E j).indicator (fun _ => (1 : ℝ)) yD}) := measure_mono hsub_D
        _ = dynSubMeasure Q false {yD | (14 / 36 : ℝ) * (S.card : ℝ)
              ≤ ∑ j ∈ S, (E j).indicator (fun _ => (1 : ℝ)) yD} := by
            unfold unifiedSubMeasure; rw [Measure.prod_prod, measure_univ, one_mul]
        _ ≤ ENNReal.ofReal (9100 / (zScale : ℝ)) := hch.trans (ENNReal.ofReal_le_ofReal hpow_le)
    · have hemp : {y | mergeUnified P Q (u, y) ∈ {p | 36 ≤ (acc p).length
            ∧ (∀ j ∈ acc p, devOutProbAt (extractHyper p.1) dep x (tNom j p) ≤ 11 / 100)
            ∧ 14 * (acc p).length ≤ 36 * ((acc p).filter fun j =>
              decide (extractDyn p.2 (.devOutU x j)
                  < devOutProbAt (extractHyper p.1) dep x (tNom j p))).length}} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hacc_ind u y y0]
        intro ⟨h1, h2, _⟩; apply hcond; refine ⟨h1, fun j hj => ?_⟩
        have h2j := h2 j hj
        rw [htNom_ind j u y y0, hH_const y y0] at h2j; exact h2j
      rw [hemp, measure_empty]; exact zero_le
  calc ∫⁻ u, _ ∂unifiedSubMeasure P Q true
      ≤ ∫⁻ _, ENNReal.ofReal (9100 / (zScale : ℝ)) ∂unifiedSubMeasure P Q true := lintegral_mono hsl
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

private theorem prob_devOutReg_le [DecidableEq H] (dep : Deployment H R) (dx : Option (Fin R))
    (T0 T1 : UnifiedSpace H R → Time) (hT0 : Measurable T0) (hT1 : Measurable T1)
    (hT0_cs : ∀ x y₁ y₂, T0 (mergeUnified isClockStartH isClockStartD (x, y₁))
      = T0 (mergeUnified isClockStartH isClockStartD (x, y₂)))
    (hT1_cs : ∀ x y₁ y₂, T1 (mergeUnified isClockStartH isClockStartD (x, y₁))
      = T1 (mergeUnified isClockStartH isClockStartD (x, y₂)))
    (hspan : ∀ p, T0 p ≤ T1 p ∧ T1 p - T0 p ≤ 5463 / 10000) :
    unifiedMeasure {p : UnifiedSpace H R |
      ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (T0 p))
        (PathSample.hostRegime (extractHyper p.1) dep.sender (T1 p)),
        446 / 100 < (4 / 5) * (extractHyper p.1) (.xiHostOs dep.sender)
          + (3 / 5) * (extractHyper p.1) (.devRegimeParam dx 4 k)}
    ≤ ENNReal.ofReal (zToR (zMulHi (zScale + 400000) (zGtailHi (446 * (zScale / 100))))) := by
  have hm_reg_c : ∀ {T : UnifiedSpace H R → Time}, Measurable T →
      Measurable fun p : UnifiedSpace H R =>
          PathSample.hostRegime (extractHyper p.1) dep.sender (T p) := fun {T} hT => by
    have hsw_c : Measurable fun θ : HyperSpace H R => (θ (.swHostCells dep.sender) : Cells) :=
      measurable_pi_apply _
    have hsw_r : Measurable fun θ : HyperSpace H R => (θ (.swHostRateG dep.sender) : ℝ) :=
      measurable_pi_apply _
    have heq : (fun p : UnifiedSpace H R =>
      PathSample.hostRegime (extractHyper p.1) dep.sender (T p))
        = fun p => regimeIdx (pausedPath (p.1 (.swHostCells dep.sender)))
            (PathSample.logNorm (Real.log (1 / 300)) 1 (p.1 (.swHostRateG dep.sender))) (T p) :=
      funext fun p => by simp only [PathSample.hostRegime, PathSample.hostSwRate, extractHyper,
        extractHyperCoord, id_eq]
    rw [heq]
    exact (measurable_regimeIdx_uncurry (sw :=
      fun θ : HyperSpace H R => pausedPath (θ (.swHostCells dep.sender)))
      (lamSw := fun θ => PathSample.logNorm (Real.log (1 / 300)) 1 (θ (.swHostRateG dep.sender)))
      (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp hsw_c)
      (fun _ u => pausedPath_rightContinuous _ u)
      ((lp_measurable_logNorm _ _).comp hsw_r)).comp (measurable_fst.prodMk hT)
  have hm_w : ∀ k : ℤ, Measurable fun p : UnifiedSpace H R =>
      (4 / 5 : ℝ) * (p.1 (.xiHostOs dep.sender) : ℝ)
        + (3 / 5 : ℝ) * (p.1 (.devRegimeParam dx 4 k) : ℝ) := fun k =>
    (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.xiHostOs dep.sender)).comp measurable_fst)).add
    (measurable_const.mul
      ((measurable_pi_apply (HyperCoord.devRegimeParam dx 4 k)).comp measurable_fst))
  have hm_s : ∀ {S0 S1 : UnifiedSpace H R → Time}, Measurable S0 → Measurable S1 →
      MeasurableSet {p : UnifiedSpace H R |
        ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (S0 p))
          (PathSample.hostRegime (extractHyper p.1) dep.sender (S1 p)),
          446 / 100 < (4 / 5) * (extractHyper p.1) (.xiHostOs dep.sender)
            + (3 / 5) * (extractHyper p.1) (.devRegimeParam dx 4 k)} := fun {S0 S1} hS0 hS1 => by
    have heq : {p : UnifiedSpace H R |
          ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (S0 p))
            (PathSample.hostRegime (extractHyper p.1) dep.sender (S1 p)),
            446 / 100 < (4 / 5) * (extractHyper p.1) (.xiHostOs dep.sender)
              + (3 / 5) * (extractHyper p.1) (.devRegimeParam dx 4 k)}
        = ⋃ k : ℤ, ({p | PathSample.hostRegime (extractHyper p.1) dep.sender (S0 p) ≤ k}
            ∩ {p | k ≤ PathSample.hostRegime (extractHyper p.1) dep.sender (S1 p)}
            ∩ {p | 446 / 100 < (4 / 5) * (p.1 (.xiHostOs dep.sender) : ℝ)
              + (3 / 5) * (p.1 (.devRegimeParam dx 4 k) : ℝ)}) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Icc]
      rfl
    rw [heq]
    exact MeasurableSet.iUnion fun k => ((measurableSet_le (hm_reg_c hS0) measurable_const).inter
      (measurableSet_le measurable_const (hm_reg_c hS1))).inter
      (measurableSet_lt measurable_const (hm_w k))
  refine measure_of_isClockStart_slice (hm_s hT0 hT1) (fun p => (T0 p, T1 p))
    (fun x y₁ y₂ => Prod.ext (hT0_cs x y₁ y₂) (hT1_cs x y₁ y₂))
    (fun q => q.1 ≤ q.2 ∧ q.2 - q.1 ≤ 5463 / 10000)
    (fun q => {p | ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender q.1)
      (PathSample.hostRegime (extractHyper p.1) dep.sender q.2),
      446 / 100 < (4 / 5) * (extractHyper p.1) (.xiHostOs dep.sender)
        + (3 / 5) * (extractHyper p.1) (.devRegimeParam dx 4 k)})
    (fun q _ => hm_s measurable_const measurable_const)
    (fun q _ x₁ x₂ y => by
      have hxi_eq : (extractHyper (mergeUnified isClockStartH isClockStartD (x₁, y)).1)
            (.xiHostOs dep.sender)
          = (extractHyper (mergeUnified isClockStartH isClockStartD (x₂, y)).1)
            (.xiHostOs dep.sender) := (isClockStart_indep_dist dep x₁ x₂ y).2.2.2.1 dep.sender
      simp only [Set.mem_ofPred_eq, hxi_eq, (isClockStart_indep_dist dep x₁ x₂ y).2.2.1,
        (isClockStart_indep_dist dep x₁ x₂ y).2.2.2.2.1])
    (fun p hp => ⟨hspan p, hp⟩)
    (fun q hq => by
      have hgt_nn : 0 ≤ zToR (zGtailHi (446 * (zScale / 100))) :=
        div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
      have h1 := prob_exists_hostRegime_le dep.sender hq.1
        (E := fun k => {p : UnifiedSpace H R |
          446 / 100 < (4 / 5) * (extractHyper p.1) (.xiHostOs dep.sender)
            + (3 / 5) * (extractHyper p.1) (.devRegimeParam dx 4 k)})
        (fun k => measurableSet_lt measurable_const (hm_w k))
        (fun k x₁ x₂ y => by
          simp only [Set.mem_ofPred_eq, extractHyper, extractHyperCoord, mergeUnified, mergePi,
            isHostSwH, Bool.false_eq_true, ↓reduceDIte, id_eq])
        hgt_nn (fun k => by
          let S_k : Set (HyperSpace H R) :=
            {θ | 446 / 100 < (4 / 5 : ℝ) * (θ (.xiHostOs dep.sender) : ℝ)
              + (3 / 5 : ℝ) * (θ (.devRegimeParam dx 4 k) : ℝ)}
          have hSkm : MeasurableSet S_k :=
            measurableSet_lt measurable_const
              ((measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostOs dep.sender))).add
               (measurable_const.mul (measurable_pi_apply (HyperCoord.devRegimeParam dx 4 k))))
          have hpre : {p : UnifiedSpace H R |
                446 / 100 < (4 / 5) * (extractHyper p.1) (.xiHostOs dep.sender)
                  + (3 / 5) * (extractHyper p.1) (.devRegimeParam dx 4 k)}
              = Prod.fst ⁻¹' S_k := rfl
          rw [hpre, ← Measure.map_apply measurable_fst hSkm]
          have hfst : unifiedMeasure.map (Prod.fst : UnifiedSpace H R → HyperSpace H R)
              = hyperMeasure := by
            unfold unifiedMeasure
            rw [Measure.map_fst_prod, measure_univ, one_smul]
          rw [hfst]
          have hX : HasLaw (fun θ : HyperSpace H R => (θ (.xiHostOs dep.sender) : ℝ))
              (gaussianReal 0 1) hyperMeasure :=
            hasLaw_infinitePi_eval hyperCoordLaw (.xiHostOs dep.sender)
          have hY : HasLaw (fun θ : HyperSpace H R => (θ (.devRegimeParam dx 4 k) : ℝ))
              (gaussianReal 0 1) hyperMeasure :=
            hasLaw_infinitePi_eval hyperCoordLaw (.devRegimeParam dx 4 k)
          have hind : IndepFun (fun θ : HyperSpace H R => (θ (.xiHostOs dep.sender) : ℝ))
              (fun θ : HyperSpace H R => (θ (.devRegimeParam dx 4 k) : ℝ)) hyperMeasure :=
            indepFun_infinitePi_ne hyperCoordLaw (by simp)
          have hlin := prob_gaussian_linear_gt hX hY hind (a := 4 / 5) (b := 3 / 5)
            (by norm_num) (446 / 100)
          have hnorm : (446 / 100 : ℝ) / Real.sqrt ((4 / 5 : ℝ) ^ 2 + (3 / 5 : ℝ) ^ 2)
              = zToR (446 * (zScale / 100)) := by
            rw [show (4 / 5 : ℝ) ^ 2 + (3 / 5 : ℝ) ^ 2 = 1 by norm_num, Real.sqrt_one, div_one]
            unfold zToR zScale; norm_num
          rw [hlin, hnorm]
          exact gaussianReal_Ioi_le_zGtailHi _)
      exact h1.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (swFactor_le (q.2
        - q.1) hq.2) hgt_nn).trans
        (zMulHi_ge _ _))))

private theorem blockSafe_indep_asked_handed [DecidableEq H] (dep : Deployment H R) (r : Fin R)
    (b : ℕ)
    {P' : HyperCoord H R → Bool} {Q' : DynCoord H R → Bool} (hGlob : P' .xiGlobalNet = true)
    (hH1 : ∀ h, P' (.hostSkewScaleG h) = true ∧ P' (.hostOffsetScaleG h) = true
      ∧ (∀ k, P' (.hostWanderAmpG h k) = true ∧ P' (.hostWanderTimeG h k) = true)
      ∧ P' (.swHostCells h) = true ∧ P' (.swHostRateG h) = true ∧ P' (.xiHostOs h) = true
        ∧ P' (.xiHostNet h) = true
      ∧ (∀ i m, P' (.hostRegimeParam h i m) = true) ∧ (∀ i, P' (.hostModGP h i) = true
        ∧ P' (.hostModTimeG h i) = true))
    (hH2 : ∀ dx, P' (.devHostCouplingG dx) = true ∧ P' (.devSkewScaleG dx) = true
      ∧ (∀ k, P' (.devWanderAmpG dx k) = true ∧ P' (.devWanderTimeG dx k) = true)
      ∧ (∀ m, P' (.devRegimeParam dx 0 m) = true ∧ P' (.devRegimeParam dx 1 m) = true)
      ∧ P' (.devModGP dx 0) = true ∧ P' (.devModTimeG dx 0) = true)
    (hD1 : ∀ h, Q' (.hostLogRateG h) = true ∧ Q' (.hostOffsetG h) = true
      ∧ (∀ k, Q' (.hostWanderGP h k) = true) ∧ (∀ ph m, Q' (.hostPauseCells h ph m) = true))
    (hD2 : ∀ dx, Q' (.devLogRateG dx) = true ∧ (∀ k, Q' (.devWanderGP dx k) = true)
      ∧ (∀ j, Q' (.devCbExp dx j) = true))
    (hD3 : ∀ d, Q' (.devStartG d) = true)
    (u : HyperSub H R P' true × DynSub H R Q' true)
      (y₁ y₂ : HyperSub H R P' false × DynSub H R Q' false) :
    let Bs := dep.devBlockSize (some (dep.device r)); let Bc := dep.devBlockSize none
    let Ds := (Bs : ℝ) / dep.rate; let Dc := (Bc : ℝ) / dep.rate
    (∀ j,
      PathSample.outAt (extractHyper (mergeUnified P' Q' (u,
      y₁)).1) (extractDyn (mergeUnified P' Q' (u, y₁)).2) dep r (j * Bs)
      = PathSample.outAt (extractHyper (mergeUnified P' Q' (u,
        y₂)).1) (extractDyn (mergeUnified P' Q' (u, y₂)).2) dep r (j * Bs))
    ∧ (∀ j,
      PathSample.captureAt (extractHyper (mergeUnified P' Q' (u,
      y₁)).1) (extractDyn (mergeUnified P' Q' (u, y₁)).2) dep (j * Bc)
      = PathSample.captureAt (extractHyper (mergeUnified P' Q' (u,
        y₂)).1) (extractDyn (mergeUnified P' Q' (u, y₂)).2) dep (j * Bc))
    ∧ accBlocksOf Ds (fun j =>
      ((unifiedWorld dep (mergeUnified P' Q' (u,
      y₁))).clock dep.sender).read (((unifiedWorld dep (mergeUnified P' Q' (u,
      y₁))).speaker r).asked j)) b
      = accBlocksOf Ds (fun j =>
        ((unifiedWorld dep (mergeUnified P' Q' (u,
        y₂))).clock dep.sender).read (((unifiedWorld dep (mergeUnified P' Q' (u,
        y₂))).speaker r).asked j)) b
    ∧ accBlocksOf Dc (fun j =>
      ((unifiedWorld dep (mergeUnified P' Q' (u,
      y₁))).clock dep.sender).read ((unifiedWorld dep (mergeUnified P' Q' (u,
      y₁))).source.handed j)) (bRefAt dep r (mergeUnified P' Q' (u, y₁)) b)
      = accBlocksOf Dc (fun j =>
          ((unifiedWorld dep (mergeUnified P' Q' (u,
          y₂))).clock dep.sender).read ((unifiedWorld dep (mergeUnified P' Q' (u,
          y₂))).source.handed j)) (bRefAt dep r (mergeUnified P' Q' (u, y₂)) b) := by
  intro Bs Bc Ds Dc
  set p₁ := mergeUnified P' Q' (u, y₁); set p₂ := mergeUnified P' Q' (u, y₂)
  have hH : ∀ c, P' c = true → p₁.1 c = p₂.1 c := fun c hc => by simp [p₁, p₂, mergeUnified,
    mergePi, hc]
  have hD : ∀ c, Q' c = true → p₁.2 c = p₂.2 c := fun c hc => by simp [p₁, p₂, mergeUnified,
    mergePi, hc]
  have hraw : ∀ h t, PathSample.rawHostLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) h t
      = PathSample.rawHostLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) h t := fun h t => by
    unfold PathSample.rawHostLogRateAt PathSample.hostSkewScale PathSample.hostWanderAmp
      PathSample.hostWanderTime
    simp only [extractHyper, extractDyn, extractHyperCoord, extractDynCoord, id_eq]
    exact congrArg₂ (· + ·) (by rw [hH _ (hH1 h).1, hD _ (hD1 h).1])
      (Finset.sum_congr rfl fun k _ => by rw [hH _ ((hH1 h).2.2.1 k).1, hH _ ((hH1 h).2.2.1 k).2,
        hD _ ((hD1 h).2.2.1 k)])
  have hown : ∀ dx t, PathSample.ownDevLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dx t
      = PathSample.ownDevLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dx t := fun dx t => by
    unfold PathSample.ownDevLogRateAt PathSample.devSkewScale PathSample.devWanderAmp
      PathSample.devWanderTime
    simp only [extractHyper, extractDyn, extractHyperCoord, extractDynCoord, id_eq]
    exact congrArg₂ (· + ·) (by rw [hH _ (hH2 dx).2.1, hD _ (hD2 dx).1])
      (Finset.sum_congr rfl fun k _ => by rw [hH _ ((hH2 dx).2.2.1 k).1, hH _ ((hH2 dx).2.2.1 k).2,
        hD _ ((hD2 dx).2.1 k)])
  have hdlr : ∀ dx t, PathSample.devLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dep dx t
      = PathSample.devLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dep dx t := fun dx t => by
    unfold PathSample.devLogRateAt
    have hc : extractHyper p₁.1 (.devHostCouplingG dx)
        = extractHyper p₂.1 (.devHostCouplingG dx) := by
      simp only [extractHyper, extractHyperCoord, id_eq]; exact hH _ (hH2 dx).1
    rw [hc, hraw, hown]
  have hst : ∀ d, PathSample.devStartTime (extractDyn p₁.2) d
      = PathSample.devStartTime (extractDyn p₂.2) d := fun d => by
    unfold PathSample.devStartTime; simp only [extractDyn, extractDynCoord, id_eq]
    rw [hD _ (hD3 d)]
  have hdt : ∀ dx t0 a, PathSample.devTimeOf (extractHyper p₁.1) (extractDyn p₁.2) dep dx t0 a
      = PathSample.devTimeOf (extractHyper p₂.1) (extractDyn p₂.2) dep dx t0 a := fun dx t0 a => by
    unfold PathSample.devTimeOf
    rw [show PathSample.devLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dep dx
      = PathSample.devLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dep dx from funext (hdlr dx)]
  have hcap : ∀ n, PathSample.captureAt (extractHyper p₁.1) (extractDyn p₁.2) dep n
      = PathSample.captureAt (extractHyper p₂.1) (extractDyn p₂.2) dep n := fun n => hdt none 0 _
  have hout : ∀ k, PathSample.outAt (extractHyper p₁.1) (extractDyn p₁.2) dep r k
      = PathSample.outAt (extractHyper p₂.1) (extractDyn p₂.2) dep r k :=
        fun k => by unfold PathSample.outAt; rw [hst, hdt]
  have hreq : ∀ j, PathSample.requestAt (extractHyper p₁.1) (extractDyn p₁.2) dep r j
      = PathSample.requestAt (extractHyper p₂.1) (extractDyn p₂.2) dep r j :=
        fun j => by unfold PathSample.requestAt; rw [hst, hdt]
  have hread : ∀ h t, PathSample.hostReading (extractHyper p₁.1) (extractDyn p₁.2) h t
      = PathSample.hostReading (extractHyper p₂.1) (extractDyn p₂.2) h t := fun h t => by
    unfold PathSample.hostReading PathSample.hostOffsetScale PathSample.hostLogRateAt
    simp only [extractHyper, extractDyn, extractHyperCoord, extractDynCoord, id_eq]
    rw [hH _ (hH1 h).2.1, hD _ (hD1 h).2.1,
      show PathSample.rawHostLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) h
        = PathSample.rawHostLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) h from funext (hraw h)]
  have hcb : ∀ dx j t, PathSample.devCbJitter (extractHyper p₁.1) (extractDyn p₁.2) dep dx j t
      = PathSample.devCbJitter (extractHyper p₂.1) (extractDyn p₂.2) dep dx j t := fun dx j t => by
    unfold PathSample.devCbJitter PathSample.hostRegime PathSample.hostSwRate PathSample.xiOs
      PathSample.devGP
    dsimp only; simp only [extractHyper, extractDyn, extractHyperCoord, extractDynCoord, id_eq]
    set hh := PathSample.devHost dep dx
    rw [hH _ (hH1 hh).2.2.2.1, hH _ (hH1 hh).2.2.2.2.1, hH _ (hH1 hh).2.2.2.2.2.1,
      hH _ (hH2 dx).2.2.2.2.1, hH _ (hH2 dx).2.2.2.2.2, hD _ ((hD2 dx).2.2 j)]
    set m1 := regimeIdx (pausedPath (p₂.1 (.swHostCells hh)))
      (PathSample.logNorm (Real.log (1 / 300)) 1 (p₂.1 (.swHostRateG hh))) t
    rw [hH _ ((hH2 dx).2.2.2.1 m1).1, hH _ ((hH2 dx).2.2.2.1 m1).2]
  have hhp : ∀ h, PathSample.hostPaused (extractHyper p₁.1) (extractDyn p₁.2) h
      = PathSample.hostPaused (extractHyper p₂.1) (extractDyn p₂.2) h := fun h => by
    funext t; unfold PathSample.hostPaused PathSample.hostSwRate PathSample.hostPauseMean₁
      PathSample.hostPauseMean₂ PathSample.hostPauseWeight PathSample.hostBlockLoad
        PathSample.hostGP
      PathSample.xiOs PathSample.xiNet
    dsimp only; simp only [extractHyper, extractDyn, extractHyperCoord, extractDynCoord, id_eq]
    have ha : ∀ i m, p₁.1 (.hostRegimeParam h i m) = p₂.1 (.hostRegimeParam h i m) :=
      fun i m => hH _ ((hH1 h).2.2.2.2.2.2.2.1 i m)
    have hb : ∀ ph m, p₁.2 (.hostPauseCells h ph m) = p₂.2 (.hostPauseCells h ph m) :=
      fun ph m => hD _ ((hD1 h).2.2.2 ph m)
    rw [hH _ hGlob, hH _ (hH1 h).2.2.2.1, hH _ (hH1 h).2.2.2.2.1, hH _ (hH1 h).2.2.2.2.2.1,
      hH _ (hH1 h).2.2.2.2.2.2.1,
      hH _ ((hH1 h).2.2.2.2.2.2.2.2 0).1, hH _ ((hH1 h).2.2.2.2.2.2.2.2 0).2,
      hH _ ((hH1 h).2.2.2.2.2.2.2.2 1).1, hH _ ((hH1 h).2.2.2.2.2.2.2.2 1).2]
    simp only [ha, hb]
  have hsp : ∀ j, PathSample.speakerPrePause (extractHyper p₁.1) (extractDyn p₁.2) dep r j
      = PathSample.speakerPrePause (extractHyper p₂.1) (extractDyn p₂.2) dep r j := fun j => by
    unfold PathSample.speakerPrePause StreamingWorld.fifoMax
    exact Finset.sup'_congr _ rfl fun i _ => by dsimp only; rw [hreq i, hcb (some (dep.device r)) i]
  have hcp : ∀ j, PathSample.capturePrePause (extractHyper p₁.1) (extractDyn p₁.2) dep j
      = PathSample.capturePrePause (extractHyper p₂.1) (extractDyn p₂.2) dep j := fun j => by
    unfold PathSample.capturePrePause StreamingWorld.fifoMax
    exact Finset.sup'_congr _ rfl fun i _ => by dsimp only; rw [hcap _, hcb none i]
  have hask : ∀ j, ((unifiedWorld dep p₁).speaker r).asked j
      = ((unifiedWorld dep p₂).speaker r).asked j := fun j => by
    change GenerativeWorld.handledAt
      (PathSample.hostPaused (extractHyper p₁.1) (extractDyn p₁.2) (dep.host r)) _
      = GenerativeWorld.handledAt
        (PathSample.hostPaused (extractHyper p₂.1) (extractDyn p₂.2) (dep.host r)) _
    rw [hhp, hsp]
  have hhand : ∀ j, (unifiedWorld dep p₁).source.handed j = (unifiedWorld dep p₂).source.handed j :=
      fun j => by
    change GenerativeWorld.handledAt
      (PathSample.hostPaused (extractHyper p₁.1) (extractDyn p₁.2) dep.sender) _
      = GenerativeWorld.handledAt
        (PathSample.hostPaused (extractHyper p₂.1) (extractDyn p₂.2) dep.sender) _
    rw [hhp, hcp]
  have hkept : ∀ j, (unifiedWorld dep p₁).source.kept j = (unifiedWorld dep p₂).source.kept j :=
      fun j => by
    change decide (GenerativeWorld.handledAt _ _ < _) = decide (GenerativeWorld.handledAt _ _ < _)
    rw [hhp, hcp, hcap]
  have hbref : bRefAt dep r p₁ b = bRefAt dep r p₂ b := by
    unfold bRefAt hNAt
    have hn : Nat.find (exists_handed_gt dep r p₁ b) = Nat.find (exists_handed_gt dep r p₂ b) :=
      Nat.find_congr' (by intro c; rw [hask, hhand])
    rw [hn]; simp only [hkept]
  refine ⟨fun j => hout _, fun j => hcap _, ?_, ?_⟩
  · congr 1; funext j; exact (congrArg _ (hask j)).trans (hread dep.sender _)
  · rw [hbref]; congr 1; funext j; exact (congrArg _ (hhand j)).trans (hread dep.sender _)

private theorem measurable_devGpErrAt [DecidableEq H] (dep : Deployment H R) (dx : Option (Fin R))
    {T : UnifiedSpace H R → Time} (hT : Measurable T) :
    Measurable fun p : UnifiedSpace H R =>
        devGpErrAt (extractHyper p.1) (extractDyn p.2) dep dx (T p) := by
  set h := PathSample.devHost dep dx
  have hm_tanh : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hm_reg : Measurable fun p : UnifiedSpace H R =>
      PathSample.hostRegime (extractHyper p.1) h (T p) := by
    have hsw_c : Measurable fun θ : HyperSpace H R => (θ (.swHostCells h) : Cells) :=
      measurable_pi_apply _
    have hsw_r : Measurable fun θ : HyperSpace H R => (θ (.swHostRateG h) : ℝ) :=
      measurable_pi_apply _
    have heq : (fun p : UnifiedSpace H R => PathSample.hostRegime (extractHyper p.1) h (T p))
        = fun p => regimeIdx (pausedPath (p.1 (.swHostCells h)))
            (PathSample.logNorm (Real.log (1 / 300)) 1 (p.1 (.swHostRateG h))) (T p) :=
      funext fun p => by simp only [PathSample.hostRegime, PathSample.hostSwRate, extractHyper,
        extractHyperCoord, id_eq]
    rw [heq]
    exact (measurable_regimeIdx_uncurry (sw :=
      fun θ : HyperSpace H R => pausedPath (θ (.swHostCells h)))
      (lamSw := fun θ => PathSample.logNorm (Real.log (1 / 300)) 1 (θ (.swHostRateG h)))
      (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp hsw_c)
      (fun _ u => pausedPath_rightContinuous _ u)
      ((lp_measurable_logNorm _ _).comp hsw_r)).comp (measurable_fst.prodMk hT)
  have hm_gp1 : Measurable fun p : UnifiedSpace H R =>
      PathSample.devGP (extractHyper p.1) dx 1 (T p) := by
    have hgp : Measurable fun p : UnifiedSpace H R => (p.1 (.devModGP dx 1) : ℝ≥0 → ℝ) :=
      (measurable_pi_apply _).comp measurable_fst
    have htm : Measurable fun p : UnifiedSpace H R => (p.1 (.devModTimeG dx 1) : ℝ) :=
      (measurable_pi_apply _).comp measurable_fst
    have heq : (fun p : UnifiedSpace H R => PathSample.devGP (extractHyper p.1) dx 1 (T p))
        = (fun q : (ℝ≥0 → ℝ) × ℝ => stationaryPath 1 1 q.1 q.2) ∘
          fun p =>
            (p.1 (.devModGP dx 1),
            T p / PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.devModTimeG dx 1))) :=
      funext fun p => by simp only [Function.comp_def, PathSample.devGP, extractHyper,
        extractHyperCoord, id_eq]
    rw [heq]
    exact (measurable_stationaryPath_uncurry 1 1).comp
      (hgp.prodMk (hT.div ((lp_measurable_logNorm _ _).comp htm)))
  have hm_rep : Measurable fun p : UnifiedSpace H R =>
      (extractDyn p.2) (.devReportGP dx)
        (T p / PathSample.logNorm (Real.log 2) (3 / 5)
            ((extractHyper p.1) (.devReportTimeG dx))) := by
    have hgp : Measurable fun p : UnifiedSpace H R => (p.2 (.devReportGP dx) : ℝ≥0 → ℝ) :=
      (measurable_pi_apply _).comp measurable_snd
    have htm : Measurable fun p : UnifiedSpace H R => (p.1 (.devReportTimeG dx) : ℝ) :=
      (measurable_pi_apply _).comp measurable_fst
    have heq : (fun p : UnifiedSpace H R => (extractDyn p.2) (.devReportGP dx)
          (T p / PathSample.logNorm (Real.log 2) (3 / 5)
            ((extractHyper p.1) (.devReportTimeG dx))))
        = (fun q : (ℝ≥0 → ℝ) × ℝ => stationaryPath 1 1 q.1 q.2) ∘
          fun p =>
            (p.2 (.devReportGP dx),
            T p / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG dx))) :=
      funext fun p => by simp only [Function.comp_def, extractHyper, extractDyn, extractHyperCoord,
        extractDynCoord, id_eq]
    rw [heq]
    exact (measurable_stationaryPath_uncurry 1 1).comp
      (hgp.prodMk (hT.div ((lp_measurable_logNorm _ _).comp htm)))
  have hm_m : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
      PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (p.1 (.devRegimeParam dx 2 m) : ℝ)
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (p.1 (.devRegimeParam dx 3 m) : ℝ))
            * Real.tanh (PathSample.devGP (extractHyper p.1) dx 1 (T p)))
        * (extractDyn p.2) (.devReportGP dx)
            (T p / PathSample.logNorm (Real.log 2) (3 / 5)
              ((extractHyper p.1) (.devReportTimeG dx))) := fun m =>
    (((lp_measurable_logNorm _ _).comp ((measurable_pi_apply _).comp measurable_fst)).mul
      (Real.continuous_exp.measurable.comp ((continuous_sigmoid.measurable.comp
        (measurable_const.add
          (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)))).mul
        (hm_tanh.comp hm_gp1)))).mul hm_rep
  have hcomp : (fun p : UnifiedSpace H R =>
    devGpErrAt (extractHyper p.1) (extractDyn p.2) dep dx (T p))
      = (fun q : ℤ × UnifiedSpace H R =>
          PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (q.2.1 (.devRegimeParam dx 2 q.1) : ℝ)
            * Real.exp (sigmoid (-1 / 2 + (1 / 2) * (q.2.1 (.devRegimeParam dx 3 q.1) : ℝ))
                * Real.tanh (PathSample.devGP (extractHyper q.2.1) dx 1 (T q.2)))
            * (extractDyn q.2.2) (.devReportGP dx)
                (T q.2 / PathSample.logNorm (Real.log 2) (3 / 5)
                  ((extractHyper q.2.1) (.devReportTimeG dx))))
        ∘ fun p => (PathSample.hostRegime (extractHyper p.1) h (T p), p) := funext fun p => by
    dsimp only [Function.comp_def]; unfold devGpErrAt; dsimp only
    rw [show PathSample.devHost dep dx = h from rfl]; rfl
  rw [hcomp]; exact (measurable_from_prod_countable_right hm_m).comp (hm_reg.prodMk measurable_id)

private theorem measurable_devOutProbAt [DecidableEq H] (dep : Deployment H R) (dx : Option (Fin R))
    {T : UnifiedSpace H R → Time} (hT : Measurable T) :
    Measurable fun p : UnifiedSpace H R => devOutProbAt (extractHyper p.1) dep dx (T p) := by
  set h := PathSample.devHost dep dx
  have hm_tanh : Measurable Real.tanh := by
    have : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [this]; exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hm_reg : Measurable fun p : UnifiedSpace H R =>
      PathSample.hostRegime (extractHyper p.1) h (T p) := by
    have hsw_c : Measurable fun θ : HyperSpace H R => (θ (.swHostCells h) : Cells) :=
      measurable_pi_apply _
    have hsw_r : Measurable fun θ : HyperSpace H R => (θ (.swHostRateG h) : ℝ) :=
      measurable_pi_apply _
    have heq : (fun p : UnifiedSpace H R => PathSample.hostRegime (extractHyper p.1) h (T p))
        = fun p => regimeIdx (pausedPath (p.1 (.swHostCells h)))
            (PathSample.logNorm (Real.log (1 / 300)) 1 (p.1 (.swHostRateG h))) (T p) :=
      funext fun p => by simp only [PathSample.hostRegime, PathSample.hostSwRate, extractHyper,
        extractHyperCoord, id_eq]
    rw [heq]
    exact (measurable_regimeIdx_uncurry (sw :=
      fun θ : HyperSpace H R => pausedPath (θ (.swHostCells h)))
      (lamSw := fun θ => PathSample.logNorm (Real.log (1 / 300)) 1 (θ (.swHostRateG h)))
      (fun u => (Unisono.Spec.GenerativeWorld.measurable_pausedPath u).comp hsw_c)
      (fun _ u => pausedPath_rightContinuous _ u)
      ((lp_measurable_logNorm _ _).comp hsw_r)).comp (measurable_fst.prodMk hT)
  have hm_gp2 : Measurable fun p : UnifiedSpace H R =>
      PathSample.devGP (extractHyper p.1) dx 2 (T p) := by
    have hgp : Measurable fun p : UnifiedSpace H R => (p.1 (.devModGP dx 2) : ℝ≥0 → ℝ) :=
      (measurable_pi_apply _).comp measurable_fst
    have htm : Measurable fun p : UnifiedSpace H R => (p.1 (.devModTimeG dx 2) : ℝ) :=
      (measurable_pi_apply _).comp measurable_fst
    have heq : (fun p : UnifiedSpace H R => PathSample.devGP (extractHyper p.1) dx 2 (T p))
        = (fun q : (ℝ≥0 → ℝ) × ℝ => stationaryPath 1 1 q.1 q.2) ∘
          fun p =>
            (p.1 (.devModGP dx 2),
            T p / PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.devModTimeG dx 2))) :=
      funext fun p => by simp only [Function.comp_def, PathSample.devGP, extractHyper,
        extractHyperCoord, id_eq]
    rw [heq]
    exact (measurable_stationaryPath_uncurry 1 1).comp
      (hgp.prodMk (hT.div ((lp_measurable_logNorm _ _).comp htm)))
  have hm_m : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
      (1 / 2 : ℝ) * sigmoid ((-5 + (2 / 5) * (p.1 (.xiHostOs h) : ℝ)
        + (3 / 10) * (p.1 (.devRegimeParam dx 4 m) : ℝ))
        + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper p.1) dx 2 (T p))) := fun m => by
    have hxi : Measurable fun p : UnifiedSpace H R => (p.1 (.xiHostOs h) : ℝ) :=
      (measurable_pi_apply (HyperCoord.xiHostOs h)).comp measurable_fst
    have hp4 : Measurable fun p : UnifiedSpace H R => (p.1 (.devRegimeParam dx 4 m) : ℝ) :=
      (measurable_pi_apply (HyperCoord.devRegimeParam dx 4 m)).comp measurable_fst
    exact measurable_const.mul (continuous_sigmoid.measurable.comp
      ((((measurable_const (a := (-5 : ℝ))).add ((measurable_const (a := (2 / 5 : ℝ))).mul hxi)).add
        ((measurable_const (a := (3 / 10 : ℝ))).mul hp4)).add
        ((measurable_const (a := (1 / 2 : ℝ))).mul (hm_tanh.comp hm_gp2))))
  have hcomp : (fun p : UnifiedSpace H R => devOutProbAt (extractHyper p.1) dep dx (T p))
      = (fun q : ℤ × UnifiedSpace H R => (1 / 2 : ℝ)
        * sigmoid ((-5 + (2 / 5) * (q.2.1 (.xiHostOs h) : ℝ)
          + (3 / 10) * (q.2.1 (.devRegimeParam dx 4 q.1) : ℝ))
          + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper q.2.1) dx 2 (T q.2))))
        ∘ fun p => (PathSample.hostRegime (extractHyper p.1) h (T p), p) := funext fun p => by
    dsimp only [Function.comp_def]; unfold devOutProbAt; dsimp only
    rw [show PathSample.devHost dep dx = h from rfl]; rfl
  rw [hcomp]; exact (measurable_from_prod_countable_right hm_m).comp (hm_reg.prodMk measurable_id)

private theorem measurable_accBlocks_len (D : ℝ) (tcb : UnifiedSpace H R → ℕ → ℝ)
    (htcb : ∀ i, Measurable fun p => tcb p i) (b' : ℕ) :
    Measurable fun p : UnifiedSpace H R => (accBlocksOf D (tcb p) b').length := by
  have heq : (fun p : UnifiedSpace H R => (accBlocksOf D (tcb p) b').length)
      = fun p => ∑ j ∈ ((lastBlocks 262 b').drop ((lastBlocks 262 b').length - 131)).toFinset,
          if pauseGateAccepts 131 (gateTol physRateBound 131 D) D
            (ringValue D Prod.fst (deviceRing 262 (tcb p) (fun _ => 0) b')) j
                = true then 1 else 0 := funext fun p => by
    rw [accBlocksOf_eq_filter_last]
    have hnd : ((lastBlocks 262 b').drop ((lastBlocks 262 b').length - 131)).Nodup := by
      unfold lastBlocks; rw [List.length_range', List.drop_range']; exact List.nodup_range'
    rw [← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter, Finset.card_filter]
  rw [heq]; exact Finset.measurable_sum _ fun j _ => Measurable.ite
    ((measurableSet_singleton true).preimage (measurable_pauseGate_ring D htcb b' j))
      measurable_const measurable_const

private theorem measurable_accBlocks_filt (D : ℝ) (tcb : UnifiedSpace H R → ℕ → ℝ)
    (htcb : ∀ i, Measurable fun p => tcb p i) (b' : ℕ) (pred : ℕ → UnifiedSpace H R → Bool)
    (hpred : ∀ j, Measurable (pred j)) :
    Measurable fun p : UnifiedSpace H R =>
        ((accBlocksOf D (tcb p) b').filter fun j => pred j p).length := by
  have heq : (fun p : UnifiedSpace H R => ((accBlocksOf D (tcb p) b').filter fun j =>
    pred j p).length)
      = fun p => ∑ j ∈ ((lastBlocks 262 b').drop ((lastBlocks 262 b').length - 131)).toFinset,
          if pauseGateAccepts 131 (gateTol physRateBound 131 D) D
            (ringValue D Prod.fst (deviceRing 262 (tcb p) (fun _ => 0) b')) j = true ∧ pred j p
              = true
          then 1 else 0 := funext fun p => by
    rw [accBlocksOf_eq_filter_last, List.filter_filter]
    have hnd : ((lastBlocks 262 b').drop ((lastBlocks 262 b').length - 131)).Nodup := by
      unfold lastBlocks; rw [List.length_range', List.drop_range']; exact List.nodup_range'
    rw [← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => by simp only [Bool.and_eq_true, and_comm]
  rw [heq]; exact Finset.measurable_sum _ fun j _ => Measurable.ite
    (((measurableSet_singleton true).preimage (measurable_pauseGate_ring D htcb b' j)).inter
      ((measurableSet_singleton true).preimage (hpred j))) measurable_const measurable_const

private theorem measurableSet_accBlocks_all (D : ℝ) (tcb : UnifiedSpace H R → ℕ → ℝ)
    (htcb : ∀ i, Measurable fun p => tcb p i) (b' : ℕ) (P' : ℕ → Set (UnifiedSpace H R))
    (hP' : ∀ j, MeasurableSet (P' j)) :
    MeasurableSet {p : UnifiedSpace H R | ∀ j ∈ accBlocksOf D (tcb p) b', p ∈ P' j} := by
  have heq : {p : UnifiedSpace H R | ∀ j ∈ accBlocksOf D (tcb p) b', p ∈ P' j}
      = ⋂ j ∈ ((lastBlocks 262 b').drop ((lastBlocks 262 b').length - 131)).toFinset,
          ({p | pauseGateAccepts 131 (gateTol physRateBound 131 D) D
              (ringValue D Prod.fst (deviceRing 262 (tcb p) (fun _ => 0) b')) j = false}
                  ∪ P' j) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter, List.mem_toFinset, Set.mem_union,
      accBlocksOf_eq_filter_last, List.mem_filter]
    constructor
    · intro h j hj; by_cases hg : pauseGateAccepts 131 (gateTol physRateBound 131 D) D
          (ringValue D Prod.fst (deviceRing 262 (tcb p) (fun _ => 0) b')) j = true
      · exact Or.inr (h j ⟨hj, hg⟩)
      · exact Or.inl (Bool.eq_false_iff.mpr hg)
    · intro h j ⟨hj, hg⟩; rcases h j hj with hf | hp'
      · rw [hg] at hf; cases hf
      · exact hp'
  rw [heq]; exact Finset.measurableSet_biInter _ fun j _ =>
    ((measurableSet_singleton false).preimage (measurable_pauseGate_ring D htcb b' j)).union (hP' j)

private theorem measurable_world_clock_asked [DecidableEq H] {Ω : Type*} [MeasurableSpace Ω]
    {dep : Deployment H R} {world : Ω → World H R} (hmw : MeasurableWorld dep world)
    (r : Fin R) (j : ℕ) :
    Measurable fun p : Ω => ((world p).clock dep.sender).read (((world p).speaker r).asked j) :=
  (hmw.clock_read dep.sender).comp (measurable_id.prodMk (hmw.asked r j))

private theorem measurable_world_clock_handed [DecidableEq H] {Ω : Type*} [MeasurableSpace Ω]
    {dep : Deployment H R} {world : Ω → World H R} (hmw : MeasurableWorld dep world) (j : ℕ) :
    Measurable fun p : Ω => ((world p).clock dep.sender).read ((world p).source.handed j) :=
  (hmw.clock_read dep.sender).comp (measurable_id.prodMk (hmw.handed j))

private theorem prob_blockSafe_gpS_le [DecidableEq H] (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    let Bs := dep.devBlockSize (some (dep.device r)); let Ds := (Bs : ℝ) / dep.rate
    let accS : UnifiedSpace H R → List ℕ := fun p =>
      accBlocksOf Ds (fun j =>
        ((unifiedWorld dep p).clock dep.sender).read (((unifiedWorld dep p).speaker r).asked j)) b
    let tNomS : ℕ → UnifiedSpace H R → Time := fun j p =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * Bs)
    unifiedMeasure {p : UnifiedSpace H R |
        36 ≤ (accS p).length ∧ (accS p).length ≤ 9 * ((accS p).filter fun j =>
          decide
            (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) (tNomS j p)
            < -(9 / 1000 : ℝ)
            ∨ zToR epsGpZ
              < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
              (tNomS j p))).length}
      ≤ ENNReal.ofReal (9 * (zToR (pGpOneZ (9 * zScale / 1000)) + zToR (pGpOneZ epsGpZ))) := by
  intro Bs Ds accS tNomS
  have hind := @blockSafe_indep_asked_handed H R _ dep r b
  have hm_tcbS : ∀ j, Measurable fun p : UnifiedSpace H R =>
      ((unifiedWorld dep p).clock dep.sender).read (((unifiedWorld dep p).speaker r).asked j) :=
    measurable_world_clock_asked (unifiedWorld_measurableWorld dep) r
  have hindGp :=
    fun u y₁ y₂ => hind (P' := isGpH (some (dep.device r))) (Q' := isGpD (some (dep.device r)))
    rfl (fun _ => by simp [isGpH]) (fun _ => by simp [isGpH])
    (fun _ => by simp [isGpD]) (fun _ => by simp [isGpD]) (fun _ => by simp [isGpD]) u y₁ y₂
  have hlen : Measurable fun p : UnifiedSpace H R => (accS p).length :=
    measurable_accBlocks_len Ds _ hm_tcbS b
  have hflt : Measurable fun p : UnifiedSpace H R => ((accS p).filter fun j =>
      decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) (tNomS j p)
        < -zToR (9 * zScale / 1000)
        ∨ zToR epsGpZ
          < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
          (tNomS j p))).length :=
    measurable_accBlocks_filt Ds _ hm_tcbS b _ fun j =>
      measurable_decide'
        ((measurableSet_lt (measurable_devGpErrAt dep _ (measurable_outAt dep r _))
        measurable_const).union
        (measurableSet_lt measurable_const
          (measurable_devGpErrAt dep _ (measurable_outAt dep r _))))
  have hE_meas : MeasurableSet {p : UnifiedSpace H R |
      36 ≤ (accS p).length ∧ (accS p).length ≤ 9 * ((accS p).filter fun j =>
        decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) (tNomS j p)
          < -zToR (9 * zScale / 1000)
          ∨ zToR epsGpZ
              < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
              (tNomS j p))).length} := by
    have h1 := measurableSet_le (measurable_const (a := (36 : ℕ))) hlen
    have h2 := measurableSet_le hlen (hflt.const_mul 9)
    exact h1.inter h2
  rw [show (9 / 1000 : ℝ) = zToR (9 * zScale / 1000) by unfold zToR zScale; norm_num]
  exact prob_devGpErr_bad_le dep (some (dep.device r)) (gpLoZ := 9
    * zScale / 1000) (gpHiZ := epsGpZ)
    (by decide +kernel) (by decide +kernel) tNomS (fun j => measurable_outAt dep r _)
    (fun j u y₁ y₂ => (hindGp u y₁ y₂).1 j) accS (fun u y₁ y₂ => (hindGp u y₁ y₂).2.2.1) hE_meas

private theorem prob_blockSafe_outS_le [DecidableEq H] (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    let Bs := dep.devBlockSize (some (dep.device r)); let Ds := (Bs : ℝ) / dep.rate
    let accS : UnifiedSpace H R → List ℕ := fun p =>
      accBlocksOf Ds (fun j =>
        ((unifiedWorld dep p).clock dep.sender).read (((unifiedWorld dep p).speaker r).asked j)) b
    let tNomS : ℕ → UnifiedSpace H R → Time := fun j p =>
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * Bs)
    unifiedMeasure {p : UnifiedSpace H R |
        36 ≤ (accS p).length
          ∧ (∀ j ∈ accS p, devOutProbAt (extractHyper p.1) dep (some (dep.device r)) (tNomS j p)
          ≤ 11 / 100)
          ∧ 14 * (accS p).length ≤ 36 * ((accS p).filter fun j =>
            decide (extractDyn p.2 (.devOutU (some (dep.device r)) j)
              < devOutProbAt (extractHyper p.1) dep (some (dep.device r)) (tNomS j p))).length}
      ≤ ENNReal.ofReal (9100 / (zScale : ℝ)) := by
  intro Bs Ds accS tNomS
  have hind := @blockSafe_indep_asked_handed H R _ dep r b
  have hm_tcbS : ∀ j, Measurable fun p : UnifiedSpace H R =>
      ((unifiedWorld dep p).clock dep.sender).read (((unifiedWorld dep p).speaker r).asked j) :=
    measurable_world_clock_asked (unifiedWorld_measurableWorld dep) r
  have hindOut := fun u y₁ y₂ => hind (P' := fun _ => true) (Q' := isOutUD (some (dep.device r)))
    rfl (fun _ => by simp) (fun _ => by simp)
    (fun _ => by simp [isOutUD]) (fun _ => by simp [isOutUD]) (fun _ => by simp [isOutUD]) u y₁ y₂
  have hlen : Measurable fun p : UnifiedSpace H R => (accS p).length :=
    measurable_accBlocks_len Ds _ hm_tcbS b
  have hflt : Measurable fun p : UnifiedSpace H R => ((accS p).filter fun j =>
      decide (extractDyn p.2 (.devOutU (some (dep.device r)) j)
        < devOutProbAt (extractHyper p.1) dep (some (dep.device r)) (tNomS j p))).length :=
    measurable_accBlocks_filt Ds _ hm_tcbS b _ fun j =>
      measurable_decide'
        (measurableSet_lt ((measurable_pi_apply (DynCoord.devOutU _ j)).comp measurable_snd)
        (measurable_devOutProbAt dep _ (measurable_outAt dep r _)))
  have hE_meas : MeasurableSet {p : UnifiedSpace H R |
      36 ≤ (accS p).length
        ∧ (∀ j ∈ accS p, devOutProbAt (extractHyper p.1) dep (some (dep.device r)) (tNomS j p)
        ≤ 11 / 100)
        ∧ 14 * (accS p).length ≤ 36 * ((accS p).filter fun j =>
          decide (extractDyn p.2 (.devOutU (some (dep.device r)) j)
            < devOutProbAt (extractHyper p.1) dep (some (dep.device r)) (tNomS j p))).length} := by
    have h1 := measurableSet_le (measurable_const (a := (36 : ℕ))) hlen
    have h2 : MeasurableSet {p : UnifiedSpace H R |
        ∀ j ∈ accS p, devOutProbAt (extractHyper p.1) dep (some (dep.device r)) (tNomS j p)
          ≤ 11 / 100} :=
      measurableSet_accBlocks_all Ds _ hm_tcbS b _ fun j =>
        measurableSet_le (measurable_devOutProbAt dep _ (measurable_outAt dep r _)) measurable_const
    have h3 := measurableSet_le (hlen.const_mul 14) (hflt.const_mul 36)
    exact h1.inter (h2.inter h3)
  exact prob_devOut_bad_le dep (some (dep.device r)) tNomS
    (fun j u y₁ y₂ => (hindOut u y₁ y₂).1 j) accS (fun p => (accBlocksOf_nodup_and_mem Ds _ b).1)
    (fun u y₁ y₂ => (hindOut u y₁ y₂).2.2.1) hE_meas

private theorem prob_blockSafe_gpC_le [DecidableEq H] (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    let Bc := dep.devBlockSize none; let Dc := (Bc : ℝ) / dep.rate
    let accC : UnifiedSpace H R → List ℕ := fun p =>
      accBlocksOf Dc (fun j =>
        ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed j))
        (bRefAt dep r p b)
    let tNomC : ℕ → UnifiedSpace H R → Time := fun j p =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (j * Bc)
    unifiedMeasure {p : UnifiedSpace H R |
        36 ≤ (accC p).length ∧ (accC p).length ≤ 9 * ((accC p).filter fun j =>
          decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep none (tNomC j p) < -zToR epsGpZ
            ∨ (9 / 1000 : ℝ)
              < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep none (tNomC j p))).length}
      ≤ ENNReal.ofReal (9 * (zToR (pGpOneZ epsGpZ) + zToR (pGpOneZ (9 * zScale / 1000)))) := by
  intro Bc Dc accC tNomC
  have hind := @blockSafe_indep_asked_handed H R _ dep r b
  have hm_tcbC : ∀ j, Measurable fun p : UnifiedSpace H R =>
      ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed j) :=
    measurable_world_clock_handed (unifiedWorld_measurableWorld dep)
  have hindGp := fun u y₁ y₂ => hind (P' := isGpH none) (Q' := isGpD none)
    rfl (fun _ => by simp [isGpH]) (fun _ => by simp [isGpH])
    (fun _ => by simp [isGpD]) (fun _ => by simp [isGpD]) (fun _ => by simp [isGpD]) u y₁ y₂
  have hlen : Measurable fun p : UnifiedSpace H R => (accC p).length :=
    measurable_nat_comp (f :=
      fun b' p => (accBlocksOf Dc (fun j => ((unifiedWorld dep p).clock dep.sender).read
      ((unifiedWorld dep p).source.handed j)) b').length)
      (fun b' => measurable_accBlocks_len Dc (fun p j =>
        ((unifiedWorld dep p).clock dep.sender).read
        ((unifiedWorld dep p).source.handed j)) hm_tcbC b') (measurable_bRefAt dep r b)
  have hflt : Measurable fun p : UnifiedSpace H R => ((accC p).filter fun j =>
      decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep none (tNomC j p) < -zToR epsGpZ
        ∨ zToR (9 * zScale / 1000)
          < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep none (tNomC j p))).length :=
    measurable_nat_comp (f :=
      fun b' p => ((accBlocksOf Dc (fun j => ((unifiedWorld dep p).clock dep.sender).read
      ((unifiedWorld dep p).source.handed j)) b').filter fun j =>
        decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep none (tNomC j p) < -zToR epsGpZ
          ∨ zToR (9 * zScale / 1000)
            < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep none (tNomC j p))).length)
      (fun b' => measurable_accBlocks_filt Dc (fun p j =>
        ((unifiedWorld dep p).clock dep.sender).read
        ((unifiedWorld dep p).source.handed j)) hm_tcbC b' _ fun j =>
        measurable_decide'
          ((measurableSet_lt (measurable_devGpErrAt dep _ (measurable_captureAt dep _))
          measurable_const).union
          (measurableSet_lt measurable_const
            (measurable_devGpErrAt dep _ (measurable_captureAt dep _)))))
      (measurable_bRefAt dep r b)
  have hE_meas : MeasurableSet {p : UnifiedSpace H R |
      36 ≤ (accC p).length ∧ (accC p).length ≤ 9 * ((accC p).filter fun j =>
        decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep none (tNomC j p) < -zToR epsGpZ
          ∨ zToR (9 * zScale / 1000)
              < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep none (tNomC j p))).length} := by
    have h1 := measurableSet_le (measurable_const (a := (36 : ℕ))) hlen
    have h2 := measurableSet_le hlen (hflt.const_mul 9)
    exact h1.inter h2
  rw [show (9 / 1000 : ℝ) = zToR (9 * zScale / 1000) by unfold zToR zScale; norm_num]
  exact prob_devGpErr_bad_le dep none (gpLoZ := epsGpZ) (gpHiZ := 9 * zScale / 1000)
    (by decide +kernel) (by decide +kernel) tNomC (fun j => measurable_captureAt dep _)
    (fun j u y₁ y₂ => (hindGp u y₁ y₂).2.1 j) accC (fun u y₁ y₂ => (hindGp u y₁ y₂).2.2.2) hE_meas

private theorem prob_blockSafe_outC_le [DecidableEq H] (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    let Bc := dep.devBlockSize none; let Dc := (Bc : ℝ) / dep.rate
    let accC : UnifiedSpace H R → List ℕ := fun p =>
      accBlocksOf Dc (fun j =>
        ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed j))
        (bRefAt dep r p b)
    let tNomC : ℕ → UnifiedSpace H R → Time := fun j p =>
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (j * Bc)
    unifiedMeasure {p : UnifiedSpace H R |
        36 ≤ (accC p).length ∧ (∀ j ∈ accC p, devOutProbAt (extractHyper p.1) dep none (tNomC j p)
          ≤ 11 / 100)
          ∧ 14 * (accC p).length ≤ 36 * ((accC p).filter fun j =>
            decide (extractDyn p.2 (.devOutU none j)
              < devOutProbAt (extractHyper p.1) dep none (tNomC j p))).length}
      ≤ ENNReal.ofReal (9100 / (zScale : ℝ)) := by
  intro Bc Dc accC tNomC
  have hind := @blockSafe_indep_asked_handed H R _ dep r b
  have hm_tcbC : ∀ j, Measurable fun p : UnifiedSpace H R =>
      ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed j) :=
    measurable_world_clock_handed (unifiedWorld_measurableWorld dep)
  have hm_allC : MeasurableSet {p : UnifiedSpace H R |
      ∀ j ∈ accC p, devOutProbAt (extractHyper p.1) dep none (tNomC j p) ≤ 11 / 100} := by
    have heq : {p : UnifiedSpace H R | ∀ j ∈ accC p,
      devOutProbAt (extractHyper p.1) dep none (tNomC j p) ≤ 11 / 100}
        = ⋃ b' : ℕ, ({p | bRefAt dep r p b = b'} ∩ {p | ∀ j ∈ accBlocksOf Dc
            (fun j =>
              ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed j))
              b',
            devOutProbAt (extractHyper p.1) dep none (tNomC j p) ≤ 11 / 100}) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h => ⟨bRefAt dep r p b, rfl, h⟩,
        fun ⟨b', hb', h⟩ => by dsimp only [accC]; rwa [hb']⟩
    rw [heq]; exact MeasurableSet.iUnion fun b' =>
      ((measurableSet_singleton b').preimage (measurable_bRefAt dep r b)).inter
        (measurableSet_accBlocks_all Dc _ hm_tcbC b' _ fun j =>
          measurableSet_le (measurable_devOutProbAt dep _ (measurable_captureAt dep _))
            measurable_const)
  have hindOut := fun u y₁ y₂ => hind (P' := fun _ => true) (Q' := isOutUD none)
    rfl (fun _ => by simp) (fun _ => by simp)
    (fun _ => by simp [isOutUD]) (fun _ => by simp [isOutUD]) (fun _ => by simp [isOutUD]) u y₁ y₂
  have hlen : Measurable fun p : UnifiedSpace H R => (accC p).length :=
    measurable_nat_comp (f :=
      fun b' p => (accBlocksOf Dc (fun j => ((unifiedWorld dep p).clock dep.sender).read
      ((unifiedWorld dep p).source.handed j)) b').length)
      (fun b' => measurable_accBlocks_len Dc (fun p j =>
        ((unifiedWorld dep p).clock dep.sender).read
        ((unifiedWorld dep p).source.handed j)) hm_tcbC b') (measurable_bRefAt dep r b)
  have hflt : Measurable fun p : UnifiedSpace H R => ((accC p).filter fun j =>
      decide (extractDyn p.2 (.devOutU none j)
        < devOutProbAt (extractHyper p.1) dep none (tNomC j p))).length :=
    measurable_nat_comp (f :=
      fun b' p => ((accBlocksOf Dc (fun j => ((unifiedWorld dep p).clock dep.sender).read
      ((unifiedWorld dep p).source.handed j)) b').filter fun j =>
        decide (extractDyn p.2 (.devOutU none j)
          < devOutProbAt (extractHyper p.1) dep none (tNomC j p))).length)
      (fun b' => measurable_accBlocks_filt Dc (fun p j =>
        ((unifiedWorld dep p).clock dep.sender).read
        ((unifiedWorld dep p).source.handed j)) hm_tcbC b' _ fun j =>
        measurable_decide'
          (measurableSet_lt ((measurable_pi_apply (DynCoord.devOutU _ j)).comp measurable_snd)
          (measurable_devOutProbAt dep _ (measurable_captureAt dep _)))) (measurable_bRefAt dep r b)
  have hE_meas : MeasurableSet {p : UnifiedSpace H R |
      36 ≤ (accC p).length ∧ (∀ j ∈ accC p, devOutProbAt (extractHyper p.1) dep none (tNomC j p)
        ≤ 11 / 100)
        ∧ 14 * (accC p).length ≤ 36 * ((accC p).filter fun j =>
          decide (extractDyn p.2 (.devOutU none j)
            < devOutProbAt (extractHyper p.1) dep none (tNomC j p))).length} := by
    have h1 := measurableSet_le (measurable_const (a := (36 : ℕ))) hlen
    have h3 := measurableSet_le (hlen.const_mul 14) (hflt.const_mul 36)
    exact h1.inter (hm_allC.inter h3)
  exact prob_devOut_bad_le dep none tNomC
    (fun j u y₁ y₂ => (hindOut u y₁ y₂).2.1 j) accC (fun p => (accBlocksOf_nodup_and_mem Dc _ _).1)
    (fun u y₁ y₂ => (hindOut u y₁ y₂).2.2.2) hE_meas

theorem prob_not_BlockSafe_le [DecidableEq H] {dep : Deployment H R} {lookahead : ℕ+}
    {u : ℝ} (hC : LocalPlayContract dep lookahead u) (r : Fin R) (b : ℕ) :
    unifiedMeasure {p : UnifiedSpace H R | ¬ BlockSafe dep r p b}
      ≤ ENNReal.ofReal (zToR (pOutZ + pGpZ)) := by
  set Bs := dep.devBlockSize (some (dep.device r)); set Bc := dep.devBlockSize none
  set Ds := (Bs : ℝ) / dep.rate; set Dc := (Bc : ℝ) / dep.rate
  let accS : UnifiedSpace H R → List ℕ := fun p =>
    accBlocksOf Ds (fun j =>
      ((unifiedWorld dep p).clock dep.sender).read (((unifiedWorld dep p).speaker r).asked j)) b
  let accC : UnifiedSpace H R → List ℕ := fun p =>
    accBlocksOf Dc (fun j =>
      ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed j))
      (bRefAt dep r p b)
  let tNomS : ℕ → UnifiedSpace H R → Time := fun j p =>
    PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * Bs)
  let tNomC : ℕ → UnifiedSpace H R → Time := fun j p =>
    PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (j * Bc)
  have hdevOut_le11 : ∀ (dx : Option (Fin R)) (p : UnifiedSpace H R) (t : Time),
      (4 / 5) * (extractHyper p.1) (.xiHostOs dep.sender)
        + (3 / 5) * (extractHyper p.1)
          (.devRegimeParam dx 4 (PathSample.hostRegime (extractHyper p.1) dep.sender t))
        ≤ 446 / 100 →
      devOutProbAt (extractHyper p.1) dep dx t ≤ 11 / 100 := fun dx p t hle => by
    unfold devOutProbAt PathSample.xiOs
    rw [local_host_eq_sender hC (PathSample.devHost dep dx)]; dsimp only
    have hth : Real.tanh (PathSample.devGP (extractHyper p.1) dx 2 t) ≤ 1 := (Real.tanh_lt_one _).le
    have harg : -5 + (2 / 5) * (extractHyper p.1) (.xiHostOs dep.sender)
        + (3 / 10) * (extractHyper p.1) (.devRegimeParam dx 4
          (PathSample.hostRegime (extractHyper p.1) dep.sender t))
        + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper p.1) dx 2 t)
        ≤ zToR (-350 * (zScale / 100) + 223 * (zScale / 100)) := by
      rw [show zToR (-350 * (zScale / 100) + 223 * (zScale / 100)) = -350 / 100 + 223 / 100 by
        unfold zToR zScale; norm_num]; linarith only [hle, hth]
    have hs := (lp_sigmoid_mono harg).trans (zSigmoidHi_ge _)
    have hc : zToR (zSigmoidHi (-350 * (zScale / 100) + 223 * (zScale / 100))) ≤ 22 / 100 := by
      have h1 := certChecks.2.1
      have h2 : zToR (zSigmoidHi (-350 * (zScale / 100) + 223 * (zScale / 100))) ≤ zToR (22
        * zScale / 100) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h1) zScale_pos_real.le
      rwa [show zToR (22 * zScale / 100) = 22 / 100 by unfold zToR zScale; norm_num] at h2
    linarith only [hs, hc]
  have hOutReg := prob_devOutReg_le dep
  have hGpS := prob_blockSafe_gpS_le dep r b
  have hOutS := prob_blockSafe_outS_le dep r b
  have hGpC := prob_blockSafe_gpC_le dep r b
  have hOutC := prob_blockSafe_outC_le dep r b
  let Ts0 : UnifiedSpace H R → Time := fun p => tNomS (b - 130) p
  let Ts1 : UnifiedSpace H R → Time := fun p => tNomS b p
  let Tc0 : UnifiedSpace H R → Time := fun p => tNomC (capIdx0 dep r p (20 * (b / 20)) - 133) p
  let Tc1 : UnifiedSpace H R → Time := fun p => tNomC (capIdx0 dep r p (20 * (b / 20)) + 23) p
  have hRegS :=
    hOutReg (some (dep.device r)) Ts0 Ts1 (measurable_outAt dep r _) (measurable_outAt dep r _)
    (fun x y₁ y₂ => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.1 r _)
    (fun x y₁ y₂ => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.1 r _)
    (fun p => by
      have hle : (b - 130) * Bs ≤ b * Bs := Nat.mul_le_mul_right Bs (by omega)
      have hleR : (((b - 130) * Bs : ℕ) : ℝ) ≤ ((b * Bs : ℕ) : ℝ) := Nat.cast_le.mpr hle
      have hsub := devTimeOf_sub_le_ge (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
        dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r))
        (div_le_div_of_nonneg_right hleR dep.rate_pos.le)
      refine ⟨by
        have h1 : Real.exp (-maxClockLogRate) * (((b * Bs : ℕ) : ℝ) / dep.rate
          - (((b - 130) * Bs : ℕ) : ℝ) / dep.rate)
            ≤ Ts1 p - Ts0 p := hsub.1
        have hnn : (0 : ℝ) ≤ Real.exp (-maxClockLogRate) * (((b * Bs : ℕ) : ℝ) / dep.rate
          - (((b - 130) * Bs : ℕ) : ℝ) / dep.rate) :=
          mul_nonneg (Real.exp_pos (-maxClockLogRate)).le
            (sub_nonneg.mpr (div_le_div_of_nonneg_right hleR dep.rate_pos.le))
        linarith, ?_⟩
      have hdiff : ((b * Bs : ℕ) : ℝ) / dep.rate - (((b - 130) * Bs : ℕ) : ℝ) / dep.rate ≤ 130
          * (7 / 2000) := by
        rw [← sub_div, ← Nat.cast_sub hle, ← Nat.sub_mul, Nat.cast_mul, mul_div_assoc]
        have h1 : ((b - (b - 130) : ℕ) : ℝ) ≤ 130 := by exact_mod_cast (show b - (b - 130)
          ≤ 130 by omega)
        exact mul_le_mul h1 (hC.houtDur_hi r) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
          (by norm_num)
      have hek : Real.exp maxClockLogRate ≤ 100050039 / 100000000 := by
        have := exp_emk_bounds.2.1; rw [certChecks.2.2.2.1] at this; unfold zToR zScale at this
        linarith
      have h2 :=
        hsub.2.trans
        (mul_le_mul hek hdiff (sub_nonneg.mpr (div_le_div_of_nonneg_right hleR dep.rate_pos.le))
        (by norm_num))
      dsimp only [Ts0, Ts1, tNomS]; unfold PathSample.outAt; linarith)
  have hRegC := hOutReg none Tc0 Tc1
    (measurable_nat_comp (fun c => measurable_captureAt dep ((c - 133)
      * Bc)) (measurable_capIdx0 dep r (20 * (b / 20))))
    (measurable_nat_comp (fun c => measurable_captureAt dep ((c + 23)
      * Bc)) (measurable_capIdx0 dep r (20 * (b / 20))))
    (fun x y₁ y₂ => by
      dsimp only [Tc0, tNomC]
      rw [(isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r _,
        (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _])
    (fun x y₁ y₂ => by
      dsimp only [Tc1, tNomC]
      rw [(isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r _,
        (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _])
    (fun p => by
      set c0 := capIdx0 dep r p (20 * (b / 20))
      have hle : (c0 - 133) * Bc ≤ (c0 + 23) * Bc := Nat.mul_le_mul_right Bc (by omega)
      have hleR : (((c0 - 133) * Bc : ℕ) : ℝ) ≤ (((c0 + 23) * Bc : ℕ) : ℝ) := Nat.cast_le.mpr hle
      have hsub := devTimeOf_sub_le_ge (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
        dep none 0 (div_le_div_of_nonneg_right hleR dep.rate_pos.le)
      refine ⟨by
        have h1 : Real.exp (-maxClockLogRate)
            * ((((c0 + 23) * Bc : ℕ) : ℝ) / dep.rate - (((c0 - 133) * Bc : ℕ) : ℝ) / dep.rate)
            ≤ Tc1 p - Tc0 p := hsub.1
        have hnn : (0 : ℝ) ≤ Real.exp (-maxClockLogRate)
            * ((((c0 + 23) * Bc : ℕ) : ℝ) / dep.rate - (((c0 - 133) * Bc : ℕ) : ℝ) / dep.rate) :=
          mul_nonneg (Real.exp_pos (-maxClockLogRate)).le
            (sub_nonneg.mpr (div_le_div_of_nonneg_right hleR dep.rate_pos.le))
        linarith only [h1, hnn], ?_⟩
      have hdiff : (((c0 + 23) * Bc : ℕ) : ℝ) / dep.rate - (((c0 - 133) * Bc : ℕ) : ℝ) / dep.rate
          ≤ 156 * (7 / 2000) := by
        rw [← sub_div, ← Nat.cast_sub hle, ← Nat.sub_mul, Nat.cast_mul, mul_div_assoc]
        have h1 : ((c0 + 23 - (c0 - 133) : ℕ) : ℝ) ≤ 156 := by exact_mod_cast (show c0 + 23
          - (c0 - 133) ≤ 156 by omega)
        exact mul_le_mul h1 hC.hcapDur_hi (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
          (by norm_num)
      have hek : Real.exp maxClockLogRate ≤ 100050039 / 100000000 := by
        have := exp_emk_bounds.2.1; rw [certChecks.2.2.2.1] at this; unfold zToR zScale at this
        linarith only [this]
      have h2 : Tc1 p - Tc0 p ≤ 100050039 / 100000000 * (156 * (7 / 2000)) :=
        hsub.2.trans
          (mul_le_mul hek hdiff (sub_nonneg.mpr (div_le_div_of_nonneg_right hleR dep.rate_pos.le))
          (by norm_num))
      linarith only [h2])
  have hsub_all : {p : UnifiedSpace H R | ¬ BlockSafe dep r p b}
      ⊆ (({p | ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (Ts0 p))
            (PathSample.hostRegime (extractHyper p.1) dep.sender (Ts1 p)),
            446 / 100 < (4 / 5) * (extractHyper p.1) (.xiHostOs dep.sender)
              + (3 / 5) * (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 4 k)}
          ∪ {p | 36 ≤ (accS p).length
            ∧ (∀ j ∈ accS p, devOutProbAt (extractHyper p.1) dep (some (dep.device r)) (tNomS j p)
            ≤ 11 / 100)
            ∧ 14 * (accS p).length ≤ 36 * ((accS p).filter fun j =>
              decide (extractDyn p.2 (.devOutU (some (dep.device r)) j)
                < devOutProbAt (extractHyper p.1) dep (some (dep.device r)) (tNomS j p))).length})
        ∪ ({p | ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (Tc0 p))
            (PathSample.hostRegime (extractHyper p.1) dep.sender (Tc1 p)),
            446 / 100 < (4 / 5) * (extractHyper p.1) (.xiHostOs dep.sender)
              + (3 / 5) * (extractHyper p.1) (.devRegimeParam none 4 k)}
          ∪ {p | 36 ≤ (accC p).length
            ∧ (∀ j ∈ accC p, devOutProbAt (extractHyper p.1) dep none (tNomC j p) ≤ 11 / 100)
            ∧ 14 * (accC p).length ≤ 36 * ((accC p).filter fun j =>
              decide (extractDyn p.2 (.devOutU none j)
                < devOutProbAt (extractHyper p.1) dep none (tNomC j p))).length}))
        ∪ ({p | 36 ≤ (accS p).length ∧ (accS p).length ≤ 9 * ((accS p).filter fun j =>
            decide
              (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) (tNomS j p)
              < -(9 / 1000 : ℝ)
              ∨ zToR epsGpZ
                < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
                (tNomS j p))).length}
          ∪ {p | 36 ≤ (accC p).length ∧ (accC p).length ≤ 9 * ((accC p).filter fun j =>
            decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep none (tNomC j p)
              < -zToR epsGpZ
              ∨ (9 / 1000 : ℝ)
                  < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep none (tNomC j p))).length})
                  := by
    intro p hp; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    obtain ⟨⟨⟨hRS, hOS⟩, ⟨hRC, hOC⟩⟩, ⟨hGS, hGC⟩⟩ := hnot
    have hreg_mono : ∀ {a c : Time}, a ≤ c → PathSample.hostRegime (extractHyper p.1) dep.sender a
        ≤ PathSample.hostRegime (extractHyper p.1) dep.sender c := fun hac =>
      Int.floor_mono ((extractRegular p.1 p.2).swHost_mono dep.sender
        (mul_le_mul_of_nonneg_left hac (PathSample.logNorm_pos _ _ _).le))
    apply hp; refine ⟨fun h36 => ?_, fun hbref h36 => ?_⟩
    · have hallS : ∀ j ∈ accS p,
          devOutProbAt (extractHyper p.1) dep (some (dep.device r)) (tNomS j p) ≤ 11 / 100 :=
          fun j hj => by
        have hjb := (accBlocksOf_nodup_and_mem Ds _ b).2 j hj
        have ht1 :=
          (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
          dep r).monotone
          (Nat.mul_le_mul_right Bs hjb.1)
        have ht2 :=
          (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
          dep r).monotone
          (Nat.mul_le_mul_right Bs hjb.2)
        refine hdevOut_le11 (some (dep.device r)) p (tNomS j p) ?_
        by_contra hgt; push Not at hgt
        exact hRS ⟨_, Finset.mem_Icc.mpr ⟨hreg_mono ht1, hreg_mono ht2⟩, hgt⟩
      exact ⟨by by_contra hge; push Not at hge; exact hOS ⟨h36, hallS, hge⟩,
        by by_contra hge; push Not at hge; exact hGS ⟨h36, hge⟩⟩
    · have hallC : ∀ j ∈ accC p, devOutProbAt (extractHyper p.1) dep none (tNomC j p) ≤ 11 / 100 :=
          fun j hj => by
        have hjb := (accBlocksOf_nodup_and_mem Dc _ (bRefAt dep r p b)).2 j hj
        have hbm := Finset.mem_Icc.mp hbref
        have ht1 :=
          (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
          (extractRegular p.1 p.2) dep).monotone
          (Nat.mul_le_mul_right Bc (show capIdx0 dep r p (20 * (b / 20)) - 133 ≤ j by omega))
        have ht2 :=
          (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
          (extractRegular p.1 p.2) dep).monotone
          (Nat.mul_le_mul_right Bc (show j ≤ capIdx0 dep r p (20 * (b / 20)) + 23 by omega))
        refine hdevOut_le11 none p (tNomC j p) ?_
        by_contra hgt; push Not at hgt
        exact hRC ⟨_, Finset.mem_Icc.mpr ⟨hreg_mono ht1, hreg_mono ht2⟩, hgt⟩
      exact ⟨by by_contra hge; push Not at hge; exact hOC ⟨h36, hallC, hge⟩,
        by by_contra hge; push Not at hge; exact hGC ⟨h36, hge⟩⟩
  have hnR : 0 ≤ zToR (zMulHi (zScale + 400000) (zGtailHi (446 * (zScale / 100)))) :=
    div_nonneg (by exact_mod_cast (by decide +kernel :
      (0 : ℤ) ≤ zMulHi (zScale + 400000) (zGtailHi (446 * (zScale / 100))))) zScale_pos_real.le
  have hnG1 : 0 ≤ zToR (pGpOneZ (9 * zScale / 1000)) :=
    div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ pGpOneZ (9
      * zScale / 1000))) zScale_pos_real.le
  have hnG2 : 0 ≤ zToR (pGpOneZ epsGpZ) :=
    div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ pGpOneZ epsGpZ)) zScale_pos_real.le
  have hn91 : (0 : ℝ) ≤ 9100 / (zScale : ℝ) := div_nonneg (by norm_num) zScale_pos_real.le
  refine ((measure_mono hsub_all).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _)))
    (measure_union_le _ _)))).trans ?_
  refine
    (add_le_add (add_le_add (add_le_add hRegS hOutS) (add_le_add hRegC hOutC))
    (add_le_add hGpS hGpC)).trans_eq ?_
  rw [← ENNReal.ofReal_add hnR hn91,
    ← ENNReal.ofReal_add (add_nonneg hnR hn91) (add_nonneg hnR hn91),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (add_nonneg hnG1 hnG2))
      (mul_nonneg (by norm_num) (add_nonneg hnG2 hnG1)),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnR hn91) (add_nonneg hnR hn91))
      (add_nonneg (mul_nonneg (by norm_num) (add_nonneg hnG1 hnG2))
        (mul_nonneg (by norm_num) (add_nonneg hnG2 hnG1)))]
  congr 1; unfold pOutZ pGpZ
  rw [zToR_add, zToR_mul_int 2, zToR_add, zToR_mul_int 18, zToR_add,
    show zToR 9100 = 9100 / (zScale : ℝ) by unfold zToR; push_cast; rfl]
  norm_num; ring

end EventBoundsBlockSafe

end Unisono.Solutions.Adaptive.Unified
