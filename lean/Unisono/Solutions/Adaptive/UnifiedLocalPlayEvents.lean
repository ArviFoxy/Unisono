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
    dsimp only; simp only [extractHyper, extractHyperCoord, id_eq]
    rw [hH .swTargetCells rfl, hH .swTargetRateG rfl]
    set m := regimeIdx (pausedPath (p₂.1 .swTargetCells))
      (PathSample.logNorm (Real.log (1 / 600)) 1 (p₂.1 .swTargetRateG)) t
    rw [hH (.targetRegimeParam 0 m) rfl]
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
        = fun p => (1 / 4 : ℝ) * (p.2 (.devStartG (dep.device r)) : ℝ) := funext fun p => by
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

private theorem db_sigmoid_le_exp (z : ℝ) : sigmoid z ≤ Real.exp z := by
  unfold sigmoid
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
  have h1 : (1 + Real.exp (-z)) * Real.exp z = Real.exp z + 1 := by
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith [Real.exp_pos z]

private theorem db_pauseLaw_Ioi_zero_le (c : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F] :
    GenerativeWorld.pauseLaw c F (Set.Ioi 0) ≤ ENNReal.ofReal (c : ℝ) := by
  have h0 : ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ GenerativeWorld.pauseLaw c F {0} := by
    have h := GenerativeWorld.pauseLaw_ge_dirac c F {0}; simpa using h
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx => ne_of_gt hx
  have hprob : IsProbabilityMeasure (GenerativeWorld.pauseLaw c F) :=
    ⟨GenerativeWorld.pauseLaw_univ c F⟩
  calc GenerativeWorld.pauseLaw c F (Set.Ioi 0)
      ≤ GenerativeWorld.pauseLaw c F ({0} : Set ℝ)ᶜ := measure_mono hsub
    _ = 1 - GenerativeWorld.pauseLaw c F {0} := prob_compl_eq_one_sub (measurableSet_singleton 0)
    _ ≤ 1 - ENNReal.ofReal (Real.exp (-(c : ℝ))) := tsub_le_tsub_left h0 1
    _ = ENNReal.ofReal (1 - Real.exp (-(c : ℝ))) := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (c : ℝ) := ENNReal.ofReal_le_ofReal (by
        have h := Real.add_one_le_exp (-(c : ℝ)); linarith)

private theorem db_ae_int_pausedPath_dirac (u : ℝ) :
    ∀ᵐ c ∂cellsLaw 1 (Measure.dirac 1), ∃ k : ℤ, pausedPath c u = (k : ℝ) := by
  rcases le_total 0 u with hu | hu
  · have hl := GenerativeWorld.hasLaw_pausedPath_sub 1 (Measure.dirac 1) (by simp) hu
    rw [NNReal.coe_one, one_mul] at hl
    have hcomp :=
      StreamingWorld.pauseLaw_dirac_one_compl_intRange (Real.toNNReal (u - 0))
    have hmeas : MeasurableSet (Set.range (Int.cast : ℤ → ℝ))ᶜ :=
      (Set.countable_range _).measurableSet.compl
    have hm : Measurable fun c : Cells => pausedPath c u - pausedPath c 0 :=
      (GenerativeWorld.measurable_pausedPath u).sub (GenerativeWorld.measurable_pausedPath 0)
    have h0 : cellsLaw 1 (Measure.dirac 1) {c | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)} = 0 := by
      have hset : {c : Cells | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)}
          = (fun c => pausedPath c u - pausedPath c 0) ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
        ext c; simp [GenerativeWorld.pausedPath_zero, eq_comm]
      rw [hset, ← Measure.map_apply hm hmeas, hl.map_eq]; exact hcomp
    exact ae_iff.mpr h0
  · have hl := GenerativeWorld.hasLaw_pausedPath_sub 1 (Measure.dirac 1) (by simp) hu
    rw [NNReal.coe_one, one_mul] at hl
    have hcomp :=
      StreamingWorld.pauseLaw_dirac_one_compl_intRange (Real.toNNReal (0 - u))
    have hmeas : MeasurableSet (Set.range (Int.cast : ℤ → ℝ))ᶜ :=
      (Set.countable_range _).measurableSet.compl
    have hm : Measurable fun c : Cells => pausedPath c 0 - pausedPath c u :=
      (GenerativeWorld.measurable_pausedPath 0).sub (GenerativeWorld.measurable_pausedPath u)
    have h0 : cellsLaw 1 (Measure.dirac 1) {c | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)} = 0 := by
      have hset : {c : Cells | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)}
          = (fun c => pausedPath c 0 - pausedPath c u) ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_range,
          GenerativeWorld.pausedPath_zero, zero_sub]
        exact not_congr ⟨fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩,
          fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩⟩
      rw [hset, ← Measure.map_apply hm hmeas, hl.map_eq]; exact hcomp
    exact ae_iff.mpr h0

private theorem db_wbE_one_step {X : Time → ℝ} (hX : Monotone X) (M₀ n : ℕ) :
    let δq : ℚ := (1 : ℚ) / ((n + 1 : ℕ) : ℚ)
    min (wbE X M₀ 0) (ENNReal.ofReal (δq : ℝ)) + wbE X M₀ (δq : ℝ)
      ≤ wbE X M₀ 0 + ENNReal.ofReal (X (δq : ℝ) - X 0) := by
  intro δq; set δ : ℝ := (δq : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ, δq]; positivity
  unfold wbE; rw [ENNReal.add_iSup]; refine iSup_le fun q => ?_
  split_ifs with hq
  · by_cases hqd : (q : ℝ) ≤ δ
    · have hmono : X 0 ≤ X (δ - (q : ℝ)) := hX (by linarith)
      exact add_le_add (min_le_left _ _) (ENNReal.ofReal_le_ofReal (by linarith [hq.1]))
    · push Not at hqd; set q' : ℚ := q - δq
      have hq'_eq : (q' : ℝ) = (q : ℝ) - δ := by dsimp only [q', δ]; push_cast; ring
      have hq'0 : (0 : ℝ) ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ (M₀ : ℝ) := ⟨by linarith, by linarith [hq.2]⟩
      by_cases hneg : X δ - X (δ - (q : ℝ)) - (q : ℝ) ≤ 0
      · rw [ENNReal.ofReal_of_nonpos hneg, add_zero]
        exact (min_le_left _ _).trans le_self_add
      · push Not at hneg
        have hstep : δ + (X δ - X (δ - (q : ℝ)) - (q : ℝ))
            = (X 0 - X (0 - (q' : ℝ)) - (q' : ℝ)) + (X δ - X 0) := by
          rw [hq'_eq, show (0 : ℝ) - ((q : ℝ) - δ) = δ - (q : ℝ) by ring]; ring
        calc min (⨆ r : ℚ, _) (ENNReal.ofReal δ) + ENNReal.ofReal (X δ - X (δ - (q : ℝ)) - (q : ℝ))
            ≤ ENNReal.ofReal δ + ENNReal.ofReal (X δ - X (δ - (q : ℝ)) - (q : ℝ)) :=
              add_le_add (min_le_right _ _) le_rfl
          _ = ENNReal.ofReal (δ + (X δ - X (δ - (q : ℝ)) - (q : ℝ))) :=
              (ENNReal.ofReal_add hδ_pos.le hneg.le).symm
          _ = ENNReal.ofReal ((X 0 - X (0 - (q' : ℝ)) - (q' : ℝ)) + (X δ - X 0)) := by rw [hstep]
          _ ≤ ENNReal.ofReal (X 0 - X (0 - (q' : ℝ)) - (q' : ℝ)) + ENNReal.ofReal (X δ - X 0) :=
              ENNReal.ofReal_add_le
          _ ≤ (⨆ r : ℚ, if (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (M₀ : ℝ)
                then ENNReal.ofReal (X 0 - X (0 - (r : ℝ)) - (r : ℝ)) else 0)
              + ENNReal.ofReal (X δ - X 0) :=
              add_le_add (le_iSup_of_le q' (by simp [hq'0])) le_rfl
  · rw [add_zero]; exact (min_le_left _ _).trans le_self_add

private theorem db_wbE_le_sub {X : Time → ℝ} (hX : Monotone X) (M₀ : ℕ) (t : Time) :
    wbE X M₀ t ≤ ENNReal.ofReal (X t - X (t - (M₀ : ℝ))) := by
  refine iSup_le fun q => ?_
  split_ifs with hq
  · exact ENNReal.ofReal_le_ofReal (by linarith [hX (show t - (M₀ : ℝ) ≤ t
      - (q : ℝ) by linarith [hq.2]), hq.1])
  · exact zero_le

def isDevBiasInnerH (dx : Option (Fin R)) : HyperCoord H R → Bool
  | .devBiasParam x' _ _ => !decide (x' = dx)
  | _ => true

def isDevBiasInnerD (dx : Option (Fin R)) : DynCoord H R → Bool
  | .devBiasCells x' _ _ => !decide (x' = dx)
  | _ => true

def devBiasRaw (θ : HyperPaths H R) (ω : DynPaths H R) (dep : Deployment H R)
    (dx : Option (Fin R)) : Time → ℝ :=
  let h := PathSample.devHost dep dx
  switchedCoxRaw (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
    (devBiasRate dep θ dx) (devBiasRate dep θ dx)
    (PathSample.devBiasMean θ dx) (PathSample.devBiasMean θ dx)
    (fun m => ω (.devBiasCells dx 0 m)) (fun m => ω (.devBiasCells dx 1 m))

def devBiasRawM (q : PathSpace H R) (dep : Deployment H R) (dx : Option (Fin R)) (u : Time) : ℝ :=
  let h := PathSample.devHost dep dx
  let sw := q.1 (.swHostCells h); let lam := PathSample.hostSwRate q.1 h
  let m := regimeIdxM sw lam u
  ∑ k ∈ Finset.Icc (min 0 m) (max 0 m),
    let cum := ∫ v in (0 : ℝ)..u, if regimeIdxM sw lam v = k then devBiasRate dep q.1 dx k v else 0
    PathSample.devBiasMean q.1 dx k * GenerativeWorld.valueAfter (q.2 (.devBiasCells dx 0 k)) cum
      + PathSample.devBiasMean q.1 dx k
        * GenerativeWorld.valueAfter (q.2 (.devBiasCells dx 1 k)) cum

private theorem devBiasRate_nonneg (dep : Deployment H R) (θ : HyperPaths H R)
    (dx : Option (Fin R)) (m : ℤ) (v : Time) : 0 ≤ devBiasRate dep θ dx m v := by
  unfold devBiasRate PathSample.devBiasLoad PathSample.devBiasMean
  exact div_nonneg (mul_nonneg (by norm_num) (sigmoid_pos _).le)
    (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le)

private theorem devBiasRaw_monotone (p : UnifiedSpace H R) (dep : Deployment H R)
    (dx : Option (Fin R)) :
    Monotone (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) := by
  have hreg := extractRegular p.1 p.2
  unfold devBiasRaw
  exact switchedCoxRaw_monotone (hreg.swHost_zero _) (hreg.swHost_mono _)
    (PathSample.logNorm_pos _ _ _).le
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun m v => devBiasRate_nonneg dep _ dx m v) (fun m v => devBiasRate_nonneg dep _ dx m v)
    (M₁ := fun m => devBiasRate dep (extractHyper p.1) dx m 0)
    (M₂ := fun m => devBiasRate dep (extractHyper p.1) dx m 0)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun _ => hreg.devBias_zero dx 0 _) (fun _ => hreg.devBias_zero dx 1 _)
    (fun _ => hreg.devBias_mono dx 0 _) (fun _ => hreg.devBias_mono dx 1 _)

private theorem devBiasRawM_extract (p : UnifiedSpace H R) (dep : Deployment H R)
    (dx : Option (Fin R)) (u : Time) :
    devBiasRawM (extractPaths p) dep dx u
      = devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx u := by
  set h := PathSample.devHost dep dx
  set θ := extractHyper p.1; set ω := extractDyn p.2
  have hrm : ∀ v, regimeIdxM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) v
      = regimeIdx (θ (.swHostCells h)) (PathSample.hostSwRate θ h) v := fun v => by
    unfold regimeIdxM regimeIdx
    change ⌊GenerativeWorld.valueAfter (pausedPath (p.1 (.swHostCells h))) _⌋
      = ⌊pausedPath (p.1 (.swHostCells h)) _⌋
    rw [GenerativeWorld.valueAfter_eq (pausedPath_rightContinuous _ _)]
  change devBiasRawM (θ, ω) dep dx u = devBiasRaw θ ω dep dx u
  unfold devBiasRawM devBiasRaw switchedCoxRaw; dsimp only
  rw [show PathSample.devHost dep dx = h from rfl, hrm u]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp0 : ∀ v, GenerativeWorld.valueAfter (ω (.devBiasCells dx 0 k)) v
      = ω (.devBiasCells dx 0 k) v := fun v =>
    GenerativeWorld.valueAfter_eq (pausedPath_rightContinuous _ v)
  have hp1 : ∀ v, GenerativeWorld.valueAfter (ω (.devBiasCells dx 1 k)) v
      = ω (.devBiasCells dx 1 k) v := fun v =>
    GenerativeWorld.valueAfter_eq (pausedPath_rightContinuous _ v)
  rw [hp0, hp1]
  have hI : (∫ v in (0 : ℝ)..u,
        if regimeIdxM (θ (.swHostCells h)) (PathSample.hostSwRate θ h) v = k
        then devBiasRate dep θ dx k v else 0)
      = regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (devBiasRate dep θ dx) k u := by
    unfold regimeCumIntensity
    exact intervalIntegral.integral_congr fun v _ => by rw [hrm v]
  rw [hI]

private theorem measurable_devBiasRawM (dep : Deployment H R) (dx : Option (Fin R)) (u : Time) :
    Measurable fun q : PathSpace H R => devBiasRawM q dep dx u := by
  set h := PathSample.devHost dep dx
  have hm_sw : @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun q => q.1 (.swHostCells h)) :=
    (measurable_pi_apply (HyperCoord.swHostCells h)).comp measurable_fst
  have hm_lam : Measurable fun q : PathSpace H R => PathSample.hostSwRate q.1 h :=
    (lp_measurable_logNorm _ _).comp
      ((measurable_pi_apply (HyperCoord.swHostRateG h)).comp measurable_fst)
  have hm_reg_u : Measurable fun q : PathSpace H R =>
      regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) u :=
    Int.measurable_floor.comp (lp_measurable_valueAfter_of hm_sw (hm_lam.mul measurable_const))
  have hm_term : ∀ k : ℤ, Measurable fun q : PathSpace H R =>
      let cum := ∫ v in (0 : ℝ)..u,
        if regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) v = k
        then devBiasRate dep q.1 dx k v else 0
      PathSample.devBiasMean q.1 dx k * GenerativeWorld.valueAfter (q.2 (.devBiasCells dx 0 k)) cum
        + PathSample.devBiasMean q.1 dx k
            * GenerativeWorld.valueAfter (q.2 (.devBiasCells dx 1 k)) cum := fun k => by
    have hm_mean : Measurable fun q : PathSpace H R => PathSample.devBiasMean q.1 dx k :=
      (lp_measurable_logNorm _ _).comp
        ((measurable_pi_apply (HyperCoord.devBiasParam dx 1 k)).comp measurable_fst)
    have hm_load : Measurable fun q : PathSpace H R => PathSample.devBiasLoad q.1 dep dx k := by
      unfold PathSample.devBiasLoad PathSample.xiOs
      rw [show PathSample.devHost dep dx = h from rfl]
      exact measurable_const.mul (continuous_sigmoid.measurable.comp
        ((measurable_const.add (measurable_const.mul
          ((measurable_pi_apply (HyperCoord.xiHostOs h)).comp measurable_fst))).add
          (measurable_const.mul
            ((measurable_pi_apply (HyperCoord.devBiasParam dx 0 k)).comp measurable_fst))))
    have hm_rate : Measurable fun q : PathSpace H R => devBiasRate dep q.1 dx k 0 :=
      hm_load.div (measurable_const.mul hm_mean)
    have hm_sw2 : @Measurable (PathSpace H R × Time) (Time → ℝ) _ MeasurableSpace.pi
        (fun r => r.1.1 (.swHostCells h)) :=
      (measurable_pi_apply (HyperCoord.swHostCells h)).comp (measurable_fst.comp measurable_fst)
    have hm_reg2 : Measurable fun r : PathSpace H R × Time =>
        regimeIdxM (r.1.1 (.swHostCells h)) (PathSample.hostSwRate r.1.1 h) r.2 :=
      Int.measurable_floor.comp
        (lp_measurable_valueAfter_of hm_sw2 ((hm_lam.comp measurable_fst).mul measurable_snd))
    have hm_int : Measurable fun r : PathSpace H R × Time =>
        if regimeIdxM (r.1.1 (.swHostCells h)) (PathSample.hostSwRate r.1.1 h) r.2 = k
        then devBiasRate dep r.1.1 dx k r.2 else 0 :=
      (hm_rate.comp measurable_fst).ite ((measurableSet_singleton k).preimage hm_reg2)
        measurable_const
    have hm_cum : Measurable fun q : PathSpace H R =>
        ∫ v in (0 : ℝ)..u,
          if regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) v = k
          then devBiasRate dep q.1 dx k v else 0 := by
      rcases le_total (0 : ℝ) u with hu | hu
      · have heq : (fun q : PathSpace H R => ∫ v in (0 : ℝ)..u,
              if regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) v = k
              then devBiasRate dep q.1 dx k v else 0)
            = fun q => ∫ v in Set.Ioc (0 : ℝ) u,
              if regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) v = k
              then devBiasRate dep q.1 dx k v else 0 :=
          funext fun q => intervalIntegral.integral_of_le hu
        rw [heq]; exact hm_int.stronglyMeasurable.integral_prod_right'.measurable
      · have heq : (fun q : PathSpace H R => ∫ v in (0 : ℝ)..u,
              if regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) v = k
              then devBiasRate dep q.1 dx k v else 0)
            = fun q => -(∫ v in Set.Ioc u 0,
              if regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) v = k
              then devBiasRate dep q.1 dx k v else 0) :=
          funext fun q => intervalIntegral.integral_of_ge hu
        rw [heq]; exact hm_int.stronglyMeasurable.integral_prod_right'.measurable.neg
    have hX0 : @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
        (fun q => q.2 (.devBiasCells dx 0 k)) :=
      (measurable_pi_apply (DynCoord.devBiasCells dx 0 k)).comp measurable_snd
    have hX1 : @Measurable (PathSpace H R) (Time → ℝ) _ MeasurableSpace.pi
        (fun q => q.2 (.devBiasCells dx 1 k)) :=
      (measurable_pi_apply (DynCoord.devBiasCells dx 1 k)).comp measurable_snd
    exact (hm_mean.mul (lp_measurable_valueAfter_of hX0 hm_cum)).add
      (hm_mean.mul (lp_measurable_valueAfter_of hX1 hm_cum))
  have hm_sum : Measurable fun p : ℤ × PathSpace H R =>
      ∑ k ∈ Finset.Icc (min 0 p.1) (max 0 p.1),
        let cum := ∫ v in (0 : ℝ)..u,
          if regimeIdxM (p.2.1 (.swHostCells h)) (PathSample.hostSwRate p.2.1 h) v = k
          then devBiasRate dep p.2.1 dx k v else 0
        PathSample.devBiasMean p.2.1 dx k
            * GenerativeWorld.valueAfter (p.2.2 (.devBiasCells dx 0 k)) cum
          + PathSample.devBiasMean p.2.1 dx k
              * GenerativeWorld.valueAfter (p.2.2 (.devBiasCells dx 1 k)) cum :=
    measurable_from_prod_countable_right fun m =>
      Finset.measurable_sum (Finset.Icc (min 0 m) (max 0 m)) fun k _ => hm_term k
  have hcomp : (fun q : PathSpace H R => devBiasRawM q dep dx u)
      = (fun p : ℤ × PathSpace H R =>
          ∑ k ∈ Finset.Icc (min 0 p.1) (max 0 p.1),
            let cum := ∫ v in (0 : ℝ)..u,
              if regimeIdxM (p.2.1 (.swHostCells h)) (PathSample.hostSwRate p.2.1 h) v = k
              then devBiasRate dep p.2.1 dx k v else 0
            PathSample.devBiasMean p.2.1 dx k
                * GenerativeWorld.valueAfter (p.2.2 (.devBiasCells dx 0 k)) cum
              + PathSample.devBiasMean p.2.1 dx k
                  * GenerativeWorld.valueAfter (p.2.2 (.devBiasCells dx 1 k)) cum)
        ∘ (fun q : PathSpace H R =>
          (regimeIdxM (q.1 (.swHostCells h)) (PathSample.hostSwRate q.1 h) u, q)) := by
    funext q; unfold devBiasRawM; dsimp only; rw [show PathSample.devHost dep dx = h from rfl]
    rfl
  rw [hcomp]; exact hm_sum.comp (hm_reg_u.prodMk measurable_id)

private theorem measurable_devBiasRaw (dep : Deployment H R) (dx : Option (Fin R)) (t : Time) :
    Measurable fun p : UnifiedSpace H R =>
      devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx t := by
  have heq : (fun p : UnifiedSpace H R => devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx t)
      = (fun q => devBiasRawM q dep dx t) ∘ extractPaths :=
    funext fun p => (devBiasRawM_extract p dep dx t).symm
  rw [heq]; exact (measurable_devBiasRawM dep dx t).comp measurable_extract

private theorem devBiasRaw_rightContinuous (p : UnifiedSpace H R) (dep : Deployment H R)
    (dx : Option (Fin R)) (t : Time) :
    ContinuousWithinAt (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) (Set.Ici t) t := by
  set h := PathSample.devHost dep dx
  set θ := extractHyper p.1; set ω := extractDyn p.2
  have hreg := extractRegular p.1 p.2
  set sw := θ (.swHostCells h); set lam := PathSample.hostSwRate θ h
  have hlam : 0 < lam := PathSample.logNorm_pos _ _ _
  have hswm : Monotone sw := hreg.swHost_mono h
  have hsw_rc : ContinuousWithinAt (fun u => sw (lam * u)) (Set.Ici t) t :=
    (pausedPath_rightContinuous (p.1 (.swHostCells h)) (lam * t)).comp
      (f := fun u : ℝ => lam * u) (continuous_const.mul continuous_id).continuousWithinAt
      (fun u hu => mul_le_mul_of_nonneg_left hu hlam.le)
  set k0 := regimeIdx sw lam t
  have heps : 0 < ((k0 : ℝ) + 1) - sw (lam * t) := by
    have : sw (lam * t) < (k0 : ℝ) + 1 := Int.lt_floor_add_one (sw (lam * t))
    linarith
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hsw_rc _ heps
  have hreg_eq : ∀ u ∈ Set.Ico t (t + δ), regimeIdx sw lam u = k0 := fun u hu => by
    have hdist : dist u t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
    have hlt := hclose hu.1 hdist; rw [Real.dist_eq] at hlt
    exact Int.floor_eq_iff.mpr
      ⟨(Int.floor_le (sw (lam * t))).trans (hswm (mul_le_mul_of_nonneg_left hu.1 hlam.le)),
        by linarith [(abs_lt.mp hlt).2]⟩
  have hcum_rc : ∀ k, ContinuousWithinAt (regimeCumIntensity sw lam (devBiasRate dep θ dx) k)
      (Set.Ici t) t ∧ Set.MapsTo (regimeCumIntensity sw lam (devBiasRate dep θ dx) k)
        (Set.Ici t) (Set.Ici (regimeCumIntensity sw lam (devBiasRate dep θ dx) k t)) := fun k => by
    set M := devBiasRate dep θ dx k 0
    have hM0 : 0 ≤ M := devBiasRate_nonneg dep θ dx k 0
    have hdiff : ∀ u, t ≤ u →
        0 ≤ regimeCumIntensity sw lam (devBiasRate dep θ dx) k u
            - regimeCumIntensity sw lam (devBiasRate dep θ dx) k t
        ∧ regimeCumIntensity sw lam (devBiasRate dep θ dx) k u
            - regimeCumIntensity sw lam (devBiasRate dep θ dx) k t ≤ M * (u - t) := fun u htu => by
      rw [regimeCumIntensity_sub hswm hlam.le (phaseRate := devBiasRate dep θ dx) k continuous_const
        (fun _ => hM0) (M := M) (fun _ => le_rfl) t u]
      refine ⟨intervalIntegral.integral_nonneg htu fun _ _ => by
        split_ifs; exacts [hM0, le_rfl], ?_⟩
      have hi := intervalIntegrable_regimeRate hswm hlam.le (phaseRate := devBiasRate dep θ dx) k
        continuous_const (fun _ => hM0) (M := M) (fun _ => le_rfl) t u
      calc ∫ v in t..u, (if regimeIdx sw lam v = k then devBiasRate dep θ dx k v else 0)
          ≤ ∫ _ in t..u, M := intervalIntegral.integral_mono_on htu hi intervalIntegrable_const
              fun _ _ => by split_ifs; exacts [le_rfl, hM0]
        _ = M * (u - t) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    refine ⟨Metric.continuousWithinAt_iff.mpr fun ε hε =>
      ⟨ε / (M + 1), by positivity, fun u hu hd => ?_⟩,
      fun u hu => by have := (hdiff u hu).1; change _ ≤ _; linarith⟩
    have htu : t ≤ u := hu; have h1 := hdiff u htu
    rw [Real.dist_eq, abs_of_nonneg h1.1]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)] at hd
    have hmul : M * (u - t) < (M + 1) * (ε / (M + 1)) := by nlinarith
    have : (M + 1) * (ε / (M + 1)) = ε := by field_simp [(show (0 : ℝ) < M + 1 by linarith).ne']
    linarith
  have hsum_rc : ContinuousWithinAt (fun u => ∑ k ∈ Finset.Icc (min 0 k0) (max 0 k0),
      (PathSample.devBiasMean θ dx k
          * ω (.devBiasCells dx 0 k) (regimeCumIntensity sw lam (devBiasRate dep θ dx) k u)
        + PathSample.devBiasMean θ dx k
          * ω (.devBiasCells dx 1 k) (regimeCumIntensity sw lam (devBiasRate dep θ dx) k u)))
      (Set.Ici t) t := by
    have hterm : ∀ k : ℤ, ContinuousWithinAt (fun u =>
        PathSample.devBiasMean θ dx k
            * ω (.devBiasCells dx 0 k) (regimeCumIntensity sw lam (devBiasRate dep θ dx) k u)
          + PathSample.devBiasMean θ dx k
            * ω (.devBiasCells dx 1 k) (regimeCumIntensity sw lam (devBiasRate dep θ dx) k u))
        (Set.Ici t) t := fun k => ContinuousWithinAt.add
      (continuousWithinAt_const.mul
        ((pausedPath_rightContinuous (p.2 (.devBiasCells dx 0 k)) _).comp
          (hcum_rc k).1 (hcum_rc k).2))
      (continuousWithinAt_const.mul
        ((pausedPath_rightContinuous (p.2 (.devBiasCells dx 1 k)) _).comp
          (hcum_rc k).1 (hcum_rc k).2))
    clear hreg_eq hclose heps hsw_rc
    induction (Finset.Icc (min 0 k0) (max 0 k0)) using Finset.induction_on with
    | empty => simpa using continuousWithinAt_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
  refine hsum_rc.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ico_mem_nhdsGE (by linarith : t < t + δ)] with u hu
    unfold devBiasRaw switchedCoxRaw; dsimp only
    rw [show PathSample.devHost dep dx = h from rfl, hreg_eq u hu]
  · unfold devBiasRaw switchedCoxRaw; dsimp only

private theorem db_measurable_mergeUnified (P : HyperCoord H R → Bool) (Q : DynCoord H R → Bool) :
    Measurable (mergeUnified P Q) := by
  refine (measurable_pi_iff.mpr fun c => ?_).prodMk (measurable_pi_iff.mpr fun c => ?_)
  · dsimp only [mergeUnified, mergePi]
    by_cases h : P c = true
    · simp only [h]
      exact (measurable_pi_apply (⟨c, h⟩ : {c // P c = true})).comp
        (measurable_fst.comp measurable_fst)
    · simp only [h]
      exact (measurable_pi_apply (⟨c, Bool.eq_false_iff.mpr h⟩ : {c // P c = false})).comp
        (measurable_fst.comp measurable_snd)
  · dsimp only [mergeUnified, mergePi]
    by_cases h : Q c = true
    · simp only [h]
      exact (measurable_pi_apply (⟨c, h⟩ : {c // Q c = true})).comp
        (measurable_snd.comp measurable_fst)
    · simp only [h]
      exact (measurable_pi_apply (⟨c, Bool.eq_false_iff.mpr h⟩ : {c // Q c = false})).comp
        (measurable_snd.comp measurable_snd)

private theorem db_lintegral_unified_split (P : HyperCoord H R → Bool) (Q : DynCoord H R → Bool)
    {f : UnifiedSpace H R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂unifiedMeasure
      = ∫⁻ x, ∫⁻ y, f (mergeUnified P Q (x, y)) ∂unifiedSubMeasure P Q false
          ∂unifiedSubMeasure P Q true := by
  have hm := db_measurable_mergeUnified P Q
  have hmap : ((unifiedSubMeasure P Q true).prod (unifiedSubMeasure P Q false)).map
      (mergeUnified P Q) = unifiedMeasure := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
    exact (measure_unified_split P Q hs).symm
  rw [← hmap, lintegral_map hf hm]
  exact MeasureTheory.lintegral_prod _ (hf.comp hm).aemeasurable

private theorem db_gauss_exp_lintegral (a : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (a * z)) ∂gaussianReal 0 1
      = ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
  have hint : Integrable (fun z => Real.exp (a * z)) (gaussianReal 0 1) := by
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
      ?_⟩
    rw [HasFiniteIntegral]
    have hne : (fun z => ‖Real.exp (a * z)‖ₑ)
        = fun z => ENNReal.ofReal ((PathSample.logNorm 0 a z) ^ 1) := funext fun z => by
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]; simp [PathSample.logNorm]
    rw [hne]; exact logNorm_lintegral_pow_lt_top 0 a 1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
    integral_exp_mul_gaussianReal a]

private theorem devBiasRaw_diff_decomp [DecidableEq H] (dep : Deployment H R) (dx : Option (Fin R))
    (x : HyperSub H R (isDevBiasInnerH dx) true × DynSub H R (isDevBiasInnerD dx) true)
    {s t : Time} (hst : s ≤ t) :
    let h := PathSample.devHost dep dx
    let P := isDevBiasInnerH (H := H) dx; let Q := isDevBiasInnerD (H := H) dx
    let sw : Time → ℝ := pausedPath (x.1 ⟨.swHostCells h, rfl⟩)
    let lam : ℝ := PathSample.logNorm (Real.log (1 / 300)) 1 (x.1 ⟨.swHostRateG h, rfl⟩)
    let mLo := min (min 0 (regimeIdx sw lam s)) (min 0 (regimeIdx sw lam t))
    let mHi := max (max 0 (regimeIdx sw lam s)) (max 0 (regimeIdx sw lam t))
    let S : Finset ℤ := Finset.Icc mLo mHi
    let θOf : HyperSub H R P false → HyperPaths H R := fun yH => extractHyper (mergePi P (x.1, yH))
    let raw := fun y => devBiasRaw (extractHyper (mergeUnified P Q (x, y)).1)
      (extractDyn (mergeUnified P Q (x, y)).2) dep dx
    (∀ yH m, regimeCumIntensity sw lam (devBiasRate dep (θOf yH) dx) m t
        - regimeCumIntensity sw lam (devBiasRate dep (θOf yH) dx) m s
      = ∫ u in s..t, if regimeIdx sw lam u = m then devBiasRate dep (θOf yH) dx m u else 0)
    ∧ (∀ yH m, regimeCumIntensity sw lam (devBiasRate dep (θOf yH) dx) m s
        ≤ regimeCumIntensity sw lam (devBiasRate dep (θOf yH) dx) m t)
    ∧ (∀ yH yD, raw (yH, yD) t - raw (yH, yD) s
      = ∑ m ∈ S, (PathSample.devBiasMean (θOf yH) dx m
            * (pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep (θOf yH) dx) m t)
              - pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep (θOf yH) dx) m s))
          + PathSample.devBiasMean (θOf yH) dx m
            * (pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep (θOf yH) dx) m t)
              - pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep (θOf yH) dx) m s)))) := by
  intro h P Q sw lam mLo mHi S θOf raw
  have hlam : 0 < lam := PathSample.logNorm_pos _ _ _
  have hsw0 : sw 0 = 0 := GenerativeWorld.pausedPath_zero _
  have hswm : Monotone sw := pausedPath_monotone _
  have hS_s : Finset.Icc (min 0 (regimeIdx sw lam s)) (max 0 (regimeIdx sw lam s)) ⊆ S :=
    Finset.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
  have hS_t : Finset.Icc (min 0 (regimeIdx sw lam t)) (max 0 (regimeIdx sw lam t)) ⊆ S :=
    Finset.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
  have hsw_eq : ∀ yH, θOf yH (.swHostCells h) = sw := fun yH => by
    simp [θOf, extractHyper, extractHyperCoord, mergePi, P, isDevBiasInnerH, sw]
  have hlam_eq : ∀ yH, PathSample.hostSwRate (θOf yH) h = lam := fun yH => by
    simp [PathSample.hostSwRate, θOf, extractHyper, extractHyperCoord, mergePi, P,
      isDevBiasInnerH, lam]
  have hI_diff : ∀ yH m,
      regimeCumIntensity sw lam (devBiasRate dep (θOf yH) dx) m t
        - regimeCumIntensity sw lam (devBiasRate dep (θOf yH) dx) m s
      = ∫ u in s..t, if regimeIdx sw lam u = m then devBiasRate dep (θOf yH) dx m u else 0 :=
    fun yH m => regimeCumIntensity_sub hswm hlam.le m continuous_const
      (fun v => devBiasRate_nonneg dep _ dx m v) (fun _ => le_rfl) s t
  refine ⟨hI_diff, fun yH m => ?_, fun yH yD => ?_⟩
  · have hdiff := hI_diff yH m
    have hnn : 0 ≤ ∫ u in s..t,
        if regimeIdx sw lam u = m then devBiasRate dep (θOf yH) dx m u else 0 :=
      intervalIntegral.integral_nonneg hst fun u _ => by
        split_ifs; exacts [devBiasRate_nonneg dep _ dx m u, le_rfl]
    linarith
  · have hp0 : ∀ m, (extractDyn (mergeUnified P Q (x, (yH, yD))).2) (.devBiasCells dx 0 m)
        = pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩) := fun m => by
      simp [extractDyn, extractDynCoord, mergeUnified, mergePi, Q, isDevBiasInnerD]
    have hp1 : ∀ m, (extractDyn (mergeUnified P Q (x, (yH, yD))).2) (.devBiasCells dx 1 m)
        = pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩) := fun m => by
      simp [extractDyn, extractDynCoord, mergeUnified, mergePi, Q, isDevBiasInnerD]
    have h1 := switchedCoxRaw_eq_sum hsw0 hswm hlam.le
      (devBiasRate dep (θOf yH) dx) (devBiasRate dep (θOf yH) dx)
      (PathSample.devBiasMean (θOf yH) dx) (PathSample.devBiasMean (θOf yH) dx)
      (path₁ := fun m => pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩))
      (path₂ := fun m => pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩))
      (fun _ => GenerativeWorld.pausedPath_zero _) (fun _ => GenerativeWorld.pausedPath_zero _) hS_t
    have h2 := switchedCoxRaw_eq_sum hsw0 hswm hlam.le
      (devBiasRate dep (θOf yH) dx) (devBiasRate dep (θOf yH) dx)
      (PathSample.devBiasMean (θOf yH) dx) (PathSample.devBiasMean (θOf yH) dx)
      (path₁ := fun m => pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩))
      (path₂ := fun m => pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩))
      (fun _ => GenerativeWorld.pausedPath_zero _) (fun _ => GenerativeWorld.pausedPath_zero _) hS_s
    have hraw_eq : ∀ u, raw (yH, yD) u = switchedCoxRaw sw lam
        (devBiasRate dep (θOf yH) dx) (devBiasRate dep (θOf yH) dx)
        (PathSample.devBiasMean (θOf yH) dx) (PathSample.devBiasMean (θOf yH) dx)
        (fun m => pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩))
        (fun m => pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)) u :=
        fun u => by
      change switchedCoxRaw (θOf yH (.swHostCells h)) (PathSample.hostSwRate (θOf yH) h)
        (devBiasRate dep (θOf yH) dx) (devBiasRate dep (θOf yH) dx)
        (PathSample.devBiasMean (θOf yH) dx) (PathSample.devBiasMean (θOf yH) dx)
        (fun m => (extractDyn (mergeUnified P Q (x, (yH, yD))).2) (.devBiasCells dx 0 m))
        (fun m => (extractDyn (mergeUnified P Q (x, (yH, yD))).2) (.devBiasCells dx 1 m)) u = _
      rw [hsw_eq yH, hlam_eq yH]; simp only [hp0, hp1]
    rw [hraw_eq t, hraw_eq s, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring

private theorem devBiasRaw_inner_lintegral [DecidableEq H] (dep : Deployment H R)
    (dx : Option (Fin R))
    (x : HyperSub H R (isDevBiasInnerH dx) true × DynSub H R (isDevBiasInnerD dx) true)
    {s t : Time} (hst : s ≤ t) :
    let h := PathSample.devHost dep dx
    let xi : ℝ := x.1 ⟨.xiHostOs h, rfl⟩
    let P := isDevBiasInnerH (H := H) dx; let Q := isDevBiasInnerD (H := H) dx
    let raw := fun y => devBiasRaw (extractHyper (mergeUnified P Q (x, y)).1)
      (extractDyn (mergeUnified P Q (x, y)).2) dep dx
    ∫⁻ y, ENNReal.ofReal (raw y t - raw y s) ∂unifiedSubMeasure P Q false
      ≤ ENNReal.ofReal ((t - s) * (1 / 4) * Real.exp (-11 + 8 / 100 + (3 / 2) * xi)) := by
  intro h xi P Q raw
  set sw : Time → ℝ := pausedPath (x.1 ⟨.swHostCells h, rfl⟩)
  set lam : ℝ := PathSample.logNorm (Real.log (1 / 300)) 1 (x.1 ⟨.swHostRateG h, rfl⟩)
  have hlam : 0 < lam := PathSample.logNorm_pos _ _ _
  have hswm : Monotone sw := pausedPath_monotone _
  set mLo := min (min 0 (regimeIdx sw lam s)) (min 0 (regimeIdx sw lam t))
  set mHi := max (max 0 (regimeIdx sw lam s)) (max 0 (regimeIdx sw lam t))
  set S : Finset ℤ := Finset.Icc mLo mHi
  let θOf : HyperSub H R P false → HyperPaths H R := fun yH => extractHyper (mergePi P (x.1, yH))
  have hxi_eq : ∀ yH, PathSample.xiOs (θOf yH) h = xi := fun yH => by
    simp [PathSample.xiOs, θOf, extractHyper, extractHyperCoord, mergePi, P, isDevBiasInnerH, xi]
  obtain ⟨hI_diff, hI_le, hraw_diff⟩ := devBiasRaw_diff_decomp dep dx x hst
  have hm_raw' : Measurable fun y : HyperSub H R P false × DynSub H R Q false =>
      raw y t - raw y s :=
    ((measurable_devBiasRaw dep dx t).sub (measurable_devBiasRaw dep dx s)).comp
      ((db_measurable_mergeUnified P Q).comp (measurable_const.prodMk measurable_id))
  have hreg_meas : Measurable (fun u : Time => regimeIdx sw lam u) :=
    Int.measurable_floor.comp
      ((pausedPath_monotone _).measurable.comp (measurable_const.mul measurable_id))
  let b1m : ℤ → HyperSub H R P false → ℝ := fun m yH =>
    let g0 : ℝ := yH ⟨.devBiasParam dx 0 m, by simp [P, isDevBiasInnerH]⟩
    (1 / 4) * Real.exp (-11 + (3 / 2) * xi + (2 / 5) * g0)
  set B1 : HyperSub H R P false → Time → ℝ := fun yH u =>
    ∑ m ∈ S, if regimeIdx sw lam u = m then b1m m yH else 0
  have hm_b1m : ∀ m : ℤ, Measurable fun yH : HyperSub H R P false => b1m m yH := fun m =>
    measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.add
      (measurable_const.mul
        (measurable_pi_apply (⟨.devBiasParam dx 0 m, by simp [P, isDevBiasInnerH]⟩ :
          {c // P c = false})))))
  have hm_B1 : Measurable fun q : HyperSub H R P false × Time => ENNReal.ofReal (B1 q.1 q.2) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum S fun m _ =>
      ((hm_b1m m).comp measurable_fst).ite
        ((measurableSet_singleton m).preimage (hreg_meas.comp measurable_snd)) measurable_const)
  have hb1m_int : ∀ m : ℤ, ∫⁻ yH, ENNReal.ofReal (b1m m yH) ∂hyperSubMeasure P false
      = ENNReal.ofReal ((1 / 4) * Real.exp (-11 + 8 / 100 + (3 / 2) * xi)) := fun m => by
    set c0 : {c // P c = false} := ⟨.devBiasParam dx 0 m, by simp [P, isDevBiasInnerH]⟩
    have hlaw : HasLaw (fun yH : HyperSub H R P false => (yH c0 : ℝ)) (gaussianReal 0 1)
        (hyperSubMeasure P false) :=
      hasLaw_infinitePi_eval (fun c : {c // P c = false} => hyperCoordLaw c.1) c0
    let F : ℝ → ℝ≥0∞ := fun z =>
      ENNReal.ofReal ((1 / 4) * Real.exp (-11 + (3 / 2) * xi)) * ENNReal.ofReal (Real.exp ((2 / 5)
        * z))
    have hmF : Measurable F := measurable_const.mul
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
    have heq : (fun yH : HyperSub H R P false => ENNReal.ofReal (b1m m yH))
        = fun yH => F (yH c0 : ℝ) := funext fun yH => by
      dsimp only [b1m, F, c0]
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    have hmap := lintegral_map (μ := hyperSubMeasure P false) hmF (measurable_pi_apply c0)
    rw [hlaw.map_eq] at hmap; rw [heq, ← hmap]; dsimp only [F]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, db_gauss_exp_lintegral (2 / 5),
      ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 1; congr 1; congr 1; ring
  have hB1_int : ∀ u ∈ Set.Ioc s t, ∫⁻ yH, ENNReal.ofReal (B1 yH u) ∂hyperSubMeasure P false
      ≤ ENNReal.ofReal ((1 / 4) * Real.exp (-11 + 8 / 100 + (3 / 2) * xi)) := fun u hu => by
    set m0 := regimeIdx sw lam u
    have hm0 : m0 ∈ S := Finset.mem_Icc.mpr
      ⟨le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
          (Int.floor_mono (hswm (mul_le_mul_of_nonneg_left hu.1.le hlam.le)))),
        le_trans (Int.floor_mono (hswm (mul_le_mul_of_nonneg_left hu.2 hlam.le)))
          (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    have hpt : ∀ yH, B1 yH u = b1m m0 yH := fun yH => by
      dsimp only [B1]; rw [Finset.sum_eq_single m0]
      · simp [m0]
      · intro m _ hne; exact ite_eq_right (fun he => hne he.symm)
      · intro hnot; exact absurd hm0 hnot
    simp_rw [hpt]; exact (hb1m_int m0).le
  have hmean_yH : ∀ yH, ∫⁻ yD, ENNReal.ofReal (raw (yH, yD) t - raw (yH, yD) s)
      ∂dynSubMeasure Q false
      ≤ ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (B1 yH u) ∂volume := fun yH => by
    set θ := θOf yH
    have hcell_int : ∀ ph m, ∫⁻ yD, ENNReal.ofReal
          (pausedPath (yD ⟨.devBiasCells dx ph m, by simp [Q, isDevBiasInnerD]⟩)
              (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
            - pausedPath (yD ⟨.devBiasCells dx ph m, by simp [Q, isDevBiasInnerD]⟩)
              (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))
          ∂dynSubMeasure Q false
        = ENNReal.ofReal (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t
            - regimeCumIntensity sw lam (devBiasRate dep θ dx) m s) := fun ph m => by
      set c : {c // Q c = false} := ⟨.devBiasCells dx ph m, by simp [Q, isDevBiasInnerD]⟩
      have hlaw := hasLaw_infinitePi_eval (fun j : {j // Q j = false} => dynCoordLaw j.1) c
      have hle := hI_le yH m
      have hsub_law := GenerativeWorld.hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hle
      rw [NNReal.coe_one, one_mul] at hsub_law
      have hm1 : Measurable fun z : Cells =>
          pausedPath z (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
            - pausedPath z (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s) :=
        (GenerativeWorld.measurable_pausedPath _).sub (GenerativeWorld.measurable_pausedPath _)
      have h1 := lintegral_map (μ := dynSubMeasure Q false)
        (ENNReal.measurable_ofReal.comp hm1) (measurable_pi_apply c)
      unfold dynSubMeasure at h1 ⊢; rw [hlaw.map_eq] at h1
      dsimp only [Function.comp_def] at h1
      have h2 := lintegral_map (μ := cellsLaw 1 unitExp) ENNReal.measurable_ofReal hm1
      rw [hsub_law.map_eq] at h2
      change ∫⁻ yD : DynSub H R Q false, ENNReal.ofReal
        (pausedPath (yD c) (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
          - pausedPath (yD c) (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s)) ∂_ = _
      rw [← h1]
      change ∫⁻ a : Cells, ENNReal.ofReal
        (pausedPath a (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
          - pausedPath a (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))
        ∂cellsLaw 1 unitExp = _
      rw [← h2, pauseLaw_unitExp_lintegral_id,
        Real.coe_toNNReal _ (sub_nonneg.mpr hle)]
    have hsum_term : ∀ m ∈ S, ∫⁻ yD, ENNReal.ofReal (PathSample.devBiasMean θ dx m
          * (pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
              (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
            - pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
              (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))
        + PathSample.devBiasMean θ dx m
          * (pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
              (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
            - pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
              (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s)))
          ∂dynSubMeasure Q false
        = ENNReal.ofReal (∫ u in Set.Ioc s t,
            if regimeIdx sw lam u = m then PathSample.devBiasLoad θ dep dx m else 0) :=
        fun m _ => by
      have hnn0 : ∀ yD : DynSub H R Q false,
          0 ≤ pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
            (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
          - pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
            (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s) := fun _ =>
        sub_nonneg.mpr (pausedPath_monotone _ (hI_le yH m))
      have hnn1 : ∀ yD : DynSub H R Q false,
          0 ≤ pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
            (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
          - pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
            (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s) := fun _ =>
        sub_nonneg.mpr (pausedPath_monotone _ (hI_le yH m))
      have hμ0 : 0 ≤ PathSample.devBiasMean θ dx m := (PathSample.logNorm_pos _ _ _).le
      have hpt : ∀ yD : DynSub H R Q false, ENNReal.ofReal (PathSample.devBiasMean θ dx m
            * (pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
              - pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))
          + PathSample.devBiasMean θ dx m
            * (pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
              - pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s)))
          = ENNReal.ofReal (PathSample.devBiasMean θ dx m) * ENNReal.ofReal
              (pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                  (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
                - pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                  (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))
            + ENNReal.ofReal (PathSample.devBiasMean θ dx m) * ENNReal.ofReal
              (pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                  (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
                - pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                  (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s)) := fun yD => by
        rw [ENNReal.ofReal_add (mul_nonneg hμ0 (hnn0 yD)) (mul_nonneg hμ0 (hnn1 yD)),
          ENNReal.ofReal_mul hμ0, ENNReal.ofReal_mul hμ0]
      have hm0 : Measurable fun yD : DynSub H R Q false =>
          ENNReal.ofReal (PathSample.devBiasMean θ dx m) * ENNReal.ofReal
            (pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
              - pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s)) :=
        measurable_const.mul (ENNReal.measurable_ofReal.comp
          (((GenerativeWorld.measurable_pausedPath _).sub
            (GenerativeWorld.measurable_pausedPath _)).comp (measurable_pi_apply _)))
      simp_rw [hpt]
      rw [lintegral_add_left hm0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcell_int 0 m, hcell_int 1 m,
        ← ENNReal.ofReal_mul hμ0,
        ← ENNReal.ofReal_add (mul_nonneg hμ0 (sub_nonneg.mpr (hI_le yH m)))
          (mul_nonneg hμ0 (sub_nonneg.mpr (hI_le yH m))),
        hI_diff yH m, intervalIntegral.integral_of_le hst, ← two_mul, ← mul_assoc]
      congr 1; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      change 2 * PathSample.devBiasMean θ dx m * (if regimeIdx sw lam u = m then
          devBiasRate dep θ dx m u else 0) = if regimeIdx sw lam u = m then
          PathSample.devBiasLoad θ dep dx m else 0
      by_cases hc : regimeIdx sw lam u = m
      · simp only [hc, ↓reduceIte]; unfold devBiasRate
        have hne : 2 * PathSample.devBiasMean θ dx m ≠ 0 :=
          (mul_pos two_pos (PathSample.logNorm_pos _ _ _)).ne'
        exact mul_div_cancel₀ _ hne
      · simp only [hc, ↓reduceIte, mul_zero]
    have hterm_m : ∀ m ∈ S, Measurable fun yD : DynSub H R Q false => ENNReal.ofReal
        (PathSample.devBiasMean θ dx m
            * (pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
              - pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))
          + PathSample.devBiasMean θ dx m
            * (pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
              - pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))) := fun m _ =>
      ENNReal.measurable_ofReal.comp ((measurable_const.mul
        (((GenerativeWorld.measurable_pausedPath _).sub
          (GenerativeWorld.measurable_pausedPath _)).comp (measurable_pi_apply _))).add
        (measurable_const.mul (((GenerativeWorld.measurable_pausedPath _).sub
          (GenerativeWorld.measurable_pausedPath _)).comp (measurable_pi_apply _))))
    have hsum_eq : (fun yD => ENNReal.ofReal (raw (yH, yD) t - raw (yH, yD) s))
        = fun yD => ∑ m ∈ S, ENNReal.ofReal (PathSample.devBiasMean θ dx m
            * (pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
              - pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))
          + PathSample.devBiasMean θ dx m
            * (pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
              - pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))) := funext fun yD => by
      rw [hraw_diff yH yD]
      exact ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
        (mul_nonneg (PathSample.logNorm_pos _ _ _).le
          (sub_nonneg.mpr (pausedPath_monotone _ (hI_le yH m))))
        (mul_nonneg (PathSample.logNorm_pos _ _ _).le
          (sub_nonneg.mpr (pausedPath_monotone _ (hI_le yH m))))
    rw [hsum_eq, lintegral_finsetSum S hterm_m, Finset.sum_congr rfl hsum_term]
    have hsum_int : ∀ m ∈ S, IntegrableOn (fun u =>
        if regimeIdx sw lam u = m then PathSample.devBiasLoad θ dep dx m else 0)
        (Set.Ioc s t) volume := fun m _ => by
      have hL0 : 0 ≤ PathSample.devBiasLoad θ dep dx m :=
        mul_nonneg (by norm_num) (sigmoid_pos _).le
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
        (intervalIntegrable_regimeRate (phaseRate := fun _ _ => PathSample.devBiasLoad θ dep dx m)
          hswm hlam.le m continuous_const (fun _ => hL0)
          (M := PathSample.devBiasLoad θ dep dx m) (fun _ => le_rfl) s t)
    calc ∑ m ∈ S, ENNReal.ofReal (∫ u in Set.Ioc s t,
            if regimeIdx sw lam u = m then PathSample.devBiasLoad θ dep dx m else 0)
        = ∑ m ∈ S, ∫⁻ u in Set.Ioc s t, ENNReal.ofReal
            (if regimeIdx sw lam u = m then PathSample.devBiasLoad θ dep dx m else 0) :=
          Finset.sum_congr rfl fun m hm =>
            ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioc s t))
              (hsum_int m hm) (ae_of_all _ fun _ => by
                dsimp only; split_ifs
                exacts [mul_nonneg (by norm_num) (sigmoid_pos _).le, le_rfl])
      _ = ∫⁻ u in Set.Ioc s t, ∑ m ∈ S, ENNReal.ofReal
            (if regimeIdx sw lam u = m then PathSample.devBiasLoad θ dep dx m else 0) :=
          (lintegral_finsetSum S fun m _ => ENNReal.measurable_ofReal.comp
            (measurable_const.ite (hreg_meas (measurableSet_singleton m)) measurable_const)).symm
      _ ≤ ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (B1 yH u) :=
          setLIntegral_mono_ae
            (hm_B1.comp (measurable_const.prodMk measurable_id)).aemeasurable
            (ae_of_all _ fun u _ => by
              rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => by
                split_ifs; exacts [mul_nonneg (by norm_num) (sigmoid_pos _).le, le_rfl]]
              exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun m _ => by
                split_ifs
                · unfold PathSample.devBiasLoad; dsimp only [b1m]
                  rw [show PathSample.devHost dep dx = h from rfl, hxi_eq yH]
                  have h0 : θ (.devBiasParam dx 0 m)
                      = yH ⟨.devBiasParam dx 0 m, by simp [P, isDevBiasInnerH]⟩ := by
                    simp [θ, θOf, extractHyper, extractHyperCoord, mergePi, P, isDevBiasInnerH]
                  rw [h0]; exact mul_le_mul_of_nonneg_left (db_sigmoid_le_exp _) (by norm_num)
                · exact le_rfl))
  unfold unifiedSubMeasure
  rw [MeasureTheory.lintegral_prod (fun y => ENNReal.ofReal (raw y t - raw y s))
    (ENNReal.measurable_ofReal.comp hm_raw').aemeasurable]
  calc ∫⁻ yH, ∫⁻ yD, ENNReal.ofReal (raw (yH, yD) t - raw (yH, yD) s) ∂dynSubMeasure Q false
          ∂hyperSubMeasure P false
      ≤ ∫⁻ yH, ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (B1 yH u) ∂volume ∂hyperSubMeasure P false :=
        lintegral_mono hmean_yH
    _ = ∫⁻ u in Set.Ioc s t, ∫⁻ yH, ENNReal.ofReal (B1 yH u) ∂hyperSubMeasure P false ∂volume :=
        MeasureTheory.lintegral_lintegral_swap hm_B1.aemeasurable
    _ ≤ ∫⁻ _ in Set.Ioc s t,
          ENNReal.ofReal ((1 / 4) * Real.exp (-11 + 8 / 100 + (3 / 2) * xi)) ∂volume :=
        setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun u hu => hB1_int u hu)
    _ = ENNReal.ofReal ((t - s) * (1 / 4) * Real.exp (-11 + 8 / 100 + (3 / 2) * xi)) := by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private def dbB2m (dx : Option (Fin R)) (xi : ℝ) (m : ℤ)
    (yH : HyperSub H R (isDevBiasInnerH dx) false) : ℝ :=
  let g0 : ℝ := yH ⟨.devBiasParam dx 0 m, by simp [isDevBiasInnerH]⟩
  let g1 : ℝ := yH ⟨.devBiasParam dx 1 m, by simp [isDevBiasInnerH]⟩
  (1 / 8) * Real.exp (-11 + (3 / 2) * xi + (2 / 5) * g0) * Real.exp (-(1 / 2) * g1)

private theorem devBiasRaw_b2m_int (dx : Option (Fin R)) (xi : ℝ) (m : ℤ) :
    ∫⁻ yH, ENNReal.ofReal (dbB2m (H := H) dx xi m yH)
        ∂hyperSubMeasure (isDevBiasInnerH dx) false
      = ENNReal.ofReal ((1 / 8) * Real.exp (-11 + 8 / 100 + 1 / 8 + (3 / 2) * xi)) := by
  let P := isDevBiasInnerH (H := H) dx
  set c0 : {c // P c = false} := ⟨.devBiasParam dx 0 m, by simp [P, isDevBiasInnerH]⟩
  set c1 : {c // P c = false} := ⟨.devBiasParam dx 1 m, by simp [P, isDevBiasInnerH]⟩
  let μP := fun c : {c // P c = false} => hyperCoordLaw c.1
  have hne : c0 ≠ c1 := fun he => by have := congrArg Subtype.val he; simp [c0, c1] at this
  have hind : IndepFun (fun yH : HyperSub H R P false => (yH c0 : ℝ))
      (fun yH => (yH c1 : ℝ)) (hyperSubMeasure P false) :=
    (iIndepFun_infinitePi (P := μP) (X := fun _ => id) (fun _ => measurable_id)).indepFun hne
  have hlaw0 : HasLaw (fun yH : HyperSub H R P false => (yH c0 : ℝ)) (gaussianReal 0 1)
      (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP c0
  have hlaw1 : HasLaw (fun yH : HyperSub H R P false => (yH c1 : ℝ)) (gaussianReal 0 1)
      (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP c1
  have hlaw01 : HasLaw (fun yH : HyperSub H R P false => ((yH c0 : ℝ), (yH c1 : ℝ)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (hyperSubMeasure P false) :=
    ⟨hlaw0.aemeasurable.prodMk hlaw1.aemeasurable, by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hlaw0.aemeasurable hlaw1.aemeasurable).mp hind,
        hlaw0.map_eq, hlaw1.map_eq]⟩
  let F : ℝ × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ((1 / 8) * Real.exp (-11 + (3 / 2) * xi))
      * (ENNReal.ofReal (Real.exp ((2 / 5) * q.1))
        * ENNReal.ofReal (Real.exp (-(1 / 2) * q.2)))
  have hm0 : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp ((2 / 5) * z)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hm1 : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-(1 / 2) * z)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hmF : Measurable F := measurable_const.mul
    ((hm0.comp measurable_fst).mul (hm1.comp measurable_snd))
  have heq : (fun yH : HyperSub H R P false => ENNReal.ofReal (dbB2m dx xi m yH))
      = fun yH => F ((yH c0 : ℝ), (yH c1 : ℝ)) := funext fun yH => by
    dsimp only [dbB2m, F, c0, c1]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.exp_add]; ring
  have hmap := lintegral_map' (μ := hyperSubMeasure P false) hmF.aemeasurable hlaw01.aemeasurable
  rw [hlaw01.map_eq] at hmap; rw [heq, ← hmap]; dsimp only [F]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    MeasureTheory.lintegral_prod_mul hm0.aemeasurable hm1.aemeasurable,
    db_gauss_exp_lintegral (2 / 5), db_gauss_exp_lintegral (-(1 / 2)),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 1; congr 1; congr 1; ring

private theorem db_cell_prob_le (dx : Option (Fin R)) (ph : Fin 2) (m : ℤ)
    {a b : ℝ} (hab : a ≤ b) :
    dynSubMeasure (isDevBiasInnerD (H := H) dx) false
      {yD | 0 < pausedPath (yD ⟨.devBiasCells dx ph m, by simp [isDevBiasInnerD]⟩) b
        - pausedPath (yD ⟨.devBiasCells dx ph m, by simp [isDevBiasInnerD]⟩) a}
      ≤ ENNReal.ofReal (b - a) := by
  let Q := isDevBiasInnerD (H := H) dx
  set c : {c // Q c = false} := ⟨.devBiasCells dx ph m, by simp [Q, isDevBiasInnerD]⟩
  have hlaw := hasLaw_infinitePi_eval (fun j : {j // Q j = false} => dynCoordLaw j.1) c
  have hsub_law := GenerativeWorld.hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
  rw [NNReal.coe_one, one_mul] at hsub_law
  have hm1 : Measurable fun z : Cells => pausedPath z b - pausedPath z a :=
    (GenerativeWorld.measurable_pausedPath _).sub (GenerativeWorld.measurable_pausedPath _)
  unfold dynSubMeasure
  rw [show {yD : DynSub H R Q false | 0 < pausedPath (yD c) b - pausedPath (yD c) a}
      = (fun yD => yD c) ⁻¹' ((fun z : Cells => pausedPath z b - pausedPath z a) ⁻¹' Set.Ioi 0)
      from rfl,
    ← Measure.map_apply (measurable_pi_apply c) (hm1 measurableSet_Ioi), hlaw.map_eq,
    ← Measure.map_apply hm1 measurableSet_Ioi]
  change (Measure.map _ (cellsLaw 1 unitExp)) (Set.Ioi 0) ≤ _
  rw [hsub_law.map_eq]
  exact (db_pauseLaw_Ioi_zero_le _ unitExp).trans_eq
    (by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)])

private theorem db_rate_le_b2m (xi g0 g1 : ℝ) :
    2 * ((1 / 4) * sigmoid (-11 + (3 / 2) * xi + (2 / 5) * g0)
      / (2 * PathSample.logNorm (Real.log 2) (1 / 2) g1))
      ≤ (1 / 8) * Real.exp (-11 + (3 / 2) * xi + (2 / 5) * g0) * Real.exp (-(1 / 2) * g1) := by
  unfold PathSample.logNorm
  rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hsig := db_sigmoid_le_exp (-11 + (3 / 2) * xi + (2 / 5) * g0)
  have hdiv : 2 * ((1 / 4) * sigmoid (-11 + (3 / 2) * xi + (2 / 5) * g0)
        / (2 * (2 * Real.exp ((1 / 2) * g1))))
      = (1 / 8) * sigmoid (-11 + (3 / 2) * xi + (2 / 5) * g0) * Real.exp (-(1 / 2) * g1) := by
    rw [show -(1 / 2 : ℝ) * g1 = -((1 / 2) * g1) by ring, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']; ring
  rw [hdiv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsig (by norm_num))
    (Real.exp_pos _).le

private theorem devBiasRaw_arr_yH [DecidableEq H] (dep : Deployment H R) (dx : Option (Fin R))
    (x : HyperSub H R (isDevBiasInnerH dx) true × DynSub H R (isDevBiasInnerD dx) true)
    {s t : Time} (hst : s ≤ t) (yH : HyperSub H R (isDevBiasInnerH dx) false) :
    let h := PathSample.devHost dep dx
    let xi : ℝ := x.1 ⟨.xiHostOs h, rfl⟩
    let P := isDevBiasInnerH (H := H) dx; let Q := isDevBiasInnerD (H := H) dx
    let sw : Time → ℝ := pausedPath (x.1 ⟨.swHostCells h, rfl⟩)
    let lam : ℝ := PathSample.logNorm (Real.log (1 / 300)) 1 (x.1 ⟨.swHostRateG h, rfl⟩)
    let S : Finset ℤ := Finset.Icc (min (min 0 (regimeIdx sw lam s)) (min 0 (regimeIdx sw lam t)))
      (max (max 0 (regimeIdx sw lam s)) (max 0 (regimeIdx sw lam t)))
    let raw := fun y => devBiasRaw (extractHyper (mergeUnified P Q (x, y)).1)
      (extractDyn (mergeUnified P Q (x, y)).2) dep dx
    dynSubMeasure Q false {yD | 0 < raw (yH, yD) t - raw (yH, yD) s}
      ≤ ∫⁻ u in Set.Ioc s t, ENNReal.ofReal
          (∑ m ∈ S, if regimeIdx sw lam u = m then dbB2m dx xi m yH else 0) ∂volume := by
  intro h xi P Q sw lam S raw
  have hlam : 0 < lam := PathSample.logNorm_pos _ _ _
  have hswm : Monotone sw := pausedPath_monotone _
  set θ : HyperPaths H R := extractHyper (mergePi P (x.1, yH))
  have hxi_eq : PathSample.xiOs θ h = xi := by
    simp [PathSample.xiOs, θ, extractHyper, extractHyperCoord, mergePi, P, isDevBiasInnerH, xi]
  obtain ⟨hI_diff0, hI_le0, hraw_diff0⟩ := devBiasRaw_diff_decomp dep dx x hst
  have hI_diff : ∀ m, regimeCumIntensity sw lam (devBiasRate dep θ dx) m t
      - regimeCumIntensity sw lam (devBiasRate dep θ dx) m s
      = ∫ u in s..t, if regimeIdx sw lam u = m then devBiasRate dep θ dx m u else 0 :=
    fun m => hI_diff0 yH m
  have hI_le : ∀ m, regimeCumIntensity sw lam (devBiasRate dep θ dx) m s
      ≤ regimeCumIntensity sw lam (devBiasRate dep θ dx) m t := fun m => hI_le0 yH m
  have hraw_diff : ∀ yD, raw (yH, yD) t - raw (yH, yD) s
      = ∑ m ∈ S, (PathSample.devBiasMean θ dx m
            * (pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
              - pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))
          + PathSample.devBiasMean θ dx m
            * (pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
              - pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
                (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))) :=
    fun yD => hraw_diff0 yH yD
  have hreg_meas : Measurable (fun u : Time => regimeIdx sw lam u) :=
    Int.measurable_floor.comp
      ((pausedPath_monotone _).measurable.comp (measurable_const.mul measurable_id))
  have hsub : {yD : DynSub H R Q false | 0 < raw (yH, yD) t - raw (yH, yD) s}
      ⊆ ⋃ m ∈ S, ({yD | 0 < pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
            (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
          - pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
            (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s)}
        ∪ {yD | 0 < pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
            (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
          - pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
            (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s)}) := fun yD hyD => by
    rw [Set.mem_ofPred_eq, hraw_diff yD] at hyD
    by_contra hnot; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists,
      not_or, not_lt] at hnot
    have hle0 : ∑ m ∈ S, (PathSample.devBiasMean θ dx m
          * (pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
              (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
            - pausedPath (yD ⟨.devBiasCells dx 0 m, by simp [Q, isDevBiasInnerD]⟩)
              (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))
        + PathSample.devBiasMean θ dx m
          * (pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
              (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t)
            - pausedPath (yD ⟨.devBiasCells dx 1 m, by simp [Q, isDevBiasInnerD]⟩)
              (regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))) ≤ 0 :=
      Finset.sum_nonpos fun m hm => add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (PathSample.logNorm_pos _ _ _).le (hnot m hm).1)
        (mul_nonpos_of_nonneg_of_nonpos (PathSample.logNorm_pos _ _ _).le (hnot m hm).2)
    linarith
  have hsum_int : ∀ m ∈ S, IntegrableOn
      (fun u => if regimeIdx sw lam u = m then 2 * devBiasRate dep θ dx m u else 0)
      (Set.Ioc s t) volume := fun m _ =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
      (intervalIntegrable_regimeRate hswm hlam.le
        (phaseRate := fun j u => 2 * devBiasRate dep θ dx j u) m
        (continuous_const.mul continuous_const)
        (fun v => mul_nonneg (by norm_num) (devBiasRate_nonneg dep θ dx m v))
        (M := 2 * devBiasRate dep θ dx m 0) (fun _ => le_rfl) s t)
  have hm_rhs : Measurable fun u : Time => ENNReal.ofReal
      (∑ m ∈ S, if regimeIdx sw lam u = m then dbB2m dx xi m yH else 0) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum S fun m _ =>
      measurable_const.ite (hreg_meas (measurableSet_singleton m)) measurable_const)
  have hstep1 : dynSubMeasure Q false {yD | 0 < raw (yH, yD) t - raw (yH, yD) s}
      ≤ ∑ m ∈ S, (ENNReal.ofReal (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t
            - regimeCumIntensity sw lam (devBiasRate dep θ dx) m s)
          + ENNReal.ofReal (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t
            - regimeCumIntensity sw lam (devBiasRate dep θ dx) m s)) :=
    (measure_mono hsub).trans ((measure_biUnion_finset_le S _).trans (Finset.sum_le_sum fun m _ =>
      (measure_union_le _ _).trans (add_le_add (db_cell_prob_le dx 0 m (hI_le m))
        (db_cell_prob_le dx 1 m (hI_le m)))))
  have hstep2 : ∑ m ∈ S, (ENNReal.ofReal (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t
          - regimeCumIntensity sw lam (devBiasRate dep θ dx) m s)
        + ENNReal.ofReal (regimeCumIntensity sw lam (devBiasRate dep θ dx) m t
          - regimeCumIntensity sw lam (devBiasRate dep θ dx) m s))
      = ∑ m ∈ S, ∫⁻ u in Set.Ioc s t, ENNReal.ofReal
          (if regimeIdx sw lam u = m then 2 * devBiasRate dep θ dx m u else 0) ∂volume := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hI_le m)) (sub_nonneg.mpr (hI_le m)),
      ← two_mul, hI_diff m, intervalIntegral.integral_of_le hst, ← integral_const_mul,
      show (∫ u in Set.Ioc s t,
          2 * if regimeIdx sw lam u = m then devBiasRate dep θ dx m u else 0)
        = ∫ u in Set.Ioc s t,
            if regimeIdx sw lam u = m then 2 * devBiasRate dep θ dx m u else 0 from
        setIntegral_congr_fun measurableSet_Ioc fun u _ => by
          by_cases hc : regimeIdx sw lam u = m
          · simp only [hc, ↓reduceIte]
          · simp only [hc, ↓reduceIte, mul_zero],
      ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioc s t))
        (hsum_int m hm) (ae_of_all _ fun u => by
          dsimp only; split_ifs
          exacts [mul_nonneg (by norm_num) (devBiasRate_nonneg dep θ dx m u), le_rfl])]
  have hstep3 : ∑ m ∈ S, ∫⁻ u in Set.Ioc s t, ENNReal.ofReal
        (if regimeIdx sw lam u = m then 2 * devBiasRate dep θ dx m u else 0) ∂volume
      = ∫⁻ u in Set.Ioc s t, ∑ m ∈ S, ENNReal.ofReal
          (if regimeIdx sw lam u = m then 2 * devBiasRate dep θ dx m u else 0) ∂volume :=
    (lintegral_finsetSum (μ := volume.restrict (Set.Ioc s t)) S
      (f := fun m u => ENNReal.ofReal
        (if regimeIdx sw lam u = m then 2 * devBiasRate dep θ dx m u else 0))
      fun m _ => ENNReal.measurable_ofReal.comp
        ((measurable_const (a := 2 * devBiasRate dep θ dx m 0)).ite
          (hreg_meas (measurableSet_singleton m)) measurable_const)).symm
  have hpt_le : ∀ u, ∑ m ∈ S, ENNReal.ofReal
        (if regimeIdx sw lam u = m then 2 * devBiasRate dep θ dx m u else 0)
      ≤ ENNReal.ofReal (∑ m ∈ S, if regimeIdx sw lam u = m then dbB2m dx xi m yH else 0) :=
      fun u => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => by
      split_ifs; exacts [mul_nonneg (by norm_num) (devBiasRate_nonneg dep θ dx m u), le_rfl]]
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun m _ => ?_)
    split_ifs
    · unfold devBiasRate PathSample.devBiasLoad PathSample.devBiasMean dbB2m; dsimp only
      rw [show PathSample.devHost dep dx = h from rfl, hxi_eq]
      have h0 : θ (.devBiasParam dx 0 m)
          = yH ⟨.devBiasParam dx 0 m, by simp [isDevBiasInnerH]⟩ := by
        simp [θ, extractHyper, extractHyperCoord, mergePi, P, isDevBiasInnerH]
      have h1 : θ (.devBiasParam dx 1 m)
          = yH ⟨.devBiasParam dx 1 m, by simp [isDevBiasInnerH]⟩ := by
        simp [θ, extractHyper, extractHyperCoord, mergePi, P, isDevBiasInnerH]
      rw [h0, h1]; exact db_rate_le_b2m xi _ _
    · exact le_rfl
  exact hstep1.trans ((hstep2.trans hstep3).le.trans
    (setLIntegral_mono_ae hm_rhs.aemeasurable (ae_of_all _ fun u _ => hpt_le u)))

private theorem devBiasRaw_inner_prob [DecidableEq H] (dep : Deployment H R) (dx : Option (Fin R))
    (x : HyperSub H R (isDevBiasInnerH dx) true × DynSub H R (isDevBiasInnerD dx) true)
    {s t : Time} (hst : s ≤ t) :
    let h := PathSample.devHost dep dx
    let xi : ℝ := x.1 ⟨.xiHostOs h, rfl⟩
    let P := isDevBiasInnerH (H := H) dx; let Q := isDevBiasInnerD (H := H) dx
    let raw := fun y => devBiasRaw (extractHyper (mergeUnified P Q (x, y)).1)
      (extractDyn (mergeUnified P Q (x, y)).2) dep dx
    unifiedSubMeasure P Q false {y | 0 < raw y t - raw y s}
      ≤ ENNReal.ofReal ((t - s) * (1 / 8)
          * Real.exp (-11 + 8 / 100 + 1 / 8 + (3 / 2) * xi)) := by
  intro h xi P Q raw
  set sw : Time → ℝ := pausedPath (x.1 ⟨.swHostCells h, rfl⟩)
  set lam : ℝ := PathSample.logNorm (Real.log (1 / 300)) 1 (x.1 ⟨.swHostRateG h, rfl⟩)
  have hlam : 0 < lam := PathSample.logNorm_pos _ _ _
  have hswm : Monotone sw := pausedPath_monotone _
  set S : Finset ℤ := Finset.Icc (min (min 0 (regimeIdx sw lam s)) (min 0 (regimeIdx sw lam t)))
    (max (max 0 (regimeIdx sw lam s)) (max 0 (regimeIdx sw lam t)))
  have hm_raw' : Measurable fun y : HyperSub H R P false × DynSub H R Q false =>
      raw y t - raw y s :=
    ((measurable_devBiasRaw dep dx t).sub (measurable_devBiasRaw dep dx s)).comp
      ((db_measurable_mergeUnified P Q).comp (measurable_const.prodMk measurable_id))
  have hreg_meas : Measurable (fun u : Time => regimeIdx sw lam u) :=
    Int.measurable_floor.comp
      ((pausedPath_monotone _).measurable.comp (measurable_const.mul measurable_id))
  set B2 : HyperSub H R P false → Time → ℝ := fun yH u =>
    ∑ m ∈ S, if regimeIdx sw lam u = m then dbB2m dx xi m yH else 0
  have hm_b2m : ∀ m : ℤ, Measurable fun yH : HyperSub H R P false => dbB2m dx xi m yH := fun m =>
    (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.add
      (measurable_const.mul
        (measurable_pi_apply (⟨.devBiasParam dx 0 m, by simp [P, isDevBiasInnerH]⟩ :
          {c // P c = false})))))).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_pi_apply (⟨.devBiasParam dx 1 m, by simp [P, isDevBiasInnerH]⟩ :
          {c // P c = false}))))
  have hm_B2 : Measurable fun q : HyperSub H R P false × Time => ENNReal.ofReal (B2 q.1 q.2) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum S fun m _ =>
      ((hm_b2m m).comp measurable_fst).ite
        ((measurableSet_singleton m).preimage (hreg_meas.comp measurable_snd)) measurable_const)
  have hB2_int : ∀ u ∈ Set.Ioc s t, ∫⁻ yH, ENNReal.ofReal (B2 yH u) ∂hyperSubMeasure P false
      ≤ ENNReal.ofReal ((1 / 8) * Real.exp (-11 + 8 / 100 + 1 / 8 + (3 / 2) * xi)) := fun u hu => by
    set m0 := regimeIdx sw lam u
    have hm0 : m0 ∈ S := Finset.mem_Icc.mpr
      ⟨le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
          (Int.floor_mono (hswm (mul_le_mul_of_nonneg_left hu.1.le hlam.le)))),
        le_trans (Int.floor_mono (hswm (mul_le_mul_of_nonneg_left hu.2 hlam.le)))
          (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    have hpt : ∀ yH, B2 yH u = dbB2m dx xi m0 yH := fun yH => by
      dsimp only [B2]; rw [Finset.sum_eq_single m0]
      · simp [m0]
      · intro m _ hne; exact ite_eq_right (fun he => hne he.symm)
      · intro hnot; exact absurd hm0 hnot
    simp_rw [hpt]; exact (devBiasRaw_b2m_int dx xi m0).le
  unfold unifiedSubMeasure
  rw [Measure.prod_apply (measurableSet_lt measurable_const hm_raw')]
  calc ∫⁻ yH, dynSubMeasure Q false (Prod.mk yH ⁻¹' {y | 0 < raw y t - raw y s})
          ∂hyperSubMeasure P false
      ≤ ∫⁻ yH, ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (B2 yH u) ∂volume ∂hyperSubMeasure P false :=
        lintegral_mono fun yH => devBiasRaw_arr_yH dep dx x hst yH
    _ = ∫⁻ u in Set.Ioc s t, ∫⁻ yH, ENNReal.ofReal (B2 yH u) ∂hyperSubMeasure P false ∂volume :=
        MeasureTheory.lintegral_lintegral_swap hm_B2.aemeasurable
    _ ≤ ∫⁻ _ in Set.Ioc s t, ENNReal.ofReal
          ((1 / 8) * Real.exp (-11 + 8 / 100 + 1 / 8 + (3 / 2) * xi)) ∂volume :=
        setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun u hu => hB2_int u hu)
    _ = ENNReal.ofReal ((t - s) * (1 / 8)
          * Real.exp (-11 + 8 / 100 + 1 / 8 + (3 / 2) * xi)) := by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private theorem devBiasRaw_inner_bounds [DecidableEq H] (dep : Deployment H R) (dx : Option (Fin R))
    (x : HyperSub H R (isDevBiasInnerH dx) true × DynSub H R (isDevBiasInnerD dx) true)
    {s t : Time} (hst : s ≤ t) :
    let h := PathSample.devHost dep dx
    let xi : ℝ := x.1 ⟨.xiHostOs h, rfl⟩
    let P := isDevBiasInnerH (H := H) dx; let Q := isDevBiasInnerD (H := H) dx
    let raw := fun y => devBiasRaw (extractHyper (mergeUnified P Q (x, y)).1)
      (extractDyn (mergeUnified P Q (x, y)).2) dep dx
    (∫⁻ y, ENNReal.ofReal (raw y t - raw y s) ∂unifiedSubMeasure P Q false
      ≤ ENNReal.ofReal ((t - s) * (1 / 4) * Real.exp (-11 + 8 / 100 + (3 / 2) * xi)))
    ∧ (unifiedSubMeasure P Q false {y | 0 < raw y t - raw y s}
      ≤ ENNReal.ofReal ((t - s) * (1 / 8)
          * Real.exp (-11 + 8 / 100 + 1 / 8 + (3 / 2) * xi))) :=
  ⟨devBiasRaw_inner_lintegral dep dx x hst, devBiasRaw_inner_prob dep dx x hst⟩

private theorem db_exp_num_bounds :
    (1 / 4 : ℝ) * Real.exp (-9795 / 1000) ≤ zToR 1400
      ∧ (5463 / 10000 : ℝ) * (1 / 8) * Real.exp (-967 / 100) ≤ zToR 600 := by
  have h1 : Real.exp (-9795 / 1000 : ℝ) ≤ (zToR (zExpNegHi (48975 * (zScale / 10000)))) ^ 2 := by
    have ha := zExpNegHi_ge (u := 48975 * (zScale / 10000)) (by unfold zScale; decide)
    rw [show -zToR (48975 * (zScale / 10000)) = -48975 / 10000 by unfold zToR zScale; norm_num]
      at ha
    rw [show (-9795 / 1000 : ℝ) = -48975 / 10000 + -48975 / 10000 by norm_num, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le ha 2
  have h1z : zExpNegHi (48975 * (zScale / 10000)) ≤ 748000 := by decide +kernel
  have h1r : zToR (zExpNegHi (48975 * (zScale / 10000))) ≤ 748000 / 100000000 := by
    unfold zToR zScale; exact div_le_div_of_nonneg_right (by exact_mod_cast h1z) (by norm_num)
  have h2 : Real.exp (-967 / 100 : ℝ) ≤ (zToR (zExpNegHi (4835 * (zScale / 1000)))) ^ 2 := by
    have hb := zExpNegHi_ge (u := 4835 * (zScale / 1000)) (by unfold zScale; decide)
    rw [show -zToR (4835 * (zScale / 1000)) = -4835 / 1000 by unfold zToR zScale; norm_num] at hb
    rw [show (-967 / 100 : ℝ) = -4835 / 1000 + -4835 / 1000 by norm_num, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hb 2
  have h2z : zExpNegHi (4835 * (zScale / 1000)) ≤ 797000 := by decide +kernel
  have h2r : zToR (zExpNegHi (4835 * (zScale / 1000))) ≤ 797000 / 100000000 := by
    unfold zToR zScale; exact div_le_div_of_nonneg_right (by exact_mod_cast h2z) (by norm_num)
  have h1nn : 0 ≤ zToR (zExpNegHi (48975 * (zScale / 10000))) :=
    le_trans (Real.exp_pos _).le (zExpNegHi_ge (by unfold zScale; decide))
  have h2nn : 0 ≤ zToR (zExpNegHi (4835 * (zScale / 1000))) :=
    le_trans (Real.exp_pos _).le (zExpNegHi_ge (by unfold zScale; decide))
  have hsq1 : (zToR (zExpNegHi (48975 * (zScale / 10000)))) ^ 2 ≤ (748000 / 100000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ h1nn h1r 2
  have hsq2 : (zToR (zExpNegHi (4835 * (zScale / 1000)))) ^ 2 ≤ (797000 / 100000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ h2nn h2r 2
  unfold zToR zScale; constructor <;> norm_num at hsq1 hsq2 ⊢ <;> linarith

private theorem lintegral_devBiasRaw_sub_le [DecidableEq H] (dep : Deployment H R)
    (dx : Option (Fin R)) {s t : Time} (hst : s ≤ t) :
    ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx t
        - devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx s) ∂unifiedMeasure
      ≤ ENNReal.ofReal ((t - s) * zToR 1400) := by
  set h := PathSample.devHost dep dx
  set P := isDevBiasInnerH (H := H) dx; set Q := isDevBiasInnerD (H := H) dx
  rw [db_lintegral_unified_split P Q
    (f := fun p => ENNReal.ofReal (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx t
      - devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx s))
    (ENNReal.measurable_ofReal.comp
      ((measurable_devBiasRaw dep dx t).sub (measurable_devBiasRaw dep dx s)))]
  have hlaw_xi : HasLaw (fun x : HyperSub H R P true × DynSub H R Q true =>
      (x.1 ⟨.xiHostOs h, rfl⟩ : ℝ)) (gaussianReal 0 1) (unifiedSubMeasure P Q true) :=
    hasLaw_hyperSub_eval (.xiHostOs h) rfl
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (devBiasRaw (extractHyper (mergeUnified P Q (x, y)).1)
          (extractDyn (mergeUnified P Q (x, y)).2) dep dx t
        - devBiasRaw (extractHyper (mergeUnified P Q (x, y)).1)
          (extractDyn (mergeUnified P Q (x, y)).2) dep dx s) ∂unifiedSubMeasure P Q false
        ∂unifiedSubMeasure P Q true
      ≤ ∫⁻ x, ENNReal.ofReal ((t - s) * (1 / 4)
          * Real.exp (-11 + 8 / 100 + (3 / 2) * (x.1 ⟨.xiHostOs h, rfl⟩ : ℝ)))
          ∂unifiedSubMeasure P Q true :=
        lintegral_mono fun x => (devBiasRaw_inner_bounds dep dx x hst).1
    _ = ∫⁻ xi, ENNReal.ofReal ((t - s) * (1 / 4) * Real.exp (-11 + 8 / 100 + (3 / 2) * xi))
          ∂gaussianReal 0 1 := by
        have hm : Measurable fun xi : ℝ =>
            ENNReal.ofReal ((t - s) * (1 / 4) * Real.exp (-11 + 8 / 100 + (3 / 2) * xi)) :=
          ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul measurable_id))))
        rw [← hlaw_xi.map_eq, lintegral_map' hm.aemeasurable hlaw_xi.aemeasurable]
    _ = ENNReal.ofReal ((t - s) * ((1 / 4) * Real.exp (-9795 / 1000))) := by
        have hsp : (fun xi : ℝ => ENNReal.ofReal ((t - s) * (1 / 4)
              * Real.exp (-11 + 8 / 100 + (3 / 2) * xi)))
            = fun xi => ENNReal.ofReal ((t - s) * (1 / 4) * Real.exp (-11 + 8 / 100))
              * ENNReal.ofReal (Real.exp ((3 / 2) * xi)) := funext fun xi => by
          rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) (by norm_num))
            (Real.exp_pos _).le)]
          congr 1; rw [Real.exp_add]; ring
        have hint : Integrable (fun xi => Real.exp ((3 / 2) * xi)) (gaussianReal 0 1) := by
          refine ⟨(Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral]
          have hne : (fun z => ‖Real.exp ((3 / 2) * z)‖ₑ)
              = fun z => ENNReal.ofReal ((PathSample.logNorm 0 (3 / 2) z) ^ 1) := funext fun z => by
            rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]; simp [PathSample.logNorm]
          rw [hne]; exact logNorm_lintegral_pow_lt_top 0 (3 / 2) 1
        rw [hsp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
          integral_exp_mul_gaussianReal (3 / 2),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) (by norm_num))
            (Real.exp_pos _).le)]
        congr 1; rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 3; norm_num
    _ ≤ ENNReal.ofReal ((t - s) * zToR 1400) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left db_exp_num_bounds.1 (sub_nonneg.mpr hst))

private theorem prob_devBiasRaw_sub_pos_le [DecidableEq H] (dep : Deployment H R)
    (dx : Option (Fin R)) {s t : Time} (hst : s ≤ t) (hspan : t - s ≤ 5463 / 10000) :
    unifiedMeasure {p : UnifiedSpace H R |
        0 < devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx t
          - devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx s}
      ≤ ENNReal.ofReal (zToR 600) := by
  set h := PathSample.devHost dep dx
  set P := isDevBiasInnerH (H := H) dx; set Q := isDevBiasInnerD (H := H) dx
  have hm_sub : MeasurableSet {p : UnifiedSpace H R |
      0 < devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx t
        - devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx s} :=
    measurableSet_lt measurable_const
      ((measurable_devBiasRaw dep dx t).sub (measurable_devBiasRaw dep dx s))
  rw [measure_unified_split P Q hm_sub]
  have hlaw_xi : HasLaw (fun x : HyperSub H R P true × DynSub H R Q true =>
      (x.1 ⟨.xiHostOs h, rfl⟩ : ℝ)) (gaussianReal 0 1) (unifiedSubMeasure P Q true) :=
    hasLaw_hyperSub_eval (.xiHostOs h) rfl
  calc ∫⁻ x, unifiedSubMeasure P Q false {y |
          0 < devBiasRaw (extractHyper (mergeUnified P Q (x, y)).1)
              (extractDyn (mergeUnified P Q (x, y)).2) dep dx t
            - devBiasRaw (extractHyper (mergeUnified P Q (x, y)).1)
              (extractDyn (mergeUnified P Q (x, y)).2) dep dx s} ∂unifiedSubMeasure P Q true
      ≤ ∫⁻ x, ENNReal.ofReal ((t - s) * (1 / 8)
          * Real.exp (-11 + 8 / 100 + 1 / 8 + (3 / 2) * (x.1 ⟨.xiHostOs h, rfl⟩ : ℝ)))
          ∂unifiedSubMeasure P Q true :=
        lintegral_mono fun x => (devBiasRaw_inner_bounds dep dx x hst).2
    _ = ∫⁻ xi, ENNReal.ofReal ((t - s) * (1 / 8)
          * Real.exp (-11 + 8 / 100 + 1 / 8 + (3 / 2) * xi)) ∂gaussianReal 0 1 := by
        have hm : Measurable fun xi : ℝ =>
            ENNReal.ofReal ((t - s) * (1 / 8) * Real.exp (-11 + 8 / 100 + 1 / 8 + (3 / 2) * xi)) :=
          ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul measurable_id))))
        rw [← hlaw_xi.map_eq, lintegral_map' hm.aemeasurable hlaw_xi.aemeasurable]
    _ = ENNReal.ofReal ((t - s) * (1 / 8) * Real.exp (-967 / 100)) := by
        have hsp : (fun xi : ℝ => ENNReal.ofReal ((t - s) * (1 / 8)
              * Real.exp (-11 + 8 / 100 + 1 / 8 + (3 / 2) * xi)))
            = fun xi => ENNReal.ofReal ((t - s) * (1 / 8) * Real.exp (-11 + 8 / 100 + 1 / 8))
              * ENNReal.ofReal (Real.exp ((3 / 2) * xi)) := funext fun xi => by
          rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) (by norm_num))
            (Real.exp_pos _).le)]
          congr 1; rw [Real.exp_add]; ring
        have hint : Integrable (fun xi => Real.exp ((3 / 2) * xi)) (gaussianReal 0 1) := by
          refine ⟨(Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral]
          have hne : (fun z => ‖Real.exp ((3 / 2) * z)‖ₑ)
              = fun z => ENNReal.ofReal ((PathSample.logNorm 0 (3 / 2) z) ^ 1) := funext fun z => by
            rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]; simp [PathSample.logNorm]
          rw [hne]; exact logNorm_lintegral_pow_lt_top 0 (3 / 2) 1
        rw [hsp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
          integral_exp_mul_gaussianReal (3 / 2),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) (by norm_num))
            (Real.exp_pos _).le), mul_assoc, ← Real.exp_add]
        congr 3; norm_num
    _ ≤ ENNReal.ofReal (zToR 600) :=
        ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hspan (by norm_num))
            (Real.exp_pos _).le).trans db_exp_num_bounds.2)

private theorem devBiasRawM_shift_extract [DecidableEq H] (dep : Deployment H R)
    (dx : Option (Fin R)) (δ : ℝ) :
    ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure, ∀ t : Time,
      devBiasRawM (shiftPathsM dep (fun _ => -δ) (extractPaths p)) dep dx t
        = devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx (t + δ)
          - devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx δ := by
  set h := PathSample.devHost dep dx
  set A : Set (UnifiedSpace H R) := {p | ∃ k : ℤ,
    pausedPath (p.1 (.swHostCells h)) (PathSample.hostSwRate (extractHyper p.1) h * δ) = (k : ℝ)}
  have hAe : ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure, p ∈ A := by
    set P : HyperCoord H R → Bool := fun c => match c with | .swHostCells _ => false | _ => true
    set Q : DynCoord H R → Bool := fun _ => true
    have hmeas : MeasurableSet A := by
      have hm_eval : Measurable fun p : UnifiedSpace H R =>
          pausedPath (p.1 (.swHostCells h)) (PathSample.hostSwRate (extractHyper p.1) h * δ) :=
        show Measurable ((fun q : Cells × ℝ => pausedPath q.1 q.2) ∘
            fun p : UnifiedSpace H R => (p.1 (.swHostCells h),
              PathSample.hostSwRate (extractHyper p.1) h * δ)) from
          measurable_pausedPath_uncurry.comp
            (((measurable_pi_apply (HyperCoord.swHostCells h)).comp measurable_fst).prodMk
              (((lp_measurable_logNorm _ _).comp
                ((measurable_pi_apply (HyperCoord.swHostRateG h)).comp measurable_fst)).mul_const
                  δ))
      have hA_eq : A = (fun p : UnifiedSpace H R =>
          pausedPath (p.1 (.swHostCells h)) (PathSample.hostSwRate (extractHyper p.1) h * δ)) ⁻¹'
          Set.range (Int.cast : ℤ → ℝ) := by ext p; simp [A, eq_comm]
      rw [hA_eq]; exact (Set.countable_range _).measurableSet.preimage hm_eval
    rw [ae_iff]; change unifiedMeasure Aᶜ = 0; rw [measure_unified_split P Q hmeas.compl]
    have h0 : ∀ x, unifiedSubMeasure P Q false {y | mergeUnified P Q (x, y) ∈ Aᶜ} = 0 := fun x => by
      set u : ℝ := PathSample.logNorm (Real.log (1 / 300)) 1 (x.1 ⟨.swHostRateG h, rfl⟩) * δ
      have hae_u := db_ae_int_pausedPath_dirac u
      have hlaw := hasLaw_hyperSub_eval (P := P) (Q := Q) (b := false) (.swHostCells h) rfl
      have hpre : {y : HyperSub H R P false × DynSub H R Q false | mergeUnified P Q (x, y) ∈ Aᶜ}
          = (fun y => y.1 ⟨.swHostCells h, rfl⟩) ⁻¹' {c : Cells | ¬ ∃ k : ℤ, pausedPath c u
              = (k : ℝ)} := by
        ext y; simp [A, mergeUnified, mergePi, P, PathSample.hostSwRate, extractHyper,
          extractHyperCoord, u]
      have hm_set : MeasurableSet {c : Cells | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)} := by
        rw [show {c : Cells | ¬ ∃ k : ℤ, pausedPath c u = (k : ℝ)}
          = (fun c => pausedPath c u) ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ by ext c; simp [eq_comm]]
        exact (Set.countable_range _).measurableSet.compl.preimage
          (GenerativeWorld.measurable_pausedPath u)
      rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm_set, hlaw.map_eq]
      exact ae_iff.mp hae_u
    simp only [Set.mem_compl_iff] at h0; simp [h0]
  filter_upwards [hAe] with p ⟨k₀, hk₀⟩ t
  set θ := extractHyper p.1; set ω := extractDyn p.2
  have hreg := extractRegular p.1 p.2
  have hrc : PathsRightCont θ ω := extractRightCont p.1 p.2
  change devBiasRawM (shiftPathsM dep (fun _ => -δ) (θ, ω)) dep dx t = _
  rw [shiftPathsM_eq_shiftPaths hrc dep (fun _ => -δ)]
  set θ' := shiftHyperPaths dep (fun _ => -δ) θ
  set ω' := shiftDynPaths dep (fun _ => -δ) θ ω
  have hrc_add : ∀ (f : Time → ℝ) (a c : ℝ),
      (∀ v, ContinuousWithinAt f (Set.Ici v) v) →
      ∀ v, ContinuousWithinAt (fun x => f (x + a) - c) (Set.Ici v) v := fun f a c hf v =>
    ((hf (v + a)).comp (f := fun x : ℝ => x + a)
      (continuous_id.add continuous_const).continuousWithinAt
      (fun x hx => add_le_add_left hx a)).sub continuousWithinAt_const
  have hrm' : ∀ v, regimeIdxM (θ' (.swHostCells h)) (PathSample.hostSwRate θ' h) v
      = regimeIdx (θ' (.swHostCells h)) (PathSample.hostSwRate θ' h) v := fun v => by
    unfold regimeIdxM regimeIdx
    change ⌊GenerativeWorld.valueAfter
      (fun x => θ (.swHostCells h) (x + -(PathSample.hostSwRate θ h * (-δ)))
        - θ (.swHostCells h) (-(PathSample.hostSwRate θ h * (-δ)))) _⌋ = _
    rw [GenerativeWorld.valueAfter_eq (hrc_add _ _ _ (hrc.swHost_rc h) _)]; rfl
  have hrawM_eq : devBiasRawM (θ', ω') dep dx t = devBiasRaw θ' ω' dep dx t := by
    unfold devBiasRawM devBiasRaw switchedCoxRaw; dsimp only
    rw [show PathSample.devHost dep dx = h from rfl, hrm' t]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp0 : ∀ v, GenerativeWorld.valueAfter (ω' (.devBiasCells dx 0 k)) v
        = ω' (.devBiasCells dx 0 k) v := fun v =>
      GenerativeWorld.valueAfter_eq (hrc_add _ _ _ (hrc.devBias_rc dx 0 _) v)
    have hp1 : ∀ v, GenerativeWorld.valueAfter (ω' (.devBiasCells dx 1 k)) v
        = ω' (.devBiasCells dx 1 k) v := fun v =>
      GenerativeWorld.valueAfter_eq (hrc_add _ _ _ (hrc.devBias_rc dx 1 _) v)
    rw [hp0, hp1]
    have hI : (∫ v in (0 : ℝ)..t,
          if regimeIdxM (θ' (.swHostCells h)) (PathSample.hostSwRate θ' h) v = k
          then devBiasRate dep θ' dx k v else 0)
        = regimeCumIntensity (θ' (.swHostCells h)) (PathSample.hostSwRate θ' h)
            (devBiasRate dep θ' dx) k t := by
      unfold regimeCumIntensity
      exact intervalIntegral.integral_congr fun v _ => by rw [hrm' v]
    rw [hI]
  rw [hrawM_eq]
  have hk₀' : θ (.swHostCells h) (-(PathSample.hostSwRate θ h * (-δ))) = (k₀ : ℝ) := by
    simpa [θ, extractHyper, extractHyperCoord, mul_neg, neg_neg] using hk₀
  have hswIdx : hostSwIdx θ (fun _ => -δ) h = k₀ := by
    unfold hostSwIdx; rw [hk₀', Int.floor_intCast]
  have hshift := switchedCoxRaw_shift (hreg.swHost_zero h) (hreg.swHost_mono h)
    (PathSample.logNorm_pos _ _ _).le hk₀'
    (rate₁ := devBiasRate dep θ dx) (rate₂ := devBiasRate dep θ dx)
    (mean₁ := PathSample.devBiasMean θ dx) (mean₂ := PathSample.devBiasMean θ dx)
    (M₁ := fun m => devBiasRate dep θ dx m 0) (M₂ := fun m => devBiasRate dep θ dx m 0)
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun m v => devBiasRate_nonneg dep θ dx m v) (fun m v => devBiasRate_nonneg dep θ dx m v)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun m => hreg.devBias_zero dx 0 m) (fun m => hreg.devBias_zero dx 1 m) t
  have hbp : ∀ idx m, θ' (.devBiasParam dx idx m) = θ (.devBiasParam dx idx (m + k₀)) :=
      fun idx m => by
    change θ (.devBiasParam dx idx (m + hostSwIdx θ (fun _ => -δ) h)) = _; rw [hswIdx]
  have hxiO : PathSample.xiOs θ' h = PathSample.xiOs θ h := rfl
  have hm_eq : PathSample.devBiasMean θ' dx = fun m => PathSample.devBiasMean θ dx (m + k₀) := by
    funext m; unfold PathSample.devBiasMean; simp only [hbp]
  have hr_eq : devBiasRate dep θ' dx = fun m u => devBiasRate dep θ dx (m + k₀) (u + δ) := by
    funext m u; unfold devBiasRate PathSample.devBiasLoad PathSample.devBiasMean; dsimp only
    rw [show PathSample.devHost dep dx = h from rfl, hxiO, hbp, hbp]
  have hp : ∀ ph, (fun m => ω' (.devBiasCells dx ph m))
      = fun m v => ω (.devBiasCells dx ph (m + k₀))
          (v + regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (devBiasRate dep θ dx) (m + k₀) δ)
        - ω (.devBiasCells dx ph (m + k₀))
          (regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
            (devBiasRate dep θ dx) (m + k₀) δ) := fun ph => by
    funext m v
    change ω (.devBiasCells dx ph (m + hostSwIdx θ (fun _ => -δ) h))
        (v + regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (devBiasRate dep θ dx) (m + hostSwIdx θ (fun _ => -δ) h) (-(-δ)))
      - ω (.devBiasCells dx ph (m + hostSwIdx θ (fun _ => -δ) h))
        (regimeCumIntensity (θ (.swHostCells h)) (PathSample.hostSwRate θ h)
          (devBiasRate dep θ dx) (m + hostSwIdx θ (fun _ => -δ) h) (-(-δ))) = _
    rw [hswIdx, neg_neg]
  have hsw_sh : θ' (.swHostCells h)
      = fun v => θ (.swHostCells h) (v + -(PathSample.hostSwRate θ h * (-δ)))
        - θ (.swHostCells h) (-(PathSample.hostSwRate θ h * (-δ))) := rfl
  change switchedCoxRaw (θ' (.swHostCells h)) (PathSample.hostSwRate θ h)
    (devBiasRate dep θ' dx) (devBiasRate dep θ' dx)
    (PathSample.devBiasMean θ' dx) (PathSample.devBiasMean θ' dx)
    (fun m => ω' (.devBiasCells dx 0 m)) (fun m => ω' (.devBiasCells dx 1 m)) t = _
  rw [hsw_sh, hr_eq, hm_eq, hp 0, hp 1]
  unfold devBiasRaw; rw [show PathSample.devHost dep dx = h from rfl]
  simp only [mul_neg, neg_neg, sub_neg_eq_add] at hshift ⊢
  exact hshift

private theorem prob_devBiasRaw_wbE_pos_le [DecidableEq H] (dep : Deployment H R)
    (dx : Option (Fin R)) (t : Time) :
    unifiedMeasure {p : UnifiedSpace H R |
        ∃ M₀ : ℕ, 0 < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ t}
      ≤ ENNReal.ofReal (zToR 1400) := by
  have hm_wbM : ∀ (M₀ : ℕ) (u : Time),
      Measurable fun q : PathSpace H R => wbE (devBiasRawM q dep dx) M₀ u := fun M₀ u =>
    Measurable.iSup fun r => by
      split_ifs
      · exact ENNReal.measurable_ofReal.comp
          (((measurable_devBiasRawM dep dx u).sub
              (measurable_devBiasRawM dep dx (u - (r : ℝ)))).sub measurable_const)
      · exact measurable_const
  have hm_ext : Measurable (extractPaths (H := H) (R := R)) := measurable_extract
  have hwb_extract : ∀ (M₀ : ℕ) (u : Time) (p : UnifiedSpace H R),
      wbE (devBiasRawM (extractPaths p) dep dx) M₀ u
        = wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ u := fun M₀ u p => by
    unfold wbE; exact iSup_congr fun q => by split_ifs <;> simp [devBiasRawM_extract]
  have hwb_shift : ∀ (M₀ : ℕ) (δ : ℝ),
      ∫⁻ p : UnifiedSpace H R,
          wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ δ ∂unifiedMeasure
        = ∫⁻ p : UnifiedSpace H R,
          wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0 ∂unifiedMeasure := by
    intro M₀ δ
    have hpt1 : ∀ᵐ p : UnifiedSpace H R ∂unifiedMeasure,
        wbE (devBiasRawM (shiftPathsM dep (fun _ => -δ) (extractPaths p)) dep dx) M₀ 0
          = wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ δ := by
      filter_upwards [devBiasRawM_shift_extract dep dx δ] with p hsh
      unfold wbE; refine iSup_congr fun q => ?_; split_ifs
      · rw [hsh 0, hsh (0 - (q : ℝ))]; congr 1; ring_nf
      · rfl
    rw [← lintegral_congr_ae hpt1]
    simp_rw [← hwb_extract M₀ 0]
    have hmp := mp_shiftPathsM dep (fun _ => -δ)
    have h1 := lintegral_map (μ := unifiedMeasure) (hm_wbM M₀ 0) (hmp.measurable.comp hm_ext)
    have h2 := lintegral_map (μ := unifiedMeasure) (hm_wbM M₀ 0) hm_ext
    have hmap_eq : unifiedMeasure.map (shiftPathsM dep (fun _ => -δ) ∘ extractPaths)
        = pathMeasure := by
      rw [← Measure.map_map hmp.measurable hm_ext, map_extractPaths_eq, hmp.map_eq]
    rw [hmap_eq] at h1; rw [map_extractPaths_eq] at h2
    exact h1.symm.trans h2
  have h0 : unifiedMeasure {p : UnifiedSpace H R |
        ∃ M₀ : ℕ, 0 < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0}
      ≤ ENNReal.ofReal (zToR 1400) := by
    have hM : ∀ M₀ : ℕ, unifiedMeasure {p : UnifiedSpace H R |
        0 < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0}
        ≤ ENNReal.ofReal (zToR 1400) := fun M₀ => by
      have hfin : ∫⁻ p : UnifiedSpace H R,
          wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0 ∂unifiedMeasure < ⊤ := by
        have hle := lintegral_mono (μ := unifiedMeasure) fun p : UnifiedSpace H R =>
          db_wbE_le_sub (devBiasRaw_monotone p dep dx) M₀ 0
        have hsub := lintegral_devBiasRaw_sub_le dep dx (s := 0 - (M₀ : ℝ)) (t := 0)
          (by linarith [Nat.cast_nonneg (α := ℝ) M₀])
        exact lt_of_le_of_lt (hle.trans hsub) ENNReal.ofReal_lt_top
      have hn : ∀ n : ℕ, ∫⁻ p : UnifiedSpace H R,
            min (((n + 1 : ℕ) : ℝ≥0∞)
              * wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0) 1 ∂unifiedMeasure
          ≤ ENNReal.ofReal (zToR 1400) := fun n => by
        set δq : ℚ := (1 : ℚ) / ((n + 1 : ℕ) : ℚ)
        set δ : ℝ := (δq : ℝ)
        have hδ_pos : 0 < δ := by dsimp only [δ, δq]; positivity
        have hm0 : Measurable fun p : UnifiedSpace H R =>
            wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0 := by
          have : (fun p : UnifiedSpace H R =>
                wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0)
              = (fun q => wbE (devBiasRawM q dep dx) M₀ 0) ∘ extractPaths :=
            funext fun p => (hwb_extract M₀ 0 p).symm
          rw [this]; exact (hm_wbM M₀ 0).comp hm_ext
        have hmd : Measurable fun p : UnifiedSpace H R =>
            wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ δ := by
          have : (fun p : UnifiedSpace H R =>
                wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ δ)
              = (fun q => wbE (devBiasRawM q dep dx) M₀ δ) ∘ extractPaths :=
            funext fun p => (hwb_extract M₀ δ p).symm
          rw [this]; exact (hm_wbM M₀ δ).comp hm_ext
        have hinc_le := lintegral_devBiasRaw_sub_le dep dx (s := 0) (t := δ) hδ_pos.le
        rw [sub_zero] at hinc_le
        have hint_le : ∫⁻ p : UnifiedSpace H R,
            min (wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0)
                (ENNReal.ofReal δ) ∂unifiedMeasure
              + ∫⁻ p : UnifiedSpace H R,
                wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ δ ∂unifiedMeasure
            ≤ ∫⁻ p : UnifiedSpace H R,
              wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0 ∂unifiedMeasure
              + ENNReal.ofReal (δ * zToR 1400) := by
          rw [← lintegral_add_right _ hmd]
          calc ∫⁻ p, (min (wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0)
                (ENNReal.ofReal δ)
                + wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ δ)
                ∂unifiedMeasure
              ≤ ∫⁻ p, (wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0
                  + ENNReal.ofReal (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx δ
                    - devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx 0)) ∂unifiedMeasure :=
                lintegral_mono fun p => db_wbE_one_step (devBiasRaw_monotone p dep dx) M₀ n
            _ = _ + _ := lintegral_add_left hm0 _
            _ ≤ _ := add_le_add le_rfl hinc_le
        rw [hwb_shift M₀ δ, add_comm (∫⁻ p, wbE _ M₀ 0 ∂unifiedMeasure)] at hint_le
        have hcancel := ENNReal.le_of_add_le_add_right hfin.ne hint_le
        have hmul := mul_le_mul_of_nonneg_left hcancel
          (zero_le : (0 : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞))
        rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (n + 1))] at hmul
        have hpt_eq : ∀ p : UnifiedSpace H R,
            ((n + 1 : ℕ) : ℝ≥0∞)
              * min (wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0)
                (ENNReal.ofReal δ)
            = min (((n + 1 : ℕ) : ℝ≥0∞)
              * wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0) 1 := fun p => by
          have hmul_min : ∀ a b c : ℝ≥0∞, a * min b c = min (a * b) (a * c) := fun a b c => by
            rcases le_total b c with hbc | hbc
            · rw [min_eq_left hbc, min_eq_left (mul_le_mul_of_nonneg_left hbc zero_le)]
            · rw [min_eq_right hbc, min_eq_right (mul_le_mul_of_nonneg_left hbc zero_le)]
          rw [hmul_min]; congr 1
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          have : ((n + 1 : ℕ) : ℝ) * δ = 1 := by dsimp only [δ, δq]; push_cast; field_simp
          rw [this, ENNReal.ofReal_one]
        simp_rw [hpt_eq] at hmul
        refine hmul.trans ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        have : ((n + 1 : ℕ) : ℝ) * (δ * zToR 1400) = zToR 1400 := by
          dsimp only [δ, δq]; push_cast; field_simp
        rw [this]
      have hm_n : ∀ n : ℕ, Measurable fun p : UnifiedSpace H R =>
          min (((n + 1 : ℕ) : ℝ≥0∞)
            * wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0) 1 := fun n => by
        have hm0 : Measurable fun p : UnifiedSpace H R =>
            wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0 := by
          have : (fun p : UnifiedSpace H R =>
                wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0)
              = (fun q => wbE (devBiasRawM q dep dx) M₀ 0) ∘ extractPaths :=
            funext fun p => (hwb_extract M₀ 0 p).symm
          rw [this]; exact (hm_wbM M₀ 0).comp hm_ext
        exact (measurable_const.mul hm0).min measurable_const
      have hmono : Monotone fun n (p : UnifiedSpace H R) =>
          min (((n + 1 : ℕ) : ℝ≥0∞)
            * wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0) 1 :=
        fun a b hab p => min_le_min_right 1
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hab 1) zero_le)
      have hsup_eq : (fun p : UnifiedSpace H R => ⨆ n : ℕ,
            min (((n + 1 : ℕ) : ℝ≥0∞)
              * wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0) 1)
          = {p : UnifiedSpace H R | 0
              < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0}.indicator 1 := by
        funext p
        set v := wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0
        by_cases hv : 0 < v
        · rw [Set.indicator_of_mem hv, Pi.one_apply]
          refine le_antisymm (iSup_le fun n => min_le_right _ _) ?_
          rcases eq_or_ne v ⊤ with htop | htop
          · exact le_iSup_of_le 0 (by simp [htop])
          · have hv_pos : 0 < v.toReal := ENNReal.toReal_pos hv.ne' htop
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / v.toReal)
            refine le_iSup_of_le N (le_min ?_ le_rfl)
            have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * v.toReal := by
              have hlt : 1 / v.toReal < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
              exact ((div_lt_iff₀ hv_pos).mp hlt).le
            calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
              _ ≤ ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * v.toReal) := ENNReal.ofReal_le_ofReal h1
              _ = ((N + 1 : ℕ) : ℝ≥0∞) * v := by
                  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
                    ENNReal.ofReal_toReal htop]
        · have hv0 : v = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hv)
          rw [Set.indicator_of_notMem hv]; simp [hv0]
      have hms : MeasurableSet {p : UnifiedSpace H R |
          0 < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0} := by
        have : {p : UnifiedSpace H R |
              0 < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0}
            = {p | 0 < wbE (devBiasRawM (extractPaths p) dep dx) M₀ 0} := by
          ext p; simp [hwb_extract]
        rw [this]; exact measurableSet_lt measurable_const ((hm_wbM M₀ 0).comp hm_ext)
      calc unifiedMeasure {p | 0
            < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0}
          = ∫⁻ p, {p | 0
              < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0}.indicator 1 p
                ∂unifiedMeasure := (lintegral_indicator_one hms).symm
        _ = ∫⁻ p, ⨆ n : ℕ, min (((n + 1 : ℕ) : ℝ≥0∞)
              * wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0) 1
                ∂unifiedMeasure := by rw [hsup_eq]
        _ = ⨆ n : ℕ, ∫⁻ p, min (((n + 1 : ℕ) : ℝ≥0∞)
              * wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0) 1
                ∂unifiedMeasure := lintegral_iSup hm_n hmono
        _ ≤ ENNReal.ofReal (zToR 1400) := iSup_le hn
    have hunion : {p : UnifiedSpace H R |
          ∃ M₀ : ℕ, 0 < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0}
        = ⋃ M₀ : ℕ, {p | 0 < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0} := by
      ext p; simp
    have hmonoM : Monotone fun M₀ : ℕ =>
        {p : UnifiedSpace H R | 0
          < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0} :=
      fun a b hab p hp => by
        change 0 < wbE _ b 0; change 0 < wbE _ a 0 at hp
        refine lt_of_lt_of_le hp (iSup_mono fun q => ?_)
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨h1.1, h1.2.trans (by exact_mod_cast hab)⟩ h2
        · exact zero_le
        · exact le_rfl
    rw [hunion, hmonoM.measure_iUnion]; exact iSup_le hM
  have hM_set : MeasurableSet {q : PathSpace H R | ∃ M₀ : ℕ, 0
      < wbE (devBiasRawM q dep dx) M₀ 0} := by
    rw [show {q : PathSpace H R | ∃ M₀ : ℕ, 0 < wbE (devBiasRawM q dep dx) M₀ 0}
      = ⋃ M₀ : ℕ, {q | 0 < wbE (devBiasRawM q dep dx) M₀ 0} by ext; simp]
    exact MeasurableSet.iUnion fun M₀ => measurableSet_lt measurable_const (hm_wbM M₀ 0)
  have hmp := mp_shiftPathsM dep (fun _ => -t)
  have hmap_sh : unifiedMeasure.map (shiftPathsM dep (fun _ => -t) ∘ extractPaths)
      = pathMeasure := by
    rw [← Measure.map_map hmp.measurable hm_ext, map_extractPaths_eq, hmp.map_eq]
  have hae_t : ({p : UnifiedSpace H R |
        ∃ M₀ : ℕ, 0 < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ t} : Set _)
      =ᵐ[unifiedMeasure] ((shiftPathsM dep (fun _ => -t) ∘ extractPaths) ⁻¹'
        {q : PathSpace H R | ∃ M₀ : ℕ, 0 < wbE (devBiasRawM q dep dx) M₀ 0}) := by
    filter_upwards [devBiasRawM_shift_extract dep dx t] with p hsh
    change (∃ M₀, 0 < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ t) ↔
      (∃ M₀, 0 < wbE (devBiasRawM (shiftPathsM dep (fun _ => -t) (extractPaths p)) dep dx) M₀ 0)
    refine exists_congr fun M₀ => ?_
    have heq : wbE (devBiasRawM (shiftPathsM dep (fun _ => -t) (extractPaths p)) dep dx) M₀ 0
        = wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ t := by
      unfold wbE; refine iSup_congr fun q => ?_; split_ifs
      · rw [hsh 0, hsh (0 - (q : ℝ))]; congr 1; ring_nf
      · rfl
    rw [heq]
  have heq0 : {p : UnifiedSpace H R |
        ∃ M₀ : ℕ, 0 < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ 0}
      = extractPaths ⁻¹' {q : PathSpace H R | ∃ M₀ : ℕ, 0 < wbE (devBiasRawM q dep dx) M₀ 0} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; exact exists_congr fun M₀ => by
      rw [hwb_extract]
  rw [measure_congr hae_t]
  have hpre1 := Measure.map_apply (μ := unifiedMeasure) (hmp.measurable.comp hm_ext) hM_set
  have hpre2 := Measure.map_apply (μ := unifiedMeasure) hm_ext hM_set
  rw [hmap_sh] at hpre1; rw [map_extractPaths_eq] at hpre2
  rw [hpre1.symm.trans hpre2, ← heq0]; exact h0

private theorem isClockStart_indep_devBiasRaw [DecidableEq H] (dep : Deployment H R)
    (x₁ x₂ : HyperSub H R isClockStartH true × DynSub H R isClockStartD true)
    (y : HyperSub H R isClockStartH false × DynSub H R isClockStartD false)
    (dx : Option (Fin R)) (u : Time) :
    let p₁ := mergeUnified isClockStartH isClockStartD (x₁, y)
    let p₂ := mergeUnified isClockStartH isClockStartD (x₂, y)
    devBiasRawM (extractPaths p₁) dep dx u = devBiasRawM (extractPaths p₂) dep dx u := by
  intro p₁ p₂
  rw [devBiasRawM_extract, devBiasRawM_extract]
  set h := PathSample.devHost dep dx
  have hH : ∀ c : HyperCoord H R, isClockStartH c = false → p₁.1 c = p₂.1 c := fun c hc => by
    simp [p₁, p₂, mergeUnified, mergePi, hc]
  have hD : ∀ c : DynCoord H R, isClockStartD c = false → p₁.2 c = p₂.2 c := fun c hc => by
    simp [p₁, p₂, mergeUnified, mergePi, hc]
  unfold devBiasRaw devBiasRate PathSample.devBiasLoad PathSample.devBiasMean PathSample.hostSwRate
    PathSample.xiOs
  dsimp only; rw [show PathSample.devHost dep dx = h from rfl]
  have hsw : extractHyper p₁.1 (.swHostCells h) = extractHyper p₂.1 (.swHostCells h) := by
    simp only [extractHyper, extractHyperCoord]; rw [hH (.swHostCells h) rfl]
  have hsr : extractHyper p₁.1 (.swHostRateG h) = extractHyper p₂.1 (.swHostRateG h) := by
    simp only [extractHyper, extractHyperCoord, id_eq]; exact hH _ rfl
  have hxi : extractHyper p₁.1 (.xiHostOs h) = extractHyper p₂.1 (.xiHostOs h) := by
    simp only [extractHyper, extractHyperCoord, id_eq]; exact hH _ rfl
  have hbp : ∀ i m, extractHyper p₁.1 (.devBiasParam dx i m)
      = extractHyper p₂.1 (.devBiasParam dx i m) := fun i m => by
    simp only [extractHyper, extractHyperCoord, id_eq]; exact hH _ rfl
  have hbc : ∀ ph m, extractDyn p₁.2 (.devBiasCells dx ph m)
      = extractDyn p₂.2 (.devBiasCells dx ph m) := fun ph m => by
    simp only [extractDyn, extractDynCoord]; rw [hD (.devBiasCells dx ph m) rfl]
  simp only [hsw, hsr, hxi, hbp, hbc]

private theorem prob_devBias_slice_le [DecidableEq H] (dep : Deployment H R) (dx : Option (Fin R))
    (T0 T1 : UnifiedSpace H R → Time) (hT0 : Measurable T0) (hT1 : Measurable T1)
    (hT0_cs : ∀ x y₁ y₂, T0 (mergeUnified isClockStartH isClockStartD (x, y₁))
      = T0 (mergeUnified isClockStartH isClockStartD (x, y₂)))
    (hT1_cs : ∀ x y₁ y₂, T1 (mergeUnified isClockStartH isClockStartD (x, y₁))
      = T1 (mergeUnified isClockStartH isClockStartD (x, y₂)))
    (hspan : ∀ p, T0 p ≤ T1 p ∧ T1 p - T0 p ≤ 5463 / 10000) :
    unifiedMeasure {p : UnifiedSpace H R |
        (∃ M₀ : ℕ, 0 < wbE (fun u =>
          GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) u) M₀ (T0 p))
        ∨ 0 < GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) (T1 p)
          - GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) (T0 p)}
      ≤ ENNReal.ofReal (zToR 2000) := by
  have hm_raw : @Measurable (UnifiedSpace H R) (Time → ℝ) _ MeasurableSpace.pi
      (fun p => devBiasRawM (extractPaths p) dep dx) :=
    measurable_pi_iff.mpr fun u => (measurable_devBiasRawM dep dx u).comp measurable_extract
  have hm_ev : ∀ {S0 S1 : UnifiedSpace H R → Time}, Measurable S0 → Measurable S1 →
      MeasurableSet {p : UnifiedSpace H R |
        (∃ M₀ : ℕ, 0 < wbE (fun u =>
          GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) u) M₀ (S0 p))
        ∨ 0 < GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) (S1 p)
          - GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) (S0 p)} :=
      fun {S0 S1} hS0 hS1 => by
    have h1 : MeasurableSet {p : UnifiedSpace H R | ∃ M₀ : ℕ, 0 < wbE (fun u =>
        GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) u) M₀ (S0 p)} := by
      rw [show {p : UnifiedSpace H R | ∃ M₀ : ℕ, 0 < wbE (fun u =>
            GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) u) M₀ (S0 p)}
          = ⋃ M₀ : ℕ, {p | 0 < wbE (fun u =>
            GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) u) M₀ (S0 p)}
        by ext p; simp]
      refine MeasurableSet.iUnion fun M₀ => measurableSet_lt measurable_const ?_
      unfold wbE; refine Measurable.iSup fun q : ℚ => ?_
      by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (M₀ : ℝ)
      · simp only [hq, and_self, ↓reduceIte]
        exact ENNReal.measurable_ofReal.comp
          (((lp_measurable_valueAfter_of hm_raw hS0).sub
            (lp_measurable_valueAfter_of hm_raw (hS0.sub measurable_const))).sub measurable_const)
      · simp only [hq, ↓reduceIte]; exact measurable_const
    exact h1.union (measurableSet_lt measurable_const
      ((lp_measurable_valueAfter_of hm_raw hS1).sub (lp_measurable_valueAfter_of hm_raw hS0)))
  refine measure_of_isClockStart_slice (hm_ev hT0 hT1)
    (fun p => (T0 p, T1 p))
    (fun x y₁ y₂ => Prod.ext (hT0_cs x y₁ y₂) (hT1_cs x y₁ y₂))
    (fun q => q.1 ≤ q.2 ∧ q.2 - q.1 ≤ 5463 / 10000)
    (fun q => {p | (∃ M₀ : ℕ, 0 < wbE (fun u =>
          GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) u) M₀ q.1)
        ∨ 0 < GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) q.2
          - GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) q.1})
    (fun _ _ => hm_ev measurable_const measurable_const)
    (fun q _ x₁ x₂ y => by
      simp only [Set.mem_ofPred_eq]
      have hfn : devBiasRawM (extractPaths (mergeUnified isClockStartH isClockStartD (x₁, y)))
            dep dx
          = devBiasRawM (extractPaths (mergeUnified isClockStartH isClockStartD (x₂, y))) dep dx :=
        funext fun u => isClockStart_indep_devBiasRaw dep x₁ x₂ y dx u
      rw [hfn])
    (fun p hp => ⟨hspan p, hp⟩)
    (fun q hq => by
      have hfn : ∀ p u, GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) u
          = devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx u := fun p u => by
        rw [show devBiasRawM (extractPaths p) dep dx
            = devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx from
            funext fun v => devBiasRawM_extract p dep dx v,
          GenerativeWorld.valueAfter_eq (devBiasRaw_rightContinuous p dep dx u)]
      have heq : {p : UnifiedSpace H R |
            (∃ M₀ : ℕ, 0 < wbE (fun u =>
              GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) u) M₀ q.1)
            ∨ 0 < GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) q.2
              - GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) q.1}
          = {p | ∃ M₀ : ℕ, 0 < wbE (devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx) M₀ q.1}
            ∪ {p | 0 < devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx q.2
              - devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx q.1} := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, hfn]
      rw [heq]
      refine ((measure_union_le _ _).trans
        (add_le_add (prob_devBiasRaw_wbE_pos_le dep dx q.1)
          (prob_devBiasRaw_sub_pos_le dep dx hq.1 hq.2))).trans_eq ?_
      rw [← ENNReal.ofReal_add (by unfold zToR zScale; norm_num) (by unfold zToR zScale; norm_num)]
      congr 1; unfold zToR zScale; norm_num)

private theorem devBiasEp_backlog_pos_mem_raw (p : UnifiedSpace H R) (dep : Deployment H R)
    (dx : Option (Fin R)) {t0 t t1 : Time} (h0 : t0 ≤ t) (h1 : t ≤ t1)
    (hpos : 0 < GenerativeWorld.backlog (PathSample.devBiasEp (extractHyper p.1)
      (extractDyn p.2) dep dx) t) :
    (∃ M₀ : ℕ, 0 < wbE (fun u =>
      GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) u) M₀ t0)
    ∨ 0 < GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) t1
      - GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) t0 := by
  have hfn_pt : ∀ u, GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep dx) u
      = devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx u := fun u => by
    rw [show devBiasRawM (extractPaths p) dep dx
        = devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx from
        funext fun v => devBiasRawM_extract p dep dx v,
      GenerativeWorld.valueAfter_eq (devBiasRaw_rightContinuous p dep dx u)]
  simp_rw [hfn_pt]
  set X := PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep dx
  have hXm : Monotone X := by unfold X PathSample.devBiasEp; exact switchedCox_monotone ..
  have hXt : GenerativeWorld.Tame X := by unfold X PathSample.devBiasEp; exact switchedCox_tame ..
  have hraw_eq : X = devBiasRaw (extractHyper p.1) (extractDyn p.2) dep dx := by
    classical
    unfold X PathSample.devBiasEp devBiasRaw switchedCox; dsimp only
    split_ifs with htm
    · rfl
    · exfalso
      have h0b : GenerativeWorld.backlog (fun _ : Time => (0 : ℝ)) t = 0 := by
        apply le_antisymm
        · exact (GenerativeWorld.isBacklog_backlog ⟨0, fun _ => by simp⟩ monotone_const t).2
            fun _ ⟨u, hut, huEq⟩ => by rw [huEq]; linarith
        · exact StreamingWorld.backlog_nonneg (fun _ : Time => (0 : ℝ)) t
      have hX0 : X = fun _ => 0 := by
        unfold X PathSample.devBiasEp switchedCox; dsimp only; exact ite_eq_right htm
      rw [hX0, h0b] at hpos; exact lt_irrefl 0 hpos
  by_contra hnot; push Not at hnot
  obtain ⟨hwb0, hinc0⟩ := hnot
  have hbl0 : GenerativeWorld.backlog X t0 ≤ 0 := by
    by_contra hgt; push Not at hgt
    obtain ⟨M₀, hM₀⟩ := (wbE_pos_iff_backlog_pos hXm hXt t0).mp hgt
    rw [hraw_eq] at hM₀; exact not_lt_of_ge (hwb0 M₀) hM₀
  have hXt_le : X t ≤ X t0 := by
    have hle1 : X t ≤ X t1 := hXm h1
    rw [hraw_eq] at hle1 ⊢; linarith
  have hle0 : GenerativeWorld.backlog X t ≤ 0 :=
    (GenerativeWorld.isBacklog_backlog hXt hXm t).2 fun _ ⟨u, hut, huEq⟩ => by
      rw [huEq]; rcases le_total u t0 with hu0 | h0u
      · have := (GenerativeWorld.isBacklog_backlog hXt hXm t0).1 ⟨u, hu0, rfl⟩
        linarith
      · have := hXm h0u; linarith
  exact not_lt_of_ge hle0 hpos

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
  set E1 : Set (UnifiedSpace H R) :=
    {p | ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (Ts0 p))
          (PathSample.hostRegime (extractHyper p.1) dep.sender (Ts1 p)),
          231 / 100 < (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
            + (2 / 5) * (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6 k)}
  set E2 : Set (UnifiedSpace H R) :=
    {p | ∃ k ∈ Finset.Icc (PathSample.hostRegime (extractHyper p.1) dep.sender (Tc0 p))
          (PathSample.hostRegime (extractHyper p.1) dep.sender (Tc1 p)),
          231 / 100 < (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
            + (2 / 5) * (extractHyper p.1) (.devRegimeParam none 6 k)}
  set E3 : Set (UnifiedSpace H R) :=
    {p | (∃ M₀ : ℕ, 0 < wbE (fun u => GenerativeWorld.valueAfter
          (devBiasRawM (extractPaths p) dep (some (dep.device r))) u) M₀ (Ts0 p))
        ∨ 0 < GenerativeWorld.valueAfter
            (devBiasRawM (extractPaths p) dep (some (dep.device r))) (Ts1 p)
          - GenerativeWorld.valueAfter
            (devBiasRawM (extractPaths p) dep (some (dep.device r))) (Ts0 p)}
  set E4 : Set (UnifiedSpace H R) :=
    {p | (∃ M₀ : ℕ, 0 < wbE (fun u => GenerativeWorld.valueAfter
          (devBiasRawM (extractPaths p) dep none) u) M₀ (Tc0 p))
        ∨ 0 < GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep none) (Tc1 p)
          - GenerativeWorld.valueAfter (devBiasRawM (extractPaths p) dep none) (Tc0 p)}
  have hsub : {p : UnifiedSpace H R | ¬ PbOk dep r p m} ⊆ (E1 ∪ E2) ∪ (E3 ∪ E4) := fun p hp => by
    unfold PbOk at hp; dsimp only at hp; push Not at hp
    have hreg_mono : ∀ {a b : Time}, a ≤ b → PathSample.hostRegime (extractHyper p.1) dep.sender a
        ≤ PathSample.hostRegime (extractHyper p.1) dep.sender b := fun hab =>
      Int.floor_mono ((extractRegular p.1 p.2).swHost_mono dep.sender
        (mul_le_mul_of_nonneg_left hab (PathSample.logNorm_pos _ _ _).le))
    by_cases h1 : ∀ j ∈ Finset.Icc (20 * m - 130) (20 * m + 19),
        (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
          + (2 / 5) * (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6
              (PathSample.hostRegime (extractHyper p.1) dep.sender
                (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * Bs)))) ≤ 231 / 100
        ∧ GenerativeWorld.backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep
            (some (dep.device r)))
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * Bs)) = 0
    · obtain ⟨j, hj, hbad⟩ := hp h1
      have hjm := Finset.mem_Icc.mp hj
      have ht_lo := (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep).monotone (Nat.mul_le_mul_right Bc hjm.1)
      have ht_hi := (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep).monotone (Nat.mul_le_mul_right Bc hjm.2)
      by_cases h2 : (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
          + (2 / 5) * (extractHyper p.1) (.devRegimeParam none 6
              (PathSample.hostRegime (extractHyper p.1) dep.sender
                (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (j * Bc))))
          ≤ 231 / 100
      · have hne0 := hbad h2
        have hpos : 0 < GenerativeWorld.backlog (PathSample.devBiasEp (extractHyper p.1)
            (extractDyn p.2) dep none)
            (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (j * Bc)) :=
          lt_of_le_of_ne (StreamingWorld.backlog_nonneg _ _) (Ne.symm hne0)
        exact Or.inr (Or.inr (devBiasEp_backlog_pos_mem_raw p dep none ht_lo ht_hi hpos))
      · push Not at h2
        exact Or.inl (Or.inr ⟨_, Finset.mem_Icc.mpr ⟨hreg_mono ht_lo, hreg_mono ht_hi⟩, h2⟩)
    · push Not at h1; obtain ⟨j, hj, hbad⟩ := h1
      have hjm := Finset.mem_Icc.mp hj
      have ht_lo := (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep r).monotone (Nat.mul_le_mul_right Bs hjm.1)
      have ht_hi := (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep r).monotone (Nat.mul_le_mul_right Bs hjm.2)
      by_cases h2 : (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
          + (2 / 5) * (extractHyper p.1) (.devRegimeParam (some (dep.device r)) 6
              (PathSample.hostRegime (extractHyper p.1) dep.sender
                (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * Bs))))
          ≤ 231 / 100
      · have hne0 := hbad h2
        have hpos : 0 < GenerativeWorld.backlog (PathSample.devBiasEp (extractHyper p.1)
            (extractDyn p.2) dep (some (dep.device r)))
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * Bs)) :=
          lt_of_le_of_ne (StreamingWorld.backlog_nonneg _ _) (Ne.symm hne0)
        exact Or.inr (Or.inl (devBiasEp_backlog_pos_mem_raw p dep (some (dep.device r))
          ht_lo ht_hi hpos))
      · push Not at h2
        exact Or.inl (Or.inl ⟨_, Finset.mem_Icc.mpr ⟨hreg_mono ht_lo, hreg_mono ht_hi⟩, h2⟩)
  have hm_Tc0 : Measurable Tc0 :=
    measurable_nat_comp (fun c => measurable_captureAt dep ((c - 133) * Bc))
      (measurable_capIdx0 dep r (20 * m))
  have hm_Tc1 : Measurable Tc1 :=
    measurable_nat_comp (fun c => measurable_captureAt dep ((c + 23) * Bc))
      (measurable_capIdx0 dep r (20 * m))
  have hTc0_cs : ∀ x y₁ y₂, Tc0 (mergeUnified isClockStartH isClockStartD (x, y₁))
      = Tc0 (mergeUnified isClockStartH isClockStartD (x, y₂)) := fun x y₁ y₂ => by
    dsimp only [Tc0]
    rw [(isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r (20 * m),
      (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _]
  have hTc1_cs : ∀ x y₁ y₂, Tc1 (mergeUnified isClockStartH isClockStartD (x, y₁))
      = Tc1 (mergeUnified isClockStartH isClockStartD (x, y₂)) := fun x y₁ y₂ => by
    dsimp only [Tc1]
    rw [(isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.2.2.1 r (20 * m),
      (isClockStart_eq_clock dep x y₁ y₂).2.2.2.1 _]
  have hP1 :=
    prob_pb_slice_le dep (some (dep.device r)) Ts0 Ts1 (measurable_outAt dep r _)
    (measurable_outAt dep r _)
    (fun x y₁ y₂ => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.1 r _)
    (fun x y₁ y₂ => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.1 r _) hspan_s
  have hP2 := prob_pb_slice_le dep none Tc0 Tc1 hm_Tc0 hm_Tc1 hTc0_cs hTc1_cs hspan_c
  have hP3 := prob_devBias_slice_le dep (some (dep.device r)) Ts0 Ts1
    (measurable_outAt dep r _) (measurable_outAt dep r _)
    (fun x y₁ y₂ => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.1 r _)
    (fun x y₁ y₂ => (isClockStart_eq_clock dep x y₁ y₂).2.2.2.2.1 r _) hspan_s
  have hP4 := prob_devBias_slice_le dep none Tc0 Tc1 hm_Tc0 hm_Tc1 hTc0_cs hTc1_cs hspan_c
  have hgt_nn : 0 ≤ zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100)) :=
    div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
  have hfac_nn : 0 ≤ zToR (zScale + 400000) := by unfold zToR zScale; norm_num
  have h2k_nn : 0 ≤ zToR 2000 := by unfold zToR zScale; norm_num
  refine ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hP1 hP2))
      ((measure_union_le _ _).trans (add_le_add hP3 hP4))))).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hfac_nn hgt_nn) (mul_nonneg hfac_nn hgt_nn),
    ← ENNReal.ofReal_add h2k_nn h2k_nn,
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hfac_nn hgt_nn) (mul_nonneg hfac_nn hgt_nn))
      (add_nonneg h2k_nn h2k_nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  have heq : zToR (zScale + 400000) * zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100))
        + zToR (zScale + 400000) * zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100))
      = zToR (2 * (zScale + 400000))
          * zToR (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100)) := by
    rw [show zToR (2 * (zScale + 400000)) = 2
      * zToR (zScale + 400000) by unfold zToR zScale; norm_num]; ring
  have h4k : zToR 2000 + zToR 2000 = zToR 4000 := by unfold zToR zScale; norm_num
  rw [heq, h4k]; unfold pPbZ
  rw [show zToR (zMulHi (2 * (zScale + 400000)) (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100))
      + 4000)
    = zToR (zMulHi (2 * (zScale + 400000)) (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100)))
      + zToR 4000 by unfold zToR; rw [Int.cast_add, add_div]]
  linarith [zMulHi_ge (2 * (zScale + 400000)) (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100))]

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
  zGtailHi (zDivLo (-zLogHi (20 * L)) (7 * zScale / 20))

def isTgtOutH : HyperCoord H R → Bool
  | .swTargetCells | .swTargetRateG => true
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
      ∧ 20 * (lBaseZ + (zExpHi (c / 2) + 1999) / 2000) ≤ zExpLo (8 * zScale) := by
  decide +kernel

private theorem pLoTgtZ_nonneg (L : ℤ) : 0 ≤ pLoTgtZ L :=
  zGtailHi_nonneg _

private theorem prob_tgt_lo_inner {c : ℤ} (hc : c ∈ (0 :: cutsQZ)) {M : ℝ} (hMc : M ≤ zToR c) :
    (gaussianReal 0 1 {z0 : ℝ |
        4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * z0)
          < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)}).toReal
    ≤ zToR (pLoTgtZ (lBaseZ + (zExpHi (c / 2) + 1999) / 2000)) := by
  obtain ⟨_, hc16, h20L_pos, h20L_hi⟩ := tgtCuts_check c hc
  set L : ℤ := lBaseZ + (zExpHi (c / 2) + 1999) / 2000
  set l20 : ℤ := zLogHi (20 * L)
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
  have hsub : {z0 : ℝ | 4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * z0)
        < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)}
      ⊆ Set.Iio (Real.log (20 * zToR L) / (7 / 20)) := fun z0 hz => by
    rcases hz with h | h
    · exact absurd h hM4
    · have h1 : Real.exp ((7 / 20) * z0) < 20 * zToR L := by linarith only [h, hL_ge]
      have h2 := (Real.lt_log_iff_exp_lt (by linarith only [hL_pos])).mpr h1
      show z0 < Real.log (20 * zToR L) / (7 / 20); linarith only [h2]
  have hcut : zToR (zDivLo (-l20) (7 * zScale / 20)) ≤ -(Real.log (20 * zToR L) / (7 / 20)) := by
    have h1 := zDivLo_le (-l20) (show 0 < 7 * zScale / 20 by unfold zScale; decide)
    rw [zToR_neg, show zToR (7 * zScale / 20) = 7 / 20 by unfold zToR zScale; norm_num] at h1
    rw [show -(Real.log (20 * zToR L) / (7 / 20)) = (-Real.log (20 * zToR L)) / (7 / 20) by ring]
    exact h1.trans (div_le_div_of_nonneg_right (by linarith only [hlog20]) (by norm_num))
  have hm : gaussianReal 0 1 {z0 : ℝ | 4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * z0)
        < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)}
      ≤ ENNReal.ofReal (zToR (pLoTgtZ L)) := by
    calc gaussianReal 0 1 _ ≤ gaussianReal 0 1 (Set.Iio (Real.log (20 * zToR L) / (7 / 20))) :=
          measure_mono hsub
      _ = gaussianReal 0 1 (Set.Ioi (-(Real.log (20 * zToR L) / (7 / 20)))) := by
          conv_lhs => rw [show Real.log (20 * zToR L) / (7 / 20)
            = -(-(Real.log (20 * zToR L) / (7 / 20))) by ring]
          exact gaussianReal_Iio_neg _
      _ ≤ gaussianReal 0 1 (Set.Ioi (zToR (zDivLo (-l20) (7 * zScale / 20)))) :=
          measure_mono (Set.Ioi_subset_Ioi hcut)
      _ ≤ ENNReal.ofReal (zToR (pLoTgtZ L)) := gaussianReal_Ioi_le_zGtailHi _
  have hp_nn : 0 ≤ zToR (pLoTgtZ L) :=
    div_nonneg (by exact_mod_cast pLoTgtZ_nonneg L) zScale_pos_real.le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans (by rw [ENNReal.toReal_ofReal hp_nn])

private theorem prob_tgt_lo_le [DecidableEq H] (dep : Deployment H R) (r : Fin R) (t0 : Time) :
    unifiedMeasure {p : UnifiedSpace H R | let θ := extractHyper p.1
      let m0 := PathSample.targetRegime θ t0
      let M := max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r))))
      4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * θ (.targetRegimeParam 0 m0))
        < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)}
    ≤ ENNReal.ofReal (zToR (zAbelMax2 (fun m => pLoTgtZ (lBaseZ + (zExpHi (m / 2)
        + 1999) / 2000)) cutsQZ zScale)) := by
  let Elo : Set (UnifiedSpace H R) := {p | let θ := extractHyper p.1
    let m0 := PathSample.targetRegime θ t0
    let M := max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r))))
    4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * θ (.targetRegimeParam 0 m0))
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
      (fun u => (GenerativeWorld.measurable_pausedPath u).comp hc)
      (fun _ u => pausedPath_rightContinuous _ u)
      ((lp_measurable_logNorm _ _).comp hr)).comp (measurable_fst.prodMk measurable_const)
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
          ∩ {p | (1 / 20 : ℝ) * Real.exp ((7 / 20) * (p.1 (.targetRegimeParam 0 m) : ℝ))
            < zToR lBaseZ + (1 / 2000) * Real.exp (max ((extractHyper p.1) (.devQuantStepG none))
                ((extractHyper p.1) (.devQuantStepG (some (dep.device r)))) / 2)}) := by
      ext p; simp only [Elo, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr ⟨_, rfl, h⟩
      · rintro (h | ⟨m, rfl, h⟩); exact Or.inl h; exact Or.inr h
    rw [heq]; refine (measurableSet_lt measurable_const hm_M).union (MeasurableSet.iUnion fun m =>
      ((measurableSet_singleton m).preimage hm_reg0).inter (measurableSet_lt ?_ ?_))
    · exact measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul
          ((measurable_pi_apply (HyperCoord.targetRegimeParam 0 m)).comp measurable_fst)))
    · exact measurable_const.add
        (measurable_const.mul (Real.continuous_exp.measurable.comp (hm_M.div_const 2)))
  rw [measure_unified_split P Q hm_Elo]
  have hsl : ∀ u : HyperSub H R P true × DynSub H R Q true,
      unifiedSubMeasure P Q false {y | mergeUnified P Q (u, y) ∈ Elo}
      ≤ ENNReal.ofReal (zToR (zAbelMax2 (fun m => pLoTgtZ (lBaseZ + (zExpHi (m / 2)
          + 1999) / 2000)) cutsQZ zScale)) := fun u => by
    set m0 := regimeIdx (pausedPath (u.1 ⟨.swTargetCells, rfl⟩))
      (PathSample.logNorm (Real.log (1 / 600)) 1 (u.1 ⟨.swTargetRateG, rfl⟩)) t0
    set cC : {c : HyperCoord H R // P c = false} := ⟨.devQuantStepG none, rfl⟩
    set cS : {c : HyperCoord H R // P c = false} := ⟨.devQuantStepG (some (dep.device r)), rfl⟩
    set c0 : {c : HyperCoord H R // P c = false} := ⟨.targetRegimeParam 0 m0, rfl⟩
    have hmem_iff : ∀ y : HyperSub H R P false × DynSub H R Q false,
        mergeUnified P Q (u, y) ∈ Elo ↔
        (4 < max (y.1 cC : ℝ) (y.1 cS : ℝ)
          ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * (y.1 c0 : ℝ))
            < zToR lBaseZ + (1 / 2000) * Real.exp (max (y.1 cC : ℝ) (y.1 cS : ℝ) / 2)) :=
        fun y => by
      have hm_eq : PathSample.targetRegime (extractHyper (mergeUnified P Q (u, y)).1) t0 = m0 := by
        unfold PathSample.targetRegime PathSample.targetSwRate
        simp [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isTgtOutH, m0]
      change (4 < _ ∨ _) ↔ _
      rw [hm_eq]
      simp only [extractHyper, extractHyperCoord, mergeUnified, mergePi, P, isTgtOutH,
        Bool.false_eq_true, ↓reduceDIte, id_eq, cC, cS, c0]
    let μP := fun c : {c // P c = false} => hyperCoordLaw c.1
    have hind_all := iIndepFun_infinitePi (P := μP) (X := fun _ => id) (fun _ => measurable_id)
    have hne_CS : cC ≠ cS := fun he => by have := congrArg Subtype.val he; simp [cC, cS] at this
    have hlawC : HasLaw (fun yH : HyperSub H R P false => (yH cC : ℝ)) (gaussianReal 0 1)
        (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP cC
    have hlawS : HasLaw (fun yH : HyperSub H R P false => (yH cS : ℝ)) (gaussianReal 0 1)
        (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP cS
    have hlaw0 : HasLaw (fun yH : HyperSub H R P false => (yH c0 : ℝ)) (gaussianReal 0 1)
        (hyperSubMeasure P false) := hasLaw_infinitePi_eval μP c0
    have hlawCS : HasLaw (fun yH : HyperSub H R P false => ((yH cC : ℝ), (yH cS : ℝ)))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) (hyperSubMeasure P false) :=
      ⟨hlawC.aemeasurable.prodMk hlawS.aemeasurable, by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hlawC.aemeasurable hlawS.aemeasurable).mp
          (hind_all.indepFun hne_CS), hlawC.map_eq, hlawS.map_eq]⟩
    have hdCS : Disjoint ({cC, cS} : Set {c // P c = false}) {c0} :=
      Set.disjoint_singleton_right.mpr fun ha => by
        rcases ha with h | h <;> (have := congrArg Subtype.val h; simp [cC, cS, c0] at this)
    have hlaw3 : HasLaw (fun yH : HyperSub H R P false =>
          (((yH cC : ℝ), (yH cS : ℝ)), (yH c0 : ℝ)))
        (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussianReal 0 1))
        (hyperSubMeasure P false) :=
      ⟨hlawCS.aemeasurable.prodMk hlaw0.aemeasurable, by
        have hset := iIndepFun.indepFun_set₀ hdCS hind_all fun i =>
          (measurable_pi_apply i).aemeasurable
        have hmC : Measurable fun f : (i : ({cC, cS} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨cC, Or.inl rfl⟩ : ℝ) := measurable_pi_apply _
        have hmS : Measurable fun f : (i : ({cC, cS} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨cS, Or.inr rfl⟩ : ℝ) := measurable_pi_apply _
        have hm0 : Measurable fun f : (i : ({c0} : Set {c // P c = false})) → i.1.1.Val =>
            (f ⟨c0, Set.mem_singleton c0⟩ : ℝ) := measurable_pi_apply _
        have hind : IndepFun (fun yH : HyperSub H R P false => ((yH cC : ℝ), (yH cS : ℝ)))
            (fun yH => (yH c0 : ℝ)) (hyperSubMeasure P false) :=
          hset.comp (hmC.prodMk hmS) hm0
        exact ((indepFun_iff_map_prod_eq_prod_map_map hlawCS.aemeasurable hlaw0.aemeasurable).mp
          hind).trans (by rw [hlawCS.map_eq, hlaw0.map_eq])⟩
    let S3 : Set ((ℝ × ℝ) × ℝ) :=
      {q | 4 < max q.1.1 q.1.2 ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * q.2)
        < zToR lBaseZ + (1 / 2000) * Real.exp (max q.1.1 q.1.2 / 2)}
    have hm_S3 : MeasurableSet S3 :=
      (measurableSet_lt measurable_const
        ((measurable_fst.comp measurable_fst).max (measurable_snd.comp measurable_fst))).union
        (measurableSet_lt (measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_snd)))
          (measurable_const.add (measurable_const.mul (Real.continuous_exp.measurable.comp
            (((measurable_fst.comp measurable_fst).max
              (measurable_snd.comp measurable_fst)).div_const 2)))))
    have hdropD : unifiedSubMeasure P Q false {y | mergeUnified P Q (u, y) ∈ Elo}
        = ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussianReal 0 1) S3 := by
      have hpre : {y : HyperSub H R P false × DynSub H R Q false | mergeUnified P Q (u, y) ∈ Elo}
          = ((fun yH : HyperSub H R P false => (((yH cC : ℝ), (yH cS : ℝ)), (yH c0 : ℝ)))
              ⁻¹' S3) ×ˢ Set.univ := by
        ext ⟨yH, yD⟩
        simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage, Set.mem_univ, and_true,
          hmem_iff, S3]; rfl
      unfold unifiedSubMeasure; rw [hpre, Measure.prod_prod, measure_univ, mul_one,
        ← Measure.map_apply_of_aemeasurable hlaw3.aemeasurable hm_S3, hlaw3.map_eq]
    rw [hdropD, Measure.prod_apply hm_S3]
    let hM : ℝ → ℝ := fun M => (gaussianReal 0 1 {z0 : ℝ |
      4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * z0)
        < zToR lBaseZ + (1 / 2000) * Real.exp (M / 2)}).toReal
    have hM_mono : Monotone hM :=
      fun a b hab => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z hz => by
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
      fun c hc M hMc => prob_tgt_lo_inner hc hMc
    have hpt_M : ∀ q : ℝ × ℝ, gaussianReal 0 1 (Prod.mk q ⁻¹' S3)
        = ENNReal.ofReal (hM (max q.1 q.2)) := fun q =>
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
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
  let Ehi : Set (UnifiedSpace H R) :=
    {p | 5
      < (extractHyper p.1) (.targetRegimeParam 0 (PathSample.targetRegime (extractHyper p.1) t0))}
  let Elo : Set (UnifiedSpace H R) :=
    {p | let θ := extractHyper p.1
      let m0 := PathSample.targetRegime θ t0
      let M := max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r))))
      4 < M ∨ (1 / 20 : ℝ) * Real.exp ((7 / 20) * θ (.targetRegimeParam 0 m0))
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
  have hsub : Ebad ⊆ Elo ∪ (Esw ∪ Ehi) := by
    intro p hp; by_contra hnot
    simp only [Set.mem_union, not_or, Esw, Ehi, Elo, Set.mem_ofPred_eq, not_ne_iff, not_lt] at hnot
    obtain ⟨⟨hM4, hlo⟩, hsw, hhi⟩ := hnot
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
        = (1 / 20 : ℝ) * Real.exp ((7 / 20) * θ (.targetRegimeParam 0 m0)) := by
      unfold PathSample.targetLatencyAt PathSample.logNorm; dsimp only
      rw [hreg_c, Real.exp_add, Real.exp_log (by norm_num)]
    constructor
    · rw [htgt_eq]; linarith
    · rw [htgt_eq]
      have harg_le : (7 / 20) * θ (.targetRegimeParam 0 m0) ≤ 9 / 4 := by linarith [hhi]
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
        mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr harg_le).trans he94)
          (by norm_num : (0 : ℝ) ≤ 1 / 20)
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
          (fun u => (GenerativeWorld.measurable_pausedPath u).comp measurable_snd)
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
        (fun u => (GenerativeWorld.measurable_pausedPath u).comp hc)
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
    (add_le_add le_rfl (measure_union_le _ _)))).trans ?_
  refine (add_le_add hP_lo (add_le_add hP_sw hP_hi)).trans_eq ?_
  have hn1 : 0
    ≤ zToR (zAbelMax2 (fun m => pLoTgtZ (lBaseZ + (zExpHi (m / 2) + 1999) / 2000)) cutsQZ zScale) :=
    div_nonneg (by exact_mod_cast (by decide +kernel :
      (0 : ℤ)
        ≤ zAbelMax2 (fun m => pLoTgtZ (lBaseZ + (zExpHi (m / 2)
        + 1999) / 2000)) cutsQZ zScale)) zScale_pos_real.le
  have hn2 : 0 ≤ zToR (zDivHi (zMulHi (zExpHi (zScale / 2)) lSupZ) (600 * zScale)) :=
    div_nonneg (by exact_mod_cast (by decide +kernel :
      (0 : ℤ) ≤ zDivHi (zMulHi (zExpHi (zScale / 2)) lSupZ) (600 * zScale))) zScale_pos_real.le
  have hn4 : 0 ≤ zToR (zGtailHi (5 * zScale)) :=
    div_nonneg (by exact_mod_cast zGtailHi_nonneg _) zScale_pos_real.le
  rw [← ENNReal.ofReal_add hn2 hn4, ← ENNReal.ofReal_add hn1 (add_nonneg hn2 hn4)]
  congr 1
  have hdef : pTgtZ
    = zAbelMax2 (fun m => pLoTgtZ (lBaseZ + (zExpHi (m / 2) + 1999) / 2000)) cutsQZ zScale
      + zDivHi (zMulHi (zExpHi (zScale / 2)) lSupZ) (600 * zScale)
      + zGtailHi (5 * zScale) := rfl
  rw [hdef, zToR_add, zToR_add]; ring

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
        (fun u => (GenerativeWorld.measurable_pausedPath u).comp hc)
        (fun _ u => pausedPath_rightContinuous _ u)
        ((lp_measurable_logNorm _ _).comp hr)).comp (measurable_fst.prodMk measurable_const)
    have hm_m : ∀ k : ℤ, Measurable fun p : UnifiedSpace H R =>
        PathSample.logNorm (Real.log (1 / 20)) (7 / 20) (p.1 (.targetRegimeParam 0 k) : ℝ) :=
      fun k => (lp_measurable_logNorm _ _).comp ((measurable_pi_apply _).comp measurable_fst)
    have hcomp : (fun p : UnifiedSpace H R => PathSample.targetLatencyAt (extractHyper p.1) t)
        = (fun q : ℤ × UnifiedSpace H R =>
            PathSample.logNorm (Real.log (1 / 20)) (7 / 20) (q.2.1 (.targetRegimeParam 0 q.1) : ℝ))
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
