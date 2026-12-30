-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightOutDevL2
public import Unisono.Solutions.Adaptive.UnifiedTightClockCorrection

/-!
Price the actual sender-clock correction on the endpoints selected by
the controller. The maximum over endpoints is inside the integral.
The charge vanishes on uncovered frames, whose missed audio is separate.
The denominator is elapsed time, with each frame weighted by duration.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory Filter
open scoped ENNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Solutions.Adaptive (asked_step_eq block_le)
open Unisono.Solutions.Adaptive.Unified (longRun_const_mul_le)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (pairRateEnvelope)

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (r : Fin R)

omit [DecidableEq H] [TimingSupport pop] in
/-- The simulator and the pathwise bound cancel the same persistent skew. -/
theorem pairRateEnvelope_real (dep : Deployment H R) (p : UnifiedSpace H R) (h : H) :
    pairRateEnvelope (hostOscillator p dep.sender) (hostOscillator p h)
      = hostPairClockRate dep p h := by
  unfold pairRateEnvelope
  rw [show (sQ 2 1 : ℝ) = 2 by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num,
    maxClockLogRateK_eq]
  rfl

/-- Both endpoints use a fresh estimate when remote. The selected
callback can depend on the entire past, including device errors. -/
theorem endpointClockError_le (hk : TightKnobsValid kn) (p : UnifiedSpace H R)
    (n : ℕ) (a : PlayedEndpoint (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la r n) :
    let t := clockTerms (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r
    endpointClockError dep la c kn r p n a ∈ Set.Icc 0
      (t.network + t.slope - propagationCredit dep p (dep.host r) +
        t.driftArm * hostPairClockRate dep p (dep.host r) +
        t.readFactor * speakerOutDevErrFrame dep la c kn r p n) := by
  intro t
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  obtain ⟨b, m, he, hb, hn, hfresh, _, _, _, _, hfen, _⟩ :=
    unifiedTightSolution_plays_guard dep la c kn (w := w) rfl r a.played
  have hbeq : b = a.b := le_antisymm (block_le hb a.inBlock le_rfl) (block_le a.inBlock hb le_rfl)
  subst hbeq
  have hmeq : m = a.m := asked_step_eq σ w la hn he a.next a.requested
  subst hmeq
  have ht : (w.speaker r).asked a.b < (w.speaker r).out a.k :=
    (σ.toUncoded la).asked_lt_out_of_plays w la a.inBlock (by
      rw [σ.toUncoded_plays_eq]
      exact a.played)
  have h := fencedClockError_le dep la c r hk p a.inBlock a.next ht hfresh (by
    intro hr
    obtain ⟨t₁, t₃, t₄, info, hp, hs, ht₄, ha, _, hf⟩ := hfen hr
    exact ⟨t₁, t₃, t₄, info, hp, hs, ht₄, ha, hf⟩)
  unfold endpointClockError
  dsimp only
  rw [← mul_one_div]
  refine ⟨abs_nonneg _, h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (clockTerms_nonneg dep la c r hk).2.2))⟩
  rw [mul_one_div, stepAskedOrig1_eq_outOriginExact dep la c kn p r a.next]
  exact abs_outOrigin_sub_out_le_speakerOutDevErrFrame dep la c hk p r a.covers a.minimal
    a.pair a.inBlock ht

section FrameMoments

/-- Duration-weighted RMS allowance. Only the first summand in an
addition needs a measurable envelope. -/
def FrameBound (f : UnifiedSpace H R → ℕ → ℝ) (b : ℝ) : Prop :=
  0 ≤ b ∧ longRun (fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedFrames (fun n => ENNReal.ofReal ((f p n) ^ 2)) T ∂unifiedMeasure)
    ≤ ENNReal.ofReal (b ^ 2)

variable {dep} {f g : UnifiedSpace H R → ℕ → ℝ} {x y : ℝ}

theorem FrameBound.add (hf : FrameBound dep f x) (hg : FrameBound dep g y)
    (hm : ∀ n, Measurable fun p => f p n) :
    FrameBound dep (fun p n => f p n + g p n) (x + y) := by
  refine ⟨add_nonneg hf.1 hg.1, ?_⟩
  have h := longRun_accruedFrames_sq_add_le_sqrt_add dep (f := f) (g := g)
    hm (sq_nonneg _) (sq_nonneg _) hf.2 hg.2
  rwa [Real.sqrt_sq hf.1, Real.sqrt_sq hg.1] at h

theorem FrameBound.scale (hf : FrameBound dep f x) (hy : 0 ≤ y) :
    FrameBound dep (fun p n => y * f p n) (y * x) := by
  refine ⟨mul_nonneg hy hf.1, ?_⟩
  rw [mul_pow y x, ENNReal.ofReal_mul (sq_nonneg _)]
  refine le_trans ?_ ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
    (mul_le_mul_of_nonneg_left hf.2 zero_le))
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  unfold World.accruedFrames
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  split
  · dsimp only
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  · exact zero_le

theorem FrameBound.static {z : UnifiedSpace H R → ℝ} (hx : 0 ≤ x)
    (hz : ∫⁻ p, ENNReal.ofReal ((z p)^2) ∂unifiedMeasure ≤ ENNReal.ofReal (x^2)) :
    FrameBound dep (fun p _ => z p) x :=
  ⟨hx, (longRun_accruedFrames_const_le dep
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz)).trans hz⟩

omit [TimingSupport pop] [DecidableEq H] in
private theorem pairRateRms_real :
    (pairRateRms : ℝ) = min tightSkewSlope
      (Real.exp (2 * maxClockLogRate) * pairLogRateRms) := by
  have hf (z : ℤ) (d : ℕ) : (sQ z d : ℝ) = (z : ℝ) / (d : ℝ) := rfl
  unfold pairRateRms
  rw [maxClockLogRateK_eq, show (sQ 2 1 : ℝ) = 2 by norm_num [hf]]
  rfl

omit [DecidableEq H] [TimingSupport pop] in
/-- The same RMS bound applies when a single pair of host oscillators
is charged once for the entire stream. -/
theorem pairRate_sq_lintegral_le (h : H) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal ((hostPairClockRate dep p h)^2) ∂unifiedMeasure)
      ≤ ENNReal.ofReal ((pairRateRms : ℝ)^2) := by
  rw [pairRateRms_real]
  rcases le_total tightSkewSlope (Real.exp (2 * maxClockLogRate) * pairLogRateRms)
    with hs | hs
  · rw [min_eq_left hs]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (tightSkewSlope ^ 2)) fun p =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hostPairClockRate_nonneg dep p h)
        (hostPairClockRate_le_tightSkewSlope dep p h) 2)).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  · rw [min_eq_right hs]
    exact unified_hostPairClockRate_sq_lintegral_le dep h

private theorem pairRate_frames (h : H) :
    FrameBound dep (fun p _ => hostPairClockRate dep p h) pairRateRms := by
  apply FrameBound.static _ (pairRate_sq_lintegral_le (dep := dep) h)
  rw [pairRateRms_real]
  exact le_min tightSkewSlope_pos.le (mul_nonneg (Real.exp_pos _).le pairLogRateRms_nonneg)

omit [TimingSupport pop] [DecidableEq H] in
theorem measurable_pairRate (h : H) :
    Measurable fun p => hostPairClockRate dep p h := by
  unfold hostPairClockRate hostLogRateGap hostOscillator PathSample.hostSkewScale PathSample.hostWanderAmp
    PathSample.logNorm extractHyper extractHyperCoord extractDyn extractDynCoord
  dsimp only
  fun_prop

end FrameMoments

/-- On each frame take the larger of the two endpoint charges. Set
device to zero for the correction alone or one for the sum appearing
in the play-time bound. -/
def playedTimingSq (kn : TightKnobs ℝ) (r : Fin R) (device : ℝ)
    (p : UnifiedSpace H R) (n : ℕ) : ℝ≥0∞ :=
  ⨆ a, ENNReal.ofReal ((endpointClockError dep la c kn r p n a +
    device * endpointTimestampError dep la c kn r p n a) ^ 2)

/-- A common upper bound on both endpoint errors. The fixed charge
may depend on the path, before the choice of covering pair. -/
def timingEnvelope (kn : TightKnobs ℝ) (r : Fin R) (device : ℝ)
    (fixed : UnifiedSpace H R → ℝ) (p : UnifiedSpace H R) (n : ℕ) : ℝ :=
  let t := clockTerms (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r
  fixed p + t.driftArm * hostPairClockRate dep p (dep.host r) +
    (device * capDevErrSup dep kn p n +
      (t.readFactor + device) * speakerOutDevErrFrame dep la c kn r p n)

theorem endpoint_le_timingEnvelope (hk : TightKnobsValid kn) {device : ℝ} (hd : 0 ≤ device)
    (fixed : UnifiedSpace H R → ℝ) (p : UnifiedSpace H R) (n : ℕ)
    (a : PlayedEndpoint (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la r n)
    (hfix : let t := clockTerms (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r
            t.network + t.slope - propagationCredit dep p (dep.host r) ≤ fixed p) :
    endpointClockError dep la c kn r p n a + device * endpointTimestampError dep la c kn r p n a ∈
      Set.Icc 0 (timingEnvelope dep la c kn r device fixed p n) := by
  have h₁ := endpointClockError_le dep la c r hk p n a
  have h₂ := endpointTimestampError_le dep la c r hk p n a
  refine ⟨add_nonneg h₁.1 (mul_nonneg hd h₂.1), ?_⟩
  have ht := h₁.2.trans (add_le_add (add_le_add hfix le_rfl) le_rfl)
  exact (add_le_add ht (mul_le_mul_of_nonneg_left h₂.2 hd)).trans_eq (by unfold timingEnvelope; ring)

/-- Keep the selected device error available for a joint charge
across speakers, even if their endpoint choices are dependent. -/
theorem timingEnvelope_frameBound (hk : TightKnobsValid kn) {device : ℝ} (hd : 0 ≤ device)
    {fixed : UnifiedSpace H R → ℝ} {rms : ℝ} (hm : Measurable fixed)
    (hf : FrameBound dep (fun p _ => fixed p) rms) :
    FrameBound dep (timingEnvelope dep la c kn r device fixed)
      (timingFrameRms (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
        r device rms) := by
  let t := clockTerms (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r
  obtain ⟨_, harm, hread⟩ := clockTerms_nonneg dep la c r hk
  have drift := (pairRate_frames (dep := dep) (dep.host r)).scale harm
  have clock := hf.add drift (fun _ => hm)
  have cap : FrameBound dep (capDevErrSup dep kn) (Real.sqrt (fpCapDevL2Sq dep kn)) := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (fpCapDevL2Sq_nonneg dep kn)]
    exact unified_capDevErrSup_longRun_sq_le dep hk
  have play : FrameBound dep (speakerOutDevErrFrame dep la c kn r)
      (Real.sqrt (fpOutDevL2Sq dep kn r)) := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (fpOutDevL2Sq_nonneg dep hk r)]
    exact unifiedTightSolution_outDev_longRun_sq_le dep la c hk r
  have reads := (cap.scale hd).add (play.scale (add_nonneg hread hd))
    (fun n => measurable_const.mul (measurable_capDevErrSup dep kn n))
  have total := clock.add reads (fun _ => hm.add
    (measurable_const.mul (measurable_pairRate (dep := dep) (dep.host r))))
  unfold timingFrameRms
  rw [captureFrameSq_real, playbackFrameSq_real]
  exact total

/-- The unconditional estimate using the full admission limit. -/
theorem timingEnvelope_longRun_sq_le (hk : TightKnobsValid kn) {device : ℝ} (hd : 0 ≤ device) :
    let t := clockTerms (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r
    longRun (fun T => ∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedFrames
      (fun n => ENNReal.ofReal (timingEnvelope dep la c kn r device
        (fun _ => t.network + t.slope) p n ^ 2)) T ∂unifiedMeasure) ≤
    ENNReal.ofReal (timingFrameSq (AlgConfig.ofDeployment dep)
      (tightParamsOfDeployment dep la c kn) r device) := by
  intro t
  have h : FrameBound dep (fun _ _ => t.network + t.slope) (t.network + t.slope) :=
    FrameBound.static (clockTerms_nonneg dep la c r hk).1 (by rw [lintegral_const, measure_univ, mul_one])
  have hb := timingEnvelope_frameBound dep la c r hk hd (fixed := fun _ => t.network + t.slope)
    measurable_const h
  have hs := hb.2
  rw [pow_two (timingFrameRms _ _ _ _ _)] at hs
  exact hs

/-- Full-prior long-run allowance on the actual trace for any nonnegative
weight on the device errors. Capture, playback, clock rates and all
selection decisions may be dependent. -/
theorem unifiedTightSolution_timing_longRun_sq_le (hk : TightKnobsValid kn)
    {device : ℝ} (hd : 0 ≤ device) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames (playedTimingSq dep la c kn r device p) T ∂unifiedMeasure)
    ≤ ENNReal.ofReal (timingFrameSq (AlgConfig.ofDeployment dep)
        (tightParamsOfDeployment dep la c kn) r device) := by
  refine le_trans ?_ (timingEnvelope_longRun_sq_le dep la c r hk hd)
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun p => (unifiedWorld dep p).accruedFrames_mono (fun n => ?_) T
  refine iSup_le fun a => ENNReal.ofReal_le_ofReal ?_
  let t := clockTerms (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r
  have h := endpoint_le_timingEnvelope dep la c r hk hd (fun _ => t.network + t.slope) p n a
    (sub_le_self _ (propagationCredit_nonneg dep p _))
  exact pow_le_pow_left₀ h.1 h.2 _

/-- Deviation from the controller's chosen playout time, after allowing
one output period, clock stretch and the guard. Express the remainder
in sender-clock seconds before squaring. A missed frame is charged
separately. A played frame with no canonical epoch would cost infinity. -/
def playTimeExcessSq (kn : TightKnobs ℝ) (r : Fin R) (p : UnifiedSpace H R) (n : ℕ) : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  let tp := tightParamsOfDeployment dep la c kn
  let stretch := Real.exp maxClockLogRate
  match w.playTime ((unifiedTightSolution dep la c kn).plays w la) r n with
  | none => 0
  | some t =>
    match canonicalEpochAt dep la c kn w la n with
    | none => ⊤
    | some e =>
      let deviation := |t - (w.source.capture n + e.lv r)|
      let allowance := kn.lqrGateFrac * tp.syncErrGate + (stretch - 1) * e.lv r
      ENNReal.ofReal ((max 0 ((deviation - stretch / dep.rate) / stretch - allowance)) ^ 2)

/-- At a remote speaker the chosen level exists on every played frame,
even in the first scheduling window. -/
theorem playTimeExcessSq_le (hk : TightKnobsValid kn) (hr : dep.host r ≠ dep.sender)
    (p : UnifiedSpace H R) (n : ℕ) :
    playTimeExcessSq dep la c kn r p n ≤ playedTimingSq dep la c kn r 1 p n := by
  let w := unifiedWorld dep p
  let tp := tightParamsOfDeployment dep la c kn
  unfold playTimeExcessSq
  dsimp only
  cases ht : w.playTime ((unifiedTightSolution dep la c kn).plays w la) r n with
  | none => exact zero_le
  | some t =>
    obtain ⟨e, a, he, _, h⟩ := unifiedTightSolution_playTime_error_split dep la c r hk p ht (.inl hr)
    rw [he]
    unfold playedTimingSq
    refine le_iSup_of_le a (ENNReal.ofReal_le_ofReal ?_)
    rw [one_mul]
    refine pow_le_pow_left₀ (le_max_left _ _) (max_le ?_ ?_) _
    · exact add_nonneg (abs_nonneg _) (endpointTimestampError_le dep la c r hk p n a).1
    · rw [sub_le_iff_le_add, div_le_iff₀ (Real.exp_pos _)]
      linarith only [h]

/-- The full-prior bound applies directly to a remote speaker's
interpolated playout, with no delivery or successful-start hypothesis. -/
theorem unifiedTightSolution_remote_playTime_excess_le (hk : TightKnobsValid kn)
    (hr : dep.host r ≠ dep.sender) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames (playTimeExcessSq dep la c kn r p) T ∂unifiedMeasure)
    ≤ ENNReal.ofReal (timingFrameSq (AlgConfig.ofDeployment dep)
        (tightParamsOfDeployment dep la c kn) r 1) := by
  refine le_trans ?_ (unifiedTightSolution_timing_longRun_sq_le dep la c r hk zero_le_one)
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  exact lintegral_mono fun p => (unifiedWorld dep p).accruedFrames_mono
    (playTimeExcessSq_le dep la c r hk hr p) T

end Unisono.Solutions.Tight
