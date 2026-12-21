-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
public import Unisono.Solutions.Adaptive.UnifiedTightInputLoss
public import Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
import Unisono.Solutions.Adaptive.UnifiedTightSyncLive
import Unisono.Solutions.Adaptive.UnifiedMeasurable
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

/-!
A negative initial target can only occur near capture zero. Even a reference
recovered by repair carries its original timestamp. Its frame index pays for
the time up to capture, and the sender clock pays for the time since handover.
No first successful play or bound on the time to that play is needed.

For no-sync mutes, isolate the outputs requested before the sender's
first probe. Their one-time cost depends on the probe delay, the request
lead and the device block size, even when packets never arrive.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_capture_zero unifiedWorld_measurableWorld
  unifiedWorld_capture_sub_bounds unifiedWorld_outCount_lintegral_le)

variable {H : Type} {R : ℕ}

private theorem startupFrac (z : ℤ) (d : ℕ) : (sQ z d : ℝ) = (z : ℝ) / (d : ℝ) := rfl

section Clock

variable (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ) (r : Fin R)

theorem startupDeviceError_real :
    startupDeviceError (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r =
      tightOutDevErrCap dep r kn := by
  have hd : (AlgConfig.ofDeployment dep).outBlockDur r =
      (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate := by
    change (↑(max 1 (dep.devBlockSize (some (dep.device r)))) : ℝ) / dep.rate = _
    rw [Nat.max_eq_right (dep.devBlockSize_pos _)]
  unfold startupDeviceError tightOutDevErrCap tightLocalDevSlip
  rw [maxClockLogRateK_eq, hd]
  rw [show (sQ 2 1 : ℝ) = 2 by norm_num [startupFrac]]
  rfl

private theorem startupDriftSpan_real :
    startupDriftSpan (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r =
      (9 / 4) * kn.syncWin + (tightParamsOfDeployment dep la c kn).fenceAge +
        tightSyncAgeCap dep la c r kn := by
  unfold startupDriftSpan tightSyncAgeCap
  rw [maxClockLogRateK_eq]
  norm_num [startupFrac]
  rfl

variable [DecidableEq H]

private theorem startupClockError_remote (hr : dep.host r ≠ dep.sender) :
    let tp := tightParamsOfDeployment dep la c kn
    startupClockError (AlgConfig.ofDeployment dep) tp r =
      (tightOutDevErrCap dep r kn +
        ((1/2 * syncBaseRttGate dep la c kn + tp.syncBudget + 1/8 * tp.syncErrGate) +
          tightSkewSlope * max 0 (9/4 * kn.syncWin + tp.fenceAge + tightSyncAgeCap dep la c r kn))) /
        (1 - 1/1000) := by
  dsimp only [startupClockError]
  rw [ite_eq_right (show (AlgConfig.ofDeployment dep).host r ≠ (AlgConfig.ofDeployment dep).sender from hr),
    startupDeviceError_real, startupDriftSpan_real, maxClockLogRateK_eq, maxRelSkewK_real]
  have hl : (tightParamsOfDeployment dep la c kn).knobs.maxReplyLag = kn.maxReplyLag := rfl
  rw [hl, baseRttCeiling_real]
  rw [show (sQ 2 1 : ℝ) = 2 by norm_num [startupFrac],
      show (sQ 1 2 : ℝ) = 1/2 by norm_num [startupFrac],
      show (sQ 1 8 : ℝ) = 1/8 by norm_num [startupFrac]]
  rfl

private theorem startupOffset {a b t g u : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hg : b ≤ g) (ht : 0 ≤ t) (hu : t ≤ 2 * u) :
    |(a - 1/2) * b| + max 0 (t - Real.exp (-maxClockLogRate) * b) / 2 ≤ 1/2 * g + u := by
  rw [abs_mul, abs_of_pos hb]
  exact add_le_add (mul_le_mul (abs_le.mpr ⟨by linarith only [ha], by linarith only [ha']⟩)
    hg hb.le (by norm_num))
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((max_le ht (sub_le_self _ (mul_nonneg (Real.exp_pos _).le hb.le))).trans
        (by linarith only [hu])))

private theorem startupRatio {s dev slope off e d a : ℝ}
    (hs : |s| ≤ 1/1000) (he : e = (dev + slope + off) / (1 + s))
    (hd : |dev| ≤ d) (ha : |slope + off| ≤ a) : -e ≤ (d+a) / (1 - 1/1000) := by
  have hden : 1 - 1/1000 ≤ 1 + s := by linarith only [(abs_le.mp hs).1]
  have hp : (0:ℝ) < 1 - 1/1000 := by norm_num
  refine (neg_le_abs e).trans ?_
  rw [he, abs_div, abs_of_pos (hp.trans_le hden), add_assoc]
  exact div_le_div₀ (add_nonneg ((abs_nonneg _).trans hd) ((abs_nonneg _).trans ha))
    ((abs_add_le _ _).trans (add_le_add hd ha)) hp hden

end Clock

variable [DecidableEq H]

private theorem startupFence (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (hr : h ≠ cfg.sender)
    (hf : stepAskedFenceOk cfg tp h st now = true) :
    ∃ t1 t3 t4 info, st.pongFence = some (t1,t3,t4) ∧ st.sync = some info ∧
      t4 ≤ now ∧ now - t4 ≤ tp.fenceAge ∧ |t3 - info.refTime| ≤ tp.fenceAge := by
  unfold stepAskedFenceOk at hf
  rw [ite_eq_right hr] at hf
  cases hp : st.pongFence with
  | none => simp [hp] at hf
  | some trip =>
    obtain ⟨t1, t3, t4⟩ := trip
    cases hc : st.capRef with
    | none => simp [hp, hc] at hf
    | some ref =>
      obtain ⟨a, b, d⟩ := ref
      cases hs : st.sync with
      | none => simp [hp, hc, hs] at hf
      | some info =>
        simp only [hp, hc, hs, Bool.and_eq_true] at hf
        obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, h5⟩ := hf
        refine ⟨t1, t3, t4, info, rfl, rfl, of_decide_eq_true h1,
          of_decide_eq_true h2, abs_sub_le_iff.mpr ⟨of_decide_eq_true h4, of_decide_eq_true h5⟩⟩

private theorem startupClock (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)
    {b n k : ℕ} (hm : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hn : ((unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la n).askedNext r = b)
    (ht : ((unifiedWorld dep p).speaker r).asked b < ((unifiedWorld dep p).speaker r).out k) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let h := dep.host r
    let st := tightHostStateAt dep la c kn w la h n
    let now := (w.clock h).read ((w.speaker r).asked b)
    let orig := stepAskedOrig1 cfg tp st now r ((w.speaker r).block b) ((w.speaker r).reported b)
    let sp := stepAskedSyncPair cfg h st orig
    syncIsFresh cfg tp.knobs h st now = true → stepAskedFenceOk cfg tp h st now = true →
    (w.clock dep.sender).read ((w.speaker r).out k) - (sp.1 + sp.2 * (k * (1 / dep.rate))) ≤
      startupClockError cfg tp r := by
  intro w cfg tp h st now orig sp hfresh hfen
  by_cases hr : dep.host r = dep.sender
  · have he := unifiedTightSolution_outEst_err_det dep la c hk p r hn hm ht
    have hl : h = cfg.sender := hr
    dsimp only [sp, stepAskedSyncPair, startupClockError]
    rw [ite_eq_left hl, ite_eq_left (show cfg.host r = cfg.sender from hr)]
    change (w.clock dep.sender).read _ - (orig + 1 * _) ≤ _
    rw [one_mul, startupDeviceError_real, ← hr, ← neg_sub]
    exact (neg_le_abs _).trans he
  have hf := startupFence cfg tp h st now hr hfen
  obtain ⟨s, dev, slope, off, rtt, hs, he, hd, _, ht0, hbudget, _, hcomb⟩ :=
    unifiedTightSolution_fenced_syncedOut_err_det dep la c hk p r hr hm hn ht hfresh hf
  obtain ⟨_, _, _, info, _, hsy, _⟩ := hf
  have hready : info.ready = true := by
    unfold syncIsFresh at hfresh
    rw [ite_eq_right (show h ≠ cfg.sender from hr), hsy] at hfresh
    simp only [Bool.and_eq_true] at hfresh
    exact hfresh.1.1
  have hb := (tightRttFloorInv_run dep la c kn p la n).remote_sync_rtt h info hr hsy hready
  have hg := ((tightInGate_iff_rtt dep la c kn r p.1).mp (.inr hb)).resolve_left hr
  have hoff := startupOffset (PathSample.baseSplit_pos (extractHyper p.1) (extractDyn p.2) dep.sender h)
    (PathSample.baseSplit_lt_one ..) (baseRtt_pos_sc ..) hg ht0 hbudget
  rw [startupClockError_remote dep la c kn r hr, ← neg_sub]
  apply startupRatio (hs.trans (tightParams_syncSlopeCap_le_maxRelSkew dep la c kn)) he hd
  refine hcomb.trans (add_le_add (add_le_add hoff ?_) ?_)
  · exact le_of_eq (by change tp.syncErrGate / 8 = 1/8 * tp.syncErrGate; ring)
  · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hostPairClockRate_nonneg dep p h)).trans
      (mul_le_mul_of_nonneg_right (hostPairClockRate_le_tightSkewSlope dep p h) (le_max_left _ _))

private theorem negativeInitialTarget {u : ℝ} {ctrl : Playout ℝ} {target : ℝ} {last : Option (ℕ × ℝ)} {k : ℕ}
    {cache delivered guard : ℝ → Bool}
    (h : candidateFailure u ctrl target last k cache delivered guard = some .startup) :
    target < 0 := by
  unfold candidateFailure at h
  split at h
  · split_ifs at h <;> cases h
  · split at h
    · rename_i ht
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
    · split at h <;> cases h

private theorem beforeMaxLat (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (r : Fin R) (orig : ℝ) (ref : ℕ) (read : ℝ) (k : ℕ)
    (hr : 0 < cfg.rate) (hl : 0 < tp.knobs.maxLat)
    (ht : stepAskedTarget cfg tp h st r orig ref read k < 0) :
    let sp := stepAskedSyncPair cfg h st orig
    ref / cfg.rate + (sp.1 + sp.2 * (k * (1 / cfg.rate)) - read) < tp.knobs.maxLat := by
  intro sp
  let x := sp.1 + sp.2 * (k * (1 / cfg.rate)) - read
  have aux (l : ℝ) (hn : ref + (x - max 0 (min l tp.knobs.maxLat)) * cfg.rate < 0) :
      ref / cfg.rate + x < tp.knobs.maxLat := by
    have hb := max_le hl.le (min_le_right l tp.knobs.maxLat)
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ hr]
    linarith only [hn, mul_le_mul_of_nonneg_right hb hr.le]
  dsimp only [stepAskedTarget] at ht
  split at ht
  · exact aux (assocGet st.prevLevels r s0) ht
  · exact aux (assocGet st.levels r s0) ht

private theorem startupGeometry (dep : Deployment H R) (p : UnifiedSpace H R)
    {ref bc : ℕ} {read out est err lat : ℝ}
    (ha : (unifiedWorld dep p).source.handed bc ≤ out)
    (hr : read ≤ ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed bc))
    (hb : (unifiedWorld dep p).source.handed bc - (unifiedWorld dep p).source.capture ref ≤
      Real.exp maxClockLogRate * (AlgConfig.ofDeployment dep).capBufDur)
    (he : ((unifiedWorld dep p).clock dep.sender).read out - est ≤ err)
    (ht : ref / dep.rate + (est - read) < lat) :
    out < Real.exp maxClockLogRate * (lat + err + (AlgConfig.ofDeployment dep).capBufDur) := by
  have hsub := (unifiedWorld_clock_sub_bounds dep p dep.sender ha).1
  have hcap := (unifiedWorld_capture_sub_bounds dep p (Nat.zero_le ref)).2
  rw [unifiedWorld_capture_zero, Nat.cast_zero, sub_zero, sub_zero] at hcap
  have hlag : Real.exp (-maxClockLogRate) * (out - (unifiedWorld dep p).source.handed bc) <
      lat + err - ref / dep.rate := by linarith only [hsub, hr, he, ht]
  rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)] at hlag
  linarith only [hlag, hb, hcap]

variable [Fintype H]

/-- The controller's startup branch is impossible from this time onward.
This holds on every path, including paths on which the speaker stays mute. -/
theorem outputCheck_startup_before (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (hs : outputCheck dep la c hk p r k = .fresh (some .startup)) :
    ((unifiedWorld dep p).speaker r).out k <
      startupCutoff (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r := by
  let w := unifiedWorld dep p
  let d := w.speaker r
  let b := d.blockOf k
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let h := dep.host r
  let st := tightHostStateAt dep la c kn w la h n
  let now := (w.clock h).read (d.asked b)
  let orig := stepAskedOrig1 cfg tp st now r (d.block b) (d.reported b)
  obtain ⟨hn, he⟩ := Classical.choose_spec (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  change checkRequested dep la c kn p r k b n = _ at hs
  dsimp only [checkRequested] at hs
  by_cases ht : d.asked b < d.out k
  case neg => rw [ite_eq_right ht] at hs; cases hs
  rw [ite_eq_left ht] at hs
  dsimp only [checkBlock] at hs
  cases hf : syncIsFresh cfg tp.knobs h st now with
  | false => rw [ite_eq_right (by exact Bool.eq_false_iff.mp hf)] at hs; cases hs
  | true =>
    rw [ite_eq_left hf] at hs
    have hm := InputCheck.fresh.inj hs
    unfold freshMuteAt at hm
    cases hfen : stepAskedFenceOk cfg tp h st now with
    | false => rw [ite_eq_right (by exact Bool.eq_false_iff.mp hfen)] at hm; cases hm
    | true =>
      rw [ite_eq_left hfen] at hm
      cases hc : st.capRef with
      | none => rw [hc] at hm; cases hm
      | some trip =>
        obtain ⟨ref, read, tgt⟩ := trip
        rw [hc] at hm
        have htg := beforeMaxLat cfg tp h st r orig ref read k dep.rate_pos hk.maxLat_pos
          (negativeInitialTarget hm)
        have herr := startupClock dep la c hk p r (d.mem_blockOf k) hn ht hf hfen
        obtain ⟨bc, href, hr, hb⟩ := tightHostStateAt_capRef_bound dep la c hk p n h ref read tgt hc
        rw [href] at hc
        have ha := (tightHostStateAt_capRef_kept_before dep la c kn p la n h bc read tgt hc).2
        have htime : (unifiedTightSolution dep la c kn).eventTime w la n = d.asked b := by
          unfold CodedSolution.eventTime
          rw [he]
          rfl
        unfold startupCutoff
        rw [maxClockLogRateK_eq]
        exact startupGeometry dep p (ha.trans (htime.le.trans ht.le)) hr hb herr htg

section StartupRate
variable (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn)

def startupAt (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℕ :=
  if outputCheck dep la c hk p r k = .fresh (some .startup) then 1 else 0

def startupOutputs (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (unifiedWorld dep p).accruedOutputs (fun r k => startupAt dep la c hk p r k) T

/-- Count all outputs before the per-speaker cutoff. The count can be
random because a device can start before capture zero. -/
def startupAllowance (kn : TightKnobs ℝ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if ((unifiedWorld dep p).speaker r).out k <
      startupCutoff (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r
    then 1 else 0

theorem startupOutputs_le (T : Time) (p : UnifiedSpace H R) :
    startupOutputs dep la c hk T p ≤ startupAllowance dep la c kn p := by
  unfold startupOutputs World.accruedOutputs startupAllowance
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => tsum_le_tsum fun k => ?_) _
  split
  · by_cases hs : outputCheck dep la c hk p r k = .fresh (some .startup)
    · simp only [startupAt, ite_eq_left hs, ite_eq_left (outputCheck_startup_before dep la c hk p r k hs),
        Nat.cast_one, le_refl]
    · simp [startupAt, hs]
  · exact zero_le

omit [Fintype H] in
private theorem measurable_beforeOutput (r : Fin R) (t : Time) :
    Measurable fun p : UnifiedSpace H R => ∑' k,
      if ((unifiedWorld dep p).speaker r).out k < t then (1 : ℝ≥0∞) else 0 :=
  Measurable.tsum fun k => Measurable.ite
    (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k) measurable_const)
    measurable_const measurable_const

omit [Fintype H] in
theorem measurable_startupAllowance (kn : TightKnobs ℝ) :
    Measurable (startupAllowance dep la c kn) :=
  measurable_const.mul (Finset.measurable_sum _ fun r _ => measurable_beforeOutput dep r _)

omit [Fintype H] in
private theorem beforeOutput_finite (r : Fin R) (t : Time) :
    (∫⁻ p : UnifiedSpace H R, ∑' k,
      if ((unifiedWorld dep p).speaker r).out k < t then (1 : ℝ≥0∞) else 0 ∂unifiedMeasure) ≠ ⊤ := by
  let N := ⌈t⌉₊
  have ht : t < (N : ℝ) + 1 := (Nat.le_ceil t).trans_lt (lt_add_one _)
  rw [unifiedMeasure, lintegral_prod _ (measurable_beforeOutput dep r t).aemeasurable]
  have h := fun θ : HyperSpace H R => unifiedWorld_outCount_lintegral_le dep θ r N
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun θ =>
    le_trans (lintegral_mono fun ω => tsum_le_tsum fun k => ?_) (h θ))
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.natCast_ne_top _), ENNReal.ofReal_ne_top⟩
  · split
    · rename_i hk
      exact le_of_eq (ite_eq_left (show ((Sample.buildWorld θ ω dep).speaker r).out k <
        ↑N + 1 from hk.trans ht)).symm
    · exact zero_le

omit [Fintype H] in
theorem startupAllowance_finite (kn : TightKnobs ℝ) :
    (∫⁻ p, startupAllowance dep la c kn p ∂unifiedMeasure) ≠ ⊤ := by
  by_cases hR : R = 0
  · subst R
    simp [startupAllowance]
  unfold startupAllowance
  have hr : (R : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [hR]
  rw [lintegral_const_mul' _ _ hr,
    lintegral_finsetSum _ (fun r _ => measurable_beforeOutput dep r _)]
  exact ENNReal.mul_ne_top hr (ENNReal.sum_ne_top.mpr fun r _ => beforeOutput_finite dep r _)

/-- Zero rate under the entire prior, with no hypothesis on successful playback. -/
theorem unifiedTightSolution_startupRate_eq_zero :
    inputRate dep (startupAt dep la c hk) = 0 := by
  have h := longRun_le_mul_add (A := fun t => ∫⁻ p, startupOutputs dep la c hk t p ∂unifiedMeasure)
    (B := fun _ => 0) (startupAllowance_finite dep la c kn) (0 : ℝ≥0)
    (fun t => (lintegral_mono (startupOutputs_le dep la c hk t)).trans le_self_add)
  rw [ENNReal.coe_zero, zero_mul] at h
  exact le_antisymm h (zero_le)

end StartupRate

section PreCapture

open ProbabilityTheory Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open scoped Real

private theorem normalPositiveMean :
    (∫⁻ x : ℝ, ENNReal.ofReal x ∂gaussianReal 0 1) = ENNReal.ofReal (√(2 * π))⁻¹ := by
  let f := fun x : ℝ => x * Real.exp (-(1/2) * x ^ 2)
  have hint : Integrable f := integrable_mul_exp_neg_mul_sq (by norm_num)
  have hf : (∫ x in Set.Ioi 0, f x) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [f, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
    rw [integral_mul_cexp_neg_mul_sq (by norm_num)]
    norm_num
  have hpos : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ f x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  calc
    _ = ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (√(2 * π))⁻¹ * ENNReal.ofReal (f x) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x => ?_
      rw [Pi.mul_apply]
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem hx]
        simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, f]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show -(x ^ 2) / 2 = -(1/2) * x ^ 2 by ring]
        ring
      · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_of_nonpos (le_of_not_gt hx), mul_zero]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn hpos, hf,
        ENNReal.ofReal_one, mul_one]

set_option linter.concreteInstances false in
omit [DecidableEq H] [Fintype H] in
theorem earlyStartMean [population : WorldPrior ℝ] [support : TimingSupport population] (d : Fin R) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (-PathSample.devStartTime (extractDyn p.2) d)
      ∂unifiedMeasure) = ENNReal.ofReal (meanEarlyStart π) := by
  have hg : MeasurePreserving (fun p : UnifiedSpace H R => p.2 (.devStartG d))
      unifiedMeasure (gaussianReal 0 1) := by
    have hs : MeasurePreserving (fun ω : DynSpace H R => ω (.devStartG d))
        dynMeasure (gaussianReal 0 1) := measurePreserving_eval_infinitePi dynCoordLaw (.devStartG d)
    exact hs.comp measurePreserving_snd
  have hn : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  have h := (hn.comp hg).lintegral_comp (f := fun z : ℝ => ENNReal.ofReal z) (by fun_prop)
  have hs := support.positive population.startupStd (by simp [WorldPrior.positiveInputs])
  have he : meanEarlyStart π = population.startupStd * (√(2*π))⁻¹ := by
    change population.startupStd * (1 / √((sQ 2 1 : ℝ) * π)) = _
    norm_num [startupFrac]
  rw [he, ENNReal.ofReal_mul hs.le, ← normalPositiveMean, ← h,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  change ENNReal.ofReal (-(population.startupStd * p.2 (.devStartG d))) = _
  rw [← ENNReal.ofReal_mul hs.le, ← mul_neg]
  rfl

variable (dep : Deployment H R)

private def beforeCount (r : Fin R) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ∑' k, if ((unifiedWorld dep p).speaker r).out k < 0 then 1 else 0

omit [Fintype H] in
private theorem beforeCount_bounds (r : Fin R) (p : UnifiedSpace H R) :
    let x := ENNReal.ofReal (-PathSample.devStartTime (extractDyn p.2) (dep.device r))
    ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate)) * x ≤ beforeCount dep r p ∧
    beforeCount dep r p ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) * x + 1 := by
  intro x
  have hr := dep.rate_pos
  constructor
  · let N := speakerSampleCount dep p r 0
    let t := PathSample.devStartTime (extractDyn p.2) (dep.device r)
    have hge : 0 ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r N :=
      Nat.find_spec (exists_out_ge dep p r 0)
    have h := (outAt_sub_bounds (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep r N).2
    have h1 : -t ≤ Real.exp maxClockLogRate * ((N : ℝ) / dep.rate) :=
      by unfold t; linarith only [hge, h]
    unfold beforeCount x
    rw [← speakerSampleCount_eq_tsum, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
    rw [Real.exp_neg]
    change _ ≤ (N : ℝ)
    exact le_of_eq (by field_simp)
  · refine (Unisono.Solutions.Adaptive.Unified.unifiedWorld_outCount_le dep p r le_rfl).trans ?_
    rw [zero_add, ENNReal.ofReal_add (mul_nonneg (by positivity) (le_max_left _ _)) zero_le_one,
      ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity)]
    unfold x
    rcases le_total 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

omit [Fintype H] in
private theorem expected_beforeCount (r : Fin R) :
    let b := preCaptureBounds π dep.rate
    (∫⁻ p, beforeCount dep r p ∂unifiedMeasure) ∈
      Set.Icc (ENNReal.ofReal b.1) (ENNReal.ofReal b.2) := by
  have hr := dep.rate_pos
  have hx : 0 ≤ meanEarlyStart π := by
    change 0 ≤ ((1 : ℝ) / 4) * (1 / √((sQ 2 1 : ℝ) * π))
    norm_num [startupFrac]
  unfold preCaptureBounds
  rw [maxClockLogRateK_eq]
  change ENNReal.ofReal (dep.rate * Real.exp (-maxClockLogRate) * meanEarlyStart π) ≤ _ ∧
    _ ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate * meanEarlyStart π + 1)
  constructor
  · refine le_trans ?_ (lintegral_mono fun p => (beforeCount_bounds dep r p).1)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, earlyStartMean,
      ENNReal.ofReal_mul (by positivity)]
  · refine le_trans (lintegral_mono fun p => (beforeCount_bounds dep r p).2) ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, earlyStartMean,
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_pos _).le)]

variable (c : Weights)

/-- The common debit counts outputs strictly before the first source capture.
It never discards requests for a later output. -/
def preCaptureCost (p : UnifiedSpace H R) : ℝ≥0∞ :=
  c.missed * (unifiedWorld dep p).accruedOutputs (fun _ _ => 1) 0

def preCaptureMean : ℝ≥0∞ :=
  ∫⁻ p, preCaptureCost dep c p ∂unifiedMeasure

omit [Fintype H] in
theorem measurable_preCaptureCost : Measurable (preCaptureCost dep c) :=
  measurable_const.mul (measurable_const.mul
    (Finset.measurable_sum _ fun r _ => measurable_beforeOutput dep r 0))

omit [Fintype H] in
/-- Expected one-time cost, for every nonempty topology. The same device
may drive several speakers. Linearity needs no independence between them. -/
theorem preCaptureMean_bounds (hR : 0 < R) :
    let b := preCaptureBounds π dep.rate
    preCaptureMean dep c ∈ Set.Icc (c.missed * ENNReal.ofReal b.1)
      (c.missed * ENNReal.ofReal b.2) := by
  intro b
  have hr : (R : ℝ≥0∞) ≠ 0 := by positivity
  have hc (v : ℝ≥0∞) : (R : ℝ≥0∞)⁻¹ * ∑ _ : Fin R, v = v := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hr (ENNReal.natCast_ne_top _), one_mul]
  unfold preCaptureMean preCaptureCost World.accruedOutputs
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hr),
    lintegral_finsetSum _ (fun r _ => measurable_beforeOutput dep r 0)]
  constructor
  · rw [← hc (ENNReal.ofReal b.1)]
    exact mul_le_mul_right (mul_le_mul_right
      (Finset.sum_le_sum fun r _ => (expected_beforeCount dep r).1) _) _
  · rw [← hc (ENNReal.ofReal b.2)]
    exact mul_le_mul_right (mul_le_mul_right
      (Finset.sum_le_sum fun r _ => (expected_beforeCount dep r).2) _) _

omit [Fintype H] in
theorem preCaptureMean_ne_top : preCaptureMean dep c ≠ ⊤ := by
  by_cases hR : 0 < R
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (preCaptureMean_bounds dep c hR).2
  have : R = 0 := by omega
  subst R
  simp [preCaptureMean, preCaptureCost, World.accruedOutputs]

omit [Fintype H] in
/-- Removing the same one-time cost from each prior mean preserves its rate.
The expectation is finite even for deployments with no speakers. -/
theorem longRun_sub_preCaptureMean (a : Time → ℝ≥0∞) :
    (longRun fun t => a t - preCaptureMean dep c) = longRun a := by
  refine le_antisymm (limsup_le_limsup (Eventually.of_forall fun _ =>
    ENNReal.div_le_div_right tsub_le_self _)) ?_
  have h := longRun_le_mul_add (A := a) (B := fun t => a t - preCaptureMean dep c)
    (preCaptureMean_ne_top dep c) 1 (fun t => by
      rw [ENNReal.coe_one, one_mul]
      exact le_add_tsub)
  rwa [ENNReal.coe_one, one_mul] at h

end PreCapture

section ProbeCost

open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel

/-- At most one output per index in an interval of real width `span`.
The location of the first index can be random and the set can have gaps. -/
private theorem count_span (f : ℕ → ℝ≥0∞) (span : ℝ) (h1 : ∀ k, f k ≤ 1)
    (h : ∀ i k, f i ≠ 0 → f k ≠ 0 → i ≤ k → (k : ℝ) - i ≤ span) :
    ∑' k, f k ≤ ENNReal.ofReal (1 + span) := by
  by_cases hex : ∃ i, f i ≠ 0
  · let i := Nat.find hex
    have hi : f i ≠ 0 := Nat.find_spec hex
    have hs : 0 ≤ span := by simpa using h i i hi hi le_rfl
    let s := Finset.Icc i (i + ⌊span⌋₊)
    have hsupp : ∀ k ∉ s, f k = 0 := by
      intro k hk
      by_contra hn
      have hik : i ≤ k := Nat.find_min' hex hn
      have hd : k - i ≤ ⌊span⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hik]; exact h i k hi hn hik)
      exact hk (Finset.mem_Icc.mpr ⟨hik, by omega⟩)
    rw [tsum_eq_sum hsupp]
    calc
      _ ≤ ∑ _k ∈ s, (1 : ℝ≥0∞) := Finset.sum_le_sum fun k _ => h1 k
      _ = ENNReal.ofReal (1 + (⌊span⌋₊ : ℝ)) := by
        have hc : s.card = 1 + ⌊span⌋₊ := by unfold s; rw [Nat.card_Icc]; omega
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hc, Nat.cast_add,
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_natCast, Nat.cast_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (add_le_add le_rfl (Nat.floor_le hs))
  · push Not at hex
    simp only [hex, tsum_zero, zero_le]

variable (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn)

/-- A sender timer whose actual coded action included a probe to the
speaker host strictly before its request. This does not assume receipt. -/
def probedBefore (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) (t : Time) : Prop :=
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  ∃ n i tm,
    earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due = some (.timer i)
    ∧ (σ.states w la n).timers[i]? = some tm ∧ tm.host = dep.sender ∧ tm.time < t
    ∧ ∃ wire, let rd := (w.clock dep.sender).read tm.time
              (dep.host r, AlgMsg.ping rd, wire) ∈
                (σ dep.sender ((σ.states w la n).views dep.sender ++ [⟨rd, .timer⟩])).sends

/-- The portion of no-sync mutes at or after first handover with no probe
yet sent before the output request. Other mutes remain fully chargeable. -/
def preProbeAt (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℕ :=
  let w := unifiedWorld dep p
  let d := w.speaker r
  if dep.host r ≠ dep.sender ∧ w.source.handed 0 ≤ d.out k ∧
      outputCheck dep la c hk p r k = .stale ∧
      ¬probedBefore dep la c kn p r (d.asked (d.blockOf k)) then 1 else 0

def preProbeOutputs (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (unifiedWorld dep p).accruedOutputs (fun r k => preProbeAt dep la c hk p r k) T

theorem preProbeOutputs_le_missed (T : Time) (p : UnifiedSpace H R) :
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la
    preProbeOutputs dep la c hk T p ≤ w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T := by
  intro w f
  unfold preProbeOutputs World.accruedOutputs
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => tsum_le_tsum fun k => ?_) _
  split
  · refine Nat.cast_le.mpr ?_
    have hm := (missedAt_input_bounds dep la c hk p r k).1
    unfold preProbeAt
    dsimp only
    split
    · rename_i hs
      rw [hs.2.2.1] at hm
      exact hm
    · exact Nat.zero_le _
  · exact le_rfl

variable (hping : 2 < (tightParamsOfDeployment dep la c kn).pingMsgs)
include hping

private theorem preProbe_interval (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (h : preProbeAt dep la c hk p r k ≠ 0) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    w.source.handed 0 ≤ (w.speaker r).out k ∧
      (w.speaker r).out k ≤ w.source.handed 0 + probeWaitSeconds (initialTick cfg tp) +
        Real.exp maxClockLogRate * (dep.speakerLead r + cfg.outBlockDur r) := by
  intro w cfg tp
  unfold preProbeAt at h
  dsimp only at h
  split at h
  · rename_i hs
    obtain ⟨hr, ht, _, hnone⟩ := hs
    obtain ⟨n, i, tm, he, hg, hh, htime, hoff⟩ := sender_probe_by_first_sample dep la c hk hping p la
    have ha : (w.speaker r).asked ((w.speaker r).blockOf k) ≤ tm.time :=
      le_of_not_gt fun hlt => hnone ⟨n, i, tm, he, hg, hh, hlt, _, hoff r hr⟩
    have hd : tm.time ≤ w.source.handed 0 + probeWaitSeconds (initialTick cfg tp) := by
      unfold probeWaitSeconds
      rw [maxClockLogRateK_eq]
      exact htime
    have hahead := unifiedWorld_out_sub_asked_le dep p r ((w.speaker r).mem_blockOf k)
    exact ⟨ht, by linarith only [ha, hd, hahead]⟩
  · exact absurd rfl h

private theorem preProbe_speaker (T : Time) (p : UnifiedSpace H R) (r : Fin R) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    (∑' k, if (w.speaker r).out k < T then (preProbeAt dep la c hk p r k : ℝ≥0∞) else 0) ≤
      if dep.host r = dep.sender then 0 else
        ENNReal.ofReal (probeCommittedFrames cfg r (initialTick cfg tp)) := by
  intro w cfg tp
  by_cases hr : dep.host r = dep.sender
  · simp [preProbeAt, hr]
  rw [ite_eq_right hr]
  unfold probeCommittedFrames
  rw [maxClockLogRateK_eq]
  let d := probeWaitSeconds (initialTick cfg tp) +
    Real.exp maxClockLogRate * (dep.speakerLead r + cfg.outBlockDur r)
  apply count_span _ (dep.rate * (Real.exp maxClockLogRate * d))
  · intro k
    by_cases hh : (w.speaker r).out k < T
    · rw [ite_eq_left hh]
      unfold preProbeAt
      dsimp only
      split <;> simp
    · rw [ite_eq_right hh]; exact zero_le
  · intro i k hi hk' hik
    have hne (j : ℕ)
        (hj : (if (w.speaker r).out j < T then (preProbeAt dep la c hk p r j : ℝ≥0∞) else 0) ≠ 0) :
        preProbeAt dep la c hk p r j ≠ 0 := by
      intro he
      simp [he] at hj
    have hl := (preProbe_interval dep la c hk hping p r i (hne i hi)).1
    have hu := (preProbe_interval dep la c hk hping p r k (hne k hk')).2
    have hd : Real.exp (-maxClockLogRate) * (((k : ℝ) - i) / dep.rate) ≤ d := by
      apply (unifiedWorld_out_sub_bounds dep p r hik).1.trans
      unfold d
      linarith only [hl, hu]
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), div_le_iff₀ dep.rate_pos] at hd
    exact hd.trans_eq (mul_comm ..)

/-- Full-prior cost for the pre-probe part of missed audio, uniform in the
prefix horizon. This is a one-time charge. It excludes the subsequent wait
for delivery, a valid reply and a usable estimate. -/
theorem expected_preProbe_missed_le (T : Time) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    (∫⁻ p, c.missed * preProbeOutputs dep la c hk T p ∂unifiedMeasure) ≤
      c.missed * ((R : ℝ≥0∞)⁻¹ * ∑ r, if dep.host r = dep.sender then 0 else
        ENNReal.ofReal (probeCommittedFrames cfg r (initialTick cfg tp))) := by
  intro cfg tp
  calc
    _ ≤ ∫⁻ _p : UnifiedSpace H R, c.missed * ((R : ℝ≥0∞)⁻¹ *
        ∑ r, if dep.host r = dep.sender then 0 else
          ENNReal.ofReal (probeCommittedFrames cfg r (initialTick cfg tp))) ∂unifiedMeasure :=
      lintegral_mono fun p => mul_le_mul_right (mul_le_mul_right
        (Finset.sum_le_sum fun r _ => preProbe_speaker dep la c hk hping T p r) _) _
    _ = _ := by simp

end ProbeCost

end Unisono.Solutions.Tight
