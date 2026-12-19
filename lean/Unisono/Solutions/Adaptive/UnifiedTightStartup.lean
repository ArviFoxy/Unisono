/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
public import Unisono.Solutions.Adaptive.UnifiedTightInputLoss
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
A negative initial target can only occur near capture zero. Even a reference
recovered by repair carries its original timestamp. Its frame index pays for
the time up to capture, and the sender clock pays for the time since handover.
No first successful play or bound on the time to that play is needed.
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

private theorem startupDeviceError_real :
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

private theorem negativeInitialTarget {u gain target : ℝ} {last : Option (ℕ × ℝ)} {k : ℕ}
    {cache delivered guard : ℝ → Bool}
    (h : candidateFailure u gain target last k cache delivered guard = some .startup) :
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
end Unisono.Solutions.Tight
