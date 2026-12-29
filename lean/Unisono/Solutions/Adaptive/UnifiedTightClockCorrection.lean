-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightSyncInv

/-!
A fenced output uses an affine conversion from its local clock to
the sender clock. Subtract the raw device error before bounding the
conversion. This leaves only a slope times that error. The same
inequality applies before a startup rejection and after a play.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (r : Fin R)

private theorem frac (z : ℤ) (d : ℕ) : (sQ z d : ℝ) = (z : ℝ) / (d : ℝ) := rfl

theorem clockTerms_remote (kn : TightKnobs ℝ) (hr : dep.host r ≠ dep.sender) :
    let tp := tightParamsOfDeployment dep la c kn
    let s := tp.syncSlopeCap
    let arm := 3 / 2 * kn.syncWin + tightSyncAgeCap dep la c r kn
    let rad := min tp.syncBudget (max kn.rttFloor (probeRttLimit kn) / 2 + s * tp.fenceAge)
    clockTerms (AlgConfig.ofDeployment dep) tp r =
      ⟨rad / (1 - s), s * arm / (1 - s), (arm + tp.fenceAge) / (1 - s), s / (1 - s)⟩ := by
  intro tp s arm rad
  unfold clockTerms
  rw [ite_eq_right (show (AlgConfig.ofDeployment dep).host r ≠
    (AlgConfig.ofDeployment dep).sender from hr)]
  unfold outputSyncAge
  rw [maxClockLogRateK_eq, show (sQ 2 1 : ℝ) = 2 by norm_num [frac],
    show (sQ 3 2 : ℝ) = 3 / 2 by norm_num [frac]]
  rfl

omit [DecidableEq H] in
theorem clockSlope_den_pos (kn : TightKnobs ℝ) :
    0 < 1 - (tightParamsOfDeployment dep la c kn).syncSlopeCap :=
  sub_pos.mpr ((tightParams_syncSlopeCap_le_maxRelSkew dep la c kn).trans_lt (by norm_num))

theorem clockTerms_nonneg (hk : TightKnobsValid kn) :
    let t := clockTerms (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) r
    0 ≤ t.network + t.slope ∧ 0 ≤ t.driftArm ∧ 0 ≤ t.readFactor := by
  dsimp only
  by_cases hr : dep.host r = dep.sender
  · unfold clockTerms
    rw [ite_eq_left (show (AlgConfig.ofDeployment dep).host r =
      (AlgConfig.ofDeployment dep).sender from hr)]
    exact ⟨add_nonneg le_rfl le_rfl, le_rfl, le_rfl⟩
  rw [clockTerms_remote dep la c r kn hr]
  dsimp only
  have hden := clockSlope_den_pos dep la c kn
  have hcap := tightParams_syncSlopeCap_nonneg dep la c hk
  have hf := tightParams_fenceAge_pos dep la c hk
  have hrt := tightParams_pongRttCap_pos dep la c hk
  have hbudget := tightParams_syncBudget_pos dep la c hk
  have hw := hk.syncWin_pos
  have hfloor := hk.rttFloor_pos
  have hage : 0 ≤ tightSyncAgeCap dep la c r kn := by
    unfold tightSyncAgeCap
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le
      (add_nonneg (add_nonneg (add_nonneg (dep.speakerLead_pos r).le
        (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)) hf.le) hrt.le)) hf.le
  refine ⟨add_nonneg (div_nonneg (le_min hbudget.le ?_) hden.le)
    (div_nonneg (mul_nonneg hcap ?_) hden.le), div_nonneg ?_ hden.le, div_nonneg hcap hden.le⟩
  all_goals positivity

omit [DecidableEq H] in
theorem clockConversion_error {s cap e d a b : ℝ}
    (hs : |s| ≤ cap) (hcap : 0 < 1 - cap) (he : e = (d + a + b) / (1 + s)) :
    |e - d| ≤ (|a| + |b| + cap * |d|) / (1 - cap) := by
  have hden : 1 - cap ≤ 1 + s := by linarith only [(abs_le.mp hs).1]
  have hp := hcap.trans_le hden
  have hrew : e - d = (a + b - s * d) / (1 + s) := by
    rw [he]
    field_simp
    ring
  rw [hrew, abs_div, abs_of_pos hp]
  have hsd : |s * d| ≤ cap * |d| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have h := (abs_sub (a + b) (s * d)).trans (add_le_add (abs_add_le _ _) hsd)
  exact div_le_div₀ ((abs_nonneg _).trans h) h hcap hden

variable [pop : WorldPrior ℝ] [TimingSupport pop]

/-- The clock correction uses a clamped slope. Its sensitivity to the
actual device error is at most s/(1-s) for slope cap s. The smaller
one-way propagation time constrains every accepted exchange. -/
theorem fencedClockError_le (hk : TightKnobsValid kn) (p : UnifiedSpace H R)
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
    let raw := orig + (k : ℝ) * (1 / dep.rate)
    let corrected := sp.1 + sp.2 * ((k : ℝ) * (1 / dep.rate))
    let t := (w.speaker r).out k
    let q := clockTerms cfg tp r
    syncIsFresh cfg kn h st now = true →
    (h ≠ dep.sender → ∃ t1 t3 t4 info, st.pongFence = some (t1,t3,t4) ∧ st.sync = some info ∧
      t4 ≤ now ∧ now - t4 ≤ tp.fenceAge ∧ |t3 - info.refTime| ≤ tp.fenceAge) →
    |(corrected - raw) - ((w.clock dep.sender).read t - (w.clock h).read t)| ≤
      q.network + q.slope - propagationCredit dep p h + q.driftArm * hostPairClockRate dep p h +
        q.readFactor * |raw - (w.clock h).read t| := by
  intro w cfg tp h st now orig sp raw corrected t q hfresh hf
  by_cases hr : dep.host r = dep.sender
  · have hz : corrected = raw := by
      dsimp only [corrected, sp, stepAskedSyncPair]
      rw [ite_eq_left (show h = cfg.sender from hr)]
      exact congrArg (orig + ·) (one_mul _)
    obtain ⟨hnn, hd, he⟩ := clockTerms_nonneg dep la c r hk
    have hc : propagationCredit dep p h = 0 := by
      simp only [propagationCredit, h, hr, PathSample.baseRtt_self, zero_div, mul_zero,
        abs_zero, sub_zero]
    rw [hc, sub_zero]
    refine le_trans (b := 0) ?_ (add_nonneg
      (add_nonneg hnn (mul_nonneg hd (hostPairClockRate_nonneg dep p h))) (mul_nonneg he (abs_nonneg _)))
    rw [hz, show h = dep.sender from hr, sub_self, sub_self, sub_self, abs_zero]
  obtain ⟨s, dev, slope, off, rtt, hs, he, hd, _, hsl, _, _, hlim, hoff, _⟩ :=
    unifiedTightSolution_fenced_syncedOut_err_det dep la c hk p r hr hm hn ht hfresh (hf hr)
  have hdev : dev = raw - (w.clock h).read t := hd
  have heq : corrected - (w.clock dep.sender).read t = (dev + slope + off) / (1 + s) := he
  have hid : (corrected - raw) - ((w.clock dep.sender).read t - (w.clock h).read t) =
      corrected - (w.clock dep.sender).read t - dev := by rw [hdev]; ring
  rw [hid, ← hdev]
  have hden := clockSlope_den_pos dep la c kn
  refine (clockConversion_error hs hden heq).trans ?_
  have hrad := min_le_min (le_refl tp.syncBudget)
    (add_le_add_left (div_le_div_of_nonneg_right hlim (by norm_num : (0 : ℝ) ≤ 2))
      (tp.syncSlopeCap * tp.fenceAge))
  dsimp only [q]
  rw [clockTerms_remote dep la c r kn hr]
  dsimp only
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub, le_sub_iff_add_le]
  simp only [div_mul_eq_mul_div, ← add_div]
  rw [le_div_iff₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']
  have hc := mul_nonneg (propagationCredit_nonneg dep p h)
    (tightParams_syncSlopeCap_nonneg dep la c hk)
  linarith only [hsl, hoff, hrad, hc]

end Unisono.Solutions.Tight
