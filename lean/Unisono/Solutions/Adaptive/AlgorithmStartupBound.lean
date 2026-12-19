/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm
public import Unisono.Solutions.Adaptive.AlgorithmInvariants
public import Unisono.Solutions.Adaptive.AlgorithmProbeRun
public import Unisono.Solutions.Adaptive.AlgorithmClockAndDevice
public import Unisono.Solutions.Adaptive.AlgorithmPlayoutBridge
public import Unisono.Solutions.Optimal.CostDecompV2

/-!
# 1-RTT instant-bootstrap startup transient and two-phase aligned-restart bounds

Quantifies the fast 1-RTT instant-bootstrap startup phase of `adaptiveCodedSolutionOfTold`
against steady state under `Restarts.alignedRestartExpectedCost`:

* **Section 1 — 1-RTT startup readiness and startup cost ceilings:**
  - `receivePong_pushes_sync_on_first_ready`: combines `AlgorithmProbeRun.receivePong_ready`
    with `Algorithm.receivePong` to show that a single valid pong at the sender immediately makes
    `syncFor` ready and pushes a `.sync` message when the host was not yet ready.
  - `bootstrap_ready_all_hosts_fail_le`: union bound of
    `AlgorithmClockAndDevice.streaming_algo_bootstrap_ready_le` over all non-sender hosts across
    the short `T_boot = 2 * K * Δ` bootstrap window (`O(1)` probe ticks, not `2 * adaptTime / 3`).
  - `devices_alignedFrameSpan_le` and `devices_outIndexBefore_sub_le`: exact discrete frame-span
    (`t + exp κ / rate`) and output-sample (`rate * exp κ * t + 1`) bounds on any regular draw.
  - `alignedOutputAccrued_muted_le` (`startupSilenceRate`, `startupSilenceIntercept`): exact
    per-second startup silence ceiling `c.missed * m.rate * exp κ * t + c.missed` during muting.
  - `adaptiveCodedSolutionOfTold_startup_frameCost_le`,
    `adaptiveCodedSolutionOfTold_startup_accrued_le`, and
    `adaptiveCodedSolutionOfTold_startup_muted_accrued_le`: complete pathwise startup-window
    bounds on `alignedAccruedCost` combining `AlgorithmPlayoutBridge` (`ageBounded` latency cap
    and `adaptiveCodedSolution_epoch_playout_bounds`) with `frameCost_aligned_le`.
* **Section 2 — Two-phase aligned-restart master theorems:**
  - `alignedRenewalCost_coded_eq_toUncoded`: equates `alignedRenewalCost` of any `CodedSolution`
    to `Restarts.alignedRestartExpectedCost` of its uncoded equivalent `τ.toUncoded la`.
  - `adaptiveCodedSolutionOfTold_alignedRestart_twoPhase_le`,
    `adaptiveCodedSolutionOfTold_alignedRestart_twoPhase_rates_le`,
    `adaptiveCodedSolutionOfTold_alignedRestart_master_twoPhase_le`,
    `adaptiveCodedSolutionOfTold_alignedRestart_twoPhase_epoch_le`, and
    `alignedRestart_twoPhase_transient_tendsto_zero`: closed two-phase aligned Poisson-restart
    bounds with fast `T_boot` startup transient and `O(lam * T_boot)` restart penalty vanishing
    linearly as `lam → 0`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec hiding shiftCost
open Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin slidingMinEnv pauseGateAccepts
open Unisono.Solutions.Optimal.ExactLaplacian hiding abs_grounded_le lapApply_sub_add_eq

/-! ## Section 1 — 1-RTT Startup Readiness & Startup Cost Ceilings -/

section StartupReadiness

variable {H : Type} {R : ℕ}

/-- **1-RTT instant-bootstrap push (`receivePong_pushes_sync_on_first_ready`):** when the sender
handles a single valid pong `x` from host `j` (`1 ≤ p.probeCap`, `now - adaptTime ≤ x.sendTime`,
valid reply lag, ordered timestamps) and `j` was not yet ready, `receivePong` immediately marks
`syncFor` ready (`AlgorithmProbeRun.receivePong_ready`) and emits `[(j, Msg.sync (syncFor ...))]`
without waiting for a two-window `2 * adaptTime / 3` warmup. -/
theorem receivePong_pushes_sync_on_first_ready {K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (cfg : ToldConfig H R K) (p : ProtocolParams K) (j : H)
    (st : HostState H R K) (now : K) {x : EdgeObs K} (hcap : 1 ≤ p.probeCap)
    (hx : now - p.adaptTime ≤ x.sendTime)
    (hv : 0 ≤ x.replyLag ∧ x.replyLag ≤ p.maxReplyLag ∧ 0 < x.rtt)
    (hord : ∀ y ∈ st.probes j ++ [x], y.sendTime ≤ y.recvTime)
    (hnotReady : (edgeLookup (freshEdges p.adaptTime st.blueRef st.edges) cfg.sender j).isNone
      = true) :
    let res := receivePong cfg p cfg.sender j st now x
    (syncFor cfg p res.1 j).ready = true
      ∧ res.2 = [(j, Msg.sync (syncFor cfg p res.1 j))] := by
  intro res
  refine ⟨receivePong_ready cfg p j st now hcap hx hv hord, ?_⟩
  set kept := (st.probes j ++ [x]).filter fun y => decide (now - p.adaptTime ≤ y.sendTime)
  set xs := kept.drop (kept.length - p.probeCap)
  have hkx : ∃ pre, kept = pre ++ [x] := by
    refine ⟨(st.probes j).filter fun y => decide (now - p.adaptTime ≤ y.sendTime), ?_⟩
    simp only [kept, List.filter_append]
    rw [List.filter_cons_of_pos (by simpa using hx), List.filter_nil]
  have hxm : x ∈ xs := by
    obtain ⟨pre, hpre⟩ := hkx
    have hlen : kept.length = pre.length + 1 := by rw [hpre]; simp
    rw [show xs = kept.drop (kept.length - p.probeCap) from rfl, hpre,
      List.drop_append_of_le_length (by rw [← hpre, hlen]; omega)]
    exact List.mem_append_right _ (List.mem_singleton_self x)
  obtain ⟨e, he⟩ := peerEdge_isSome p now hxm hv
  have hwas : (edgeLookup (freshEdges p.adaptTime st.blueRef st.edges) cfg.sender j).isSome
      = false := by
    cases hlu : edgeLookup (freshEdges p.adaptTime st.blueRef st.edges) cfg.sender j with
    | none => rfl
    | some _ => simp [hlu] at hnotReady
  dsimp only [res]
  unfold receivePong
  have hupd : Function.update st.probes j xs j = xs := Function.update_self ..
  simp only [↓reduceIte, hwas, Bool.not_false]
  change (match peerEdge p now (Function.update st.probes j xs j) with
    | some e => (_, [(j, Msg.sync (syncFor cfg p _ j))])
    | none => (_, [])).2 = _
  rw [hupd, he]

/-- **All-host 1-RTT bootstrap readiness tail (`bootstrap_ready_all_hosts_fail_le`):**
over a short bootstrap window `T_boot = 2 * K * Δ` (`a + 2 * K * Δ ≤ t₀`, within the first
`adaptTime / 3` rather than waiting `2 * adaptTime / 3`), union-bounds
`AlgorithmClockAndDevice.streaming_algo_bootstrap_ready_le` over every non-sender host
`j ≠ m.sender`. -/
theorem bootstrap_ready_all_hosts_fail_le [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw H R} {Wd : Ω → World H R} {θ M : ℝ}
    (hD : Prior m f P D) (hpart_meas : ∀ o p, AEMeasurable (fun ω => (D ω).part o p) P)
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1)
    {qS qJ : H → ℤ → ℕ} (hqS : ∀ j, Function.Injective (qS j))
    (hqJ : ∀ j, Function.Injective (qJ j))
    {p : ProtocolParams ℝ} (htick : 0 < p.tick) (hlag : 0 ≤ p.maxReplyLag)
    (hfl : 0 < p.rttFloor) (hA : 0 ≤ p.adaptTime) (a : ℝ) {Δ ε t₀ : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hfit : ∀ j, j ≠ m.sender →
      PairFits f m.sender j ε (Δ - p.tick / (1 - (Real.exp m.clockTolerance - 1))))
    (K n r : ℕ) {β S : ℝ} (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ)
    {redraw : H → Fin 6 → Bool}
    (hlev1 : ∀ j, j ≠ m.sender → ∀ c, redraw j c = false →
      pairLevelLaw f m.sender j c (Set.Iic (ε / 8)) = 1)
    (hend : a + 2 * K * Δ ≤ t₀)
    (hwin : (1 + (Real.exp m.clockTolerance - 1)) * (t₀ - (a + Δ)) ≤ p.adaptTime / 3) :
    P {ω | ¬ ∀ j, j ≠ m.sender → ∀ ws,
        RecordedProbes (D ω) f ((Wd ω).clock m.sender) m.sender j p (qS j) (qJ j) t₀ ws →
        (∀ x ∈ ws, ((Wd ω).clock m.sender).read t₀ - 2 * p.adaptTime / 3
          ≤ ((Wd ω).clock m.sender).read x.sendI) →
        ∃ e, peerEdge p (((Wd ω).clock m.sender).read t₀)
              (ws.map (probeToEdgeObs ((Wd ω).clock m.sender) ((Wd ω).clock j))) = some e
          ∧ e.slope = 0 ∧ 0 < e.minRtt}
      ≤ ∑ j ∈ Finset.univ.filter (fun j : H => j ≠ m.sender),
          quietTailOn f m.sender j θ M β S Δ ε K n r (redraw j) := by
  let bad : H → Set Ω := fun j =>
    {ω | ¬ ∀ ws,
      RecordedProbes (D ω) f ((Wd ω).clock m.sender) m.sender j p (qS j) (qJ j) t₀ ws →
      (∀ x ∈ ws, ((Wd ω).clock m.sender).read t₀ - 2 * p.adaptTime / 3
        ≤ ((Wd ω).clock m.sender).read x.sendI) →
      ∃ e, peerEdge p (((Wd ω).clock m.sender).read t₀)
            (ws.map (probeToEdgeObs ((Wd ω).clock m.sender) ((Wd ω).clock j))) = some e
        ∧ e.slope = 0 ∧ 0 < e.minRtt}
  have hsub_u : {ω | ¬ ∀ j, j ≠ m.sender → ∀ ws,
      RecordedProbes (D ω) f ((Wd ω).clock m.sender) m.sender j p (qS j) (qJ j) t₀ ws →
      (∀ x ∈ ws, ((Wd ω).clock m.sender).read t₀ - 2 * p.adaptTime / 3
        ≤ ((Wd ω).clock m.sender).read x.sendI) →
      ∃ e, peerEdge p (((Wd ω).clock m.sender).read t₀)
            (ws.map (probeToEdgeObs ((Wd ω).clock m.sender) ((Wd ω).clock j))) = some e
        ∧ e.slope = 0 ∧ 0 < e.minRtt}
      ⊆ ⋃ j ∈ Finset.univ.filter (fun j : H => j ≠ m.sender), bad j := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hno
    exact hω fun j hj => not_not.mp (hno j hj)
  refine (measure_mono hsub_u).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine Finset.sum_le_sum fun j hj => ?_
  have hij : m.sender ≠ j := Ne.symm (Finset.mem_filter.mp hj).2
  exact streaming_algo_bootstrap_ready_le hD hpart_meas hsub hst hsubS hstS hsubC hstC hW
    hκ hij (hqS j) (hqJ j) htick hlag hfl hA a hΔ hε (hfit j (Ne.symm hij)) K n r hβ hnK
    (hlev1 j (Ne.symm hij)) hend hwin

end StartupReadiness

section StartupCostCeilings

variable {H : Type} {R : ℕ}

private theorem asb_exists_capture_ge {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (hd : d.Regular f) (T : Time) :
    ∃ n, T ≤ w.source.capture n := by
  have hdt : 0 < Real.exp (-m.clockTolerance) / m.rate :=
    div_pos (Real.exp_pos _) m.rate_pos
  refine ⟨⌈max 0 ((T - w.source.capture 0) / (Real.exp (-m.clockTolerance) / m.rate))⌉₊, ?_⟩
  set N := ⌈max 0 ((T - w.source.capture 0) / (Real.exp (-m.clockTolerance) / m.rate))⌉₊
  have hbd := (devices_captured_sub_bounds hw hd (Nat.cast_nonneg (α := ℝ) N)).1
  have hcapN : w.captured (N : ℝ) = w.source.capture N := by
    unfold World.captured; rw [Nat.floor_natCast]; simp
  have hcap0 : w.captured (0 : ℝ) = w.source.capture 0 := by
    unfold World.captured; simp
  rw [hcapN, hcap0, sub_zero] at hbd
  have hc : (T - w.source.capture 0) / (Real.exp (-m.clockTolerance) / m.rate) ≤ (N : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  linarith [(div_le_iff₀ hdt).mp hc]

/-- **Exact aligned frame-span bound (`devices_alignedFrameSpan_le`):** on any regular draw,
the total capture duration of frames captured in `[t₀, t₀ + t)` is at most
`t + Real.exp m.clockTolerance / m.rate` (at most one frame period beyond `t`). -/
theorem devices_alignedFrameSpan_le {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (hd : d.Regular f) (t₀ t : Time) :
    alignedFrameSpan w t₀ t ≤ ENNReal.ofReal (t + Real.exp m.clockTolerance / m.rate) := by
  classical
  set a := Nat.find (asb_exists_capture_ge hw hd t₀)
  set b := Nat.find (asb_exists_capture_ge hw hd (t₀ + t))
  have hlt_iff : ∀ T n, w.source.capture n < T ↔
      n < Nat.find (asb_exists_capture_ge hw hd T) := fun T n => by
    constructor
    · intro hlt
      by_contra hge
      have h1 := Nat.find_spec (asb_exists_capture_ge hw hd T)
      have h2 := w.source.capture_strictMono.monotone (not_lt.mp hge)
      linarith
    · intro hlt; exact not_le.mp (Nat.find_min (asb_exists_capture_ge hw hd T) hlt)
  have htsum : alignedFrameSpan w t₀ t
      = ∑ n ∈ Finset.Ico a b,
          ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
    unfold alignedFrameSpan alignedFrameAccrued World.accruedFrames World.framesFrom
    rw [tsum_eq_sum (s := Finset.Ico a b) fun n hn => by
      split_ifs with h1 h2
      · exfalso
        exact hn (Finset.mem_Ico.mpr
          ⟨not_lt.mp (mt (hlt_iff t₀ n).mpr (not_lt.mpr h2)), (hlt_iff (t₀ + t) n).mp h1⟩)
      · simp
      · rfl]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hn
    have h1 : w.source.capture n < t₀ + t := (hlt_iff (t₀ + t) n).mpr hb
    have h2 : t₀ ≤ w.source.capture n := not_lt.mp (mt (hlt_iff t₀ n).mp (not_lt.mpr ha))
    simp [h1, h2]
  rw [htsum]
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty]; exact zero_le
  · have hnn : ∀ n ∈ Finset.Ico a b, 0 ≤ w.source.capture (n + 1) - w.source.capture n :=
      fun n _ => sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    have htel : ∑ n ∈ Finset.Ico a b, (w.source.capture (n + 1) - w.source.capture n)
        = w.source.capture b - w.source.capture a :=
      Finset.sum_Ico_sub (f := w.source.capture) hab.le
    rw [htel]
    refine ENNReal.ofReal_le_ofReal ?_
    have ha_ge : t₀ ≤ w.source.capture a := Nat.find_spec (asb_exists_capture_ge hw hd t₀)
    have hbm1 : b - 1 < b := Nat.sub_lt (Nat.zero_lt_of_lt hab) Nat.one_pos
    have hb_lt : w.source.capture (b - 1) < t₀ + t := (hlt_iff (t₀ + t) (b - 1)).mpr hbm1
    have hstep := (devices_capture_succ_bounds hw hd (b - 1)).2
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hab))] at hstep
    linarith

/-- **Exact aligned output-sample count bound (`devices_outIndexBefore_sub_le`):** on any
regular draw, speaker `r` emits at most `m.rate * Real.exp m.clockTolerance * t + 1` output
samples in `[t₀, t₀ + t)`. -/
theorem devices_outIndexBefore_sub_le {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R) (t₀ : Time) {t : Time} (ht : 0 ≤ t) :
    ((outIndexBefore hw hd r (t₀ + t) - outIndexBefore hw hd r t₀ : ℕ) : ℝ)
      ≤ m.rate * Real.exp m.clockTolerance * t + 1 := by
  set a := outIndexBefore hw hd r t₀
  set b := outIndexBefore hw hd r (t₀ + t)
  by_cases hba : b ≤ a + 1
  · have hle1 : b - a ≤ 1 := by omega
    have h1 : ((b - a : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hle1
    have hnn : 0 ≤ m.rate * Real.exp m.clockTolerance * t :=
      mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) ht
    linarith
  · have hab : a + 1 < b := lt_of_not_ge hba
    have ha_ge : t₀ ≤ (w.speaker r).out a :=
      not_lt.mp (mt (out_lt_iff_lt_outIndexBefore hw hd r t₀ a).mp (lt_irrefl a))
    have hb_lt : (w.speaker r).out (b - 1) < t₀ + t :=
      (out_lt_iff_lt_outIndexBefore hw hd r (t₀ + t) (b - 1)).mpr (by omega)
    have hsub_ge : ((b - 1 - a : ℕ) : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)
        ≤ (w.speaker r).out (b - 1) - (w.speaker r).out a :=
      (devices_out_sub_bounds hw hd r (by omega : a ≤ b - 1)).1
    have hlt : ((b - 1 - a : ℕ) : ℝ) * (Real.exp (-m.clockTolerance) / m.rate) < t := by linarith
    have hmul := mul_lt_mul_of_pos_right hlt (mul_pos m.rate_pos (Real.exp_pos m.clockTolerance))
    have hcancel : (Real.exp (-m.clockTolerance) / m.rate)
        * (m.rate * Real.exp m.clockTolerance) = 1 := by
      rw [div_mul_eq_mul_div, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one, div_self m.rate_pos.ne']
    rw [mul_assoc, hcancel, mul_one] at hmul
    have hnat : b - a = (b - 1 - a) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one]
    linarith

/-- Per-second output cost rate during pure startup silence:
`c.missed * m.rate * exp m.clockTolerance`. -/
def startupSilenceRate (m : Told H R) (c : Weights) : ℝ :=
  (c.missed : ℝ) * m.rate * Real.exp m.clockTolerance

/-- `startupSilenceRate` is bounded by `c.missed * m.rate * exp (2 * m.clockTolerance)`. -/
theorem startupSilenceRate_le_exp2 (m : Told H R) (c : Weights) :
    startupSilenceRate m c ≤ (c.missed : ℝ) * m.rate * Real.exp (2 * m.clockTolerance) := by
  unfold startupSilenceRate
  have hexp : Real.exp m.clockTolerance ≤ Real.exp (2 * m.clockTolerance) :=
    Real.exp_le_exp.mpr (by linarith [m.clockTolerance_nonneg])
  exact mul_le_mul_of_nonneg_left hexp (mul_nonneg c.missed.coe_nonneg m.rate_pos.le)

/-- Constant boundary intercept during pure startup silence: `c.missed`. -/
def startupSilenceIntercept (c : Weights) : ℝ := (c.missed : ℝ)

/-- **Exact startup silence output ceiling (`alignedOutputAccrued_muted_le`):** whenever every
speaker is muted on `[t₀, t₀ + t)`, roughness and discontinuity costs vanish identically on
`[t₀, t₀ + t)`, and `alignedOutputAccrued ≤ startupSilenceRate m c * t + c.missed`. -/
theorem alignedOutputAccrued_muted_le (hR : 0 < R) {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (hd : d.Regular f) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) (t₀ : Time) {t : Time} (ht : 0 ≤ t)
    (hmute : ∀ r k, t₀ ≤ (w.speaker r).out k → (w.speaker r).out k < t₀ + t → plays r k = none) :
    alignedOutputAccrued w plays c t₀ t
      ≤ ENNReal.ofReal (startupSilenceRate m c * t + startupSilenceIntercept c) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.ne'
  have hrough0 : w.accruedOutputs (w.outputsFrom t₀ (w.roughnessCost plays)) (t₀ + t) = 0 := by
    unfold World.accruedOutputs World.outputsFrom
    have h0 : ∀ r, (∑' k, if (w.speaker r).out k < t₀ + t then
        if t₀ ≤ (w.speaker r).out k then w.roughnessCost plays r k else 0 else 0) = 0 := fun r => by
      refine tsum_eq_zero_iff.mpr fun k => ?_
      split_ifs with h1 h2
      · unfold World.roughnessCost World.speed
        simp [hmute r k h2 h1]
      · rfl
      · rfl
    simp [h0]
  have hdisc0 : w.accruedOutputs
      (w.outputsFrom t₀ fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) (t₀ + t) = 0 := by
    unfold World.accruedOutputs World.outputsFrom
    have h0 : ∀ r, (∑' k, if (w.speaker r).out k < t₀ + t then
        if t₀ ≤ (w.speaker r).out k then (discontinuityAt (plays r) k : ℝ≥0∞) else 0 else 0)
        = 0 := fun r => by
      refine tsum_eq_zero_iff.mpr fun k => ?_
      split_ifs with h1 h2
      · simp [discontinuityAt, hmute r k h2 h1]
      · rfl
      · rfl
    simp [h0]
  have hmiss : w.accruedOutputs
      (w.outputsFrom t₀ fun r k => (missedAt (plays r) k : ℝ≥0∞)) (t₀ + t)
      ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * t + 1) := by
    unfold World.accruedOutputs World.outputsFrom
    have hper : ∀ r : Fin R, (∑' k, if (w.speaker r).out k < t₀ + t then
        if t₀ ≤ (w.speaker r).out k then (missedAt (plays r) k : ℝ≥0∞) else 0 else 0)
        ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * t + 1) := fun r => by
      set a := outIndexBefore hw hd r t₀
      set b := outIndexBefore hw hd r (t₀ + t)
      rw [tsum_eq_sum (s := Finset.Ico a b) fun k hk => by
        split_ifs with h1 h2
        · exfalso
          exact hk (Finset.mem_Ico.mpr
            ⟨not_lt.mp (mt (out_lt_iff_lt_outIndexBefore hw hd r t₀ k).mpr (not_lt.mpr h2)),
             (out_lt_iff_lt_outIndexBefore hw hd r (t₀ + t) k).mp h1⟩)
        · rfl
        · rfl]
      have hsum : ∑ k ∈ Finset.Ico a b, (if (w.speaker r).out k < t₀ + t then
          if t₀ ≤ (w.speaker r).out k then (missedAt (plays r) k : ℝ≥0∞) else 0 else 0)
          = ((b - a : ℕ) : ℝ≥0∞) := by
        calc ∑ k ∈ Finset.Ico a b, _
            = ∑ _k ∈ Finset.Ico a b, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun k hk => by
                obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hk
                have h1 := (out_lt_iff_lt_outIndexBefore hw hd r (t₀ + t) k).mpr hb
                have h2 := not_lt.mp (mt (out_lt_iff_lt_outIndexBefore hw hd r t₀ k).mp
                  (not_lt.mpr ha))
                simp [h1, h2, missedAt, hmute r k h2 h1]
          _ = ((b - a : ℕ) : ℝ≥0∞) := by simp
      rw [hsum, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (devices_outIndexBefore_sub_le hw hd r t₀ ht)
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
            ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * t + 1) :=
          mul_le_mul_right (Finset.sum_le_sum fun r _ => hper r) _
      _ = ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * t + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel hRne (ENNReal.natCast_ne_top R), one_mul]
  unfold alignedOutputAccrued
  rw [hrough0, hdisc0, mul_zero, mul_zero, zero_add, add_zero]
  refine (mul_le_mul_right hmiss _).trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.missed.coe_nonneg]
  congr 1
  unfold startupSilenceRate startupSilenceIntercept; ring

/-- Deterministic `ageBounded` latency deviation cap during startup (or any rare bad frame)
for `adaptiveCodedSolutionOfTold` with reference age at most `Δ_ref`. -/
def startupLatencyCap (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ_ref : ℝ) : ℝ :=
  Δ_ref + ((paramsOfTold m la c u adaptTime).maxLat + 1) * Real.exp m.clockTolerance
    + (1 + u) * (Real.exp m.clockTolerance / m.rate)

/-- Per-second frame-cost ceiling under `startupLatencyCap`. -/
def startupFrameRate (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ_ref : ℝ) : ℝ :=
  let η := startupLatencyCap m la c u adaptTime Δ_ref
  coupledObj R c m.targetLatency (fun _ _ => 0) (fun _ => 0)
    + (c.sync : ℝ) * (4 * η ^ 2) + (c.latency : ℝ) * η
    + (c.tracking : ℝ) * (2 * m.targetLatency * η + η ^ 2)

/-- Worst-case per-output-sample cost during startup (either muted with jump-drop `ΔL` or
active with fallback roughness `badSampleRoughness m u`). -/
def startupOutputSampleCost (m : Told H R) (c : Weights) (u ΔL : ℝ) : ℝ :=
  max ((c.missed : ℝ) * (2 * Real.exp (2 * m.clockTolerance)
        + m.rate * Real.exp m.clockTolerance * ΔL) + (c.discontinuities : ℝ))
    ((c.roughness : ℝ) * badSampleRoughness m u)

/-- Total worst-case startup cost rate per second for `adaptiveCodedSolutionOfTold` over
`(0, T_boot]` (covers muted startup, 1-RTT transition, and active playback seamlessly). -/
def startupCostRate (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ_ref : ℝ) : ℝ :=
  let ΔL := Δ_ref + ((paramsOfTold m la c u adaptTime).maxLat + 1) * Real.exp m.clockTolerance
  startupFrameRate m la c u adaptTime Δ_ref
    + startupOutputSampleCost m c u ΔL * (m.rate * Real.exp m.clockTolerance)

/-- Constant boundary intercept for the startup window `[t₀, t₀ + t)`. -/
def startupCostIntercept (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ_ref : ℝ)
    (W_boot : ℕ) : ℝ :=
  let ΔL := Δ_ref + ((paramsOfTold m la c u adaptTime).maxLat + 1) * Real.exp m.clockTolerance
  startupFrameRate m la c u adaptTime Δ_ref * (Real.exp m.clockTolerance / m.rate)
    + startupOutputSampleCost m c u ΔL
    + (c.missed : ℝ) * (W_boot : ℝ) + (c.discontinuities : ℝ)

private theorem asb_startupLatencyCap_nonneg (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ_ref : ℝ) (hu0 : 0 ≤ u) (hΔ : 0 ≤ Δ_ref) :
    0 ≤ startupLatencyCap m la c u adaptTime Δ_ref := by
  unfold startupLatencyCap
  have hmax : 10 ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
  have := m.rate_pos.le; have := (Real.exp_pos m.clockTolerance).le
  positivity

private theorem asb_startupFrameRate_nonneg (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ_ref : ℝ) (hu0 : 0 ≤ u) (hΔ : 0 ≤ Δ_ref) :
    0 ≤ startupFrameRate m la c u adaptTime Δ_ref := by
  unfold startupFrameRate
  have hη := asb_startupLatencyCap_nonneg m la c u adaptTime Δ_ref hu0 hΔ
  have hobj : 0 ≤ coupledObj R c m.targetLatency (fun _ _ => 0) (fun _ => 0) :=
    coupledObj_zero_nonneg c m.targetLatency _ fun _ => le_rfl
  have := c.sync.coe_nonneg; have := c.latency.coe_nonneg; have := c.tracking.coe_nonneg
  have := m.targetLatency_nonneg; positivity

private theorem asb_startupOutputSampleCost_nonneg (m : Told H R) (c : Weights) (u ΔL : ℝ) :
    0 ≤ startupOutputSampleCost m c u ΔL := by
  unfold startupOutputSampleCost badSampleRoughness
  refine le_trans ?_ (le_max_right _ _)
  have := c.roughness.coe_nonneg; have := m.rate_pos.le
  have := (Real.exp_pos m.clockTolerance).le; positivity

private theorem asb_framePerturb_zero_le (hR : 0 < R) (m : Told H R) (c : Weights) (η : ℝ)
    (n : ℕ) :
    framePerturb c (fun _ : Fin R => (0 : ℝ)) m.targetLatency (fun _ _ => η) n
      ≤ (c.sync : ℝ) * (4 * η ^ 2) + (c.latency : ℝ) * η
        + (c.tracking : ℝ) * (2 * m.targetLatency * η + η ^ 2) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  unfold framePerturb syncPerturb
  have hsync : ((R : ℝ) ^ 2)⁻¹
        * ∑ _p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
            (2 * |(0 : ℝ) - 0| * (η + η) + (η + η) ^ 2)
      ≤ 4 * η ^ 2 := by
    have hcard : ((Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)).card : ℝ)
        ≤ (R : ℝ) ^ 2 := by
      have hle : (Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)).card
          ≤ (Finset.univ : Finset (Fin R × Fin R)).card := Finset.card_filter_le _ _
      have hprod : (Finset.univ : Finset (Fin R × Fin R)).card = R * R := by
        simp [Fintype.card_prod]
      rw [hprod] at hle
      have hcast : ((Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)).card : ℝ)
          ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast hle
      simpa [sq] using hcast
    simp only [sub_self, abs_zero, mul_zero, zero_mul, zero_add, Finset.sum_const, nsmul_eq_mul]
    rw [show (η + η) ^ 2 = 4 * η ^ 2 by ring, inv_mul_le_iff₀ (sq_pos_of_pos hRpos)]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsum : (R : ℝ)⁻¹ * ∑ _r : Fin R, ((c.latency : ℝ) * η
        + (c.tracking : ℝ) * (2 * |(0 : ℝ) - m.targetLatency| * η + η ^ 2))
      = (c.latency : ℝ) * η + (c.tracking : ℝ) * (2 * m.targetLatency * η + η ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hRpos.ne', one_mul, zero_sub, abs_neg, abs_of_nonneg m.targetLatency_nonneg]
  rw [hsum]
  have h1 := mul_le_mul_of_nonneg_left hsync c.sync.coe_nonneg
  linarith

/-- **Unconditional startup frame-cost ceiling
(`adaptiveCodedSolutionOfTold_startup_frameCost_le`):**
for `adaptiveCodedSolutionOfTold` on any regular draw with reference age at most `Δ_ref`,
the weighted sync + latency + tracking cost accrued over `[t₀, t₀ + t)` is at most
`startupFrameRate * (t + exp κ / m.rate)`. -/
theorem adaptiveCodedSolutionOfTold_startup_frameCost_le [DecidableEq H] (hR : 0 < R)
    {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u adaptTime Δ_ref : ℝ} (hu0 : 0 ≤ u) (hΔ : 0 ≤ Δ_ref) (t₀ t : Time)
    (href_age : ∀ r k x b n_step ref refRead tgt,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      k ∈ (w.speaker r).block b →
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).askedNext r = b →
      earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.key w)
        (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.due)
        = some (.asked r b) →
      (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (w.host r) n_step).capRef = some (ref, refRead, tgt) →
      (w.speaker r).out k - w.source.capture ref ≤ Δ_ref) :
    let σ := adaptiveCodedSolutionOfTold m la c u adaptTime
    (c.sync : ℝ≥0∞) * alignedFrameAccrued w (w.syncCost (σ.plays w la)) t₀ t
        + c.latency * alignedFrameAccrued w (w.latencyCost (σ.plays w la)) t₀ t
        + c.tracking * alignedFrameAccrued w (w.trackingCost (σ.plays w la)) t₀ t
      ≤ ENNReal.ofReal (startupFrameRate m la c u adaptTime Δ_ref
          * (t + Real.exp m.clockTolerance / m.rate)) := by
  intro σ
  set η := startupLatencyCap m la c u adaptTime Δ_ref
  have hη0 : 0 ≤ η := asb_startupLatencyCap_nonneg m la c u adaptTime Δ_ref hu0 hΔ
  have hlat : LatencyWithinFrom w (σ.plays w la) t₀ (fun _ => 0) (fun _ _ => η) := by
    intro r n l _ hl
    have hstep := adaptiveCodedSolutionOfTold_withinStep m la c hu0 adaptTime w la
    obtain ⟨k, x, y, hx, -, -, -, -, -, hfl_diff⟩ :=
      abs_latency_sub_sampleLatency_le hw hd _ hu0 hstep hl
    obtain ⟨hs0, b, n_step, ref, refRead, tgt, hk, hb, he, hcapRef, hs_le⟩ :=
      adaptiveCodedSolution_sampleLatency_age_le hw hd la c u adaptTime hx
    have hage := href_age r k x b n_step ref refRead tgt hx hk hb he hcapRef
    have hl_lo : -((1 + u) * (Real.exp m.clockTolerance / m.rate)) ≤ l := by
      linarith [(abs_le.mp hfl_diff).1]
    have hl_hi : l ≤ η := by dsimp only [η, startupLatencyCap]; linarith [(abs_le.mp hfl_diff).2]
    have hneg_le : -η ≤ -((1 + u) * (Real.exp m.clockTolerance / m.rate)) := by
      dsimp only [η, startupLatencyCap]
      have hmax : 10 ≤ (paramsOfTold m la c u adaptTime).maxLat :=
        deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
      have := (Real.exp_pos m.clockTolerance).le; nlinarith
    rw [sub_zero]
    exact abs_le.mpr ⟨by linarith, hl_hi⟩
  have hfa := frameCost_aligned_le hR c hlat (fun _ => le_rfl) (fun _ _ => hη0)
    (fun n _ => hw.target_eq n) t
  have hfp_le : alignedFrameAccrued w
        (fun n => ENNReal.ofReal (framePerturb c (fun _ : Fin R => (0 : ℝ))
          m.targetLatency (fun (_ : Fin R) (_ : ℕ) => η) n)) t₀ t
      ≤ ENNReal.ofReal ((c.sync : ℝ) * (4 * η ^ 2) + (c.latency : ℝ) * η
          + (c.tracking : ℝ) * (2 * m.targetLatency * η + η ^ 2)) * alignedFrameSpan w t₀ t := by
    unfold alignedFrameSpan alignedFrameAccrued
    rw [← accruedFrames_const_mul]
    refine accruedFrames_mono w (fun n => ?_) (t₀ + t)
    unfold World.framesFrom
    split_ifs
    · rw [mul_one]; exact ENNReal.ofReal_le_ofReal (asb_framePerturb_zero_le hR m c η n)
    · rw [mul_zero]
  have hobj0 : 0 ≤ coupledObj R c m.targetLatency (fun _ _ => 0) (fun _ => 0) :=
    coupledObj_zero_nonneg c m.targetLatency _ fun _ => le_rfl
  have hfp0 : 0 ≤ (c.sync : ℝ) * (4 * η ^ 2) + (c.latency : ℝ) * η
      + (c.tracking : ℝ) * (2 * m.targetLatency * η + η ^ 2) := by
    have := c.sync.coe_nonneg; have := c.latency.coe_nonneg; have := c.tracking.coe_nonneg
    have := m.targetLatency_nonneg; positivity
  have hspan_le := devices_alignedFrameSpan_le hw hd t₀ t
  calc _ ≤ ENNReal.ofReal (coupledObj R c m.targetLatency (fun _ _ => 0) (fun _ => 0))
            * alignedFrameSpan w t₀ t
          + ENNReal.ofReal ((c.sync : ℝ) * (4 * η ^ 2) + (c.latency : ℝ) * η
              + (c.tracking : ℝ) * (2 * m.targetLatency * η + η ^ 2))
            * alignedFrameSpan w t₀ t := hfa.trans (add_le_add le_rfl hfp_le)
    _ = ENNReal.ofReal (startupFrameRate m la c u adaptTime Δ_ref) * alignedFrameSpan w t₀ t := by
          rw [← add_mul, ← ENNReal.ofReal_add hobj0 hfp0]
          congr 2; unfold startupFrameRate; dsimp only [η]; ring
    _ ≤ ENNReal.ofReal (startupFrameRate m la c u adaptTime Δ_ref)
          * ENNReal.ofReal (t + Real.exp m.clockTolerance / m.rate) :=
          mul_le_mul_right hspan_le _
    _ = ENNReal.ofReal (startupFrameRate m la c u adaptTime Δ_ref
          * (t + Real.exp m.clockTolerance / m.rate)) :=
          (ENNReal.ofReal_mul (asb_startupFrameRate_nonneg m la c u adaptTime Δ_ref hu0 hΔ)).symm

/-- **Complete pathwise startup-window cost bound
(`adaptiveCodedSolutionOfTold_startup_accrued_le`):**
for `adaptiveCodedSolutionOfTold` on any regular draw with reference age at most `Δ_ref` and
initial cross-boundary jump `windowFirstMiss ≤ W_boot` (`W_boot = 0` at stream start via
`windowFirstMiss_zero`), the full 6-term `alignedAccruedCost` over `[t₀, t₀ + t)` satisfies
`alignedAccruedCost ≤ ENNReal.ofReal (startupCostRate * t + startupCostIntercept)` for every
`t ≥ 0` — whether muted, transitioning at 1 RTT, or playing. -/
theorem adaptiveCodedSolutionOfTold_startup_accrued_le [DecidableEq H] (hR : 0 < R)
    {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u adaptTime Δ_ref : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hΔ : 0 ≤ Δ_ref)
    (t₀ : Time) {t : Time} (ht : 0 ≤ t) (W_boot : ℕ)
    (hW : ∀ r, windowFirstMiss
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r)
      (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t)) ≤ W_boot)
    (href_age : ∀ r k x b n_step ref refRead tgt,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      k ∈ (w.speaker r).block b →
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).askedNext r = b →
      earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.key w)
        (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.due)
        = some (.asked r b) →
      (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (w.host r) n_step).capRef = some (ref, refRead, tgt) →
      (w.speaker r).out k - w.source.capture ref ≤ Δ_ref) :
    let σ := adaptiveCodedSolutionOfTold m la c u adaptTime
    w.alignedAccruedCost (σ.plays w la) c t₀ t
      ≤ ENNReal.ofReal (startupCostRate m la c u adaptTime Δ_ref * t
          + startupCostIntercept m la c u adaptTime Δ_ref W_boot) := by
  classical
  intro σ
  set p := paramsOfTold m la c u adaptTime
  set ΔL := Δ_ref + (p.maxLat + 1) * Real.exp m.clockTolerance
  have hΔL : 0 ≤ ΔL := by
    have hmax : 10 ≤ p.maxLat := deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
    have := (Real.exp_pos m.clockTolerance).le; positivity
  have hdrop : ∀ r j k x y, j + 1 < k → σ.plays w la r j = some x → σ.plays w la r k = some y →
      (∀ i, j < i → i < k → σ.plays w la r i = none) →
      ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y) ≤ ΔL := by
    intro r j k x y _ hx hy _
    obtain ⟨-, b₁, n₁, ref₁, refRead₁, tgt₁, hk₁, hb₁, he₁, hcap₁, hs₁⟩ :=
      adaptiveCodedSolution_sampleLatency_age_le hw hd la c u adaptTime hx
    obtain ⟨hs₂0, -⟩ := adaptiveCodedSolution_sampleLatency_age_le hw hd la c u adaptTime hy
    have hage₁ := href_age r j x b₁ n₁ ref₁ refRead₁ tgt₁ hx hk₁ hb₁ he₁ hcap₁
    dsimp only [ΔL]; linarith
  let M_cnt : Fin R → ℕ := fun r =>
    ((Finset.Ico (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t))).filter
      fun k => σ.plays w la r k = none).card
  let B_cnt : Fin R → ℕ := fun r =>
    ((Finset.Ico (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t))).filter
      fun k => ¬ False ∧ (σ.plays w la r k).isSome).card
  have hpkg := adaptiveCodedSolution_epoch_playout_bounds hR hw hd la c adaptTime
    (Good := fun _ _ => False) (BadSample := fun r k => σ.plays w la r k = none)
    (GoodFrame := fun _ _ => False) (MissCap := fun _ => ∅)
    (u := u) (Δ_good := 0) (ΔL := ΔL) (α := 1) (ρ := 0) (η_good := 0)
    (Δ_ref := Δ_ref) (L_max := 0) hu0 hu1 hΔL zero_lt_one (fun _ k => (k : ℝ))
    (fun _ k₁ k₂ hle => by rw [one_mul, Nat.cast_sub hle]) hdrop (fun _ _ h => False.elim h)
    t₀ t 1 (fun _ _ => 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun _ _ _ _ _ _ _ _ h => False.elim h) href_age
    (fun _ _ _ hnone hnot => False.elim (hnot hnone))
    (B_bad := M_cnt) (B_cnt := B_cnt) (G_cnt := fun _ => 0) (W_cnt := fun _ => W_boot)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun r => by simp) hW
  have hout := hpkg.1
  simp only [Finset.card_empty, mul_zero, add_zero, Nat.cast_zero] at hout
  have hout_le : alignedOutputAccrued w (σ.plays w la) c t₀ t
      ≤ ENNReal.ofReal (startupOutputSampleCost m c u ΔL
            * (m.rate * Real.exp m.clockTolerance * t + 1)
          + (c.missed : ℝ) * (W_boot : ℝ) + (c.discontinuities : ℝ)) := by
    refine hout.trans (ENNReal.ofReal_le_ofReal ?_)
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hper : ∀ r : Fin R,
        (((c.missed : ℝ) * (2 * Real.exp (2 * m.clockTolerance)
              + m.rate * Real.exp m.clockTolerance * ΔL) + (c.discontinuities : ℝ))
              * (M_cnt r : ℝ)
            + (c.roughness : ℝ) * badSampleRoughness m u * (B_cnt r : ℝ)
            + (c.missed : ℝ) * (W_boot : ℝ) + (c.discontinuities : ℝ))
          ≤ startupOutputSampleCost m c u ΔL * (m.rate * Real.exp m.clockTolerance * t + 1)
            + (c.missed : ℝ) * (W_boot : ℝ) + (c.discontinuities : ℝ) := fun r => by
      have hcard_sum : M_cnt r + B_cnt r
          = (Finset.Ico (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t))).card := by
        dsimp only [M_cnt, B_cnt]
        have hrew : (Finset.Ico (outIndexBefore hw hd r t₀)
              (outIndexBefore hw hd r (t₀ + t))).filter
            (fun k => ¬ False ∧ (σ.plays w la r k).isSome)
            = (Finset.Ico (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t))).filter
              (fun k => ¬ (σ.plays w la r k = none)) := by
          ext k; simp [Option.isSome_iff_ne_none]
        rw [hrew, Finset.card_filter_add_card_filter_not]
      have hsum_le : (M_cnt r : ℝ) + (B_cnt r : ℝ)
          ≤ m.rate * Real.exp m.clockTolerance * t + 1 := by
        have h1 : ((M_cnt r + B_cnt r : ℕ) : ℝ)
            = ((outIndexBefore hw hd r (t₀ + t) - outIndexBefore hw hd r t₀ : ℕ) : ℝ) := by
          rw [hcard_sum, Nat.card_Ico]
        rw [← Nat.cast_add, h1]
        exact devices_outIndexBefore_sub_le hw hd r t₀ ht
      have hC1 : (c.missed : ℝ) * (2 * Real.exp (2 * m.clockTolerance)
              + m.rate * Real.exp m.clockTolerance * ΔL) + (c.discontinuities : ℝ)
          ≤ startupOutputSampleCost m c u ΔL := le_max_left _ _
      have hC2 : (c.roughness : ℝ) * badSampleRoughness m u
          ≤ startupOutputSampleCost m c u ΔL := le_max_right _ _
      have hS0 := asb_startupOutputSampleCost_nonneg m c u ΔL
      have hmb : ((c.missed : ℝ) * (2 * Real.exp (2 * m.clockTolerance)
              + m.rate * Real.exp m.clockTolerance * ΔL) + (c.discontinuities : ℝ)) * (M_cnt r : ℝ)
            + (c.roughness : ℝ) * badSampleRoughness m u * (B_cnt r : ℝ)
          ≤ startupOutputSampleCost m c u ΔL * ((M_cnt r : ℝ) + (B_cnt r : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hC1 (Nat.cast_nonneg (M_cnt r))
        have h2 := mul_le_mul_of_nonneg_right hC2 (Nat.cast_nonneg (B_cnt r))
        linarith
      have hmb2 := hmb.trans (mul_le_mul_of_nonneg_left hsum_le hS0)
      linarith
    calc (R : ℝ)⁻¹ * ∑ r : Fin R, _
        ≤ (R : ℝ)⁻¹ * ∑ _r : Fin R, (startupOutputSampleCost m c u ΔL
              * (m.rate * Real.exp m.clockTolerance * t + 1)
            + (c.missed : ℝ) * (W_boot : ℝ) + (c.discontinuities : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hper r) (inv_nonneg.mpr hRpos.le)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hRpos.ne', one_mul]
  have hfr := adaptiveCodedSolutionOfTold_startup_frameCost_le hR hw hd la c hu0 hΔ t₀ t href_age
  rw [alignedAccruedCost_eq]
  refine (add_le_add hfr hout_le).trans ?_
  have hf_nn : 0 ≤ startupFrameRate m la c u adaptTime Δ_ref
      * (t + Real.exp m.clockTolerance / m.rate) :=
    mul_nonneg (asb_startupFrameRate_nonneg m la c u adaptTime Δ_ref hu0 hΔ)
      (add_nonneg ht (div_nonneg (Real.exp_pos _).le m.rate_pos.le))
  have ho_nn : 0 ≤ startupOutputSampleCost m c u ΔL
        * (m.rate * Real.exp m.clockTolerance * t + 1)
      + (c.missed : ℝ) * (W_boot : ℝ) + (c.discontinuities : ℝ) := by
    have := asb_startupOutputSampleCost_nonneg m c u ΔL
    have := c.missed.coe_nonneg; have := c.discontinuities.coe_nonneg
    have := m.rate_pos.le; have := (Real.exp_pos m.clockTolerance).le; positivity
  rw [← ENNReal.ofReal_add hf_nn ho_nn]
  exact ENNReal.ofReal_le_ofReal (by
    unfold startupCostRate startupCostIntercept; dsimp only [ΔL, p]; ring_nf; exact le_rfl)

/-- **Sharper muted startup-window cost bound
(`adaptiveCodedSolutionOfTold_startup_muted_accrued_le`):**
during pure muting before the first 1-RTT `.sync` arrives, combines `alignedOutputAccrued_muted_le`
with `adaptiveCodedSolutionOfTold_startup_frameCost_le`, achieving the exact silence output rate
`startupSilenceRate m c = c.missed * m.rate * exp κ` with zero roughness or discontinuity cost. -/
theorem adaptiveCodedSolutionOfTold_startup_muted_accrued_le [DecidableEq H] (hR : 0 < R)
    {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (hd : d.Regular f) (la : ℕ+) (c : Weights)
    {u adaptTime Δ_ref : ℝ} (hu0 : 0 ≤ u) (hΔ : 0 ≤ Δ_ref) (t₀ : Time) {t : Time} (ht : 0 ≤ t)
    (hmute : ∀ r k, t₀ ≤ (w.speaker r).out k → (w.speaker r).out k < t₀ + t →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none)
    (href_age : ∀ r k x b n_step ref refRead tgt,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      k ∈ (w.speaker r).block b →
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).askedNext r = b →
      earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.key w)
        (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.due)
        = some (.asked r b) →
      (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (w.host r) n_step).capRef = some (ref, refRead, tgt) →
      (w.speaker r).out k - w.source.capture ref ≤ Δ_ref) :
    let σ := adaptiveCodedSolutionOfTold m la c u adaptTime
    w.alignedAccruedCost (σ.plays w la) c t₀ t
      ≤ ENNReal.ofReal ((startupFrameRate m la c u adaptTime Δ_ref + startupSilenceRate m c) * t
          + (startupFrameRate m la c u adaptTime Δ_ref * (Real.exp m.clockTolerance / m.rate)
            + startupSilenceIntercept c)) := by
  intro σ
  rw [alignedAccruedCost_eq]
  have hfr := adaptiveCodedSolutionOfTold_startup_frameCost_le hR hw hd la c hu0 hΔ t₀ t href_age
  have hout := alignedOutputAccrued_muted_le hR hw hd (σ.plays w la) c t₀ ht hmute
  have hf_nn : 0 ≤ startupFrameRate m la c u adaptTime Δ_ref
      * (t + Real.exp m.clockTolerance / m.rate) :=
    mul_nonneg (asb_startupFrameRate_nonneg m la c u adaptTime Δ_ref hu0 hΔ)
      (add_nonneg ht (div_nonneg (Real.exp_pos _).le m.rate_pos.le))
  have ho_nn : 0 ≤ startupSilenceRate m c * t + startupSilenceIntercept c := by
    unfold startupSilenceRate startupSilenceIntercept
    have := c.missed.coe_nonneg; have := m.rate_pos.le; have := (Real.exp_pos m.clockTolerance).le
    positivity
  refine (add_le_add hfr hout).trans ?_
  rw [← ENNReal.ofReal_add hf_nn ho_nn]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

end StartupCostCeilings

/-! ## Section 2 — Two-Phase Aligned-Restart Master Theorems -/

section TwoPhaseAlignedRestart

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- `alignedRenewalCost` of any coded solution equals `Restarts.alignedRestartExpectedCost` of
its uncoded equivalent `τ.toUncoded la`. -/
theorem alignedRenewalCost_coded_eq_toUncoded {Msg : Type} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {world : Ω → World H R} {tStart : Ω → Time}
    (τ : CodedSolution H R Msg) (la : ℕ+) (c : Weights) {lam : ℝ} (hlam : 0 < lam) :
    alignedRenewalCost lam P world (fun ω => τ.plays (world ω) la) tStart c
      = alignedRestartExpectedCost lam hlam P world tStart (τ.toUncoded la) la c := by
  unfold alignedRestartExpectedCost
  congr 1; funext ω; exact (τ.toUncoded_plays_eq (world ω) la).symm

/-- **General two-phase aligned Poisson-restart theorem for `adaptiveCodedSolutionOfTold`
(`adaptiveCodedSolutionOfTold_alignedRestart_twoPhase_le`):**
combines a short 1-RTT startup phase `(0, T_boot]` (rate `C_boot`, intercept `B_boot`) with
steady-state rate `C_ss` (intercept `B_ss`) on `(T_boot, ∞)` via
`alignedRenewalCost_le_of_expected_phases_intercept`, yielding BOTH the exact
exponential-mixture bound and the linear `C_ss + lam * (C_boot * T_boot + B_boot + B_ss)`
bound with `O(lam * T_boot)` startup penalty. -/
theorem adaptiveCodedSolutionOfTold_alignedRestart_twoPhase_le
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (world : Ω → World H R) (tStart : Ω → Time)
    {lam T_boot C_boot B_boot C_ss B_ss : ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T_boot) (hCb : 0 ≤ C_boot) (hBb : 0 ≤ B_boot)
    (hCs : 0 ≤ C_ss) (hBs : 0 ≤ B_ss)
    (hmeas : ∀ t, AEMeasurable (fun ω => (world ω).alignedAccruedCost
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c (tStart ω) t) P)
    (hboot : ∀ t, 0 < t → t ≤ T_boot →
      ∫⁻ ω, (world ω).alignedAccruedCost
          ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c (tStart ω) t ∂P
        ≤ ENNReal.ofReal (C_boot * t + B_boot))
    (hss : ∀ s > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost
          ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c
          (tStart ω + T_boot) s ∂P
        ≤ ENNReal.ofReal (C_ss * s + B_ss)) :
    let σ := (adaptiveCodedSolutionOfTold m la c u adaptTime).toUncoded la
    alignedRestartExpectedCost lam hlam P world tStart σ la c
        ≤ ENNReal.ofReal (lam * B_boot + C_boot * (1 - Real.exp (-lam * T_boot))
          + (C_ss + lam * B_ss) * Real.exp (-lam * T_boot))
      ∧ alignedRestartExpectedCost lam hlam P world tStart σ la c
        ≤ ENNReal.ofReal (C_ss + lam * (C_boot * T_boot + B_boot + B_ss)) := by
  intro σ
  have h1e : 0 ≤ 1 - Real.exp (-lam * T_boot) := by
    have : Real.exp (-lam * T_boot) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have h := alignedRenewalCost_le_of_expected_phases_intercept hlam hT hmeas
    (B₀ := ENNReal.ofReal B_boot) (B₁ := ENNReal.ofReal B_ss)
    (R_boot := ENNReal.ofReal C_boot) (C_ss := ENNReal.ofReal C_ss)
    (fun t ht htT => (hboot t ht htT).trans_eq (by
      rw [add_comm, ENNReal.ofReal_add hBb (mul_nonneg hCb ht.le), ENNReal.ofReal_mul hCb]))
    (fun s hs => (hss s hs).trans_eq (by
      rw [add_comm, ENNReal.ofReal_add hBs (mul_nonneg hCs hs.le), ENNReal.ofReal_mul hCs]))
  rw [← alignedRenewalCost_coded_eq_toUncoded _ la c hlam]
  refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩
  · rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul hCb, ← ENNReal.ofReal_mul hlam.le,
      ← ENNReal.ofReal_add hCs (mul_nonneg hlam.le hBs),
      ← ENNReal.ofReal_mul (add_nonneg hCs (mul_nonneg hlam.le hBs)),
      ← ENNReal.ofReal_add (mul_nonneg hlam.le hBb) (mul_nonneg hCb h1e),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hlam.le hBb) (mul_nonneg hCb h1e))
        (mul_nonneg (add_nonneg hCs (mul_nonneg hlam.le hBs)) (Real.exp_pos _).le)]
  · rw [← ENNReal.ofReal_mul hCb,
      ← ENNReal.ofReal_add hBb (mul_nonneg hCb hT),
      ← ENNReal.ofReal_add (add_nonneg hBb (mul_nonneg hCb hT)) hBs,
      ← ENNReal.ofReal_mul hlam.le,
      ← ENNReal.ofReal_add hCs (by positivity)]
    congr 1; ring

/-- **Pure-rate two-phase aligned Poisson-restart corollary
(`adaptiveCodedSolutionOfTold_alignedRestart_twoPhase_rates_le`):** direct instantiation of
`alignedRestartExpectedCost_le_twoPhase` for startup rate `C_boot` on `(0, T_boot]`
and steady-state rate `C_ss` on `(T_boot, ∞)`. -/
theorem adaptiveCodedSolutionOfTold_alignedRestart_twoPhase_rates_le
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (world : Ω → World H R) (tStart : Ω → Time)
    {lam T_boot C_boot C_ss : ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T_boot) (hCb : 0 ≤ C_boot) (hCs : 0 ≤ C_ss)
    (hmeas : ∀ t, AEMeasurable (fun ω => (world ω).alignedAccruedCost
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c (tStart ω) t) P)
    (hboot : ∀ t, 0 < t → t ≤ T_boot →
      ∫⁻ ω, (world ω).alignedAccruedCost
          ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c (tStart ω) t ∂P
        ≤ ENNReal.ofReal (C_boot * t))
    (hss : ∀ s > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost
          ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c
          (tStart ω + T_boot) s ∂P
        ≤ ENNReal.ofReal (C_ss * s)) :
    let σ := (adaptiveCodedSolutionOfTold m la c u adaptTime).toUncoded la
    alignedRestartExpectedCost lam hlam P world tStart σ la c
        ≤ ENNReal.ofReal (C_boot * (1 - Real.exp (-lam * T_boot))
          + C_ss * Real.exp (-lam * T_boot))
      ∧ alignedRestartExpectedCost lam hlam P world tStart σ la c
        ≤ ENNReal.ofReal (C_ss + lam * (C_boot * T_boot)) := by
  intro σ
  have hmeas' : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) la) c (tStart ω) t) P := fun t => by
    simpa only [σ, CodedSolution.toUncoded_plays_eq] using hmeas t
  have hboot' : ∀ t, 0 < t → t ≤ T_boot →
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) la) c (tStart ω) t ∂P
        ≤ ENNReal.ofReal (C_boot * t) := fun t ht htT => by
    simpa only [σ, CodedSolution.toUncoded_plays_eq] using hboot t ht htT
  have hss' : ∀ s > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) la) c (tStart ω + T_boot) s ∂P
        ≤ ENNReal.ofReal (C_ss * s) := fun s hs => by
    simpa only [σ, CodedSolution.toUncoded_plays_eq] using hss s hs
  exact alignedRestartExpectedCost_le_twoPhase hlam hT hCb hCs hmeas' hboot' hss'

/-- **Two-phase aligned-restart master theorem for `adaptiveCodedSolutionOfTold`
(`adaptiveCodedSolutionOfTold_alignedRestart_master_twoPhase_le`):**
directly instantiates `alignedRestartExpectedCost_le_master_twoPhase` on
`adaptiveCodedSolutionOfTold`, automatically discharging:
1. the startup phase `(0, T_boot]` from `adaptiveCodedSolutionOfTold_startup_accrued_le`
   (`C_boot = startupCostRate`, `B_boot = startupCostIntercept`), and
2. the steady-state frame span `a = Real.exp m.clockTolerance / m.rate` from
   `devices_alignedFrameSpan_le`! -/
theorem adaptiveCodedSolutionOfTold_alignedRestart_master_twoPhase_le
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R)
    {m : Told H R} {f : Member m} {D : Ω → Draw H R} {world : Ω → World H R}
    (hw : ∀ ω, Devices m f (D ω) (world ω)) (hd : ∀ ω, (D ω).Regular f)
    (la : ℕ+) (c : Weights) {u adaptTime Δ_ref : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hΔ : 0 ≤ Δ_ref)
    (L : Fin R → ℝ) (δ : Ω → Fin R → ℝ) (tStart : Ω → Time) (η : Ω → Fin R → ℕ → ℝ)
    {lam T_boot e e' o o' : ℝ} (W_boot : ℕ)
    (hlam : 0 < lam) (hT : 0 ≤ T_boot) (he : 0 ≤ e) (he' : 0 ≤ e') (ho : 0 ≤ o) (ho' : 0 ≤ o')
    (hmeas : ∀ t, AEMeasurable (fun ω => (world ω).alignedAccruedCost
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c (tStart ω) t) P)
    (hW : ∀ ω t, 0 < t → t ≤ T_boot → ∀ r, windowFirstMiss
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r)
      (outIndexBefore (hw ω) (hd ω) r (tStart ω))
      (outIndexBefore (hw ω) (hd ω) r (tStart ω + t)) ≤ W_boot)
    (href_age : ∀ ω r k x b n_step ref refRead tgt,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r k = some x →
      k ∈ ((world ω).speaker r).block b →
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states (world ω) la n_step).askedNext r
        = b →
      earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states
          (world ω) la n_step).toState.key (world ω))
        (((adaptiveCodedSolutionOfTold m la c u adaptTime).states
          (world ω) la n_step).toState.due)
        = some (.asked r b) →
      (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
        ((world ω).host r) n_step).capRef = some (ref, refRead, tgt) →
      ((world ω).speaker r).out k - (world ω).source.capture ref ≤ Δ_ref)
    (hlat : ∀ ω, LatencyWithinFrom (world ω)
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la)
      (tStart ω + T_boot) (fun r => L r + δ ω r) (η ω))
    (hlev : ∀ ω r, 0 ≤ L r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (hpertMeas : ∀ s, AEMeasurable (fun ω => alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) m.targetLatency (η ω) n))
      (tStart ω + T_boot) s) P)
    (hpert : ∀ s > 0, ∫⁻ ω, alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) m.targetLatency (η ω) n))
      (tStart ω + T_boot) s ∂P ≤ ENNReal.ofReal (e * s + e'))
    (hout : ∀ s > 0, ∫⁻ ω, alignedOutputAccrued (world ω)
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c
      (tStart ω + T_boot) s ∂P ≤ ENNReal.ofReal (o * s + o'))
    (hint : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    let σ := (adaptiveCodedSolutionOfTold m la c u adaptTime).toUncoded la
    let C_boot := startupCostRate m la c u adaptTime Δ_ref
    let B_boot := startupCostIntercept m la c u adaptTime Δ_ref W_boot
    let a := Real.exp m.clockTolerance / m.rate
    let E := ∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c m.targetLatency (fun _ _ => 0) L
    alignedRestartExpectedCost lam hlam P world tStart σ la c
        ≤ ENNReal.ofReal (lam * B_boot + C_boot * (1 - Real.exp (-lam * T_boot))
          + ((E + e + o) + lam * (E * a + e' + o')) * Real.exp (-lam * T_boot))
      ∧ alignedRestartExpectedCost lam hlam P world tStart σ la c
        ≤ ENNReal.ofReal ((E + e + o)
          + lam * (C_boot * T_boot + B_boot + E * a + e' + o')) := by
  intro σ C_boot B_boot a E
  have ha : 0 ≤ a := div_nonneg (Real.exp_pos _).le m.rate_pos.le
  have hCb : 0 ≤ C_boot := add_nonneg (asb_startupFrameRate_nonneg m la c u adaptTime Δ_ref hu0 hΔ)
    (mul_nonneg (asb_startupOutputSampleCost_nonneg m c u _)
      (mul_nonneg m.rate_pos.le (Real.exp_pos _).le))
  have hBb : 0 ≤ B_boot := by
    dsimp only [B_boot, startupCostIntercept]
    have := asb_startupFrameRate_nonneg m la c u adaptTime Δ_ref hu0 hΔ
    have := asb_startupOutputSampleCost_nonneg m c u
      (Δ_ref + ((paramsOfTold m la c u adaptTime).maxLat + 1) * Real.exp m.clockTolerance)
    have := c.missed.coe_nonneg; have := c.discontinuities.coe_nonneg
    have := m.rate_pos.le; have := (Real.exp_pos m.clockTolerance).le; positivity
  have hboot : ∀ t, 0 < t → t ≤ T_boot →
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) la) c (tStart ω) t ∂P
        ≤ ENNReal.ofReal (C_boot * t + B_boot) := fun t ht htT => by
    calc ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) la) c (tStart ω) t ∂P
        ≤ ∫⁻ _ω, ENNReal.ofReal (C_boot * t + B_boot) ∂P := lintegral_mono fun ω => by
          rw [CodedSolution.toUncoded_plays_eq]
          exact adaptiveCodedSolutionOfTold_startup_accrued_le hR (hw ω) (hd ω) la c hu0 hu1 hΔ
            (tStart ω) ht.le W_boot (hW ω t ht htT) (href_age ω)
      _ = ENNReal.ofReal (C_boot * t + B_boot) := by rw [lintegral_const, measure_univ, mul_one]
  exact alignedRestartExpectedCost_le_master_twoPhase P hR c m.targetLatency L δ world tStart σ la
    η hlam hT hCb hBb ha he he' ho ho'
    (fun t => by simpa only [σ, CodedSolution.toUncoded_plays_eq] using hmeas t) hboot
    (fun ω => by simpa only [σ, CodedSolution.toUncoded_plays_eq] using hlat ω)
    hlev hη0 (fun ω n _ => (hw ω).target_eq n)
    (fun ω s _ => devices_alignedFrameSpan_le (hw ω) (hd ω) (tStart ω + T_boot) s)
    hpertMeas hpert
    (fun s hs => by simpa only [σ, CodedSolution.toUncoded_plays_eq] using hout s hs)
    hint hshift hmean

private theorem asb_lintegral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left' (hf i (Finset.mem_insert_self i s)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- **Two-phase uniform-epoch ERM aligned Poisson-restart theorem
(`adaptiveCodedSolutionOfTold_alignedRestart_twoPhase_epoch_le`):**
combines the fast 1-RTT startup phase `(0, T_boot]` (`C_boot = startupCostRate`,
`B_boot = startupCostIntercept`) with post-bootstrap uniform-epoch ERM on `(T_boot, ∞)`
(epochs of length `W`, automatic `a_ep = Real.exp m.clockTolerance / m.rate`, zero `lam * W`
epoch-rounding transient!). -/
theorem adaptiveCodedSolutionOfTold_alignedRestart_twoPhase_epoch_le
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R)
    {m : Told H R} {f : Member m} {D : Ω → Draw H R} {world : Ω → World H R}
    (hw : ∀ ω, Devices m f (D ω) (world ω)) (hd : ∀ ω, (D ω).Regular f)
    (la : ℕ+) (c : Weights) {u adaptTime Δ_ref W : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hΔ : 0 ≤ Δ_ref) (hW_pos : 0 < W)
    (tStart : Ω → Time) (L_ep : Ω → ℕ → Fin R → ℝ) (δ : Ω → Fin R → ℝ)
    (η : Ω → Fin R → ℕ → ℝ) (o_ep : Ω → ℕ → ℝ)
    {lam T_boot S_asym B e_rate e' o' : ℝ} (W_boot : ℕ)
    (hlam : 0 < lam) (hT : 0 ≤ T_boot) (hS : 0 ≤ S_asym) (hB : 0 ≤ B)
    (he : 0 ≤ e_rate) (he' : 0 ≤ e') (ho' : 0 ≤ o')
    (hmeas : ∀ t, AEMeasurable (fun ω => (world ω).alignedAccruedCost
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c (tStart ω) t) P)
    (hW : ∀ ω t, 0 < t → t ≤ T_boot → ∀ r, windowFirstMiss
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r)
      (outIndexBefore (hw ω) (hd ω) r (tStart ω))
      (outIndexBefore (hw ω) (hd ω) r (tStart ω + t)) ≤ W_boot)
    (href_age : ∀ ω r k x b n_step ref refRead tgt,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la r k = some x →
      k ∈ ((world ω).speaker r).block b →
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states (world ω) la n_step).askedNext r
        = b →
      earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states
          (world ω) la n_step).toState.key (world ω))
        (((adaptiveCodedSolutionOfTold m la c u adaptTime).states
          (world ω) la n_step).toState.due)
        = some (.asked r b) →
      (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
        ((world ω).host r) n_step).capRef = some (ref, refRead, tgt) →
      ((world ω).speaker r).out k - (world ω).source.capture ref ≤ Δ_ref)
    (hlat : ∀ ω, EpochLatencyWithin (world ω)
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la)
      (tStart ω + T_boot) W (fun e r => L_ep ω e r + δ ω r) (η ω))
    (hlev : ∀ ω e r, 0 ≤ L_ep ω e r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (ho0 : ∀ ω e, 0 ≤ o_ep ω e)
    (hpertMeas : ∀ s, AEMeasurable (fun ω => alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω + T_boot) W ((world ω).source.capture n)) r + δ ω r)
        m.targetLatency (η ω) n)) (tStart ω + T_boot) s) P)
    (hpert : ∀ s > 0, ∫⁻ ω, alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω + T_boot) W ((world ω).source.capture n)) r + δ ω r)
        m.targetLatency (η ω) n)) (tStart ω + T_boot) s ∂P ≤ ENNReal.ofReal (e_rate * s + e'))
    (hout : ∀ s > 0, ∫⁻ ω, alignedOutputAccrued (world ω)
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c
      (tStart ω + T_boot) s ∂P ≤ ENNReal.ofReal
        ((∑ e ∈ Finset.range (⌊s / W⌋₊ + 1), (∫ ω, o_ep ω e ∂P) * min W (s - (e : ℝ) * W)) + o'))
    (hobj : ∀ e, Integrable (fun ω => coupledObj R c m.targetLatency (fun _ _ => 0) (L_ep ω e)) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hcross : ∀ e r, Integrable (fun ω => shiftSlope c m.targetLatency (L_ep ω e) r * δ ω r) P)
    (hzero : ∀ e r, ∫ ω, shiftSlope c m.targetLatency (L_ep ω e) r * δ ω r ∂P = 0)
    (hS_le : ∫ ω, shiftCost c (δ ω) ∂P ≤ S_asym)
    (hB_le : ∀ e : ℕ,
      ∫ ω, coupledObj R c m.targetLatency (fun _ _ => 0) (L_ep ω e) ∂P + ∫ ω, o_ep ω e ∂P ≤ B) :
    let σ := (adaptiveCodedSolutionOfTold m la c u adaptTime).toUncoded la
    let C_boot := startupCostRate m la c u adaptTime Δ_ref
    let B_boot := startupCostIntercept m la c u adaptTime Δ_ref W_boot
    let a_ep := Real.exp m.clockTolerance / m.rate
    let C_ss := (1 + a_ep / W) * (S_asym + B) + e_rate
    let B_ss := (S_asym + B) * a_ep + e' + o'
    alignedRestartExpectedCost lam hlam P world tStart σ la c
        ≤ ENNReal.ofReal (lam * B_boot + C_boot * (1 - Real.exp (-lam * T_boot))
          + (C_ss + lam * B_ss) * Real.exp (-lam * T_boot))
      ∧ alignedRestartExpectedCost lam hlam P world tStart σ la c
        ≤ ENNReal.ofReal (C_ss + lam * (C_boot * T_boot + B_boot + B_ss)) := by
  intro σ C_boot B_boot a_ep C_ss B_ss
  have ha : 0 ≤ a_ep := div_nonneg (Real.exp_pos _).le m.rate_pos.le
  have hCb : 0 ≤ C_boot := add_nonneg (asb_startupFrameRate_nonneg m la c u adaptTime Δ_ref hu0 hΔ)
    (mul_nonneg (asb_startupOutputSampleCost_nonneg m c u _)
      (mul_nonneg m.rate_pos.le (Real.exp_pos _).le))
  have hBb : 0 ≤ B_boot := by
    dsimp only [B_boot, startupCostIntercept]
    have := asb_startupFrameRate_nonneg m la c u adaptTime Δ_ref hu0 hΔ
    have := asb_startupOutputSampleCost_nonneg m c u
      (Δ_ref + ((paramsOfTold m la c u adaptTime).maxLat + 1) * Real.exp m.clockTolerance)
    have := c.missed.coe_nonneg; have := c.discontinuities.coe_nonneg
    have := m.rate_pos.le; have := (Real.exp_pos m.clockTolerance).le; positivity
  have hCs : 0 ≤ C_ss := by dsimp only [C_ss]; positivity
  have hBs : 0 ≤ B_ss := by dsimp only [B_ss]; positivity
  have hboot : ∀ t, 0 < t → t ≤ T_boot →
      ∫⁻ ω, (world ω).alignedAccruedCost
          ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c (tStart ω) t ∂P
        ≤ ENNReal.ofReal (C_boot * t + B_boot) := fun t ht htT => by
    calc _ ≤ ∫⁻ _ω, ENNReal.ofReal (C_boot * t + B_boot) ∂P := lintegral_mono fun ω =>
              adaptiveCodedSolutionOfTold_startup_accrued_le hR (hw ω) (hd ω) la c hu0 hu1 hΔ
                (tStart ω) ht.le W_boot (hW ω t ht htT) (href_age ω)
      _ = ENNReal.ofReal (C_boot * t + B_boot) := by rw [lintegral_const, measure_univ, mul_one]
  set base : Ω → ℕ → ℝ := fun ω e =>
    coupledObj R c m.targetLatency (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)
  have hbase0 : ∀ ω e, 0 ≤ base ω e := fun ω e => coupledObj_zero_nonneg c _ _ (hlev ω e)
  have hbase_int : ∀ e, Integrable (fun ω => base ω e) P := fun e =>
    integrable_coupledObj_random_shift hR c m.targetLatency (fun ω => L_ep ω e) δ
      (hobj e) hshift (hcross e)
  have hss : ∀ s > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost
          ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c
          (tStart ω + T_boot) s ∂P
        ≤ ENNReal.ofReal (C_ss * s + B_ss) := fun s hs => by
    set N := ⌊s / W⌋₊
    set M := N + 1
    have hM_ge : s ≤ (M : ℝ) * W := by
      have := Nat.lt_floor_add_one (s / W)
      rw [div_lt_iff₀ hW_pos] at this
      dsimp only [M, N]; push_cast; linarith
    have hs_nn : ∀ e ∈ Finset.range M, 0 ≤ min W (s - (e : ℝ) * W) := fun e he => by
      have heN : (e : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp he)
      have hNW : (N : ℝ) * W ≤ s :=
        (le_div_iff₀ hW_pos).mp (Nat.floor_le (div_nonneg hs.le hW_pos.le))
      exact le_min hW_pos.le (by nlinarith)
    have hpath : ∀ ω, (world ω).alignedAccruedCost
          ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c
          (tStart ω + T_boot) s
        ≤ (∑ e ∈ Finset.range M, ENNReal.ofReal (base ω e * (min W (s - (e : ℝ) * W) + a_ep)))
          + alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
              (fun r => L_ep ω (epochOf (tStart ω + T_boot) W ((world ω).source.capture n)) r
                + δ ω r) m.targetLatency (η ω) n)) (tStart ω + T_boot) s
          + alignedOutputAccrued (world ω)
              ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c
              (tStart ω + T_boot) s := fun ω =>
      (epochAccrued_le hR c hW_pos hM_ge (L_ep ω) (δ ω) (η ω) (hlat ω)
        (fun e _ => hlev ω e) (hη0 ω) (fun n _ => (hw ω).target_eq n)).trans
        (add_le_add (add_le_add (Finset.sum_le_sum fun e he => by
          rw [ENNReal.ofReal_mul (hbase0 ω e)]
          exact mul_le_mul_right (devices_alignedFrameSpan_le (hw ω) (hd ω)
            (tStart ω + T_boot + (e : ℝ) * W) (min W (s - (e : ℝ) * W))) _) le_rfl) le_rfl)
    have hterm_meas : ∀ e ∈ Finset.range M,
        AEMeasurable (fun ω => ENNReal.ofReal (base ω e * (min W (s - (e : ℝ) * W) + a_ep))) P :=
      fun e _ => ENNReal.measurable_ofReal.comp_aemeasurable
        ((hbase_int e).aestronglyMeasurable.aemeasurable.mul_const _)
    have hsum_meas : AEMeasurable (fun ω => ∑ e ∈ Finset.range M,
        ENNReal.ofReal (base ω e * (min W (s - (e : ℝ) * W) + a_ep))) P :=
      Finset.aemeasurable_fun_sum (Finset.range M) hterm_meas
    have hsum_int : ∫⁻ ω, (∑ e ∈ Finset.range M,
          ENNReal.ofReal (base ω e * (min W (s - (e : ℝ) * W) + a_ep))) ∂P
        = ENNReal.ofReal (∑ e ∈ Finset.range M,
            (∫ ω, base ω e ∂P) * (min W (s - (e : ℝ) * W) + a_ep)) := by
      rw [asb_lintegral_finset_sum P (Finset.range M) _ hterm_meas,
        ENNReal.ofReal_sum_of_nonneg fun e he =>
          mul_nonneg (integral_nonneg fun ω => hbase0 ω e) (add_nonneg (hs_nn e he) ha)]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((hbase_int e).mul_const _)
        (Eventually.of_forall fun ω => mul_nonneg (hbase0 ω e) (add_nonneg (hs_nn e he) ha)),
        integral_mul_const]
    have hsum_min : ∑ e ∈ Finset.range M, min W (s - (e : ℝ) * W) = s := by
      have hNW : (N : ℝ) * W ≤ s :=
        (le_div_iff₀ hW_pos).mp (Nat.floor_le (div_nonneg hs.le hW_pos.le))
      have hN1W : s < ((N + 1 : ℕ) : ℝ) * W := by
        have := Nat.lt_floor_add_one (s / W); rw [div_lt_iff₀ hW_pos] at this
        push_cast; linarith
      rw [show M = N + 1 from rfl, Finset.sum_range_succ,
        Finset.sum_congr rfl fun e he => min_eq_left (by
          have he1 : ((e + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp he)
          push_cast at he1; nlinarith),
        min_eq_right (by push_cast at hN1W; linarith)]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hM_le : (M : ℝ) ≤ s / W + 1 := by
      have := Nat.floor_le (div_nonneg hs.le hW_pos.le)
      dsimp only [M, N]; push_cast; linarith
    have hcomb : (∑ e ∈ Finset.range M, (∫ ω, base ω e ∂P) * (min W (s - (e : ℝ) * W) + a_ep))
          + ((∑ e ∈ Finset.range M, (∫ ω, o_ep ω e ∂P) * min W (s - (e : ℝ) * W)) + o')
          + (e_rate * s + e')
        ≤ C_ss * s + B_ss := by
      have hterm : ∀ e ∈ Finset.range M,
          (∫ ω, base ω e ∂P) * (min W (s - (e : ℝ) * W) + a_ep)
            + (∫ ω, o_ep ω e ∂P) * min W (s - (e : ℝ) * W)
          ≤ (S_asym + B) * (min W (s - (e : ℝ) * W) + a_ep) := fun e he => by
        have heq := expected_coupledObj_random_shift_eq P hR c m.targetLatency
          (fun ω => L_ep ω e) δ (hobj e) hshift (hcross e) (hzero e)
        have h2 : 0 ≤ ∫ ω, o_ep ω e ∂P := integral_nonneg fun ω => ho0 ω e
        have hBe := hB_le e; have hsn := hs_nn e he; nlinarith
      have hsum_le : (∑ e ∈ Finset.range M, (∫ ω, base ω e ∂P) * (min W (s - (e : ℝ) * W) + a_ep))
            + ∑ e ∈ Finset.range M, (∫ ω, o_ep ω e ∂P) * min W (s - (e : ℝ) * W)
          ≤ (S_asym + B) * (s + (M : ℝ) * a_ep) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ e ∈ Finset.range M, _
            ≤ ∑ e ∈ Finset.range M, ((S_asym + B) * (min W (s - (e : ℝ) * W) + a_ep)) :=
              Finset.sum_le_sum hterm
          _ = (S_asym + B) * (s + (M : ℝ) * a_ep) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_min, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul]
      have hMa : (M : ℝ) * a_ep ≤ (s / W + 1) * a_ep := mul_le_mul_of_nonneg_right hM_le ha
      have hSB : 0 ≤ S_asym + B := add_nonneg hS hB
      have hmul : (S_asym + B) * (s + (M : ℝ) * a_ep)
          ≤ (S_asym + B) * (s + (s / W + 1) * a_ep) :=
        mul_le_mul_of_nonneg_left (by linarith) hSB
      have halg : (S_asym + B) * (s + (s / W + 1) * a_ep) + o' + (e_rate * s + e')
          = C_ss * s + B_ss := by
        dsimp only [C_ss, B_ss]; field_simp [hW_pos.ne']; ring
      linarith
    have hnn1 : 0 ≤ ∑ e ∈ Finset.range M, (∫ ω, base ω e ∂P) * (min W (s - (e : ℝ) * W) + a_ep) :=
      Finset.sum_nonneg fun e he =>
        mul_nonneg (integral_nonneg fun ω => hbase0 ω e) (add_nonneg (hs_nn e he) ha)
    have hnn2 : 0 ≤ (∑ e ∈ Finset.range M, (∫ ω, o_ep ω e ∂P) * min W (s - (e : ℝ) * W)) + o' :=
      add_nonneg (Finset.sum_nonneg fun e he =>
        mul_nonneg (integral_nonneg fun ω => ho0 ω e) (hs_nn e he)) ho'
    have hnn3 : 0 ≤ e_rate * s + e' := add_nonneg (mul_nonneg he hs.le) he'
    have hAB : AEMeasurable (fun ω =>
        (∑ e ∈ Finset.range M, ENNReal.ofReal (base ω e * (min W (s - (e : ℝ) * W) + a_ep)))
          + alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
            (fun r => L_ep ω (epochOf (tStart ω + T_boot) W ((world ω).source.capture n)) r
              + δ ω r) m.targetLatency (η ω) n)) (tStart ω + T_boot) s) P :=
      hsum_meas.add (hpertMeas s)
    calc ∫⁻ ω, (world ω).alignedAccruedCost
            ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c
            (tStart ω + T_boot) s ∂P
        ≤ ∫⁻ ω, ((∑ e ∈ Finset.range M,
              ENNReal.ofReal (base ω e * (min W (s - (e : ℝ) * W) + a_ep)))
            + alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
                (fun r => L_ep ω (epochOf (tStart ω + T_boot) W ((world ω).source.capture n)) r
                  + δ ω r) m.targetLatency (η ω) n)) (tStart ω + T_boot) s
            + alignedOutputAccrued (world ω)
                ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c
                (tStart ω + T_boot) s) ∂P := lintegral_mono hpath
      _ = (∫⁻ ω, (∑ e ∈ Finset.range M,
              ENNReal.ofReal (base ω e * (min W (s - (e : ℝ) * W) + a_ep))) ∂P)
            + (∫⁻ ω, alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
                (fun r => L_ep ω (epochOf (tStart ω + T_boot) W ((world ω).source.capture n)) r
                  + δ ω r) m.targetLatency (η ω) n)) (tStart ω + T_boot) s ∂P)
            + ∫⁻ ω, alignedOutputAccrued (world ω)
                ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays (world ω) la) c
                (tStart ω + T_boot) s ∂P := by
          rw [lintegral_add_left' hAB, lintegral_add_left' hsum_meas]
      _ ≤ ENNReal.ofReal (∑ e ∈ Finset.range M,
              (∫ ω, base ω e ∂P) * (min W (s - (e : ℝ) * W) + a_ep))
            + ENNReal.ofReal (e_rate * s + e')
            + ENNReal.ofReal ((∑ e ∈ Finset.range M,
              (∫ ω, o_ep ω e ∂P) * min W (s - (e : ℝ) * W)) + o') := by
          rw [hsum_int]; exact add_le_add (add_le_add le_rfl (hpert s hs)) (hout s hs)
      _ ≤ ENNReal.ofReal (C_ss * s + B_ss) := by
          rw [← ENNReal.ofReal_add hnn1 hnn3, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn3) hnn2]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  exact adaptiveCodedSolutionOfTold_alignedRestart_twoPhase_le m la c u adaptTime world tStart
    hlam hT hCb hBb hCs hBs hmeas hboot hss

omit [DecidableEq H] in
/-- **Linear vanishing of the 1-RTT startup restart penalty as `lam → 0`
(`alignedRestart_twoPhase_transient_tendsto_zero`):** both the linear transient
`lam * (C_boot * T_boot + B_boot + B_ss)` vanishes to `0` and the total two-phase bound
converges to the steady-state rate `C_ss` as the restart rate `lam → 0`. -/
theorem alignedRestart_twoPhase_transient_tendsto_zero (C_ss C_boot T_boot B_boot B_ss : ℝ) :
    Tendsto (fun lam : ℝ => lam * (C_boot * T_boot + B_boot + B_ss)) (𝓝 0) (𝓝 0)
      ∧ Tendsto (fun lam : ℝ => C_ss + lam * (C_boot * T_boot + B_boot + B_ss)) (𝓝 0) (𝓝 C_ss) := by
  have h1 : Tendsto (fun lam : ℝ => lam * (C_boot * T_boot + B_boot + B_ss)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (C_boot * T_boot + B_boot + B_ss)
  exact ⟨h1, by simpa using tendsto_const_nhds.add h1⟩

end TwoPhaseAlignedRestart

end Unisono.Solutions.Adaptive
