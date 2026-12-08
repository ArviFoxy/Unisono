/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedCostBridge
public import Unisono.Solutions.Adaptive.UnifiedRunState
public import Unisono.Solutions.Adaptive.UnifiedBaselineBounds

/-!
# Deterministic Hard Latency Ceiling and Unconditional Finite Cost Bounds on `UnifiedWorld`

Proves **unconditional** (zero unproved hypotheses, zero uninstantiated certificates, zero
dependence on deprecated models) pathwise latency, monotone missed-sample, and finite integrated
cost bounds for `unifiedSolution` on `UnifiedWorld`:

1. **Causal ping-fence & `capRef` freshness invariant (`Section 1`):**
   - Tracks `GoodAudioMsg`, `GoodInFlight`, sender `capCount`/`cache`/`pend`, remote `pongFence`,
     and host `capRef`/`capRefRx` inductively along every step of `unifiedSolution.states`.
   - Proves **`unifiedSolution_latency_bounds`**: on **every** outcome `p : UnifiedSpace H R`,
     **every** speaker `r : Fin R`, and **every** played frame `n : ℕ` (`w.latency plays r n =
     some l`), `-Real.exp maxClockLogRate / dep.rate ≤ l` and
     `l ≤ unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow`.
   - Deduces deterministic per-frame ceilings on `syncCost`, `latencyCost`, and `trackingCost`.
2. **Monotone playback & linear missed-sample / discontinuity bounds (`Section 2`):**
   - `unifiedSolution_plays_mono` and `unifiedSolution_adj_step`: played positions are
     nondecreasing across gaps and advance within `|y - x - 1| ≤ u` on consecutive played samples.
   - `monotone_sum_missedAt_le` & `unifiedSolution_sum_missedAt_le`: proves that for every
     `K : ℕ`, missed samples over `[0, K)` are bounded linearly by
     `(exp (2 * maxClockLogRate) - 1 + u) * K + 4 * muted(0..K) + O(L_hard)`, so the hard
     latency ceiling `L_hard` vanishes completely (`O(1 / T) → 0`) in the long-run average!
3. **Exact target-square accrued integral & unconditional finite cost ceiling (`Section 3`):**
   - `unifiedWorld_accruedFrames_target_sq_lintegral_le`: exact `unifiedMeasure` linear-in-`T`
     bound on accrued `(w.target n)²` via `UnifiedBaselineBounds` target splitting.
   - `unifiedSolution_avgExpectedCost_le` & `unifiedSolution_avgExpectedCost_lt_top`: explicit
     finite (`< ⊤`) integrated `avgExpectedCost` upper bound on `UnifiedWorld`, plus a
     mute-rate-parameterized version ready for tight per-regime optimality bounds.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Causal ping-fence invariant and deterministic hard latency ceiling -/

section CausalLatencyCeiling

variable [DecidableEq H]

/-- Deterministic fence cap matching `unifiedReceiveAudio`. -/
def unifiedFenceCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) : ℝ :=
  let cfg := UnifiedConfig.ofDeployment dep
  let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
  (2 * p.maxLat + 2 * cfg.capBufDur + 2 * p.tick + 2) * physRateBound

/-- Deterministic upper bound on `t_rx - capture ref` whenever `st.capRef = some (ref, _, _)` at
any host `h` during a run of `unifiedSolution` on `UnifiedWorld`. -/
def unifiedCapRefLagCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) : ℝ :=
  let cfg := UnifiedConfig.ofDeployment dep
  let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
  (2 * unifiedFenceCap dep lookahead c u adaptTime ermWindow
    + (2 * p.maxLat + 1) * physRateBound + cfg.capBufDur) * Real.exp maxClockLogRate

/-- Per-host `capRef` lag ceiling: on `dep.sender`, `capRef` is written directly by
`unifiedStepHanded` with lag at most `exp κ * capBufDur`; on remote hosts it is bounded by
`unifiedCapRefLagCap`. -/
def unifiedHostCapRefLagCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (h : H) : ℝ :=
  if h = dep.sender then Real.exp maxClockLogRate * (UnifiedConfig.ofDeployment dep).capBufDur
  else unifiedCapRefLagCap dep lookahead c u adaptTime ermWindow

/-- Uniform speaker block + request lead ceiling across all speakers in `dep`. -/
def depMaxLeadBlock (dep : Deployment H R) : ℝ :=
  ∑ r : Fin R, Real.exp maxClockLogRate
    * (dep.speakerLead r + (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate)

/-- Per-host hard latency ceiling: equals `unifiedLocalHardLatencyCap`
(`≈ 22.1 s + exp κ * capBufDur`) on `dep.sender` and `unifiedHardLatencyCap`
(`≈ 91.6 s + 4 * exp (2 κ) * capBufDur`) on remote hosts. -/
def unifiedHostHardLatencyCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (h : H) : ℝ :=
  let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
  depMaxLeadBlock dep
    + Real.exp maxClockLogRate * ((p.maxLat + 1) * physRateBound + (p.maxLat + 1))
    + unifiedHostCapRefLagCap dep lookahead c u adaptTime ermWindow h
    + Real.exp maxClockLogRate / dep.rate

/-- **Local hard latency ceiling (`unifiedLocalHardLatencyCap`):** deterministic latency bound
(`≈ 22.1 s + exp κ * capBufDur` for `maxLat = 10 s`) for speakers colocated on `dep.sender`. -/
def unifiedLocalHardLatencyCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) : ℝ :=
  unifiedHostHardLatencyCap dep lookahead c u adaptTime ermWindow dep.sender

/-- **Deterministic hard latency ceiling (`unifiedHardLatencyCap`):** every frame played by
`unifiedSolution` at every speaker on every outcome of `UnifiedWorld` has latency bounded above by
this finite constant (and bounded below by `-Real.exp maxClockLogRate / dep.rate`). -/
def unifiedHardLatencyCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) : ℝ :=
  let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
  depMaxLeadBlock dep
    + Real.exp maxClockLogRate * ((p.maxLat + 1) * physRateBound + (p.maxLat + 1))
    + unifiedCapRefLagCap dep lookahead c u adaptTime ermWindow
    + Real.exp maxClockLogRate / dep.rate

omit [DecidableEq H] in
private theorem unifiedCapBlock_eq (dep : Deployment H R) :
    (UnifiedConfig.ofDeployment dep).capBlock = dep.devBlockSize none := by
  unfold UnifiedConfig.capBlock UnifiedConfig.ofDeployment
  exact Nat.max_eq_right (dep.devBlockSize_pos none)

omit [DecidableEq H] in
private theorem unifiedCapBufDur_nonneg (dep : Deployment H R) :
    0 ≤ (UnifiedConfig.ofDeployment dep).capBufDur := by
  unfold UnifiedConfig.capBufDur UnifiedConfig.blockDur UnifiedConfig.capBlock
    UnifiedConfig.ofDeployment
  have hr : 0 < dep.rate := dep.rate_pos
  positivity

omit [DecidableEq H] in
private theorem unifiedBase_maxLat_eq (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) :
    (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat = 10 := rfl

omit [DecidableEq H] in
private theorem unifiedBase_tick_nonneg (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) :
    0 ≤ (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.tick := by
  unfold paramsOfDeployment deriveUnifiedParams
  dsimp only
  split_ifs with h
  · have hrb : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
    exact div_nonneg hrb (Nat.cast_nonneg _)
  · exact ha

omit [DecidableEq H] in
theorem unifiedFenceCap_nonneg (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) :
    0 ≤ unifiedFenceCap dep lookahead c u adaptTime ermWindow := by
  unfold unifiedFenceCap
  have hM : (0 : ℝ) ≤ (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat := by
    rw [unifiedBase_maxLat_eq]; norm_num
  have hcb := unifiedCapBufDur_nonneg dep
  have htk := unifiedBase_tick_nonneg dep lookahead c u ha ermWindow
  have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
  nlinarith

omit [DecidableEq H] in
theorem unifiedCapRefLagCap_nonneg (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) :
    0 ≤ unifiedCapRefLagCap dep lookahead c u adaptTime ermWindow := by
  unfold unifiedCapRefLagCap
  have hfc := unifiedFenceCap_nonneg dep lookahead c u ha ermWindow
  have hM : (0 : ℝ) ≤ (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat := by
    rw [unifiedBase_maxLat_eq]; norm_num
  have hcb := unifiedCapBufDur_nonneg dep
  have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
  exact mul_nonneg (by nlinarith) (Real.exp_pos _).le

omit [DecidableEq H] in
theorem depMaxLeadBlock_nonneg (dep : Deployment H R) : 0 ≤ depMaxLeadBlock dep := by
  unfold depMaxLeadBlock
  refine Finset.sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le ?_
  exact add_nonneg (dep.speakerLead_pos r).le (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)

omit [DecidableEq H] in
theorem speaker_lead_block_le_depMaxLeadBlock (dep : Deployment H R) (r : Fin R) :
    Real.exp maxClockLogRate
      * (dep.speakerLead r + (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate)
      ≤ depMaxLeadBlock dep := by
  unfold depMaxLeadBlock
  exact Finset.single_le_sum (f := fun r' : Fin R => Real.exp maxClockLogRate
    * (dep.speakerLead r' + (dep.devBlockSize (some (dep.device r')) : ℝ) / dep.rate))
    (fun r' _ => mul_nonneg (Real.exp_pos _).le
      (add_nonneg (dep.speakerLead_pos r').le (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)))
    (Finset.mem_univ r)

theorem unifiedHostCapRefLagCap_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) (h : H) :
    unifiedHostCapRefLagCap dep lookahead c u adaptTime ermWindow h
      ≤ unifiedCapRefLagCap dep lookahead c u adaptTime ermWindow := by
  unfold unifiedHostCapRefLagCap
  split_ifs
  · unfold unifiedCapRefLagCap
    have hfc := unifiedFenceCap_nonneg dep lookahead c u ha ermWindow
    have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
    have hM : (0 : ℝ) ≤ (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat := by
      rw [unifiedBase_maxLat_eq]; norm_num
    have h1 : (UnifiedConfig.ofDeployment dep).capBufDur
        ≤ 2 * unifiedFenceCap dep lookahead c u adaptTime ermWindow
          + (2 * (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat + 1)
            * physRateBound
          + (UnifiedConfig.ofDeployment dep).capBufDur := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos maxClockLogRate).le
    linarith
  · exact le_rfl

theorem unifiedHostHardLatencyCap_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) (h : H) :
    unifiedHostHardLatencyCap dep lookahead c u adaptTime ermWindow h
      ≤ unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow := by
  unfold unifiedHostHardLatencyCap unifiedHardLatencyCap
  linarith [unifiedHostCapRefLagCap_le dep lookahead c u ha ermWindow h]

theorem unifiedLocalHardLatencyCap_pos (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) :
    0 < unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow := by
  unfold unifiedLocalHardLatencyCap unifiedHostHardLatencyCap unifiedHostCapRefLagCap
  simp only [↓reduceIte]
  have h1 := depMaxLeadBlock_nonneg dep
  have h2 := mul_nonneg (Real.exp_pos maxClockLogRate).le (unifiedCapBufDur_nonneg dep)
  have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
  have h3 : 0 < Real.exp maxClockLogRate / dep.rate := div_pos (Real.exp_pos _) dep.rate_pos
  have h4 : 0 ≤ Real.exp maxClockLogRate * ((10 + 1) * physRateBound + (10 + 1)) :=
    mul_nonneg (Real.exp_pos _).le (by nlinarith)
  rw [unifiedBase_maxLat_eq]
  linarith

omit [DecidableEq H] in
theorem unifiedHardLatencyCap_pos (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ) :
    0 < unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow := by
  unfold unifiedHardLatencyCap; dsimp only
  have h1 := depMaxLeadBlock_nonneg dep
  have h2 := unifiedCapRefLagCap_nonneg dep lookahead c u ha ermWindow
  have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
  have h3 : 0 < Real.exp maxClockLogRate / dep.rate := div_pos (Real.exp_pos _) dep.rate_pos
  have h4 : 0 ≤ Real.exp maxClockLogRate * ((10 + 1) * physRateBound + (10 + 1)) := by
    have : (0 : ℝ) ≤ (10 + 1) * physRateBound + (10 + 1) := by nlinarith
    exact mul_nonneg (Real.exp_pos _).le this
  rw [unifiedBase_maxLat_eq]
  linarith

private theorem unifiedWorld_time_sub_le_of_clock_sub (dep : Deployment H R)
    (p : UnifiedSpace H R) (h : H) {t₁ t₂ B : Time} (hB : 0 ≤ B)
    (hcl : ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁ ≤ B) :
    t₂ - t₁ ≤ B * Real.exp maxClockLogRate := by
  rcases le_total t₂ t₁ with hle | hle
  · have hnn : 0 ≤ B * Real.exp maxClockLogRate := mul_nonneg hB (Real.exp_pos _).le
    linarith
  · have hcont := PathSample.continuous_hostLogRateAt (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) h
    have hbd := PathSample.abs_hostLogRateAt_le (extractHyper p.1) (extractDyn p.2) h
    have hlo := (StreamingWorld.clockAdvance_sub_bounds hcont hbd hle).1
    have hread : ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁
        = clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₂
          - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₁ := by
      change PathSample.hostReading _ _ h t₂ - PathSample.hostReading _ _ h t₁ = _
      unfold PathSample.hostReading; ring
    rw [hread] at hcl
    have h1 : Real.exp (-maxClockLogRate) * (t₂ - t₁) ≤ B := hlo.trans hcl
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos maxClockLogRate).le
    have hmul : Real.exp (-maxClockLogRate) * (t₂ - t₁) * Real.exp maxClockLogRate = t₂ - t₁ := by
      calc Real.exp (-maxClockLogRate) * (t₂ - t₁) * Real.exp maxClockLogRate
          = (Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate) * (t₂ - t₁) := by ring
        _ = 1 * (t₂ - t₁) := by rw [← Real.exp_add]; simp
        _ = t₂ - t₁ := one_mul _
    rwa [hmul] at h2

/-- Causal validity of an audio message or cache entry emitted by `dep.sender`. -/
private def GoodAudioMsg (dep : Deployment H R) (p : UnifiedSpace H R)
    (seq first : ℕ) (capRead : ℝ) : Prop :=
  let w := unifiedWorld dep p
  let cfg := UnifiedConfig.ofDeployment dep
  first = seq * cfg.capBlock
    ∧ capRead ≤ (w.clock dep.sender).read (w.source.handed seq)
    ∧ w.source.handed seq - w.source.capture first
        ≤ Real.exp maxClockLogRate * cfg.capBufDur

/-- Causal validity of a message currently in flight in `CodedState.inFlight`. -/
private def GoodInFlight (dep : Deployment H R) (p : UnifiedSpace H R)
    (m : InFlight H (Msg H R ℝ × CodedSend)) : Prop :=
  let w := unifiedWorld dep p
  match m.contents.1 with
  | .ping t1 => ∃ s₁ : Time, s₁ < m.arrival ∧ (w.clock m.origin).read s₁ = t1
  | .pong t1 _ t3 =>
      m.origin = dep.sender →
        ∃ s₁ s₃ : Time, s₁ < s₃ ∧ s₃ < m.arrival
          ∧ (w.clock m.destination).read s₁ = t1
          ∧ (w.clock dep.sender).read s₃ = t3
  | .audio seq first capRead _ _ _ =>
      m.origin = dep.sender → GoodAudioMsg dep p seq first capRead
  | _ => True

/-- Causal freshness invariant of `unifiedSolution`'s run state at step `n` on `UnifiedWorld`. -/
private structure UnifiedCausalInv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop where
  capCount_eq :
    let w := unifiedWorld dep p
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la dep.sender n).capCount
      = (σ.states w la n).handedNext
  cache_good :
    let w := unifiedWorld dep p
    ∀ entry ∈ (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la dep.sender n).cache,
      GoodAudioMsg dep p entry.1 entry.2.1 entry.2.2.1
  pend_good :
    let w := unifiedWorld dep p
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    ∀ peer t1 t2,
      (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la dep.sender n).pend peer
        = some (t1, t2) →
      ∃ s₁ a₂ : Time, s₁ < a₂ ∧ (σ.states w la n).toState.DueFrom w a₂
        ∧ (w.clock peer).read s₁ = t1
  inFlight_good :
    let w := unifiedWorld dep p
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    ∀ m ∈ (σ.states w la n).inFlight, GoodInFlight dep p m
  pongFence_good :
    let w := unifiedWorld dep p
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    ∀ h t1 t3 t4, h ≠ dep.sender →
      (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h n).pongFence
        = some (t1, t3, t4) →
      ∃ s₁ s₃ s₄ : Time, s₁ < s₃ ∧ s₃ < s₄
        ∧ (w.clock h).read s₁ = t1
        ∧ (w.clock dep.sender).read s₃ = t3
        ∧ (w.clock h).read s₄ = t4
        ∧ t4 - t1 ≤ (2 * up.base.maxLat + 1) * physRateBound
  capRef_good :
    let w := unifiedWorld dep p
    ∀ h ref refRead tgtLat,
      let st := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h n
      st.capRef = some (ref, refRead, tgtLat) →
      ∃ t_rx : Time, (w.clock h).read t_rx = st.capRefRx
        ∧ t_rx - w.source.capture ref
            ≤ unifiedHostCapRefLagCap dep lookahead c u adaptTime ermWindow h

private theorem unifiedWorld_brings_nonempty (dep : Deployment H R) (p : UnifiedSpace H R) (b : ℕ)
    (hne : (((unifiedWorld dep p).source.brings b).map
      fun n => (n, (unifiedWorld dep p).target n)).isEmpty = false) :
    (((((unifiedWorld dep p).source.brings b).map
        fun n => (n, (unifiedWorld dep p).target n)).head?.map Prod.fst).getD
      (b * (UnifiedConfig.ofDeployment dep).capBlock))
      = b * (UnifiedConfig.ofDeployment dep).capBlock
    ∧ (unifiedWorld dep p).source.handed b
        - (unifiedWorld dep p).source.capture (b * (UnifiedConfig.ofDeployment dep).capBlock)
      ≤ Real.exp maxClockLogRate * (UnifiedConfig.ofDeployment dep).capBufDur := by
  set w := unifiedWorld dep p
  set cfg := UnifiedConfig.ofDeployment dep
  have hcb : cfg.capBlock = dep.devBlockSize none := unifiedCapBlock_eq dep
  have hcb_pos : 0 < dep.devBlockSize none := dep.devBlockSize_pos none
  have hkept : w.source.kept b = true := by
    by_contra hk
    have hkf : w.source.kept b = false := Bool.eq_false_iff.mpr hk
    simp [CaptureDevice.brings, hkf] at hne
  have hbr : w.source.brings b
      = List.range' (b * dep.devBlockSize none) (dep.devBlockSize none) := by
    unfold CaptureDevice.brings CaptureDevice.block
    rw [hkept]
    change List.range' (b * dep.devBlockSize none)
      ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none) = _
    have hsub : (b + 1) * dep.devBlockSize none - b * dep.devBlockSize none
        = dep.devBlockSize none := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    rw [hsub]
  constructor
  · rw [hbr, hcb]
    cases hsz : dep.devBlockSize none with
    | zero => omega
    | succ m => simp [List.range']
  · have hlt : w.source.handed b
        < w.source.capture ((b + dep.captureBuffer) * dep.devBlockSize none) := by
      change decide (w.source.handed b
        < w.source.capture ((b + dep.captureBuffer) * dep.devBlockSize none)) = true at hkept
      exact decide_eq_true_eq.mp hkept
    have hsub := (unifiedWorld_capture_sub_bounds dep p
      (Nat.mul_le_mul_right (dep.devBlockSize none) (Nat.le_add_right b dep.captureBuffer))).2
    have hdiff : ((((b + dep.captureBuffer) * dep.devBlockSize none : ℕ) : ℝ)
          - ((b * dep.devBlockSize none : ℕ) : ℝ)) / dep.rate
        = cfg.capBufDur := by
      unfold UnifiedConfig.capBufDur UnifiedConfig.blockDur
      rw [hcb]
      change ((((b + dep.captureBuffer) * dep.devBlockSize none : ℕ) : ℝ)
          - ((b * dep.devBlockSize none : ℕ) : ℝ)) / dep.rate
        = (dep.captureBuffer : ℝ) * ((dep.devBlockSize none : ℝ) / dep.rate)
      push_cast; ring
    rw [hdiff] at hsub
    rw [hcb]
    linarith

private theorem mem_sendAll_inFlight_exact {Msg : Type} (w : World H R)
    (h : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
    (st : CodedState H R Msg) {m : InFlight H (Msg × CodedSend)}
    (hm : m ∈ (st.sendAll w h t held sends).inFlight) :
    m ∈ st.inFlight ∨ ∃ s ∈ sends,
      m.origin = h ∧ m.destination = s.1 ∧ m.contents.1 = s.2.1
        ∧ ∃ q, w.network.deliver h s.1 t q = some m.arrival := by
  induction sends generalizing st with
  | nil => exact Or.inl hm
  | cons s ss ih =>
      rcases ih (st.send w h t s.1 s.2.1 (s.2.2.authorize held)) hm with h1 | ⟨s', hs', h2⟩
      · unfold CodedState.send at h1
        dsimp only at h1
        cases hd : w.network.deliver h s.1 t (st.sentCount h s.1) with
        | none => rw [hd] at h1; exact Or.inl h1
        | some a =>
            rw [hd] at h1
            simp only [List.mem_append, List.mem_singleton] at h1
            rcases h1 with h1 | rfl
            · exact Or.inl h1
            · exact Or.inr ⟨s, List.mem_cons_self, rfl, rfl, rfl, st.sentCount h s.1, hd⟩
      · exact Or.inr ⟨s', List.mem_cons_of_mem _ hs', h2⟩

omit [DecidableEq H] in
private theorem dueFrom_mono_time {Msg : Type} {st : State H R Msg} {w : World H R}
    {a b : Time} (hab : a ≤ b) (h : st.DueFrom w b) : st.DueFrom w a :=
  ⟨hab.trans h.1, fun r => hab.trans (h.2.1 r),
    fun m hm => hab.trans (h.2.2.1 m hm), fun u hu => hab.trans (h.2.2.2 u hu)⟩

private theorem dueFrom_le_of_mem_due {Msg : Type} {st : State H R Msg} {w : World H R}
    {a : Time} (h : st.DueFrom w a) {e : Due R} (he : e ∈ st.due) :
    a ≤ (st.key w e).1 := by
  rcases st.mem_due he with rfl | ⟨r, rfl⟩ | ⟨idx, hidx, rfl⟩ | ⟨idx, hidx, rfl⟩
  · exact h.1
  · exact h.2.1 r
  · simp [State.key, List.getElem?_eq_getElem hidx]
    exact h.2.2.1 _ (List.getElem_mem hidx)
  · simp [State.key, List.getElem?_eq_getElem hidx]
    exact h.2.2.2 _ (List.getElem_mem hidx)

private theorem unifiedStepHost_handed_causal (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (st : UnifiedState H R ℝ) (b : ℕ) (hcc : st.capCount = b)
    (hcache : ∀ e ∈ st.cache, GoodAudioMsg dep p e.1 e.2.1 e.2.2.1)
    (hcapRef : ∀ ref refRead tgtLat, st.capRef = some (ref, refRead, tgtLat) →
      ∃ t_rx : Time, ((unifiedWorld dep p).clock dep.sender).read t_rx = st.capRefRx
        ∧ t_rx - (unifiedWorld dep p).source.capture ref
            ≤ unifiedHostCapRefLagCap dep lookahead c u adaptTime ermWindow dep.sender) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let res := unifiedStepHost Nat.floor Int.floor cfg up dep.sender st
      (toHostEvent ⟨(w.clock dep.sender).read (w.source.handed b),
        .handed ((w.source.brings b).map fun n => (n, w.target n)) (w.source.reported b)⟩)
    res.1.capCount = b + 1
      ∧ (∀ e ∈ res.1.cache, GoodAudioMsg dep p e.1 e.2.1 e.2.2.1)
      ∧ res.1.pend = st.pend
      ∧ res.1.pongFence = st.pongFence
      ∧ (∀ ref refRead tgtLat, res.1.capRef = some (ref, refRead, tgtLat) →
          ∃ t_rx : Time, (w.clock dep.sender).read t_rx = res.1.capRefRx
            ∧ t_rx - w.source.capture ref
                ≤ unifiedHostCapRefLagCap dep lookahead c u adaptTime ermWindow dep.sender)
      ∧ (∀ dst msg sym, (dst, msg, sym) ∈ res.2.sends →
          (∀ t1, msg ≠ .ping t1) ∧ (∀ t1 t2 t3, msg ≠ .pong t1 t2 t3)
          ∧ (∀ seq first capRead tgtLat fresh info,
              msg = .audio seq first capRead tgtLat fresh info →
              GoodAudioMsg dep p seq first capRead)) := by
  set w := unifiedWorld dep p
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set frames := (w.source.brings b).map fun n => (n, w.target n)
  set now := (w.clock dep.sender).read (w.source.handed b)
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hst0 : st0.capCount = b ∧ st0.cache = st.cache ∧ st0.pend = st.pend
      ∧ st0.pongFence = st.pongFence ∧ st0.capRef = st.capRef ∧ st0.capRefRx = st.capRefRx := by
    dsimp only [st0]; split_ifs <;> exact ⟨hcc, rfl, rfl, rfl, rfl, rfl⟩
  have hcb_nn := unifiedCapBufDur_nonneg dep
  have hcr_le : ∀ rawCapRead : ℝ,
      max (now - 2 * cfg.capBufDur) (min now rawCapRead) ≤ now := fun rawCapRead =>
    max_le (by linarith) (min_le_left _ _)
  have hlag_le : Real.exp maxClockLogRate * cfg.capBufDur
      ≤ unifiedCapRefLagCap dep lookahead c u adaptTime ermWindow := by
    unfold unifiedCapRefLagCap
    have hfc := unifiedFenceCap_nonneg dep lookahead c u ha ermWindow
    have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
    have hM : (0 : ℝ) ≤ up.base.maxLat := by rw [unifiedBase_maxLat_eq]; norm_num
    have h1 : cfg.capBufDur ≤ 2 * unifiedFenceCap dep lookahead c u adaptTime ermWindow
        + (2 * up.base.maxLat + 1) * physRateBound + cfg.capBufDur := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos maxClockLogRate).le
    linarith
  have hst0_gen : ∀ st0 : UnifiedState H R ℝ,
      st0.capCount = b → st0.cache = st.cache → st0.pend = st.pend →
      st0.pongFence = st.pongFence → st0.capRef = st.capRef → st0.capRefRx = st.capRefRx →
      let o := unifiedStepHanded cfg up dep.sender st0 now frames (w.source.reported b)
      let cands := (if dep.sender = cfg.sender then o.audio else []).map
        (fun a => (a.1, a.2.1, some a.2.2)) ++ o.ctrl.map fun c => (c.1, c.2, none)
      let gated := gateSends (unifiedLaneBudget up.base)
        (fun s => if s.isSome then cfg.capBlock else 0) physRateBound now o.state.log cands
      o.state.capCount = b + 1
        ∧ (∀ e ∈ o.state.cache, GoodAudioMsg dep p e.1 e.2.1 e.2.2.1)
        ∧ o.state.pend = st.pend
        ∧ o.state.pongFence = st.pongFence
        ∧ (∀ ref refRead tgtLat, o.state.capRef = some (ref, refRead, tgtLat) →
            ∃ t_rx : Time, (w.clock dep.sender).read t_rx = o.state.capRefRx
              ∧ t_rx - w.source.capture ref
                  ≤ unifiedHostCapRefLagCap dep lookahead c u adaptTime ermWindow dep.sender)
        ∧ (∀ dst msg sym, (dst, msg, sym) ∈ gated.2 →
            (∀ t1, msg ≠ .ping t1) ∧ (∀ t1 t2 t3, msg ≠ .pong t1 t2 t3)
            ∧ (∀ seq first capRead tgtLat fresh info,
                msg = .audio seq first capRead tgtLat fresh info →
                GoodAudioMsg dep p seq first capRead)) := by
    intro st0 hcc0 hca0 hpe0 hpf0 hcr0 hcrx0
    have hgood_cur : frames.isEmpty = false → ∀ rawCapRead : ℝ,
        GoodAudioMsg dep p b ((frames.head?.map Prod.fst).getD (b * cfg.capBlock))
          (max (now - 2 * cfg.capBufDur) (min now rawCapRead)) := fun hne rawCapRead => by
      obtain ⟨hfst, hlag⟩ := unifiedWorld_brings_nonempty dep p b hne
      refine ⟨hfst, hcr_le rawCapRead, ?_⟩
      rw [hfst]; exact hlag
    dsimp only [unifiedStepHanded]
    rw [hcc0, hca0, hpe0, hpf0, hcr0, hcrx0]
    refine ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩
    · intro e he
      cases hfe : frames.isEmpty with
      | true =>
          simp only [hfe, ↓reduceIte] at he
          exact hcache e he
      | false =>
          simp only [hfe, Bool.false_eq_true, ↓reduceIte] at he
          have hmem := List.mem_of_mem_drop he
          simp only [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | rfl
          · exact hcache e hmem
          · exact hgood_cur hfe _
    · intro ref refRead tgtLat hcr'
      cases hfe : frames.isEmpty with
      | true =>
          simp only [hfe, ↓reduceIte] at hcr' ⊢
          exact hcapRef ref refRead tgtLat hcr'
      | false =>
          simp only [hfe, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hcr' ⊢
          obtain ⟨rfl, -, -⟩ := hcr'
          refine ⟨w.source.handed b, rfl, ?_⟩
          unfold unifiedHostCapRefLagCap; simp only [↓reduceIte]
          exact (hgood_cur hfe 0).2.2
    · intro dst msg sym hmem
      have hcand := gateSends_mem hmem
      simp only [List.map_nil, List.append_nil, List.mem_map] at hcand
      rcases hcand with ⟨a, ha, haeq⟩
      have hmsg : a.2.1 = msg := congrArg (fun x => x.2.1) haeq
      have hcs : dep.sender = cfg.sender := rfl
      rw [ite_eq_left hcs] at ha
      simp only [List.mem_flatMap] at ha
      rcases ha with ⟨dst', _, ha1⟩
      cases hfe : frames.isEmpty with
      | true =>
          simp only [hfe, ↓reduceIte, List.not_mem_nil] at ha1
      | false =>
          simp only [hfe, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ha1
          have heq : ∃ rawCapRead tgtLat fresh info,
              msg = .audio b ((frames.head?.map Prod.fst).getD (b * cfg.capBlock))
                (max (now - 2 * cfg.capBufDur) (min now rawCapRead)) tgtLat fresh info := by
            rw [← hmsg]
            rcases ha1 with rfl | ha_p
            · exact ⟨_, _, _, _, rfl⟩
            · split at ha_p
              · split_ifs at ha_p
                · simp only [List.mem_singleton] at ha_p
                  rcases ha_p with rfl
                  exact ⟨_, _, _, _, rfl⟩
                · cases ha_p
              · cases ha_p
          rcases heq with ⟨rawCapRead, _, _, _, rfl⟩
          refine ⟨fun _ hc => (by cases hc), fun _ _ _ hc => (by cases hc),
            fun _ _ _ _ _ _ hc => ?_⟩
          cases hc
          exact hgood_cur hfe rawCapRead
  exact hst0_gen st0 hst0.1 hst0.2.1 hst0.2.2.1 hst0.2.2.2.1 hst0.2.2.2.2.1 hst0.2.2.2.2.2

private theorem unifiedStepHost_asked_causal (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ)
    (h : H) (st : UnifiedState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ) (rep : ℝ) :
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let res := unifiedStepHost Nat.floor Int.floor cfg up h st ⟨now, .asked r outs rep⟩
    res.1.capCount = st.capCount ∧ res.1.cache = st.cache ∧ res.1.pend = st.pend
      ∧ res.1.pongFence = st.pongFence ∧ res.1.capRef = st.capRef ∧ res.1.capRefRx = st.capRefRx
      ∧ res.2.sends = [] := by
  unfold unifiedStepHost unifiedStepAsked
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem unifiedStepHost_received_causal (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (h : H) (st : UnifiedState H R ℝ)
    (m : InFlight H (Msg H R ℝ × CodedSend)) (brought : Finset ℕ)
    (hmd : m.destination = h) (hm_good : GoodInFlight dep p m)
    (hcache : h = dep.sender → ∀ e ∈ st.cache, GoodAudioMsg dep p e.1 e.2.1 e.2.2.1)
    (hpf : h ≠ dep.sender → ∀ t1 t3 t4, st.pongFence = some (t1, t3, t4) →
      ∃ s₁ s₃ s₄ : Time, s₁ < s₃ ∧ s₃ < s₄
        ∧ ((unifiedWorld dep p).clock h).read s₁ = t1
        ∧ ((unifiedWorld dep p).clock dep.sender).read s₃ = t3
        ∧ ((unifiedWorld dep p).clock h).read s₄ = t4
        ∧ t4 - t1 ≤ (2 * (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat + 1)
            * physRateBound)
    (hcr : ∀ ref refRead tgtLat, st.capRef = some (ref, refRead, tgtLat) →
      ∃ t_rx : Time, ((unifiedWorld dep p).clock h).read t_rx = st.capRefRx
        ∧ t_rx - (unifiedWorld dep p).source.capture ref
            ≤ unifiedHostCapRefLagCap dep lookahead c u adaptTime ermWindow h) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let res := unifiedStepHost Nat.floor Int.floor cfg up h st
      (toHostEvent ⟨(w.clock h).read m.arrival,
        .received m.origin m.contents brought ((w.clock h).read m.reached)⟩)
    res.1.capCount = st.capCount
      ∧ res.1.cache = st.cache
      ∧ (∀ peer t1 t2, res.1.pend peer = some (t1, t2) →
          st.pend peer = some (t1, t2)
            ∨ (peer = m.origin ∧ ∃ s₁ : Time, s₁ < m.arrival ∧ (w.clock peer).read s₁ = t1))
      ∧ (h ≠ dep.sender → ∀ t1 t3 t4, res.1.pongFence = some (t1, t3, t4) →
          ∃ s₁ s₃ s₄ : Time, s₁ < s₃ ∧ s₃ < s₄
            ∧ (w.clock h).read s₁ = t1 ∧ (w.clock dep.sender).read s₃ = t3
            ∧ (w.clock h).read s₄ = t4
            ∧ t4 - t1 ≤ (2 * up.base.maxLat + 1) * physRateBound)
      ∧ (∀ ref refRead tgtLat, res.1.capRef = some (ref, refRead, tgtLat) →
          ∃ t_rx : Time, (w.clock h).read t_rx = res.1.capRefRx
            ∧ t_rx - w.source.capture ref
                ≤ unifiedHostCapRefLagCap dep lookahead c u adaptTime ermWindow h)
      ∧ (∀ dst msg sym, (dst, msg, sym) ∈ res.2.sends →
          (∀ t1, msg ≠ .ping t1) ∧ (∀ t1 t2 t3, msg ≠ .pong t1 t2 t3)
          ∧ (∀ seq first capRead tgtLat fresh info,
              msg = .audio seq first capRead tgtLat fresh info → h = dep.sender →
              GoodAudioMsg dep p seq first capRead)) := by
  set w := unifiedWorld dep p
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set now := (w.clock h).read m.arrival
  set st0_def := if st.ticking then st else { st with epochStart := now }
  have hst0_def : st0_def.capCount = st.capCount ∧ st0_def.cache = st.cache
      ∧ st0_def.pend = st.pend ∧ st0_def.pongFence = st.pongFence
      ∧ st0_def.capRef = st.capRef ∧ st0_def.capRefRx = st.capRefRx := by
    dsimp only [st0_def]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  suffices hgen : ∀ st0 : UnifiedState H R ℝ,
      (st0.capCount = st.capCount ∧ st0.cache = st.cache ∧ st0.pend = st.pend
        ∧ st0.pongFence = st.pongFence ∧ st0.capRef = st.capRef ∧ st0.capRefRx = st.capRefRx) →
      let o := unifiedStepReceived cfg up h st0 now m.origin m.contents.1
        (brought.sort (· ≤ ·)) ((w.clock h).read m.reached)
      let cands := (if h = cfg.sender then o.audio else []).map (fun a => (a.1, a.2.1, some a.2.2))
        ++ o.ctrl.map fun c => (c.1, c.2, none)
      let gated := gateSends (unifiedLaneBudget up.base)
        (fun s => if s.isSome then cfg.capBlock else 0) physRateBound now o.state.log cands
      o.state.capCount = st.capCount
        ∧ o.state.cache = st.cache
        ∧ (∀ peer t1 t2, o.state.pend peer = some (t1, t2) →
            st.pend peer = some (t1, t2)
              ∨ (peer = m.origin ∧ ∃ s₁ : Time, s₁ < m.arrival ∧ (w.clock peer).read s₁ = t1))
        ∧ (h ≠ dep.sender → ∀ t1 t3 t4, o.state.pongFence = some (t1, t3, t4) →
            ∃ s₁ s₃ s₄ : Time, s₁ < s₃ ∧ s₃ < s₄
              ∧ (w.clock h).read s₁ = t1 ∧ (w.clock dep.sender).read s₃ = t3
              ∧ (w.clock h).read s₄ = t4
              ∧ t4 - t1 ≤ (2 * up.base.maxLat + 1) * physRateBound)
        ∧ (∀ ref refRead tgtLat, o.state.capRef = some (ref, refRead, tgtLat) →
            ∃ t_rx : Time, (w.clock h).read t_rx = o.state.capRefRx
              ∧ t_rx - w.source.capture ref
                  ≤ unifiedHostCapRefLagCap dep lookahead c u adaptTime ermWindow h)
        ∧ (∀ dst msg sym, (dst, msg, sym) ∈ gated.2 →
            (∀ t1, msg ≠ .ping t1) ∧ (∀ t1 t2 t3, msg ≠ .pong t1 t2 t3)
            ∧ (∀ seq first capRead tgtLat fresh info,
                msg = .audio seq first capRead tgtLat fresh info → h = dep.sender →
                GoodAudioMsg dep p seq first capRead)) from hgen st0_def hst0_def
  intro st0 hst0
  dsimp only [unifiedStepReceived]
  cases hc : m.contents.1 with
  | ping t1 =>
      unfold GoodInFlight at hm_good; rw [hc] at hm_good; dsimp only at hm_good
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · split_ifs <;> exact hst0.1
      · split_ifs <;> exact hst0.2.1
      · intro peer t1' t2' hp
        split_ifs at hp
        · dsimp only at hp
          by_cases hpo : peer = m.origin
          · subst hpo; rw [Function.update_self] at hp; cases hp
            exact Or.inr ⟨rfl, hm_good⟩
          · rw [Function.update_of_ne hpo] at hp; exact Or.inl (hst0.2.2.1 ▸ hp)
        · exact Or.inl (hst0.2.2.1 ▸ hp)
      · intro hh t1' t3' t4' hp; split_ifs at hp <;> exact hpf hh t1' t3' t4' (hst0.2.2.2.1 ▸ hp)
      · intro ref refRead tgtLat hcr'; split_ifs at hcr' ⊢ <;>
          exact hst0.2.2.2.2.2 ▸ hcr ref refRead tgtLat (hst0.2.2.2.2.1 ▸ hcr')
      · intro dst msg sym hs
        have hcand := gateSends_mem hs
        split_ifs at hcand <;> simp at hcand
  | pong t1 t2 t3 =>
      unfold GoodInFlight at hm_good; rw [hc] at hm_good; dsimp only at hm_good
      dsimp only
      unfold unifiedReceivePong; dsimp only
      by_cases hh : h = cfg.sender
      · rw [ite_eq_left hh]
        have hh_dep : h = dep.sender := hh
        cases hpe : unifiedPeerEdge up.base now _ with
        | none =>
            dsimp only
            refine ⟨hst0.1, hst0.2.1, fun peer t1' t2' hp => Or.inl (hst0.2.2.1 ▸ hp),
              fun hne _ _ _ _ => absurd hh_dep hne,
              fun ref refRead tgtLat hcr' => hst0.2.2.2.2.2 ▸ hcr ref refRead tgtLat
                (hst0.2.2.2.2.1 ▸ hcr'),
              fun dst msg sym hs => by have hcand := gateSends_mem hs; simp at hcand⟩
        | some e =>
            dsimp only
            refine ⟨hst0.1, hst0.2.1, fun peer t1' t2' hp => Or.inl (hst0.2.2.1 ▸ hp),
              fun hne _ _ _ _ => absurd hh_dep hne,
              fun ref refRead tgtLat hcr' => hst0.2.2.2.2.2 ▸ hcr ref refRead tgtLat
                (hst0.2.2.2.2.1 ▸ hcr'),
              fun dst msg sym hs => ?_⟩
            have hcand := gateSends_mem hs
            rw [ite_eq_left hh] at hcand
            simp only [List.map_nil, List.nil_append, List.mem_map] at hcand
            rcases hcand with ⟨x, hx, hxeq⟩
            have hmsg : x.2 = msg := congrArg (fun q => q.2.1) hxeq
            split_ifs at hx
            · simp only [List.mem_singleton] at hx; subst hx; rw [← hmsg]
              exact ⟨fun _ hc' => (by cases hc'), fun _ _ _ hc' => (by cases hc'),
                fun _ _ _ _ _ _ hc' _ => (by cases hc')⟩
            · cases hx
      · rw [ite_eq_right hh]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · split_ifs <;> exact hst0.1
        · split_ifs <;> exact hst0.2.1
        · intro peer t1' t2' hp; split_ifs at hp <;> exact Or.inl (hst0.2.2.1 ▸ hp)
        · intro hne t1' t3' t4' hpf'
          split_ifs at hpf' with hcond
          · simp only [Option.some.injEq, Prod.mk.injEq] at hpf'
            obtain ⟨rfl, rfl, rfl⟩ := hpf'
            obtain ⟨s₁, s₃, h13, h3a, hs1, hs3⟩ := hm_good (show m.origin = dep.sender from hcond.1)
            rw [hmd] at hs1
            exact ⟨s₁, s₃, m.arrival, h13, h3a, hs1, hs3, rfl, hcond.2⟩
          · exact hpf hne t1' t3' t4' (hst0.2.2.2.1 ▸ hpf')
        · intro ref refRead tgtLat hcr'
          split_ifs at hcr' ⊢ <;>
            exact hst0.2.2.2.2.2 ▸ hcr ref refRead tgtLat (hst0.2.2.2.2.1 ▸ hcr')
        · intro dst msg sym hs
          have hcand := gateSends_mem hs
          simp at hcand
  | edgeReport peer e =>
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · split_ifs <;> exact hst0.1
      · split_ifs <;> exact hst0.2.1
      · intro peer' t1' t2' hp; split_ifs at hp <;> exact Or.inl (hst0.2.2.1 ▸ hp)
      · intro hh t1' t3' t4' hp; split_ifs at hp <;> exact hpf hh t1' t3' t4' (hst0.2.2.2.1 ▸ hp)
      · intro ref refRead tgtLat hcr'
        split_ifs at hcr' ⊢ <;>
          exact hst0.2.2.2.2.2 ▸ hcr ref refRead tgtLat (hst0.2.2.2.2.1 ▸ hcr')
      · intro dst msg sym hs
        have hcand := gateSends_mem hs
        split_ifs at hcand <;> simp at hcand
  | sync info =>
      dsimp only
      unfold unifiedApplySync; dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · split_ifs <;> exact hst0.1
      · split_ifs <;> exact hst0.2.1
      · intro peer' t1' t2' hp; split_ifs at hp <;> exact Or.inl (hst0.2.2.1 ▸ hp)
      · intro hh t1' t3' t4' hp; split_ifs at hp <;> exact hpf hh t1' t3' t4' (hst0.2.2.2.1 ▸ hp)
      · intro ref refRead tgtLat hcr'
        split_ifs at hcr' ⊢ <;>
          exact hst0.2.2.2.2.2 ▸ hcr ref refRead tgtLat (hst0.2.2.2.2.1 ▸ hcr')
      · intro dst msg sym hs
        have hcand := gateSends_mem hs
        split_ifs at hcand <;> simp at hcand
  | audio seq first capRead tgtLat fresh info =>
      unfold GoodInFlight at hm_good; rw [hc] at hm_good; dsimp only at hm_good
      dsimp only
      by_cases hguard : h = cfg.sender ∨ m.origin ≠ cfg.sender
      · simp only [hguard, ↓reduceIte]
        refine ⟨hst0.1, hst0.2.1, fun peer' t1' t2' hp => Or.inl (hst0.2.2.1 ▸ hp),
          fun hh t1' t3' t4' hp => hpf hh t1' t3' t4' (hst0.2.2.2.1 ▸ hp),
          fun ref refRead tgtLat' hcr' => hst0.2.2.2.2.2 ▸ hcr ref refRead tgtLat'
            (hst0.2.2.2.2.1 ▸ hcr'),
          fun dst msg sym hs => by have hcand := gateSends_mem hs; simp at hcand⟩
      · push Not at hguard
        obtain ⟨hh_ne, horig_eq⟩ := hguard
        have hgu_f : ¬ (h = cfg.sender ∨ m.origin ≠ cfg.sender) := by tauto
        simp only [hgu_f, ↓reduceIte]
        have hgoodA := hm_good (show m.origin = dep.sender from horig_eq)
        have has_keeps : ∀ s : UnifiedState H R ℝ,
            (unifiedApplySync s info).capCount = s.capCount
              ∧ (unifiedApplySync s info).cache = s.cache
              ∧ (unifiedApplySync s info).pend = s.pend
              ∧ (unifiedApplySync s info).pongFence = s.pongFence
              ∧ (unifiedApplySync s info).capRef = s.capRef
              ∧ (unifiedApplySync s info).capRefRx = s.capRefRx := fun s => by
          unfold unifiedApplySync; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        unfold unifiedReceiveAudio; dsimp only
        set held1 := addHeld up.base.cacheCap st0.held (brought.sort (· ≤ ·))
        have hk := has_keeps { st0 with held := held1 }
        refine ⟨hk.1.trans hst0.1, hk.2.1.trans hst0.2.1,
          fun peer' t1' t2' hp => Or.inl (hst0.2.2.1 ▸ hk.2.2.1 ▸ hp),
          fun hh t1' t3' t4' hp => hpf hh t1' t3' t4' (hst0.2.2.2.1 ▸ hk.2.2.2.1 ▸ hp),
          ?_, fun dst msg sym hs => by
            have hcand := gateSends_mem hs
            rw [ite_eq_right hh_ne] at hcand
            simp only [List.map_nil, List.nil_append, List.mem_map] at hcand
            rcases hcand with ⟨a, ha, haeq⟩
            have hmsg : a.2 = msg := congrArg (fun q => q.2.1) haeq
            split at ha
            · simp only [List.mem_singleton] at ha; subst ha; rw [← hmsg]
              exact ⟨fun _ hc' => (by cases hc'), fun _ _ _ hc' => (by cases hc'),
                fun _ _ _ _ _ _ hc' _ => (by cases hc')⟩
            · cases ha⟩
        intro ref refRead tgtLat' hcr'
        split_ifs at hcr' ⊢ with hupd
        · simp only [Option.some.injEq, Prod.mk.injEq] at hcr'
          obtain ⟨rfl, -, -⟩ := hcr'
          refine ⟨m.arrival, rfl, ?_⟩
          have hfenced := (Bool.and_eq_true _ _).mp hupd |>.2
          cases hpf_eq : (unifiedApplySync { st0 with held := held1 } info).pongFence with
          | none => rw [hpf_eq] at hfenced; cases hfenced
          | some triple =>
              rcases triple with ⟨t1, t3, t4⟩
              rw [hpf_eq] at hfenced
              obtain ⟨hnt4, ht3c⟩ := decide_eq_true_eq.mp hfenced
              have hpf_st : st.pongFence = some (t1, t3, t4) := by
                rw [← hst0.2.2.2.1, ← hk.2.2.2.1]; exact hpf_eq
              obtain ⟨s₁, s₃, s₄, h13, h34, hs1, hs3, hs4, h41⟩ := hpf hh_ne t1 t3 t4 hpf_st
              have hfc_nn := unifiedFenceCap_nonneg dep lookahead c u ha ermWindow
              have hdt_rx_4 : m.arrival - s₄
                  ≤ unifiedFenceCap dep lookahead c u adaptTime ermWindow
                    * Real.exp maxClockLogRate :=
                unifiedWorld_time_sub_le_of_clock_sub dep p h hfc_nn (by rw [hs4]; exact hnt4)
              have hM_nn : (0 : ℝ) ≤ (2 * up.base.maxLat + 1) * physRateBound := by
                have hM : (0 : ℝ) ≤ up.base.maxLat := by rw [unifiedBase_maxLat_eq]; norm_num
                have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
                nlinarith
              have hdt_4_1 : s₄ - s₁
                  ≤ (2 * up.base.maxLat + 1) * physRateBound * Real.exp maxClockLogRate :=
                unifiedWorld_time_sub_le_of_clock_sub dep p h hM_nn
                  (by rw [hs4, hs1]; exact h41)
              have hdt_4_3 : s₄ - s₃
                  ≤ (2 * up.base.maxLat + 1) * physRateBound * Real.exp maxClockLogRate := by
                linarith
              have hs3_hand_cl : (w.clock dep.sender).read s₃
                  - (w.clock dep.sender).read (w.source.handed seq)
                  ≤ unifiedFenceCap dep lookahead c u adaptTime ermWindow := by
                rw [hs3]
                unfold unifiedFenceCap
                have hcap_le : capRead ≤ (w.clock dep.sender).read (w.source.handed seq) :=
                  hgoodA.2.1
                linarith [ht3c, hcap_le]
              have hdt_3_hand : s₃ - w.source.handed seq
                  ≤ unifiedFenceCap dep lookahead c u adaptTime ermWindow
                    * Real.exp maxClockLogRate :=
                unifiedWorld_time_sub_le_of_clock_sub dep p dep.sender hfc_nn hs3_hand_cl
              have hdt_hand_cap : w.source.handed seq - w.source.capture first
                  ≤ cfg.capBufDur * Real.exp maxClockLogRate := by
                linarith [hgoodA.2.2]
              unfold unifiedHostCapRefLagCap
              rw [ite_eq_right (show h ≠ dep.sender from hh_ne)]
              unfold unifiedCapRefLagCap
              linarith
        · rw [hk.2.2.2.2.2, hst0.2.2.2.2.2]
          exact hcr ref refRead tgtLat' (hst0.2.2.2.2.1 ▸ hk.2.2.2.2.1 ▸ hcr')
  | feedback fbEpoch missing stats =>
      dsimp only
      by_cases hh : h = cfg.sender
      · rw [ite_eq_left hh]
        have hh_dep : h = dep.sender := hh
        unfold unifiedReceiveFeedback; dsimp only
        refine ⟨hst0.1, hst0.2.1, fun peer' t1' t2' hp => Or.inl (hst0.2.2.1 ▸ hp),
          fun hne _ _ _ _ => absurd hh_dep hne,
          fun ref refRead tgtLat' hcr' => hst0.2.2.2.2.2 ▸ hcr ref refRead tgtLat'
            (hst0.2.2.2.2.1 ▸ hcr'),
          fun dst msg sym hs => ?_⟩
        have hcand := gateSends_mem hs
        simp only [List.map_nil, List.append_nil, List.mem_map] at hcand
        rcases hcand with ⟨a, ha, haeq⟩
        have hmsg : a.2.1 = msg := congrArg (fun x => x.2.1) haeq
        have hfold_step : ∀ (P : H × Msg H R ℝ × ℕ × ℕ → Prop)
            (step : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ) → ℕ
              → List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
            (∀ acc s, (∀ q ∈ acc.1, P q) → ∀ q ∈ (step acc s).1, P q) →
            ∀ (qs : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
              (∀ q ∈ acc.1, P q) → ∀ q ∈ (qs.foldl step acc).1, P q := by
          intro P step hstep qs
          induction qs with
          | nil => intro acc hacc; exact hacc
          | cons s ss ih => intro acc hacc; exact ih _ (hstep acc s hacc)
        have ha_ex : ∃ (info : SyncInfo R ℝ), ∃ e ∈ st.cache,
            a.2.1 = Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false info := by
          rw [ite_eq_left hh] at ha
          by_cases hpaced : ((st0.log .audioRetx m.origin).all fun x =>
              decide (3 * up.base.tick / 4 ≤ now - x.1)) = true
          · rw [ite_eq_left hpaced] at ha
            exact hfold_step (fun q => ∃ info : SyncInfo R ℝ, ∃ e ∈ st.cache,
                q.2.1 = Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false info) _
              (fun acc s hacc q hq => by
                by_cases hcond : acc.1.length < up.base.arqBatchCap
                    ∧ (!onRetxCooldown up.base.retxCooldown acc.2 now s) = true
                · rw [ite_eq_left hcond] at hq
                  cases hfind : st0.cache.find?
                      (fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ up.base.maxLat)) with
                  | none => rw [hfind] at hq; exact hacc q hq
                  | some e =>
                      rw [hfind] at hq
                      simp only [List.mem_append, List.mem_singleton] at hq
                      rcases hq with hq | rfl
                      · exact hacc q hq
                      · exact ⟨_, e, hst0.2.1 ▸ List.mem_of_find?_eq_some hfind, rfl⟩
                · rw [ite_eq_right hcond] at hq; exact hacc q hq)
              (sortNat missing.dedup) ([], st0.lastRetx m.origin) (fun _ h => by cases h) a ha
          · rw [ite_eq_right hpaced] at ha
            cases ha
        rcases ha_ex with ⟨_, e, he_mem, ha_eq⟩
        have hge := hcache hh_dep e he_mem
        rw [← hmsg, ha_eq]
        refine ⟨fun _ hc' => (by cases hc'), fun _ _ _ hc' => (by cases hc'),
          fun _ _ _ _ _ _ hca _ => ?_⟩
        cases hca
        exact hge
      · rw [ite_eq_right hh]
        refine ⟨hst0.1, hst0.2.1, fun peer' t1' t2' hp => Or.inl (hst0.2.2.1 ▸ hp),
          fun hne t1' t3' t4' hp => hpf hne t1' t3' t4' (hst0.2.2.2.1 ▸ hp),
          fun ref refRead tgtLat' hcr' => hst0.2.2.2.2.2 ▸ hcr ref refRead tgtLat'
            (hst0.2.2.2.2.1 ▸ hcr'),
          fun dst msg sym hs => by have hcand := gateSends_mem hs; simp at hcand⟩

private theorem unifiedStepHost_timer_preserves
    (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ)
    (now : ℝ) :
    let st' := (unifiedStepHost Nat.floor Int.floor cfg up h st ⟨now, .timer⟩).1
    st'.capCount = st.capCount ∧ st'.cache = st.cache
      ∧ st'.pongFence = st.pongFence ∧ st'.capRef = st.capRef
      ∧ st'.capRefRx = st.capRefRx
      ∧ (∀ peer t1 t2, st'.pend peer = some (t1, t2) → st.pend peer = some (t1, t2)) := by
  set st0_def := if st.ticking then st else { st with epochStart := now }
  have hst0_def : st0_def.capCount = st.capCount ∧ st0_def.cache = st.cache
      ∧ st0_def.pongFence = st.pongFence ∧ st0_def.capRef = st.capRef
      ∧ st0_def.capRefRx = st.capRefRx ∧ st0_def.pend = st.pend := by
    dsimp only [st0_def]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  suffices hgen : ∀ st0 : UnifiedState H R ℝ,
      (st0.capCount = st.capCount ∧ st0.cache = st.cache ∧ st0.pongFence = st.pongFence
        ∧ st0.capRef = st.capRef ∧ st0.capRefRx = st.capRefRx ∧ st0.pend = st.pend) →
      let s1 := (unifiedStepTimer cfg up h st0 now).state
      s1.capCount = st.capCount ∧ s1.cache = st.cache
        ∧ s1.pongFence = st.pongFence ∧ s1.capRef = st.capRef
        ∧ s1.capRefRx = st.capRefRx
        ∧ (∀ peer t1 t2, s1.pend peer = some (t1, t2) → st.pend peer = some (t1, t2)) from
    hgen st0_def hst0_def
  intro st0 hst0
  dsimp only [unifiedStepTimer]
  split_ifs <;>
    exact ⟨hst0.1, hst0.2.1, hst0.2.2.1, hst0.2.2.2.1, hst0.2.2.2.2.1,
      fun _ _ _ hp => hst0.2.2.2.2.2 ▸ hp⟩

private theorem unifiedStepHost_timer_causal (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (p : UnifiedSpace H R)
    (h : H) (st : UnifiedState H R ℝ) (t : Time)
    (hpend : h = dep.sender → ∀ peer t1 t2, st.pend peer = some (t1, t2) →
      ∃ s₁ : Time, s₁ < t ∧ ((unifiedWorld dep p).clock peer).read s₁ = t1) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let res := unifiedStepHost Nat.floor Int.floor cfg up h st ⟨(w.clock h).read t, .timer⟩
    res.1.capCount = st.capCount ∧ res.1.cache = st.cache
      ∧ res.1.pongFence = st.pongFence ∧ res.1.capRef = st.capRef ∧ res.1.capRefRx = st.capRefRx
      ∧ (∀ peer t1 t2, res.1.pend peer = some (t1, t2) → st.pend peer = some (t1, t2))
      ∧ (∀ dst msg sym, (dst, msg, sym) ∈ res.2.sends →
          (∀ t1, msg = .ping t1 → (w.clock h).read t = t1)
          ∧ (∀ t1 t2 t3, msg = .pong t1 t2 t3 → h = dep.sender →
              ∃ s₁ : Time, s₁ < t ∧ (w.clock dst).read s₁ = t1 ∧ (w.clock dep.sender).read t = t3)
          ∧ (∀ seq first capRead tgtLat fresh info,
              msg ≠ .audio seq first capRead tgtLat fresh info)) := by
  set w := unifiedWorld dep p
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set now := (w.clock h).read t
  have hpr := unifiedStepHost_timer_preserves cfg up h st now
  refine ⟨hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2, ?_⟩
  intro dst msg sym hs
  unfold unifiedStepHost at hs
  dsimp only at hs
  have hcand := gateSends_mem hs
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hst0_pend : st0.pend = st.pend := by dsimp only [st0]; split_ifs <;> rfl
  have hctrl : (dst, msg) ∈ (unifiedStepTimer cfg up h st0 now).ctrl := by
    have ha0 : (unifiedStepTimer cfg up h st0 now).audio = [] := by
      unfold unifiedStepTimer; dsimp only; split_ifs <;> rfl
    rw [ha0] at hcand
    simp only [ite_self, List.map_nil, List.nil_append, List.mem_map] at hcand
    rcases hcand with ⟨q, hq, hqeq⟩
    have hd : q.1 = dst := congrArg Prod.fst hqeq
    have hm : q.2 = msg := congrArg (fun z => z.2.1) hqeq
    rwa [← hd, ← hm]
  have hmem_pong : ∀ q : H × Msg H R ℝ, q ∈ ((cfg.peers h).filterMap fun peer =>
        (st0.pend peer).map fun x => (peer, Msg.pong x.1 x.2 now)) →
      (∀ t1, q.2 = .ping t1 → now = t1)
      ∧ (∀ t1 t2 t3, q.2 = .pong t1 t2 t3 → h = dep.sender →
          ∃ s₁ : Time, s₁ < t ∧ (w.clock q.1).read s₁ = t1 ∧ (w.clock dep.sender).read t = t3)
      ∧ (∀ a b d e f g, q.2 ≠ .audio a b d e f g) := fun q hq => by
    simp only [List.mem_filterMap] at hq
    rcases hq with ⟨peer, _, hsome⟩
    cases hp : st0.pend peer with
    | none => rw [hp] at hsome; cases hsome
    | some pair =>
        rcases pair with ⟨t1, t2⟩
        rw [hp] at hsome
        simp only [Option.map_some, Option.some.injEq] at hsome
        subst hsome
        refine ⟨fun _ hc => (by cases hc), fun t1' t2' t3' hc hh => ?_,
          fun _ _ _ _ _ _ hc => (by cases hc)⟩
        cases hc
        obtain ⟨s₁, hs1, hread⟩ := hpend hh peer t1 t2 (hst0_pend ▸ hp)
        exact ⟨s₁, hs1, hread, hh ▸ rfl⟩
  have hmem_ping : ∀ q : H × Msg H R ℝ, q ∈ ((cfg.peers h).map fun peer => (peer, Msg.ping now)) →
      (∀ t1, q.2 = .ping t1 → now = t1)
      ∧ (∀ t1 t2 t3, q.2 = .pong t1 t2 t3 → h = dep.sender →
          ∃ s₁ : Time, s₁ < t ∧ (w.clock q.1).read s₁ = t1 ∧ (w.clock dep.sender).read t = t3)
      ∧ (∀ a b d e f g, q.2 ≠ .audio a b d e f g) := fun q hq => by
    simp only [List.mem_map] at hq
    rcases hq with ⟨_, _, rfl⟩
    exact ⟨fun _ hc => (by cases hc; rfl), fun _ _ _ hc _ => (by cases hc),
      fun _ _ _ _ _ _ hc => (by cases hc)⟩
  unfold unifiedStepTimer at hctrl
  dsimp only at hctrl
  by_cases hh : h = cfg.sender
  · rw [ite_eq_left hh] at hctrl
    simp only [List.mem_append] at hctrl
    rcases hctrl with (hq | hq) | hq
    · exact hmem_ping _ hq
    · simp only [List.mem_map] at hq
      rcases hq with ⟨_, _, hq⟩
      have h2 : Msg.sync (unifiedSyncFor cfg up.base _ _) = msg := congrArg Prod.snd hq
      rw [← h2]
      exact ⟨fun _ hc => (by cases hc), fun _ _ _ hc _ => (by cases hc),
        fun _ _ _ _ _ _ hc => (by cases hc)⟩
    · exact hmem_pong _ hq
  · rw [ite_eq_right hh] at hctrl
    simp only [List.mem_append] at hctrl
    rcases hctrl with ((hq | hq) | hq) | hq
    · exact hmem_ping _ hq
    · split_ifs at hq
      · simp only [List.mem_filterMap] at hq
        rcases hq with ⟨_, _, hsome⟩
        split_ifs at hsome
        cases hpe : unifiedPeerEdge up.base now _ with
        | none => rw [hpe] at hsome; cases hsome
        | some _ =>
            rw [hpe] at hsome; simp only [Option.map_some, Option.some.injEq] at hsome
            have h2 : Msg.edgeReport _ _ = msg := congrArg Prod.snd hsome
            rw [← h2]
            exact ⟨fun _ hc => (by cases hc), fun _ _ _ hc _ => (by cases hc),
              fun _ _ _ _ _ _ hc => (by cases hc)⟩
      · cases hq
    · split_ifs at hq
      · cases hq
      · simp only [List.mem_singleton] at hq
        have h2 : msg = Msg.feedback _ _ _ := congrArg Prod.snd hq
        rw [h2]
        exact ⟨fun _ hc => (by cases hc), fun _ _ _ hc _ => (by cases hc),
          fun _ _ _ _ _ _ hc => (by cases hc)⟩
    · exact hmem_pong _ hq

private theorem unifiedHostStateAt_step_views (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+)
    (st : CodedState H R (Msg H R ℝ)) (h : H) (t : Time)
    (obs : Observation H R (Msg H R ℝ × CodedSend)) (h' : H) :
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    (runUnifiedHostStep Nat.floor Int.floor cfg up h'
      (((st.handle σ w la h t obs).views h').map toHostEvent)).1
      = if h' = h then
          (unifiedStepHost Nat.floor Int.floor cfg up h
            (runUnifiedHostStep Nat.floor Int.floor cfg up h
              ((st.views h).map toHostEvent)).1
            (toHostEvent ⟨(w.clock h).read t, obs⟩)).1
        else
          (runUnifiedHostStep Nat.floor Int.floor cfg up h'
            ((st.views h').map toHostEvent)).1 := by
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  dsimp only
  rw [handle_views_eq σ w la st h t obs]
  by_cases hh : h' = h
  · subst hh
    simp only [↓reduceIte, Function.update_self, List.map_append, List.map_singleton]
    unfold runUnifiedHostStep
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  · simp only [hh, ↓reduceIte, Function.update_of_ne hh]

/-- **Inductive proof of `UnifiedCausalInv` for every step `n : ℕ`** on every outcome `p` of
`UnifiedWorld`. -/
private theorem unifiedCausalInv_states (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (la : ℕ+) :
    ∀ n : ℕ, UnifiedCausalInv dep lookahead c u adaptTime ermWindow p la n := by
  set w := unifiedWorld dep p
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  intro n
  induction n with
  | zero =>
      refine ⟨rfl, fun _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
        fun _ _ _ _ h => (by cases h)⟩
  | succ n ih =>
      set st := σ.states w la n
      have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
      have hsucc_eq : σ.states w la (n + 1) = st.step σ w la := rfl
      cases he : earliest (st.toState.key w) st.toState.due with
      | none =>
          have hst_eq : σ.states w la (n + 1) = st := by
            rw [hsucc_eq]; unfold CodedState.step; rw [he]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only; unfold unifiedHostStateAt; rw [hst_eq]; exact ih.capCount_eq
          · dsimp only; intro e he'; unfold unifiedHostStateAt at he'; rw [hst_eq] at he'
            exact ih.cache_good e he'
          · dsimp only; intro peer t1 t2 hp; unfold unifiedHostStateAt at hp; rw [hst_eq] at hp ⊢
            exact ih.pend_good peer t1 t2 hp
          · dsimp only; intro m hm; rw [hst_eq] at hm; exact ih.inFlight_good m hm
          · dsimp only; intro h' t1 t3 t4 hne hp; unfold unifiedHostStateAt at hp; rw [hst_eq] at hp
            exact ih.pongFence_good h' t1 t3 t4 hne hp
          · dsimp only; intro h' ref refRead tgtLat hcr
            unfold unifiedHostStateAt at hcr ⊢; rw [hst_eq] at hcr ⊢
            exact ih.capRef_good h' ref refRead tgtLat hcr
      | some due =>
          have hmem_due := (earliest_spec _ _ _ he).1
          have htime_eq : σ.eventTime w la n = (st.toState.key w due).1 := by
            unfold CodedSolution.eventTime; simp [st, he]
          have hdue_step : (st.step σ w la).toState.DueFrom w (st.toState.key w due).1 :=
            st.step_dueFrom σ w la he (htime_eq ▸ hdue_cur)
          have hpend_keep :
              (∀ peer t1 t2,
                (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la
                  dep.sender (n + 1)).pend peer = some (t1, t2) →
                (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la dep.sender n).pend
                  peer = some (t1, t2)) →
              ∀ peer t1 t2,
                (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la
                  dep.sender (n + 1)).pend peer = some (t1, t2) →
                ∃ s₁ a₂ : Time, s₁ < a₂ ∧ (σ.states w la (n + 1)).toState.DueFrom w a₂
                  ∧ (w.clock peer).read s₁ = t1 := fun hsub peer t1 t2 hp => by
            obtain ⟨s₁, a₂, h12, hda, hs1⟩ := ih.pend_good peer t1 t2 (hsub peer t1 t2 hp)
            have ha_le : a₂ ≤ (st.toState.key w due).1 := dueFrom_le_of_mem_due hda hmem_due
            exact ⟨s₁, a₂, h12, dueFrom_mono_time ha_le hdue_step, hs1⟩
          rcases st.toState.mem_due hmem_due with
            rfl | ⟨r, rfl⟩ | ⟨idx, hidx, rfl⟩ | ⟨idx, hidx, rfl⟩
          · -- Case 1: `.handed st.handedNext`
            set b := st.handedNext
            have hst1 : σ.states w la (n + 1)
                = { st.handle σ w la dep.sender (w.source.handed b)
                    (.handed ((w.source.brings b).map fun k => (k, w.target k))
                      (w.source.reported b)) with handedNext := b + 1 } := by
              rw [hsucc_eq]; unfold CodedState.step; rw [he]; rfl
            have hhc := unifiedStepHost_handed_causal dep lookahead c u ha ermWindow p
              (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la dep.sender n) b
              ih.capCount_eq ih.cache_good (ih.capRef_good dep.sender)
            have hview : ∀ h',
                unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h' (n + 1)
                = if h' = dep.sender then
                    (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                      (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la dep.sender n)
                      (toHostEvent ⟨(w.clock dep.sender).read (w.source.handed b),
                        .handed ((w.source.brings b).map fun k => (k, w.target k))
                          (w.source.reported b)⟩)).1
                  else unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h' n := by
              intro h'
              unfold unifiedHostStateAt
              rw [hst1]
              exact unifiedHostStateAt_step_views dep lookahead c u adaptTime ermWindow w la st
                dep.sender (w.source.handed b) _ h'
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only; rw [hview dep.sender, ite_eq_left rfl, hst1]; exact hhc.1
            · dsimp only; rw [hview dep.sender, ite_eq_left rfl]; exact hhc.2.1
            · exact hpend_keep fun peer t1 t2 hp => by
                rw [hview dep.sender, ite_eq_left rfl, hhc.2.2.1] at hp; exact hp
            · dsimp only; intro m hm
              rw [hst1] at hm
              dsimp only [CodedState.handle] at hm
              rcases mem_sendAll_inFlight_exact w dep.sender (w.source.handed b) _ _ _ hm with
                hm0 | ⟨s, hs, horig, hdest, hmsg, q, hdel⟩
              · exact ih.inFlight_good m hm0
              · unfold σ unifiedSolution at hs
                simp only [HostAction.toCodedAction, List.mem_map, List.map_append,
                  List.map_singleton] at hs
                rcases hs with ⟨s0, hs0, hseq⟩
                have hs_eq : s0.2.1 = m.contents.1 := by
                  rw [hmsg]; exact congrArg (fun z => z.2.1) hseq
                have hrun : (runUnifiedHostStep Nat.floor Int.floor cfg up dep.sender
                    ((st.views dep.sender).map toHostEvent
                      ++ [toHostEvent ⟨(w.clock dep.sender).read (w.source.handed b),
                        .handed ((w.source.brings b).map fun k => (k, w.target k))
                          (w.source.reported b)⟩])).2
                    = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                        (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la dep.sender n)
                        (toHostEvent ⟨(w.clock dep.sender).read (w.source.handed b),
                          .handed ((w.source.brings b).map fun k => (k, w.target k))
                            (w.source.reported b)⟩)).2 := by
                  unfold runUnifiedHostStep unifiedHostStateAt
                  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
                rw [hrun] at hs0
                have hmg := hhc.2.2.2.2.2 s0.1 s0.2.1 s0.2.2 hs0
                unfold GoodInFlight; dsimp only
                cases hmc : m.contents.1 with
                | ping t1 => exact absurd (hs_eq.trans hmc) (hmg.1 t1)
                | pong t1 t2 t3 => exact absurd (hs_eq.trans hmc) (hmg.2.1 t1 t2 t3)
                | audio seq first capRead tgtLat fresh info =>
                    intro _
                    exact hmg.2.2 seq first capRead tgtLat fresh info (hs_eq.trans hmc)
                | edgeReport _ _ => trivial
                | sync _ => trivial
                | feedback _ _ _ => trivial
            · dsimp only; intro h' t1 t3 t4 hne hp
              rw [hview h', ite_eq_right hne] at hp
              exact ih.pongFence_good h' t1 t3 t4 hne hp
            · dsimp only; intro h' ref refRead tgtLat hcr
              rw [hview h'] at hcr ⊢
              by_cases hh : h' = dep.sender
              · subst hh; simp only [↓reduceIte] at hcr ⊢
                exact hhc.2.2.2.2.1 ref refRead tgtLat hcr
              · simp only [hh, ↓reduceIte] at hcr ⊢; exact ih.capRef_good h' ref refRead tgtLat hcr
          · -- Case 2: `.asked r (st.askedNext r)`
            set b := st.askedNext r
            have hst1 : σ.states w la (n + 1)
                = { st.handle σ w la (w.host r) ((w.speaker r).asked b)
                    (.asked r ((w.speaker r).block b) ((w.speaker r).reported b)) with
                    askedNext := Function.update st.askedNext r (b + 1) } := by
              rw [hsucc_eq]; unfold CodedState.step; rw [he]
            have hac := unifiedStepHost_asked_causal dep lookahead c u adaptTime ermWindow
              (w.host r)
              (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n)
              ((w.clock (w.host r)).read ((w.speaker r).asked b)) r ((w.speaker r).block b)
              ((w.speaker r).reported b)
            have hview : ∀ h',
                unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h' (n + 1)
                = if h' = w.host r then
                    (unifiedStepHost Nat.floor Int.floor cfg up (w.host r)
                      (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n)
                      ⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
                        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).1
                  else unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h' n := by
              intro h'
              unfold unifiedHostStateAt
              rw [hst1]
              exact unifiedHostStateAt_step_views dep lookahead c u adaptTime ermWindow w la st
                (w.host r) ((w.speaker r).asked b) _ h'
            have hkeep_all : ∀ h',
                let s1 := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h' (n + 1)
                let s0 := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h' n
                s1.capCount = s0.capCount ∧ s1.cache = s0.cache ∧ s1.pend = s0.pend
                  ∧ s1.pongFence = s0.pongFence ∧ s1.capRef = s0.capRef
                  ∧ s1.capRefRx = s0.capRefRx := fun h' => by
              dsimp only
              rw [hview h']
              by_cases hh : h' = w.host r
              · subst hh; rw [ite_eq_left rfl]
                exact ⟨hac.1, hac.2.1, hac.2.2.1, hac.2.2.2.1, hac.2.2.2.2.1, hac.2.2.2.2.2.1⟩
              · rw [ite_eq_right hh]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only; rw [(hkeep_all dep.sender).1, hst1]
              have hhn : (st.handle σ w la (w.host r) ((w.speaker r).asked b)
                    (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))).handedNext
                  = st.handedNext :=
                (handle_counts σ w la st (w.host r) ((w.speaker r).asked b)
                  (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))).1
              exact ih.capCount_eq.trans hhn.symm
            · dsimp only; rw [(hkeep_all dep.sender).2.1]; exact ih.cache_good
            · exact hpend_keep fun peer t1 t2 hp => by
                rw [(hkeep_all dep.sender).2.2.1] at hp; exact hp
            · dsimp only; intro m hm
              rw [hst1] at hm
              dsimp only [CodedState.handle] at hm
              rcases mem_sendAll_inFlight_exact w (w.host r) ((w.speaker r).asked b) _ _ _ hm with
                hm0 | ⟨s, hs, -⟩
              · exact ih.inFlight_good m hm0
              · unfold σ unifiedSolution at hs
                simp only [HostAction.toCodedAction, List.mem_map, List.map_append,
                  List.map_singleton] at hs
                rcases hs with ⟨s0, hs0, -⟩
                have hrun : (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r)
                    ((st.views (w.host r)).map toHostEvent
                      ++ [toHostEvent ⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
                        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).2
                    = (unifiedStepHost Nat.floor Int.floor cfg up (w.host r)
                        (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n)
                        ⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
                          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).2 := by
                  unfold runUnifiedHostStep unifiedHostStateAt
                  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
                rw [hrun, hac.2.2.2.2.2.2] at hs0; cases hs0
            · dsimp only; intro h' t1 t3 t4 hne hp
              rw [(hkeep_all h').2.2.2.1] at hp
              exact ih.pongFence_good h' t1 t3 t4 hne hp
            · dsimp only; intro h' ref refRead tgtLat hcr
              rw [(hkeep_all h').2.2.2.2.1] at hcr
              rw [(hkeep_all h').2.2.2.2.2]
              exact ih.capRef_good h' ref refRead tgtLat hcr
          · -- Case 3: `.arrival idx`
            have hidx' : idx < st.inFlight.length := hidx
            set m0 := st.inFlight[idx]
            set stE : CodedState H R (Msg H R ℝ) :=
              { st with inFlight := st.inFlight.eraseIdx idx }
            have hm0_good : GoodInFlight dep p m0 := ih.inFlight_good m0 (List.getElem_mem hidx')
            have hst1 : σ.states w la (n + 1)
                = stE.handle σ w la m0.destination m0.arrival
                    (.received m0.origin m0.contents (st.brought m0)
                      ((w.clock m0.destination).read m0.reached)) := by
              rw [hsucc_eq]; unfold CodedState.step; rw [he]; dsimp only
              rw [List.getElem?_eq_getElem hidx']
            have hrc := unifiedStepHost_received_causal dep lookahead c u ha ermWindow p
              m0.destination
              (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la m0.destination n)
              m0 (st.brought m0) rfl hm0_good
              (fun hh => hh ▸ ih.cache_good)
              (fun hh t1 t3 t4 => ih.pongFence_good m0.destination t1 t3 t4 hh)
              (ih.capRef_good m0.destination)
            have hview : ∀ h',
                unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h' (n + 1)
                = if h' = m0.destination then
                    (unifiedStepHost Nat.floor Int.floor cfg up m0.destination
                      (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la
                        m0.destination n)
                      (toHostEvent ⟨(w.clock m0.destination).read m0.arrival,
                        .received m0.origin m0.contents (st.brought m0)
                          ((w.clock m0.destination).read m0.reached)⟩)).1
                  else unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h' n := by
              intro h'
              unfold unifiedHostStateAt
              rw [hst1]
              exact unifiedHostStateAt_step_views dep lookahead c u adaptTime ermWindow w la stE
                m0.destination m0.arrival _ h'
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only; rw [hview dep.sender, hst1]
              have hhn : (stE.handle σ w la m0.destination m0.arrival
                    (.received m0.origin m0.contents (st.brought m0)
                      ((w.clock m0.destination).read m0.reached))).handedNext
                  = st.handedNext :=
                (handle_counts σ w la stE m0.destination m0.arrival
                  (.received m0.origin m0.contents (st.brought m0)
                    ((w.clock m0.destination).read m0.reached))).1
              rw [hhn]
              by_cases hh : dep.sender = m0.destination
              · rw [ite_eq_left hh, hrc.1]; exact hh ▸ ih.capCount_eq
              · rw [ite_eq_right hh]; exact ih.capCount_eq
            · dsimp only; rw [hview dep.sender]
              by_cases hh : dep.sender = m0.destination
              · rw [ite_eq_left hh, hrc.2.1]; exact hh ▸ ih.cache_good
              · rw [ite_eq_right hh]; exact ih.cache_good
            · dsimp only; intro peer t1 t2 hp
              rw [hview dep.sender] at hp
              by_cases hh : dep.sender = m0.destination
              · rw [ite_eq_left hh] at hp
                rcases hrc.2.2.1 peer t1 t2 hp with hp0 | ⟨rfl, s₁, hs1, hread⟩
                · obtain ⟨s₁, a₂, h12, hda, hread⟩ := ih.pend_good peer t1 t2 (hh ▸ hp0)
                  have ha_le : a₂ ≤ (st.toState.key w (.arrival idx)).1 :=
                    dueFrom_le_of_mem_due hda hmem_due
                  exact ⟨s₁, a₂, h12, dueFrom_mono_time ha_le hdue_step, hread⟩
                · have hkey : (st.toState.key w (.arrival idx)).1 = m0.arrival := by
                    simp [State.key, List.getElem?_eq_getElem hidx, m0]
                  exact ⟨s₁, m0.arrival, hs1, hkey ▸ hdue_step, hread⟩
              · rw [ite_eq_right hh] at hp
                obtain ⟨s₁, a₂, h12, hda, hread⟩ := ih.pend_good peer t1 t2 hp
                have ha_le : a₂ ≤ (st.toState.key w (.arrival idx)).1 :=
                  dueFrom_le_of_mem_due hda hmem_due
                exact ⟨s₁, a₂, h12, dueFrom_mono_time ha_le hdue_step, hread⟩
            · dsimp only; intro m hm
              rw [hst1] at hm
              dsimp only [CodedState.handle] at hm
              rcases mem_sendAll_inFlight_exact w m0.destination m0.arrival _ _ _ hm with
                hm0 | ⟨s, hs, horig, _, hmsg, _, _⟩
              · exact ih.inFlight_good m (List.mem_of_mem_eraseIdx hm0)
              · unfold σ unifiedSolution at hs
                simp only [HostAction.toCodedAction, List.mem_map, List.map_append,
                  List.map_singleton] at hs
                rcases hs with ⟨s0, hs0, hseq⟩
                have hs_eq : s0.2.1 = m.contents.1 := by
                  rw [hmsg]; exact congrArg (fun z => z.2.1) hseq
                have hrun : (runUnifiedHostStep Nat.floor Int.floor cfg up m0.destination
                    ((stE.views m0.destination).map toHostEvent
                      ++ [toHostEvent ⟨(w.clock m0.destination).read m0.arrival,
                        .received m0.origin m0.contents (st.brought m0)
                          ((w.clock m0.destination).read m0.reached)⟩])).2
                    = (unifiedStepHost Nat.floor Int.floor cfg up m0.destination
                        (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la
                          m0.destination n)
                        (toHostEvent ⟨(w.clock m0.destination).read m0.arrival,
                          .received m0.origin m0.contents (st.brought m0)
                            ((w.clock m0.destination).read m0.reached)⟩)).2 := by
                  unfold runUnifiedHostStep unifiedHostStateAt
                  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
                rw [hrun] at hs0
                have hmg := hrc.2.2.2.2.2 s0.1 s0.2.1 s0.2.2 hs0
                unfold GoodInFlight; dsimp only
                cases hmc : m.contents.1 with
                | ping t1 => exact absurd (hs_eq.trans hmc) (hmg.1 t1)
                | pong t1 t2 t3 => exact absurd (hs_eq.trans hmc) (hmg.2.1 t1 t2 t3)
                | audio seq first capRead tgtLat fresh info =>
                    intro hms
                    exact hmg.2.2 seq first capRead tgtLat fresh info (hs_eq.trans hmc)
                      (horig.symm.trans hms)
                | edgeReport _ _ => trivial
                | sync _ => trivial
                | feedback _ _ _ => trivial
            · dsimp only; intro h' t1 t3 t4 hne hp
              rw [hview h'] at hp
              by_cases hh : h' = m0.destination
              · subst hh; simp only [↓reduceIte] at hp; exact hrc.2.2.2.1 hne t1 t3 t4 hp
              · simp only [hh, ↓reduceIte] at hp; exact ih.pongFence_good h' t1 t3 t4 hne hp
            · dsimp only; intro h' ref refRead tgtLat hcr
              rw [hview h'] at hcr ⊢
              by_cases hh : h' = m0.destination
              · subst hh; simp only [↓reduceIte] at hcr ⊢
                exact hrc.2.2.2.2.1 ref refRead tgtLat hcr
              · simp only [hh, ↓reduceIte] at hcr ⊢; exact ih.capRef_good h' ref refRead tgtLat hcr
          · -- Case 4: `.timer idx`
            have hidx' : idx < st.timers.length := hidx
            set u0 := st.timers[idx]
            set stE : CodedState H R (Msg H R ℝ) := { st with timers := st.timers.eraseIdx idx }
            have hst1 : σ.states w la (n + 1) = stE.handle σ w la u0.host u0.time .timer := by
              rw [hsucc_eq]; unfold CodedState.step; rw [he]; dsimp only
              rw [List.getElem?_eq_getElem hidx']
            have hpend_u0 : u0.host = dep.sender → ∀ peer t1 t2,
                (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la u0.host n).pend peer
                  = some (t1, t2) →
                ∃ s₁ : Time, s₁ < u0.time ∧ (w.clock peer).read s₁ = t1 :=
              fun hh peer t1 t2 hp => by
              obtain ⟨s₁, a₂, h12, hda, hread⟩ := ih.pend_good peer t1 t2 (hh ▸ hp)
              have ha_le : a₂ ≤ u0.time := hda.2.2.2 u0 (List.getElem_mem hidx')
              exact ⟨s₁, lt_of_lt_of_le h12 ha_le, hread⟩
            have htc := unifiedStepHost_timer_causal dep lookahead c u adaptTime ermWindow p
              u0.host (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la u0.host n)
              u0.time hpend_u0
            have hview : ∀ h',
                unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h' (n + 1)
                = if h' = u0.host then
                    (unifiedStepHost Nat.floor Int.floor cfg up u0.host
                      (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la u0.host n)
                      ⟨(w.clock u0.host).read u0.time, .timer⟩).1
                  else unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la h' n := by
              intro h'
              unfold unifiedHostStateAt
              rw [hst1]
              exact unifiedHostStateAt_step_views dep lookahead c u adaptTime ermWindow w la stE
                u0.host u0.time .timer h'
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only; rw [hview dep.sender, hst1]
              have hhn : (stE.handle σ w la u0.host u0.time .timer).handedNext = st.handedNext :=
                (handle_counts σ w la stE u0.host _ _).1
              rw [hhn]
              by_cases hh : dep.sender = u0.host
              · rw [ite_eq_left hh, htc.1]; exact hh ▸ ih.capCount_eq
              · rw [ite_eq_right hh]; exact ih.capCount_eq
            · dsimp only; rw [hview dep.sender]
              by_cases hh : dep.sender = u0.host
              · rw [ite_eq_left hh, htc.2.1]; exact hh ▸ ih.cache_good
              · rw [ite_eq_right hh]; exact ih.cache_good
            · exact hpend_keep fun peer t1 t2 hp => by
                rw [hview dep.sender] at hp
                by_cases hh : dep.sender = u0.host
                · rw [ite_eq_left hh] at hp; exact hh ▸ htc.2.2.2.2.2.1 peer t1 t2 hp
                · rw [ite_eq_right hh] at hp; exact hp
            · dsimp only; intro m hm
              rw [hst1] at hm
              dsimp only [CodedState.handle] at hm
              rcases mem_sendAll_inFlight_exact w u0.host u0.time _ _ _ hm with
                hm0 | ⟨s, hs, horig, hdest, hmsg, q, hdel⟩
              · exact ih.inFlight_good m hm0
              · unfold σ unifiedSolution at hs
                simp only [HostAction.toCodedAction, List.mem_map, List.map_append,
                  List.map_singleton] at hs
                rcases hs with ⟨s0, hs0, hseq⟩
                have hs_dst : s0.1 = m.destination := by
                  rw [hdest]; exact congrArg Prod.fst hseq
                have hs_msg : s0.2.1 = m.contents.1 := by
                  rw [hmsg]; exact congrArg (fun z => z.2.1) hseq
                have hrun : (runUnifiedHostStep Nat.floor Int.floor cfg up u0.host
                    ((stE.views u0.host).map toHostEvent
                      ++ [toHostEvent ⟨(w.clock u0.host).read u0.time, .timer⟩])).2
                    = (unifiedStepHost Nat.floor Int.floor cfg up u0.host
                        (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la u0.host n)
                        ⟨(w.clock u0.host).read u0.time, .timer⟩).2 := by
                  unfold runUnifiedHostStep unifiedHostStateAt
                  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
                rw [hrun] at hs0
                have hmg := htc.2.2.2.2.2.2 s0.1 s0.2.1 s0.2.2 hs0
                have hafter : u0.time < m.arrival := w.network.after _ _ _ _ _ hdel
                unfold GoodInFlight; dsimp only
                cases hmc : m.contents.1 with
                | ping t1 =>
                    exact ⟨u0.time, hafter, horig ▸ hmg.1 t1 (hs_msg.trans hmc)⟩
                | pong t1 t2 t3 =>
                    intro hms
                    obtain ⟨s₁, hs1, hread1, hread3⟩ :=
                      hmg.2.1 t1 t2 t3 (hs_msg.trans hmc) (horig.symm.trans hms)
                    exact ⟨s₁, u0.time, hs1, hafter, hs_dst ▸ hread1, hread3⟩
                | audio seq first capRead tgtLat fresh info =>
                    exact absurd (hs_msg.trans hmc) (hmg.2.2 seq first capRead tgtLat fresh info)
                | edgeReport _ _ => trivial
                | sync _ => trivial
                | feedback _ _ _ => trivial
            · dsimp only; intro h' t1 t3 t4 hne hp
              rw [hview h'] at hp
              by_cases hh : h' = u0.host
              · subst hh; simp only [↓reduceIte] at hp
                exact ih.pongFence_good u0.host t1 t3 t4 hne (htc.2.2.1 ▸ hp)
              · simp only [hh, ↓reduceIte] at hp; exact ih.pongFence_good h' t1 t3 t4 hne hp
            · dsimp only; intro h' ref refRead tgtLat hcr
              rw [hview h'] at hcr ⊢
              by_cases hh : h' = u0.host
              · subst hh; simp only [↓reduceIte] at hcr ⊢
                rw [htc.2.2.2.2.1]
                exact ih.capRef_good u0.host ref refRead tgtLat (htc.2.2.2.1 ▸ hcr)
              · simp only [hh, ↓reduceIte] at hcr ⊢
                exact ih.capRef_good h' ref refRead tgtLat hcr

private theorem playSample_mem_guard (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℝ)
    (k : ℕ) (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) {j : ℕ} {x : ℝ}
    (hmem : (j, x) ∈ (playSample p guard target k acc).2.2) :
    (j, x) ∈ acc.2.2 ∨ (j = k ∧ guard x = true) := by
  unfold playSample at hmem
  dsimp only at hmem
  split_ifs at hmem with hg
  · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with hmem | ⟨rfl, rfl⟩
    · exact Or.inl hmem
    · exact Or.inr ⟨rfl, hg⟩
  · exact Or.inl hmem

private theorem playBlock_mem_guard (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) (outs : List ℕ) {j : ℕ} {x : ℝ}
    (hmem : (j, x) ∈ (playBlock p guard target last lqr outs).2.2) :
    guard x = true := by
  have hfold : ∀ (l : List ℕ) (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)),
      (∀ z ∈ acc.2.2, guard z.2 = true) →
      ∀ z ∈ (l.foldl (fun a k => playSample p guard (target k) k a) acc).2.2, guard z.2 = true := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons k ks ih =>
        intro acc hacc
        refine ih (playSample p guard (target k) k acc) fun z hz => ?_
        rcases playSample_mem_guard p guard (target k) k acc hz with hz0 | ⟨-, hg⟩
        · exact hacc z hz0
        · exact hg
  exact hfold outs (last, lqr, []) (fun _ h => by cases h) (j, x) hmem

/-- **Deterministic sample-time lag bound for every played sample of `unifiedSolution`:**
whenever `(unifiedSolution ...).plays (unifiedWorld dep p) lookahead r k = some x`, the true
sample playout time `(w.speaker r).out k` and the interpolated capture time `w.captured x` satisfy
`-Real.exp maxClockLogRate / dep.rate ≤ out k - captured x ≤ unifiedHardLatencyCap - exp κ / rate`.
-/
theorem unifiedSolution_played_sample_lag_bounds_host (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (r : Fin R) {k : ℕ} {x : ℝ}
    (hx : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
      (unifiedWorld dep p) lookahead r k = some x) :
    let w := unifiedWorld dep p
    let L := unifiedHostHardLatencyCap dep lookahead c u adaptTime ermWindow (w.host r)
    0 ≤ x
      ∧ -(Real.exp maxClockLogRate / dep.rate) ≤ (w.speaker r).out k - w.captured x
      ∧ (w.speaker r).out (k + 1) - w.source.capture ⌊x⌋₊ ≤ L
      ∧ (w.speaker r).out k - w.captured x ≤ L := by
  set w := unifiedWorld dep p
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  obtain ⟨hx0, hcap_lt⟩ := codedSolution_plays_capture_lt_out σ w lookahead r k hx
  have hfl_eq : ⌊x⌋.toNat = ⌊x⌋₊ := by
    rw [Int.floor_eq_iff.mpr ⟨Nat.floor_le hx0, by exact_mod_cast Nat.lt_floor_add_one x⟩]
    exact Int.toNat_natCast ⌊x⌋₊
  rw [hfl_eq] at hcap_lt
  have hcap_x_sub : w.captured x - w.source.capture ⌊x⌋₊ ≤ Real.exp maxClockLogRate / dep.rate := by
    unfold World.captured
    have hstep := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ ⌊x⌋₊)).2
    have h1 : ((((⌊x⌋₊ + 1 : ℕ) : ℝ) - (⌊x⌋₊ : ℝ)) / dep.rate) = 1 / dep.rate := by
      push_cast; ring
    rw [h1, mul_one_div] at hstep
    have hfrac_le : x - (⌊x⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one x]
    have hstep_nn : 0 ≤ w.source.capture (⌊x⌋₊ + 1) - w.source.capture ⌊x⌋₊ :=
      sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self _)).le
    nlinarith
  have hcap_x_ge : w.source.capture ⌊x⌋₊ ≤ w.captured x := by
    unfold World.captured
    have hfrac_nn : 0 ≤ x - (⌊x⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hx0)
    have hstep_nn : 0 ≤ w.source.capture (⌊x⌋₊ + 1) - w.source.capture ⌊x⌋₊ :=
      sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self _)).le
    nlinarith
  obtain ⟨b, n, hkb, _, he, hact⟩ := exists_asked_step_of_plays σ w lookahead hx
  set st := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w lookahead (w.host r) n
  set now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  have hg_true :
      unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st now x = true := by
    have hact_eq : (σ (w.host r) ((σ.states w lookahead n).views (w.host r)
          ++ [⟨now, .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k
        = playAt (playBlock up.base
            (unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st now)
            (unifiedAskedTarget dep lookahead c u adaptTime ermWindow (w.host r) st now r
              ((w.speaker r).block b) ((w.speaker r).reported b))
            (st.lastPlayed r) (st.lqr r) ((w.speaker r).block b)).2.2 k := by
      change playAt (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep) up
          (w.host r) ((((σ.states w lookahead n).views (w.host r))
            ++ [(⟨now, .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩ :
              Event H R (Msg H R ℝ × CodedSend))]).map toHostEvent)).2.plays k = _
      rw [List.map_append, List.map_singleton]
      have hrun : (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep) up
          (w.host r) (((σ.states w lookahead n).views (w.host r)).map toHostEvent
            ++ [toHostEvent ⟨now, .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).2
          = (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep) up (w.host r) st
              ⟨now, .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).2 := by
        unfold runUnifiedHostStep st unifiedHostStateAt
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hrun]
      exact congrArg (fun l => playAt l k)
        (by
          have := (unifiedStepHost_asked_exact_aux dep lookahead c u adaptTime ermWindow (w.host r)
            st now r ((w.speaker r).block b) ((w.speaker r).reported b))
          exact this)
    rw [hact_eq] at hact
    exact playBlock_mem_guard _ _ _ _ _ _ (playAt_mem hact)
  obtain ⟨ref, refRead, tgtLat, hcr, href_le, _, hfresh⟩ :=
    unifiedAskedGuard_ageBounded dep lookahead c u adaptTime ermWindow (w.host r) st hg_true
  have hinv := unifiedCausalInv_states dep lookahead c u ha ermWindow p lookahead n
  obtain ⟨t_rx, ht_rx_read, hlag_rx⟩ := hinv.capRef_good (w.host r) ref refRead tgtLat hcr
  have hM_nn : (0 : ℝ) ≤ (up.base.maxLat + 1) * physRateBound := by
    have hM : (0 : ℝ) ≤ up.base.maxLat := by rw [unifiedBase_maxLat_eq]; norm_num
    have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
    nlinarith
  have hdt_ask_rx : (w.speaker r).asked b - t_rx
      ≤ (up.base.maxLat + 1) * physRateBound * Real.exp maxClockLogRate :=
    unifiedWorld_time_sub_le_of_clock_sub dep p (w.host r) hM_nn
      (by rw [ht_rx_read]; exact hfresh)
  have hdt_out_ask : (w.speaker r).out (k + 1) - (w.speaker r).asked b ≤ depMaxLeadBlock dep := by
    have hmem := (mem_block_iff (w.speaker r) b k).1 hkb
    have hfirst_b : (w.speaker r).first b = b * dep.devBlockSize (some (dep.device r)) := rfl
    have hfirst_b1 :
        (w.speaker r).first (b + 1) = (b + 1) * dep.devBlockSize (some (dep.device r)) := rfl
    have hk1_le : k + 1 ≤ (b + 1) * dep.devBlockSize (some (dep.device r)) := by
      rw [hfirst_b1] at hmem; omega
    have hsub_out := (unifiedWorld_out_sub_bounds dep p r
      (by rw [hfirst_b] at hmem; omega : b * dep.devBlockSize (some (dep.device r)) ≤ k + 1)).2
    have hdiff_le : (((k + 1 : ℕ) : ℝ) - ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ))
          / dep.rate
        ≤ (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate := by
      refine div_le_div_of_nonneg_right ?_ dep.rate_pos.le
      have hnat : k + 1 - b * dep.devBlockSize (some (dep.device r))
          ≤ dep.devBlockSize (some (dep.device r)) := by
        have h1 : (b + 1) * dep.devBlockSize (some (dep.device r))
            = b * dep.devBlockSize (some (dep.device r))
              + dep.devBlockSize (some (dep.device r)) := by ring
        omega
      have hle_b : b * dep.devBlockSize (some (dep.device r)) ≤ k + 1 := by
        rw [hfirst_b] at hmem; omega
      have hcast : ((k + 1 : ℕ) : ℝ) - ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)
          = ((k + 1 - b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle_b]
      rw [hcast]; exact_mod_cast hnat
    have hasked_ge : (w.speaker r).out (b * dep.devBlockSize (some (dep.device r)))
        - Real.exp maxClockLogRate * dep.speakerLead r ≤ (w.speaker r).asked b := by
      have h1 : PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b
          ≤ (w.speaker r).asked b :=
        GenerativeWorld.le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _
      have h2 : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
          ≤ PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b := by
        unfold PathSample.speakerPrePause
        refine le_trans ?_ (StreamingWorld.le_fifoMax _ b)
        exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..)
      have h3 : (w.speaker r).out (b * dep.devBlockSize (some (dep.device r)))
          - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
          ≤ Real.exp maxClockLogRate * dep.speakerLead r := by
        set ℓ := PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep
          (some (dep.device r))
        have hcont : Continuous ℓ :=
          PathSample.continuous_devLogRateAt _ _ (extractRegular p.1 p.2) dep (some (dep.device r))
        have hbdd : ∀ t, |ℓ t| ≤ maxClockLogRate :=
          PathSample.abs_devLogRateAt_le _ _ dep (some (dep.device r))
        have hsurj := clockAdvance_surjective hcont
          (StreamingWorld.clockAdvance_tendsto_atTop_of_bdd hcont hbdd)
          (StreamingWorld.clockAdvance_tendsto_atBot_of_bdd hcont hbdd)
        set t₁ := PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
        set t₂ := (w.speaker r).out (b * dep.devBlockSize (some (dep.device r)))
        have hca₁ : clockAdvance ℓ t₁
            = clockAdvance ℓ (PathSample.devStartTime (extractDyn p.2) (dep.device r))
              + ((b * dep.devBlockSize (some (dep.device r)) : ℕ) / dep.rate
                - dep.speakerLead r) := clockAdvance_clockAdvanceTime hsurj _
        have hca₂ : clockAdvance ℓ t₂
            = clockAdvance ℓ (PathSample.devStartTime (extractDyn p.2) (dep.device r))
              + ((b * dep.devBlockSize (some (dep.device r)) : ℕ) / dep.rate) :=
          clockAdvance_clockAdvanceTime hsurj _
        have h12 : t₁ ≤ t₂ :=
          (clockAdvanceTime_strictMono hcont hsurj).monotone (by linarith [dep.speakerLead_pos r])
        have hlo := (StreamingWorld.clockAdvance_sub_bounds hcont hbdd h12).1
        have hdiff : clockAdvance ℓ t₂ - clockAdvance ℓ t₁ = dep.speakerLead r := by
          rw [hca₁, hca₂]; ring
        rw [hdiff] at hlo
        have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos maxClockLogRate).le
        have hinv : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos maxClockLogRate).le
    have hlead := speaker_lead_block_le_depMaxLeadBlock dep r
    linarith
  have hdt_ref_fl : w.source.capture ref - w.source.capture ⌊x⌋₊
      ≤ Real.exp maxClockLogRate * (up.base.maxLat + 1) + Real.exp maxClockLogRate / dep.rate := by
    rcases le_total ref ⌊x⌋₊ with hle | hle
    · have hmono : w.source.capture ref ≤ w.source.capture ⌊x⌋₊ :=
        w.source.capture_strictMono.monotone hle
      have hM : (0 : ℝ) ≤ up.base.maxLat + 1 := by rw [unifiedBase_maxLat_eq]; norm_num
      have h1 : 0 ≤ Real.exp maxClockLogRate * (up.base.maxLat + 1) :=
        mul_nonneg (Real.exp_pos _).le hM
      have h2 : 0 ≤ Real.exp maxClockLogRate / dep.rate := div_nonneg (Real.exp_pos _).le
        dep.rate_pos.le
      linarith
    · have hsub := (unifiedWorld_capture_sub_bounds dep p hle).2
      have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hdiff : ((ref : ℝ) - (⌊x⌋₊ : ℝ)) / dep.rate
          ≤ (up.base.maxLat + 1) + 1 / dep.rate := by
        have h1 : (ref : ℝ) - (⌊x⌋₊ : ℝ) ≤ (up.base.maxLat + 1) * dep.rate + 1 := by linarith
        have hdiv := div_le_div_of_nonneg_right h1 dep.rate_pos.le
        rw [add_div, mul_div_cancel_right₀ _ dep.rate_pos.ne'] at hdiv
        exact hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos maxClockLogRate).le
      rw [mul_add, mul_one_div] at hmul
      exact hsub.trans hmul
  have hout_mono : (w.speaker r).out k ≤ (w.speaker r).out (k + 1) :=
    ((w.speaker r).out_strictMono (Nat.lt_succ_self k)).le
  have hmain : (w.speaker r).out (k + 1) - w.source.capture ⌊x⌋₊
      ≤ unifiedHostHardLatencyCap dep lookahead c u adaptTime ermWindow (w.host r) := by
    unfold unifiedHostHardLatencyCap
    linarith
  exact ⟨hx0, by linarith, hmain, by linarith⟩
where
  unifiedStepHost_asked_exact_aux (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
      (u adaptTime : ℝ) (ermWindow : ℕ) (h : H) (st : UnifiedState H R ℝ) (now : ℝ)
      (r : Fin R) (outputs : List ℕ) (reported : ℝ) :
      (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u adaptTime ermWindow) h st
          ⟨now, .asked r outputs reported⟩).2.plays
        = (playBlock (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
            (unifiedAskedGuard dep lookahead c u adaptTime ermWindow h st now)
            (unifiedAskedTarget dep lookahead c u adaptTime ermWindow h st now r outputs reported)
            (st.lastPlayed r) (st.lqr r) outputs).2.2 := by
    have hfg : (fun x => (decide (h = (UnifiedConfig.ofDeployment dep).sender) || st.ready)
          && candPlayable Nat.floor
              (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.lookahead st.held x
          && ageBounded (UnifiedConfig.ofDeployment dep).rate
              (UnifiedConfig.ofDeployment dep).capBlock
              (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.lookahead
              (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat st.capRef x
          && decide (now - st.capRefRx
              ≤ ((paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat + 1)
                * physRateBound))
        = unifiedAskedGuard dep lookahead c u adaptTime ermWindow h st now := rfl
    unfold unifiedStepHost
    dsimp only
    cases ht : st.ticking <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, unifiedStepAsked, hfg]
        apply congrArg (fun q : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => q.2.2)
        congr 1

theorem unifiedSolution_played_sample_lag_bounds (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (r : Fin R) {k : ℕ} {x : ℝ}
    (hx : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
      (unifiedWorld dep p) lookahead r k = some x) :
    let w := unifiedWorld dep p
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    0 ≤ x
      ∧ -(Real.exp maxClockLogRate / dep.rate) ≤ (w.speaker r).out k - w.captured x
      ∧ (w.speaker r).out (k + 1) - w.source.capture ⌊x⌋₊ ≤ L
      ∧ (w.speaker r).out k - w.captured x ≤ L := by
  have h := unifiedSolution_played_sample_lag_bounds_host dep lookahead c u ha ermWindow p r hx
  have hle := unifiedHostHardLatencyCap_le dep lookahead c u ha ermWindow
    ((unifiedWorld dep p).host r)
  exact ⟨h.1, h.2.1, h.2.2.1.trans hle, h.2.2.2.trans hle⟩

/-- **Per-host hard latency bounds (`unifiedSolution_host_latency_bounds`)**: on `dep.sender`,
gives the tight `unifiedLocalHardLatencyCap` (`≈ 22.1 s`). -/
theorem unifiedSolution_host_latency_bounds (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (r : Fin R) (n : ℕ) {l : ℝ}
    (hl : (unifiedWorld dep p).latency
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
        (unifiedWorld dep p) lookahead) r n = some l) :
    -(Real.exp maxClockLogRate / dep.rate) ≤ l
      ∧ l ≤ unifiedHostHardLatencyCap dep lookahead c u adaptTime ermWindow
          ((unifiedWorld dep p).host r) := by
  classical
  set w := unifiedWorld dep p
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set plays := σ.plays w lookahead
  unfold World.latency World.playTime Spec.playTime at hl
  simp only [Option.map_eq_some_iff] at hl
  obtain ⟨t_play, ht_play, rfl⟩ := hl
  by_cases hex : ∃ k, Covers (plays r) k n
  · rw [dite_eq_left hex] at ht_play
    set k := Nat.find hex
    have hcov : Covers (plays r) k n := Nat.find_spec hex
    rcases hcov with ⟨x, y, hkx, hky, hxy, hy2, hxn, hny⟩
    simp only [hkx, hky, Option.some.injEq] at ht_play
    have hfrac_nn : 0 ≤ ((n : ℝ) - x) / (y - x) :=
      div_nonneg (by linarith) (by linarith)
    have hfrac_le1 : ((n : ℝ) - x) / (y - x) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have hout_nn : 0 ≤ (w.speaker r).out (k + 1) - (w.speaker r).out k :=
      sub_nonneg.mpr ((w.speaker r).out_strictMono (Nat.lt_succ_self k)).le
    have ht_lo : (w.speaker r).out k ≤ t_play := by rw [← ht_play]; nlinarith
    have ht_hi : t_play ≤ (w.speaker r).out (k + 1) := by rw [← ht_play]; nlinarith
    obtain ⟨hx0, _, hhi_k, _⟩ :=
      unifiedSolution_played_sample_lag_bounds_host dep lookahead c u ha ermWindow p r hkx
    obtain ⟨hy0, hcap_y⟩ := codedSolution_plays_capture_lt_out σ w lookahead r (k + 1) hky
    have hfl_y : ⌊y⌋.toNat = ⌊y⌋₊ := by
      rw [Int.floor_eq_iff.mpr ⟨Nat.floor_le hy0, by exact_mod_cast Nat.lt_floor_add_one y⟩]
      exact Int.toNat_natCast ⌊y⌋₊
    rw [hfl_y] at hcap_y
    have hfl_x_le_n : ⌊x⌋₊ ≤ n := Nat.floor_le_of_le hxn
    have hn_le_fl_y : n ≤ ⌊y⌋₊ := Nat.le_floor hny
    have hcap_lo : w.source.capture ⌊x⌋₊ ≤ w.source.capture n :=
      w.source.capture_strictMono.monotone hfl_x_le_n
    have hcap_hi : w.source.capture n ≤ w.source.capture ⌊y⌋₊ :=
      w.source.capture_strictMono.monotone hn_le_fl_y
    have hout_step := (unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)).2
    have h1 : ((((k + 1 : ℕ) : ℝ) - (k : ℝ)) / dep.rate) = 1 / dep.rate := by push_cast; ring
    rw [h1, mul_one_div] at hout_step
    exact ⟨by linarith, by linarith⟩
  · rw [dite_eq_right hex] at ht_play; cases ht_play

theorem unifiedSolution_latency_bounds (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (r : Fin R) (n : ℕ) {l : ℝ}
    (hl : (unifiedWorld dep p).latency
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
        (unifiedWorld dep p) lookahead) r n = some l) :
    -(Real.exp maxClockLogRate / dep.rate) ≤ l
      ∧ l ≤ unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow := by
  have h := unifiedSolution_host_latency_bounds dep lookahead c u ha ermWindow p r n hl
  exact ⟨h.1, h.2.trans (unifiedHostHardLatencyCap_le dep lookahead c u ha ermWindow _)⟩

/-- Exact count of ordered speaker pairs `q.1 < q.2` in `Fin R × Fin R`:
`2 * card = R * (R - 1)`. -/
theorem card_fin_pairs_lt (R : ℕ) :
    2 * (Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2)).card = R * (R - 1) := by
  set Slt := Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2)
  set Sgt := Finset.univ.filter (fun q : Fin R × Fin R => q.2 < q.1)
  set Seq := Finset.univ.filter (fun q : Fin R × Fin R => q.1 = q.2)
  have hswap : Sgt.card = Slt.card :=
    Finset.card_bij (fun q _ => (q.2, q.1))
      (fun q hq => by simp [Slt, Sgt] at hq ⊢; exact hq)
      (fun q₁ _ q₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq => ⟨(q.2, q.1), by simp [Slt, Sgt] at hq ⊢; exact hq, rfl⟩)
  have hdiag : Seq.card = R := by
    have : Seq.card = (Finset.univ : Finset (Fin R)).card :=
      Finset.card_bij (fun q _ => q.1) (fun _ _ => Finset.mem_univ _)
        (fun q₁ h₁ q₂ h₂ h => by
          simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact Prod.ext h (h₁.symm.trans (h.trans h₂)))
        (fun i _ => ⟨(i, i), by simp [Seq], rfl⟩)
    simpa using this
  have hpart : Slt ∪ Sgt ∪ Seq = Finset.univ := by
    ext ⟨a, b⟩
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hd1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h1 h2⟩
  have htot : Slt.card + Sgt.card + Seq.card = R * R := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hpart,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rcases R with _ | R'
  · simp [Slt]
  · have : R' + 1 - 1 = R' := Nat.add_sub_cancel R' 1
    rw [this]; nlinarith [htot, hswap, hdiag]

/-- Tight per-frame `syncCost` bound for local deployments using the exact pair count
`R * (R - 1) / 2` (`0` for `R = 1`, `L ^ 2` for `R = 2`, `< 2 * L ^ 2` for all `R`). -/
theorem unifiedSolution_local_syncCost_le_tight (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (hlocal : ∀ r : Fin R, dep.host r = dep.sender)
    (p : UnifiedSpace H R) (n : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow
    w.syncCost plays n ≤ ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow
  have hstep_le : Real.exp maxClockLogRate / dep.rate ≤ L := by
    dsimp only [L]; unfold unifiedLocalHardLatencyCap unifiedHostHardLatencyCap
      unifiedHostCapRefLagCap
    simp only [↓reduceIte]
    have h1 := depMaxLeadBlock_nonneg dep
    have h2 := mul_nonneg (Real.exp_pos maxClockLogRate).le (unifiedCapBufDur_nonneg dep)
    have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
    have h3 : 0 ≤ Real.exp maxClockLogRate * ((10 + 1) * physRateBound + (10 + 1)) :=
      mul_nonneg (Real.exp_pos _).le (by nlinarith)
    rw [unifiedBase_maxLat_eq]; linarith
  have hpair : ∀ r r' : Fin R, w.pairCost plays r r' n ≤ ENNReal.ofReal ((2 * L) ^ 2) := by
    intro r r'; unfold World.pairCost
    cases hr : w.playTime plays r n with
    | none => exact zero_le
    | some t =>
        cases hr' : w.playTime plays r' n with
        | none => exact zero_le
        | some t' =>
            have hlt : w.latency plays r n = some (t - w.source.capture n) := by
              unfold World.latency; rw [hr]; rfl
            have hlt' : w.latency plays r' n = some (t' - w.source.capture n) := by
              unfold World.latency; rw [hr']; rfl
            obtain ⟨hl1, hl2⟩ :=
              unifiedSolution_host_latency_bounds dep lookahead c u ha ermWindow p r n hlt
            obtain ⟨hl1', hl2'⟩ :=
              unifiedSolution_host_latency_bounds dep lookahead c u ha ermWindow p r' n hlt'
            have hhr : w.host r = dep.sender := hlocal r
            have hhr' : w.host r' = dep.sender := hlocal r'
            rw [hhr] at hl2; rw [hhr'] at hl2'
            change t - w.source.capture n ≤ L at hl2
            change t' - w.source.capture n ≤ L at hl2'
            refine ENNReal.ofReal_le_ofReal ?_
            have habs : |t - t'| ≤ 2 * L := abs_le.mpr ⟨by linarith, by linarith⟩
            rw [← sq_abs (t - t')]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  by_cases hR : R = 0
  · subst hR; simp [World.syncCost]
  · unfold World.syncCost
    set Slt := Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2)
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR)
    have hcard : (2 : ℝ) * (Slt.card : ℝ) = (R : ℝ) * ((R - 1 : ℕ) : ℝ) := by
      exact_mod_cast card_fin_pairs_lt R
    have hmul_eq : ((Slt.card : ℝ) / ((R : ℝ) ^ 2)) * (2 * L) ^ 2
        = (2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2 := by
      have h1 : (Slt.card : ℝ) = (R : ℝ) * ((R - 1 : ℕ) : ℝ) / 2 := by linarith
      rw [h1]; field_simp [hR_pos.ne']
    calc ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ q ∈ Slt, w.pairCost plays q.1 q.2 n
        ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ _q ∈ Slt, ENNReal.ofReal ((2 * L) ^ 2) := by
            gcongr with q _; exact hpair q.1 q.2
      _ = ((R : ℝ≥0∞) ^ 2)⁻¹ * ((Slt.card : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((Slt.card : ℝ) / ((R : ℝ) ^ 2)) * (2 * L) ^ 2) := by
            rw [ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
              ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR_pos), ENNReal.ofReal_natCast,
              ENNReal.ofReal_pow (Nat.cast_nonneg R), ENNReal.ofReal_natCast, div_eq_mul_inv]
            ring
      _ = ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) := by rw [hmul_eq]

theorem unifiedSolution_local_syncCost_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (hlocal : ∀ r : Fin R, dep.host r = dep.sender)
    (p : UnifiedSpace H R) (n : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow
    w.syncCost plays n ≤ ENNReal.ofReal ((2 * L) ^ 2) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow
  have hstep_le : Real.exp maxClockLogRate / dep.rate ≤ L := by
    dsimp only [L]; unfold unifiedLocalHardLatencyCap unifiedHostHardLatencyCap
      unifiedHostCapRefLagCap
    simp only [↓reduceIte]
    have h1 := depMaxLeadBlock_nonneg dep
    have h2 := mul_nonneg (Real.exp_pos maxClockLogRate).le (unifiedCapBufDur_nonneg dep)
    have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
    have h3 : 0 ≤ Real.exp maxClockLogRate * ((10 + 1) * physRateBound + (10 + 1)) :=
      mul_nonneg (Real.exp_pos _).le (by nlinarith)
    rw [unifiedBase_maxLat_eq]; linarith
  have hpair : ∀ r r' : Fin R, w.pairCost plays r r' n ≤ ENNReal.ofReal ((2 * L) ^ 2) := by
    intro r r'; unfold World.pairCost
    cases hr : w.playTime plays r n with
    | none => exact zero_le
    | some t =>
        cases hr' : w.playTime plays r' n with
        | none => exact zero_le
        | some t' =>
            have hlt : w.latency plays r n = some (t - w.source.capture n) := by
              unfold World.latency; rw [hr]; rfl
            have hlt' : w.latency plays r' n = some (t' - w.source.capture n) := by
              unfold World.latency; rw [hr']; rfl
            obtain ⟨hl1, hl2⟩ :=
              unifiedSolution_host_latency_bounds dep lookahead c u ha ermWindow p r n hlt
            obtain ⟨hl1', hl2'⟩ :=
              unifiedSolution_host_latency_bounds dep lookahead c u ha ermWindow p r' n hlt'
            have hhr : w.host r = dep.sender := hlocal r
            have hhr' : w.host r' = dep.sender := hlocal r'
            rw [hhr] at hl2; rw [hhr'] at hl2'
            change t - w.source.capture n ≤ L at hl2
            change t' - w.source.capture n ≤ L at hl2'
            refine ENNReal.ofReal_le_ofReal ?_
            have habs : |t - t'| ≤ 2 * L := abs_le.mpr ⟨by linarith, by linarith⟩
            rw [← sq_abs (t - t')]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  by_cases hR : R = 0
  · subst hR; simp [World.syncCost]
  · unfold World.syncCost
    calc ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2),
            w.pairCost plays q.1 q.2 n
        ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ _q ∈ Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2),
            ENNReal.ofReal ((2 * L) ^ 2) := by gcongr with q _; exact hpair q.1 q.2
      _ ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ _q : Fin R × Fin R, ENNReal.ofReal ((2 * L) ^ 2) :=
            mul_le_mul_right (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _
      _ = ((R : ℝ≥0∞) ^ 2)⁻¹ * ((R : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((2 * L) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, sq]
      _ = ENNReal.ofReal ((2 * L) ^ 2) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hR))
              (ENNReal.pow_ne_top (ENNReal.natCast_ne_top R)), one_mul]

theorem unifiedSolution_local_latencyCost_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (hlocal : ∀ r : Fin R, dep.host r = dep.sender)
    (p : UnifiedSpace H R) (n : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    w.latencyCost plays n
      ≤ ENNReal.ofReal (unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow
  by_cases hR : R = 0
  · subst hR; simp [World.latencyCost]
  · unfold World.latencyCost
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.latencyAt plays r n
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal L := by
            gcongr with r _; unfold World.latencyAt
            cases hl : w.latency plays r n with
            | none => exact zero_le
            | some l =>
                have h := (unifiedSolution_host_latency_bounds dep lookahead c u ha ermWindow
                  p r n hl).2
                have hhr : w.host r = dep.sender := hlocal r
                rw [hhr] at h
                exact ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal L := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR)
                (ENNReal.natCast_ne_top R), one_mul]

theorem unifiedSolution_local_trackingCost_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (hlocal : ∀ r : Fin R, dep.host r = dep.sender)
    (p : UnifiedSpace H R) (n : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow
    w.trackingCost plays n
      ≤ ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedLocalHardLatencyCap dep lookahead c u adaptTime ermWindow
  have hstep_le : Real.exp maxClockLogRate / dep.rate ≤ L := by
    dsimp only [L]; unfold unifiedLocalHardLatencyCap unifiedHostHardLatencyCap
      unifiedHostCapRefLagCap
    simp only [↓reduceIte]
    have h1 := depMaxLeadBlock_nonneg dep
    have h2 := mul_nonneg (Real.exp_pos maxClockLogRate).le (unifiedCapBufDur_nonneg dep)
    have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
    have h3 : 0 ≤ Real.exp maxClockLogRate * ((10 + 1) * physRateBound + (10 + 1)) :=
      mul_nonneg (Real.exp_pos _).le (by nlinarith)
    rw [unifiedBase_maxLat_eq]; linarith
  by_cases hR : R = 0
  · subst hR; simp [World.trackingCost]
  · unfold World.trackingCost
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.trackingAt plays r n
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
            (ENNReal.ofReal (2 * L ^ 2)
              + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2)) := by
            gcongr with r _; unfold World.trackingAt
            cases hl : w.latency plays r n with
            | none => exact zero_le
            | some l =>
                obtain ⟨hl1, hl2⟩ :=
                  unifiedSolution_host_latency_bounds dep lookahead c u ha ermWindow p r n hl
                have hhr : w.host r = dep.sender := hlocal r
                rw [hhr] at hl2
                change l ≤ L at hl2
                have hl_abs : |l| ≤ L := abs_le.mpr ⟨by linarith, hl2⟩
                have hl_sq : l ^ 2 ≤ L ^ 2 := by
                  rw [← sq_abs l]; exact pow_le_pow_left₀ (abs_nonneg _) hl_abs 2
                have hquad : (l - w.target n) ^ 2 ≤ 2 * L ^ 2 + 2 * (w.target n) ^ 2 := by
                  nlinarith [sq_nonneg (l + w.target n)]
                calc ENNReal.ofReal ((l - w.target n) ^ 2)
                    ≤ ENNReal.ofReal (2 * L ^ 2 + 2 * (w.target n) ^ 2) :=
                        ENNReal.ofReal_le_ofReal hquad
                  _ = ENNReal.ofReal (2 * L ^ 2)
                        + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2) := by
                        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
                        congr 1; exact ENNReal.ofReal_mul (by norm_num)
      _ = ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR)
                (ENNReal.natCast_ne_top R), one_mul]

/-- Tight per-frame `syncCost` bound for arbitrary deployments using the exact pair count
`R * (R - 1) / 2` (`0` for `R = 1`, `L ^ 2` for `R = 2`, `< 2 * L ^ 2` for all `R`). -/
theorem unifiedSolution_syncCost_le_tight (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (n : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    w.syncCost plays n ≤ ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha ermWindow
  have hstep_le : Real.exp maxClockLogRate / dep.rate ≤ L := by
    dsimp only [L]; unfold unifiedHardLatencyCap; dsimp only
    have h1 := depMaxLeadBlock_nonneg dep
    have h2 := unifiedCapRefLagCap_nonneg dep lookahead c u ha ermWindow
    have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
    have h3 : 0 ≤ Real.exp maxClockLogRate * ((10 + 1) * physRateBound + (10 + 1)) :=
      mul_nonneg (Real.exp_pos _).le (by nlinarith)
    rw [unifiedBase_maxLat_eq]; linarith
  have hpair : ∀ r r' : Fin R, w.pairCost plays r r' n ≤ ENNReal.ofReal ((2 * L) ^ 2) := by
    intro r r'; unfold World.pairCost
    cases hr : w.playTime plays r n with
    | none => exact zero_le
    | some t =>
        cases hr' : w.playTime plays r' n with
        | none => exact zero_le
        | some t' =>
            have hlt : w.latency plays r n = some (t - w.source.capture n) := by
              unfold World.latency; rw [hr]; rfl
            have hlt' : w.latency plays r' n = some (t' - w.source.capture n) := by
              unfold World.latency; rw [hr']; rfl
            obtain ⟨hl1, hl2⟩ := unifiedSolution_latency_bounds dep lookahead c u ha ermWindow p r n
              hlt
            obtain ⟨hl1', hl2'⟩ := unifiedSolution_latency_bounds dep lookahead c u ha ermWindow p
              r' n hlt'
            refine ENNReal.ofReal_le_ofReal ?_
            have habs : |t - t'| ≤ 2 * L := abs_le.mpr ⟨by linarith, by linarith⟩
            rw [← sq_abs (t - t')]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  by_cases hR : R = 0
  · subst hR; simp [World.syncCost]
  · unfold World.syncCost
    set Slt := Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2)
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR)
    have hcard : (2 : ℝ) * (Slt.card : ℝ) = (R : ℝ) * ((R - 1 : ℕ) : ℝ) := by
      exact_mod_cast card_fin_pairs_lt R
    have hmul_eq : ((Slt.card : ℝ) / ((R : ℝ) ^ 2)) * (2 * L) ^ 2
        = (2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2 := by
      have h1 : (Slt.card : ℝ) = (R : ℝ) * ((R - 1 : ℕ) : ℝ) / 2 := by linarith
      rw [h1]; field_simp [hR_pos.ne']
    calc ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ q ∈ Slt, w.pairCost plays q.1 q.2 n
        ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ _q ∈ Slt, ENNReal.ofReal ((2 * L) ^ 2) := by
            gcongr with q _; exact hpair q.1 q.2
      _ = ((R : ℝ≥0∞) ^ 2)⁻¹ * ((Slt.card : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((Slt.card : ℝ) / ((R : ℝ) ^ 2)) * (2 * L) ^ 2) := by
            rw [ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
              ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR_pos), ENNReal.ofReal_natCast,
              ENNReal.ofReal_pow (Nat.cast_nonneg R), ENNReal.ofReal_natCast, div_eq_mul_inv]
            ring
      _ = ENNReal.ofReal ((2 * ((R - 1 : ℕ) : ℝ) / (R : ℝ)) * L ^ 2) := by rw [hmul_eq]

theorem unifiedSolution_syncCost_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (n : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    w.syncCost plays n ≤ ENNReal.ofReal ((2 * L) ^ 2) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha ermWindow
  have hstep_le : Real.exp maxClockLogRate / dep.rate ≤ L := by
    dsimp only [L]; unfold unifiedHardLatencyCap; dsimp only
    have h1 := depMaxLeadBlock_nonneg dep
    have h2 := unifiedCapRefLagCap_nonneg dep lookahead c u ha ermWindow
    have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
    have h3 : 0 ≤ Real.exp maxClockLogRate * ((10 + 1) * physRateBound + (10 + 1)) :=
      mul_nonneg (Real.exp_pos _).le (by nlinarith)
    rw [unifiedBase_maxLat_eq]; linarith
  have hpair : ∀ r r' : Fin R, w.pairCost plays r r' n ≤ ENNReal.ofReal ((2 * L) ^ 2) := by
    intro r r'
    unfold World.pairCost
    cases hr : w.playTime plays r n with
    | none => exact zero_le
    | some t =>
        cases hr' : w.playTime plays r' n with
        | none => exact zero_le
        | some t' =>
            have hlt : w.latency plays r n = some (t - w.source.capture n) := by
              unfold World.latency; rw [hr]; rfl
            have hlt' : w.latency plays r' n = some (t' - w.source.capture n) := by
              unfold World.latency; rw [hr']; rfl
            obtain ⟨hl1, hl2⟩ := unifiedSolution_latency_bounds dep lookahead c u ha ermWindow p r n
              hlt
            obtain ⟨hl1', hl2'⟩ := unifiedSolution_latency_bounds dep lookahead c u ha ermWindow p
              r' n hlt'
            refine ENNReal.ofReal_le_ofReal ?_
            have habs : |t - t'| ≤ 2 * L := by
              rw [abs_le]; constructor <;> linarith
            rw [← sq_abs (t - t')]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  by_cases hR : R = 0
  · subst hR; simp [World.syncCost]
  · unfold World.syncCost
    calc ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2),
            w.pairCost plays q.1 q.2 n
        ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ _q ∈ Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2),
            ENNReal.ofReal ((2 * L) ^ 2) := by gcongr with q _; exact hpair q.1 q.2
      _ ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ _q : Fin R × Fin R, ENNReal.ofReal ((2 * L) ^ 2) :=
            mul_le_mul_right (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _
      _ = ((R : ℝ≥0∞) ^ 2)⁻¹ * ((R : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((2 * L) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, sq]
      _ = ENNReal.ofReal ((2 * L) ^ 2) := by
            have hR2_ne0 : ((R : ℝ≥0∞) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hR)
            have hR2_top : ((R : ℝ≥0∞) ^ 2) ≠ ⊤ :=
              ENNReal.pow_ne_top (ENNReal.natCast_ne_top R)
            rw [← mul_assoc, ENNReal.inv_mul_cancel hR2_ne0 hR2_top, one_mul]

theorem unifiedSolution_latencyCost_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (n : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    w.latencyCost plays n
      ≤ ENNReal.ofReal (unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  by_cases hR : R = 0
  · subst hR; simp [World.latencyCost]
  · unfold World.latencyCost
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.latencyAt plays r n
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal L := by
            gcongr with r _
            unfold World.latencyAt
            cases hl : w.latency plays r n with
            | none => exact zero_le
            | some l =>
                exact ENNReal.ofReal_le_ofReal
                  (unifiedSolution_latency_bounds dep lookahead c u ha ermWindow p r n hl).2
      _ = ENNReal.ofReal L := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR)
                (ENNReal.natCast_ne_top R), one_mul]

theorem unifiedSolution_trackingCost_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (n : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    w.trackingCost plays n
      ≤ ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  have hstep_le : Real.exp maxClockLogRate / dep.rate ≤ L := by
    dsimp only [L]; unfold unifiedHardLatencyCap; dsimp only
    have h1 := depMaxLeadBlock_nonneg dep
    have h2 := unifiedCapRefLagCap_nonneg dep lookahead c u ha ermWindow
    have hpr : (0 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
    have h3 : 0 ≤ Real.exp maxClockLogRate * ((10 + 1) * physRateBound + (10 + 1)) :=
      mul_nonneg (Real.exp_pos _).le (by nlinarith)
    rw [unifiedBase_maxLat_eq]; linarith
  by_cases hR : R = 0
  · subst hR; simp [World.trackingCost]
  · unfold World.trackingCost
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.trackingAt plays r n
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
            (ENNReal.ofReal (2 * L ^ 2)
              + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2)) := by
            gcongr with r _
            unfold World.trackingAt
            cases hl : w.latency plays r n with
            | none => exact zero_le
            | some l =>
                obtain ⟨hl1, hl2⟩ :=
                  unifiedSolution_latency_bounds dep lookahead c u ha ermWindow p r n hl
                have hl_abs : |l| ≤ L := abs_le.mpr ⟨by linarith, hl2⟩
                have hl_sq : l ^ 2 ≤ L ^ 2 := by
                  rw [← sq_abs l]; exact pow_le_pow_left₀ (abs_nonneg _) hl_abs 2
                have hquad : (l - w.target n) ^ 2 ≤ 2 * L ^ 2 + 2 * (w.target n) ^ 2 := by
                  nlinarith [sq_nonneg (l + w.target n)]
                calc ENNReal.ofReal ((l - w.target n) ^ 2)
                    ≤ ENNReal.ofReal (2 * L ^ 2 + 2 * (w.target n) ^ 2) :=
                        ENNReal.ofReal_le_ofReal hquad
                  _ = ENNReal.ofReal (2 * L ^ 2)
                        + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2) := by
                        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
                        congr 1
                        exact ENNReal.ofReal_mul (by norm_num)
      _ = ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal ((w.target n) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR)
                (ENNReal.natCast_ne_top R), one_mul]

end CausalLatencyCeiling

/-! ## Section 2: Monotone playback and linear missed-sample / discontinuity bounds -/

section MonotoneMissedBounds

variable [DecidableEq H]

private theorem unifiedHostStateAt_lastPlayed_succ_of_ne (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) (r : Fin R)
    (n : ℕ)
    (hne : earliest
      (((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).toState.key w)
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).toState.due
        ≠ some (.asked r
          (((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).askedNext r))) :
    (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) (n + 1)).lastPlayed r
      = (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la
          (w.host r) n).lastPlayed r := by
  obtain ⟨h, obs, hv, -, hobs⟩ :=
    states_succ_cases (unifiedSolution dep lookahead c u adaptTime ermWindow) w la n
  unfold unifiedHostStateAt
  rw [hv]
  by_cases hh : h = w.host r
  · subst hh
    rw [Function.update_self, List.map_append, List.map_singleton]
    set cfg := UnifiedConfig.ofDeployment dep
    set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    set st : UnifiedState H R ℝ := (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r)
      ((((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).views
        (w.host r)).map toHostEvent)).1
    set ev : Event H R (Msg H R ℝ × CodedSend) :=
      ⟨(w.clock (w.host r)).read
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).eventTime w la n), obs⟩
    have hrun : (runUnifiedHostStep Nat.floor Int.floor cfg up (w.host r)
        ((((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).views
          (w.host r)).map toHostEvent ++ [toHostEvent ev])).1
        = (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st (toHostEvent ev)).1 := by
      unfold runUnifiedHostStep st
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    rw [hrun]
    unfold unifiedStepHost
    dsimp only [ev, toHostEvent]
    set now_ev : ℝ := (w.clock (w.host r)).read
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).eventTime w la n)
    set st0 : UnifiedState H R ℝ := if st.ticking then st else { st with epochStart := now_ev }
    have hst0 : st0.lastPlayed r = st.lastPlayed r := by
      dsimp only [st0]; split_ifs <;> rfl
    cases obs with
    | handed _ _ => exact hst0
    | timer =>
        dsimp only [toObs, unifiedStepTimer]; split_ifs <;> exact hst0
    | received origin contents brought stamp =>
        dsimp only [toObs, unifiedStepReceived]
        cases contents.1 with
        | ping _ => dsimp only; split_ifs <;> exact hst0
        | pong _ _ _ =>
            unfold unifiedReceivePong; dsimp only
            by_cases hs : w.host r = cfg.sender
            · simp only [hs, ↓reduceIte]
              cases unifiedPeerEdge up.base now_ev _ <;> exact hst0
            · simp only [hs, ↓reduceIte]; split_ifs <;> exact hst0
        | edgeReport _ _ => dsimp only; split_ifs <;> exact hst0
        | sync _ => unfold unifiedApplySync; dsimp only; split_ifs <;> exact hst0
        | audio _ _ _ _ _ _ =>
            have hrec : ∀ s : UnifiedState H R ℝ, ∀ seq first capRead tgtLat brought,
                (unifiedReceiveAudio cfg up.base (w.host r) s now_ev seq first capRead tgtLat
                  brought).1.lastPlayed = s.lastPlayed := fun _ _ _ _ _ _ => rfl
            have happ : ∀ s : UnifiedState H R ℝ, ∀ info,
                (unifiedApplySync s info).lastPlayed = s.lastPlayed := fun s info => by
              unfold unifiedApplySync; dsimp only; split_ifs <;> rfl
            dsimp only
            split_ifs
            · exact hst0
            · exact (congrFun ((hrec ..).trans (happ ..)) r).trans hst0
        | feedback _ _ _ => unfold unifiedReceiveFeedback; dsimp only; split_ifs <;> exact hst0
    | asked r' outs' rep' =>
        by_cases hrr : r' = r
        · subst hrr; exact absurd (hobs r' outs' rep' rfl).2 hne
        · dsimp only [toObs, unifiedStepAsked]
          rw [Function.update_of_ne (Ne.symm hrr)]
          exact hst0
  · rw [Function.update_of_ne (Ne.symm hh)]

private theorem unifiedHostStateAt_lastPlayed_asked (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) {r : Fin R}
    {b n : ℕ}
    (he : earliest
      (((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).toState.key w)
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).toState.due
        = some (.asked r b)) :
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let lp :=
      (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n).lastPlayed r
    ∃ g tg q,
      (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la
        (w.host r) (n + 1)).lastPlayed r
        = (playBlock up.base g tg lp q ((w.speaker r).block b)).1
      ∧ ∀ k, (σ (w.host r) ((σ.states w la n).views (w.host r)
            ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
              .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k
        = playAt (playBlock up.base g tg lp q ((w.speaker r).block b)).2.2 k := by
  intro up σ lp
  set cfg := UnifiedConfig.ofDeployment dep
  set st := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n
  set now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  refine ⟨unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st now,
    unifiedAskedTarget dep lookahead c u adaptTime ermWindow (w.host r) st now r
      ((w.speaker r).block b) ((w.speaker r).reported b), st.lqr r, ?_, ?_⟩
  · unfold unifiedHostStateAt
    rw [asked_step_views σ w la he, Function.update_self, List.map_append, List.map_singleton]
    unfold runUnifiedHostStep
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
      ⟨now, .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).1.lastPlayed r = _
    unfold unifiedStepHost unifiedStepAsked; dsimp only
    cases st.ticking <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self]
        apply congrArg Prod.fst
        congr 1
  · intro k
    unfold σ unifiedSolution
    simp only [HostAction.toCodedAction, List.map_append, List.map_singleton]
    unfold runUnifiedHostStep
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change playAt (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
      ⟨now, .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).2.plays k = _
    apply congrArg (fun l => playAt l k)
    unfold unifiedStepHost unifiedStepAsked; dsimp only
    cases st.ticking <;>
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply congrArg (fun q : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => q.2.2)
        congr 1

private theorem unifiedHostStateAt_lastPlayed_posLE (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (adaptTime : ℝ) (ermWindow : ℕ)
    (w : World H R) (la : ℕ+) (r : Fin R) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    PosLE
      ((unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n₁).lastPlayed r)
      ((unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la
        (w.host r) n₂).lastPlayed r) := by
  induction n₂, h using Nat.le_induction with
  | base => exact PosLE.refl _
  | succ n hn ih =>
      set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      by_cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
          = some (.asked r ((σ.states w la n).askedNext r))
      · obtain ⟨g, tg, q, hl, -⟩ :=
          unifiedHostStateAt_lastPlayed_asked dep lookahead c u adaptTime ermWindow w la he
        rw [hl]
        exact ih.trans (fold_posLE hu0 hu1 g tg _ (_, q, []))
      · rw [unifiedHostStateAt_lastPlayed_succ_of_ne dep lookahead c u adaptTime ermWindow w la r
          n he]
        exact ih

/-- **Played positions of `unifiedSolution` never go backward (`unifiedSolution_plays_mono`):**
for `0 ≤ u ≤ 1`, any `k₁ < k₂` with `plays r k₁ = some x` and `plays r k₂ = some y` satisfy
`x ≤ y`, even across muted gaps. -/
theorem unifiedSolution_plays_mono (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (adaptTime : ℝ) (ermWindow : ℕ)
    (w : World H R) (la : ℕ+) (r : Fin R) {k₁ k₂ : ℕ} {x y : ℝ} (hlt : k₁ < k₂)
    (hx : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w la r k₁ = some x)
    (hy : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w la r k₂ = some y) :
    x ≤ y := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  obtain ⟨b₁, n₁, hk₁, hb₁, he₁, hx'⟩ := exists_asked_step_of_plays σ w la hx
  obtain ⟨b₂, n₂, hk₂, hb₂, he₂, hy'⟩ := exists_asked_step_of_plays σ w la hy
  obtain ⟨g, tg, q, hl, hp⟩ :=
    unifiedHostStateAt_lastPlayed_asked dep lookahead c u adaptTime ermWindow w la he₁
  rw [hp] at hx'
  rcases (block_le hk₁ hk₂ hlt.le).lt_or_eq with hb | rfl
  · obtain ⟨g₂, tg₂, q₂, -, hp₂⟩ :=
      unifiedHostStateAt_lastPlayed_asked dep lookahead c u adaptTime ermWindow w la he₂
    rw [hp₂] at hy'
    have h1 : PosLE (some (k₁, x))
        ((unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r)
          (n₁ + 1)).lastPlayed r) := by
      rw [hl]
      exact (fold_emit_posLE hu0 hu1 g tg (acc := (_, q, [])) rfl (playAt_mem hx')).2
    have h2 := (fold_emit_posLE hu0 hu1 g₂ tg₂ (acc := (_, q₂, [])) rfl (playAt_mem hy')).1
    have hn := asked_step_lt σ w la hb₁ hb₂ hb
    obtain ⟨_, _, hz, hxz⟩ := (h1.trans ((unifiedHostStateAt_lastPlayed_posLE dep lookahead c hu0
      hu1 adaptTime ermWindow w la r hn).trans h2)) k₁ x rfl
    cases hz
    exact hxz
  · obtain rfl := asked_step_eq σ w la hb₁ he₁ hb₂ he₂
    rw [hp] at hy'
    exact fold_emit_mono hu0 hu1 g tg hlt (acc := (_, q, [])) rfl (playAt_mem hx') (playAt_mem hy')

/-- **Adjacent played samples of `unifiedSolution` always advance within `|y - x - 1| ≤ u`**
(without assuming `x < y ∧ y < x + 2` beforehand). -/
theorem unifiedSolution_adj_step (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ)
    (w : World H R) (la : ℕ+) (r : Fin R) {k : ℕ} {x y : ℝ}
    (hx : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w la r k = some x)
    (hy : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w la r (k + 1) = some y) :
    |y - x - 1| ≤ u := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  have hsp : up.base.speedBound = u := rfl
  obtain ⟨b₁, n₁, hk₁, hb₁, he₁, hx'⟩ := exists_asked_step_of_plays σ w la hx
  obtain ⟨b₂, n₂, hk₂, hb₂, he₂, hy'⟩ := exists_asked_step_of_plays σ w la hy
  obtain ⟨g, tg, q, hl, hp⟩ :=
    unifiedHostStateAt_lastPlayed_asked dep lookahead c u adaptTime ermWindow w la he₁
  rw [hp] at hx'
  rw [← hsp]
  rcases block_succ hk₁ hk₂ with rfl | ⟨rfl, hfirst⟩
  · obtain rfl := asked_step_eq σ w la hb₁ he₁ hb₂ he₂
    rw [hp] at hy'
    exact fold_emit_step hu0 g tg (acc := (_, q, [])) rfl (playAt_mem hx') (playAt_mem hy')
  · have hlt₁ := (w.speaker r).first_strictMono (Nat.lt_add_one b₁)
    have hk : k = (w.speaker r).first b₁
        + ((w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁) - 1 := by omega
    have hx'' := playAt_mem hx'
    rw [hk] at hx''
    have hlast : (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r)
        (n₁ + 1)).lastPlayed r = some (k, x) := by
      rw [hl, hk]
      exact fold_emit_last up.base g tg (by omega) (acc := (_, q, [])) rfl hx''
    have hn := asked_step_lt σ w la hb₁ hb₂ (Nat.lt_succ_self b₁)
    have hsame_all : ∀ m, n₁ + 1 ≤ m → m ≤ n₂ →
        (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) m).lastPlayed r
          = (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r)
              (n₁ + 1)).lastPlayed r := by
      intro m hm1 hm2
      induction m, hm1 using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
          have hno : earliest ((σ.states w la m).toState.key w) (σ.states w la m).toState.due
              ≠ some (.asked r ((σ.states w la m).askedNext r)) := fun he => by
            have ha1 : (σ.states w la (n₁ + 1)).askedNext r ≤ (σ.states w la m).askedNext r :=
              askedNext_monotone σ w la r hm
            have ha2 : (σ.states w la m).askedNext r ≤ (σ.states w la n₂).askedNext r :=
              askedNext_monotone σ w la r (by omega)
            rw [askedNext_succ_of_asked σ w la he₁] at ha1
            rw [hb₂] at ha2
            have hbn : (σ.states w la m).askedNext r = b₁ + 1 := by omega
            rw [hbn] at he
            exact absurd (asked_step_eq σ w la hbn he hb₂ he₂) (by omega)
          rw [unifiedHostStateAt_lastPlayed_succ_of_ne dep lookahead c u adaptTime ermWindow w la r
            m hno]
          exact ih (by omega)
    have hsame := hsame_all n₂ hn le_rfl
    obtain ⟨g₂, tg₂, q₂, -, hp₂⟩ :=
      unifiedHostStateAt_lastPlayed_asked dep lookahead c u adaptTime ermWindow w la he₂
    rw [hp₂] at hy'
    have hy'' := playAt_mem hy'
    rw [hsame, hlast] at hy''
    unfold playBlock PlaybackDevice.block at hy''
    rw [hfirst] at hy''
    exact fold_emit_first hu0 g₂ tg₂ hy''

private def PosStepLE (u : ℝ) (a b : Option (ℕ × ℝ)) : Prop :=
  ∀ j x, a = some (j, x) → ∃ k y, b = some (k, y) ∧
    (k = j ∧ y = x ∨ k = j + 1 ∧ x + (1 - u) ≤ y ∨ j + 1 < k ∧ x + 1 ≤ y)

private theorem PosStepLE.refl (u : ℝ) (a : Option (ℕ × ℝ)) : PosStepLE u a a :=
  fun j x h => ⟨j, x, h, Or.inl ⟨rfl, rfl⟩⟩

private theorem PosStepLE.trans {u : ℝ} (_hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    {a b c : Option (ℕ × ℝ)} (hab : PosStepLE u a b) (hbc : PosStepLE u b c) :
    PosStepLE u a c := fun j x ha => by
  obtain ⟨k, y, hb, h1⟩ := hab j x ha
  obtain ⟨m, z, hc, h2⟩ := hbc k y hb
  refine ⟨m, z, hc, ?_⟩
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, hxy⟩ | ⟨hjk, hxy⟩
  · exact h2
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, hyz⟩ | ⟨hkm, hyz⟩
    · exact Or.inr (Or.inl ⟨rfl, hxy⟩)
    · exact Or.inr (Or.inr ⟨by omega, by linarith⟩)
    · exact Or.inr (Or.inr ⟨by omega, by linarith⟩)
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, hyz⟩ | ⟨hkm, hyz⟩
    · exact Or.inr (Or.inr ⟨hjk, hxy⟩)
    · exact Or.inr (Or.inr ⟨by omega, by linarith⟩)
    · exact Or.inr (Or.inr ⟨by omega, by linarith⟩)

private def LastLt (N : ℕ) (a : Option (ℕ × ℝ)) : Prop :=
  ∀ j x, a = some (j, x) → j < N

private theorem playSample_lastLt (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℝ)
    {k : ℕ} {acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)} (hlt : LastLt k acc.1) :
    LastLt (k + 1) (playSample p guard target k acc).1 := fun j x h => by
  rcases playSample_cases p guard target k acc with hsame | ⟨y, hy1, -⟩
  · rw [hsame] at h; exact Nat.lt_succ_of_lt (hlt j x h)
  · rw [hy1] at h; cases h; exact Nat.lt_succ_self k

private theorem playSample_posStepLE {p : ProtocolParams ℝ} (hu0 : 0 ≤ p.speedBound)
    (guard : ℝ → Bool) (target : ℝ) {k : ℕ}
    {acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)} (hlt : LastLt k acc.1) :
    PosStepLE p.speedBound acc.1 (playSample p guard target k acc).1 := fun j x ha => by
  rcases playSample_cases p guard target k acc with hsame | ⟨y, hy1, -⟩
  · exact ⟨j, x, by rw [hsame, ha], Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨k, y, hy1, ?_⟩
    have hjk : j < k := hlt j x ha
    by_cases hsucc : k = j + 1
    · right; left; refine ⟨hsucc, ?_⟩
      subst hsucc
      rcases acc with ⟨a1, a2, a3⟩; simp only at ha; subst ha
      have hs := playSample_step_le hu0 guard target hy1
      linarith [(abs_le.mp hs).1]
    · right; right; refine ⟨by omega, ?_⟩
      rcases acc with ⟨a1, a2, a3⟩; simp only at ha; subst ha
      unfold playSample at hy1; dsimp only at hy1
      rw [ite_eq_right hsucc] at hy1
      split_ifs at hy1
      · simp only [Option.some.injEq, Prod.mk.injEq] at hy1
        have hle : x + 1 + p.speedBound ≤ y := hy1.2 ▸ le_max_left _ _
        linarith
      · simp only [Option.some.injEq, Prod.mk.injEq] at hy1; omega

private theorem fold_range'_lastLt_posStepLE {p : ProtocolParams ℝ} (hu0 : 0 ≤ p.speedBound)
    (hu : p.speedBound ≤ 1 / 2) (guard : ℝ → Bool) (target : ℕ → ℝ) (s m : ℕ) :
    ∀ acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ), LastLt s acc.1 →
      LastLt (s + m)
        ((List.range' s m).foldl (fun a k => playSample p guard (target k) k a) acc).1
      ∧ PosStepLE p.speedBound acc.1
        ((List.range' s m).foldl (fun a k => playSample p guard (target k) k a) acc).1 := by
  induction m generalizing s with
  | zero => intro acc hlt; exact ⟨by simpa using hlt, PosStepLE.refl _ _⟩
  | succ m ih =>
      intro acc hlt
      rw [List.range'_succ, List.foldl_cons]
      have h1 := playSample_lastLt p guard (target s) hlt
      have hp1 := playSample_posStepLE hu0 guard (target s) hlt
      obtain ⟨h2, hp2⟩ := ih (s + 1) _ h1
      rw [show s + 1 + m = s + (m + 1) by omega] at h2
      exact ⟨h2, hp1.trans hu0 hu hp2⟩

private theorem unifiedHostStateAt_lastLt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (adaptTime : ℝ) (ermWindow : ℕ) (w : World H R)
    (la : ℕ+) (r : Fin R) : ∀ n : ℕ,
    LastLt ((w.speaker r).first
      (((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la n).askedNext r))
      ((unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la
        (w.host r) n).lastPlayed r) := by
  intro n; induction n with
  | zero =>
      intro j x h
      change (UnifiedState.init : UnifiedState H R ℝ).lastPlayed r = some (j, x) at h
      simp [UnifiedState.init] at h
  | succ n ih =>
      set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      by_cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
          = some (.asked r ((σ.states w la n).askedNext r))
      · obtain ⟨g, tg, q, hl, -⟩ :=
          unifiedHostStateAt_lastPlayed_asked dep lookahead c u adaptTime ermWindow w la he
        rw [askedNext_succ_of_asked σ w la he, hl]
        have hlt := (w.speaker r).first_strictMono
          (Nat.lt_add_one ((σ.states w la n).askedNext r))
        have hstep := (fold_range'_lastLt_posStepLE (p := (paramsOfDeployment dep lookahead c u
          adaptTime ermWindow).base) hu0 hu g tg
          ((w.speaker r).first ((σ.states w la n).askedNext r))
          ((w.speaker r).first ((σ.states w la n).askedNext r + 1)
            - (w.speaker r).first ((σ.states w la n).askedNext r))
          ((unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n).lastPlayed
            r, q, []) ih).1
        rw [show (w.speaker r).first ((σ.states w la n).askedNext r)
          + ((w.speaker r).first ((σ.states w la n).askedNext r + 1)
            - (w.speaker r).first ((σ.states w la n).askedNext r))
          = (w.speaker r).first ((σ.states w la n).askedNext r + 1) by omega] at hstep
        exact hstep
      · rw [unifiedHostStateAt_lastPlayed_succ_of_ne dep lookahead c u adaptTime ermWindow w la r
          n he]
        have hmono := (w.speaker r).first_strictMono.monotone
          (askedNext_monotone σ w la r (Nat.le_succ n))
        exact fun j x h => lt_of_lt_of_le (ih j x h) hmono

private theorem unifiedHostStateAt_lastPlayed_posStepLE (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (adaptTime : ℝ) (ermWindow : ℕ)
    (w : World H R) (la : ℕ+) (r : Fin R) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    PosStepLE u
      ((unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n₁).lastPlayed r)
      ((unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la
        (w.host r) n₂).lastPlayed r) := by
  induction n₂, h using Nat.le_induction with
  | base => exact PosStepLE.refl u _
  | succ n hn ih =>
      set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      by_cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
          = some (.asked r ((σ.states w la n).askedNext r))
      · obtain ⟨g, tg, q, hl, -⟩ :=
          unifiedHostStateAt_lastPlayed_asked dep lookahead c u adaptTime ermWindow w la he
        rw [hl]
        have hlt := unifiedHostStateAt_lastLt dep lookahead c hu0 hu adaptTime ermWindow w la r n
        unfold playBlock PlaybackDevice.block
        exact ih.trans hu0 hu (fold_range'_lastLt_posStepLE (p := (paramsOfDeployment dep lookahead
          c u adaptTime ermWindow).base) hu0 hu g tg
          ((w.speaker r).first ((σ.states w la n).askedNext r))
          ((w.speaker r).first ((σ.states w la n).askedNext r + 1)
            - (w.speaker r).first ((σ.states w la n).askedNext r))
          ((unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) n).lastPlayed
            r, q, []) hlt).2
      · rw [unifiedHostStateAt_lastPlayed_succ_of_ne dep lookahead c u adaptTime ermWindow w la r
          n he]
        exact ih

private theorem fold_emit_posStepLE {p : ProtocolParams ℝ} (hu0 : 0 ≤ p.speedBound)
    (hu : p.speedBound ≤ 1 / 2) (guard : ℝ → Bool) (target : ℕ → ℝ) {s m j : ℕ}
    {acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)} (h0 : acc.2.2 = [])
    (hlt : LastLt s acc.1) {y : ℝ}
    (hy : (j, y) ∈ ((List.range' s m).foldl
      (fun a k => playSample p guard (target k) k a) acc).2.2) :
    PosStepLE p.speedBound acc.1 (some (j, y))
      ∧ PosStepLE p.speedBound (some (j, y)) ((List.range' s m).foldl
        (fun a k => playSample p guard (target k) k a) acc).1 := by
  have hj : j ∈ List.range' s m := by
    rcases fold_plays_mem p guard target _ acc _ hy with h | h
    · rw [h0] at h; cases h
    · exact h
  obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hj
  rw [range'_split h1 h2] at hy ⊢
  have he := fold_emit p guard target (by rw [List.mem_range'_1]; omega)
    (by rw [List.mem_range'_1]; omega) (by rw [h0]; simp) hy
  rw [List.foldl_append, List.foldl_cons]
  obtain ⟨hlt_pre, hp_pre⟩ := fold_range'_lastLt_posStepLE hu0 hu guard target s (j - s) acc hlt
  rw [show s + (j - s) = j by omega] at hlt_pre
  have hp_j := playSample_posStepLE hu0 guard (target j) hlt_pre
  have hlt_j := playSample_lastLt p guard (target j) hlt_pre
  refine ⟨?_, ?_⟩
  · have h := hp_pre.trans hu0 hu hp_j; rwa [he] at h
  · rw [← he]; exact (fold_range'_lastLt_posStepLE hu0 hu guard target (j + 1) _ _ hlt_j).2

/-- **Gap-step lower bound for `unifiedSolution` (`unifiedSolution_plays_gap_step`):** whenever
`0 ≤ u ≤ 1 / 2`, any two played samples `k₁ + 1 < k₂` advance position by at least `1`
(`x + 1 ≤ y`), even across muted gaps and xrun deadline drops. -/
theorem unifiedSolution_plays_gap_step (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (adaptTime : ℝ) (ermWindow : ℕ)
    (w : World H R) (la : ℕ+) (r : Fin R) {k₁ k₂ : ℕ} {x y : ℝ} (hlt : k₁ + 1 < k₂)
    (hx : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w la r k₁ = some x)
    (hy : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w la r k₂ = some y) :
    x + 1 ≤ y := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  obtain ⟨b₁, n₁, hk₁, hb₁, he₁, hx'⟩ := exists_asked_step_of_plays σ w la hx
  obtain ⟨b₂, n₂, hk₂, hb₂, he₂, hy'⟩ := exists_asked_step_of_plays σ w la hy
  obtain ⟨g, tg, q, hl, hp⟩ :=
    unifiedHostStateAt_lastPlayed_asked dep lookahead c u adaptTime ermWindow w la he₁
  rw [hp] at hx'
  have hlt₁ := unifiedHostStateAt_lastLt dep lookahead c hu0 hu adaptTime ermWindow w la r n₁
  rw [hb₁] at hlt₁
  have hps : PosStepLE u (some (k₁, x)) (some (k₂, y)) := by
    rcases (block_le hk₁ hk₂ (by omega)).lt_or_eq with hb | rfl
    · obtain ⟨g₂, tg₂, q₂, -, hp₂⟩ :=
        unifiedHostStateAt_lastPlayed_asked dep lookahead c u adaptTime ermWindow w la he₂
      rw [hp₂] at hy'
      have hlt₂ := unifiedHostStateAt_lastLt dep lookahead c hu0 hu adaptTime ermWindow w la r n₂
      rw [hb₂] at hlt₂
      have h1 : PosStepLE u (some (k₁, x))
          ((unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r)
            (n₁ + 1)).lastPlayed r) := by
        rw [hl]
        exact (fold_emit_posStepLE (p := (paramsOfDeployment dep lookahead c u adaptTime
          ermWindow).base) hu0 hu g tg (acc := (_, q, [])) rfl hlt₁ (playAt_mem hx')).2
      have h2 := (fold_emit_posStepLE (p := (paramsOfDeployment dep lookahead c u adaptTime
        ermWindow).base) hu0 hu g₂ tg₂ (acc := (_, q₂, [])) rfl hlt₂ (playAt_mem hy')).1
      have hn := asked_step_lt σ w la hb₁ hb₂ hb
      exact h1.trans hu0 hu ((unifiedHostStateAt_lastPlayed_posStepLE dep lookahead c hu0 hu
        adaptTime ermWindow w la r hn).trans hu0 hu h2)
    · obtain rfl := asked_step_eq σ w la hb₁ he₁ hb₂ he₂
      rw [hp] at hy'
      have hx_m := playAt_mem hx'
      have hy_m := playAt_mem hy'
      have hsub := mem_block_iff (w.speaker r) b₁ k₂ |>.mp hk₂
      set s := (w.speaker r).first b₁
      set m := (w.speaker r).first (b₁ + 1) - s
      have h2 : k₂ < s + m := by
        have := (w.speaker r).first_strictMono (Nat.lt_succ_self b₁); omega
      set lp := (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la
        (w.host r) n₁).lastPlayed r
      change (k₁, x) ∈ ((List.range' s m).foldl
        (fun a k => playSample (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
          g (tg k) k a) (lp, q, [])).2.2 at hx_m
      change (k₂, y) ∈ ((List.range' s m).foldl
        (fun a k => playSample (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
          g (tg k) k a) (lp, q, [])).2.2 at hy_m
      rw [range'_split hsub.1 h2] at hx_m hy_m
      have he := fold_emit (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base g tg
        (by rw [List.mem_range'_1]; omega) (by rw [List.mem_range'_1]; omega) (by simp) hy_m
      rw [List.foldl_append, List.foldl_cons] at hx_m
      have hin : (k₁, x) ∈ ((List.range' s (k₂ - s)).foldl
          (fun a k => playSample (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
            g (tg k) k a) (lp, q, [])).2.2 := by
        rcases fold_plays_mem _ g tg _ _ _ hx_m with h | h
        · rcases playSample_cases _ g (tg k₂) k₂ _ with h3 | ⟨z, -, h3⟩
          · rwa [h3] at h
          · rw [h3] at h; rcases List.mem_append.1 h with h4 | h4
            · exact h4
            · simp only [List.mem_singleton, Prod.mk.injEq] at h4; omega
        · simp only [List.mem_range'_1] at h; omega
      have hA := (fold_emit_posStepLE (p := (paramsOfDeployment dep lookahead c u adaptTime
        ermWindow).base) hu0 hu g tg rfl hlt₁ hin).2
      have hlt_pre := (fold_range'_lastLt_posStepLE (p := (paramsOfDeployment dep lookahead c u
        adaptTime ermWindow).base) hu0 hu g tg s (k₂ - s) (lp, q, []) hlt₁).1
      rw [show s + (k₂ - s) = k₂ by omega] at hlt_pre
      have hB := playSample_posStepLE (p := (paramsOfDeployment dep lookahead c u adaptTime
        ermWindow).base) hu0 g (tg k₂) hlt_pre
      rw [he] at hB
      exact hA.trans hu0 hu hB
  obtain ⟨k', y', hEq, hcase⟩ := hps k₁ x rfl
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl⟩ := hEq
  rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hle⟩
  · omega
  · omega
  · exact hle

private theorem missedAt_gap_le_of_step {plays : ℕ → Option ℝ} {j k : ℕ} {x y : ℝ}
    (hjk : j + 1 < k) (hxy : x + 1 ≤ y)
    (hfg : Nat.findGreatest (fun i => (plays i).isSome) (k - 1) = j)
    (hx : plays j = some x) (hy : plays k = some y) :
    (missedAt plays k : ℝ) ≤ (y - x) - 1 := by
  have hex : ∃ i < k, (plays i).isSome := ⟨j, by omega, by simp [hx]⟩
  unfold missedAt; rw [hy]; dsimp only; rw [ite_eq_left hex, hfg, hx]; dsimp only
  have hb0 : ⌊1 - (y - x)⌋.toNat = 0 :=
    Int.toNat_eq_zero.mpr (Int.floor_le_iff.mpr (by norm_num; linarith))
  rw [hb0, add_zero]
  by_cases hp : 0 ≤ ⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)
  · have hcast : ((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℝ)
        = (⌊y - x - 1⌋ : ℝ) - ((k - 1 - j : ℕ) : ℝ) := by
      have h := Int.toNat_of_nonneg hp
      have hc : (((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℤ) : ℝ)
          = ((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)) : ℝ) := by exact_mod_cast h
      simpa only [Int.cast_natCast, Int.cast_sub] using hc
    rw [hcast]
    have hfl : (⌊y - x - 1⌋ : ℝ) ≤ y - x - 1 := Int.floor_le _
    have hnn : (0 : ℝ) ≤ ((k - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · have hf0 : (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat = 0 :=
      Int.toNat_eq_zero.mpr (by omega)
    rw [hf0]; simp; linarith

private theorem monotone_sum_missedAt_pot_tight {plays : ℕ → Option ℝ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hadj : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hgap_step : ∀ j k x y, j + 1 < k → plays j = some x → plays k = some y → x + 1 ≤ y) :
    ∀ K : ℕ,
      let Nnone : ℕ := ((Finset.range K).filter fun k => plays k = none).card
      (∀ k < K, plays k = none) ∧ (∑ k ∈ Finset.range K, (missedAt plays k : ℝ)) = (Nnone : ℝ)
      ∨ ∃ (k₁ kₘ : ℕ) (x₁ xₘ : ℝ) (Nplay : ℕ),
          k₁ ≤ kₘ ∧ kₘ < K ∧ plays k₁ = some x₁ ∧ plays kₘ = some xₘ
          ∧ (∀ j, kₘ < j → j < K → plays j = none)
          ∧ Nplay + Nnone + 1 = K
          ∧ (∑ k ∈ Finset.range K, (missedAt plays k : ℝ))
              ≤ (Nnone : ℝ) + (xₘ - x₁) - (1 - u) * (Nplay : ℝ) := by
  intro K
  induction K with
  | zero => left; exact ⟨fun _ h => by omega, by simp⟩
  | succ K ih =>
      have hcard_none : ((Finset.range (K + 1)).filter fun k => plays k = none).card
          = ((Finset.range K).filter fun k => plays k = none).card
            + if plays K = none then 1 else 0 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hK
        · rw [Finset.card_insert_of_notMem (by simp)]
        · rfl
      rcases ih with ⟨hall, hsum⟩ | ⟨k₁, kₘ, x₁, xₘ, Nplay, h1m, hmK, hx1, hxm, htail,
          hcnt, hpot⟩
      · cases hK : plays K with
        | none =>
            left; refine ⟨fun k hk => ?_, ?_⟩
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
              · exact hall k hlt
              · exact hK
            · rw [Finset.sum_range_succ, hsum, hcard_none, ite_eq_left hK]
              have hmK' : missedAt plays K = 1 := by simp [missedAt, hK]
              rw [hmK']; push_cast; ring
        | some y =>
            right
            have hK_ne : plays K ≠ none := by simp [hK]
            have hmK' : missedAt plays K = 0 := by
              unfold missedAt; rw [hK]; dsimp only
              have hno : ¬ ∃ j < K, (plays j).isSome := by
                rintro ⟨j, hj, hjs⟩; rw [hall j hj] at hjs; simp at hjs
              simp [hno]
            have hNnone_eq : ((Finset.range K).filter fun k => plays k = none).card = K := by
              have : (Finset.range K).filter (fun k => plays k = none) = Finset.range K :=
                Finset.filter_true_of_mem fun k hk => hall k (Finset.mem_range.mp hk)
              rw [this, Finset.card_range]
            refine ⟨K, K, y, y, 0, le_rfl, Nat.lt_succ_self K, hK, hK,
              fun _ h1 h2 => by omega, ?_, ?_⟩
            · rw [hcard_none, ite_eq_right hK_ne, add_zero, hNnone_eq]; omega
            · rw [Finset.sum_range_succ, hsum, hmK', hcard_none, ite_eq_right hK_ne]; simp
      · cases hK : plays K with
        | none =>
            right
            have hmK' : missedAt plays K = 1 := by simp [missedAt, hK]
            refine ⟨k₁, kₘ, x₁, xₘ, Nplay, h1m, by omega, hx1, hxm, ?_, ?_, ?_⟩
            · intro j h1 h2
              rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
              · exact htail j h1 hlt
              · exact hK
            · rw [hcard_none, ite_eq_left hK]; omega
            · rw [Finset.sum_range_succ, hmK', hcard_none, ite_eq_left hK]; push_cast; linarith
        | some y =>
            right
            have hK_ne : plays K ≠ none := by simp [hK]
            have hfg : Nat.findGreatest (fun j => (plays j).isSome) (K - 1) = kₘ := by
              refine le_antisymm ?_ (Nat.le_findGreatest (by omega) (by simp [hxm]))
              by_contra hgt; push Not at hgt
              have hle : Nat.findGreatest (fun j => (plays j).isSome) (K - 1) ≤ K - 1 :=
                Nat.findGreatest_le (K - 1)
              have hspec := Nat.findGreatest_spec (P := fun j => (plays j).isSome) (n := K - 1)
                (m := kₘ) (by omega) (by simp [hxm])
              have hnone := htail (Nat.findGreatest (fun j => (plays j).isSome) (K - 1)) hgt
                (by omega)
              rw [hnone] at hspec; simp at hspec
            by_cases hcont : kₘ + 1 = K
            · have hstep : |y - xₘ - 1| ≤ u := hadj kₘ xₘ y hxm (hcont ▸ hK)
              have hmK' : missedAt plays K = 0 :=
                hcont ▸ missedAt_eq_zero_of_continuous_withinStep hu1 hxm (hcont ▸ hK) hstep
              have hyx : 1 - u ≤ y - xₘ := by linarith [(abs_le.mp hstep).1]
              refine ⟨k₁, K, x₁, y, Nplay + 1, by omega, Nat.lt_succ_self K, hx1, hK,
                fun _ h1 h2 => by omega, ?_, ?_⟩
              · rw [hcard_none, ite_eq_right hK_ne]; omega
              · rw [Finset.sum_range_succ, hmK', hcard_none, ite_eq_right hK_ne]
                push_cast; linarith
            · have hgap_lt : kₘ + 1 < K := by omega
              have hstep_ge : xₘ + 1 ≤ y := hgap_step kₘ K xₘ y hgap_lt hxm hK
              have hmK' := missedAt_gap_le_of_step hgap_lt hstep_ge hfg hxm hK
              refine ⟨k₁, K, x₁, y, Nplay + 1, by omega, Nat.lt_succ_self K, hx1, hK,
                fun _ h1 h2 => by omega, ?_, ?_⟩
              · rw [hcard_none, ite_eq_right hK_ne]; omega
              · rw [Finset.sum_range_succ, hcard_none, ite_eq_right hK_ne]; push_cast; linarith

/-- **Tight `2 * muted` missed-sample bound (`unifiedSolution_sum_missedAt_le_tight`):** cuts the
mute coefficient in half (`2` instead of `4`) for every `0 ≤ u ≤ 1 / 2` by using the `1 + u`
gap-resume invariant (`unifiedSolution_plays_gap_step`). -/
theorem unifiedSolution_sum_missedAt_le_tight (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) {adaptTime : ℝ} (ha : 0 ≤ adaptTime)
    (ermWindow : ℕ) (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ))
      ≤ (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ)
        + 2 * (((Finset.range K).filter fun k => plays r k = none).card : ℝ)
        + 1 + dep.rate * Real.exp maxClockLogRate * (L + Real.exp maxClockLogRate / dep.rate) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set Nnone := ((Finset.range K).filter fun k => plays r k = none).card
  have hu1 : u < 1 := by linarith
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha ermWindow
  have hterm_nn : 0 ≤ dep.rate * Real.exp maxClockLogRate
      * (L + Real.exp maxClockLogRate / dep.rate) :=
    mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
      (add_nonneg hL_pos.le (div_nonneg (Real.exp_pos _).le dep.rate_pos.le))
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hpot_all := monotone_sum_missedAt_pot_tight (plays := plays r) hu0 hu1
    (fun k x y hx hy => unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow w
      lookahead r hx hy)
    (fun j k x y hlt hx hy => unifiedSolution_plays_gap_step dep lookahead c hu0 hu adaptTime
      ermWindow w lookahead r hlt hx hy) K
  rcases hpot_all with ⟨_, hsum⟩ | ⟨k₁, kₘ, x₁, xₘ, Nplay, h1m, hmK, hx1, hxm, _, hcnt, hpot⟩
  · have h1 : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have h2 : (0 : ℝ) ≤ (Nnone : ℝ) := Nat.cast_nonneg _
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) ≤ _
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) = (Nnone : ℝ) at hsum
    linarith
  · obtain ⟨hx1_nn, _, _, hlag1⟩ :=
      unifiedSolution_played_sample_lag_bounds dep lookahead c u ha ermWindow p r hx1
    obtain ⟨_, hlagm_lo, _, _⟩ :=
      unifiedSolution_played_sample_lag_bounds dep lookahead c u ha ermWindow p r hxm
    have hx1m : x₁ ≤ xₘ := by
      rcases h1m.eq_or_lt with rfl | hlt
      · rw [hx1] at hxm; cases hxm; exact le_rfl
      · exact unifiedSolution_plays_mono dep lookahead c hu0 (le_of_lt hu1) adaptTime ermWindow w
          lookahead r hlt hx1 hxm
    have hcap_lo := (unifiedWorld_captured_sub_bounds dep p hx1_nn hx1m).1
    have hout_hi := (unifiedWorld_out_sub_bounds dep p r h1m).2
    have hcap_le : w.captured xₘ - w.captured x₁
        ≤ Real.exp maxClockLogRate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate)
          + (L + Real.exp maxClockLogRate / dep.rate) := by linarith
    have hmul := mul_le_mul_of_nonneg_left (hcap_lo.trans hcap_le)
      (mul_nonneg dep.rate_pos.le (Real.exp_pos maxClockLogRate).le)
    have hlhs : dep.rate * Real.exp maxClockLogRate
        * (Real.exp (-maxClockLogRate) * ((xₘ - x₁) / dep.rate)) = xₘ - x₁ := by
      have hex : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add]; simp
      calc dep.rate * Real.exp maxClockLogRate
            * (Real.exp (-maxClockLogRate) * ((xₘ - x₁) / dep.rate))
          = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
            * (dep.rate * ((xₘ - x₁) / dep.rate)) := by ring
        _ = 1 * (xₘ - x₁) := by rw [hex, mul_div_cancel₀ _ dep.rate_pos.ne']
        _ = xₘ - x₁ := one_mul _
    have hrhs_t1 : dep.rate * Real.exp maxClockLogRate
        * (Real.exp maxClockLogRate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate))
        = Real.exp (2 * maxClockLogRate) * ((kₘ : ℝ) - (k₁ : ℝ)) := by
      have he2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
          = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_add]; congr 1; ring
      calc dep.rate * Real.exp maxClockLogRate
            * (Real.exp maxClockLogRate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate))
          = (Real.exp maxClockLogRate * Real.exp maxClockLogRate)
            * (dep.rate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate)) := by ring
        _ = Real.exp (2 * maxClockLogRate) * ((kₘ : ℝ) - (k₁ : ℝ)) := by
            rw [he2, mul_div_cancel₀ _ dep.rate_pos.ne']
    have hxm_x1 : xₘ - x₁
        ≤ Real.exp (2 * maxClockLogRate) * (K : ℝ)
          + dep.rate * Real.exp maxClockLogRate * (L + Real.exp maxClockLogRate / dep.rate) := by
      have hkm_le : (kₘ : ℝ) - (k₁ : ℝ) ≤ (K : ℝ) := by
        have : (kₘ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmK.le
        have : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg _
        linarith
      have h1 : Real.exp (2 * maxClockLogRate) * ((kₘ : ℝ) - (k₁ : ℝ))
          ≤ Real.exp (2 * maxClockLogRate) * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hkm_le (Real.exp_pos _).le
      rw [hlhs, mul_add, hrhs_t1] at hmul; linarith
    have hcnt' : Nplay + Nnone + 1 = K := hcnt
    have hcnt_r : (Nplay : ℝ) = (K : ℝ) - 1 - (Nnone : ℝ) := by
      have : (Nplay : ℝ) + (Nnone : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hcnt'
      linarith
    have hNnone_nn : (0 : ℝ) ≤ (Nnone : ℝ) := Nat.cast_nonneg _
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ))
      ≤ (Nnone : ℝ) + (xₘ - x₁) - (1 - u) * (Nplay : ℝ) at hpot
    rw [hcnt_r] at hpot
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) ≤ _
    nlinarith

private theorem missedAt_gap_le_of_mono {plays : ℕ → Option ℝ} {j k : ℕ} {x y : ℝ}
    (hjk : j + 1 < k) (hxy : x ≤ y)
    (hfg : Nat.findGreatest (fun i => (plays i).isSome) (k - 1) = j)
    (hx : plays j = some x) (hy : plays k = some y) :
    (missedAt plays k : ℝ) ≤ (y - x) + 1 := by
  have hex : ∃ i < k, (plays i).isSome := ⟨j, by omega, by simp [hx]⟩
  unfold missedAt
  rw [hy]
  dsimp only
  rw [ite_eq_left hex, hfg, hx]
  dsimp only
  by_cases h1 : 1 ≤ y - x
  · have hb0 : ⌊1 - (y - x)⌋.toNat = 0 :=
      Int.toNat_eq_zero.mpr (Int.floor_le_iff.mpr (by norm_num; linarith))
    rw [hb0, add_zero]
    by_cases hp : 0 ≤ ⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)
    · have hcast : ((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℝ)
          = (⌊y - x - 1⌋ : ℝ) - ((k - 1 - j : ℕ) : ℝ) := by
        have h := Int.toNat_of_nonneg hp
        have hc : (((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℤ) : ℝ)
            = ((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)) : ℝ) := by exact_mod_cast h
        simpa only [Int.cast_natCast, Int.cast_sub] using hc
      rw [hcast]
      have hfl : (⌊y - x - 1⌋ : ℝ) ≤ y - x - 1 := Int.floor_le _
      have hnn : (0 : ℝ) ≤ ((k - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · have hf0 : (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat = 0 :=
        Int.toNat_eq_zero.mpr (by omega)
      rw [hf0]; simp; linarith
  · have hf0 : (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat = 0 := by
      have hfl : ⌊y - x - 1⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num; linarith)
      exact Int.toNat_eq_zero.mpr (by omega)
    have hb1 : ⌊1 - (y - x)⌋.toNat ≤ 1 := by
      have hfl : ⌊1 - (y - x)⌋ ≤ 1 := Int.floor_le_iff.mpr (by norm_num; linarith)
      omega
    rw [hf0, zero_add]
    have hb1' : (⌊1 - (y - x)⌋.toNat : ℝ) ≤ 1 := by exact_mod_cast hb1
    linarith

/-- **Key linear telescoping bound for any monotone `WithinStep u` playback:**
for every `K : ℕ`, if at least one sample `< K` is played, then letting `k₁, kₘ` be the first and
last played indices `< K` (with positions `x₁, xₘ`),
`∑_{k < K} missedAt ≤ N_none + N_gap + (xₘ - x₁) - (1 - u) * N_cont`, with
`N_cont + N_gap + N_none + 1 = K` and `N_gap ≤ N_none`. -/
private theorem monotone_sum_missedAt_pot {plays : ℕ → Option ℝ} {u : ℝ}
    (_hu0 : 0 ≤ u) (hu1 : u < 1)
    (hadj : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hmono : ∀ j k x y, j < k → plays j = some x → plays k = some y → x ≤ y) :
    ∀ K : ℕ,
      let Nnone : ℕ := ((Finset.range K).filter fun k => plays k = none).card
      (∀ k < K, plays k = none) ∧ (∑ k ∈ Finset.range K, (missedAt plays k : ℝ)) = (Nnone : ℝ)
      ∨ ∃ (k₁ kₘ : ℕ) (x₁ xₘ : ℝ) (Ncont Ngap : ℕ),
          k₁ ≤ kₘ ∧ kₘ < K ∧ plays k₁ = some x₁ ∧ plays kₘ = some xₘ
          ∧ (∀ j, kₘ < j → j < K → plays j = none)
          ∧ Ncont + Ngap + Nnone + 1 = K
          ∧ Ngap + (if kₘ + 1 < K then 1 else 0) ≤ Nnone
          ∧ (∑ k ∈ Finset.range K, (missedAt plays k : ℝ))
              ≤ (Nnone : ℝ) + (Ngap : ℝ) + (xₘ - x₁) - (1 - u) * (Ncont : ℝ) := by
  intro K
  induction K with
  | zero => left; exact ⟨fun _ h => by omega, by simp⟩
  | succ K ih =>
      have hcard_none : ((Finset.range (K + 1)).filter fun k => plays k = none).card
          = ((Finset.range K).filter fun k => plays k = none).card
            + if plays K = none then 1 else 0 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hK
        · rw [Finset.card_insert_of_notMem (by simp)]
        · rfl
      rcases ih with ⟨hall, hsum⟩ | ⟨k₁, kₘ, x₁, xₘ, Ncont, Ngap, h1m, hmK, hx1, hxm, htail,
          hcnt, hgap, hpot⟩
      · cases hK : plays K with
        | none =>
            left
            refine ⟨fun k hk => ?_, ?_⟩
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
              · exact hall k hlt
              · exact hK
            · rw [Finset.sum_range_succ, hsum, hcard_none, ite_eq_left hK]
              have hmK' : missedAt plays K = 1 := by simp [missedAt, hK]
              rw [hmK']; push_cast; ring
        | some y =>
            right
            have hK_ne : plays K ≠ none := by simp [hK]
            have hmK' : missedAt plays K = 0 := by
              unfold missedAt; rw [hK]; dsimp only
              have hno : ¬ ∃ j < K, (plays j).isSome := by
                rintro ⟨j, hj, hjs⟩; rw [hall j hj] at hjs; simp at hjs
              simp [hno]
            have hNnone_eq : ((Finset.range K).filter fun k => plays k = none).card = K := by
              have : (Finset.range K).filter (fun k => plays k = none) = Finset.range K :=
                Finset.filter_true_of_mem fun k hk => hall k (Finset.mem_range.mp hk)
              rw [this, Finset.card_range]
            refine ⟨K, K, y, y, 0, 0, le_rfl, Nat.lt_succ_self K, hK, hK,
              fun _ h1 h2 => by omega, ?_, ?_, ?_⟩
            · rw [hcard_none, ite_eq_right hK_ne, add_zero, hNnone_eq]; omega
            · rw [ite_eq_right (by omega)]; omega
            · rw [Finset.sum_range_succ, hsum, hmK', hcard_none, ite_eq_right hK_ne]
              simp
      · cases hK : plays K with
        | none =>
            right
            have hmK' : missedAt plays K = 1 := by simp [missedAt, hK]
            refine ⟨k₁, kₘ, x₁, xₘ, Ncont, Ngap, h1m, by omega, hx1, hxm, ?_, ?_, ?_, ?_⟩
            · intro j h1 h2
              rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
              · exact htail j h1 hlt
              · exact hK
            · rw [hcard_none, ite_eq_left hK]; omega
            · rw [hcard_none, ite_eq_left hK]
              have h1 : (if kₘ + 1 < K + 1 then 1 else 0) ≤ (if kₘ + 1 < K then 1 else 0) + 1 := by
                split_ifs <;> omega
              omega
            · rw [Finset.sum_range_succ, hmK', hcard_none, ite_eq_left hK]
              push_cast; linarith
        | some y =>
            right
            have hK_ne : plays K ≠ none := by simp [hK]
            have hfg : Nat.findGreatest (fun j => (plays j).isSome) (K - 1) = kₘ := by
              refine le_antisymm ?_ (Nat.le_findGreatest (by omega) (by simp [hxm]))
              by_contra hgt
              push Not at hgt
              have hle : Nat.findGreatest (fun j => (plays j).isSome) (K - 1) ≤ K - 1 :=
                Nat.findGreatest_le (K - 1)
              have hex : ∃ j ≤ K - 1, (plays j).isSome := ⟨kₘ, by omega, by simp [hxm]⟩
              have hspec := Nat.findGreatest_spec (P := fun j => (plays j).isSome) (n := K - 1)
                (m := kₘ) (by omega) (by simp [hxm])
              have hnone := htail (Nat.findGreatest (fun j => (plays j).isSome) (K - 1)) hgt
                (by omega)
              rw [hnone] at hspec; simp at hspec
            by_cases hcont : kₘ + 1 = K
            · -- Continuous step from `kₘ` to `K = kₘ + 1`!
              have hstep : |y - xₘ - 1| ≤ u := hadj kₘ xₘ y hxm (hcont ▸ hK)
              have hmK' : missedAt plays K = 0 :=
                hcont ▸ missedAt_eq_zero_of_continuous_withinStep hu1 hxm (hcont ▸ hK) hstep
              have hyx : 1 - u ≤ y - xₘ := by linarith [(abs_le.mp hstep).1]
              refine ⟨k₁, K, x₁, y, Ncont + 1, Ngap, by omega, Nat.lt_succ_self K, hx1, hK,
                fun _ h1 h2 => by omega, ?_, ?_, ?_⟩
              · rw [hcard_none, ite_eq_right hK_ne]; omega
              · rw [hcard_none, ite_eq_right hK_ne, ite_eq_right (by omega : ¬ (K + 1 < K + 1))]
                omega
              · rw [Finset.sum_range_succ, hmK', hcard_none, ite_eq_right hK_ne]
                push_cast; linarith
            · -- Gap resume from `kₘ` (`kₘ + 1 < K`) to `K`!
              have hgap_lt : kₘ + 1 < K := by omega
              have hle_xy : xₘ ≤ y := hmono kₘ K xₘ y hmK hxm hK
              have hmK' := missedAt_gap_le_of_mono hgap_lt hle_xy hfg hxm hK
              refine ⟨k₁, K, x₁, y, Ncont, Ngap + 1, by omega, Nat.lt_succ_self K, hx1, hK,
                fun _ h1 h2 => by omega, ?_, ?_, ?_⟩
              · rw [hcard_none, ite_eq_right hK_ne]; omega
              · rw [hcard_none, ite_eq_right hK_ne, ite_eq_right (by omega : ¬ (K + 1 < K + 1))]
                rw [ite_eq_left hgap_lt] at hgap
                omega
              · rw [Finset.sum_range_succ, hcard_none, ite_eq_right hK_ne]
                push_cast; linarith

/-- **Deterministic linear-in-`K` + mute-count missed-sample bound for `unifiedSolution`** on
every outcome `p : UnifiedSpace H R` of `UnifiedWorld` (valid for every `0 ≤ u < 1`):
`∑_{k < K} missedAt ≤ (exp (2 * maxClockLogRate) - 1 + u) * K + 4 * muted(0..K) + 1`
`+ dep.rate * exp maxClockLogRate * (L_hard + exp maxClockLogRate / dep.rate)`. -/
theorem unifiedSolution_sum_missedAt_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ))
      ≤ (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ)
        + 4 * (((Finset.range K).filter fun k => plays r k = none).card : ℝ)
        + 1 + dep.rate * Real.exp maxClockLogRate * (L + Real.exp maxClockLogRate / dep.rate) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set Nnone := ((Finset.range K).filter fun k => plays r k = none).card
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha ermWindow
  have hterm_nn : 0 ≤ dep.rate * Real.exp maxClockLogRate
      * (L + Real.exp maxClockLogRate / dep.rate) :=
    mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
      (add_nonneg hL_pos.le (div_nonneg (Real.exp_pos _).le dep.rate_pos.le))
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hpot_all := monotone_sum_missedAt_pot (plays := plays r) hu0 hu1
    (fun k x y hx hy => unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow w
      lookahead r hx hy)
    (fun j k x y hlt hx hy => unifiedSolution_plays_mono dep lookahead c hu0 (le_of_lt hu1)
      adaptTime ermWindow w lookahead r hlt hx hy) K
  rcases hpot_all with ⟨_, hsum⟩ | ⟨k₁, kₘ, x₁, xₘ, Ncont, Ngap, h1m, hmK, hx1, hxm, _, hcnt,
      hgap, hpot⟩
  · have h1 : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have h2 : (0 : ℝ) ≤ (Nnone : ℝ) := Nat.cast_nonneg _
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) ≤ _
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) = (Nnone : ℝ) at hsum
    linarith
  · obtain ⟨hx1_nn, _, _, hlag1⟩ :=
      unifiedSolution_played_sample_lag_bounds dep lookahead c u ha ermWindow p r hx1
    obtain ⟨_, hlagm_lo, _, _⟩ :=
      unifiedSolution_played_sample_lag_bounds dep lookahead c u ha ermWindow p r hxm
    have hx1m : x₁ ≤ xₘ := by
      rcases h1m.eq_or_lt with rfl | hlt
      · rw [hx1] at hxm; cases hxm; exact le_rfl
      · exact unifiedSolution_plays_mono dep lookahead c hu0 (le_of_lt hu1) adaptTime ermWindow w
          lookahead r hlt hx1 hxm
    have hcap_lo := (unifiedWorld_captured_sub_bounds dep p hx1_nn hx1m).1
    have hout_hi := (unifiedWorld_out_sub_bounds dep p r h1m).2
    have hcap_le : w.captured xₘ - w.captured x₁
        ≤ Real.exp maxClockLogRate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate)
          + (L + Real.exp maxClockLogRate / dep.rate) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left (hcap_lo.trans hcap_le)
      (mul_nonneg dep.rate_pos.le (Real.exp_pos maxClockLogRate).le)
    have hlhs : dep.rate * Real.exp maxClockLogRate
        * (Real.exp (-maxClockLogRate) * ((xₘ - x₁) / dep.rate)) = xₘ - x₁ := by
      have hex : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add]; simp
      calc dep.rate * Real.exp maxClockLogRate
            * (Real.exp (-maxClockLogRate) * ((xₘ - x₁) / dep.rate))
          = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
            * (dep.rate * ((xₘ - x₁) / dep.rate)) := by ring
        _ = 1 * (xₘ - x₁) := by rw [hex, mul_div_cancel₀ _ dep.rate_pos.ne']
        _ = xₘ - x₁ := one_mul _
    have hrhs_t1 : dep.rate * Real.exp maxClockLogRate
        * (Real.exp maxClockLogRate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate))
        = Real.exp (2 * maxClockLogRate) * ((kₘ : ℝ) - (k₁ : ℝ)) := by
      have he2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
          = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_add]; congr 1; ring
      calc dep.rate * Real.exp maxClockLogRate
            * (Real.exp maxClockLogRate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate))
          = (Real.exp maxClockLogRate * Real.exp maxClockLogRate)
            * (dep.rate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate)) := by ring
        _ = Real.exp (2 * maxClockLogRate) * ((kₘ : ℝ) - (k₁ : ℝ)) := by
            rw [he2, mul_div_cancel₀ _ dep.rate_pos.ne']
    have hxm_x1 : xₘ - x₁
        ≤ Real.exp (2 * maxClockLogRate) * (K : ℝ)
          + dep.rate * Real.exp maxClockLogRate * (L + Real.exp maxClockLogRate / dep.rate) := by
      have hkm_le : (kₘ : ℝ) - (k₁ : ℝ) ≤ (K : ℝ) := by
        have : (kₘ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmK.le
        have : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg _
        linarith
      have h1 : Real.exp (2 * maxClockLogRate) * ((kₘ : ℝ) - (k₁ : ℝ))
          ≤ Real.exp (2 * maxClockLogRate) * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hkm_le (Real.exp_pos _).le
      rw [hlhs, mul_add, hrhs_t1] at hmul
      linarith
    have hcnt' : Ncont + Ngap + Nnone + 1 = K := hcnt
    have hgap' : Ngap + (if kₘ + 1 < K then 1 else 0) ≤ Nnone := hgap
    have hcnt_r : (Ncont : ℝ) = (K : ℝ) - 1 - (Ngap : ℝ) - (Nnone : ℝ) := by
      have : (Ncont : ℝ) + (Ngap : ℝ) + (Nnone : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hcnt'
      linarith
    have hgap_r : (Ngap : ℝ) ≤ (Nnone : ℝ) := by
      have : Ngap ≤ Nnone := by omega
      exact_mod_cast this
    have hNnone_nn : (0 : ℝ) ≤ (Nnone : ℝ) := Nat.cast_nonneg _
    have hNgap_nn : (0 : ℝ) ≤ (Ngap : ℝ) := Nat.cast_nonneg _
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ))
      ≤ (Nnone : ℝ) + (Ngap : ℝ) + (xₘ - x₁) - (1 - u) * (Ncont : ℝ) at hpot
    rw [hcnt_r] at hpot
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) ≤ _
    nlinarith

end MonotoneMissedBounds

/-! ## Section 3: Exact target-square accrued integral and unconditional finite cost ceiling -/

section IntegratedTailCeiling

variable [DecidableEq H]

private theorem measurable_tsum_ennreal_tb {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable fun a => ∑' n, f n a := by
  have heq : (fun a => ∑' n, f n a) = fun a => ⨆ s : Finset ℕ, ∑ n ∈ s, f n a :=
    funext fun a => tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun n _ => hf n

/-- Uniform second-moment upper bound on `(targetLatencyAt θ t)²` under `hyperMeasure`. -/
def unifiedTargetSqMoment : ℝ :=
  Real.exp (2 * (Real.log (1 / 20) + 1 / 2) + (7 / 10) ^ 2 / 2)

theorem unifiedTargetSqMoment_pos : 0 < unifiedTargetSqMoment := Real.exp_pos _

omit [DecidableEq H] in
private theorem measurable_targetRegime_uncurry :
    Measurable fun q : HyperSpace H R × Time =>
      PathSample.targetRegime (extractHyper q.1) q.2 := by
  have heq : (fun q : HyperSpace H R × Time =>
        PathSample.targetRegime (extractHyper q.1) q.2)
      = fun q : HyperSpace H R × Time =>
        regimeIdx (GenerativeWorld.pausedPath (q.1 .swTargetCells))
          (Real.exp (Real.log (1 / 600) + 1 * q.1 .swTargetRateG)) q.2 := rfl
  rw [heq]
  exact measurable_regimeIdx_uncurry (Θ := HyperSpace H R)
    (sw := fun θ => GenerativeWorld.pausedPath (θ .swTargetCells))
    (lamSw := fun θ => Real.exp (Real.log (1 / 600) + 1 * θ .swTargetRateG))
    (fun u => (GenerativeWorld.measurable_pausedPath u).comp
      (measurable_pi_apply (HyperCoord.swTargetCells (H := H) (R := R))))
    (fun _ => GenerativeWorld.pausedPath_rightContinuous _)
    (Real.continuous_exp.measurable.comp (measurable_const.add
      (measurable_const.mul (measurable_pi_apply (HyperCoord.swTargetRateG (H := H) (R := R))))))

omit [DecidableEq H] in
private theorem measurable_hyper_targetBase_eval :
    Measurable fun z : HyperSpace H R × ℤ =>
      z.1 (.targetRegimeParam 0 z.2) :=
  measurable_from_prod_countable_left fun m =>
    measurable_pi_apply (HyperCoord.targetRegimeParam (H := H) (R := R) 0 m)

private theorem measurable_targetSqMajorant (dep : Deployment H R) (T : Time) :
    Measurable fun p : UnifiedSpace H R =>
      ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
        ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
          + (7 / 10) * p.1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n)))))
          * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
            - (unifiedWorld dep p).source.capture n)
      else 0 := by
  refine measurable_tsum_ennreal_tb fun n => ?_
  have hcap_n : Measurable fun p : UnifiedSpace H R => (unifiedWorld dep p).source.capture n :=
    (unifiedWorld_measurableWorld dep).capture n
  have hcap_n1 : Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).source.capture (n + 1) :=
    (unifiedWorld_measurableWorld dep).capture (n + 1)
  refine Measurable.ite (measurableSet_lt hcap_n measurable_const) ?_ measurable_const
  have hm_reg : Measurable fun p : UnifiedSpace H R =>
      PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n) := by
    change Measurable ((fun q : HyperSpace H R × Time =>
        PathSample.targetRegime (extractHyper q.1) q.2)
      ∘ fun p : UnifiedSpace H R => (p.1, (unifiedWorld dep p).source.capture n))
    exact (measurable_targetRegime_uncurry (H := H) (R := R)).comp (measurable_fst.prodMk hcap_n)
  have hm_val : Measurable fun p : UnifiedSpace H R =>
      p.1 (.targetRegimeParam 0
        (PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n))) := by
    change Measurable ((fun z : HyperSpace H R × ℤ => z.1 (.targetRegimeParam 0 z.2))
      ∘ fun p : UnifiedSpace H R => (p.1,
        PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n)))
    exact (measurable_hyper_targetBase_eval (H := H) (R := R)).comp (measurable_fst.prodMk hm_reg)
  have hm_exp : Measurable fun p : UnifiedSpace H R =>
      ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
        + (7 / 10) * p.1 (.targetRegimeParam 0
          (PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n))))) :=
    ((Real.continuous_exp.comp (continuous_const.add
      (continuous_const.mul continuous_id))).measurable.comp hm_val).ennreal_ofReal
  exact hm_exp.mul (hcap_n1.sub hcap_n).ennreal_ofReal

/-- **Exact linear-in-`T` `unifiedMeasure` bound on accrued `(w.target n)²`:**
disintegrates `TargetBaseSpace` via `UnifiedBaselineBounds.measurePreserving_splitTargetEquiv`,
using `unifiedWorld_sameExceptTarget` so capture times and target regimes are constant in
`TargetBaseSpace`. -/
theorem unifiedWorld_accruedFrames_target_sq_lintegral_le (dep : Deployment H R) (T : Time) :
    ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T
        ∂unifiedMeasure
      ≤ ENNReal.ofReal unifiedTargetSqMoment
          * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
  let F : UnifiedSpace H R → ℝ≥0∞ := fun p =>
    (unifiedWorld dep p).accruedFrames
      (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T
  have hpt : ∀ p : UnifiedSpace H R, F p ≤ ∑' n : ℕ,
      if (unifiedWorld dep p).source.capture n < T then
        ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
          + (7 / 10) * p.1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n)))))
          * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
            - (unifiedWorld dep p).source.capture n)
      else 0 := fun p => by
    dsimp only [F]; unfold World.accruedFrames
    refine tsum_le_tsum fun n => ?_
    split_ifs with hlt
    · gcongr
      refine ENNReal.ofReal_le_ofReal ?_
      set t := (unifiedWorld dep p).source.capture n
      have hpos := PathSample.targetLatencyAt_pos (extractHyper p.1) t
      have hbase : PathSample.targetLatencyAt (extractHyper p.1) t
          ≤ Real.exp ((Real.log (1 / 20) + 1 / 2)
            + (7 / 20) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1) t))) := by
        unfold PathSample.targetLatencyAt PathSample.logNorm
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hgp : |PathSample.targetGP (extractHyper p.1) t| ≤ 1 := by
          unfold PathSample.targetGP
          exact abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ t
        have hs0 := sigmoid_pos (extractHyper p.1 (.targetRegimeParam 1
          (PathSample.targetRegime (extractHyper p.1) t)))
        have hs1 := sigmoid_lt_one (extractHyper p.1 (.targetRegimeParam 1
          (PathSample.targetRegime (extractHyper p.1) t)))
        have h1 := (abs_le.mp hgp).2
        have hmul : (1 / 2 : ℝ) * sigmoid (extractHyper p.1 (.targetRegimeParam 1
              (PathSample.targetRegime (extractHyper p.1) t)))
            * PathSample.targetGP (extractHyper p.1) t ≤ 1 / 2 := by nlinarith
        change Real.log (1 / 20) + 7 / 20 * p.1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper p.1) t)) + _ ≤ _
        linarith
      have hsq := pow_le_pow_left₀ hpos.le hbase 2
      have hexp2 : Real.exp ((Real.log (1 / 20) + 1 / 2)
            + (7 / 20) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1) t))) ^ 2
          = Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
            + (7 / 10) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1) t))) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      exact hsq.trans_eq hexp2
    · exact le_rfl
  let G : TargetBaseSpace H R × NonTargetSpace H R → ℝ≥0∞ := fun q =>
    let p0 := splitTargetEquiv.symm (zeroTargetBase, q.2)
    let w0 := unifiedWorld dep p0
    ∑' n : ℕ, if w0.source.capture n < T then
      ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
        + (7 / 10) * q.1 ⟨.targetRegimeParam 0
          (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩))
        * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
    else 0
  have hG_eq : ∀ p : UnifiedSpace H R,
      (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
        ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
          + (7 / 10) * p.1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper p.1) ((unifiedWorld dep p).source.capture n)))))
          * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
            - (unifiedWorld dep p).source.capture n)
      else 0) = G (splitTargetEquiv p) := fun p => by
    set q := splitTargetEquiv p
    set p0 := splitTargetEquiv.symm (zeroTargetBase, q.2)
    have hps : p = splitTargetEquiv.symm (q.1, q.2) := (splitTargetEquiv.symm_apply_apply p).symm
    have hsame := unifiedWorld_sameExceptTarget dep q.1 zeroTargetBase q.2
    have hcap_eq : ∀ n, (unifiedWorld dep p).source.capture n
        = (unifiedWorld dep p0).source.capture n := fun n => by
      rw [hps]; exact congrFun (congrArg CaptureDevice.capture hsame.source) n
    have hreg_eq : ∀ t, PathSample.targetRegime (extractHyper p.1) t
        = PathSample.targetRegime (extractHyper p0.1) t := fun t => by
      unfold PathSample.targetRegime PathSample.targetSwRate
      have h1 : extractHyper p.1 .swTargetCells = extractHyper p0.1 .swTargetCells := by
        rw [hps]; rfl
      have h2 : extractHyper p.1 .swTargetRateG = extractHyper p0.1 .swTargetRateG := by
        rw [hps]; rfl
      rw [h1, h2]
    dsimp only [G]
    refine tsum_congr fun n => ?_
    rw [hcap_eq n, hcap_eq (n + 1), hreg_eq]
    split_ifs
    · congr 4
    · rfl
  have hG_meas_slice : ∀ rem : NonTargetSpace H R, ∀ n : ℕ,
      Measurable fun tb : TargetBaseSpace H R =>
        let p0 := splitTargetEquiv.symm (zeroTargetBase, rem)
        let w0 := unifiedWorld dep p0
        if w0.source.capture n < T then
          ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
            + (7 / 10) * tb ⟨.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩))
            * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
        else 0 := fun rem n => by
    dsimp only
    split_ifs
    · exact ((Real.continuous_exp.comp (continuous_const.add
        (continuous_const.mul continuous_id))).measurable.comp
        (measurable_pi_apply _)).ennreal_ofReal.mul measurable_const
    · exact measurable_const
  have hG_meas : Measurable G := by
    have hEq : G = (fun p : UnifiedSpace H R =>
        ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
          ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
            + (7 / 10) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1)
                ((unifiedWorld dep p).source.capture n)))))
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
        else 0) ∘ splitTargetEquiv.symm := funext fun q => by
      have h1 := hG_eq (splitTargetEquiv.symm q)
      rw [splitTargetEquiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hEq]
    exact (measurable_targetSqMajorant dep T).comp splitTargetEquiv.symm.measurable
  have hinner : ∀ rem : NonTargetSpace H R,
      ∫⁻ tb : TargetBaseSpace H R, G (tb, rem) ∂targetBaseMeasure
        ≤ ENNReal.ofReal unifiedTargetSqMoment
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := fun rem => by
    set p0 := splitTargetEquiv.symm (zeroTargetBase, rem)
    set w0 := unifiedWorld dep p0
    dsimp only [G]
    rw [lintegral_tsum fun n => (hG_meas_slice rem n).aemeasurable]
    calc ∑' n : ℕ, ∫⁻ tb : TargetBaseSpace H R,
            (if w0.source.capture n < T then
              ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
                + (7 / 10) * tb ⟨.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩))
                * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
            else 0) ∂targetBaseMeasure
        = ∑' n : ℕ, if w0.source.capture n < T then
            ENNReal.ofReal unifiedTargetSqMoment
              * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
          else 0 := by
            refine tsum_congr fun n => ?_
            split_ifs with hlt
            · set c0 : {c : HyperCoord H R // isTargetBaseCoord c} :=
                ⟨.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩
              change ∫⁻ tb : TargetBaseSpace H R,
                  ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
                    + (7 / 10) * tb c0))
                  * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
                  ∂targetBaseMeasure = _
              rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
              congr 1
              have hlaw : Measure.map (fun tb : TargetBaseSpace H R => tb c0) targetBaseMeasure
                  = gaussianReal 0 1 :=
                (measurePreserving_eval_infinitePi
                  (fun c : {c : HyperCoord H R // isTargetBaseCoord c} => hyperCoordLaw c.1)
                  c0).map_eq
              have hmap := lintegral_map (μ := targetBaseMeasure)
                (g := fun tb : TargetBaseSpace H R => tb c0)
                (f := fun g : ℝ => ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
                  + (7 / 10) * g)))
                ((Real.continuous_exp.comp (continuous_const.add
                  (continuous_const.mul continuous_id))).measurable.ennreal_ofReal)
                (measurable_pi_apply c0)
              rw [hlaw] at hmap
              rw [← hmap]
              have hmom := logNorm_lintegral_pow_eq (Real.log (1 / 20) + 1 / 2) (7 / 20) 2
              have hrew : (fun g : ℝ => ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
                  + (7 / 10) * g)))
                  = fun g : ℝ => ENNReal.ofReal (Real.exp ((Real.log (1 / 20) + 1 / 2)
                    + (7 / 20) * g) ^ 2) := funext fun g => by
                congr 1; rw [← Real.exp_natCast_mul]; congr 1; ring
              rw [hrew, hmom]
              unfold unifiedTargetSqMoment
              congr 1; congr 1; ring
            · simp
      _ = ENNReal.ofReal unifiedTargetSqMoment
            * ∑' n : ℕ, if w0.source.capture n < T then
                ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n) else 0 := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun n => ?_; split_ifs <;> simp
      _ ≤ ENNReal.ofReal unifiedTargetSqMoment
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
            gcongr; exact unifiedWorld_frameSpan_le dep p0 T
  calc ∫⁻ p, F p ∂unifiedMeasure
      ≤ ∫⁻ p, G (splitTargetEquiv p) ∂unifiedMeasure :=
          lintegral_mono fun p => (hpt p).trans_eq (hG_eq p)
    _ = ∫⁻ q, G q ∂(targetBaseMeasure.prod nonTargetMeasure) := by
          rw [← measurePreserving_splitTargetEquiv.map_eq,
            lintegral_map hG_meas splitTargetEquiv.measurable]
    _ = ∫⁻ rem, (∫⁻ tb, G (tb, rem) ∂targetBaseMeasure) ∂nonTargetMeasure :=
          MeasureTheory.lintegral_prod_symm _ hG_meas.aemeasurable
    _ ≤ ∫⁻ _rem, ENNReal.ofReal unifiedTargetSqMoment
          * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) ∂nonTargetMeasure :=
          lintegral_mono hinner
    _ = ENNReal.ofReal unifiedTargetSqMoment
          * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
          rw [lintegral_const, measure_univ, mul_one]

/-- **Explicit finite integrated cost ceiling (`unifiedTailCeiling`)** for `unifiedSolution` on
`UnifiedWorld`, valid unconditionally for every deployment `dep` and every `0 ≤ u < 1`,
`0 < adaptTime`. -/
def unifiedTailCeiling (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) : ℝ≥0∞ :=
  let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  (c.sync : ℝ≥0∞) * ENNReal.ofReal ((2 * L) ^ 2)
    + (c.latency : ℝ≥0∞) * ENNReal.ofReal L
    + (c.tracking : ℝ≥0∞)
        * (ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment)
    + (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u * rOut)
    + (c.missed : ℝ≥0∞) * ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) + 3 + u) * rOut)
    + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal rOut

omit [DecidableEq H] in
theorem unifiedTailCeiling_lt_top (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) :
    unifiedTailCeiling dep lookahead c u adaptTime ermWindow < ⊤ := by
  unfold unifiedTailCeiling
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

/-- **Mute-rate-parameterized accrued-cost bound for `unifiedSolution` on `UnifiedWorld`:**
for every `N : ℕ` and every `p : UnifiedSpace H R`, separates the frame objectives, roughness,
and linear missed/discontinuity terms in terms of the speaker-averaged muted sample count before
`T = N + 1`. -/
theorem unifiedSolution_accruedOutputs_missed_le (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 ≤ adaptTime)
    (ermWindow : ℕ) (p : UnifiedSpace H R) {T : Time} (_hT : 0 ≤ T) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
          * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        + ENNReal.ofReal 4
          * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
        + ENNReal.ofReal (1 + dep.rate * Real.exp maxClockLogRate
            * (L + Real.exp maxClockLogRate / dep.rate)) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set C0 : ℝ := 1 + dep.rate * Real.exp maxClockLogRate
    * (L + Real.exp maxClockLogRate / dep.rate)
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha ermWindow
  have hC0_nn : 0 ≤ C0 := by
    dsimp only [C0]
    have : 0 ≤ dep.rate * Real.exp maxClockLogRate * (L + Real.exp maxClockLogRate / dep.rate) :=
      mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
        (add_nonneg hL_pos.le (div_nonneg (Real.exp_pos _).le dep.rate_pos.le))
    linarith
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hα_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 + u := by linarith
  by_cases hR : R = 0
  · subst hR; simp [World.accruedOutputs]
  · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
    have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hper_r : ∀ r : Fin R,
        (∑' k : ℕ, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
            * (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
          + ENNReal.ofReal 4
            * (∑' k : ℕ, if (w.speaker r).out k < T
                then (if plays r k = none then (1 : ℝ≥0∞) else 0) else 0)
          + ENNReal.ofReal C0 := by
      intro r
      by_cases hex : ∃ k : ℕ, (w.speaker r).out k < T
      · set B : ℝ := dep.rate * Real.exp maxClockLogRate
          * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
        set K0 : ℕ := ⌈B⌉₊
        have hB_ge : ∀ k : ℕ, (w.speaker r).out k < T → k < K0 := fun k hk => by
          have hbd := unifiedWorld_out_lt_bound dep p r hk
          have h1 : T - PathSample.devStartTime (extractDyn p.2) (dep.device r)
              ≤ T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
            linarith [le_max_right (0 : ℝ)
              (-PathSample.devStartTime (extractDyn p.2) (dep.device r))]
          have h2 : dep.rate * Real.exp maxClockLogRate
                * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
          have hK0 : B ≤ (K0 : ℝ) := Nat.le_ceil B
          have hlt : (k : ℝ) < (K0 : ℝ) := lt_of_lt_of_le hbd (h2.trans hK0)
          exact_mod_cast hlt
        set S := (Finset.range K0).filter fun k => (w.speaker r).out k < T
        have hS_ne : S.Nonempty := by
          obtain ⟨k, hk⟩ := hex
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hB_ge k hk), hk⟩⟩
        set K : ℕ := S.max' hS_ne + 1
        have hiff : ∀ k : ℕ, (w.speaker r).out k < T ↔ k < K := fun k => by
          constructor
          · intro hk
            have hm : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hB_ge k hk), hk⟩
            exact Nat.lt_succ_of_le (Finset.le_max' S k hm)
          · intro hk
            have hM : (w.speaker r).out (S.max' hS_ne) < T :=
              (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
            have hle : k ≤ S.max' hS_ne := by omega
            exact lt_of_le_of_lt ((w.speaker r).out_strictMono.monotone hle) hM
        have hsum_eq : ∀ f : ℕ → ℝ≥0∞,
            (∑' k : ℕ, if (w.speaker r).out k < T then f k else 0)
              = ∑ k ∈ Finset.range K, f k := fun f => by
          rw [tsum_eq_sum (s := Finset.range K) (fun k hk => by
            rw [Finset.mem_range] at hk; rw [ite_eq_right (fun h => hk ((hiff k).mp h))])]
          exact Finset.sum_congr rfl fun k hk => ite_eq_left ((hiff k).mpr (Finset.mem_range.mp hk))
        rw [hsum_eq, hsum_eq, hsum_eq]
        have h1 : (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ≥0∞))
            = ENNReal.ofReal (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
          exact Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_natCast _).symm
        have h2 : (∑ _k ∈ Finset.range K, (1 : ℝ≥0∞)) = ENNReal.ofReal (K : ℝ) := by
          simp [ENNReal.ofReal_natCast]
        have h3 : (∑ k ∈ Finset.range K, if plays r k = none then (1 : ℝ≥0∞) else 0)
            = ENNReal.ofReal (((Finset.range K).filter fun k => plays r k = none).card : ℝ) := by
          rw [Finset.sum_boole, ENNReal.ofReal_natCast]
        rw [h1, h2, h3]
        refine (ENNReal.ofReal_le_ofReal
          (unifiedSolution_sum_missedAt_le dep lookahead c hu0 hu1 ha ermWindow p r K)).trans_eq ?_
        have h4 : (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ)
              + 4 * (((Finset.range K).filter fun k => plays r k = none).card : ℝ)
              + 1 + dep.rate * Real.exp maxClockLogRate * (L + Real.exp maxClockLogRate / dep.rate)
            = (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ)
              + 4 * (((Finset.range K).filter fun k => plays r k = none).card : ℝ) + C0 := by
          dsimp only [C0]; ring
        rw [h4, ENNReal.ofReal_add (add_nonneg (mul_nonneg hα_nn (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hC0_nn,
          ENNReal.ofReal_add (mul_nonneg hα_nn (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _)),
          ENNReal.ofReal_mul hα_nn, ENNReal.ofReal_mul (by norm_num)]
      · push Not at hex
        have hzero : (∑' k : ℕ, if (w.speaker r).out k < T
            then (missedAt (plays r) k : ℝ≥0∞) else 0) = 0 :=
          tsum_eq_zero_iff.mpr fun k => ite_eq_right (not_lt.mpr (hex k))
        rw [hzero]; exact zero_le
    unfold World.accruedOutputs
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (∑' k : ℕ, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
                * (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
              + ENNReal.ofReal 4
                * (∑' k : ℕ, if (w.speaker r).out k < T
                    then (if plays r k = none then (1 : ℝ≥0∞) else 0) else 0)
              + ENNReal.ofReal C0) := by gcongr with r _; exact hper_r r
      _ = ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
            * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                ∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
          + ENNReal.ofReal 4
            * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                ∑' k : ℕ, if (w.speaker r).out k < T
                  then (if plays r k = none then (1 : ℝ≥0∞) else 0) else 0)
          + ENNReal.ofReal C0 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, mul_add]
            congr 1
            · congr 1 <;> ring
            · rw [← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]

/-- **Tight `2 * muted` accrued missed-sample bound
(`unifiedSolution_accruedOutputs_missed_le_tight`):**
for `0 ≤ u ≤ 1 / 2`, cuts the mute coefficient in half (`2` instead of `4`). -/
theorem unifiedSolution_accruedOutputs_missed_le_tight (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) {adaptTime : ℝ} (ha : 0 ≤ adaptTime)
    (ermWindow : ℕ) (p : UnifiedSpace H R) {T : Time} (_hT : 0 ≤ T) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
    w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
      ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
          * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        + ENNReal.ofReal 2
          * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
        + ENNReal.ofReal (1 + dep.rate * Real.exp maxClockLogRate
            * (L + Real.exp maxClockLogRate / dep.rate)) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set C0 : ℝ := 1 + dep.rate * Real.exp maxClockLogRate
    * (L + Real.exp maxClockLogRate / dep.rate)
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha ermWindow
  have hC0_nn : 0 ≤ C0 := by
    dsimp only [C0]
    have : 0 ≤ dep.rate * Real.exp maxClockLogRate * (L + Real.exp maxClockLogRate / dep.rate) :=
      mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
        (add_nonneg hL_pos.le (div_nonneg (Real.exp_pos _).le dep.rate_pos.le))
    linarith
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hα_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 + u := by linarith
  by_cases hR : R = 0
  · subst hR; simp [World.accruedOutputs]
  · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
    have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hper_r : ∀ r : Fin R,
        (∑' k : ℕ, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
            * (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
          + ENNReal.ofReal 2
            * (∑' k : ℕ, if (w.speaker r).out k < T
                then (if plays r k = none then (1 : ℝ≥0∞) else 0) else 0)
          + ENNReal.ofReal C0 := by
      intro r
      by_cases hex : ∃ k : ℕ, (w.speaker r).out k < T
      · set B : ℝ := dep.rate * Real.exp maxClockLogRate
          * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
        set K0 : ℕ := ⌈B⌉₊
        have hB_ge : ∀ k : ℕ, (w.speaker r).out k < T → k < K0 := fun k hk => by
          have hbd := unifiedWorld_out_lt_bound dep p r hk
          have h1 : T - PathSample.devStartTime (extractDyn p.2) (dep.device r)
              ≤ T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
            linarith [le_max_right (0 : ℝ)
              (-PathSample.devStartTime (extractDyn p.2) (dep.device r))]
          have h2 : dep.rate * Real.exp maxClockLogRate
                * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
          have hK0 : B ≤ (K0 : ℝ) := Nat.le_ceil B
          exact_mod_cast lt_of_lt_of_le hbd (h2.trans hK0)
        set S := (Finset.range K0).filter fun k => (w.speaker r).out k < T
        have hS_ne : S.Nonempty := by
          obtain ⟨k, hk⟩ := hex
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hB_ge k hk), hk⟩⟩
        set K : ℕ := S.max' hS_ne + 1
        have hiff : ∀ k : ℕ, (w.speaker r).out k < T ↔ k < K := fun k => by
          constructor
          · intro hk
            exact Nat.lt_succ_of_le (Finset.le_max' S k
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hB_ge k hk), hk⟩))
          · intro hk
            have hM : (w.speaker r).out (S.max' hS_ne) < T :=
              (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
            exact lt_of_le_of_lt ((w.speaker r).out_strictMono.monotone (by omega)) hM
        have hsum_eq : ∀ f : ℕ → ℝ≥0∞,
            (∑' k : ℕ, if (w.speaker r).out k < T then f k else 0)
              = ∑ k ∈ Finset.range K, f k := fun f => by
          rw [tsum_eq_sum (s := Finset.range K) (fun k hk => by
            rw [Finset.mem_range] at hk; rw [ite_eq_right (fun h => hk ((hiff k).mp h))])]
          exact Finset.sum_congr rfl fun k hk => ite_eq_left ((hiff k).mpr (Finset.mem_range.mp hk))
        rw [hsum_eq, hsum_eq, hsum_eq]
        have h1 : (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ≥0∞))
            = ENNReal.ofReal (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
          exact Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_natCast _).symm
        have h2 : (∑ _k ∈ Finset.range K, (1 : ℝ≥0∞)) = ENNReal.ofReal (K : ℝ) := by
          simp [ENNReal.ofReal_natCast]
        have h3 : (∑ k ∈ Finset.range K, if plays r k = none then (1 : ℝ≥0∞) else 0)
            = ENNReal.ofReal (((Finset.range K).filter fun k => plays r k = none).card : ℝ) := by
          rw [Finset.sum_boole, ENNReal.ofReal_natCast]
        rw [h1, h2, h3]
        refine (ENNReal.ofReal_le_ofReal
          (unifiedSolution_sum_missedAt_le_tight dep lookahead c hu0 hu ha ermWindow p r
            K)).trans_eq ?_
        have h4 : (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ)
              + 2 * (((Finset.range K).filter fun k => plays r k = none).card : ℝ)
              + 1 + dep.rate * Real.exp maxClockLogRate * (L + Real.exp maxClockLogRate / dep.rate)
            = (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ)
              + 2 * (((Finset.range K).filter fun k => plays r k = none).card : ℝ) + C0 := by
          dsimp only [C0]; ring
        rw [h4, ENNReal.ofReal_add (add_nonneg (mul_nonneg hα_nn (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hC0_nn,
          ENNReal.ofReal_add (mul_nonneg hα_nn (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _)),
          ENNReal.ofReal_mul hα_nn, ENNReal.ofReal_mul (by norm_num)]
      · push Not at hex
        have hzero : (∑' k : ℕ, if (w.speaker r).out k < T
            then (missedAt (plays r) k : ℝ≥0∞) else 0) = 0 :=
          tsum_eq_zero_iff.mpr fun k => ite_eq_right (not_lt.mpr (hex k))
        rw [hzero]; exact zero_le
    unfold World.accruedOutputs
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (∑' k : ℕ, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
                * (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
              + ENNReal.ofReal 2
                * (∑' k : ℕ, if (w.speaker r).out k < T
                    then (if plays r k = none then (1 : ℝ≥0∞) else 0) else 0)
              + ENNReal.ofReal C0) := by gcongr with r _; exact hper_r r
      _ = ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
            * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                ∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
          + ENNReal.ofReal 2
            * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                ∑' k : ℕ, if (w.speaker r).out k < T
                  then (if plays r k = none then (1 : ℝ≥0∞) else 0) else 0)
          + ENNReal.ofReal C0 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, mul_add]
            congr 1
            · congr 1 <;> ring
            · rw [← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]

/-- **Deterministic discontinuity accrued bound for `unifiedSolution` on `UnifiedWorld`:**
bounded by the speaker-averaged muted sample count plus `1`. -/
theorem unifiedSolution_accruedOutputs_disc_le (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (adaptTime : ℝ) (ermWindow : ℕ)
    (p : UnifiedSpace H R) {T : Time} (_hT : 0 ≤ T) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
    w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
      ≤ w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T + 1 := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
  by_cases hR : R = 0
  · subst hR; simp [World.accruedOutputs]
  · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
    have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hper_r : ∀ r : Fin R,
        (∑' k : ℕ, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
        ≤ (∑' k : ℕ, if (w.speaker r).out k < T
            then (if plays r k = none then (1 : ℝ≥0∞) else 0) else 0) + 1 := by
      intro r
      by_cases hex : ∃ k : ℕ, (w.speaker r).out k < T
      · set B : ℝ := dep.rate * Real.exp maxClockLogRate
          * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
        set K0 : ℕ := ⌈B⌉₊
        have hB_ge : ∀ k : ℕ, (w.speaker r).out k < T → k < K0 := fun k hk => by
          have hbd := unifiedWorld_out_lt_bound dep p r hk
          have h1 : T - PathSample.devStartTime (extractDyn p.2) (dep.device r)
              ≤ T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
            linarith [le_max_right (0 : ℝ)
              (-PathSample.devStartTime (extractDyn p.2) (dep.device r))]
          have h2 : dep.rate * Real.exp maxClockLogRate
                * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
          have hlt : (k : ℝ) < (K0 : ℝ) := lt_of_lt_of_le hbd (h2.trans (Nat.le_ceil B))
          exact_mod_cast hlt
        set S := (Finset.range K0).filter fun k => (w.speaker r).out k < T
        have hS_ne : S.Nonempty := by
          obtain ⟨k, hk⟩ := hex
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hB_ge k hk), hk⟩⟩
        set K : ℕ := S.max' hS_ne + 1
        have hiff : ∀ k : ℕ, (w.speaker r).out k < T ↔ k < K := fun k => by
          constructor
          · intro hk
            exact Nat.lt_succ_of_le (Finset.le_max' S k
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hB_ge k hk), hk⟩))
          · intro hk
            have hM : (w.speaker r).out (S.max' hS_ne) < T :=
              (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
            exact lt_of_le_of_lt ((w.speaker r).out_strictMono.monotone (by omega)) hM
        have hsum_eq : ∀ f : ℕ → ℝ≥0∞,
            (∑' k : ℕ, if (w.speaker r).out k < T then f k else 0)
              = ∑ k ∈ Finset.range K, f k := fun f => by
          rw [tsum_eq_sum (s := Finset.range K) (fun k hk => by
            rw [Finset.mem_range] at hk; rw [ite_eq_right (fun h => hk ((hiff k).mp h))])]
          exact Finset.sum_congr rfl fun k hk => ite_eq_left ((hiff k).mpr (Finset.mem_range.mp hk))
        rw [hsum_eq, hsum_eq, Finset.sum_boole]
        have hcont : ∀ k x y, plays r k = some x → plays r (k + 1) = some y →
            x < y ∧ y < x + 2 := by
          intro k x y hx hy
          have hs := abs_le.mp
            (unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow w lookahead r hx hy)
          constructor <;> linarith
        have hdisc := sum_discontinuityAt_le_muted_succ hcont K
        have hcast : (∑ k ∈ Finset.range K, (discontinuityAt (plays r) k : ℝ≥0∞))
            = ((∑ k ∈ Finset.range K, discontinuityAt (plays r) k : ℕ) : ℝ≥0∞) := by
          simp
        rw [hcast]
        exact_mod_cast hdisc
      · push Not at hex
        have hzero : (∑' k : ℕ, if (w.speaker r).out k < T
            then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) = 0 :=
          tsum_eq_zero_iff.mpr fun k => ite_eq_right (not_lt.mpr (hex k))
        rw [hzero]; exact zero_le
    unfold World.accruedOutputs
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (∑' k : ℕ, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ((∑' k : ℕ, if (w.speaker r).out k < T
                then (if plays r k = none then (1 : ℝ≥0∞) else 0) else 0) + 1) := by
            gcongr with r _; exact hper_r r
      _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (∑' k : ℕ, if (w.speaker r).out k < T
                then (if plays r k = none then (1 : ℝ≥0∞) else 0) else 0) + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, mul_add, ENNReal.inv_mul_cancel hR_ne0 hR_top]

/-- **Unconditional integrated `avgExpectedCost` upper bound for `unifiedSolution` on
`UnifiedWorld` (`unifiedSolution_avgExpectedCost_le`):**
holds for **every** finite topology `dep : Deployment H R`, every `lookahead : ℕ+`, every
`c : Weights`, every `0 ≤ u < 1`, every `0 < adaptTime`, and every `ermWindow : ℕ`, with **zero**
unproved hypotheses. -/
theorem unifiedSolution_avgExpectedCost_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 < adaptTime) (ermWindow : ℕ) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c
      ≤ unifiedTailCeiling dep lookahead c u adaptTime ermWindow := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set L := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  set rOut := dep.rate * Real.exp maxClockLogRate
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u ha.le ermWindow
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hmiss_coeff_nn : 0 ≤ Real.exp (2 * maxClockLogRate) + 3 + u := by linarith
  have hC0_nn : 0 ≤ 1 + rOut * (L + Real.exp maxClockLogRate / dep.rate) := by
    have : 0 ≤ rOut * (L + Real.exp maxClockLogRate / dep.rate) :=
      mul_nonneg hrOut_nn (add_nonneg hL_pos.le (div_nonneg (Real.exp_pos _).le dep.rate_pos.le))
    linarith
  have hspan_c : 0 ≤ 1 + Real.exp maxClockLogRate / dep.rate := by
    have : 0 ≤ Real.exp maxClockLogRate / dep.rate := div_nonneg (Real.exp_pos _).le dep.rate_pos.le
    linarith
  have hrough_nn : 0 ≤ unifiedRoughCap dep u := by
    unfold unifiedRoughCap
    exact mul_nonneg (mul_nonneg (sq_nonneg _) dep.rate_pos.le) (Real.exp_pos _).le
  -- Constant startup offset `C_start < ⊤` independent of `N`.
  set C_start : ℝ≥0∞ :=
    (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2)
        * ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate))
      + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L
        * ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate))
      + (c.tracking : ℝ≥0∞)
        * ((ENNReal.ofReal (2 * L ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal unifiedTargetSqMoment)
          * ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate))
      + (c.roughness : ℝ≥0∞) * ENNReal.ofReal (unifiedRoughCap dep u * (11 * rOut + 1))
      + (c.missed : ℝ≥0∞) * (ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) + 3 + u)
          * (11 * rOut + 1))
        + ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate)))
      + (c.discontinuities : ℝ≥0∞) * (ENNReal.ofReal (11 * rOut + 1) + 1)
  have hC_top : C_start ≠ ⊤ := by
    dsimp only [C_start]
    refine (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩).ne
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩) ENNReal.ofReal_lt_top)
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩)
  refine longRun_lintegral_le_of_nat
    (fun p T => (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T)
    (fun _ => world_accruedCost_monotone _ _ _) hC_top fun N => ?_
  set T : Time := (N : ℝ) + 1
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  -- Split `accruedCost` into its 6 additive components and bound each `lintegral`.
  have hout_int : ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂unifiedMeasure
      ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
    by_cases hR : R = 0
    · subst hR; simp [World.accruedOutputs]
    · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
      have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      have hpt_out : ∀ p : UnifiedSpace H R,
          (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (T
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1) := by
        intro p; unfold World.accruedOutputs; gcongr with r _
        exact unifiedWorld_outCount_le dep p r hT_nn
      calc ∫⁻ p, (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂unifiedMeasure
          ≤ ∫⁻ p, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (T
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1))
              ∂unifiedMeasure := lintegral_mono hpt_out
        _ = ∫⁻ θ, (∫⁻ ω, ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (T
              + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1))
              ∂dynMeasure) ∂hyperMeasure := by
              unfold unifiedMeasure
              refine MeasureTheory.lintegral_prod _ (Measurable.aemeasurable ?_)
              refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
              change Measurable fun p : UnifiedSpace H R => ENNReal.ofReal (rOut * (T
                + max 0 (-(10 * p.2 (.devStartG (dep.device r))))) + 1)
              fun_prop
        _ ≤ ∫⁻ _θ, (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1))
              ∂hyperMeasure := by
              refine lintegral_mono fun θ => ?_
              rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
                lintegral_finsetSum _ fun r _ => by
                  change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (T
                    + max 0 (-(10 * ω (.devStartG (dep.device r))))) + 1)
                  fun_prop]
              have hper : ∀ r : Fin R,
                  ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (T
                    + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                    ∂dynMeasure
                  ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                intro r
                have hrew : ∀ ω : DynSpace H R,
                    ENNReal.ofReal (rOut * (T
                      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                    = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                      + ENNReal.ofReal rOut * ENNReal.ofReal
                        (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := by
                  intro ω
                  have h1 : rOut * (T
                        + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
                      = rOut * (N : ℝ) + (rOut + 1)
                        + rOut
                            * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by
                    dsimp only [T]; ring
                  rw [h1,
                    ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
                    ENNReal.ofReal_add (by positivity) (by linarith),
                    ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn,
                    ENNReal.ofReal_natCast]
                simp_rw [hrew]
                rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                calc ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                      + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
                        (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
                        ∂dynMeasure
                    ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                      + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                        gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
                  _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                        rw [add_assoc, ← ENNReal.ofReal_mul hrOut_nn,
                          ← ENNReal.ofReal_add (by linarith) (by linarith)]
                        congr 2; ring
              calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, ENNReal.ofReal (rOut * (T
                      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
                      ∂dynMeasure
                  ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                      (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
                      gcongr with r _; exact hper r
                _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                        ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
        _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
              rw [lintegral_const, measure_univ, mul_one]
  have hrough_int : ∫⁻ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs
        ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
        ∂unifiedMeasure
      ≤ ENNReal.ofReal (unifiedRoughCap dep u * rOut) * (N : ℝ≥0∞)
        + ENNReal.ofReal (unifiedRoughCap dep u * (11 * rOut + 1)) := by
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
        ≤ ENNReal.ofReal (unifiedRoughCap dep u)
            * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := fun p => by
      unfold World.accruedOutputs
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (unifiedRoughCap dep u)), mul_assoc]
      gcongr
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k => ?_
      split_ifs
      · rw [mul_one]
        exact unifiedWorld_roughnessCost_le_const dep p hu0 hu1
          (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow (unifiedWorld dep p)
            lookahead)
          (fun r' k' x' hx' => codedSolution_plays_nonneg σ (unifiedWorld dep p) lookahead r' k'
            hx') r k
      · simp
    calc ∫⁻ p, (unifiedWorld dep p).accruedOutputs
            ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
            ∂unifiedMeasure
        ≤ ∫⁻ p, ENNReal.ofReal (unifiedRoughCap dep u)
            * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ∂unifiedMeasure :=
            lintegral_mono hpt
      _ = ENNReal.ofReal (unifiedRoughCap dep u)
            * ∫⁻ p, (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
                ∂unifiedMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (unifiedRoughCap dep u)
            * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
            gcongr
      _ = ENNReal.ofReal (unifiedRoughCap dep u * rOut) * (N : ℝ≥0∞)
            + ENNReal.ofReal (unifiedRoughCap dep u * (11 * rOut + 1)) := by
            rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hrough_nn,
              ← ENNReal.ofReal_mul hrough_nn]
  have hspan_split : ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
      = (N : ℝ≥0∞) + ENNReal.ofReal (1 + Real.exp maxClockLogRate / dep.rate) := by
    have h1 : T + Real.exp maxClockLogRate / dep.rate
        = (N : ℝ) + (1 + Real.exp maxClockLogRate / dep.rate) := by dsimp only [T]; ring
    rw [h1, ENNReal.ofReal_add (Nat.cast_nonneg _) hspan_c, ENNReal.ofReal_natCast]
  -- Pointwise bound on the entire 6-term accrued cost by measurable majorants!
  have hpt_all : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
      ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2)
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
        + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
        + (c.tracking : ℝ≥0∞)
            * (ENNReal.ofReal (2 * L ^ 2)
                * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
              + ENNReal.ofReal 2 * (unifiedWorld dep p).accruedFrames
                  (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T)
        + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
            * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
        + (c.missed : ℝ≥0∞)
            * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
                * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
              + ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate)))
        + (c.discontinuities : ℝ≥0∞)
            * ((unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + 1) := by
    intro p
    set w := unifiedWorld dep p
    set plays := σ.plays w lookahead
    unfold World.accruedCost
    have hsync : w.accruedFrames (w.syncCost plays) T
        ≤ ENNReal.ofReal ((2 * L) ^ 2)
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
      unfold World.accruedFrames
      calc ∑' n, (if w.source.capture n < T then
              w.syncCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
            else 0)
          ≤ ∑' n, ENNReal.ofReal ((2 * L) ^ 2) * (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              tsum_le_tsum fun n => by
                split_ifs
                · gcongr; exact unifiedSolution_syncCost_le dep lookahead c u ha.le ermWindow p n
                · simp
        _ = ENNReal.ofReal ((2 * L) ^ 2) * ∑' n, if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0 :=
              ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal ((2 * L) ^ 2)
              * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
              gcongr; exact unifiedWorld_frameSpan_le dep p T
    have hlat : w.accruedFrames (w.latencyCost plays) T
        ≤ ENNReal.ofReal L * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
      unfold World.accruedFrames
      calc ∑' n, (if w.source.capture n < T then
              w.latencyCost plays n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
            else 0)
          ≤ ∑' n, ENNReal.ofReal L * (if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
              tsum_le_tsum fun n => by
                split_ifs
                · gcongr; exact unifiedSolution_latencyCost_le dep lookahead c u ha.le ermWindow p n
                · simp
        _ = ENNReal.ofReal L * ∑' n, if w.source.capture n < T then
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0 :=
              ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal L * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := by
              gcongr; exact unifiedWorld_frameSpan_le dep p T
    have htrk : w.accruedFrames (w.trackingCost plays) T
        ≤ ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
          + ENNReal.ofReal 2 * w.accruedFrames
              (fun n => ENNReal.ofReal ((w.target n) ^ 2)) T := by
      unfold World.accruedFrames
      calc ∑' n, (if w.source.capture n < T then
              w.trackingCost plays n
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
            else 0)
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
                          exact unifiedSolution_trackingCost_le dep lookahead c u ha.le ermWindow
                            p n
                    _ = _ := by rw [add_mul, mul_assoc]
                · simp
        _ = ENNReal.ofReal (2 * L ^ 2) * (∑' n, if w.source.capture n < T then
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal 2 * (∑' n, if w.source.capture n < T then
                ENNReal.ofReal ((w.target n) ^ 2)
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
              rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        _ ≤ _ := by gcongr; exact unifiedWorld_frameSpan_le dep p T
    have hrough : w.accruedOutputs (w.roughnessCost plays) T
        ≤ ENNReal.ofReal (unifiedRoughCap dep u)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
      unfold World.accruedOutputs
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (unifiedRoughCap dep u)), mul_assoc]
      gcongr
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k => ?_
      split_ifs
      · rw [mul_one]
        exact unifiedWorld_roughnessCost_le_const dep p hu0 hu1
          (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
          (fun r' k' x' hx' => codedSolution_plays_nonneg σ w lookahead r' k' hx') r k
      · simp
    have hmuted_le_one : w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
        ≤ w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
      unfold World.accruedOutputs
      gcongr with r _ k
      dsimp only
      split_ifs <;> simp
    have hmiss : w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
            * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
          + ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate)) := by
      refine (unifiedSolution_accruedOutputs_missed_le dep lookahead c hu0 hu1 ha.le ermWindow p
        hT_nn).trans ?_
      have hsum_coeff : ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
            + ENNReal.ofReal 4
          = ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u) := by
        rw [← ENNReal.ofReal_add (by linarith) (by norm_num)]; congr 1; ring
      calc ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            + ENNReal.ofReal 4
              * w.accruedOutputs (fun r k => if plays r k = none then (1 : ℝ≥0∞) else 0) T
            + ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate))
          ≤ ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            + ENNReal.ofReal 4 * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            + ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate)) := by gcongr
        _ = (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) - 1 + u) + ENNReal.ofReal 4)
              * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            + ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate)) := by
              rw [add_mul]
        _ = _ := by rw [hsum_coeff]
    have hdisc : w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
        ≤ w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + 1 :=
      (unifiedSolution_accruedOutputs_disc_le dep lookahead c hu0 hu1 adaptTime ermWindow p
        hT_nn).trans (add_le_add hmuted_le_one le_rfl)
    gcongr
  -- Integrate the measurable 6-term majorant using `lintegral_add_left'`? Actually use
  -- `lintegral_mono` + `lintegral_add_left` (each term is measurable!).
  have hm_out : Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
    unfold World.accruedOutputs
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    refine measurable_tsum_ennreal_tb fun k => ?_
    exact Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
      measurable_const) measurable_const measurable_const
  have hm_tgt : Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedFrames
        (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T := by
    unfold World.accruedFrames
    refine measurable_tsum_ennreal_tb fun n => ?_
    refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).capture n)
      measurable_const) ?_ measurable_const
    exact (((unifiedWorld_measurableWorld dep).target n).pow_const 2).ennreal_ofReal.mul
      ((((unifiedWorld_measurableWorld dep).capture (n + 1)).sub
        ((unifiedWorld_measurableWorld dep).capture n)).ennreal_ofReal)
  have htgt_int := unifiedWorld_accruedFrames_target_sq_lintegral_le dep T
  calc ∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
          ∂unifiedMeasure
      ≤ ∫⁻ p, ((c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2)
              * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
          + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L
              * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
          + (c.tracking : ℝ≥0∞)
              * (ENNReal.ofReal (2 * L ^ 2)
                  * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
                + ENNReal.ofReal 2 * (unifiedWorld dep p).accruedFrames
                    (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T)
          + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
              * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T)
          + (c.missed : ℝ≥0∞)
              * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
                  * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
                + ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate)))
          + (c.discontinuities : ℝ≥0∞)
              * ((unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T + 1))
          ∂unifiedMeasure := lintegral_mono hpt_all
    _ = (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2)
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
        + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
        + (c.tracking : ℝ≥0∞)
            * (ENNReal.ofReal (2 * L ^ 2)
                * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
              + ENNReal.ofReal 2 * ∫⁻ p, (unifiedWorld dep p).accruedFrames
                  (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T
                  ∂unifiedMeasure)
        + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
            * ∫⁻ p, (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
                ∂unifiedMeasure)
        + (c.missed : ℝ≥0∞)
            * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
                * ∫⁻ p, (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
                    ∂unifiedMeasure
              + ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate)))
        + (c.discontinuities : ℝ≥0∞)
            * ((∫⁻ p, (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
                ∂unifiedMeasure) + 1) := by
          have hm01 : Measurable fun p : UnifiedSpace H R =>
              (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2)
                  * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
                + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L
                  * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)) := measurable_const
          have hm1 : Measurable fun p : UnifiedSpace H R =>
              (c.tracking : ℝ≥0∞)
                * (ENNReal.ofReal (2 * L ^ 2)
                    * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
                  + ENNReal.ofReal 2 * (unifiedWorld dep p).accruedFrames
                      (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T) :=
            measurable_const.mul (measurable_const.add (measurable_const.mul hm_tgt))
          have hm2 : Measurable fun p : UnifiedSpace H R =>
              (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
                * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T) :=
            measurable_const.mul (measurable_const.mul hm_out)
          have hm3 : Measurable fun p : UnifiedSpace H R =>
              (c.missed : ℝ≥0∞)
                * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
                    * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
                  + ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate))) :=
            measurable_const.mul ((measurable_const.mul hm_out).add measurable_const)
          have hm012 : Measurable fun p : UnifiedSpace H R =>
              ((c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2)
                  * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
                + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L
                  * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)))
              + (c.tracking : ℝ≥0∞)
                * (ENNReal.ofReal (2 * L ^ 2)
                    * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
                  + ENNReal.ofReal 2 * (unifiedWorld dep p).accruedFrames
                      (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T) :=
            hm01.add hm1
          have hm0123 : Measurable fun p : UnifiedSpace H R =>
              (((c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2)
                  * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
                + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L
                  * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)))
              + (c.tracking : ℝ≥0∞)
                * (ENNReal.ofReal (2 * L ^ 2)
                    * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
                  + ENNReal.ofReal 2 * (unifiedWorld dep p).accruedFrames
                      (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T))
              + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
                * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T) :=
            hm012.add hm2
          have hm01234 : Measurable fun p : UnifiedSpace H R =>
              ((((c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2)
                  * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
                + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L
                  * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)))
              + (c.tracking : ℝ≥0∞)
                * (ENNReal.ofReal (2 * L ^ 2)
                    * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
                  + ENNReal.ofReal 2 * (unifiedWorld dep p).accruedFrames
                      (fun n => ENNReal.ofReal (((unifiedWorld dep p).target n) ^ 2)) T))
              + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
                * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T))
              + (c.missed : ℝ≥0∞)
                * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
                    * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
                  + ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate))) :=
            hm0123.add hm3
          rw [lintegral_add_left hm01234, lintegral_add_left hm0123, lintegral_add_left hm012,
            lintegral_add_left hm01, lintegral_add_left measurable_const,
            lintegral_const, lintegral_const, measure_univ, mul_one, mul_one,
            lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ (c.sync : ℝ≥0∞) * (ENNReal.ofReal ((2 * L) ^ 2)
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
        + (c.latency : ℝ≥0∞) * (ENNReal.ofReal L
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate))
        + (c.tracking : ℝ≥0∞)
            * (ENNReal.ofReal (2 * L ^ 2)
                * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)
              + ENNReal.ofReal 2 * (ENNReal.ofReal unifiedTargetSqMoment
                  * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate)))
        + (c.roughness : ℝ≥0∞) * (ENNReal.ofReal (unifiedRoughCap dep u)
            * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)))
        + (c.missed : ℝ≥0∞)
            * (ENNReal.ofReal (Real.exp (2 * maxClockLogRate) + 3 + u)
                * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1))
              + ENNReal.ofReal (1 + rOut * (L + Real.exp maxClockLogRate / dep.rate)))
        + (c.discontinuities : ℝ≥0∞)
            * ((ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) + 1) := by
          gcongr
    _ = unifiedTailCeiling dep lookahead c u adaptTime ermWindow * (N : ℝ≥0∞) + C_start := by
          rw [hspan_split]
          unfold unifiedTailCeiling
          dsimp only [C_start, L, rOut]
          rw [ENNReal.ofReal_mul hrough_nn, ENNReal.ofReal_mul hrough_nn,
            ENNReal.ofReal_mul hmiss_coeff_nn, ENNReal.ofReal_mul hmiss_coeff_nn]
          ring

/-- **Unconditional finiteness (`< ⊤`) of `unifiedSolution`'s integrated `avgExpectedCost` on
`UnifiedWorld`.** -/
theorem unifiedSolution_avgExpectedCost_lt_top (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {adaptTime : ℝ} (ha : 0 < adaptTime)
    (ermWindow : ℕ) :
    (unifiedSolution dep lookahead c u adaptTime ermWindow).avgExpectedCost
        unifiedMeasure (unifiedWorld dep) lookahead c < ⊤ :=
  lt_of_le_of_lt (unifiedSolution_avgExpectedCost_le dep lookahead c hu0 hu1 ha ermWindow)
    (unifiedTailCeiling_lt_top dep lookahead c u adaptTime ermWindow)

end IntegratedTailCeiling

end Unisono.Solutions.Adaptive.Unified
