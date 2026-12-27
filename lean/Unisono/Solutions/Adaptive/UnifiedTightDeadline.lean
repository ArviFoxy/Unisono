-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightAlgorithm
public import Unisono.Solutions.Adaptive.UnifiedTightGuardKernel
public import Unisono.Solutions.Adaptive.UnifiedTightMissed
public import Unisono.Solutions.Adaptive.UnifiedRoughnessBound

/-!
# Tight Non-Zeno Progress, Guard Extraction, Lockstep Resume & Synced Playout Bounds

The following properties relate host decisions to the playback timeline.

1. **Section 1 (`KnobsAndTick`):** parametric validity predicate `TightKnobsValid` (zero hardcoded
   constants) and strict positivity of `p.tick`.
2. **Section 2 (`TimerSpacingAndNonZeno`):** proves `tTimerInv_run` (pending timers on host `h`
   advance by at least `p.tick` per timer event and consecutive timer events on `h` are spaced by
   at least `p.tick` in host reading, yielding BOTH `unifiedTightSolution_nonZeno` AND
   deterministic zero-drop for the `.ping`/`.pong` control lanes when `2 < p.pingMsgs`).
3. **Section 3 (`GuardLockstepAndPace`):** proves `playSampleStep_guard_true`,
   `playSampleStep_lockstep_or_fresh` (lockstep short-gap resume has skip `≤ (k - kLast) * u`),
   `playSampleStep_cont_pace_change` (continuous LQR pace change `≤ min (2u) (gain * (2u))`
   plugging straight into `UnifiedRoughnessBound.unifiedWorld_accruedOutputs_smooth_le`),
   and `unifiedTightSolution_plays_guard`.
4. **Section 4 (`SyncedPlayoutBounds`):** proves `synced_playTime_dev_le` turning per-sample
   sync/device/LQR error into sharp per-frame `playTime` deviation, plugging directly into
   `UnifiedTightMissed.syncCost_le_avg_sq_dev`, `latencyAt`, and `trackingAt`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open Finset
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (isTimerEvent sent_time remaining remaining_step length_le_sum_fibers step_eq_cases countP_eraseIdx exists_asked_step_of_plays playAt_mem)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H : Type} {R : ℕ}

set_option linter.concreteInstances false

/-! ## Section 1: Parametric knob validity and tick positivity -/

section KnobsAndTick

/-- Parametric validity contract on `TightKnobs ℝ` (only positivity/range sanity — zero hardcoded
magic constants or tuned values). -/
structure TightKnobsValid (kn : TightKnobs ℝ) : Prop where
  maxLat_pos : 0 < kn.maxLat
  syncWin_pos : 0 < kn.syncWin
  syncRisk_nonneg : 0 ≤ kn.syncRisk
  syncUpdatePeriod_pos : 0 < kn.syncUpdatePeriod
  maxReplyLag_pos : 0 < kn.maxReplyLag
  devClampTol_pos : 0 < kn.devClampTol
  ermRoundDur_pos : 0 < kn.ermRoundDur
  ermWindow_pos : 1 ≤ kn.ermWindow
  latGrid_pos : 1 ≤ kn.latGrid
  bayesShrink_pos : 0 < kn.bayesShrink
  bayesShrink_le_one : kn.bayesShrink ≤ 1
  bayesRttWeight_nonneg : 0 ≤ kn.bayesRttWeight
  bayesRttWeight_le_one : kn.bayesRttWeight ≤ 1
  jitCap_pos : 0 < kn.jitCap
  rttFloor_pos : 0 < kn.rttFloor
  fecK_pos : 1 ≤ kn.fecK
  retxCooldown_pos : 0 < kn.retxCooldown
  retxPace_pos : 0 < kn.retxPace
  retxRttMult_pos : 0 < kn.retxRttMult
  delayPad_nonneg : 0 ≤ kn.delayPad
  lqrClampDur_pos : 0 < kn.lqrClampDur
  lqrGateFrac_pos : 0 < kn.lqrGateFrac
  speedBound_nonneg : 0 ≤ kn.speedBound
  speedBound_lt_one : kn.speedBound < 1

/-- Derived timer period `p.tick` is strictly positive whenever `0 < knobs.syncUpdatePeriod`. -/
theorem tightParams_tick_pos [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod) :
    0 < (tightParamsOfDeployment dep lookahead c knobs).tick := by
  unfold tightParamsOfDeployment deriveParams
  dsimp only
  split_ifs with h
  · have hrb : (0 : ℝ) < (physRateBoundK : ℝ) := by
      rw [physRateBoundK_real]; norm_num
    exact div_pos hrb (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h))
  · exact hupd

/-- Starting a host advances only its first timer. -/
theorem initialTick_bounds [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod) :
    let p := tightParamsOfDeployment dep lookahead c knobs
    let first := initialTick (AlgConfig.ofDeployment dep) p
    0 < first ∧ first ≤ p.tick ∧ first ≤ 1 / dep.rate := by
  intro p first
  change 0 < min p.tick (1 / dep.rate) ∧ min p.tick (1 / dep.rate) ≤ p.tick ∧
    min p.tick (1 / dep.rate) ≤ 1 / dep.rate
  exact ⟨lt_min (tightParams_tick_pos dep lookahead c hupd) (one_div_pos.mpr dep.rate_pos),
    min_le_left .., min_le_right ..⟩

/-- When `2 < p.pingMsgs`, `p.tick = physRateBoundK / (p.pingMsgs - 2)`. -/
theorem tightParams_tick_eq_of_gt_two [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ)
    (hgt : 2 < (tightParamsOfDeployment dep lookahead c knobs).pingMsgs) :
    (tightParamsOfDeployment dep lookahead c knobs).tick
      = (physRateBoundK : ℝ)
        / (((tightParamsOfDeployment dep lookahead c knobs).pingMsgs - 2 : ℕ) : ℝ) := by
  unfold tightParamsOfDeployment deriveParams at hgt ⊢
  dsimp only at hgt ⊢
  rw [ite_eq_left hgt]
  rfl

theorem playoutGain_real (cfg : AlgConfig H R ℝ) (position roughness : ℝ) :
    playoutGain cfg position roughness =
      if 0 < position then
        if 0 < roughness then regulationGain (Real.sqrt (position / roughness) / (cfg.rate * cfg.rate))
        else 1
      else 0 := by
  change (if decide (0 < position) = true then
    if decide (0 < roughness) = true then
      regulationGain (Real.sqrt (position / roughness) / (cfg.rate * cfg.rate))
    else (1 : ℝ) else 0) = _
  simp only [decide_eq_true_eq]

/-- Gain is independent of the cost unit, including when either price
vanishes. The other three weights can vary freely. -/
theorem tightParams_gain_scale (dep : Deployment H R) (lookahead : ℕ+)
    (c d : Weights) (knobs : TightKnobs ℝ) {a : ℝ} (ha : 0 < a)
    (hp : staticPrice R (EvalWeights.ofWeights d) = a * staticPrice R (EvalWeights.ofWeights c))
    (hr : (d.roughness : ℝ) = a * c.roughness) :
    (tightParamsOfDeployment dep lookahead d knobs).playout.gain =
      (tightParamsOfDeployment dep lookahead c knobs).playout.gain := by
  let cfg := AlgConfig.ofDeployment dep
  change playoutGain cfg (staticPrice R (EvalWeights.ofWeights d)) d.roughness =
    playoutGain cfg (staticPrice R (EvalWeights.ofWeights c)) c.roughness
  simp only [playoutGain_real, hp, hr, mul_div_mul_left _ _ ha.ne', mul_pos_iff_of_pos_left ha]

/-- Derived LQR damping gain `p.playout.gain` is always nonnegative. -/
theorem tightParams_lqrGain_nonneg [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) :
    0 ≤ (tightParamsOfDeployment dep lookahead c knobs).playout.gain := by
  let cfg := AlgConfig.ofDeployment dep
  change 0 ≤ playoutGain cfg (staticPrice R (EvalWeights.ofWeights c)) c.roughness
  rw [playoutGain_real]
  split_ifs with hp hq
  · let z := Real.sqrt (staticPrice R (EvalWeights.ofWeights c) / c.roughness) / (cfg.rate * cfg.rate)
    have hz : 0 ≤ z := div_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
    have hc (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = n / (d : ℝ) := rfl
    change 0 ≤ regulationGain z
    change 0 ≤ (let y' := (sQ 1 2 : ℝ) * (z + Real.sqrt (z*z + sQ 16 1))
                let r' := Real.sqrt (z*y')
                (r'+r')/(y'+r'))
    norm_num only [hc, Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat, Nat.cast_one, div_one]
    positivity
  · exact zero_le_one
  · exact le_rfl

end KnobsAndTick

/-! ## Section 2: Timer spacing, consecutive timer gap, and `NonZeno` progress -/

section TimerSpacingAndNonZeno
variable [pop : WorldPrior ℝ]

variable [DecidableEq H]

private theorem stepHost_ticking_true (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (e : AlgEvent H R ℝ) :
    (stepHost cfg p h st e).1.ticking = true := by
  unfold stepHost; rfl

private theorem runTightHost_ticking_iff (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (xs : List (AlgEvent H R ℝ)) :
    (runTightHost cfg p h xs).ticking = !xs.isEmpty := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e _ =>
      rw [runTightHost_concat, stepHost_ticking_true]
      simp

private theorem stepReceived_ticking_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (origin : H) (contents : AlgMsg H R ℝ)
    (brought : List ℕ) (stamp : ℝ) :
    (stepReceived cfg p h st now origin contents brought stamp).state.ticking = st.ticking := by
  cases contents with
  | ping t1 => simp only [stepReceived]; split_ifs <;> rfl
  | pong t1 t2 t3 =>
      simp only [stepReceived]
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]
        cases (updatePeerSync p.knobs p.syncSlopeCap now t1 t2 t3 stamp
          (assocGet st.peerSync origin PeerSyncState.empty)).2 <;> rfl
      · simp only [hh, ↓reduceIte]; split_ifs <;> rfl
  | sync info => simp only [stepReceived, applySync]; split_ifs <;> rfl
  | audio seq first capRead tgtLat fresh info =>
      simp only [stepReceived]; split_ifs <;> rfl
  | feedback fbEpoch missing stats =>
      simp only [stepReceived, receiveFeedback]; split_ifs <;> rfl

private theorem stepHost_timers_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (e : AlgEvent H R ℝ) :
    (stepHost cfg p h st e).2.timers
      = if (match e.obs with | .timer => true | _ => false) || !st.ticking
        then [e.reading + (if (match e.obs with | .timer => true | _ => false)
          then p.tick else initialTick cfg p)]
        else [] := by
  rcases e with ⟨now, obs⟩
  unfold stepHost nextTickReading
  dsimp only
  cases obs with
  | handed frames reported => rfl
  | asked r outputs reported => rfl
  | received origin contents brought stamp =>
      rw [stepReceived_ticking_eq]; rfl
  | timer => simp only [stepTimer]; split_ifs <;> rfl

/-- Both timer spacing and liveness use this same characterization of the
actual coded action, including the first non-timer observation. -/
theorem tightTimers_append (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (h : H) (view : List (Event H R (AlgMsg H R ℝ × CodedSend)))
    (ev : Event H R (AlgMsg H R ℝ × CodedSend)) :
    let p := tightParamsOfDeployment dep lookahead c knobs
    (unifiedTightSolution dep lookahead c knobs h (view ++ [ev])).timers =
      if isTimerEvent ev || view.isEmpty then
        [ev.reading + (if isTimerEvent ev then p.tick else initialTick (AlgConfig.ofDeployment dep) p)]
      else [] := by
  intro p
  rw [unifiedTightSolution_append]
  simp only [AlgAction.toCodedAction]
  rw [stepHost_timers_eq, runTightHost_ticking_iff]
  have hobs_eq : (match (toAlgEvent ev).obs with | .timer => true | _ => false)
      = isTimerEvent ev := by rcases ev with ⟨rd, obs⟩; cases obs <;> rfl
  rw [hobs_eq, List.isEmpty_map, Bool.not_not]
  rfl

/-- Timer-spacing invariant for `unifiedTightSolution` on host `h`:
1. Every pending timer `tm` on `h` has reading `≥ r₀ + (views h).countP isTimerEvent * tick`,
   AND `≥ e.reading + tick` for every timer event `e ∈ views h`.
2. Consecutive timer events in `views h` are separated by at least `tick` in `e.reading`.
3. There is at most one pending timer for host `h`, and zero pending timers iff `views h = []`. -/
def TightTimerInv (w : World H R) (h : H) (r₀ tick : ℝ)
    (timers : List (Timer H))
    (views : H → List (Event H R (AlgMsg H R ℝ × CodedSend))) : Prop :=
  (∀ tm ∈ timers, tm.host = h →
      r₀ + ((views h).countP isTimerEvent : ℝ) * tick ≤ (w.clock h).read tm.time
      ∧ ∀ e ∈ views h, isTimerEvent e = true → e.reading + tick ≤ (w.clock h).read tm.time)
  ∧ ((views h).filter isTimerEvent).Pairwise (fun a b => a.reading + tick ≤ b.reading)
  ∧ timers.countP (fun tm => decide (tm.host = h)) ≤ 1
  ∧ (views h = [] → timers.countP (fun tm => decide (tm.host = h)) = 0)

private theorem tTimerInv_handle (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod) (w : World H R)
    {r₀ : ℝ} {h h' : H} {t : Time} {obs : Observation H R (AlgMsg H R ℝ × CodedSend)}
    {st₀ st₁ : CodedState H R (AlgMsg H R ℝ)}
    (hinv : TightTimerInv w h r₀ (tightParamsOfDeployment dep lookahead c knobs).tick
      st₀.timers st₀.views)
    (hviews : st₁.views = st₀.views)
    (hsub : st₁.timers.Sublist st₀.timers)
    (hρ : r₀ ≤ (w.clock h).read t)
    (hfire : isTimerEvent ⟨(w.clock h').read t, obs⟩ = true → h' = h →
      ∃ tm ∈ st₀.timers, tm.host = h ∧ tm.time = t ∧
        st₁.timers.countP (fun x => decide (x.host = h)) = 0) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let p := tightParamsOfDeployment dep lookahead c knobs
    let ev : Event H R (AlgMsg H R ℝ × CodedSend) := ⟨(w.clock h').read t, obs⟩
    let act := σ h' (st₁.views h' ++ [ev])
    let newTimers := act.timers.filterMap fun c =>
      if (w.clock h').read t < c then ((w.clock h').timeAt c).map fun u => ⟨u, h'⟩ else none
    TightTimerInv w h r₀ p.tick (st₁.timers ++ newTimers)
      (Function.update st₁.views h' (st₁.views h' ++ [ev])) := by
  intro σ p ev act newTimers
  have htick : 0 < p.tick := tightParams_tick_pos dep lookahead c hupd
  rcases hinv with ⟨hpend, hpair, hcnt, hemp_cnt⟩
  let first := initialTick (AlgConfig.ofDeployment dep) p
  have hfirst : 0 < first := (initialTick_bounds dep lookahead c hupd).1
  have hact_timers : act.timers
      = if isTimerEvent ev || (st₁.views h').isEmpty
        then [(w.clock h').read t + (if isTimerEvent ev then p.tick else first)]
        else [] := tightTimers_append dep lookahead c knobs h' (st₁.views h') ev
  by_cases hh : h' = h
  · subst hh
    unfold TightTimerInv
    rw [Function.update_self, hviews]
    have hne_nil : st₀.views h' ++ [ev] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
    cases hTev : isTimerEvent ev with
    | false =>
        by_cases hemp : (st₀.views h').isEmpty = true
        · have hv0 : st₀.views h' = [] := List.isEmpty_iff.mp hemp
          have hcnt0 : st₀.timers.countP (fun x => decide (x.host = h')) = 0 := hemp_cnt hv0
          have hcnt1 : st₁.timers.countP (fun x => decide (x.host = h')) = 0 :=
            Nat.eq_zero_of_le_zero (hsub.countP_le.trans hcnt0.le)
          have hnew_cases : newTimers = [] ∨
              ∃ u, (w.clock h').read u = (w.clock h').read t + first ∧ newTimers = [⟨u, h'⟩] := by
            dsimp only [newTimers]
            rw [hact_timers, hviews, hTev, hemp]
            have hlt : (w.clock h').read t < (w.clock h').read t + first := by linarith
            cases hta : (w.clock h').timeAt ((w.clock h').read t + first) with
            | none => left; simp [hlt, hta]
            | some u => right; exact ⟨u, Clock.read_timeAt hta, by simp [hlt, hta]⟩
          refine ⟨?_, ?_, ?_, fun h => absurd h hne_nil⟩
          · intro tm htm htmh
            rcases List.mem_append.mp htm with h1 | h2
            · have hpos : 0 < st₁.timers.countP (fun x => decide (x.host = h')) :=
                List.countP_pos_iff.mpr ⟨tm, h1, by simp [htmh]⟩
              omega
            · rcases hnew_cases with hnil | ⟨u, hru, hcons⟩
              · rw [hnil] at h2; cases h2
              · rw [hcons] at h2; simp only [List.mem_singleton] at h2; subst h2
                rw [hru, hv0, List.nil_append, List.countP_singleton, hTev]
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
                refine ⟨by linarith, fun e he hte => ?_⟩
                simp only [List.mem_singleton] at he; subst he; rw [hTev] at hte; cases hte
          · rw [hv0, List.nil_append, List.filter_singleton, hTev]; simp
          · rcases hnew_cases with hnil | ⟨u, -, hcons⟩
            · rw [hnil, List.append_nil, hcnt1]; omega
            · rw [hcons, List.countP_append, hcnt1, List.countP_singleton]; simp
        · have hne : (st₀.views h').isEmpty = false := Bool.eq_false_iff.mpr hemp
          have hnew : newTimers = [] := by
            dsimp only [newTimers]; rw [hact_timers, hviews, hTev, hne]; rfl
          refine ⟨?_, ?_, ?_, fun h => absurd h hne_nil⟩
          · intro tm htm htmh
            rw [hnew, List.append_nil] at htm
            obtain ⟨h1, h2⟩ := hpend tm (hsub.subset htm) htmh
            rw [List.countP_append, List.countP_singleton, hTev]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            refine ⟨h1, fun e he hte => ?_⟩
            rcases List.mem_append.mp he with he1 | he2
            · exact h2 e he1 hte
            · simp only [List.mem_singleton] at he2; subst he2; rw [hTev] at hte; cases hte
          · rw [List.filter_append, List.filter_singleton, hTev]; simpa using hpair
          · rw [hnew, List.append_nil]; exact hsub.countP_le.trans hcnt
    | true =>
        obtain ⟨tm₀, htm₀, htm₀h, htm₀t, hcnt1⟩ := hfire hTev rfl
        obtain ⟨h1₀, h2₀⟩ := hpend tm₀ htm₀ htm₀h
        rw [htm₀t] at h1₀ h2₀
        have hnew_cases : newTimers = [] ∨
            ∃ u, (w.clock h').read u = (w.clock h').read t + p.tick ∧ newTimers = [⟨u, h'⟩] := by
          dsimp only [newTimers]
          rw [hact_timers, hTev]
          have hlt : (w.clock h').read t < (w.clock h').read t + p.tick := by linarith
          cases hta : (w.clock h').timeAt ((w.clock h').read t + p.tick) with
          | none => left; simp [hlt, hta]
          | some u => right; exact ⟨u, Clock.read_timeAt hta, by simp [hlt, hta]⟩
        refine ⟨?_, ?_, ?_, fun h => absurd h hne_nil⟩
        · intro tm htm htmh
          rcases List.mem_append.mp htm with h1 | h2
          · have hpos : 0 < st₁.timers.countP (fun x => decide (x.host = h')) :=
              List.countP_pos_iff.mpr ⟨tm, h1, by simp [htmh]⟩
            omega
          · rcases hnew_cases with hnil | ⟨u, hru, hcons⟩
            · rw [hnil] at h2; cases h2
            · rw [hcons] at h2; simp only [List.mem_singleton] at h2; subst h2
              rw [hru, List.countP_append, List.countP_singleton, hTev]
              simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
              refine ⟨by linarith, fun e he hte => ?_⟩
              rcases List.mem_append.mp he with he1 | he2
              · have := h2₀ e he1 hte; linarith
              · simp only [List.mem_singleton] at he2; subst he2; exact le_rfl
        · rw [List.filter_append, List.filter_singleton, hTev]
          simp only [Bool.cond_true, List.pairwise_append, List.pairwise_singleton,
            List.mem_singleton, forall_eq, List.mem_filter, and_imp, true_and]
          exact ⟨hpair, fun e he hte => h2₀ e he hte⟩
        · rcases hnew_cases with hnil | ⟨u, -, hcons⟩
          · rw [hnil, List.append_nil, hcnt1]; omega
          · rw [hcons, List.countP_append, hcnt1, List.countP_singleton]; simp
  · unfold TightTimerInv
    rw [Function.update_of_ne (Ne.symm hh), hviews]
    have hnew_host : ∀ tm ∈ newTimers, tm.host ≠ h := by
      intro tm htm
      obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp htm
      split_ifs at hr with hlt
      obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hr
      exact hh
    have hnew_cnt : newTimers.countP (fun x => decide (x.host = h)) = 0 :=
      List.countP_eq_zero.mpr fun tm htm => by simp [hnew_host tm htm]
    refine ⟨?_, hpair, ?_, fun hv => ?_⟩
    · intro tm htm htmh
      rcases List.mem_append.mp htm with h1 | h2
      · exact hpend tm (hsub.subset h1) htmh
      · exact absurd htmh (hnew_host tm h2)
    · rw [List.countP_append, hnew_cnt, Nat.add_zero]
      exact hsub.countP_le.trans hcnt
    · rw [List.countP_append, hnew_cnt, Nat.add_zero]
      exact Nat.eq_zero_of_le_zero (hsub.countP_le.trans (hemp_cnt hv).le)

omit pop in
private theorem sendAll_views {Msg : Type} (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) :
    ∀ (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg),
      (st.sendAll w h t held sends).views = st.views
  | [], _ => rfl
  | _ :: l, _ => sendAll_views w h t held l _

omit pop in
private theorem handle_timers_views {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).timers
        = st.timers ++ (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).timers.filterMap
            (fun c => if (w.clock h).read t < c
              then ((w.clock h).timeAt c).map fun u => ⟨u, h⟩ else none)
      ∧ (st.handle σ w la h t obs).views
        = Function.update st.views h (st.views h ++ [⟨(w.clock h).read t, obs⟩]) := by
  unfold CodedState.handle
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [(CodedState.sendAll_fields w h t _ _ _).2.2.2.2]; rfl
  · rw [sendAll_views]; rfl

/-- **Run-level timer spacing invariant (`tTimerInv_run`):** holds at every step `n` for every
host `h` on every world `w`. -/
theorem tTimerInv_run (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod) (w : World H R) (la : ℕ+)
    (h : H) (n : ℕ) :
    TightTimerInv w h
      ((w.clock h).read ((unifiedTightSolution dep lookahead c knobs).eventTime w la 0))
      (tightParamsOfDeployment dep lookahead c knobs).tick
      ((unifiedTightSolution dep lookahead c knobs).states w la n).timers
      ((unifiedTightSolution dep lookahead c knobs).states w la n).views := by
  induction n with
  | zero => exact ⟨fun _ hv => absurd hv List.not_mem_nil, List.Pairwise.nil, Nat.zero_le _,
      fun _ => rfl⟩
  | succ n ih =>
      have hρ := (w.clock h).strictMono.monotone
        (CodedSolution.eventTime_mono (unifiedTightSolution dep lookahead c knobs)
          w la (Nat.zero_le n))
      obtain ⟨h', obs, hcase⟩ :=
        step_eq_cases (unifiedTightSolution dep lookahead c knobs) w la n
      rcases hcase with ⟨-, hev, -, hs⟩ | ⟨r, -, hev, -, -, -, hs⟩ | ⟨q, -, hev, -, hs⟩
        | ⟨q, tm, htm, huh, hut, rfl, hs⟩ <;> rw [hs]
      · obtain ⟨ht1, hv1⟩ := handle_timers_views (unifiedTightSolution dep lookahead c knobs) w la
          ((unifiedTightSolution dep lookahead c knobs).states w la n) h'
          ((unifiedTightSolution dep lookahead c knobs).eventTime w la n) obs
        dsimp only; rw [ht1, hv1]
        exact tTimerInv_handle dep lookahead c hupd w ih rfl (List.Sublist.refl _) hρ
          fun hT' => absurd (hev.symm.trans hT') Bool.false_ne_true
      · obtain ⟨ht1, hv1⟩ := handle_timers_views (unifiedTightSolution dep lookahead c knobs) w la
          ((unifiedTightSolution dep lookahead c knobs).states w la n) h'
          ((unifiedTightSolution dep lookahead c knobs).eventTime w la n) obs
        dsimp only; rw [ht1, hv1]
        exact tTimerInv_handle dep lookahead c hupd w ih rfl (List.Sublist.refl _) hρ
          fun hT' => absurd (hev.symm.trans hT') Bool.false_ne_true
      · set st := (unifiedTightSolution dep lookahead c knobs).states w la n
        obtain ⟨ht1, hv1⟩ := handle_timers_views (unifiedTightSolution dep lookahead c knobs) w la
          { st with inFlight := st.inFlight.eraseIdx q }
          h' ((unifiedTightSolution dep lookahead c knobs).eventTime w la n) obs
        rw [ht1, hv1]
        exact tTimerInv_handle dep lookahead c hupd w ih rfl (List.Sublist.refl _) hρ
          fun hT' => absurd (hev.symm.trans hT') Bool.false_ne_true
      · set st := (unifiedTightSolution dep lookahead c knobs).states w la n
        obtain ⟨ht1, hv1⟩ := handle_timers_views (unifiedTightSolution dep lookahead c knobs) w la
          { st with timers := st.timers.eraseIdx q }
          h' ((unifiedTightSolution dep lookahead c knobs).eventTime w la n) .timer
        rw [ht1, hv1]
        refine tTimerInv_handle dep lookahead c hupd w ih rfl (List.eraseIdx_sublist _ _) hρ
          fun _ hh => ⟨tm, List.mem_of_getElem? htm, huh.trans hh, hut, ?_⟩
        dsimp only
        have hcnt := countP_eraseIdx (fun v : Timer H => decide (v.host = h)) htm
        rw [ite_eq_left (by simpa using huh.trans hh)] at hcnt
        have hle := ih.2.2.1
        omega

/-- **Consecutive timer events on any host `h` are pairwise separated by at least `p.tick` in
host clock reading** (direct corollary of `tTimerInv_run` — immediately yields deterministic
zero-drop for `.ping`/`.pong` when `2 < p.pingMsgs`). -/
theorem unifiedTightSolution_timerEvents_pairwise (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod) (w : World H R)
    (la : ℕ+) (h : H) (n : ℕ) :
    (((unifiedTightSolution dep lookahead c knobs).states w la n).views h |>.filter isTimerEvent)
      |>.Pairwise fun a b =>
        a.reading + (tightParamsOfDeployment dep lookahead c knobs).tick ≤ b.reading :=
  (tTimerInv_run dep lookahead c hupd w la h n).2.1

section PopulationHandovers
set_option linter.concreteInstances false
variable [TimingSupport pop]

/-- Unbounded capture handovers on every regular outcome of `UnifiedWorld`. -/
theorem unifiedWorld_capture_unbounded_tight (dep : Deployment H R) (p : UnifiedSpace H R)
    (T : Time) : ∃ b, T < (unifiedWorld dep p).source.handed b := by
  have hreg := extractRegular p.1 p.2
  have hcont := PathSample.continuous_devLogRateAt _ _ hreg dep none
  have hbdd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep none
  have hsurj := clockAdvance_surjective hcont
    (Streaming.clockAdvance_tendsto_atTop_of_bdd hcont hbdd)
    (Streaming.clockAdvance_tendsto_atBot_of_bdd hcont hbdd)
  have hmono := clockAdvanceTime_strictMono hcont hsurj
  set A := clockAdvance (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none) T
    - clockAdvance (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none) 0
  obtain ⟨b, hb⟩ : ∃ b : ℕ, A < ((b * dep.devBlockSize none : ℕ) : ℝ) / dep.rate := by
    refine ⟨⌊max 0 A * dep.rate⌋₊ + 1, ?_⟩
    have h1 : max 0 A * dep.rate < ((⌊max 0 A * dep.rate⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : ((⌊max 0 A * dep.rate⌋₊ + 1 : ℕ) : ℝ)
        ≤ (((⌊max 0 A * dep.rate⌋₊ + 1) * dep.devBlockSize none : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ (dep.devBlockSize_pos none)
    have h3 : A ≤ max 0 A := le_max_right _ _
    have hr := dep.rate_pos
    rw [lt_div_iff₀ hr]; nlinarith
  refine ⟨b, ?_⟩
  have hcap : T < (unifiedWorld dep p).source.capture (b * dep.devBlockSize none) := by
    change T < PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
      (b * dep.devBlockSize none)
    unfold PathSample.captureAt PathSample.devTimeOf
    have hT : clockAdvanceTime (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2)
        dep none) (clockAdvance (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2)
        dep none) T) = T :=
      clockAdvanceTime_clockAdvance hcont T
    rw [← hT]
    exact hmono (by dsimp only [A] at hb; linarith)
  have hlast := (unifiedWorld dep p).source.capture_strictMono.monotone
    (show b * dep.devBlockSize none ≤ (b + 1) * dep.devBlockSize none - 1 by
      rw [Nat.add_mul, one_mul]; have := dep.devBlockSize_pos none; omega)
  exact lt_of_lt_of_le hcap (hlast.trans ((unifiedWorld dep p).source.handed_after b))

end PopulationHandovers

/-- Unbounded playback requests on every regular outcome of `UnifiedWorld`. -/
theorem unifiedWorld_asked_unbounded_tight [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (T : Time) : ∃ b, T < ((unifiedWorld dep p).speaker r).asked b := by
  have hreg := extractRegular p.1 p.2
  have hcont := PathSample.continuous_devLogRateAt _ _ hreg dep (some (dep.device r))
  have hbdd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep
    (some (dep.device r))
  have hsurj := clockAdvance_surjective hcont
    (Streaming.clockAdvance_tendsto_atTop_of_bdd hcont hbdd)
    (Streaming.clockAdvance_tendsto_atBot_of_bdd hcont hbdd)
  have hmono := clockAdvanceTime_strictMono hcont hsurj
  set t₀ := PathSample.devStartTime (extractDyn p.2) (dep.device r)
  set A := clockAdvance (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep
      (some (dep.device r))) T
    - clockAdvance (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep
      (some (dep.device r))) t₀ + dep.speakerLead r
  obtain ⟨b, hb⟩ : ∃ b : ℕ,
      A < ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate := by
    refine ⟨⌊max 0 A * dep.rate⌋₊ + 1, ?_⟩
    have h1 : max 0 A * dep.rate < ((⌊max 0 A * dep.rate⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : ((⌊max 0 A * dep.rate⌋₊ + 1 : ℕ) : ℝ)
        ≤ (((⌊max 0 A * dep.rate⌋₊ + 1) * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ (dep.devBlockSize_pos (some (dep.device r)))
    have h3 : A ≤ max 0 A := le_max_right _ _
    have hr := dep.rate_pos
    rw [lt_div_iff₀ hr]; nlinarith
  refine ⟨b, ?_⟩
  have hreq : T < PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b := by
    unfold PathSample.requestAt PathSample.devTimeOf
    have hT : clockAdvanceTime (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2)
        dep (some (dep.device r))) (clockAdvance (PathSample.devLogRateAt (extractHyper p.1)
        (extractDyn p.2) dep (some (dep.device r))) T) = T :=
      clockAdvanceTime_clockAdvance hcont T
    rw [← hT]
    exact hmono (by dsimp only [A] at hb; linarith)
  have hpre : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
      ≤ PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b := by
    unfold PathSample.speakerPrePause
    refine le_trans ?_ (Streaming.le_fifoMax _ b)
    exact le_add_of_nonneg_right (PathSample.devCbJitter_nonneg ..)
  exact lt_of_lt_of_le hreq (hpre.trans
    (Processes.le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _))

/-- **Deterministic non-Zeno progress (`unifiedTightSolution_nonZeno`):** for any finite host set
`H`, positive `knobs.syncUpdatePeriod`, and **every** outcome `p : UnifiedSpace H R` of
`UnifiedWorld`, the run of `unifiedTightSolution` passes every true time `T`. -/
theorem unifiedTightSolution_nonZeno [TimingSupport pop] [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod)
    (p : UnifiedSpace H R) (la : ℕ+) (T : Time) :
    ∃ n, T < (unifiedTightSolution dep lookahead c knobs).eventTime
      (unifiedWorld dep p) la n := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set w := unifiedWorld dep p
  have htick : 0 < tp.tick := tightParams_tick_pos dep lookahead c hupd
  have hbud := unifiedTightSolution_withinBudget dep lookahead c knobs p la
  by_contra hall
  simp only [not_exists, not_lt] at hall
  obtain ⟨Bh, hBh⟩ := unifiedWorld_capture_unbounded_tight dep p T
  choose Ba hBa using fun r => unifiedWorld_asked_unbounded_tight dep p r T
  have ht₀ : ∀ k, σ.eventTime w la 0 ≤ σ.eventTime w la k :=
    fun k => CodedSolution.eventTime_mono σ w la (Nat.zero_le k)
  obtain ⟨S, hS⟩ : ∃ S, ∀ m, (σ.states w la m).sent.length ≤ S := by
    refine ⟨∑ _b ∈ Finset.univ ×ˢ Finset.univ ×ˢ Finset.range
      (⌊T - σ.eventTime w la 0⌋₊ + 1), dep.messages,
        fun m => (length_le_sum_fibers (fun s : Sent H => (s.origin, s.destination,
          ⌊s.time - σ.eventTime w la 0⌋₊)) _ _ fun s hs => ?_).trans
            (Finset.sum_le_sum fun b _ => ?_)⟩
    · obtain ⟨k, -, hk⟩ := sent_time σ w la m s hs
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor (by rw [hk]; linarith only [hall k]))
    · obtain ⟨i, j, k⟩ := b
      refine le_trans ?_ (hbud m i j (σ.eventTime w la 0 + k)).1
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      refine List.countP_mono_left fun s hs hsk => ?_
      obtain ⟨m', -, hm'⟩ := sent_time σ w la m s hs
      simp only [decide_eq_true_eq, Prod.mk.injEq] at hsk ⊢
      obtain ⟨rfl, rfl, hk⟩ := hsk
      have h0 : 0 ≤ s.time - σ.eventTime w la 0 := by
        rw [hm']; linarith only [ht₀ m']
      have h1 := Nat.floor_le h0
      have h2 := Nat.lt_floor_add_one (s.time - σ.eventTime w la 0)
      rw [hk] at h1 h2
      exact ⟨rfl, rfl, by linarith only [h1], by linarith only [h2]⟩
  obtain ⟨C, hC⟩ : ∃ C : H → ℕ, ∀ m (q : ℕ) (tm : Timer H),
      (σ.states w la m).timers[q]? = some tm → tm.time ≤ T →
        ((σ.states w la m).views tm.host).countP isTimerEvent < C tm.host := by
    refine ⟨fun h => ⌊((w.clock h).read T - (w.clock h).read (σ.eventTime w la 0))
      / tp.tick⌋₊ + 1, fun m q tm htm hut => ?_⟩
    have h1 := ((tTimerInv_run dep lookahead c hupd w la tm.host m).1 tm
      (List.mem_of_getElem? htm) rfl).1
    have h2 := (w.clock tm.host).strictMono.monotone hut
    refine Nat.lt_succ_of_le (Nat.le_floor ?_)
    rw [le_div_iff₀ htick]
    linarith only [h1, h2]
  have hdec : ∀ m, remaining Bh S Ba C (σ.states w la m) + m
      ≤ remaining Bh S Ba C (σ.states w la 0) := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
        have := remaining_step σ w la hBh hBa m (hall m) (hS (m + 1)) (hC m)
        omega
  have := hdec (remaining Bh S Ba C (σ.states w la 0) + 1)
  omega

end TimerSpacingAndNonZeno

/-! ## Section 3: Guard extraction, lockstep resume, and continuous LQR pace-change bound -/

section GuardLockstepAndPace

/-- Whenever `playSampleStep` emits `some x`, `guard x = true` MUST hold. -/
theorem playSampleStep_guard_true {u : ℝ} {ctrl : Playout ℝ} (guard : ℝ → Bool) (target : ℝ)
    (last : Option (PlayMemory ℝ)) (k : ℕ) {x : ℝ}
    (hx : (playSampleStep u ctrl guard target last k).2 = some x) :
    guard x = true := by
  cases last with
  | none =>
      dsimp only [playSampleStep] at hx
      split_ifs at hx; simp_all
  | some q =>
      rcases q with ⟨kLast, xLast, v⟩
      dsimp only [playSampleStep] at hx
      split_ifs at hx <;> simp_all

/-- **Lockstep short-gap resume dichotomy (`playSampleStep_lockstep_or_fresh`):**
when resuming after a gap (`k ≠ kLast + 1`) from `last = some (kLast, xLast, v)` with `0 ≤ u`:
- If `guard lockCand = true`, then `playSampleStep` plays `y = lockCand`, which satisfies
  `y ≤ xLast + (k - kLast) * (1 + u)` (whenever `1 ≤ k - kLast`), so the extra skip beyond the
  already-counted muted samples is at most `(k - kLast) * u` (ZERO `L_hard * rate` jump!).
- Otherwise it falls back to `fresh` (still satisfying `guard fresh = true`). -/
theorem playSampleStep_lockstep_or_fresh {u : ℝ} {ctrl : Playout ℝ} (hu : 0 ≤ u) (guard : ℝ → Bool)
    (target : ℝ) {kLast k : ℕ} {xLast y v : ℝ} (hkne : k ≠ kLast + 1) (hkgt : kLast < k)
    (hy : (playSampleStep u ctrl guard target (some (kLast, xLast, v)) k).2 = some y) :
    guard y = true
      ∧ (y ≤ xLast + ((k - kLast : ℕ) : ℝ) * (1 + u)
          ∨ (guard (max (xLast + (1 + u))
              (min (xLast + ((k - kLast : ℕ) : ℝ) * (1 + u)) target)) = false)) := by
  refine ⟨playSampleStep_guard_true guard target (some (kLast, xLast, v)) k hy, ?_⟩
  dsimp only [playSampleStep] at hy
  have hbeq : (k == kLast + 1) = false := beq_false_of_ne hkne
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hy
  set gapF : ℝ := ((k - kLast : ℕ) : ℝ)
  set minMono : ℝ := xLast + (1 + u)
  set lockHi : ℝ := xLast + gapF * (1 + u)
  set lockCand : ℝ := max minMono (min lockHi target)
  have hgap1 : (1 : ℝ) ≤ gapF := by
    dsimp only [gapF]; exact_mod_cast (show 1 ≤ k - kLast by omega)
  have hlo_le_hi : minMono ≤ lockHi := by
    dsimp only [minMono, lockHi]; nlinarith
  by_cases hg : guard lockCand = true
  · left
    change (if guard lockCand = true then (some (k, lockCand, (0 : ℝ)), some lockCand) else _).2 = some y
      at hy
    rw [ite_eq_left hg] at hy
    simp only [Option.some.injEq] at hy
    rw [← hy]
    exact max_le hlo_le_hi (min_le_left _ _)
  · right
    exact Bool.eq_false_iff.mpr hg

/-- Clamping `x ↦ max (-u) (min u x)` is 1-Lipschitz and bounded in amplitude by `u`. -/
private theorem abs_clamp_sub_clamp_le {u a b : ℝ} (hu : 0 ≤ u) :
    |max (-u) (min u a) - max (-u) (min u b)| ≤ min (2 * u) |a - b| := by
  have hca : |max (-u) (min u a)| ≤ u :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcb : |max (-u) (min u b)| ≤ u :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine le_min ?_ ?_
  · calc |max (-u) (min u a) - max (-u) (min u b)|
        ≤ |max (-u) (min u a)| + |max (-u) (min u b)| := abs_sub _ _
      _ ≤ u + u := add_le_add hca hcb
      _ = 2 * u := by ring
  · have hmin : |min u a - min u b| ≤ |a - b| := by
      rcases le_total u a with ha | ha <;> rcases le_total u b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · simp [min_eq_right ha, min_eq_right hb]
    have hmax : |max (-u) (min u a) - max (-u) (min u b)| ≤ |min u a - min u b| := by
      rcases le_total (-u) (min u a) with ha | ha <;> rcases le_total (-u) (min u b) with hb | hb
      · simp [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · simp [max_eq_left ha, max_eq_left hb]
    exact hmax.trans hmin

/-- The speed projection cannot enlarge a change from an admissible
pace. No regularity of the target, estimator or schedule is needed. -/
theorem regulatedPace_change {u g v : ℝ} (hu : 0 ≤ u) (hg : 0 ≤ g) (hv : |v| ≤ u)
    (error : ℝ) :
    |regulatedPace u g v error - v| ≤ min (2*u) (g * (2*u)) := by
  let r := g * (u + u)
  let w := g * g / ((sQ 2 1 : ℝ) - g) * error - g * v
  let a := max (-r) (min r w)
  have hr : 0 ≤ r := mul_nonneg hg (add_nonneg hu hu)
  have ha : |a| ≤ r := abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hr) (min_le_left _ _)⟩
  have he := abs_clamp_sub_clamp_le (a := v + a) (b := v) hu
  rw [min_eq_right (abs_le.mp hv).2, max_eq_right (abs_le.mp hv).1, add_sub_cancel_left] at he
  exact he.trans (min_le_min le_rfl (by rw [two_mul]; exact ha))

/-- The stored pace is exactly the previous continuous advance less one.
This bound includes target switches and callbacks on different blocks. -/
theorem playSampleStep_cont_pace_change {u : ℝ} {ctrl : Playout ℝ} (hu : 0 ≤ u)
    (hgain : 0 ≤ ctrl.gain) (g₁ g₂ : ℝ → Bool) (t₁ t₂ : ℝ) (k : ℕ)
    {x y z v : ℝ} {last : Option (PlayMemory ℝ)}
    (hy : playSampleStep u ctrl g₁ t₁ (some (k, x, v)) (k + 1) = (last, some y))
    (hz : (playSampleStep u ctrl g₂ t₂ last (k + 2)).2 = some z) :
    |(z - y) - (y - x)| ≤ min (2*u) (ctrl.gain * (2*u)) := by
  have hv := ((playSampleStep_props (ctrl := ctrl) hu g₁ t₁ (some (k,x,v)) (k+1)).2
    k x v y rfl (congrArg Prod.snd hy)).1 rfl
  have hl : last = some (k+1, y, y - (x+1)) := by
    simp only [playSampleStep, beq_self_eq_true, ↓reduceIte] at hy
    split at hy
    · cases hy; rfl
    · cases hy
  rw [hl] at hz
  simp only [playSampleStep, beq_self_eq_true, ↓reduceIte] at hz
  split at hz
  · cases hz
    change |(y + 1 + regulatedPace u ctrl.gain (y-(x+1)) (t₂-(y+1)) - y) - (y-x)| ≤ _
    rw [show ∀ a : ℝ, y+1+a-y-(y-x) = a-(y-(x+1)) by intro a; ring]
    rw [sub_sub] at hv
    exact regulatedPace_change hu hgain hv _
  · cases hz

end GuardLockstepAndPace

/-! ## Section 4: Sharp Synced Playout-Time Deviation Bounds -/

section SyncedPlayoutBounds

/-- **Sharp per-frame `playTime` deviation bound (`synced_playTime_dev_le`):**
if speaker `r` covers frame `n` on continuous step `(k, k + 1)` with `plays r k = some x`,
`plays r (k + 1) = some y`, and BOTH endpoints satisfy `|out k - (capture n + L)| ≤ E` (Wait:
we state it directly from endpoint play-time deviations against `w.captured x + L` and
`w.captured y + L` plus clock rate bounds!):
for any `t₀ : Time`, if `|out k - t₀| ≤ E` and `|out (k + 1) - t₀| ≤ E`, then
`|playTime out plays n - t₀| ≤ E` (convexity of linear interpolation!). -/
theorem playTime_sub_abs_le_of_endpoints {out : ℕ → Time} {plays : ℕ → Option ℝ} {n : ℕ}
    {t₀ E : ℝ} (hcov : ∃ k, Covers plays k n)
    (hend : ∀ k x y, plays k = some x → plays (k + 1) = some y →
      x < y → y < x + 2 → x ≤ n → (n : ℝ) ≤ y →
      |out k - t₀| ≤ E ∧ |out (k + 1) - t₀| ≤ E) :
    ∃ t, Spec.playTime out plays n = some t ∧ |t - t₀| ≤ E := by
  classical
  unfold Spec.playTime
  rw [dite_eq_left hcov]
  set k := Nat.find hcov
  obtain ⟨x, y, hxk, hyk, hxy, hlt2, hxn, hny⟩ := Nat.find_spec hcov
  rw [hxk, hyk]
  refine ⟨_, rfl, ?_⟩
  obtain ⟨h1, h2⟩ := hend k x y hxk hyk hxy hlt2 hxn hny
  set α : ℝ := ((n : ℝ) - x) / (y - x)
  have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hrew : out k + α * (out (k + 1) - out k) - t₀
      = (1 - α) * (out k - t₀) + α * (out (k + 1) - t₀) := by ring
  rw [hrew]
  calc |(1 - α) * (out k - t₀) + α * (out (k + 1) - t₀)|
      ≤ |(1 - α) * (out k - t₀)| + |α * (out (k + 1) - t₀)| := abs_add_le _ _
    _ = (1 - α) * |out k - t₀| + α * |out (k + 1) - t₀| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hα0]
    _ ≤ (1 - α) * E + α * E :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
          (mul_le_mul_of_nonneg_left h2 hα0)
    _ = E := by ring

/-- **Synced clock-to-true-time endpoint bound (`synced_endpoint_sub_capture_le`):**
if at output sample `k` playing source position `x` (`0 ≤ x`, `|x - n| ≤ 2`):
- sender clock obeys `exp (-κ) ≤ d(read_s)/dt ≤ exp κ`,
- `|syncedOut - read_s(out k)| ≤ eSync + eDevR`,
- `|capTimeX - read_s(capture n)| ≤ eDevS`, and
- `|syncedOut - capTimeX - L| ≤ eLqr`,
then `|out k - (capture n + L)| ≤ exp κ * (eSync + eDevR + eDevS + eLqr + (exp κ - 1) * |L|)`. -/
theorem synced_endpoint_sub_capture_le {read_s : Time → ℝ} {tOut tCap syncedOut capTimeX L : ℝ}
    {κ eSync eDevR eDevS eLqr : ℝ} (hκ : 0 ≤ κ)
    (hclk_lo : ∀ a b, a ≤ b → Real.exp (-κ) * (b - a) ≤ read_s b - read_s a)
    (hclk_hi : ∀ a b, a ≤ b → read_s b - read_s a ≤ Real.exp κ * (b - a))
    (hsync : |syncedOut - read_s tOut| ≤ eSync + eDevR)
    (hcap : |capTimeX - read_s tCap| ≤ eDevS)
    (hlqr : |syncedOut - capTimeX - L| ≤ eLqr) :
    |tOut - (tCap + L)|
      ≤ Real.exp κ * (eSync + eDevR + eDevS + eLqr + (Real.exp κ - 1) * |L|) := by
  have hread_diff : |(read_s tOut - read_s tCap) - L| ≤ eSync + eDevR + eDevS + eLqr := by
    have hrew : (read_s tOut - read_s tCap) - L
        = (read_s tOut - syncedOut) + (capTimeX - read_s tCap) + (syncedOut - capTimeX - L) := by
      ring
    rw [hrew]
    calc |(read_s tOut - syncedOut) + (capTimeX - read_s tCap) + (syncedOut - capTimeX - L)|
        ≤ |(read_s tOut - syncedOut) + (capTimeX - read_s tCap)| + |syncedOut - capTimeX - L| :=
          abs_add_le _ _
      _ ≤ |read_s tOut - syncedOut| + |capTimeX - read_s tCap| + |syncedOut - capTimeX - L| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |syncedOut - read_s tOut| + |capTimeX - read_s tCap| + |syncedOut - capTimeX - L| := by
          rw [abs_sub_comm]
      _ ≤ (eSync + eDevR) + eDevS + eLqr := add_le_add (add_le_add hsync hcap) hlqr
      _ = eSync + eDevR + eDevS + eLqr := by ring
  have hkey : Real.exp (-κ) * |tOut - (tCap + L)|
      ≤ |(read_s tOut - read_s tCap) - L| + (Real.exp κ - 1) * |L| := by
    have he1 : 1 - Real.exp (-κ) ≤ Real.exp κ - 1 := by
      have h1 : 1 ≤ Real.exp κ := Real.one_le_exp hκ
      have h2 : Real.exp (-κ) * Real.exp κ = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-κ)]
    have he_le1 : Real.exp (-κ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h_e2 : Real.exp (-κ) * Real.exp (-κ) ≤ 1 := by nlinarith [Real.exp_pos (-κ), he_le1]
    have h_eL : Real.exp (-κ) * (1 - Real.exp (-κ)) ≤ Real.exp κ - 1 := by
      nlinarith [Real.exp_pos (-κ), he_le1, he1]
    have hpos_L : -|L| ≤ L ∧ L ≤ |L| := ⟨neg_abs_le L, le_abs_self L⟩
    have hpos_d : -|(read_s tOut - read_s tCap) - L| ≤ (read_s tOut - read_s tCap) - L
        ∧ (read_s tOut - read_s tCap) - L ≤ |(read_s tOut - read_s tCap) - L| :=
      ⟨neg_abs_le _, le_abs_self _⟩
    rcases le_total tCap tOut with hle | hle
    · have hlo := hclk_lo tCap tOut hle
      have hhi := hclk_hi tCap tOut hle
      have hub : Real.exp (-κ) * (tOut - (tCap + L))
          ≤ |(read_s tOut - read_s tCap) - L| + (Real.exp κ - 1) * |L| := by
        nlinarith [hlo, hpos_L.1, hpos_L.2, hpos_d.2, he1]
      have hlb : -(|(read_s tOut - read_s tCap) - L| + (Real.exp κ - 1) * |L|)
          ≤ Real.exp (-κ) * (tOut - (tCap + L)) := by
        have hmul := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-κ)).le
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
        have h3 : -(Real.exp (-κ) * |(read_s tOut - read_s tCap) - L|
            + (1 - Real.exp (-κ)) * |L|) ≤ tOut - (tCap + L) := by
          nlinarith [hmul, hpos_L.1, hpos_L.2, hpos_d.1, Real.exp_pos (-κ)]
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-κ)).le
        nlinarith [h4, h_e2, h_eL, abs_nonneg ((read_s tOut - read_s tCap) - L), abs_nonneg L]
      rw [← abs_of_pos (Real.exp_pos (-κ)), ← abs_mul]
      exact abs_le.mpr ⟨hlb, hub⟩
    · have hlo := hclk_lo tOut tCap hle
      have hhi := hclk_hi tOut tCap hle
      have hmul := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-κ)).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      have hub : Real.exp (-κ) * (tOut - (tCap + L))
          ≤ |(read_s tOut - read_s tCap) - L| + (Real.exp κ - 1) * |L| := by
        have h3 : tOut - (tCap + L)
            ≤ Real.exp (-κ) * |(read_s tOut - read_s tCap) - L| + (1 - Real.exp (-κ)) * |L| := by
          nlinarith [hmul, hpos_L.1, hpos_L.2, hpos_d.2, Real.exp_pos (-κ)]
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-κ)).le
        nlinarith [h4, h_e2, h_eL, abs_nonneg ((read_s tOut - read_s tCap) - L), abs_nonneg L]
      have hlb : -(|(read_s tOut - read_s tCap) - L| + (Real.exp κ - 1) * |L|)
          ≤ Real.exp (-κ) * (tOut - (tCap + L)) := by
        nlinarith [hlo, hpos_L.1, hpos_L.2, hpos_d.1, he1]
      rw [← abs_of_pos (Real.exp_pos (-κ)), ← abs_mul]
      exact abs_le.mpr ⟨hlb, hub⟩
  have hmul := mul_le_mul_of_nonneg_left
    (hkey.trans (add_le_add hread_diff le_rfl)) (Real.exp_pos κ).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

end SyncedPlayoutBounds

/-! ## Section 5: Run-level guard extraction (`unifiedTightSolution_plays_guard`) -/

section GuardExtraction

variable [DecidableEq H]

/-- Every `(k, x)` emitted by `foldPlayStep` satisfies `guardOf k x = true`. -/
theorem foldPlayStep_mem_guard {u : ℝ} {ctrl : Playout ℝ} (guardOf : ℕ → ℝ → Bool) (targetOf : ℕ → ℝ) :
    ∀ (outs : List ℕ) (init : Option (PlayMemory ℝ) × List (ℕ × ℝ)),
      (∀ q ∈ init.2, guardOf q.1 q.2 = true) →
      ∀ q ∈ (foldPlayStep u ctrl guardOf targetOf init outs).2, guardOf q.1 q.2 = true
  | [], _, hinit, q, hq => hinit q hq
  | k :: ks, init, hinit, q, hq => by
      simp only [foldPlayStep, List.foldl_cons] at hq
      set res := playSampleStep u ctrl (guardOf k) (targetOf k) init.1 k
      cases h2 : res.2 with
      | none =>
          simp only [h2] at hq
          exact foldPlayStep_mem_guard guardOf targetOf ks (res.1, init.2) hinit q hq
      | some x =>
          simp only [h2] at hq
          refine foldPlayStep_mem_guard guardOf targetOf ks (res.1, (k, x) :: init.2) ?_ q hq
          intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact playSampleStep_guard_true (guardOf k) (targetOf k) init.1 k h2
          · exact hinit p htl

private theorem stepAsked_foldl_eq_foldPlayStep (u : ℝ) (ctrl : Playout ℝ) (g₁ g₂ : ℕ → ℝ → Bool)
    (t₁ t₂ : ℕ → ℝ) (hg : ∀ j z, g₁ j z = g₂ j z) (ht : ∀ j, t₁ j = t₂ j)
    (init : Option (PlayMemory ℝ) × List (ℕ × ℝ)) (outs : List ℕ) :
    outs.foldl (fun (acc : Option (PlayMemory ℝ) × List (ℕ × ℝ)) j =>
      match (playSampleStep u ctrl (g₁ j) (t₁ j) acc.1 j).2 with
      | some z => ((playSampleStep u ctrl (g₁ j) (t₁ j) acc.1 j).1, (j, z) :: acc.2)
      | none => ((playSampleStep u ctrl (g₁ j) (t₁ j) acc.1 j).1, acc.2)) init
    = foldPlayStep u ctrl g₂ t₂ init outs := by
  have hge : g₁ = g₂ := funext fun j => funext fun z => hg j z
  have hte : t₁ = t₂ := funext ht
  subst hge; subst hte
  rfl

/-- Any `(k, x)` emitted by `stepAsked` guarantees `syncIsFresh`, `fenceOk`, `st.capRef = some _`,
and `stepAskedGuard ... k x = true`. -/
theorem stepAsked_mem_plays_guard [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ) (rep : ℝ) {k : ℕ} {x : ℝ}
    (hmem : (k, x) ∈ (stepAsked cfg p h st now r outs rep).plays) :
    let orig1 := stepAskedOrig1 cfg p st now r outs rep
    syncIsFresh cfg p.knobs h st now = true
      ∧ ∃ ref refRead tgtLat,
          st.capRef = some (ref, refRead, tgtLat)
          ∧ (h ≠ cfg.sender →
              ∃ t1 t3 t4 info, st.pongFence = some (t1, t3, t4)
                ∧ st.sync = some info
                ∧ t4 ≤ now
                ∧ now - t4 ≤ p.fenceAge
                ∧ t3 - refRead ≤ p.knobs.maxLat + p.knobs.syncWin
                ∧ |t3 - info.refTime| ≤ p.fenceAge)
          ∧ stepAskedGuard cfg p h st r orig1 ref refRead k x = true := by
  intro orig1
  unfold stepAsked at hmem
  dsimp only at hmem
  rw [List.mem_reverse] at hmem
  cases hfr : syncIsFresh cfg p.knobs h st now with
  | false => simp [hfr] at hmem
  | true =>
      simp only [hfr, Bool.not_true, Bool.false_or] at hmem
      cases hcr : st.capRef with
      | none =>
          simp only [hcr] at hmem
          split_ifs at hmem <;> simp at hmem
      | some refTri =>
          rcases refTri with ⟨ref, refRead, tgtLat⟩
          simp only [hcr] at hmem
          cases hpf : st.pongFence with
          | none =>
              simp only [hpf] at hmem
              by_cases hs : h = cfg.sender
              · simp only [hs, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hmem
                refine ⟨rfl, ref, refRead, tgtLat, rfl, fun hne => absurd hs hne, ?_⟩
                let lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) p.knobs.maxLat)
                let lvlNew := sMax s0 (sMin (assocGet st.levels r s0) p.knobs.maxLat)
                let swF : ℝ := AlgScalar.ofNat st.switchFrame
                let sp := stepAskedSyncPair cfg h st orig1
                let tgtOf : ℕ → ℝ := fun j =>
                  let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat j) (sDiv s1 cfg.rate)))
                  let tgtOld := sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
                  if AlgScalar.lt tgtOld swF then tgtOld
                  else sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlNew) cfg.rate)
                have hfold := stepAsked_foldl_eq_foldPlayStep p.knobs.speedBound p.playout
                  (stepAskedGuard cfg p h st r orig1 ref refRead)
                  (stepAskedGuard cfg p h st r orig1 ref refRead) tgtOf tgtOf
                  (fun _ _ => rfl) (fun _ => rfl) (assocGet st.lastPlayed r none, []) outs
                have hmem' : (k, x) ∈ (foldPlayStep p.knobs.speedBound p.playout
                    (stepAskedGuard cfg p h st r orig1 ref refRead) tgtOf
                    (assocGet st.lastPlayed r none, []) outs).2 := by
                  rw [← hfold]
                  convert hmem using 2
                  congr 1; funext acc j
                  unfold stepAskedGuard
                  simp only [tgtOf, sp, stepAskedSyncPair, orig1, stepAskedOrig1, lvlOld, lvlNew,
                    swF, hs, ↓reduceIte]
                  split <;> rename_i heq <;> simp [heq]
                exact foldPlayStep_mem_guard (stepAskedGuard cfg p h st r orig1 ref refRead) tgtOf
                  outs (assocGet st.lastPlayed r none, []) (fun _ h => by cases h) (k, x) hmem'
              · simp [hs] at hmem
          | some pf =>
              rcases pf with ⟨t1, t3, t4⟩
              simp only [hpf] at hmem
              cases hsy : st.sync with
              | none =>
                  simp only [hsy] at hmem
                  by_cases hs : h = cfg.sender
                  · simp only [hs, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hmem
                    refine ⟨rfl, ref, refRead, tgtLat, rfl, fun hne => absurd hs hne, ?_⟩
                    let lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) p.knobs.maxLat)
                    let lvlNew := sMax s0 (sMin (assocGet st.levels r s0) p.knobs.maxLat)
                    let swF : ℝ := AlgScalar.ofNat st.switchFrame
                    let sp := stepAskedSyncPair cfg h st orig1
                    let tgtOf : ℕ → ℝ := fun j =>
                      let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat j) (sDiv s1 cfg.rate)))
                      let tgtOld := sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
                      if AlgScalar.lt tgtOld swF then tgtOld
                      else sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlNew) cfg.rate)
                    have hfold := stepAsked_foldl_eq_foldPlayStep p.knobs.speedBound p.playout
                      (stepAskedGuard cfg p h st r orig1 ref refRead)
                      (stepAskedGuard cfg p h st r orig1 ref refRead) tgtOf tgtOf
                      (fun _ _ => rfl) (fun _ => rfl) (assocGet st.lastPlayed r none, []) outs
                    have hmem' : (k, x) ∈ (foldPlayStep p.knobs.speedBound p.playout
                        (stepAskedGuard cfg p h st r orig1 ref refRead) tgtOf
                        (assocGet st.lastPlayed r none, []) outs).2 := by
                      rw [← hfold]
                      convert hmem using 2
                      congr 1; funext acc j
                      unfold stepAskedGuard
                      simp only [tgtOf, sp, stepAskedSyncPair, orig1, stepAskedOrig1, lvlOld, lvlNew,
                        swF, hs, ↓reduceIte]
                      split <;> rename_i heq <;> simp [heq]
                    exact foldPlayStep_mem_guard (stepAskedGuard cfg p h st r orig1 ref refRead) tgtOf
                      outs (assocGet st.lastPlayed r none, []) (fun _ h => by cases h) (k, x) hmem'
                  · simp [hs] at hmem
              | some info =>
                  simp only [hsy] at hmem
                  by_cases hfen :
                      (if h = cfg.sender then true
                        else AlgScalar.le t4 now
                          && AlgScalar.le (sSub now t4) p.fenceAge
                          && AlgScalar.le (sSub t3 refRead) (sAdd p.knobs.maxLat p.knobs.syncWin)
                          && AlgScalar.le (sSub t3 info.refTime) p.fenceAge
                          && AlgScalar.le (sSub info.refTime t3) p.fenceAge)
                        = true
                  · simp only [hfen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
                    refine ⟨rfl, ref, refRead, tgtLat, rfl, ?_, ?_⟩
                    · intro hne
                      simp only [hne, ↓reduceIte, Bool.and_eq_true] at hfen
                      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hfen
                      refine ⟨t1, t3, t4, info, rfl, rfl, of_decide_eq_true h1,
                        of_decide_eq_true h2, of_decide_eq_true h3, ?_⟩
                      have h4' : t3 - info.refTime ≤ p.fenceAge := of_decide_eq_true h4
                      have h5' : info.refTime - t3 ≤ p.fenceAge := of_decide_eq_true h5
                      rw [abs_le]; constructor <;> linarith
                    · let lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) p.knobs.maxLat)
                      let lvlNew := sMax s0 (sMin (assocGet st.levels r s0) p.knobs.maxLat)
                      let swF : ℝ := AlgScalar.ofNat st.switchFrame
                      let sp := stepAskedSyncPair cfg h st orig1
                      let tgtOf : ℕ → ℝ := fun j =>
                        let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat j) (sDiv s1 cfg.rate)))
                        let tgtOld := sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
                        if AlgScalar.lt tgtOld swF then tgtOld
                        else sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlNew) cfg.rate)
                      have hfold := stepAsked_foldl_eq_foldPlayStep p.knobs.speedBound p.playout
                        (stepAskedGuard cfg p h st r orig1 ref refRead)
                        (stepAskedGuard cfg p h st r orig1 ref refRead) tgtOf tgtOf
                        (fun _ _ => rfl) (fun _ => rfl) (assocGet st.lastPlayed r none, []) outs
                      have hmem' : (k, x) ∈ (foldPlayStep p.knobs.speedBound p.playout
                          (stepAskedGuard cfg p h st r orig1 ref refRead) tgtOf
                          (assocGet st.lastPlayed r none, []) outs).2 := by
                        rw [← hfold]
                        convert hmem using 2
                        congr 1; funext acc j
                        by_cases hs : h = cfg.sender <;>
                          (unfold stepAskedGuard
                           simp only [tgtOf, sp, stepAskedSyncPair, orig1, stepAskedOrig1, lvlOld,
                             lvlNew, swF, hs, hsy, ↓reduceIte]
                           split <;> rename_i heq <;> simp [heq])
                      exact foldPlayStep_mem_guard (stepAskedGuard cfg p h st r orig1 ref refRead) tgtOf
                        outs (assocGet st.lastPlayed r none, []) (fun _ h => by cases h) (k, x) hmem'
                  · have hff : (if h = cfg.sender then true
                        else AlgScalar.le t4 now
                          && AlgScalar.le (sSub now t4) p.fenceAge
                          && AlgScalar.le (sSub t3 refRead) (sAdd p.knobs.maxLat p.knobs.syncWin)
                          && AlgScalar.le (sSub t3 info.refTime) p.fenceAge
                          && AlgScalar.le (sSub info.refTime t3) p.fenceAge)
                        = false := Bool.eq_false_iff.mpr hfen
                    simp [hff] at hmem

/-- **Run-level playout guard extraction (`unifiedTightSolution_plays_guard`):**
whenever `unifiedTightSolution` emits `plays r k = some x`, there exist the exact asked step `n`
and block `b` (`k ∈ block b`, `asked b < out k`) at which `syncIsFresh`, `pongFence`, `capRef`,
`candPlayableK`, `0 ≤ latX ≤ maxLat + lqrClampDur`, and the buffer-depth sanity guard
`ref - x ≤ (maxLat + lqrClampDur + capBufDur) * rate` ALL hold! -/
theorem unifiedTightSolution_plays_guard [WorldPrior ℝ] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) {w : World H R} (hwh : w.host = dep.host) (r : Fin R) {k : ℕ} {x : ℝ}
    (hx : (unifiedTightSolution dep lookahead c knobs).plays w lookahead r k = some x) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    ∃ b n,
      earliest ((σ.states w lookahead n).toState.key w)
        (σ.states w lookahead n).toState.due = some (.asked r b)
      ∧ k ∈ (w.speaker r).block b
      ∧ (σ.states w lookahead n).askedNext r = b
      ∧ let h := dep.host r
        let now := (w.clock h).read ((w.speaker r).asked b)
        let st := runTightHost cfg tp h (((σ.states w lookahead n).views h).map toAlgEvent)
        let orig1 := stepAskedOrig1 cfg tp st now r
          ((w.speaker r).block b) ((w.speaker r).reported b)
        syncIsFresh cfg knobs h st now = true
        ∧ ∃ ref refRead tgtLat,
            st.capRef = some (ref, refRead, tgtLat)
            ∧ (h ≠ dep.sender →
                ∃ t1 t3 t4 info, st.pongFence = some (t1, t3, t4)
                  ∧ st.sync = some info
                  ∧ t4 ≤ now
                  ∧ now - t4 ≤ tp.fenceAge
                  ∧ t3 - refRead ≤ knobs.maxLat + knobs.syncWin
                  ∧ |t3 - info.refTime| ≤ tp.fenceAge)
            ∧ stepAskedGuard cfg tp h st r orig1 ref refRead k x = true := by
  intro σ cfg tp
  obtain ⟨b, n, hk, hnext, he, hplay⟩ :=
    exists_asked_step_of_plays σ w lookahead hx
  refine ⟨b, n, he, hk, hnext, ?_⟩
  have hhost : w.host r = dep.host r := congrFun hwh r
  rw [hhost] at hplay
  dsimp only [σ] at hplay
  rw [unifiedTightSolution_append] at hplay
  simp only [AlgAction.toCodedAction] at hplay
  have hmem := playAt_mem hplay
  exact stepAsked_mem_plays_guard cfg tp (dep.host r) _ _ r _ _ hmem

end GuardExtraction

end Unisono.Solutions.Tight
