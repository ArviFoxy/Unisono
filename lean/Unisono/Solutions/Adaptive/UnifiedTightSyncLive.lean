-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightSyncWin
public import Unisono.Solutions.Adaptive.UnifiedTightMutes
import Unisono.Spec.Topologies

/-!
# Ping-Pong Liveness, Zero-Drop Gate Admission & Overwrite Cancellation (`UnifiedTightSyncLive`)

These deterministic lemmas connect ping-pong liveness to sync coverage and renewal estimates.

1. **Section 1 (`TimerAndDeliveryLiveness`):**
   - `unifiedWorld_clock_timeAt_some`: every `UnifiedWorld` clock reading has a `timeAt` preimage.
   - `exists_step_arrival_of_mem_inFlight` & `exists_step_timer_of_mem_timers`: non-Zeno delivery
     and timer firing guarantees for every pending `InFlight` message and `Timer`.
   - `TightTimerAliveInv` & `tTimerAliveInv_run`: once any host observes its first event, it
     permanently maintains a pending timer within `≤ tp.tick` of the previous event's clock reading.
   - `exists_sender_timer_in_Ioc` & `exists_next_host_timer_after_step`: deterministic timer
     scheduling bounds (including no intervening timers on the remote host).
2. **Section 2 (`PingPongGateAndOverwrite`):**
   - `PingPongLogInv` & `pingPongLogInv_run`: every `.ping`/`.pong` log entry comes from a prior
     timer event with `fCost = 0` and pairwise reading separation `≥ tp.tick`.
   - `gateOutbound_admits_ping_and_pong`: when `2 < tp.pingMsgs`, `gateOutbound` deterministically
     admits every timer `.ping` and `.pong` (zero rate-gate drops).
   - `firstSendOffset` & `ping_pong_roundTrip_validPongAt`: exact causally predictable packet
     offsets and zero-penalty ping overwrite cancellation (`rh a₂* - rs s₁* ≤ rh a₂_arr - rs s₁`)
     producing `ValidPongAt` whenever the ping and pong are delivered within the physical bounds.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (codedSendOf isTimerEvent)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Spec.Streaming
open Unisono.Spec.Processes

variable {H : Type} {R : ℕ}

set_option linter.concreteInstances false

/-! ## Section 1: Timer & In-Flight Delivery Liveness -/

section TimerAndDeliveryLiveness

variable [DecidableEq H]

/-- Every real reading `x` of any `UnifiedWorld` host clock has an exact `timeAt` preimage. -/
theorem unifiedWorld_clock_timeAt_some [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R) (h : H)
    (x : ℝ) :
    ∃ u : Time, ((unifiedWorld dep p).clock h).timeAt x = some u
      ∧ ((unifiedWorld dep p).clock h).read u = x := by
  let rd := ((unifiedWorld dep p).clock h).read
  let B : ℝ := |x - rd 0| * Real.exp maxClockLogRate + 1
  have hB : 0 ≤ B := by positivity
  have hexp_mul : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul : Real.exp (-maxClockLogRate) * B = |x - rd 0| + Real.exp (-maxClockLogRate) := by
    dsimp only [B]
    calc Real.exp (-maxClockLogRate) * (|x - rd 0| * Real.exp maxClockLogRate + 1)
        = |x - rd 0| * (Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate)
          + Real.exp (-maxClockLogRate) := by ring
      _ = |x - rd 0| + Real.exp (-maxClockLogRate) := by rw [hexp_mul, mul_one]
  have hexp : 0 < Real.exp (-maxClockLogRate) := Real.exp_pos _
  have hlo : rd (-B) ≤ x := by
    have hbl := (unifiedWorld_clock_sub_bounds dep p h (by linarith : -B ≤ 0)).1
    have habs : rd 0 - x ≤ |x - rd 0| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hhi : x ≤ rd B := by
    have hbl := (unifiedWorld_clock_sub_bounds dep p h hB).1
    have habs : x - rd 0 ≤ |x - rd 0| := le_abs_self _
    linarith
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (by linarith : -B ≤ B)
    ((unifiedWorld dep p).clock h).continuous.continuousOn ⟨hlo, hhi⟩
  refine ⟨u, ?_, hu⟩
  classical
  unfold Clock.timeAt
  have hex : ∃ v, ((unifiedWorld dep p).clock h).read v = x := ⟨u, hu⟩
  rw [dite_eq_left hex, Option.some.injEq]
  exact ((unifiedWorld dep p).clock h).strictMono.injective ((Classical.choose_spec hex).trans hu.symm)

/-- Helper: `sendAll` only appends to `inFlight` and leaves `timers` unchanged. -/
private theorem mem_sendAll_inFlight_of_mem {Msg : Type} (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg)
    {m : InFlight H (Msg × CodedSend)} (hm : m ∈ st.inFlight) :
    m ∈ (st.sendAll w h t held sends).inFlight := by
  induction sends generalizing st with
  | nil => exact hm
  | cons s ss ih =>
      apply ih
      unfold CodedState.send; dsimp only
      cases w.network.deliver h s.1 t (st.sentCount h s.1) with
      | none => exact hm
      | some _ => exact List.mem_append_left _ hm

/-- Helper: `handle` preserves every existing `inFlight` message and every existing `timer`. -/
private theorem mem_handle_inFlight_of_mem {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend))
    (st : CodedState H R Msg) {m : InFlight H (Msg × CodedSend)} (hm : m ∈ st.inFlight) :
    m ∈ (st.handle σ w la h t obs).inFlight :=
  mem_sendAll_inFlight_of_mem w h t _ _ (st.observe w h t obs) hm

private theorem mem_handle_timers_of_mem {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend))
    (st : CodedState H R Msg) {tm : Timer H} (htm : tm ∈ st.timers) :
    tm ∈ (st.handle σ w la h t obs).timers := by
  unfold CodedState.handle; dsimp only
  rw [sendAll_timers_eq]
  exact List.mem_append_left _ htm

/-- Helper: if `m ∈ (σ.states w la k).inFlight` and `m ∉ (σ.states w la (k + 1)).inFlight`,
then step `k` delivered `m` via `.arrival idx`. -/
private theorem step_arrival_of_inFlight_drop {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) (k : ℕ) {m : InFlight H (Msg × CodedSend)}
    (hm : m ∈ (σ.states w la k).inFlight) (hnot : m ∉ (σ.states w la (k + 1)).inFlight) :
    ∃ idx, earliest ((σ.states w la k).toState.key w) (σ.states w la k).toState.due
        = some (.arrival idx)
      ∧ (σ.states w la k).inFlight[idx]? = some m := by
  set st := σ.states w la k
  have hstep : σ.states w la (k + 1) = st.step σ w la := rfl
  rw [hstep] at hnot
  unfold CodedState.step at hnot
  cases he : earliest (st.toState.key w) st.toState.due with
  | none => rw [he] at hnot; exact absurd hm hnot
  | some e =>
      rw [he] at hnot; dsimp only at hnot
      cases e with
      | handed b => exact absurd (mem_handle_inFlight_of_mem σ w la _ _ _ st hm) hnot
      | asked r b => exact absurd (mem_handle_inFlight_of_mem σ w la _ _ _ st hm) hnot
      | timer idx =>
          dsimp only at hnot
          cases hget : st.timers[idx]? with
          | none => rw [hget] at hnot; exact absurd hm hnot
          | some tm =>
              rw [hget] at hnot; dsimp only at hnot
              exact absurd (mem_handle_inFlight_of_mem σ w la _ _ _
                { st with timers := st.timers.eraseIdx idx } hm) hnot
      | arrival idx =>
          dsimp only at hnot
          cases hget : st.inFlight[idx]? with
          | none => rw [hget] at hnot; exact absurd hm hnot
          | some m0 =>
              rw [hget] at hnot; dsimp only at hnot
              by_cases hmeq : m = m0
              · subst hmeq; exact ⟨idx, rfl, hget⟩
              · exfalso; apply hnot
                refine mem_handle_inFlight_of_mem σ w la _ _ _ _ ?_
                change m ∈ st.inFlight at hm
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
                have hidx_lt : idx < st.inFlight.length := by
                  by_contra hge; rw [List.getElem?_eq_none (not_lt.mp hge)] at hget; cases hget
                have hjne : j ≠ idx := fun hEq => by
                  subst hEq; rw [List.getElem?_eq_getElem hj] at hget
                  injection hget with h1; exact hmeq h1
                rcases lt_or_gt_of_ne hjne with hlt | hgt
                · have hlen : j < (st.inFlight.eraseIdx idx).length := by
                    rw [List.length_eraseIdx_of_lt hidx_lt]; omega
                  have hge' := List.getElem_eraseIdx_of_lt hlen hlt
                  rw [← hge']; exact List.getElem_mem hlen
                · have hlen : j - 1 < (st.inFlight.eraseIdx idx).length := by
                    rw [List.length_eraseIdx_of_lt hidx_lt]; omega
                  have hmem_e := List.getElem_mem hlen
                  rw [List.getElem_eraseIdx_of_ge hlen (by omega)] at hmem_e
                  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hmem_e

/-- Helper: if `tm ∈ (σ.states w la k).timers` and `tm ∉ (σ.states w la (k + 1)).timers`,
then step `k` fired `tm` via `.timer idx`. -/
private theorem step_timer_of_timers_drop {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) (k : ℕ) {tm : Timer H}
    (htm : tm ∈ (σ.states w la k).timers) (hnot : tm ∉ (σ.states w la (k + 1)).timers) :
    ∃ idx, earliest ((σ.states w la k).toState.key w) (σ.states w la k).toState.due
        = some (.timer idx)
      ∧ (σ.states w la k).timers[idx]? = some tm := by
  set st := σ.states w la k
  have hstep : σ.states w la (k + 1) = st.step σ w la := rfl
  rw [hstep] at hnot
  unfold CodedState.step at hnot
  cases he : earliest (st.toState.key w) st.toState.due with
  | none => rw [he] at hnot; exact absurd htm hnot
  | some e =>
      rw [he] at hnot; dsimp only at hnot
      cases e with
      | handed b => exact absurd (mem_handle_timers_of_mem σ w la _ _ _ st htm) hnot
      | asked r b => exact absurd (mem_handle_timers_of_mem σ w la _ _ _ st htm) hnot
      | arrival idx =>
          dsimp only at hnot
          cases hget : st.inFlight[idx]? with
          | none => rw [hget] at hnot; exact absurd htm hnot
          | some m0 =>
              rw [hget] at hnot; dsimp only at hnot
              exact absurd (mem_handle_timers_of_mem σ w la _ _ _
                { st with inFlight := st.inFlight.eraseIdx idx } htm) hnot
      | timer idx =>
          dsimp only at hnot
          cases hget : st.timers[idx]? with
          | none => rw [hget] at hnot; exact absurd htm hnot
          | some tm0 =>
              rw [hget] at hnot; dsimp only at hnot
              by_cases hteq : tm = tm0
              · subst hteq; exact ⟨idx, rfl, hget⟩
              · exfalso; apply hnot
                refine mem_handle_timers_of_mem σ w la _ _ _ _ ?_
                change tm ∈ st.timers at htm
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htm
                have hidx_lt : idx < st.timers.length := by
                  by_contra hge; rw [List.getElem?_eq_none (not_lt.mp hge)] at hget; cases hget
                have hjne : j ≠ idx := fun hEq => by
                  subst hEq; rw [List.getElem?_eq_getElem hj] at hget
                  injection hget with h1; exact hteq h1
                rcases lt_or_gt_of_ne hjne with hlt | hgt
                · have hlen : j < (st.timers.eraseIdx idx).length := by
                    rw [List.length_eraseIdx_of_lt hidx_lt]; omega
                  have hge' := List.getElem_eraseIdx_of_lt hlen hlt
                  rw [← hge']; exact List.getElem_mem hlen
                · have hlen : j - 1 < (st.timers.eraseIdx idx).length := by
                    rw [List.length_eraseIdx_of_lt hidx_lt]; omega
                  have hmem_e := List.getElem_mem hlen
                  rw [List.getElem_eraseIdx_of_ge hlen (by omega)] at hmem_e
                  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hmem_e

/-- **In-flight delivery liveness (`exists_step_arrival_of_mem_inFlight`):** every message in
`inFlight` at step `n` stays pending until delivery at a step `k ≥ n`. -/
theorem exists_step_arrival_of_mem_inFlight [pop : WorldPrior ℝ] [TimingSupport pop] [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod)
    (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) {m : InFlight H (AlgMsg H R ℝ × CodedSend)}
    (hm : m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight) :
    ∃ k, n ≤ k ∧ (∀ j, n ≤ j → j ≤ k →
      m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la j).inFlight) ∧
      ∃ idx, earliest
          (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la k).toState.key
            (unifiedWorld dep p))
          ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la k).toState.due
        = some (.arrival idx)
      ∧ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la k).inFlight[idx]?
        = some m := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  obtain ⟨N, hN⟩ := unifiedTightSolution_nonZeno dep lookahead c hupd p la m.arrival
  have hnotN : m ∉ (σ.states w la N).inFlight := by
    intro hmem
    have hdue := σ.eventTime_dueFrom w la N
    have hle : σ.eventTime w la N ≤ m.arrival := hdue.2.2.1 m hmem
    linarith
  have hex : ∃ d : ℕ, m ∉ (σ.states w la (n + d)).inFlight := by
    by_cases hle : n ≤ N
    · exact ⟨N - n, by rwa [Nat.add_sub_of_le hle]⟩
    · refine ⟨0, ?_⟩
      intro hmem
      have hmono := CodedSolution.eventTime_mono σ w la (le_of_not_ge hle)
      have hle' := (σ.eventTime_dueFrom w la n).2.2.1 m hmem
      linarith
  classical
  let d := Nat.find hex
  have hd_spec : m ∉ (σ.states w la (n + d)).inFlight := Nat.find_spec hex
  have hd_pos : 0 < d := by
    by_contra h0; have hd0 : d = 0 := by omega
    rw [hd0, Nat.add_zero] at hd_spec; exact hd_spec hm
  have hprev : m ∈ (σ.states w la (n + (d - 1))).inFlight :=
    Classical.not_not.mp (Nat.find_min hex (by omega))
  have hsucc : n + (d - 1) + 1 = n + d := by omega
  rw [← hsucc] at hd_spec
  obtain ⟨idx, he, hget⟩ := step_arrival_of_inFlight_drop σ w la (n + (d - 1)) hprev hd_spec
  refine ⟨n + (d - 1), Nat.le_add_right _ _, ?_, idx, he, hget⟩
  intro j hlo hhi
  have hmem := Classical.not_not.mp (Nat.find_min hex (show j - n < d by omega))
  rwa [Nat.add_sub_of_le hlo] at hmem

/-- **Timer firing liveness (`exists_step_timer_of_mem_timers`):** every pending timer `tm` at step
`n` fires at some FIRST step `k ≥ n` (staying in `timers` at all intermediate steps `n ≤ j ≤ k`). -/
theorem exists_step_timer_of_mem_timers [pop : WorldPrior ℝ] [TimingSupport pop] [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod)
    (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) {tm : Timer H}
    (htm : tm ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).timers) :
    ∃ k, n ≤ k ∧ (∀ j, n ≤ j → j ≤ k → tm ∈ ((unifiedTightSolution dep lookahead c knobs).states
          (unifiedWorld dep p) la j).timers)
      ∧ ∃ idx,
        earliest
            (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la k).toState.key
              (unifiedWorld dep p))
            ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la k).toState.due
          = some (.timer idx)
        ∧ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la k).timers[idx]?
          = some tm := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  obtain ⟨N, hN⟩ := unifiedTightSolution_nonZeno dep lookahead c hupd p la tm.time
  have hnotN : tm ∉ (σ.states w la N).timers := by
    intro hmem
    have hle : σ.eventTime w la N ≤ tm.time := (σ.eventTime_dueFrom w la N).2.2.2 tm hmem
    linarith
  have hex : ∃ d : ℕ, tm ∉ (σ.states w la (n + d)).timers := by
    by_cases hle : n ≤ N
    · exact ⟨N - n, by rwa [Nat.add_sub_of_le hle]⟩
    · refine ⟨0, ?_⟩
      intro hmem
      have hmono := CodedSolution.eventTime_mono σ w la (le_of_not_ge hle)
      have hle' := (σ.eventTime_dueFrom w la n).2.2.2 tm hmem
      linarith
  classical
  let d := Nat.find hex
  have hd_spec : tm ∉ (σ.states w la (n + d)).timers := Nat.find_spec hex
  have hd_pos : 0 < d := by
    by_contra h0; have hd0 : d = 0 := by omega
    rw [hd0, Nat.add_zero] at hd_spec; exact hd_spec htm
  have hstay : ∀ j, n ≤ j → j ≤ n + (d - 1) → tm ∈ (σ.states w la j).timers := by
    intro j hnj hjk
    have hlt : j - n < d := by omega
    have h1 := Classical.not_not.mp (Nat.find_min hex hlt)
    rwa [Nat.add_sub_of_le hnj] at h1
  have hprev : tm ∈ (σ.states w la (n + (d - 1))).timers := hstay _ (Nat.le_add_right _ _) le_rfl
  have hsucc : n + (d - 1) + 1 = n + d := by omega
  rw [← hsucc] at hd_spec
  obtain ⟨idx, he, hget⟩ := step_timer_of_timers_drop σ w la (n + (d - 1)) hprev hd_spec
  exact ⟨n + (d - 1), Nat.le_add_right _ _, hstay, idx, he, hget⟩

/-- A timer actually processed by the coded event loop by a physical deadline. -/
def TimerFiredBy (σ : CodedSolution H R (AlgMsg H R ℝ)) (w : World H R) (la : ℕ+)
    (h : H) (t : Time) : Prop :=
  ∃ k idx tm,
    earliest ((σ.states w la k).toState.key w) (σ.states w la k).toState.due = some (.timer idx)
    ∧ (σ.states w la k).timers[idx]? = some tm ∧ tm.host = h ∧ tm.time ≤ t

/-- Active-timer liveness invariant (`TightTimerAliveInv`): once host `h` has observed at least
one event (`views h ≠ []`), it always holds a pending timer `tm` whose clock reading is within
`+ tp.tick` of the previous step's event time. The shorter first delay applies until
a timer on this host has actually fired. -/
def TightTimerAliveInv [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop :=
  let σ := unifiedTightSolution dep lookahead c knobs
  let w := unifiedWorld dep p
  let tp := tightParamsOfDeployment dep lookahead c knobs
  ∀ h : H, (σ.states w la n).views h ≠ [] →
    0 < n ∧ ∃ tm ∈ (σ.states w la n).timers, tm.host = h ∧
      ∃ t_sched : Time,
        ((w.clock h).read tm.time ≤ (w.clock h).read t_sched + tp.tick ∧
          ((w.clock h).read tm.time = (w.clock h).read t_sched +
            initialTick (AlgConfig.ofDeployment dep) tp ∨ TimerFiredBy σ w la h t_sched))
        ∧ t_sched ≤ σ.eventTime w la (n - 1)

/-- Helper: `stepHanded`/`stepAsked`/`stepReceived`/`stepTimer` all leave `.state.ticking` and
`.state.log` unchanged. -/
private theorem stepOutcome_ticking_and_log [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (e : AlgEvent H R ℝ) :
    let o : AlgOutcome H R ℝ := match e.obs with
      | .handed frames rep => stepHanded cfg tp h st e.reading frames rep
      | .asked r outs rep => stepAsked cfg tp h st e.reading r outs rep
      | .received orig cont br stp => stepReceived cfg tp h st e.reading orig cont br stp
      | .timer => stepTimer cfg tp h st e.reading
    o.state.ticking = st.ticking ∧ o.state.log = st.log := by
  cases e.obs with
  | handed _ _ => exact ⟨rfl, rfl⟩
  | asked _ _ _ => exact ⟨rfl, rfl⟩
  | timer => unfold stepTimer; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  | received orig cont br stp =>
      unfold stepReceived
      cases cont with
      | ping _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
      | sync _ =>
          dsimp only; by_cases hhs : h = cfg.sender
          · rw [ite_eq_left hhs]; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hhs]; unfold applySync; exact ⟨rfl, rfl⟩
      | pong _ _ _ =>
          dsimp only; by_cases hhs : h = cfg.sender
          · rw [ite_eq_left hhs]
            cases (updatePeerSync tp.knobs tp.syncSlopeCap e.reading _ _ _ stp _).2 <;> exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hhs]; split_ifs <;> exact ⟨rfl, rfl⟩
      | audio _ _ _ _ _ _ =>
          dsimp only; by_cases hskip : (decide (h = cfg.sender) || decide (orig ≠ cfg.sender)) = true
          · rw [ite_eq_left hskip]; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hskip]; unfold receiveAudio applySync; exact ⟨rfl, rfl⟩
      | feedback _ _ _ =>
          dsimp only; by_cases hhs : h = cfg.sender
          · rw [ite_eq_left hhs]; unfold receiveFeedback; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hhs]; exact ⟨rfl, rfl⟩

/-- Helper: `handle` preserves `TightTimerAliveInv` across a single event at `t_ev = eventTime n`. -/
private theorem tTimerAliveInv_handle [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod) (p : UnifiedSpace H R) (la : ℕ+)
    (n : ℕ) (h_ev : H) (t_ev : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
    (st0 : CodedState H R (AlgMsg H R ℝ))
    (hev : (unifiedTightSolution dep lookahead c knobs).eventTime (unifiedWorld dep p) la n = t_ev)
    (hviews0 : st0.views = ((unifiedTightSolution dep lookahead c knobs).states
        (unifiedWorld dep p) la n).views)
    (htimers0 : ∀ h' ≠ h_ev, ∀ tm ∈ ((unifiedTightSolution dep lookahead c knobs).states
        (unifiedWorld dep p) la n).timers, tm.host = h' → tm ∈ st0.timers)
    (htimers_self : isTimerEvent ⟨((unifiedWorld dep p).clock h_ev).read t_ev, obs⟩ = false →
      ∀ tm ∈ ((unifiedTightSolution dep lookahead c knobs).states
        (unifiedWorld dep p) la n).timers, tm.host = h_ev → tm ∈ st0.timers)
    (hfire : isTimerEvent ⟨((unifiedWorld dep p).clock h_ev).read t_ev, obs⟩ = true →
      TimerFiredBy (unifiedTightSolution dep lookahead c knobs) (unifiedWorld dep p) la h_ev t_ev)
    (ih : TightTimerAliveInv dep lookahead c knobs p la n) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let st1 := st0.handle σ w la h_ev t_ev obs
    ∀ h : H, st1.views h ≠ [] →
      ∃ tm ∈ st1.timers, tm.host = h ∧
        ∃ t_sched : Time,
          ((w.clock h).read tm.time ≤ (w.clock h).read t_sched + tp.tick ∧
          ((w.clock h).read tm.time = (w.clock h).read t_sched +
            initialTick (AlgConfig.ofDeployment dep) tp ∨ TimerFiredBy σ w la h t_sched))
          ∧ t_sched ≤ σ.eventTime w la n := by
  intro σ w tp st1 h hne
  have htick : 0 < tp.tick := tightParams_tick_pos dep lookahead c hupd
  have hmono_prev : ∀ (hn0 : 0 < n), σ.eventTime w la (n - 1) ≤ σ.eventTime w la n := fun _ =>
    CodedSolution.eventTime_mono σ w la (Nat.sub_le n 1)
  by_cases hhe : h = h_ev
  · subst hhe
    set ev : Event H R (AlgMsg H R ℝ × CodedSend) := ⟨(w.clock h).read t_ev, obs⟩
    let first := initialTick (AlgConfig.ofDeployment dep) tp
    let delay := if isTimerEvent ev then tp.tick else first
    obtain ⟨hpos, hle, _⟩ := initialTick_bounds dep lookahead c hupd
    have hd : 0 < delay ∧ delay ≤ tp.tick := by
      unfold delay
      split
      · exact ⟨htick, le_rfl⟩
      · exact ⟨hpos, hle⟩
    have hact_timers : (σ h (st0.views h ++ [ev])).timers
        = if isTimerEvent ev || (st0.views h).isEmpty
          then [(w.clock h).read t_ev + delay]
          else [] := tightTimers_append dep lookahead c knobs h (st0.views h) ev
    by_cases hneed : (isTimerEvent ev || (st0.views h).isEmpty) = true
    · obtain ⟨u, hta, hru⟩ := unifiedWorld_clock_timeAt_some dep p h ((w.clock h).read t_ev + delay)
      refine ⟨⟨u, h⟩, ?_, rfl, t_ev, ⟨hru.le.trans (add_le_add le_rfl hd.2), ?_⟩, hev.ge⟩
      · unfold st1 CodedState.handle; dsimp only
        rw [sendAll_timers_eq]; apply List.mem_append_right
        rw [hact_timers, ite_eq_left hneed, List.filterMap_cons, List.filterMap_nil]
        have hlt : (w.clock h).read t_ev < (w.clock h).read t_ev + delay := lt_add_of_pos_right _ hd.1
        rw [ite_eq_left hlt, hta]; simp
      · by_cases ht : isTimerEvent ev = true
        · exact Or.inr (hfire ht)
        · exact Or.inl (by simpa only [delay, ite_eq_right ht] using hru)
    · have hnf : (isTimerEvent ev || (st0.views h).isEmpty) = false := Bool.eq_false_iff.mpr hneed
      rw [Bool.or_eq_false_iff] at hnf
      have hne_prev : (σ.states w la n).views h ≠ [] := by
        rw [← hviews0]; exact List.isEmpty_eq_false_iff.mp hnf.2
      obtain ⟨hn0, tm, htm_m, htm_h, t_sc, htr, hts⟩ := ih h hne_prev
      refine ⟨tm, ?_, htm_h, t_sc, htr, hts.trans (hmono_prev hn0)⟩
      unfold st1 CodedState.handle; dsimp only
      rw [sendAll_timers_eq]
      exact List.mem_append_left _ (htimers_self hnf.1 tm htm_m htm_h)
  · have hne_prev : (σ.states w la n).views h ≠ [] := by
      have hv : st1.views h = (σ.states w la n).views h := by
        unfold st1 CodedState.handle; dsimp only
        rw [sendAll_views_eq]
        unfold CodedState.observe; dsimp only
        rw [Function.update_of_ne hhe, hviews0]
      rwa [← hv]
    obtain ⟨hn0, tm, htm_m, htm_h, t_sc, htr, hts⟩ := ih h hne_prev
    refine ⟨tm, ?_, htm_h, t_sc, htr, hts.trans (hmono_prev hn0)⟩
    unfold st1 CodedState.handle; dsimp only
    rw [sendAll_timers_eq]
    exact List.mem_append_left _ (htimers0 h hhe tm htm_m htm_h)
where
  sendAll_views_eq {Msg : Type} (w : World H R) (h : H) (t : Time) (held : Finset ℕ)
      (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg) :
      (st.sendAll w h t held sends).views = st.views := by
    induction sends generalizing st with
    | nil => rfl
    | cons _ _ ih => exact ih _

/-- **Inductive timer-alive invariant (`tTimerAliveInv_run`).** -/
theorem tTimerAliveInv_run [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod) (p : UnifiedSpace H R) (la : ℕ+) :
    ∀ n : ℕ, TightTimerAliveInv dep lookahead c knobs p la n := by
  intro n
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  induction n with
  | zero =>
      intro h hne
      simp [CodedSolution.states, CodedState.start, State.start] at hne
  | succ n ih =>
      set st := σ.states w la n
      have hmono : ∀ (hn0 : 0 < n), σ.eventTime w la (n - 1) ≤ σ.eventTime w la n := fun _ =>
        CodedSolution.eventTime_mono σ w la (Nat.sub_le n 1)
      have hsame_case : σ.states w la (n + 1) = st → TightTimerAliveInv dep lookahead c knobs p la (n + 1) := by
        intro hsame h hne
        rw [hsame] at hne ⊢
        obtain ⟨hn0, tm, htm, htmh, ts, htr, hts⟩ := ih h hne
        exact ⟨Nat.succ_pos n, tm, htm, htmh, ts, htr, hts.trans (hmono hn0)⟩
      cases he : earliest (st.toState.key w) st.toState.due with
      | none =>
          exact hsame_case (by change st.step σ w la = _; unfold CodedState.step; rw [he])
      | some e =>
          cases e with
          | handed b =>
              have hnext : σ.states w la (n + 1) =
                  { st.handle σ w la dep.sender (w.source.handed b)
                      (.handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b))
                    with handedNext := b + 1 } := by
                change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
              intro h hne; rw [hnext] at hne ⊢
              exact ⟨Nat.succ_pos n, tTimerAliveInv_handle dep lookahead c hupd p la n dep.sender
                (w.source.handed b) _ st (by unfold CodedSolution.eventTime; rw [he]; rfl)
                rfl (fun _ _ _ hm _ => hm) (fun _ _ hm _ => hm) (by intro ht; cases ht) ih h hne⟩
          | asked r b =>
              have hnext : σ.states w la (n + 1) =
                  { st.handle σ w la (dep.host r) ((w.speaker r).asked b)
                      (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))
                    with askedNext := Function.update st.askedNext r (b + 1) } := by
                change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
              intro h hne; rw [hnext] at hne ⊢
              exact ⟨Nat.succ_pos n, tTimerAliveInv_handle dep lookahead c hupd p la n (dep.host r)
                ((w.speaker r).asked b) _ st (by unfold CodedSolution.eventTime; rw [he]; rfl)
                rfl (fun _ _ _ hm _ => hm) (fun _ _ hm _ => hm) (by intro ht; cases ht) ih h hne⟩
          | arrival idx =>
              cases hget : st.inFlight[idx]? with
              | none =>
                  exact hsame_case (by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget])
              | some m0 =>
                  have hnext : σ.states w la (n + 1) =
                      ({ st with inFlight := st.inFlight.eraseIdx idx }).handle σ w la
                        m0.destination m0.arrival
                        (.received m0.origin m0.contents (st.brought m0)
                          ((w.clock m0.destination).read m0.reached)) := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hget]
                  intro h hne; rw [hnext] at hne ⊢
                  refine ⟨Nat.succ_pos n, tTimerAliveInv_handle dep lookahead c hupd p la n
                    m0.destination m0.arrival _ { st with inFlight := st.inFlight.eraseIdx idx }
                    ?_ rfl (fun _ _ _ hm _ => hm) (fun _ _ hm _ => hm) (by intro ht; cases ht) ih h hne⟩
                  unfold CodedSolution.eventTime; rw [he]
                  change ((unifiedTightSolution dep lookahead c knobs).states
                    (unifiedWorld dep p) la n).inFlight[idx]? = some m0 at hget
                  simp only [State.key, hget, Option.map_some, Option.getD_some]
          | timer idx =>
              cases hget : st.timers[idx]? with
              | none =>
                  exact hsame_case (by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget])
              | some tm0 =>
                  have hnext : σ.states w la (n + 1) =
                      ({ st with timers := st.timers.eraseIdx idx }).handle σ w la
                        tm0.host tm0.time .timer := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hget]
                  intro h hne; rw [hnext] at hne ⊢
                  refine ⟨Nat.succ_pos n, tTimerAliveInv_handle dep lookahead c hupd p la n
                    tm0.host tm0.time .timer { st with timers := st.timers.eraseIdx idx }
                    ?_ rfl (fun h' hne' tm hm htmh => ?_) (fun hfalse => by cases hfalse)
                    (fun _ => ⟨n, idx, tm0, he, hget, rfl, le_rfl⟩) ih h hne⟩
                  · unfold CodedSolution.eventTime; rw [he]
                    change ((unifiedTightSolution dep lookahead c knobs).states
                      (unifiedWorld dep p) la n).timers[idx]? = some tm0 at hget
                    simp only [State.key, hget, Option.map_some, Option.getD_some]
                  · change tm ∈ st.timers at hm
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
                    have hidx_lt : idx < st.timers.length := by
                      by_contra hge; rw [List.getElem?_eq_none (not_lt.mp hge)] at hget; cases hget
                    have hjne : j ≠ idx := fun hEq => by
                      subst hEq; rw [List.getElem?_eq_getElem hj] at hget
                      injection hget with h1; exact hne' (h1 ▸ htmh).symm
                    rcases lt_or_gt_of_ne hjne with hlt | hgt
                    · have hlen : j < (st.timers.eraseIdx idx).length := by
                        rw [List.length_eraseIdx_of_lt hidx_lt]; omega
                      have hge' := List.getElem_eraseIdx_of_lt hlen hlt
                      rw [← hge']; exact List.getElem_mem hlen
                    · have hlen : j - 1 < (st.timers.eraseIdx idx).length := by
                        rw [List.length_eraseIdx_of_lt hidx_lt]; omega
                      have hmem_e := List.getElem_mem hlen
                      rw [List.getElem_eraseIdx_of_ge hlen (by omega)] at hmem_e
                      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hmem_e

private theorem timer_time_le [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R) (h : H)
    {a b d : ℝ} (hab : a ≤ b)
    (hr : ((unifiedWorld dep p).clock h).read b ≤ ((unifiedWorld dep p).clock h).read a + d) :
    b ≤ a + Real.exp maxClockLogRate * d := by
  have hs : Real.exp (-maxClockLogRate) * (b - a) ≤ d := by
    linarith only [(unifiedWorld_clock_sub_bounds dep p h hab).1, hr]
  have hm := mul_le_mul_of_nonneg_left hs (Real.exp_pos maxClockLogRate).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm
  linarith only [hm]

private theorem first_capture_active [pop : WorldPrior ℝ] [TimingSupport pop] [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    ∃ n, σ.eventTime w la n = w.source.handed 0 ∧ (σ.states w la (n + 1)).views dep.sender ≠ [] := by
  intro σ w
  obtain ⟨n, _, he⟩ := unifiedTightSolution_exists_handed_step dep lookahead c hk p la 0
  refine ⟨n, ?_, ?_⟩
  · unfold CodedSolution.eventTime; rw [he]; rfl
  · change ((σ.states w la n).step σ w la).views dep.sender ≠ []
    unfold CodedState.step
    rw [he]
    dsimp only
    rw [Unisono.Solutions.Adaptive.handle_views_eq, show w.sender = dep.sender from rfl,
      Function.update_self]
    exact List.append_ne_nil_of_right_ne_nil _ (by simp)

/-- On every prior path the sender processes a timer no later than one
clock-adjusted nominal sample after first capture. It can fire earlier if
the sender was already active. No statement about delivery is needed. -/
theorem sender_timer_by_first_sample [pop : WorldPrior ℝ] [TimingSupport pop] [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let tp := tightParamsOfDeployment dep lookahead c knobs
    TimerFiredBy σ w la dep.sender
      (w.source.handed 0 + Real.exp maxClockLogRate * min tp.tick (1 / dep.rate)) := by
  intro σ w tp
  let d := initialTick (AlgConfig.ofDeployment dep) tp
  have hd : 0 < d := (initialTick_bounds dep lookahead c hk.syncUpdatePeriod_pos).1
  obtain ⟨n, hn, hne⟩ := first_capture_active dep lookahead c hk p la
  obtain ⟨_, tm, hm, hh, t, ⟨_, hfirst⟩, ht⟩ :=
    tTimerAliveInv_run dep lookahead c hk.syncUpdatePeriod_pos p la (n + 1) dep.sender hne
  change t ≤ σ.eventTime w la n at ht
  have hstart : t ≤ w.source.handed 0 := ht.trans hn.le
  rcases hfirst with hr | ⟨k, i, u, he, hg, hu, hu'⟩
  · obtain ⟨k, _, _, i, he, hg⟩ :=
      exists_step_timer_of_mem_timers dep lookahead c hk.syncUpdatePeriod_pos p la (n + 1) hm
    have hafter : t ≤ tm.time :=
      (w.clock dep.sender).strictMono.le_iff_le.mp ((le_add_of_nonneg_right hd.le).trans hr.ge)
    exact ⟨k, i, tm, he, hg, hh, (timer_time_le dep p dep.sender hafter hr.le).trans
      (add_le_add hstart le_rfl)⟩
  · exact ⟨k, i, u, he, hg, hu, (hu'.trans hstart).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hd.le))⟩

/-- **Sender timer liveness in `(t₀, t₀ + exp κ * tp.tick]` (`exists_sender_timer_in_Ioc`):**
for any true time `t₀ > w.source.handed 0`, `dep.sender` fires a timer at some step `k` with
`t₀ < tm.time ≤ t₀ + exp κ * tp.tick` and `rs tm.time ≤ rs t₀ + tp.tick`. -/
theorem exists_sender_timer_in_Ioc [pop : WorldPrior ℝ] [TimingSupport pop] [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) {t₀ : Time}
    (ht0 : (unifiedWorld dep p).source.handed 0 < t₀) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let tp := tightParamsOfDeployment dep lookahead c knobs
    ∃ k idx tm,
      earliest ((σ.states w la k).toState.key w) (σ.states w la k).toState.due = some (.timer idx)
      ∧ (σ.states w la k).timers[idx]? = some tm
      ∧ tm.host = dep.sender
      ∧ t₀ < tm.time
      ∧ (w.clock dep.sender).read tm.time ≤ (w.clock dep.sender).read t₀ + tp.tick
      ∧ tm.time ≤ t₀ + Real.exp maxClockLogRate * tp.tick := by
  intro σ w tp
  classical
  have hupd := hk.syncUpdatePeriod_pos
  have hex : ∃ n : ℕ, t₀ < σ.eventTime w la n :=
    unifiedTightSolution_nonZeno dep lookahead c hupd p la t₀
  let M := Nat.find hex
  have hM_gt : t₀ < σ.eventTime w la M := Nat.find_spec hex
  have hM_pos : 0 < M := by
    by_contra h0; have hM0 : M = 0 := by omega
    rw [hM0] at hM_gt
    have hle0 : σ.eventTime w la 0 ≤ w.source.handed 0 := (σ.eventTime_dueFrom w la 0).1
    linarith
  have hprev_le : σ.eventTime w la (M - 1) ≤ t₀ :=
    not_lt.mp (Nat.find_min hex (by omega))
  -- `handed 0` already fired before step `M`, so `views dep.sender ≠ []` at step `M`!
  have hviews_ne : (σ.states w la M).views dep.sender ≠ [] := by
    obtain ⟨n_h, hev_nh, hnext_nh⟩ := first_capture_active dep lookahead c hk p la
    have hn_lt : n_h < M := by
      by_contra hge; push Not at hge
      have hmono := CodedSolution.eventTime_mono σ w la hge
      linarith only [hmono, hev_nh, ht0, hM_gt]
    -- Views are append-only across steps, so `views dep.sender ≠ []` at `M ≥ n_h + 1`!
    have hlen_mono : ∀ m, ((σ.states w la m).views dep.sender).length
        ≤ ((σ.states w la (m + 1)).views dep.sender).length := fun m => by
      have h1 : ∀ h' t' obs' (st0 : CodedState H R (AlgMsg H R ℝ)),
          st0.views = (σ.states w la m).views →
          ((σ.states w la m).views dep.sender).length
            ≤ ((st0.handle σ w la h' t' obs').views dep.sender).length := fun h' t' obs' st0 hv => by
        unfold CodedState.handle; dsimp only
        rw [tTimerAliveInv_handle.sendAll_views_eq]; unfold CodedState.observe; dsimp only
        by_cases hEq : dep.sender = h'
        · rw [hEq, Function.update_self, hv]; simp
        · rw [Function.update_of_ne hEq, hv]
      change _ ≤ (((σ.states w la m).step σ w la).views dep.sender).length
      unfold CodedState.step
      cases earliest ((σ.states w la m).toState.key w) (σ.states w la m).toState.due with
      | none => exact le_rfl
      | some e =>
          cases e with
          | handed b => exact h1 _ _ _ _ rfl
          | asked r b => exact h1 _ _ _ _ rfl
          | arrival idx =>
              dsimp only
              cases (σ.states w la m).inFlight[idx]? with
              | none => exact le_rfl
              | some _ => exact h1 _ _ _ _ rfl
          | timer idx =>
              dsimp only
              cases (σ.states w la m).timers[idx]? with
              | none => exact le_rfl
              | some _ => exact h1 _ _ _ _ rfl
    have hmono_all : ∀ a b, a ≤ b →
        ((σ.states w la a).views dep.sender).length ≤ ((σ.states w la b).views dep.sender).length := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hlen_mono _)
    intro hemp
    have h0 := hmono_all (n_h + 1) M hn_lt
    rw [hemp, List.length_nil] at h0
    exact hnext_nh (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0))
  obtain ⟨-, tm, htm_mem, htm_h, t_sc, ⟨htr, _⟩, hts⟩ :=
    tTimerAliveInv_run dep lookahead c hupd p la M dep.sender hviews_ne
  obtain ⟨k, -, -, idx, he, hget⟩ :=
    exists_step_timer_of_mem_timers dep lookahead c hupd p la M htm_mem
  have htm_gt : t₀ < tm.time := lt_of_lt_of_le hM_gt ((σ.eventTime_dueFrom w la M).2.2.2 tm htm_mem)
  have hread_le : (w.clock dep.sender).read tm.time ≤ (w.clock dep.sender).read t₀ + tp.tick := by
    have h1 := (w.clock dep.sender).strictMono.monotone (hts.trans hprev_le)
    linarith
  have htime_le : tm.time ≤ t₀ + Real.exp maxClockLogRate * tp.tick := by
    exact timer_time_le dep p dep.sender htm_gt.le hread_le
  exact ⟨k, idx, tm, he, hget, htm_h, htm_gt, hread_le, htime_le⟩

/-- **Next host timer after step `n` (`exists_next_host_timer_after_step`):** if host `h` has a
nonempty view at step `n + 1`, then its unique pending timer `tm` fires at some step `k ≥ n + 1`
with `eventTime n ≤ tm.time ≤ eventTime n + exp κ * tp.tick`, `read tm.time ≤ read (eventTime n) + tp.tick`,
and NO timer fires on `h` at any intermediate step `j ∈ [n + 1, k)`. -/
theorem exists_next_host_timer_after_step [pop : WorldPrior ℝ] [TimingSupport pop] [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod)
    (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) (h : H)
    (hne : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la (n + 1)).views h ≠ []) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let tp := tightParamsOfDeployment dep lookahead c knobs
    ∃ k idx tm, n + 1 ≤ k
      ∧ earliest ((σ.states w la k).toState.key w) (σ.states w la k).toState.due = some (.timer idx)
      ∧ (σ.states w la k).timers[idx]? = some tm
      ∧ tm.host = h
      ∧ σ.eventTime w la n ≤ tm.time
      ∧ (w.clock h).read tm.time ≤ (w.clock h).read (σ.eventTime w la n) + tp.tick
      ∧ tm.time ≤ σ.eventTime w la n + Real.exp maxClockLogRate * tp.tick
      ∧ ∀ j, n + 1 ≤ j → j < k → ∀ idx' tm',
          earliest ((σ.states w la j).toState.key w) (σ.states w la j).toState.due = some (.timer idx') →
          (σ.states w la j).timers[idx']? = some tm' → tm'.host ≠ h := by
  intro σ w tp
  obtain ⟨-, tm, htm_mem, htm_h, t_sc, ⟨htr, _⟩, hts⟩ :=
    tTimerAliveInv_run dep lookahead c hupd p la (n + 1) h hne
  obtain ⟨k, hnk, hstay, idx, he, hget⟩ :=
    exists_step_timer_of_mem_timers dep lookahead c hupd p la (n + 1) htm_mem
  have hge_ev : σ.eventTime w la n ≤ tm.time := by
    have h1 := (σ.eventTime_dueFrom w la (n + 1)).2.2.2 tm htm_mem
    exact (CodedSolution.eventTime_mono σ w la (Nat.le_succ n)).trans h1
  have hread_le : (w.clock h).read tm.time ≤ (w.clock h).read (σ.eventTime w la n) + tp.tick := by
    have h1 := (w.clock h).strictMono.monotone (by simpa using hts)
    linarith
  have htime_le : tm.time ≤ σ.eventTime w la n + Real.exp maxClockLogRate * tp.tick := by
    exact timer_time_le dep p h hge_ev hread_le
  refine ⟨k, idx, tm, hnk, he, hget, htm_h, hge_ev, hread_le, htime_le, ?_⟩
  intro j hnj hjk idx' tm' he' hget' hh'
  have htm_j : tm ∈ (σ.states w la j).timers := hstay j hnj hjk.le
  have htm_j1 : tm ∈ (σ.states w la (j + 1)).timers := hstay (j + 1) (by omega) hjk
  have hcnt : (σ.states w la j).timers.countP (fun x => decide (x.host = h)) ≤ 1 :=
    (tTimerInv_run dep lookahead c hupd w la h j).2.2.1
  have hcnt_two : ∀ {α : Type} (l : List α) (P : α → Bool) {a b : ℕ}
      (ha : a < l.length) (hb : b < l.length), a ≠ b → P l[a] = true → P l[b] = true →
      2 ≤ l.countP P := by
    intro _ l P
    induction l with
    | nil => intro _ _ ha; simp at ha
    | cons x xs ih =>
        intro a b ha hb hne hpa hpb
        cases a with
        | zero =>
            cases b with
            | zero => exact absurd rfl hne
            | succ b' =>
                simp only [List.getElem_cons_zero] at hpa
                simp only [List.getElem_cons_succ] at hpb
                have hpos : 0 < xs.countP P :=
                  List.countP_pos_iff.mpr ⟨xs[b']'(by simpa using hb), List.getElem_mem _, hpb⟩
                simp only [List.countP_cons, hpa, ↓reduceIte]; omega
        | succ a' =>
            cases b with
            | zero =>
                simp only [List.getElem_cons_succ] at hpa
                simp only [List.getElem_cons_zero] at hpb
                have hpos : 0 < xs.countP P :=
                  List.countP_pos_iff.mpr ⟨xs[a']'(by simpa using ha), List.getElem_mem _, hpa⟩
                simp only [List.countP_cons, hpb, ↓reduceIte]; omega
            | succ b' =>
                have hrec := ih (a := a') (b := b') (by simpa using ha) (by simpa using hb)
                  (by omega) (by simpa using hpa) (by simpa using hpb)
                simp only [List.countP_cons]; split_ifs <;> omega
  have htm_eq : tm = tm' := by
    obtain ⟨a, ha, hta⟩ := List.mem_iff_getElem.mp htm_j
    have hidx_lt : idx' < (σ.states w la j).timers.length := by
      by_contra hge; rw [List.getElem?_eq_none (not_lt.mp hge)] at hget'; cases hget'
    have hb : (σ.states w la j).timers[idx'] = tm' := by
      rw [List.getElem?_eq_getElem hidx_lt] at hget'; injection hget'
    by_contra hne_tm
    have hne_idx : a ≠ idx' := fun hEq => hne_tm (by
      have hget_eq : (σ.states w la j).timers[a] = (σ.states w la j).timers[idx'] := by subst hEq; rfl
      rw [← hta, hget_eq, hb])
    have h2 := hcnt_two (σ.states w la j).timers (fun x => decide (x.host = h)) ha hidx_lt hne_idx
      (by rw [hta]; exact decide_eq_true htm_h) (by rw [hb]; exact decide_eq_true hh')
    omega
  subst htm_eq
  have hstep : σ.states w la (j + 1) =
      ({ σ.states w la j with timers := (σ.states w la j).timers.eraseIdx idx' }).handle σ w la
        tm.host tm.time .timer := by
    change (σ.states w la j).step σ w la = _; unfold CodedState.step; rw [he']; dsimp only; rw [hget']
  rw [hstep] at htm_j1
  unfold CodedState.handle at htm_j1; dsimp only at htm_j1
  rw [sendAll_timers_eq] at htm_j1
  rcases List.mem_append.mp htm_j1 with hold | hnew
  · have h0 : ((σ.states w la j).timers.eraseIdx idx').countP (fun x => decide (x.host = h)) = 0 := by
      have hidx_lt : idx' < (σ.states w la j).timers.length := by
        by_contra hge; rw [List.getElem?_eq_none (not_lt.mp hge)] at hget'; cases hget'
      have hsum : (σ.states w la j).timers.countP (fun x => decide (x.host = h))
          = ((σ.states w la j).timers.eraseIdx idx').countP (fun x => decide (x.host = h)) + 1 := by
        have hsp := List.take_append_drop idx' (σ.states w la j).timers
        have hdrop : (σ.states w la j).timers.drop idx'
            = tm :: (σ.states w la j).timers.drop (idx' + 1) := by
          rw [List.drop_eq_getElem_cons hidx_lt]
          have hbe : (σ.states w la j).timers[idx'] = tm := by
            rw [List.getElem?_eq_getElem hidx_lt] at hget'; injection hget'
          rw [hbe]
        have herase : (σ.states w la j).timers.eraseIdx idx'
            = (σ.states w la j).timers.take idx' ++ (σ.states w la j).timers.drop (idx' + 1) :=
          List.eraseIdx_eq_take_drop_succ _ _
        conv_lhs => rw [← hsp, hdrop]
        simp only [herase, List.countP_append, List.countP_cons, decide_eq_true htm_h, ↓reduceIte]
        omega
      omega
    have hpos : 0 < ((σ.states w la j).timers.eraseIdx idx').countP (fun x => decide (x.host = h)) :=
      List.countP_pos_iff.mpr ⟨tm, hold, decide_eq_true htm_h⟩
    omega
  · rw [List.mem_filterMap] at hnew
    obtain ⟨c0, -, hc0⟩ := hnew
    split_ifs at hc0 with hlt
    cases hta : (w.clock tm.host).timeAt c0 with
    | none => simp [hta] at hc0
    | some u =>
        simp only [hta, Option.map_some, Option.some.injEq] at hc0
        have hu_eq : u = tm.time := congrArg Timer.time hc0
        have hru := Clock.read_timeAt hta
        rw [hu_eq] at hru; linarith

end TimerAndDeliveryLiveness

/-! ## Section 2: Zero-Drop Ping/Pong Gate Admission & Exact Overwrite Cancellation -/

section PingPongGateAndOverwrite

variable [DecidableEq H]

/-- Helper: length of a list of `(ℝ × ℕ)` entries in `(now - W, now - tick]` with pairwise gap
`≥ tick` satisfies `xs.length * tick < W`. -/
private theorem length_mul_tick_lt_of_pairwise_gap {tick W now : ℝ}
    (hW : 0 < W) :
    ∀ (xs : List (ℝ × ℕ)),
      xs.Pairwise (fun a b => a.1 + tick ≤ b.1) →
      (∀ x ∈ xs, now - W < x.1 ∧ x.1 + tick ≤ now) →
      (xs.length : ℝ) * tick < W := by
  intro xs hpw hmem
  cases xs with
  | nil => simpa using hW
  | cons a tl =>
      have hstep : ∀ (a0 : ℝ × ℕ) (ys : List (ℝ × ℕ)),
          (a0 :: ys).Pairwise (fun a b => a.1 + tick ≤ b.1) →
          (∀ y ∈ a0 :: ys, y.1 + tick ≤ now) →
          a0.1 + ((ys.length + 1 : ℕ) : ℝ) * tick ≤ now := by
        intro a0 ys
        induction ys generalizing a0 with
        | nil =>
            intro _ hb
            simp only [List.length_nil, Nat.zero_add, Nat.cast_one, one_mul]
            exact hb a0 (List.mem_cons_self ..)
        | cons b rest ih =>
            intro hp hb
            rw [List.pairwise_cons] at hp
            have hab : a0.1 + tick ≤ b.1 := hp.1 b (List.mem_cons_self ..)
            have hrec := ih b hp.2 (fun y hy => hb y (List.mem_cons_of_mem _ hy))
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hrec ⊢
            linarith
      have h1 := hstep a tl hpw (fun y hy => (hmem y hy).2)
      have h2 := (hmem a (List.mem_cons_self ..)).1
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h1 ⊢
      linarith

/-- Helper: a single `gateOutbound` fold step preserves `.ping`/`.pong` log spacing and adds
a `.ping`/`.pong` entry at `(now, 0)` whenever the candidate is admitted on that `(ln, dst)`. -/
private def gateStep (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (acc : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (c : H × AlgMsg H R ℝ × Option (ℕ × ℕ)) :
    List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) :=
  let (dst, msg, sym?) := c
  let ln := laneOfMsg msg sym?
  let (mCap, fCap) := laneBudget p ln
  let fCost := if sym?.isSome then capBlock else 0
  let recent := (assocGet acc.1 (ln, dst) []).filter fun x =>
    AlgScalar.lt (sSub now physRateBoundK) x.1
  let usedF := recent.foldl (fun s x => s + x.2) 0
  if recent.length + 1 ≤ mCap && usedF + fCost ≤ fCap then
    (assocSet acc.1 (ln, dst) (recent ++ [(now, fCost)]), c :: acc.2)
  else acc

private theorem foldl_sum_zero_snd : ∀ (xs : List (ℝ × ℕ)),
    (∀ x ∈ xs, x.2 = 0) → xs.foldl (fun s x => s + x.2) 0 = 0 := by
  intro xs h0
  have hgen : ∀ (ys : List (ℝ × ℕ)) (init : ℕ),
      (∀ y ∈ ys, y.2 = 0) → ys.foldl (fun s y => s + y.2) init = init := by
    intro ys
    induction ys with
    | nil => intro init _; rfl
    | cons y rest ih =>
        intro init hy
        dsimp only [List.foldl_cons]
        rw [hy y (List.mem_cons_self ..), Nat.add_zero]
        exact ih init (fun z hz => hy z (List.mem_cons_of_mem _ hz))
  exact hgen xs 0 h0

/-- Helper: if `(ln, dst)` is never touched by `cs`, `gateStep` leaves `assocGet log (ln, dst)`
unchanged. -/
private theorem gateStep_foldl_log_unchanged (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (ln : AlgLane) (dst : H) :
    ∀ (cs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
      (acc : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))),
      (∀ c ∈ cs, (laneOfMsg c.2.1 c.2.2, c.1) ≠ (ln, dst)) →
      assocGet (cs.foldl (gateStep p capBlock now) acc).1 (ln, dst) []
        = assocGet acc.1 (ln, dst) [] := by
  intro cs
  induction cs with
  | nil => intro acc _; rfl
  | cons c rest ih =>
      intro acc hne
      dsimp only [List.foldl_cons]
      rw [ih _ (fun x hx => hne x (List.mem_cons_of_mem _ hx))]
      unfold gateStep; dsimp only
      split_ifs <;> first | exact assocGet_assocSet_ne _ (hne c (List.mem_cons_self ..)) _ _ | rfl

/-- Helper: `gateStep` foldl preserves membership in `acc.2`. -/
private theorem gateStep_foldl_mem_snd (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ) :
    ∀ (cs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
      (acc : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
      {c : H × AlgMsg H R ℝ × Option (ℕ × ℕ)},
      c ∈ acc.2 → c ∈ (cs.foldl (gateStep p capBlock now) acc).2 := by
  intro cs
  induction cs with
  | nil => intro _ _ hc; exact hc
  | cons x rest ih =>
      intro acc c hc
      dsimp only [List.foldl_cons]
      apply ih
      unfold gateStep; dsimp only
      split_ifs <;> first | exact List.mem_cons_of_mem _ hc | exact hc

/-- Helper: if `c = (dst, msg, none)` with `ln = laneOfMsg msg none ∈ {.ping, .pong}` appears in
`cs`, no earlier element of `cs` shares `(ln, dst)`, and the initial log for `(ln, dst)` has
entries with `x.2 = 0`, `x.1 + tick ≤ now`, and pairwise gap `≥ tick`, then `gateOutbound`
ALWAYS admits `c` whenever `2 < p.pingMsgs` and `p.pongMsgs = p.pingMsgs` and
`p.tick = physRateBoundK / (p.pingMsgs - 2)`! -/
private theorem gateOutbound_admits_ctrl_zeroCost (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (log : List ((AlgLane × H) × List (ℝ × ℕ)))
    (cs₁ cs₂ : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (dst : H) (msg : AlgMsg H R ℝ)
    (hln : laneOfMsg msg none = .ping ∨ laneOfMsg msg none = .pong)
    (hping_gt : 2 < p.pingMsgs)
    (hpong_eq : p.pongMsgs = p.pingMsgs)
    (htick_eq : p.tick = (physRateBoundK : ℝ) / ((p.pingMsgs - 2 : ℕ) : ℝ))
    (hno1 : ∀ x ∈ cs₁, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (laneOfMsg msg none, dst))
    (hzero : ∀ x ∈ assocGet log (laneOfMsg msg none, dst) [], x.2 = 0)
    (hle : ∀ x ∈ assocGet log (laneOfMsg msg none, dst) [], x.1 + p.tick ≤ now)
    (hpw : (assocGet log (laneOfMsg msg none, dst) []).Pairwise (fun a b => a.1 + p.tick ≤ b.1)) :
    (dst, msg, none) ∈ (gateOutbound p capBlock now log (cs₁ ++ (dst, msg, none) :: cs₂)).2 := by
  unfold gateOutbound; dsimp only
  rw [List.mem_reverse]
  change (dst, msg, none) ∈ ((cs₁ ++ (dst, msg, none) :: cs₂).foldl (gateStep p capBlock now) (log, [])).2
  rw [List.foldl_append, List.foldl_cons]
  apply gateStep_foldl_mem_snd
  set acc1 := cs₁.foldl (gateStep p capBlock now) (log, [])
  have hlog1 : assocGet acc1.1 (laneOfMsg msg none, dst) [] = assocGet log (laneOfMsg msg none, dst) [] :=
    gateStep_foldl_log_unchanged p capBlock now (laneOfMsg msg none) dst cs₁ (log, []) hno1
  unfold gateStep; dsimp only
  rw [hlog1]
  set recent := (assocGet log (laneOfMsg msg none, dst) []).filter fun x =>
    AlgScalar.lt (sSub now physRateBoundK) x.1
  have hmCap : (laneBudget p (laneOfMsg msg none)).1 = p.pingMsgs
      ∧ (laneBudget p (laneOfMsg msg none)).2 = 0 := by
    rcases hln with h | h <;> rw [h] <;> simp [laneBudget, hpong_eq]
  have hW_pos : (0 : ℝ) < (physRateBoundK : ℝ) := by
    norm_num [physRateBoundK, AlgScalar.ofFrac]
  have hlen_lt : recent.length < p.pingMsgs - 2 := by
    have hmul := length_mul_tick_lt_of_pairwise_gap hW_pos recent
      (hpw.filter _) fun x hx => by
        rw [List.mem_filter] at hx
        exact ⟨of_decide_eq_true hx.2, hle x hx.1⟩
    rw [htick_eq] at hmul
    have hpos_m : (0 : ℝ) < ((p.pingMsgs - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (recent.length : ℝ) < ((p.pingMsgs - 2 : ℕ) : ℝ) := by
      have h2 := mul_lt_mul_of_pos_right hmul hpos_m
      have hne : ((p.pingMsgs - 2 : ℕ) : ℝ) ≠ 0 := hpos_m.ne'
      have h3 : (recent.length : ℝ) * ((physRateBoundK : ℝ) / ((p.pingMsgs - 2 : ℕ) : ℝ))
          * ((p.pingMsgs - 2 : ℕ) : ℝ) = (recent.length : ℝ) * (physRateBoundK : ℝ) := by
        field_simp [hne]
      rw [h3] at h2
      nlinarith
    exact_mod_cast h1
  have hused : recent.foldl (fun s x => s + x.2) 0 = 0 :=
    foldl_sum_zero_snd recent fun x hx => hzero x (List.mem_of_mem_filter hx)
  have hcond : (decide (recent.length + 1 ≤ (laneBudget p (laneOfMsg msg none)).1)
      && decide (recent.foldl (fun s x => s + x.2) 0 + (if (none : Option (ℕ × ℕ)).isSome then capBlock else 0)
        ≤ (laneBudget p (laneOfMsg msg none)).2)) = true := by
    rw [hmCap.1, hmCap.2, hused]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, le_refl, decide_true, Bool.and_true, decide_eq_true_eq]; omega
  rw [ite_eq_left hcond]; exact List.mem_cons_self ..

/-- Inductive invariant on `.ping`/`.pong` rate-gate logs (`PingPongLogInv`):
every logged entry has `fCost = 0`, corresponds to a prior timer event in `views h`, and the log
entries have pairwise separation `≥ tp.tick`. -/
def PingPongLogInv [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop :=
  let σ := unifiedTightSolution dep lookahead c knobs
  let w := unifiedWorld dep p
  let tp := tightParamsOfDeployment dep lookahead c knobs
  ∀ (h dst : H) (ln : AlgLane), (ln = .ping ∨ ln = .pong) →
    let entries := assocGet (tightHostStateAt dep lookahead c knobs w la h n).log (ln, dst) []
    (∀ x ∈ entries, x.2 = 0 ∧ ∃ e ∈ (σ.states w la n).views h, isTimerEvent e = true ∧ e.reading = x.1)
    ∧ entries.Pairwise (fun a b => a.1 + tp.tick ≤ b.1)

/-- Helper: `gateStep` preserves the `.ping`/`.pong` log invariant when at most one candidate hits
`(ln, dst)` and has `sym? = none` and `now ≥ x.1 + tick` for all existing entries. -/
private theorem gateStep_foldl_pp_log (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (ln : AlgLane) (dst : H) :
    ∀ (cs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
      (acc : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))),
      (cs.countP fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))) ≤ 1 →
      (∀ x ∈ assocGet acc.1 (ln, dst) [], x.2 = 0 ∧ x.1 + p.tick ≤ now) →
      (assocGet acc.1 (ln, dst) []).Pairwise (fun a b => a.1 + p.tick ≤ b.1) →
      (∀ c ∈ cs, (laneOfMsg c.2.1 c.2.2, c.1) = (ln, dst) → c.2.2 = none) →
      (∀ x ∈ assocGet (cs.foldl (gateStep p capBlock now) acc).1 (ln, dst) [],
        x.2 = 0 ∧ (x.1 = now ∨ x ∈ assocGet acc.1 (ln, dst) []))
      ∧ (assocGet (cs.foldl (gateStep p capBlock now) acc).1 (ln, dst) []).Pairwise
          (fun a b => a.1 + p.tick ≤ b.1) := by
  intro cs
  induction cs with
  | nil =>
      intro acc _ h0 hpw _
      exact ⟨fun x hx => ⟨(h0 x hx).1, Or.inr hx⟩, hpw⟩
  | cons c rest ih =>
      intro acc hcnt h0 hpw hnone
      dsimp only [List.foldl_cons]
      by_cases hit : (laneOfMsg c.2.1 c.2.2, c.1) = (ln, dst)
      · have hno_rest : ∀ y ∈ rest, (laneOfMsg y.2.1 y.2.2, y.1) ≠ (ln, dst) := by
          simp only [List.countP_cons, decide_eq_true hit, ↓reduceIte] at hcnt
          intro y hy heq
          have hpos : 0 < rest.countP (fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))) :=
            List.countP_pos_iff.mpr ⟨y, hy, decide_eq_true heq⟩
          omega
        rw [gateStep_foldl_log_unchanged p capBlock now ln dst rest _ hno_rest]
        have hsn : c.2.2 = none := hnone c (List.mem_cons_self ..) hit
        unfold gateStep; dsimp only
        rw [hit, hsn]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · rw [assocGet_assocSet_self]
          refine ⟨fun x hx => ?_, ?_⟩
          · rcases List.mem_append.mp hx with h1 | h2
            · have hm := List.mem_of_mem_filter h1
              exact ⟨(h0 x hm).1, Or.inr hm⟩
            · rw [List.mem_singleton] at h2; subst h2
              exact ⟨rfl, Or.inl rfl⟩
          · rw [List.pairwise_append]
            refine ⟨hpw.filter _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
            rw [List.mem_singleton] at hb; subst hb
            exact (h0 a (List.mem_of_mem_filter ha)).2
        · exact ⟨fun x hx => ⟨(h0 x hx).1, Or.inr hx⟩, hpw⟩
      · have hcnt' : (rest.countP fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))) ≤ 1 := by
          simp only [List.countP_cons, decide_eq_false hit, Bool.false_eq_true, ↓reduceIte] at hcnt
          exact hcnt
        have hlog_eq : assocGet (gateStep p capBlock now acc c).1 (ln, dst) []
            = assocGet acc.1 (ln, dst) [] := by
          unfold gateStep; dsimp only
          split_ifs <;> first | exact assocGet_assocSet_ne _ hit _ _ | rfl
        have hrec := ih (gateStep p capBlock now acc c) hcnt' (by rwa [hlog_eq]) (by rwa [hlog_eq])
          (fun y hy => hnone y (List.mem_cons_of_mem _ hy))
        simpa only [hlog_eq] using hrec

/-- Helper: `cfg.peers h` has no duplicate hosts. -/
private theorem peers_nodup (cfg : AlgConfig H R ℝ) (h : H) : (cfg.peers h).Nodup := by
  have hloop : ∀ (us vs : List H), vs.Nodup → (List.eraseDupsBy.loop (· == ·) us vs).Nodup := by
    intro us
    induction us with
    | nil => intro vs hvs; simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hvs
    | cons u rest ih =>
        intro vs hvs
        simp only [List.eraseDupsBy.loop]
        cases hmem : vs.any (fun x2 => u == x2) with
        | true => exact ih vs hvs
        | false =>
            apply ih (u :: vs)
            rw [List.nodup_cons]
            refine ⟨fun hu => ?_, hvs⟩
            have h1 : vs.any (fun x2 => u == x2) = true :=
              List.any_eq_true.mpr ⟨u, hu, beq_self_eq_true u⟩
            rw [h1] at hmem; cases hmem
  unfold AlgConfig.peers AlgConfig.hosts
  exact (hloop _ [] List.nodup_nil).filter _

/-- Helper: any host `d ∈ cfg.hosts` with `d ≠ h` is in `cfg.peers h`. -/
private theorem mem_peers_of_mem_hosts (cfg : AlgConfig H R ℝ) {h d : H}
    (hd : d ∈ cfg.hosts) (hne : d ≠ h) : d ∈ cfg.peers h :=
  List.mem_filter.mpr ⟨hd, decide_eq_true hne⟩

/-- `dep.sender` is always in `(AlgConfig.ofDeployment dep).hosts`. -/
theorem sender_mem_algConfig_hosts (dep : Deployment H R) :
    dep.sender ∈ (AlgConfig.ofDeployment dep).hosts := by
  unfold AlgConfig.hosts AlgConfig.ofDeployment
  exact List.mem_eraseDups.mpr (List.mem_cons_self ..)

/-- Every speaker host `dep.host r` is in `(AlgConfig.ofDeployment dep).hosts`. -/
theorem host_mem_algConfig_hosts (dep : Deployment H R) (r : Fin R) :
    dep.host r ∈ (AlgConfig.ofDeployment dep).hosts := by
  unfold AlgConfig.hosts AlgConfig.ofDeployment
  exact List.mem_eraseDups.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))

/-- Helper: `stepReceived` on any non-`.ping` message leaves `.state.pend` unchanged. -/
private theorem stepReceived_pend_eq_of_nonPing [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) (orig : H) (cont : AlgMsg H R ℝ)
    (br : List ℕ) (stp : ℝ) (hnp : ∀ t1, cont ≠ .ping t1) :
    (stepReceived cfg tp h st now orig cont br stp).state.pend = st.pend := by
  unfold stepReceived
  cases cont with
  | ping t1 => exact absurd rfl (hnp t1)
  | sync _ =>
      dsimp only; by_cases hhs : h = cfg.sender
      · rw [ite_eq_left hhs]
      · rw [ite_eq_right hhs]; unfold applySync; rfl
  | pong _ _ _ =>
      dsimp only; by_cases hhs : h = cfg.sender
      · rw [ite_eq_left hhs]
        cases (updatePeerSync tp.knobs tp.syncSlopeCap now _ _ _ stp _).2 <;> rfl
      · rw [ite_eq_right hhs]; split_ifs <;> rfl
  | audio _ _ _ _ _ _ =>
      dsimp only; by_cases hskip : (decide (h = cfg.sender) || decide (orig ≠ cfg.sender)) = true
      · rw [ite_eq_left hskip]
      · rw [ite_eq_right hskip]; unfold receiveAudio applySync; rfl
  | feedback _ _ _ =>
      dsimp only; by_cases hhs : h = cfg.sender
      · rw [ite_eq_left hhs]; unfold receiveFeedback; rfl
      · rw [ite_eq_right hhs]

/-- Helper: `stepHanded`, `stepAsked`, `stepReceived` never emit `.ping` or `.pong` candidates. -/
private theorem stepHost_nonTimer_no_pingPong [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (e : AlgEvent H R ℝ)
    (hnt : (match e.obs with | .timer => true | _ => false) = false) :
    let o := match e.obs with
      | .handed frames rep => stepHanded cfg tp h st e.reading frames rep
      | .asked r outs rep => stepAsked cfg tp h st e.reading r outs rep
      | .received orig cont br stp => stepReceived cfg tp h st e.reading orig cont br stp
      | .timer => stepTimer cfg tp h st e.reading
    let audio := if h = cfg.sender then o.audio else []
    let cands := audio.map (fun a => (a.1, a.2.1, some a.2.2)) ++ o.ctrl.map fun c => (c.1, c.2, none)
    ∀ c ∈ cands, laneOfMsg c.2.1 c.2.2 ≠ .ping ∧ laneOfMsg c.2.1 c.2.2 ≠ .pong := by
  intro o audio cands c hc
  rcases List.mem_append.mp hc with ha | hct
  · rw [List.mem_map] at ha; obtain ⟨a, ha_m, rfl⟩ := ha
    cases hobs : e.obs with
    | timer => rw [hobs] at hnt; cases hnt
    | asked _ _ _ =>
        dsimp only [audio, o] at ha_m; rw [hobs] at ha_m
        unfold stepAsked at ha_m; split_ifs at ha_m <;> cases ha_m
    | handed frames rep =>
        dsimp only [audio, o] at ha_m; rw [hobs] at ha_m
        by_cases hhs : h = cfg.sender
        · rw [ite_eq_left hhs] at ha_m
          unfold stepHanded at ha_m; dsimp only at ha_m
          rw [List.mem_flatMap] at ha_m; obtain ⟨dst, _, ha_m⟩ := ha_m
          by_cases hl : frames.isEmpty = true
          · rw [ite_eq_left hl] at ha_m; cases ha_m
          · rw [ite_eq_right hl] at ha_m
            obtain ⟨fr, _, _, rfl⟩ := capturePacket ha_m
            cases fr <;> exact ⟨by simp [laneOfMsg], by simp [laneOfMsg]⟩
        · rw [ite_eq_right hhs] at ha_m; cases ha_m
    | received orig cont br stp =>
        dsimp only [audio, o] at ha_m; rw [hobs] at ha_m
        by_cases hhs : h = cfg.sender
        · rw [ite_eq_left hhs] at ha_m
          unfold stepReceived at ha_m
          cases cont with
          | ping _ | sync _ => dsimp only at ha_m; cases ha_m
          | pong _ _ _ =>
              dsimp only at ha_m; rw [ite_eq_left hhs] at ha_m
              cases hu : (updatePeerSync tp.knobs tp.syncSlopeCap e.reading _ _ _ stp _).2 with
              | none => rw [hu] at ha_m; cases ha_m
              | some _ => rw [hu] at ha_m; cases ha_m
          | audio _ _ _ _ _ _ =>
              dsimp only at ha_m
              by_cases hskip : (decide (h = cfg.sender) || decide (orig ≠ cfg.sender)) = true
              · rw [ite_eq_left hskip] at ha_m; cases ha_m
              · rw [ite_eq_right hskip] at ha_m; unfold receiveAudio at ha_m; cases ha_m
          | feedback fbEp miss stats =>
              dsimp only at ha_m; rw [ite_eq_left hhs] at ha_m
              obtain ⟨_,_,_,hmsg,_⟩ :=
                (receiveFeedback_batch cfg tp orig _ e.reading fbEp miss stats).2 a ha_m
              rw [hmsg]
              exact ⟨by simp [laneOfMsg], by simp [laneOfMsg]⟩
        · rw [ite_eq_right hhs] at ha_m; cases ha_m
  · rw [List.mem_map] at hct; obtain ⟨b, hb_m, rfl⟩ := hct
    cases hobs : e.obs with
    | timer => rw [hobs] at hnt; cases hnt
    | handed _ _ => dsimp only [o] at hb_m; rw [hobs] at hb_m; cases hb_m
    | asked _ _ _ => dsimp only [o] at hb_m; rw [hobs] at hb_m; cases hb_m
    | received orig cont br stp =>
        dsimp only [o] at hb_m; rw [hobs] at hb_m
        unfold stepReceived at hb_m
        cases cont with
        | ping _ | sync _ => dsimp only at hb_m; cases hb_m
        | feedback _ _ _ =>
            dsimp only at hb_m
            by_cases hhs : h = cfg.sender
            · rw [ite_eq_left hhs] at hb_m; unfold receiveFeedback at hb_m; cases hb_m
            · rw [ite_eq_right hhs] at hb_m; cases hb_m
        | pong _ _ _ =>
            dsimp only at hb_m
            by_cases hhs : h = cfg.sender
            · rw [ite_eq_left hhs] at hb_m
              cases hu : (updatePeerSync tp.knobs tp.syncSlopeCap e.reading _ _ _ stp _).2 with
              | none => rw [hu] at hb_m; cases hb_m
              | some eNew =>
                  rw [hu] at hb_m; dsimp only at hb_m
                  by_cases hwk : (!(lookupEdge st.edges orig).isSome) = true
                  · rw [ite_eq_left hwk, List.mem_map] at hb_m; obtain ⟨_, _, rfl⟩ := hb_m
                    exact ⟨by simp [laneOfMsg], by simp [laneOfMsg]⟩
                  · rw [ite_eq_right hwk, List.mem_singleton] at hb_m; subst hb_m
                    exact ⟨by simp [laneOfMsg], by simp [laneOfMsg]⟩
            · rw [ite_eq_right hhs] at hb_m; cases hb_m
        | audio _ _ _ _ _ _ =>
            dsimp only at hb_m
            by_cases hskip : (decide (h = cfg.sender) || decide (orig ≠ cfg.sender)) = true
            · rw [ite_eq_left hskip] at hb_m; cases hb_m
            · rw [ite_eq_right hskip] at hb_m
              unfold receiveAudio at hb_m; dsimp only at hb_m
              split_ifs at hb_m <;> first
                | (rw [List.mem_singleton] at hb_m; subst hb_m; exact ⟨by simp [laneOfMsg], by simp [laneOfMsg]⟩)
                | cases hb_m

/-- Helper: `stepTimer` has at most ONE `.ping` candidate per `dst` and at most ONE `.pong`
candidate per `dst` (all with `sym? = none`). -/
private theorem stepTimer_pingPong_count_le_one [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h dst : H) (st : AlgState H R ℝ) (now : ℝ) (ln : AlgLane) (hln : ln = .ping ∨ ln = .pong) :
    let o := stepTimer cfg tp h st now
    let cands : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) :=
      o.ctrl.map fun c => (c.1, c.2, none)
    (cands.countP fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))) ≤ 1 := by
  intro o cands
  have hnd : (cfg.peers h).Nodup := peers_nodup cfg h
  have hcnt_map : ∀ (l : List H) (f : H → AlgMsg H R ℝ) (ln0 : AlgLane),
      l.Nodup → (∀ d, laneOfMsg (f d) none = ln0) →
      ((l.map fun d => (d, f d, (none : Option (ℕ × ℕ)))).countP fun x =>
        decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))) ≤ if ln0 = ln then 1 else 0 := by
    intro l f ln0 hl hfl
    induction l with
    | nil => simp
    | cons d rest ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.countP_cons, hfl d]
        by_cases hEq : (ln0, d) = (ln, dst)
        · have h1 : ln0 = ln := congrArg Prod.fst hEq
          have h2 : d = dst := congrArg Prod.snd hEq
          subst h1; subst h2
          simp only [decide_true, ↓reduceIte]
          have hzero : ((rest.map fun d' => (d', f d', (none : Option (ℕ × ℕ)))).countP fun x =>
              decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln0, d))) = 0 := by
            rw [List.countP_eq_zero]
            intro x hx; rw [List.mem_map] at hx; obtain ⟨d', hd', rfl⟩ := hx
            simp only [hfl d', decide_eq_true_eq, Prod.mk.injEq, true_and]
            intro hdd; exact hl.1 (hdd ▸ hd')
          omega
        · simp only [decide_eq_false hEq, Bool.false_eq_true, ↓reduceIte]; exact ih hl.2
  have hcnt_fm : ∀ (l : List H), l.Nodup →
      (((l.filterMap fun d => (assocGet st.pend d none).map fun x =>
          (d, (AlgMsg.pong x.1 x.2 now : AlgMsg H R ℝ))).map
          fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).countP fun x =>
        decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))) ≤ if AlgLane.pong = ln then 1 else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons d rest ih =>
        rw [List.nodup_cons] at hl
        simp only [List.filterMap_cons]
        cases hpd : assocGet st.pend d none with
        | none => exact ih hl.2
        | some xy =>
            have hlp : laneOfMsg (AlgMsg.pong xy.1 xy.2 now : AlgMsg H R ℝ) none = .pong := rfl
            simp only [Option.map_some, List.map_cons, List.countP_cons, hlp]
            by_cases hEq : (AlgLane.pong, d) = (ln, dst)
            · have h1 : AlgLane.pong = ln := congrArg Prod.fst hEq
              have h2 : d = dst := congrArg Prod.snd hEq
              subst h1; subst h2
              simp only [decide_true, ↓reduceIte]
              have hzero : (((rest.filterMap fun d' =>
                  (assocGet st.pend d' none).map fun x =>
                    (d', (AlgMsg.pong x.1 x.2 now : AlgMsg H R ℝ))).map
                  fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).countP fun x =>
                  decide ((laneOfMsg x.2.1 x.2.2, x.1) = (.pong, d))) = 0 := by
                rw [List.countP_eq_zero]
                intro x hx; rw [List.mem_map] at hx; obtain ⟨c0, hc0, rfl⟩ := hx
                rw [List.mem_filterMap] at hc0; obtain ⟨d', hd', hd'e⟩ := hc0
                cases hp' : assocGet st.pend d' none with
                | none => rw [hp'] at hd'e; cases hd'e
                | some xy' =>
                    rw [hp'] at hd'e; simp only [Option.map_some, Option.some.injEq] at hd'e
                    subst hd'e
                    have hlp' : laneOfMsg (AlgMsg.pong xy'.1 xy'.2 now : AlgMsg H R ℝ) none = .pong := rfl
                    simp only [hlp', decide_eq_true_eq, Prod.mk.injEq, true_and]
                    intro hdd; exact hl.1 (hdd ▸ hd')
              omega
            · simp only [decide_eq_false hEq, Bool.false_eq_true, ↓reduceIte]; exact ih hl.2
  have hzero_other : ∀ (l : List (H × AlgMsg H R ℝ)),
      (∀ c ∈ l, laneOfMsg c.2 none ≠ .ping ∧ laneOfMsg c.2 none ≠ .pong) →
      ((l.map fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).countP fun x =>
        decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))) = 0 := by
    intro l hl
    rw [List.countP_eq_zero]
    intro x hx; rw [List.mem_map] at hx; obtain ⟨c0, hc0, rfl⟩ := hx
    simp only [decide_eq_true_eq, Prod.mk.injEq]
    intro ⟨h1, _⟩
    rcases hln with rfl | rfl
    · exact (hl c0 hc0).1 h1
    · exact (hl c0 hc0).2 h1
  dsimp only [cands, o]; unfold stepTimer; dsimp only
  have h1 := hcnt_map (cfg.peers h) (fun _ => AlgMsg.ping now) .ping hnd (fun _ => rfl)
  have h1' : List.countP (fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst)))
      (List.map (fun c => (c.1, c.2, (none : Option (ℕ × ℕ))))
        (List.map (fun d => (d, (AlgMsg.ping now : AlgMsg H R ℝ))) (cfg.peers h)))
      ≤ if AlgLane.ping = ln then 1 else 0 := by
    simpa only [List.map_map, Function.comp_def] using h1
  have h3 := hcnt_fm (cfg.peers h) hnd
  have hsync0 : ∀ st' : AlgState H R ℝ,
      List.countP (fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst)))
        ((cfg.remotes.map fun d => (d, AlgMsg.sync (syncInfoFor tp st' d now))).map
          fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))) = 0 := fun st' =>
    hzero_other _ fun c hc => by
      rw [List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc
      exact ⟨by simp [laneOfMsg], by simp [laneOfMsg]⟩
  have hfb0 : ∀ (b : Bool) (m : AlgMsg H R ℝ),
      (laneOfMsg m none ≠ .ping ∧ laneOfMsg m none ≠ .pong) →
      List.countP (fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst)))
        ((if b then ([] : List (H × AlgMsg H R ℝ)) else [(cfg.sender, m)]).map
          fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))) = 0 := fun b m hm =>
    hzero_other _ fun c hc => by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc
        subst hc; exact hm
      · simp only [↓reduceIte, List.not_mem_nil] at hc
  by_cases hhs : h = cfg.sender
  · rw [ite_eq_left hhs]; dsimp only
    simp only [List.map_append, List.countP_append]
    rw [hsync0]
    rcases hln with rfl | rfl <;> simp only [↓reduceIte, show AlgLane.ping ≠ AlgLane.pong by decide,
      show AlgLane.pong ≠ AlgLane.ping by decide] at h1' h3 <;> omega
  · rw [ite_eq_right hhs]; dsimp only
    simp only [List.map_append, List.countP_append]
    rw [hfb0 _ _ ⟨by simp [laneOfMsg], by simp [laneOfMsg]⟩]
    rcases hln with rfl | rfl <;> simp only [↓reduceIte, show AlgLane.ping ≠ AlgLane.pong by decide,
      show AlgLane.pong ≠ AlgLane.ping by decide] at h1' h3 <;> omega

/-- **Inductive `.ping`/`.pong` rate-gate log invariant (`pingPongLogInv_run`).** -/
theorem pingPongLogInv_run [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod) (p : UnifiedSpace H R) (la : ℕ+) :
    ∀ n : ℕ, PingPongLogInv dep lookahead c knobs p la n := by
  intro n
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  induction n with
  | zero =>
      intro h dst ln _
      have hst0 : tightHostStateAt dep lookahead c knobs w la h 0 = AlgState.init knobs.latGrid := by
        simp [tightHostStateAt, CodedSolution.states, CodedState.start, State.start, runTightHost]; rfl
      rw [hst0]
      simp [AlgState.init, assocGet]
  | succ n ih =>
      set st := σ.states w la n
      have hstep_handle : ∀ (h_ev : H) (t_ev : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
          (st0 : CodedState H R (AlgMsg H R ℝ)),
          st0.views = st.views →
          (∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
            = if h' = h_ev then
                (stepHost cfg tp h_ev (tightHostStateAt dep lookahead c knobs w la h_ev n)
                  ⟨(w.clock h_ev).read t_ev, toAlgObs obs⟩).1
              else tightHostStateAt dep lookahead c knobs w la h' n) →
          (∀ h', (σ.states w la (n + 1)).views h'
            = if h' = h_ev then st.views h_ev ++ [⟨(w.clock h_ev).read t_ev, obs⟩]
              else st.views h') →
          (isTimerEvent ⟨(w.clock h_ev).read t_ev, obs⟩ = true →
            ∀ e ∈ st.views h_ev, isTimerEvent e = true → e.reading + tp.tick ≤ (w.clock h_ev).read t_ev) →
          PingPongLogInv dep lookahead c knobs p la (n + 1) := by
        intro h_ev t_ev obs st0 _ hst_eq hv_eq htm_gap h dst ln hln
        rw [hst_eq h, hv_eq h]
        by_cases hhe : h = h_ev
        · subst hhe
          rw [ite_eq_left rfl, ite_eq_left rfl]
          unfold stepHost; dsimp only
          obtain ⟨hih_m, hih_pw⟩ := ih h dst ln hln
          cases hobs : obs with
          | timer =>
              have hlog_o := (stepOutcome_ticking_and_log cfg tp h
                (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, .timer⟩).2
              dsimp only [toAlgObs] at hlog_o ⊢; rw [hlog_o]
              have hte : isTimerEvent (⟨(w.clock h).read t_ev, .timer⟩ :
                  Event H R (AlgMsg H R ℝ × CodedSend)) = true := rfl
              have hha0 : (stepTimer cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                  ((w.clock h).read t_ev)).audio = [] := by
                unfold stepTimer; dsimp only; split_ifs <;> rfl
              have hcands_eq : (if h = cfg.sender then (stepTimer cfg tp h
                    (tightHostStateAt dep lookahead c knobs w la h n) ((w.clock h).read t_ev)).audio
                  else []).map (fun a => (a.1, a.2.1, some a.2.2))
                  ++ (stepTimer cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                    ((w.clock h).read t_ev)).ctrl.map (fun c => (c.1, c.2, none))
                  = (stepTimer cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                    ((w.clock h).read t_ev)).ctrl.map (fun c => (c.1, c.2, none)) := by
                rw [hha0]; split_ifs <;> simp
              rw [hcands_eq]
              have hres := gateStep_foldl_pp_log tp cfg.capBlock ((w.clock h).read t_ev) ln dst
                ((stepTimer cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                  ((w.clock h).read t_ev)).ctrl.map fun c => (c.1, c.2, none))
                ((tightHostStateAt dep lookahead c knobs w la h n).log, [])
                (stepTimer_pingPong_count_le_one cfg tp h dst _ _ ln hln)
                (fun x hx => by
                  obtain ⟨hz, e0, he0m, he0t, he0r⟩ := hih_m x hx
                  exact ⟨hz, he0r ▸ htm_gap (hobs ▸ hte) e0 he0m he0t⟩)
                hih_pw
                (fun c hc _ => by rw [List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc; rfl)
              refine ⟨fun x hx => ?_, hres.2⟩
              obtain ⟨hz, hcur | hold⟩ := hres.1 x hx
              · exact ⟨hz, ⟨(w.clock h).read t_ev, .timer⟩, List.mem_append_right _ (List.mem_singleton_self _),
                  rfl, hcur.symm⟩
              · obtain ⟨_, e0, he0m, he0t, he0r⟩ := hih_m x hold
                exact ⟨hz, e0, List.mem_append_left _ he0m, he0t, he0r⟩
          | handed _ _ | asked _ _ _ | received _ _ _ _ =>
              have hlog_o := (stepOutcome_ticking_and_log cfg tp h
                (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2
              rw [hobs] at hlog_o; dsimp only [toAlgObs] at hlog_o ⊢; rw [hlog_o]
              have hno_pp := stepHost_nonTimer_no_pingPong cfg tp h
                (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩ (by rw [hobs]; rfl)
              rw [hobs] at hno_pp; dsimp only [toAlgObs] at hno_pp
              have hlog_eq : assocGet (gateOutbound tp cfg.capBlock ((w.clock h).read t_ev)
                  (tightHostStateAt dep lookahead c knobs w la h n).log _).1 (ln, dst) []
                  = assocGet (tightHostStateAt dep lookahead c knobs w la h n).log (ln, dst) [] :=
                gateStep_foldl_log_unchanged tp cfg.capBlock ((w.clock h).read t_ev) ln dst _ _
                  fun c hc heq => by
                    have h1 := congrArg Prod.fst heq
                    rcases hln with rfl | rfl
                    · exact (hno_pp c hc).1 h1
                    · exact (hno_pp c hc).2 h1
              rw [hlog_eq]
              exact ⟨fun x hx => by
                obtain ⟨hz, e0, he0m, he0t, he0r⟩ := hih_m x hx
                exact ⟨hz, e0, List.mem_append_left _ he0m, he0t, he0r⟩, hih_pw⟩
        · rw [ite_eq_right hhe, ite_eq_right hhe]; exact ih h dst ln hln
      have hsame_case : σ.states w la (n + 1) = st → PingPongLogInv dep lookahead c knobs p la (n + 1) := by
        intro hsame h dst ln hln
        have hst : tightHostStateAt dep lookahead c knobs w la h (n + 1)
            = tightHostStateAt dep lookahead c knobs w la h n := by unfold tightHostStateAt; rw [hsame]
        rw [hst, hsame]; exact ih h dst ln hln
      cases he : earliest (st.toState.key w) st.toState.due with
      | none => exact hsame_case (by change st.step σ w la = _; unfold CodedState.step; rw [he])
      | some e =>
          cases e with
          | handed b =>
              have hnext : σ.states w la (n + 1) =
                  { st.handle σ w la dep.sender (w.source.handed b)
                      (.handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b))
                    with handedNext := b + 1 } := by
                change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
              refine hstep_handle dep.sender (w.source.handed b) _ st rfl (fun h' => by
                unfold tightHostStateAt; rw [hnext]
                exact tightHostStateAt_handle_eq dep lookahead c knobs w la n dep.sender h' _ _ st rfl)
                (fun h' => by
                  rw [hnext]; unfold CodedState.handle; dsimp only
                  rw [tTimerAliveInv_handle.sendAll_views_eq]; unfold CodedState.observe; dsimp only
                  by_cases hEq : h' = dep.sender
                  · subst hEq; simp
                  · rw [Function.update_of_ne hEq, ite_eq_right hEq])
                (fun hf => by cases hf)
          | asked r b =>
              have hnext : σ.states w la (n + 1) =
                  { st.handle σ w la (dep.host r) ((w.speaker r).asked b)
                      (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))
                    with askedNext := Function.update st.askedNext r (b + 1) } := by
                change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
              refine hstep_handle (dep.host r) ((w.speaker r).asked b) _ st rfl (fun h' => by
                unfold tightHostStateAt; rw [hnext]
                exact tightHostStateAt_handle_eq dep lookahead c knobs w la n (dep.host r) h' _ _ st rfl)
                (fun h' => by
                  rw [hnext]; unfold CodedState.handle; dsimp only
                  rw [tTimerAliveInv_handle.sendAll_views_eq]; unfold CodedState.observe; dsimp only
                  by_cases hEq : h' = dep.host r
                  · subst hEq; simp
                  · rw [Function.update_of_ne hEq, ite_eq_right hEq])
                (fun hf => by cases hf)
          | arrival idx =>
              cases hget : st.inFlight[idx]? with
              | none =>
                  exact hsame_case (by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget])
              | some m0 =>
                  set st0 : CodedState H R (AlgMsg H R ℝ) :=
                    { st with inFlight := st.inFlight.eraseIdx idx }
                  have hnext : σ.states w la (n + 1) =
                      st0.handle σ w la m0.destination m0.arrival
                        (.received m0.origin m0.contents (st.brought m0)
                          ((w.clock m0.destination).read m0.reached)) := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hget]
                  refine hstep_handle m0.destination m0.arrival _ st0 rfl (fun h' => by
                    unfold tightHostStateAt; rw [hnext]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n m0.destination h' _ _ st0 rfl)
                    (fun h' => by
                      rw [hnext]; unfold CodedState.handle; dsimp only
                      rw [tTimerAliveInv_handle.sendAll_views_eq]; unfold CodedState.observe; dsimp only
                      by_cases hEq : h' = m0.destination
                      · subst hEq; simp [st0]
                      · rw [Function.update_of_ne hEq, ite_eq_right hEq])
                    (fun hf => by cases hf)
          | timer idx =>
              cases hget : st.timers[idx]? with
              | none =>
                  exact hsame_case (by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget])
              | some tm0 =>
                  set st0 : CodedState H R (AlgMsg H R ℝ) :=
                    { st with timers := st.timers.eraseIdx idx }
                  have hnext : σ.states w la (n + 1) =
                      st0.handle σ w la tm0.host tm0.time .timer := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hget]
                  refine hstep_handle tm0.host tm0.time .timer st0 rfl (fun h' => by
                    unfold tightHostStateAt; rw [hnext]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n tm0.host h' _ _ st0 rfl)
                    (fun h' => by
                      rw [hnext]; unfold CodedState.handle; dsimp only
                      rw [tTimerAliveInv_handle.sendAll_views_eq]; unfold CodedState.observe; dsimp only
                      by_cases hEq : h' = tm0.host
                      · subst hEq; simp [st0]
                      · rw [Function.update_of_ne hEq, ite_eq_right hEq])
                    (fun _ e0 he0m he0t =>
                      ((tTimerInv_run dep lookahead c hupd w la tm0.host n).1 tm0
                        (List.mem_of_getElem? hget) rfl).2 e0 he0m he0t)

/-- **Zero-drop `.ping` and `.pong` gate admission (`gateOutbound_admits_ping_and_pong`):**
when `2 < tp.pingMsgs`, at any timer firing step `k`:
1. If `tm.host = dep.sender` and `peer ≠ dep.sender`, `(peer, .ping (rs tm.time), none)` is in
   the gated sends of step `k`.
2. If `tm.host = peer ≠ dep.sender` and `assocGet st.pend dep.sender none = some xy`,
   `(dep.sender, .pong xy.1 xy.2 (rh tm.time), none)` is in the gated sends of step `k`. -/
theorem gateOutbound_admits_ping_and_pong [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod)
    (hping : 2 < (tightParamsOfDeployment dep lookahead c knobs).pingMsgs)
    (p : UnifiedSpace H R) (la : ℕ+) (k idx : ℕ) (tm : Timer H)
    (hget : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la k).timers[idx]?
      = some tm) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let st := tightHostStateAt dep lookahead c knobs w la tm.host k
    let sends := (stepHost cfg tp tm.host st ⟨(w.clock tm.host).read tm.time, .timer⟩).2.sends
    (tm.host = dep.sender → ∀ peer, peer ∈ cfg.hosts → peer ≠ dep.sender →
      (peer, AlgMsg.ping ((w.clock dep.sender).read tm.time), none) ∈ sends)
    ∧ (tm.host ≠ dep.sender → ∀ xy, assocGet st.pend dep.sender none = some xy →
      (dep.sender, AlgMsg.pong xy.1 xy.2 ((w.clock tm.host).read tm.time), none) ∈ sends) := by
  intro w cfg tp st sends
  have htick_eq := tightParams_tick_eq_of_gt_two dep lookahead c knobs hping
  have hpong_eq : tp.pongMsgs = tp.pingMsgs := rfl
  have hpp_inv := pingPongLogInv_run dep lookahead c hupd p la k
  have htm_inv := tTimerInv_run dep lookahead c hupd w la tm.host k
  have htm_mem : tm ∈ ((unifiedTightSolution dep lookahead c knobs).states w la k).timers :=
    List.mem_of_getElem? hget
  have hgap_all : ∀ e ∈ ((unifiedTightSolution dep lookahead c knobs).states w la k).views tm.host,
      isTimerEvent e = true → e.reading + tp.tick ≤ (w.clock tm.host).read tm.time :=
    (htm_inv.1 tm htm_mem rfl).2
  have hnd : (cfg.peers tm.host).Nodup := peers_nodup cfg tm.host
  refine ⟨fun hhs peer hpeer_mem hne => ?_, fun hhs xy hpend => ?_⟩
  · -- Ping from `dep.sender` to `peer`
    have hmem_p : peer ∈ cfg.peers tm.host := by
      rw [hhs]; exact mem_peers_of_mem_hosts cfg hpeer_mem hne
    obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hmem_p
    have hnot_l1 : peer ∉ l₁ := by
      rw [hl_eq, List.nodup_append] at hnd
      intro h1; exact hnd.2.2 peer h1 peer (List.mem_cons_self ..) rfl
    dsimp only [sends]; unfold stepHost; dsimp only
    have hlog_o := (stepOutcome_ticking_and_log cfg tp tm.host st
      ⟨(w.clock tm.host).read tm.time, .timer⟩).2
    dsimp only at hlog_o; rw [hlog_o]
    have ha0 : (stepTimer cfg tp tm.host st ((w.clock tm.host).read tm.time)).audio = [] := by
      unfold stepTimer; dsimp only; split_ifs <;> rfl
    have hca : (if tm.host = cfg.sender then (stepTimer cfg tp tm.host st
          ((w.clock tm.host).read tm.time)).audio else []).map
          (fun a => (a.1, a.2.1, some a.2.2)) = [] := by
      rw [ha0]; split_ifs <;> rfl
    rw [hca, List.nil_append]
    unfold stepTimer; dsimp only
    rw [ite_eq_left (show tm.host = cfg.sender from hhs)]
    have hping_split : (cfg.peers tm.host).map
          (fun d => (d, (AlgMsg.ping ((w.clock tm.host).read tm.time) : AlgMsg H R ℝ)))
        = l₁.map (fun d => (d, (AlgMsg.ping ((w.clock tm.host).read tm.time) : AlgMsg H R ℝ)))
          ++ (peer, (AlgMsg.ping ((w.clock tm.host).read tm.time) : AlgMsg H R ℝ))
            :: l₂.map (fun d => (d, (AlgMsg.ping ((w.clock tm.host).read tm.time) : AlgMsg H R ℝ))) := by
      rw [hl_eq, List.map_append, List.map_cons]
    rw [hping_split]
    simp only [List.append_assoc, List.map_append, List.map_cons]
    have hcast : (peer, (AlgMsg.ping ((w.clock dep.sender).read tm.time) : AlgMsg H R ℝ),
          (none : Option (ℕ × ℕ)))
        = (peer, (AlgMsg.ping ((w.clock tm.host).read tm.time) : AlgMsg H R ℝ), none) := by rw [hhs]
    rw [hcast]
    obtain ⟨h0, hpw⟩ := hpp_inv tm.host peer .ping (Or.inl rfl)
    exact gateOutbound_admits_ctrl_zeroCost tp cfg.capBlock ((w.clock tm.host).read tm.time) st.log
      _ _ peer (AlgMsg.ping ((w.clock tm.host).read tm.time)) (Or.inl rfl) hping hpong_eq htick_eq
      (fun x hx heq => by
        rw [List.mem_map] at hx; obtain ⟨c0, hc0, rfl⟩ := hx
        rw [List.mem_map] at hc0; obtain ⟨d0, hd0, rfl⟩ := hc0
        have h2 : d0 = peer := congrArg Prod.snd heq
        exact hnot_l1 (h2 ▸ hd0))
      (fun x hx => (h0 x hx).1)
      (fun x hx => by obtain ⟨_, e0, hm, ht, hr⟩ := h0 x hx; exact hr ▸ hgap_all e0 hm ht)
      hpw
  · -- Pong from `tm.host ≠ dep.sender` to `dep.sender`
    have hmem_p : dep.sender ∈ cfg.peers tm.host :=
      mem_peers_of_mem_hosts cfg (sender_mem_algConfig_hosts dep) (Ne.symm hhs)
    obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hmem_p
    have hnot_l1 : dep.sender ∉ l₁ := by
      rw [hl_eq, List.nodup_append] at hnd
      intro h1; exact hnd.2.2 dep.sender h1 dep.sender (List.mem_cons_self ..) rfl
    dsimp only [sends]; unfold stepHost; dsimp only
    have hlog_o := (stepOutcome_ticking_and_log cfg tp tm.host st
      ⟨(w.clock tm.host).read tm.time, .timer⟩).2
    dsimp only at hlog_o; rw [hlog_o]
    have ha0 : (stepTimer cfg tp tm.host st ((w.clock tm.host).read tm.time)).audio = [] := by
      unfold stepTimer; dsimp only; split_ifs <;> rfl
    have hca : (if tm.host = cfg.sender then (stepTimer cfg tp tm.host st
          ((w.clock tm.host).read tm.time)).audio else []).map
          (fun a => (a.1, a.2.1, some a.2.2)) = [] := by
      rw [ha0]; split_ifs <;> rfl
    rw [hca, List.nil_append]
    unfold stepTimer; dsimp only
    rw [ite_eq_right (show tm.host ≠ cfg.sender from hhs)]
    have hpong_split : (cfg.peers tm.host).filterMap (fun d =>
          (assocGet st.pend d none).map fun x =>
            (d, (AlgMsg.pong x.1 x.2 ((w.clock tm.host).read tm.time) : AlgMsg H R ℝ)))
        = l₁.filterMap (fun d => (assocGet st.pend d none).map fun x =>
            (d, (AlgMsg.pong x.1 x.2 ((w.clock tm.host).read tm.time) : AlgMsg H R ℝ)))
          ++ (dep.sender, (AlgMsg.pong xy.1 xy.2 ((w.clock tm.host).read tm.time) : AlgMsg H R ℝ))
            :: l₂.filterMap (fun d => (assocGet st.pend d none).map fun x =>
                (d, (AlgMsg.pong x.1 x.2 ((w.clock tm.host).read tm.time) : AlgMsg H R ℝ))) := by
      rw [hl_eq, List.filterMap_append, List.filterMap_cons, hpend, Option.map_some]
    rw [hpong_split]
    simp only [List.map_append, List.map_cons, ← List.append_assoc]
    obtain ⟨h0, hpw⟩ := hpp_inv tm.host dep.sender .pong (Or.inr rfl)
    exact gateOutbound_admits_ctrl_zeroCost tp cfg.capBlock ((w.clock tm.host).read tm.time) st.log
      _ _ dep.sender (AlgMsg.pong xy.1 xy.2 ((w.clock tm.host).read tm.time)) (Or.inr rfl)
      hping hpong_eq htick_eq
      (fun x hx heq => by
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        rw [List.mem_append] at hx
        rcases hx with hleft | hp1
        · rw [List.mem_append] at hleft
          rcases hleft with hpg | hfb
          · rw [List.mem_map] at hpg; obtain ⟨c0, hc0, rfl⟩ := hpg
            rw [List.mem_map] at hc0; obtain ⟨_, _, rfl⟩ := hc0
            simp [laneOfMsg] at h1
          · rw [List.mem_map] at hfb; obtain ⟨c0, hc0, rfl⟩ := hfb
            split_ifs at hc0
            · cases hc0
            · rw [List.mem_singleton] at hc0; subst hc0; simp [laneOfMsg] at h1
        · rw [List.mem_map] at hp1; obtain ⟨c0, hc0, rfl⟩ := hp1
          rw [List.mem_filterMap] at hc0; obtain ⟨d0, hd0, hd0e⟩ := hc0
          cases hp0 : assocGet st.pend d0 none with
          | none => rw [hp0] at hd0e; cases hd0e
          | some xy0 =>
              rw [hp0] at hd0e; simp only [Option.map_some, Option.some.injEq] at hd0e
              subst hd0e; dsimp only at h2; exact hnot_l1 (h2 ▸ hd0))
      (fun x hx => (h0 x hx).1)
      (fun x hx => by obtain ⟨_, e0, hm, ht, hr⟩ := h0 x hx; exact hr ▸ hgap_all e0 hm ht)
      hpw

private theorem coded_ping_at_sender_timer [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hupd : 0 < knobs.syncUpdatePeriod)
    (hping : 2 < (tightParamsOfDeployment dep lookahead c knobs).pingMsgs)
    (p : UnifiedSpace H R) (la : ℕ+) (k idx : ℕ) (tm : Timer H)
    (hget : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la k).timers[idx]?
      = some tm) (hh : tm.host = dep.sender)
    (peer : H) (hmem : peer ∈ (AlgConfig.ofDeployment dep).hosts) (hne : peer ≠ dep.sender) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let rd := (w.clock dep.sender).read tm.time
    (peer, AlgMsg.ping rd, codedSendOf (DerivedParams.fecKPos tp) cfg.capBlock none) ∈
      (σ dep.sender ((σ.states w la k).views dep.sender ++ [⟨rd, .timer⟩])).sends := by
  intro σ w cfg tp rd
  have hadmit := (gateOutbound_admits_ping_and_pong dep lookahead c hupd hping p la k idx tm hget).1
    hh peer hmem hne
  dsimp only [σ]; rw [unifiedTightSolution_append]; simp only [AlgAction.toCodedAction, List.mem_map]
  refine ⟨(peer, AlgMsg.ping rd, none), ?_, rfl⟩
  change (peer, AlgMsg.ping rd, none) ∈
    (stepHost cfg tp tm.host (tightHostStateAt dep lookahead c knobs w la tm.host k)
      ⟨(w.clock tm.host).read tm.time, .timer⟩).2.sends at hadmit
  simpa only [hh, tightHostStateAt, toAlgEvent, toAlgObs, rd] using hadmit

/-- One actual sender event offers a gated probe to every remote speaker host
by this deadline, on every path. The control budget is a deployment input.
A probe in the outgoing action does not imply delivery or a usable clock fit. -/
theorem sender_probe_by_first_sample [pop : WorldPrior ℝ] [TimingSupport pop] [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (hping : 2 < (tightParamsOfDeployment dep lookahead c knobs).pingMsgs)
    (p : UnifiedSpace H R) (la : ℕ+) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let tp := tightParamsOfDeployment dep lookahead c knobs
    ∃ k idx tm,
      earliest ((σ.states w la k).toState.key w) (σ.states w la k).toState.due = some (.timer idx)
      ∧ (σ.states w la k).timers[idx]? = some tm ∧ tm.host = dep.sender
      ∧ tm.time ≤ w.source.handed 0 + Real.exp maxClockLogRate * min tp.tick (1 / dep.rate)
      ∧ ∀ r, dep.host r ≠ dep.sender →
        let rd := (w.clock dep.sender).read tm.time
        (dep.host r, AlgMsg.ping rd, codedSendOf (DerivedParams.fecKPos tp)
            (AlgConfig.ofDeployment dep).capBlock none) ∈
          (σ dep.sender ((σ.states w la k).views dep.sender ++ [⟨rd, .timer⟩])).sends := by
  intro σ w tp
  obtain ⟨k, i, tm, he, hg, hh, ht⟩ := sender_timer_by_first_sample dep lookahead c hk p la
  exact ⟨k, i, tm, he, hg, hh, ht, fun r hr =>
    coded_ping_at_sender_timer dep lookahead c hk.syncUpdatePeriod_pos hping p la k i tm hg hh
      (dep.host r) (host_mem_algConfig_hosts dep r) hr⟩

/-- Helper invariant (`PingIsTimerInv`): every `.ping t1` in `inFlight` (and every `(t1, t2)` in
`st.pend`) from `dep.sender` to `peer` has `t1` equal to the clock reading of a timer event in
`views dep.sender`. -/
private def PingIsTimerInv [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop :=
  let σ := unifiedTightSolution dep lookahead c knobs
  let w := unifiedWorld dep p
  (∀ m ∈ (σ.states w la n).inFlight, m.origin = dep.sender → ∀ t1, m.contents.1 = .ping t1 →
      ∃ e ∈ (σ.states w la n).views dep.sender, isTimerEvent e = true ∧ e.reading = t1)
  ∧ (∀ h t1 t2,
      assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend dep.sender none = some (t1, t2) →
      ∃ e ∈ (σ.states w la n).views dep.sender, isTimerEvent e = true ∧ e.reading = t1)

private theorem pingIsTimerInv_run [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) :
    ∀ n : ℕ, PingIsTimerInv dep lookahead c knobs p la n := by
  intro n
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  induction n with
  | zero =>
      refine ⟨fun _ hm _ _ _ => ?_, fun h _ _ hp => ?_⟩
      · cases hm
      · have hst0 : tightHostStateAt dep lookahead c knobs w la h 0 = AlgState.init knobs.latGrid := by
          simp [tightHostStateAt, CodedSolution.states, CodedState.start, State.start, runTightHost]; rfl
        rw [hst0] at hp; simp [AlgState.init, assocGet] at hp
  | succ n ih =>
      set st := σ.states w la n
      have hsame_case : σ.states w la (n + 1) = st → PingIsTimerInv dep lookahead c knobs p la (n + 1) := by
        intro hs; refine ⟨fun m hm => by rw [hs] at hm ⊢; exact ih.1 m hm,
          fun h t1 t2 hp => by
            have hst : tightHostStateAt dep lookahead c knobs w la h (n + 1)
                = tightHostStateAt dep lookahead c knobs w la h n := by unfold tightHostStateAt; rw [hs]
            rw [hst] at hp; rw [hs]; exact ih.2 h t1 t2 hp⟩
      have hviews_sub : ∀ (h_ev : H) (t_ev : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
          (st0 : CodedState H R (AlgMsg H R ℝ)), st0.views = st.views →
          ∀ e ∈ st.views dep.sender, e ∈ (st0.handle σ w la h_ev t_ev obs).views dep.sender := by
        intro h_ev t_ev obs st0 hv e he
        unfold CodedState.handle; dsimp only
        rw [tTimerAliveInv_handle.sendAll_views_eq]; unfold CodedState.observe; dsimp only
        by_cases hEq : dep.sender = h_ev
        · subst hEq; rw [Function.update_self, hv]; exact List.mem_append_left _ he
        · rw [Function.update_of_ne hEq, hv]; exact he
      cases he : earliest (st.toState.key w) st.toState.due with
      | none => exact hsame_case (by change st.step σ w la = _; unfold CodedState.step; rw [he])
      | some ev =>
          cases ev with
          | handed b =>
              set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                .handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)
              have hnext : σ.states w la (n + 1) =
                  { st.handle σ w la dep.sender (w.source.handed b) obs with handedNext := b + 1 } := by
                change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
              refine ⟨fun m hm horig t1 hmsg => ?_, fun h t1 t2 hp => ?_⟩
              · rw [hnext] at hm ⊢
                rcases tightHostStateAt_step_sends_reached dep lookahead c knobs w la n dep.sender
                    (w.source.handed b) obs st rfl hm with hold | ⟨_, _, _, hsm, _, _, hmc, _, _⟩
                · obtain ⟨e0, hm0, ht0, hr0⟩ := ih.1 m hold horig t1 hmsg
                  exact ⟨e0, hviews_sub _ _ _ st rfl e0 hm0, ht0, hr0⟩
                · have hcand := gateOutbound_mem' hsm
                  have hno := stepHost_nonTimer_no_pingPong cfg tp dep.sender
                    (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                    ⟨(w.clock dep.sender).read (w.source.handed b), toAlgObs obs⟩ rfl _ hcand
                  have hmc' : m.contents.1 = _ := congrArg Prod.fst hmc
                  rw [hmsg] at hmc'; rw [← hmc'] at hno; exact absurd rfl hno.1
              · have hpend_eq : (tightHostStateAt dep lookahead c knobs w la h (n + 1)).pend
                    = (tightHostStateAt dep lookahead c knobs w la h n).pend := by
                  have h3 : tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = if h = dep.sender then
                          (stepHost cfg tp dep.sender
                            (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                            ⟨(w.clock dep.sender).read (w.source.handed b), toAlgObs obs⟩).1
                        else tightHostStateAt dep lookahead c knobs w la h n := by
                    unfold tightHostStateAt; rw [hnext]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n dep.sender h
                      (w.source.handed b) obs st rfl
                  by_cases hEq : h = dep.sender
                  · subst hEq; rw [ite_eq_left rfl] at h3; rw [h3]; rfl
                  · rw [ite_eq_right hEq] at h3; rw [h3]
                rw [hpend_eq] at hp
                obtain ⟨e0, hm0, ht0, hr0⟩ := ih.2 h t1 t2 hp
                rw [hnext]; exact ⟨e0, hviews_sub _ _ _ st rfl e0 hm0, ht0, hr0⟩
          | asked r b =>
              set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
              have hnext : σ.states w la (n + 1) =
                  { st.handle σ w la (dep.host r) ((w.speaker r).asked b) obs
                    with askedNext := Function.update st.askedNext r (b + 1) } := by
                change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
              refine ⟨fun m hm horig t1 hmsg => ?_, fun h t1 t2 hp => ?_⟩
              · rw [hnext] at hm ⊢
                rcases tightHostStateAt_step_sends_reached dep lookahead c knobs w la n (dep.host r)
                    ((w.speaker r).asked b) obs st rfl hm with hold | ⟨_, _, _, hsm, _, _, hmc, _, _⟩
                · obtain ⟨e0, hm0, ht0, hr0⟩ := ih.1 m hold horig t1 hmsg
                  exact ⟨e0, hviews_sub _ _ _ st rfl e0 hm0, ht0, hr0⟩
                · have hcand := gateOutbound_mem' hsm
                  have hno := stepHost_nonTimer_no_pingPong cfg tp (dep.host r)
                    (tightHostStateAt dep lookahead c knobs w la (dep.host r) n)
                    ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b), toAlgObs obs⟩ rfl _ hcand
                  have hmc' : m.contents.1 = _ := congrArg Prod.fst hmc
                  rw [hmsg] at hmc'; rw [← hmc'] at hno; exact absurd rfl hno.1
              · have hpend_eq : (tightHostStateAt dep lookahead c knobs w la h (n + 1)).pend
                    = (tightHostStateAt dep lookahead c knobs w la h n).pend := by
                  have h3 : tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = if h = dep.host r then
                          (stepHost cfg tp (dep.host r)
                            (tightHostStateAt dep lookahead c knobs w la (dep.host r) n)
                            ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b), toAlgObs obs⟩).1
                        else tightHostStateAt dep lookahead c knobs w la h n := by
                    unfold tightHostStateAt; rw [hnext]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n (dep.host r) h
                      ((w.speaker r).asked b) obs st rfl
                  by_cases hEq : h = dep.host r
                  · subst hEq; rw [ite_eq_left rfl] at h3; rw [h3]; rfl
                  · rw [ite_eq_right hEq] at h3; rw [h3]
                rw [hpend_eq] at hp
                obtain ⟨e0, hm0, ht0, hr0⟩ := ih.2 h t1 t2 hp
                rw [hnext]; exact ⟨e0, hviews_sub _ _ _ st rfl e0 hm0, ht0, hr0⟩
          | arrival idx =>
              cases hget : st.inFlight[idx]? with
              | none =>
                  exact hsame_case (by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget])
              | some m0 =>
                  set st0 : CodedState H R (AlgMsg H R ℝ) :=
                    { st with inFlight := st.inFlight.eraseIdx idx }
                  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                    .received m0.origin m0.contents (st.brought m0)
                      ((w.clock m0.destination).read m0.reached)
                  have hnext : σ.states w la (n + 1) =
                      st0.handle σ w la m0.destination m0.arrival obs := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hget]
                  refine ⟨fun m hm horig t1 hmsg => ?_, fun h t1 t2 hp => ?_⟩
                  · rw [hnext] at hm ⊢
                    rcases tightHostStateAt_step_sends_reached dep lookahead c knobs w la n
                        m0.destination m0.arrival obs st0 rfl hm with hold | ⟨_, _, _, hsm, _, _, hmc, _, _⟩
                    · obtain ⟨e0, hm0, ht0, hr0⟩ := ih.1 m (List.mem_of_mem_eraseIdx hold) horig t1 hmsg
                      exact ⟨e0, hviews_sub _ _ _ st0 rfl e0 hm0, ht0, hr0⟩
                    · have hcand := gateOutbound_mem' hsm
                      have hno := stepHost_nonTimer_no_pingPong cfg tp m0.destination
                        (tightHostStateAt dep lookahead c knobs w la m0.destination n)
                        ⟨(w.clock m0.destination).read m0.arrival, toAlgObs obs⟩ rfl _ hcand
                      have hmc' : m.contents.1 = _ := congrArg Prod.fst hmc
                      rw [hmsg] at hmc'; rw [← hmc'] at hno; exact absurd rfl hno.1
                  · have hst_h : tightHostStateAt dep lookahead c knobs w la h (n + 1)
                        = if h = m0.destination then
                            (stepHost cfg tp m0.destination
                              (tightHostStateAt dep lookahead c knobs w la m0.destination n)
                              ⟨(w.clock m0.destination).read m0.arrival, toAlgObs obs⟩).1
                          else tightHostStateAt dep lookahead c knobs w la h n := by
                      unfold tightHostStateAt; rw [hnext]
                      exact tightHostStateAt_handle_eq dep lookahead c knobs w la n m0.destination h _ obs st0 rfl
                    rw [hst_h] at hp
                    by_cases hEq : h = m0.destination
                    · rw [ite_eq_left hEq] at hp
                      unfold stepHost at hp; dsimp only [obs, toAlgObs] at hp
                      cases hcm : m0.contents.1 with
                      | ping t1' =>
                          rw [hcm] at hp; unfold stepReceived at hp; dsimp only at hp
                          split_ifs at hp
                          · dsimp only at hp
                            by_cases hor : m0.origin = dep.sender
                            · rw [hor, assocGet_assocSet_self] at hp
                              injection hp with hpair; injection hpair with ht1 _
                              subst ht1
                              obtain ⟨e0, hm0, ht0, hr0⟩ := ih.1 m0 (List.mem_of_getElem? hget) hor t1' hcm
                              rw [hnext]; exact ⟨e0, hviews_sub _ _ _ st0 rfl e0 hm0, ht0, hr0⟩
                            · rw [assocGet_assocSet_ne _ hor] at hp
                              obtain ⟨e0, hm0, ht0, hr0⟩ := ih.2 m0.destination t1 t2 hp
                              rw [hnext]; exact ⟨e0, hviews_sub _ _ _ st0 rfl e0 hm0, ht0, hr0⟩
                          · obtain ⟨e0, hm0, ht0, hr0⟩ := ih.2 m0.destination t1 t2 hp
                            rw [hnext]; exact ⟨e0, hviews_sub _ _ _ st0 rfl e0 hm0, ht0, hr0⟩
                      | pong _ _ _ | sync _ | audio _ _ _ _ _ _ | feedback _ _ _ =>
                          have hpe := stepReceived_pend_eq_of_nonPing cfg tp m0.destination
                            (tightHostStateAt dep lookahead c knobs w la m0.destination n)
                            ((w.clock m0.destination).read m0.arrival) m0.origin m0.contents.1
                            ((st.brought m0).sort (· ≤ ·)) ((w.clock m0.destination).read m0.reached)
                            (by intro t1 hc; rw [hcm] at hc; cases hc)
                          rw [hpe] at hp
                          obtain ⟨e0, hm0, ht0, hr0⟩ := ih.2 m0.destination t1 t2 hp
                          rw [hnext]; exact ⟨e0, hviews_sub _ _ _ st0 rfl e0 hm0, ht0, hr0⟩
                    · rw [ite_eq_right hEq] at hp
                      obtain ⟨e0, hm0, ht0, hr0⟩ := ih.2 h t1 t2 hp
                      rw [hnext]; exact ⟨e0, hviews_sub _ _ _ st0 rfl e0 hm0, ht0, hr0⟩
          | timer idx =>
              cases hget : st.timers[idx]? with
              | none =>
                  exact hsame_case (by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget])
              | some tm0 =>
                  set st0 : CodedState H R (AlgMsg H R ℝ) :=
                    { st with timers := st.timers.eraseIdx idx }
                  have hnext : σ.states w la (n + 1) =
                      st0.handle σ w la tm0.host tm0.time .timer := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hget]
                  refine ⟨fun m hm horig t1 hmsg => ?_, fun h t1 t2 hp => ?_⟩
                  · rw [hnext] at hm ⊢
                    rcases tightHostStateAt_step_sends_reached dep lookahead c knobs w la n tm0.host
                        tm0.time .timer st0 rfl hm with hold | ⟨dst, msg, sym?, hsm, ho, _, hmc, _, _⟩
                    · obtain ⟨e0, hm0, ht0, hr0⟩ := ih.1 m hold horig t1 hmsg
                      exact ⟨e0, hviews_sub _ _ _ st0 rfl e0 hm0, ht0, hr0⟩
                    · have hcand := gateOutbound_mem' hsm
                      have hmc' : m.contents.1 = msg := congrArg Prod.fst hmc
                      rw [hmsg] at hmc'; subst hmc'
                      have hhs : tm0.host = dep.sender := ho.symm.trans horig
                      dsimp only [stepHost, toAlgObs] at hcand
                      have ha0 : (stepTimer cfg tp tm0.host
                          (tightHostStateAt dep lookahead c knobs w la tm0.host n)
                          ((w.clock tm0.host).read tm0.time)).audio = [] := by
                        unfold stepTimer; dsimp only; split_ifs <;> rfl
                      rw [ha0] at hcand
                      have hca : (if tm0.host = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ))
                          else []).map (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
                      rw [hca, List.nil_append, List.mem_map] at hcand
                      obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
                      injection heq with _ hrest; injection hrest with hm' _
                      have ht1_eq : t1 = (w.clock dep.sender).read tm0.time := by
                        unfold stepTimer at hdm; dsimp only at hdm
                        rw [ite_eq_left (show tm0.host = cfg.sender from hhs)] at hdm
                        simp only [List.mem_append] at hdm
                        rcases hdm with (hpg | hsy) | hpo
                        · rw [List.mem_map] at hpg; obtain ⟨_, _, h2⟩ := hpg
                          injection h2 with _ hm2; rw [← hm2] at hm'
                          injection hm' with h3; rw [← hhs]; exact h3.symm
                        · rw [List.mem_map] at hsy; obtain ⟨_, _, h2⟩ := hsy
                          injection h2 with _ hm2; rw [← hm2] at hm'; cases hm'
                        · rw [List.mem_filterMap] at hpo; obtain ⟨d0, _, h2⟩ := hpo
                          cases hp0 : assocGet _ d0 none with
                          | none => rw [hp0] at h2; cases h2
                          | some xy =>
                              rw [hp0] at h2; simp only [Option.map_some, Option.some.injEq] at h2
                              injection h2 with _ hm2; rw [← hm2] at hm'; cases hm'
                      refine ⟨⟨(w.clock dep.sender).read tm0.time, .timer⟩, ?_, rfl, ht1_eq.symm⟩
                      unfold CodedState.handle; dsimp only
                      rw [sendAll_views_eq]; unfold CodedState.observe; dsimp only
                      rw [hhs, Function.update_self]; exact List.mem_append_right _ (List.mem_singleton_self _)
                  · have hpend_eq : (tightHostStateAt dep lookahead c knobs w la h (n + 1)).pend
                        = (tightHostStateAt dep lookahead c knobs w la h n).pend := by
                      have h3 : tightHostStateAt dep lookahead c knobs w la h (n + 1)
                          = if h = tm0.host then
                              (stepHost cfg tp tm0.host
                                (tightHostStateAt dep lookahead c knobs w la tm0.host n)
                                ⟨(w.clock tm0.host).read tm0.time, toAlgObs (.timer : Observation H R (AlgMsg H R ℝ × CodedSend))⟩).1
                            else tightHostStateAt dep lookahead c knobs w la h n := by
                        unfold tightHostStateAt; rw [hnext]
                        exact tightHostStateAt_handle_eq dep lookahead c knobs w la n tm0.host h
                          tm0.time .timer st0 rfl
                      by_cases hEq : h = tm0.host
                      · subst hEq; rw [ite_eq_left rfl] at h3; rw [h3]; unfold stepHost; dsimp only [toAlgObs]
                        unfold stepTimer; dsimp only; split_ifs <;> rfl
                      · rw [ite_eq_right hEq] at h3; rw [h3]
                    rw [hpend_eq] at hp
                    obtain ⟨e0, hm0, ht0, hr0⟩ := ih.2 h t1 t2 hp
                    rw [hnext]; exact ⟨e0, hviews_sub _ _ _ st0 rfl e0 hm0, ht0, hr0⟩

/-- **Exact zero-penalty ping overwrite cancellation (`pend_after_ping_arrival_le`):**
after a `.ping (rs s₁)` arrives at `peer` at step `n_p` (`arrival = a₂_arr`), if no timer fires on
`peer` during `[n_p + 1, k_b)` and `peer`'s timer fires at `k_b` at time `s₃` (`rh s₃ ≤ rh a₂_arr + tp.tick`),
then `assocGet (tightHostStateAt ... peer k_b).pend dep.sender none = some (rs s₁*, rh a₂*)` with
`s₁ ≤ s₁*`, `s₁* + baseFwd ≤ a₂*`, `a₂* ≤ s₃`, AND **`rh a₂* - rs s₁* ≤ rh a₂_arr - rs s₁`**! -/
theorem pend_after_ping_arrival_le [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (peer : H) (n_p idx_p k_b : ℕ) (m_p : InFlight H (AlgMsg H R ℝ × CodedSend)) (s₁ : Time)
    (he_p : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n_p).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n_p).toState.due
      = some (.arrival idx_p))
    (hget_p : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
        n_p).inFlight[idx_p]? = some m_p)
    (horig_p : m_p.origin = dep.sender) (hdest_p : m_p.destination = peer)
    (hmsg_p : m_p.contents.1 = .ping (((unifiedWorld dep p).clock dep.sender).read s₁))
    (hkb_ge : n_p + 1 ≤ k_b)
    (hs3_read : ((unifiedWorld dep p).clock peer).read
        ((unifiedTightSolution dep lookahead c knobs).eventTime (unifiedWorld dep p) la k_b)
      ≤ ((unifiedWorld dep p).clock peer).read m_p.arrival
        + (tightParamsOfDeployment dep lookahead c knobs).tick) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let rs := (w.clock dep.sender).read
    let rh := (w.clock peer).read
    ∃ s₁' a₂' : Time,
      assocGet (tightHostStateAt dep lookahead c knobs w la peer k_b).pend dep.sender none
        = some (rs s₁', rh a₂')
      ∧ s₁ ≤ s₁'
      ∧ s₁' + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
          * PathSample.baseRtt (extractHyper p.1) dep.sender peer ≤ a₂'
      ∧ a₂' ≤ σ.eventTime w la k_b
      ∧ rh a₂' - rs s₁' ≤ rh m_p.arrival - rs s₁ := by
  intro σ w rs rh
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set cfg := AlgConfig.ofDeployment dep
  change earliest ((σ.states w la n_p).toState.key w) (σ.states w la n_p).toState.due = some (.arrival idx_p) at he_p
  change (σ.states w la n_p).inFlight[idx_p]? = some m_p at hget_p
  -- Step 1: `pend` at step `n_p + 1` is `some (t1₀, t2₀)` with `rs s₁ ≤ t1₀` and `(t1₀ = rs s₁ → t2₀ ≤ rh m_p.arrival)`!
  have hsync_p := tightSyncInv_run dep lookahead c hk p la n_p
  have hm_mem : m_p ∈ (σ.states w la n_p).inFlight := List.mem_of_getElem? hget_p
  have hev_p : σ.eventTime w la n_p = m_p.arrival := by
    unfold CodedSolution.eventTime; rw [he_p]; simp only [State.key, hget_p, Option.map_some, Option.getD_some]
  have hbase : ∃ t1₀ t2₀,
      assocGet (tightHostStateAt dep lookahead c knobs w la peer (n_p + 1)).pend dep.sender none
        = some (t1₀, t2₀)
      ∧ rs s₁ ≤ t1₀ ∧ (t1₀ = rs s₁ → t2₀ ≤ rh m_p.arrival) := by
    set st := σ.states w la n_p
    set st0 : CodedState H R (AlgMsg H R ℝ) := { st with inFlight := st.inFlight.eraseIdx idx_p }
    set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
      .received m_p.origin m_p.contents (st.brought m_p) ((w.clock m_p.destination).read m_p.reached)
    have hnext : σ.states w la (n_p + 1) = st0.handle σ w la m_p.destination m_p.arrival obs := by
      change st.step σ w la = _; unfold CodedState.step; rw [he_p]; dsimp only; rw [hget_p]
    have hst1 : tightHostStateAt dep lookahead c knobs w la peer (n_p + 1)
        = (stepHost cfg tp peer (tightHostStateAt dep lookahead c knobs w la peer n_p)
            ⟨(w.clock peer).read m_p.arrival,
             .received dep.sender (.ping (rs s₁)) ((st.brought m_p).sort (· ≤ ·)) (rh m_p.reached)⟩).1 := by
      unfold tightHostStateAt; rw [hnext]
      rw [tightHostStateAt_handle_eq dep lookahead c knobs w la n_p m_p.destination peer m_p.arrival obs st0 rfl,
        ite_eq_left hdest_p.symm]
      dsimp only [obs, toAlgObs]; rw [hdest_p, horig_p, hmsg_p]; rfl
    rw [hst1]; unfold stepHost stepReceived; dsimp only
    cases hp0 : assocGet (tightHostStateAt dep lookahead c knobs w la peer n_p).pend dep.sender none with
    | none =>
        simp only [Option.all_none, ↓reduceIte, assocGet_assocSet_self]
        have hrm_le : m_p.reached ≤ m_p.arrival := (hsync_p.inFlight_ping_good m_p hm_mem (rs s₁) hmsg_p).choose_spec.2.1
        exact ⟨rs s₁, rh m_p.reached, rfl, le_rfl, fun _ => (w.clock peer).strictMono.monotone hrm_le⟩
    | some xy =>
        simp only [Option.all_some]
        by_cases hlt : AlgScalar.lt xy.1 (rs s₁) = true
        · rw [ite_eq_left hlt, assocGet_assocSet_self]
          have hrm_le : m_p.reached ≤ m_p.arrival := (hsync_p.inFlight_ping_good m_p hm_mem (rs s₁) hmsg_p).choose_spec.2.1
          exact ⟨rs s₁, rh m_p.reached, rfl, le_rfl, fun _ => (w.clock peer).strictMono.monotone hrm_le⟩
        · rw [ite_eq_right hlt, hp0]
          have hge : rs s₁ ≤ xy.1 := not_lt.mp fun h => hlt (decide_eq_true h)
          refine ⟨xy.1, xy.2, rfl, hge, fun _ => ?_⟩
          obtain ⟨_, a20, _, hdue0, _, hr20⟩ := hsync_p.pend_good peer dep.sender xy.1 xy.2 hp0
          have ha_le : a20 ≤ m_p.arrival := by
            have h1 := dueFrom_le_of_mem_due' hdue0 (earliest_spec _ _ _ he_p).1
            change a20 ≤ (Option.map InFlight.arrival (σ.states w la n_p).inFlight[idx_p]?).getD 0 at h1
            rwa [hget_p] at h1
          exact hr20 ▸ (w.clock peer).strictMono.monotone ha_le
  -- Step 2: `pend` NEVER clears and its `t1` only strictly increases across ALL steps `j ≥ n_p + 1`!
  -- (Notice `stepTimer` does NOT clear `pend`! `pend` only ever updates on `.ping` with `t1_old < t1_new`!)
  have hmono_pend : ∀ j, n_p + 1 ≤ j →
      ∃ t1j t2j,
        assocGet (tightHostStateAt dep lookahead c knobs w la peer j).pend dep.sender none
          = some (t1j, t2j)
        ∧ rs s₁ ≤ t1j ∧ (t1j = rs s₁ → t2j ≤ rh m_p.arrival) := by
    intro j hj
    induction hj with
    | refl => exact hbase
    | @step j _ ih =>
        obtain ⟨t1j, t2j, hpj, hle1, heq1⟩ := ih
        set st := σ.states w la j
        have hkeep : (tightHostStateAt dep lookahead c knobs w la peer (j + 1)).pend
            = (tightHostStateAt dep lookahead c knobs w la peer j).pend →
            ∃ t1' t2', assocGet (tightHostStateAt dep lookahead c knobs w la peer (j + 1)).pend dep.sender none
              = some (t1', t2') ∧ rs s₁ ≤ t1' ∧ (t1' = rs s₁ → t2' ≤ rh m_p.arrival) := fun hpe => by
          rw [hpe]; exact ⟨t1j, t2j, hpj, hle1, heq1⟩
        cases he : earliest (st.toState.key w) st.toState.due with
        | none =>
            exact hkeep (by
              have hs : σ.states w la (j + 1) = st := by
                change st.step σ w la = _; unfold CodedState.step; rw [he]
              unfold tightHostStateAt; rw [hs])
        | some ev =>
            cases ev with
            | handed b =>
                exact hkeep (by
                  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                    .handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)
                  have hnext : σ.states w la (j + 1) = { st.handle σ w la dep.sender (w.source.handed b) obs with handedNext := b + 1 } := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
                  have h1 : tightHostStateAt dep lookahead c knobs w la peer (j + 1)
                      = if peer = dep.sender then
                          (stepHost cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender j)
                            ⟨(w.clock dep.sender).read (w.source.handed b), toAlgObs obs⟩).1
                        else tightHostStateAt dep lookahead c knobs w la peer j := by
                    unfold tightHostStateAt; rw [hnext]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la j dep.sender peer
                      (w.source.handed b) obs st rfl
                  rw [h1]; by_cases hEq : peer = dep.sender
                  · subst hEq; rw [ite_eq_left rfl]; rfl
                  · rw [ite_eq_right hEq])
            | asked r b =>
                exact hkeep (by
                  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                    .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
                  have hnext : σ.states w la (j + 1) = { st.handle σ w la (dep.host r) ((w.speaker r).asked b) obs with askedNext := Function.update st.askedNext r (b + 1) } := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
                  have h1 : tightHostStateAt dep lookahead c knobs w la peer (j + 1)
                      = if peer = dep.host r then
                          (stepHost cfg tp (dep.host r) (tightHostStateAt dep lookahead c knobs w la (dep.host r) j)
                            ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b), toAlgObs obs⟩).1
                        else tightHostStateAt dep lookahead c knobs w la peer j := by
                    unfold tightHostStateAt; rw [hnext]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la j (dep.host r) peer
                      ((w.speaker r).asked b) obs st rfl
                  rw [h1]; by_cases hEq : peer = dep.host r
                  · subst hEq; rw [ite_eq_left rfl]; rfl
                  · rw [ite_eq_right hEq])
            | timer idx =>
                cases hget : st.timers[idx]? with
                | none =>
                    exact hkeep (by
                      have hs : σ.states w la (j + 1) = st := by
                        change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]
                      unfold tightHostStateAt; rw [hs])
                | some tm0 =>
                    exact hkeep (by
                      set st0 : CodedState H R (AlgMsg H R ℝ) := { st with timers := st.timers.eraseIdx idx }
                      have hnext : σ.states w la (j + 1) = st0.handle σ w la tm0.host tm0.time .timer := by
                        change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hget]
                      have h1 : tightHostStateAt dep lookahead c knobs w la peer (j + 1)
                          = if peer = tm0.host then
                              (stepHost cfg tp tm0.host (tightHostStateAt dep lookahead c knobs w la tm0.host j)
                                ⟨(w.clock tm0.host).read tm0.time, toAlgObs .timer⟩).1
                            else tightHostStateAt dep lookahead c knobs w la peer j := by
                        unfold tightHostStateAt; rw [hnext]
                        exact tightHostStateAt_handle_eq dep lookahead c knobs w la j tm0.host peer
                          tm0.time .timer st0 rfl
                      rw [h1]; by_cases hEq : peer = tm0.host
                      · subst hEq; rw [ite_eq_left rfl]; unfold stepHost; dsimp only [toAlgObs]
                        unfold stepTimer; dsimp only; split_ifs <;> rfl
                      · rw [ite_eq_right hEq])
            | arrival idx =>
                cases hget : st.inFlight[idx]? with
                | none =>
                    exact hkeep (by
                      have hs : σ.states w la (j + 1) = st := by
                        change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]
                      unfold tightHostStateAt; rw [hs])
                | some m0 =>
                    have hnext : σ.states w la (j + 1) =
                        ({ st with inFlight := st.inFlight.eraseIdx idx }).handle σ w la
                          m0.destination m0.arrival
                          (.received m0.origin m0.contents (st.brought m0)
                            ((w.clock m0.destination).read m0.reached)) := by
                      change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hget]
                    have hst_j1 : tightHostStateAt dep lookahead c knobs w la peer (j + 1)
                        = if peer = m0.destination then
                            (stepHost cfg tp m0.destination
                              (tightHostStateAt dep lookahead c knobs w la m0.destination j)
                              ⟨(w.clock m0.destination).read m0.arrival,
                               toAlgObs (.received m0.origin m0.contents (st.brought m0)
                                 ((w.clock m0.destination).read m0.reached))⟩).1
                          else tightHostStateAt dep lookahead c knobs w la peer j := by
                      unfold tightHostStateAt; rw [hnext]
                      exact tightHostStateAt_handle_eq dep lookahead c knobs w la j _ _ _ _ _ rfl
                    by_cases hdst : peer = m0.destination
                    · rw [hst_j1, ite_eq_left hdst]
                      unfold stepHost; dsimp only [toAlgObs]
                      cases hcm : m0.contents.1 with
                      | ping t1' =>
                          unfold stepReceived; dsimp only
                          subst hdst
                          by_cases hor : m0.origin = dep.sender
                          · rw [hor, hpj]; simp only [Option.all_some]
                            by_cases hlt : AlgScalar.lt t1j t1' = true
                            · rw [ite_eq_left hlt]; dsimp only; rw [assocGet_assocSet_self]
                              have hlt' : t1j < t1' := of_decide_eq_true hlt
                              exact ⟨t1', _, rfl, by linarith, fun h => by linarith⟩
                            · rw [ite_eq_right hlt]; dsimp only; rw [hpj]; exact ⟨t1j, t2j, rfl, hle1, heq1⟩
                          · split_ifs
                            · dsimp only; rw [assocGet_assocSet_ne _ hor, hpj]; exact ⟨t1j, t2j, rfl, hle1, heq1⟩
                            · dsimp only; rw [hpj]; exact ⟨t1j, t2j, rfl, hle1, heq1⟩
                      | pong _ _ _ | sync _ | audio _ _ _ _ _ _ | feedback _ _ _ =>
                          have hpe := stepReceived_pend_eq_of_nonPing cfg tp m0.destination
                            (tightHostStateAt dep lookahead c knobs w la m0.destination j)
                            ((w.clock m0.destination).read m0.arrival) m0.origin m0.contents.1
                            ((st.brought m0).sort (· ≤ ·)) ((w.clock m0.destination).read m0.reached)
                            (by intro t1 hc; rw [hcm] at hc; cases hc)
                          rw [← hcm, hpe, ← hdst]
                          exact ⟨t1j, t2j, hpj, hle1, heq1⟩
                    · exact hkeep (by rw [hst_j1, ite_eq_right hdst])
  -- Step 3: Instantiate at `k_b` and apply the 2-case cancellation!
  obtain ⟨t1', t2', hpk, hle1, heq1⟩ := hmono_pend k_b hkb_ge
  have hsync_k := tightSyncInv_run dep lookahead c hk p la k_b
  obtain ⟨s₁', a₂', h12', hdue', hr1', hr2'⟩ := hsync_k.pend_good peer dep.sender t1' t2' hpk
  change rs s₁' = t1' at hr1'
  change rh a₂' = t2' at hr2'
  have hs1_le : s₁ ≤ s₁' := (w.clock dep.sender).strictMono.le_iff_le.mp (by
    change rs s₁ ≤ rs s₁'; rw [hr1']; exact hle1)
  have ha2_le : a₂' ≤ σ.eventTime w la k_b := dueFrom_le_eventTime' hdue'
  refine ⟨s₁', a₂', by rw [hr1', hr2']; exact hpk, hs1_le, h12', ha2_le, ?_⟩
  rcases eq_or_lt_of_le (hr1' ▸ hle1) with heq | hlt
  · have h2 := heq1 (hr1'.symm.trans heq.symm)
    rw [hr1', hr2']; linarith
  · -- `rs s₁ < rs s₁'`: BOTH are timer readings of `dep.sender` at step `k_b`, so by `TightTimerInv`,
    -- `rs s₁ + tp.tick ≤ rs s₁'`, cancelling `+ tp.tick` in `hs3_read`!
    obtain ⟨e1, he1m, he1t, he1r⟩ := (pingIsTimerInv_run dep lookahead c knobs p la n_p).1
      m_p hm_mem horig_p (rs s₁) hmsg_p
    obtain ⟨e2, he2m, he2t, he2r⟩ := (pingIsTimerInv_run dep lookahead c knobs p la k_b).2
      peer t1' t2' hpk
    have he1_kb : e1 ∈ (σ.states w la k_b).views dep.sender := by
      -- Views only grow with steps!
      have hstep_sub : ∀ m, ∀ e ∈ (σ.states w la m).views dep.sender,
          e ∈ (σ.states w la (m + 1)).views dep.sender := fun m e he => by
        have h1 : ∀ h' t' obs' (st0 : CodedState H R (AlgMsg H R ℝ)),
            st0.views = (σ.states w la m).views →
            e ∈ (st0.handle σ w la h' t' obs').views dep.sender := fun h' t' obs' st0 hv => by
          unfold CodedState.handle; dsimp only
          rw [tTimerAliveInv_handle.sendAll_views_eq]; unfold CodedState.observe; dsimp only
          by_cases hEq : dep.sender = h'
          · subst hEq; rw [Function.update_self, hv]; exact List.mem_append_left _ he
          · rw [Function.update_of_ne hEq, hv]; exact he
        change e ∈ ((σ.states w la m).step σ w la).views dep.sender
        unfold CodedState.step
        cases earliest ((σ.states w la m).toState.key w) (σ.states w la m).toState.due with
        | none => exact he
        | some ev =>
            cases ev with
            | handed _ => exact h1 _ _ _ _ rfl
            | asked _ _ => exact h1 _ _ _ _ rfl
            | arrival idx =>
                dsimp only
                cases (σ.states w la m).inFlight[idx]? with
                | none => exact he
                | some _ => exact h1 _ _ _ _ rfl
            | timer idx =>
                dsimp only
                cases (σ.states w la m).timers[idx]? with
                | none => exact he
                | some _ => exact h1 _ _ _ _ rfl
      have hsub_all : ∀ a b, a ≤ b → ∀ e ∈ (σ.states w la a).views dep.sender,
          e ∈ (σ.states w la b).views dep.sender := by
        intro a b hab
        induction hab with
        | refl => exact fun _ h => h
        | step _ ih => exact fun e he => hstep_sub _ e (ih e he)
      exact hsub_all n_p k_b (by omega) e1 he1m
    have hpw := (tTimerInv_run dep lookahead c hk.syncUpdatePeriod_pos w la dep.sender k_b).2.1
    have hgap : rs s₁ + tp.tick ≤ rs s₁' := by
      have h1f : e1 ∈ ((σ.states w la k_b).views dep.sender).filter isTimerEvent :=
        List.mem_filter.mpr ⟨he1_kb, he1t⟩
      have h2f : e2 ∈ ((σ.states w la k_b).views dep.sender).filter isTimerEvent :=
        List.mem_filter.mpr ⟨he2m, he2t⟩
      have hpair_or : ∀ {α : Type} {R : α → α → Prop} {l : List α},
          l.Pairwise R → ∀ {x y}, x ∈ l → y ∈ l → x = y ∨ R x y ∨ R y x := by
        intro _ _ l hp
        induction hp with
        | nil => intro _ _ hx; cases hx
        | @cons a rest ha _ ih =>
            intro x y hx hy
            rcases List.mem_cons.mp hx with rfl | hxr <;> rcases List.mem_cons.mp hy with rfl | hyr
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (ha y hyr))
            · exact Or.inr (Or.inr (ha x hxr))
            · exact ih hxr hyr
      have htick_pos : 0 < tp.tick := tightParams_tick_pos dep lookahead c hk.syncUpdatePeriod_pos
      rcases hpair_or hpw h1f h2f with heq_e | h12_e | h21_e
      · exfalso; rw [heq_e, he2r] at he1r; rw [hr1'] at hlt; linarith
      · rw [he1r, he2r] at h12_e; linarith
      · exfalso; rw [he1r, he2r] at h21_e; linarith
    have ha2_rh : rh a₂' ≤ rh (σ.eventTime w la k_b) := (w.clock peer).strictMono.monotone ha2_le
    linarith
where
  dueFrom_le_eventTime' {Msg : Type} {σ : CodedSolution H R Msg} {w : World H R} {la : ℕ+}
      {k : ℕ} {t_c : Time} (hdue : (σ.states w la k).toState.DueFrom w t_c) :
      t_c ≤ σ.eventTime w la k := by
    unfold CodedSolution.eventTime
    cases he : earliest ((σ.states w la k).toState.key w) (σ.states w la k).toState.due with
    | none =>
        have hmem : Due.handed (σ.states w la k).handedNext ∈ (σ.states w la k).toState.due := by
          simp [State.due]
        cases hd : (σ.states w la k).toState.due with
        | nil => rw [hd] at hmem; cases hmem
        | cons a tl => exact False.elim (earliest_ne_none _ a tl (hd ▸ he))
    | some e =>
        exact dueFrom_le_of_mem_due' hdue (earliest_spec _ _ _ he).1

/-- Exact deterministic packet-index offset of the first message to `dst` satisfying `pred` in
`sends` (independent of `w.network.deliver`, hence 100% causally predictable!). -/
def firstSendOffset {Msg : Type} (dst : H) (pred : Msg → Bool) :
    List (H × Msg × CodedSend) → Option ℕ
  | [] => none
  | x :: rest =>
      if x.1 = dst ∧ pred x.2.1 = true then some 0
      else (firstSendOffset dst pred rest).map fun k => if x.1 = dst then k + 1 else k

/-- Helper: `sendAll` preserves monotonicity of `sentCount` and places the message at exact
predictable index `st.sentCount h dst + d` (where `firstSendOffset dst pred sends = some d`)
into `inFlight` whenever `w.network.deliver h dst t (st.sentCount h dst + d) = some a`. -/
theorem firstSendOffset_sendAll_spec {Msg : Type} (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg)
    (dst : H) (pred : Msg → Bool)
    (hex : ∃ x ∈ sends, x.1 = dst ∧ pred x.2.1 = true) :
    ∃ d msg cs,
      firstSendOffset dst pred sends = some d
      ∧ (dst, msg, cs) ∈ sends
      ∧ pred msg = true
      ∧ st.sentCount h dst + d < (st.sendAll w h t held sends).sentCount h dst
      ∧ ∀ a, w.network.deliver h dst t (st.sentCount h dst + d) = some a →
          ⟨a, w.network.reach h dst t (st.sentCount h dst + d), h, dst,
              (msg, cs.authorize held), (cs.authorize held).rawFrames⟩
            ∈ (st.sendAll w h t held sends).inFlight := by
  have hsc_mono : ∀ (ss : List (H × Msg × CodedSend)) (st0 : CodedState H R Msg),
      st0.sentCount h dst ≤ (st0.sendAll w h t held ss).sentCount h dst := by
    intro ss
    induction ss with
    | nil => intro _; exact le_rfl
    | cons x rest ih =>
        intro st0
        refine le_trans ?_ (ih _)
        unfold CodedState.send; dsimp only
        by_cases hEq : dst = x.1
        · subst hEq; simp
        · rw [Function.update_self, Function.update_of_ne hEq]
  induction sends generalizing st with
  | nil => obtain ⟨_, hm, _⟩ := hex; cases hm
  | cons x rest ih =>
      by_cases hit : x.1 = dst ∧ pred x.2.1 = true
      · refine ⟨0, x.2.1, x.2.2, ?_, ?_, hit.2, ?_, fun a ha => ?_⟩
        · unfold firstSendOffset; rw [ite_eq_left hit]
        · obtain ⟨rfl, _⟩ := hit; exact List.mem_cons_self ..
        · obtain ⟨rfl, _⟩ := hit
          have h1 : st.sentCount h x.1 + 1
              = (st.send w h t x.1 x.2.1 (x.2.2.authorize held)).sentCount h x.1 := by
            unfold CodedState.send; simp
          rw [Nat.add_zero]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (h1.le.trans (hsc_mono rest _))
        · obtain ⟨rfl, _⟩ := hit
          rw [Nat.add_zero] at ha ⊢
          dsimp only [CodedState.sendAll, List.foldl_cons]
          apply mem_sendAll_inFlight_of_mem
          unfold CodedState.send; dsimp only; rw [ha]
          exact List.mem_append_right _ (List.mem_singleton_self _)
      · have hex_rest : ∃ y ∈ rest, y.1 = dst ∧ pred y.2.1 = true := by
          obtain ⟨y, hy, hy1, hy2⟩ := hex
          rcases List.mem_cons.mp hy with rfl | htl
          · exact absurd ⟨hy1, hy2⟩ hit
          · exact ⟨y, htl, hy1, hy2⟩
        set st1 := st.send w h t x.1 x.2.1 (x.2.2.authorize held)
        obtain ⟨d, msg, cs, hfo, hmem, hpr, hlt, hdel⟩ := ih st1 hex_rest
        have hsc1 : st1.sentCount h dst = st.sentCount h dst + (if x.1 = dst then 1 else 0) := by
          dsimp only [st1]; unfold CodedState.send; dsimp only
          by_cases hEq : x.1 = dst
          · subst hEq; simp
          · rw [ite_eq_right hEq, Nat.add_zero, Function.update_self, Function.update_of_ne (Ne.symm hEq)]
            rfl
        refine ⟨if x.1 = dst then d + 1 else d, msg, cs, ?_, List.mem_cons_of_mem _ hmem, hpr, ?_, ?_⟩
        · unfold firstSendOffset; rw [ite_eq_right hit, hfo]; rfl
        · have heq : st.sentCount h dst + (if x.1 = dst then d + 1 else d) = st1.sentCount h dst + d := by
            rw [hsc1]; split_ifs <;> omega
          rw [heq]; exact hlt
        · intro a ha
          have heq : st.sentCount h dst + (if x.1 = dst then d + 1 else d) = st1.sentCount h dst + d := by
            rw [hsc1]; split_ifs <;> omega
          rw [heq] at ha ⊢; exact hdel a ha

/-- Predicate recognizing `.ping` and `.pong` messages in `firstSendOffset`. -/
def isPingMsg : AlgMsg H R ℝ → Bool
  | .ping _ => true
  | _ => false

def isPongMsg : AlgMsg H R ℝ → Bool
  | .pong _ _ _ => true
  | _ => false

/-- An arrival takes precedence over every timer at equal true time.
Consequently any timer fired while this packet is pending must
strictly precede its arrival, also when two event times coincide. -/
private theorem timer_before_pending (σ : CodedSolution H R (AlgMsg H R ℝ)) (w : World H R)
    (la : ℕ+) (j i : ℕ) (m : InFlight H (AlgMsg H R ℝ × CodedSend))
    (hm : m ∈ (σ.states w la j).inFlight)
    (he : earliest ((σ.states w la j).toState.key w) (σ.states w la j).toState.due =
      some (.timer i)) : σ.eventTime w la j < m.arrival := by
  let st := σ.states w la j
  obtain ⟨a,ha,hm⟩ := List.mem_iff_getElem.mp hm
  have hp : st.toState.inFlight[a]? = some m := (List.getElem?_eq_getElem ha).trans (congrArg some hm)
  have hd : Due.arrival a ∈ st.toState.due := List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩))
  have h := (earliest_spec_lex _ _ _ he).2 _ hd
  rw [CodedSolution.eventTime,he]
  change (st.toState.key w (.timer i)).1 < _
  rcases h with ht | ⟨_,hr⟩
  · suffices (st.toState.key w (.arrival a)).1 = m.arrival from ht.trans_eq this
    simp only [State.key,hp,Option.map_some,Option.getD_some]
  change 1 + R + (R + 2) + i ≤
    1 + R + (st.toState.inFlight[a]?.map fun t => w.hostIndex t.origin).getD 0 at hr
  rw [hp] at hr
  have := w.hostIndex_le m.origin
  simp only [Option.map_some, Option.getD_some] at hr
  omega

/-- All earlier firings on the responding host were before receipt.
The ping itself may have been superseded by a more recent one. -/
def firstReplyTimer (σ : CodedSolution H R (AlgMsg H R ℝ)) (w : World H R) (la : ℕ+)
    (peer : H) (k j : ℕ) (a : Time) : Prop :=
  ∀ l, k < l → l < j → ∀ i tm,
    earliest ((σ.states w la l).toState.key w) (σ.states w la l).toState.due = some (.timer i) →
    (σ.states w la l).timers[i]? = some tm → tm.host = peer → σ.eventTime w la l < a

/-- **Master deterministic ping-pong round-trip liveness theorem (`ping_pong_roundTrip_validPongAt`):**
when `2 < tp.pingMsgs`, `peer ≠ dep.sender`, and a sender timer fires at step `k_f` (`tm_f.time`):
1. The exact predictable ping index `q_f = sentCount k_f + d_f` (via `firstSendOffset peer isPingMsg`)
   is sent from `dep.sender` to `peer`.
2. If ping `q_f` is delivered at `a₂_arr`, then `peer`'s next timer fires at step `k_b ≥ k_f + 1`
   at `tm_b.time ∈ [a₂_arr, a₂_arr + exp κ * tp.tick]` with `rh tm_b.time ≤ rh a₂_arr + tp.tick`,
   sending a `.pong` at exact predictable index `q_b = sentCount k_b + d_b` (via
   `firstSendOffset dep.sender isPongMsg`).
3. If the pong meets the lag, window and RTT bounds,
   then some step `k_arr` satisfies `ValidPongAt` at `t_ev` with exact zero-penalty overwrite
   cancellation `rh a₂* - rs s₁* ≤ rh a₂_arr - rs tm_f.time`! -/
theorem ping_pong_roundTrip_validPongAt [pop : WorldPrior ℝ] [TimingSupport pop] [Fintype H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (hping : 2 < (tightParamsOfDeployment dep lookahead c knobs).pingMsgs)
    (p : UnifiedSpace H R) (la : ℕ+) (peer : H)
    (hpeer_mem : peer ∈ (AlgConfig.ofDeployment dep).hosts) (hpeer : peer ≠ dep.sender)
    (k_f idx_f : ℕ) (tm_f : Timer H)
    (he_f : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la k_f).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la k_f).toState.due
      = some (.timer idx_f))
    (hget_f : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
        k_f).timers[idx_f]? = some tm_f)
    (hhost_f : tm_f.host = dep.sender) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let rs := (w.clock dep.sender).read
    let rh := (w.clock peer).read
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let sends_f := (σ dep.sender ((σ.states w la k_f).views dep.sender
      ++ [⟨rs tm_f.time, .timer⟩])).sends
    ∃ d_f,
      firstSendOffset peer isPingMsg sends_f = some d_f
      ∧ (σ.states w la k_f).sentCount dep.sender peer + d_f
          < (σ.states w la (k_f + 1)).sentCount dep.sender peer
      ∧ ∀ a₂_arr : Time,
          w.network.deliver dep.sender peer tm_f.time
            ((σ.states w la k_f).sentCount dep.sender peer + d_f) = some a₂_arr →
          ∃ k_b idx_b tm_b d_b,
            k_f + 1 ≤ k_b
            ∧ earliest ((σ.states w la k_b).toState.key w) (σ.states w la k_b).toState.due
                = some (.timer idx_b)
            ∧ (σ.states w la k_b).timers[idx_b]? = some tm_b
            ∧ tm_b.host = peer
            ∧ firstReplyTimer σ w la peer k_f k_b a₂_arr
            ∧ a₂_arr ≤ tm_b.time
            ∧ rh tm_b.time ≤ rh a₂_arr + tp.tick
            ∧ tm_b.time ≤ a₂_arr + Real.exp maxClockLogRate * tp.tick
            ∧ firstSendOffset dep.sender isPongMsg
                (σ peer ((σ.states w la k_b).views peer ++ [⟨rh tm_b.time, .timer⟩])).sends
                = some d_b
            ∧ (σ.states w la k_b).sentCount peer dep.sender + d_b
                < (σ.states w la (k_b + 1)).sentCount peer dep.sender
            ∧ ∀ t_ev : Time,
                w.network.deliver peer dep.sender tm_b.time
                  ((σ.states w la k_b).sentCount peer dep.sender + d_b) = some t_ev →
                Real.exp maxClockLogRate * (a₂_arr - tm_f.time) + tp.tick ≤ knobs.maxReplyLag →
                Real.exp maxClockLogRate * (t_ev - tm_f.time) ≤ (1 / 4) * knobs.syncWin →
                (rh a₂_arr - rs tm_f.time)
                    + (rs (w.network.reach peer dep.sender tm_b.time
                        ((σ.states w la k_b).sentCount peer dep.sender + d_b)) - rh tm_b.time)
                    ≤ 2 * knobs.maxLat →
                ∃ k_arr s₁' a₂',
                  ValidPongAt dep lookahead c knobs p la peer k_arr t_ev s₁' a₂' tm_b.time
                    (w.network.reach peer dep.sender tm_b.time
                      ((σ.states w la k_b).sentCount peer dep.sender + d_b))
                  ∧ tm_f.time ≤ s₁'
                  ∧ rh a₂' - rs s₁' ≤ rh a₂_arr - rs tm_f.time := by
  intro σ w rs rh tp sends_f
  set cfg := AlgConfig.ofDeployment dep
  have hupd := hk.syncUpdatePeriod_pos
  set st_f := σ.states w la k_f
  set st0_f : CodedState H R (AlgMsg H R ℝ) := { st_f with timers := st_f.timers.eraseIdx idx_f }
  have hnext_f : σ.states w la (k_f + 1) = st0_f.handle σ w la dep.sender tm_f.time .timer := by
    change st_f.step σ w la = _; unfold CodedState.step; rw [he_f]; dsimp only; rw [hget_f]; dsimp only; rw [hhost_f]
  have hmem_sends_f : (peer, AlgMsg.ping (rs tm_f.time),
      codedSendOf (DerivedParams.fecKPos tp) cfg.capBlock none) ∈ sends_f := by
    exact coded_ping_at_sender_timer dep lookahead c hupd hping p la k_f idx_f tm_f hget_f
      hhost_f peer hpeer_mem hpeer
  obtain ⟨d_f, msg_f, cs_f, hfo_f, hmem_f, his_ping_f, hlt_f, hinf_f⟩ :=
    firstSendOffset_sendAll_spec w dep.sender tm_f.time
      (st0_f.held dep.sender ∪ Observation.frames .timer) sends_f
      (st0_f.observe w dep.sender tm_f.time .timer) peer isPingMsg
      ⟨_, hmem_sends_f, rfl, rfl⟩
  -- Every `.ping` sent by `stepTimer` on `dep.sender` carries `rs tm_f.time`!
  have hmsg_f_eq : msg_f = AlgMsg.ping (rs tm_f.time) := by
    dsimp only [sends_f, σ] at hmem_f; rw [unifiedTightSolution_append] at hmem_f
    simp only [AlgAction.toCodedAction, List.mem_map] at hmem_f
    obtain ⟨⟨d0, m0, s0⟩, hsm0, heq0⟩ := hmem_f
    injection heq0 with _ hrest; injection hrest with hm0 _; subst hm0
    have hcand := gateOutbound_mem' hsm0
    dsimp only [toAlgEvent, toAlgObs] at hcand
    have ha0 : (stepTimer cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender k_f)
        (rs tm_f.time)).audio = [] := by unfold stepTimer; dsimp only; split_ifs <;> rfl
    have hca : (if dep.sender = cfg.sender then (stepTimer cfg tp dep.sender
          (tightHostStateAt dep lookahead c knobs w la dep.sender k_f) (rs tm_f.time)).audio
        else []).map (fun a => (a.1, a.2.1, some a.2.2)) = [] := by rw [ha0]; split_ifs <;> rfl
    change _ ∈ (if dep.sender = cfg.sender then (stepTimer cfg tp dep.sender
          (tightHostStateAt dep lookahead c knobs w la dep.sender k_f) (rs tm_f.time)).audio
        else []).map (fun a => (a.1, a.2.1, some a.2.2))
        ++ (stepTimer cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender k_f)
          (rs tm_f.time)).ctrl.map (fun c => (c.1, c.2, none)) at hcand
    rw [hca, List.nil_append, List.mem_map] at hcand
    obtain ⟨⟨d1, m1⟩, hdm1, heq1⟩ := hcand
    injection heq1 with _ hrest1; injection hrest1 with hm1 _; subst hm1
    unfold stepTimer at hdm1; dsimp only at hdm1
    rw [ite_eq_left (show dep.sender = cfg.sender from rfl)] at hdm1
    simp only [List.mem_append] at hdm1
    rcases hdm1 with (hpg | hsy) | hpo
    · rw [List.mem_map] at hpg; obtain ⟨_, _, h2⟩ := hpg
      injection h2 with _ hm2; exact hm2.symm
    · rw [List.mem_map] at hsy; obtain ⟨_, _, h2⟩ := hsy
      injection h2 with _ hm2; rw [← hm2] at his_ping_f; cases his_ping_f
    · rw [List.mem_filterMap] at hpo; obtain ⟨d2, _, h2⟩ := hpo
      cases hp2 : assocGet _ d2 none with
      | none => rw [hp2] at h2; cases h2
      | some xy =>
          rw [hp2] at h2; simp only [Option.map_some, Option.some.injEq] at h2
          injection h2 with _ hm2; rw [← hm2] at his_ping_f; cases his_ping_f
  let obsT : Observation H R (AlgMsg H R ℝ × CodedSend) := .timer
  have hsc_f_eq : (st0_f.observe w dep.sender tm_f.time obsT).sentCount dep.sender peer
      = st_f.sentCount dep.sender peer := rfl
  have hsc_f1_eq : (σ.states w la (k_f + 1)).sentCount dep.sender peer
      = ((st0_f.observe w dep.sender tm_f.time obsT).sendAll w dep.sender tm_f.time
          (st0_f.held dep.sender ∪ obsT.frames) sends_f).sentCount dep.sender peer := by
    rw [hnext_f]; rfl
  rw [hsc_f_eq, ← hsc_f1_eq] at hlt_f
  refine ⟨d_f, hfo_f, hlt_f, fun a₂_arr hdel_f => ?_⟩
  set m_p : InFlight H (AlgMsg H R ℝ × CodedSend) :=
    ⟨a₂_arr, w.network.reach dep.sender peer tm_f.time (st_f.sentCount dep.sender peer + d_f),
      dep.sender, peer,
      (msg_f, cs_f.authorize (st0_f.held dep.sender ∪ obsT.frames)),
      (cs_f.authorize (st0_f.held dep.sender ∪ obsT.frames)).rawFrames⟩
  have hmp_mem : m_p ∈ (σ.states w la (k_f + 1)).inFlight := by
    rw [hnext_f]; unfold CodedState.handle; dsimp only
    exact hinf_f a₂_arr hdel_f
  obtain ⟨n_p, hnp_ge, hstay_p, idx_p, he_p, hget_p⟩ :=
    exists_step_arrival_of_mem_inFlight dep lookahead c hupd p la (k_f + 1) hmp_mem
  have hev_p : σ.eventTime w la n_p = a₂_arr := by
    unfold CodedSolution.eventTime; rw [he_p]; dsimp only [State.key, σ, w]
    rw [hget_p]; rfl
  have hviews_peer : (σ.states w la (n_p + 1)).views peer ≠ [] := by
    have hstep : σ.states w la (n_p + 1) =
        ({ σ.states w la n_p with inFlight := (σ.states w la n_p).inFlight.eraseIdx idx_p }).handle
          σ w la peer a₂_arr
          (.received dep.sender m_p.contents ((σ.states w la n_p).brought m_p) (rh m_p.reached)) := by
      change (σ.states w la n_p).step σ w la = _; unfold CodedState.step; rw [he_p]; dsimp only
      rw [hget_p]
    rw [hstep]; unfold CodedState.handle; dsimp only
    rw [sendAll_views_eq]; simp [CodedState.observe]
  obtain ⟨k_b, idx_b, tm_b, hkb_ge, he_b, hget_b, hhost_b, htb_ge, htb_rd, htb_tm, hfirst⟩ :=
    exists_next_host_timer_after_step dep lookahead c hupd p la n_p peer hviews_peer
  rw [hev_p] at htb_ge htb_rd htb_tm
  have hev_b : σ.eventTime w la k_b = tm_b.time := by
    unfold CodedSolution.eventTime; rw [he_b]; dsimp only [State.key, σ, w]
    rw [hget_b]; rfl
  obtain ⟨s₁', a₂', hpend_kb, hs1_le, h12', ha2_le, hfwd_cancel⟩ :=
    pend_after_ping_arrival_le dep lookahead c hk p la peer n_p idx_p k_b m_p tm_f.time
      he_p hget_p rfl rfl (by dsimp only [m_p]; exact hmsg_f_eq) hkb_ge (by rw [hev_b]; exact htb_rd)
  rw [hev_b] at ha2_le
  have hpong_admit := (gateOutbound_admits_ping_and_pong dep lookahead c hupd hping p la k_b idx_b
    tm_b hget_b).2 (by rw [hhost_b]; exact hpeer) (rs s₁', rh a₂') (by rw [hhost_b]; exact hpend_kb)
  dsimp only at hpong_admit
  set st_b := σ.states w la k_b
  set st0_b : CodedState H R (AlgMsg H R ℝ) := { st_b with timers := st_b.timers.eraseIdx idx_b }
  have hnext_b : σ.states w la (k_b + 1) = st0_b.handle σ w la peer tm_b.time .timer := by
    change st_b.step σ w la = _; unfold CodedState.step; rw [he_b]; dsimp only; rw [hget_b]; dsimp only; rw [hhost_b]
  set sends_b := (σ peer (st_b.views peer ++ [⟨rh tm_b.time, .timer⟩])).sends
  have hmem_sends_b : (dep.sender, AlgMsg.pong (rs s₁') (rh a₂') (rh tm_b.time),
      codedSendOf (DerivedParams.fecKPos tp) cfg.capBlock none) ∈ sends_b := by
    dsimp only [sends_b, σ]; rw [unifiedTightSolution_append]; simp only [AlgAction.toCodedAction, List.mem_map]
    refine ⟨(dep.sender, AlgMsg.pong (rs s₁') (rh a₂') (rh tm_b.time), none), ?_, rfl⟩
    rw [hhost_b] at hpong_admit
    simpa only [tightHostStateAt, toAlgEvent, toAlgObs, rs, rh] using hpong_admit
  obtain ⟨d_b, msg_b, cs_b, hfo_b, hmem_b, his_pong_b, hlt_b, hinf_b⟩ :=
    firstSendOffset_sendAll_spec w peer tm_b.time
      (st0_b.held peer ∪ obsT.frames) sends_b
      (st0_b.observe w peer tm_b.time obsT) dep.sender isPongMsg
      ⟨_, hmem_sends_b, rfl, rfl⟩
  -- Every `.pong` sent to `dep.sender` at step `k_b` carries `(rs s₁', rh a₂', rh tm_b.time)`!
  have hmsg_b_eq : msg_b = AlgMsg.pong (rs s₁') (rh a₂') (rh tm_b.time) := by
    dsimp only [sends_b, σ] at hmem_b; rw [unifiedTightSolution_append] at hmem_b
    simp only [AlgAction.toCodedAction, List.mem_map] at hmem_b
    obtain ⟨⟨d0, m0, s0⟩, hsm0, heq0⟩ := hmem_b
    injection heq0 with hd0 hrest; injection hrest with hm0 _; subst hd0; subst hm0
    have hcand := gateOutbound_mem' hsm0
    dsimp only [toAlgEvent, toAlgObs] at hcand
    have ha0 : (stepTimer cfg tp peer (tightHostStateAt dep lookahead c knobs w la peer k_b)
        (rh tm_b.time)).audio = [] := by unfold stepTimer; dsimp only; split_ifs <;> rfl
    have hca : (if peer = cfg.sender then (stepTimer cfg tp peer
          (tightHostStateAt dep lookahead c knobs w la peer k_b) (rh tm_b.time)).audio
        else []).map (fun a => (a.1, a.2.1, some a.2.2)) = [] := by rw [ha0]; split_ifs <;> rfl
    change _ ∈ (if peer = cfg.sender then (stepTimer cfg tp peer
          (tightHostStateAt dep lookahead c knobs w la peer k_b) (rh tm_b.time)).audio
        else []).map (fun a => (a.1, a.2.1, some a.2.2))
        ++ (stepTimer cfg tp peer (tightHostStateAt dep lookahead c knobs w la peer k_b)
          (rh tm_b.time)).ctrl.map (fun c => (c.1, c.2, none)) at hcand
    rw [hca, List.nil_append, List.mem_map] at hcand
    obtain ⟨⟨d1, m1⟩, hdm1, heq1⟩ := hcand
    injection heq1 with hd1 hrest1; injection hrest1 with hm1 _; subst hd1; subst hm1
    dsimp only at his_pong_b ⊢
    unfold stepTimer at hdm1; dsimp only at hdm1
    rw [ite_eq_right (show peer ≠ cfg.sender from hpeer)] at hdm1
    simp only [List.mem_append] at hdm1
    rcases hdm1 with (hpg | hfb) | hpo
    · rw [List.mem_map] at hpg; obtain ⟨_, _, h2⟩ := hpg
      injection h2 with _ hm2; rw [← hm2] at his_pong_b; cases his_pong_b
    · split_ifs at hfb
      · cases hfb
      · rw [List.mem_singleton] at hfb; injection hfb with _ hm2; rw [hm2] at his_pong_b; cases his_pong_b
    · rw [List.mem_filterMap] at hpo; obtain ⟨d2, _, h2⟩ := hpo
      cases hp2 : assocGet (tightHostStateAt dep lookahead c knobs w la peer k_b).pend d2 none with
      | none => rw [hp2] at h2; cases h2
      | some xy =>
          rw [hp2] at h2; simp only [Option.map_some, Option.some.injEq] at h2
          injection h2 with hd2 hm2; subst hd2; rw [hpend_kb] at hp2
          injection hp2 with hxy; subst hxy; exact hm2.symm
  have hsc_b_eq : (st0_b.observe w peer tm_b.time obsT).sentCount peer dep.sender
      = st_b.sentCount peer dep.sender := rfl
  have hsc_b1_eq : (σ.states w la (k_b + 1)).sentCount peer dep.sender
      = ((st0_b.observe w peer tm_b.time obsT).sendAll w peer tm_b.time
          (st0_b.held peer ∪ obsT.frames) sends_b).sentCount peer dep.sender := by
    rw [hnext_b]; rfl
  rw [hsc_b_eq, ← hsc_b1_eq] at hlt_b
  have hreply : firstReplyTimer σ w la peer k_f k_b a₂_arr := by
    intro l hl hl' i tm he ht hh
    rcases le_or_gt l n_p with hi|hi
    · exact timer_before_pending σ w la l i m_p (hstay_p l hl hi) he
    exact (hfirst l hi hl' i tm he ht hh).elim
  refine ⟨k_b, idx_b, tm_b, d_b, by omega, he_b, hget_b, hhost_b, hreply, htb_ge, htb_rd, htb_tm,
    hfo_b, hlt_b, fun t_ev hdel_b hlag_b hwin_b hrtt_b => ?_⟩
  set q_b := st_b.sentCount peer dep.sender + d_b
  set a₄ := w.network.reach peer dep.sender tm_b.time q_b
  set m_b : InFlight H (AlgMsg H R ℝ × CodedSend) :=
    ⟨t_ev, a₄, peer, dep.sender,
      (msg_b, cs_b.authorize (st0_b.held peer ∪ obsT.frames)),
      (cs_b.authorize (st0_b.held peer ∪ obsT.frames)).rawFrames⟩
  have hmb_mem : m_b ∈ (σ.states w la (k_b + 1)).inFlight := by
    rw [hnext_b]; unfold CodedState.handle; dsimp only
    exact hinf_b t_ev hdel_b
  obtain ⟨k_arr, _, _, idx_arr, he_arr, hget_arr⟩ :=
    exists_step_arrival_of_mem_inFlight dep lookahead c hupd p la (k_b + 1) hmb_mem
  have hreach_b := w.network.reach_mem peer dep.sender tm_b.time q_b t_ev hdel_b
  have hback : tm_b.time + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
        * PathSample.baseRtt (extractHyper p.1) peer dep.sender ≤ a₄ := by
    have h1 := s_add_baseFwd_le_reaches (extractHyper p.1) (extractDyn p.2) dep peer dep.sender tm_b.time q_b
    have htx := (PathSample.txNicBase_pos (extractHyper p.1) (extractDyn p.2) peer).le
    have hrx := (PathSample.rxNicBase_pos (extractHyper p.1) (extractDyn p.2) dep.sender).le
    change tm_b.time + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
        * PathSample.baseRtt (extractHyper p.1) peer dep.sender
      ≤ PathSample.reaches (extractHyper p.1) (extractDyn p.2) dep peer dep.sender tm_b.time q_b
    linarith
  have h34_b : tm_b.time + (1 - PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer)
      * PathSample.baseRtt (extractHyper p.1) dep.sender peer ≤ a₄ := by
    have hsp := baseSplit_add_symm_sc (extractHyper p.1) (extractDyn p.2) dep.sender peer
    have hbr := baseRtt_symm_sc (extractHyper p.1) peer dep.sender
    have hsp' : PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
        = 1 - PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer := by linarith
    rwa [hbr, hsp'] at hback
  have ha2_ge_s1 : tm_f.time ≤ a₂' := by
    have hsp := (PathSample.baseSplit_pos (extractHyper p.1) (extractDyn p.2) dep.sender peer).le
    have hbr := PathSample.baseRtt_nonneg (extractHyper p.1) dep.sender peer
    nlinarith
  -- The timer guarantee is already in the peer clock. Even if the
  -- original ping was replaced, the new timestamp is after its send.
  have hlag_real : rh tm_b.time - rh a₂' ≤
      Real.exp maxClockLogRate * (a₂_arr - tm_f.time) + tp.tick := by
    have hge : rh tm_f.time ≤ rh a₂' := (w.clock peer).strictMono.monotone ha2_ge_s1
    have hf := w.network.reach_mem _ _ _ _ _ hdel_f
    have harr := hf.1.le.trans hf.2
    have htick : rh tm_b.time ≤ rh a₂_arr + tp.tick := htb_rd
    have hbl : rh a₂_arr - rh tm_f.time ≤ Real.exp maxClockLogRate * (a₂_arr - tm_f.time) :=
      (unifiedWorld_clock_sub_bounds dep p peer harr).2
    linarith only [hge, htick, hbl]
  have hs1_le_a4 : s₁' ≤ a₄ := by
    have h1 : s₁' ≤ a₂' := by
      have hsp := (PathSample.baseSplit_pos (extractHyper p.1) (extractDyn p.2) dep.sender peer).le
      have hbr := PathSample.baseRtt_nonneg (extractHyper p.1) dep.sender peer
      nlinarith
    linarith [hreach_b.1]
  have hwin_real : rs t_ev - rs s₁' ≤ (1 / 4) * knobs.syncWin := by
    have hle1 : s₁' ≤ t_ev := hs1_le_a4.trans hreach_b.2
    have hbl := (unifiedWorld_clock_sub_bounds dep p dep.sender hle1).2
    have hdt : t_ev - s₁' ≤ t_ev - tm_f.time := by linarith
    have h1 := mul_le_mul_of_nonneg_left hdt (Real.exp_pos maxClockLogRate).le
    linarith
  have hrtt_min : minPongRtt (rh tm_b.time - rh a₂') ≤
      (rh a₂' - rs s₁') + (rs a₄ - rh tm_b.time) := by
    have hlo := singlePong_baseRtt_le dep p
      {knobs with maxReplyLag := rh tm_b.time - rh a₂'} peer h12' ha2_le hback le_rfl
    refine le_trans ?_ hlo
    rw [minPongRtt, maxClockLogRateK_eq]
    change (1 - Real.exp (maxClockLogRate + maxClockLogRate)) * (rh tm_b.time - rh a₂') ≤
      Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper p.1) dep.sender peer -
        (Real.exp (2 * maxClockLogRate) - 1) * (rh tm_b.time - rh a₂')
    rw [two_mul]
    linarith only [mul_nonneg (Real.exp_pos (-maxClockLogRate)).le
      (PathSample.baseRtt_nonneg (extractHyper p.1) dep.sender peer)]
  refine ⟨k_arr, s₁', a₂', ?_, hs1_le, hfwd_cancel⟩
  refine ⟨idx_arr, m_b, he_arr, hget_arr, rfl, rfl, rfl, rfl, hmsg_b_eq, h12', ha2_le, h34_b,
    hreach_b.2, sub_nonneg.mpr ((w.clock peer).strictMono.monotone ha2_le),
    hlag_real.trans hlag_b,
    (w.clock dep.sender).strictMono.monotone hs1_le_a4,
    (w.clock dep.sender).strictMono.monotone hreach_b.2, hwin_real, hrtt_min, by linarith⟩

end PingPongGateAndOverwrite

end Unisono.Solutions.Tight
