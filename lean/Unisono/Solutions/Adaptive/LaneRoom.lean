/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmArqLate
public import Unisono.Solutions.Adaptive.AlgorithmProbeRun
public import Unisono.Solutions.Adaptive.AlgorithmDeviceCalm

/-!
# Dedicated Lane-Room Bounds for the Adaptive Coded Algorithm

Discharges the budget-room conditions of `AlgorithmArqLate` and `AlgorithmProbeRun` directly from
`Algorithm`'s six dedicated lanes (`.ping`, `.pong`, `.report`, `.timerFeedback`, `.audioFresh`,
`.audioRetx`):

* **Section 1 — Timer-lane deterministic room (`.timerFeedback`, `.ping`, non-sender `.report`):**
  Every timer event on host `h` occurs on `p.tick`-spaced clock readings (`algo_timer_grid`), and
  `.timerFeedback` / `.ping` / non-sender `.report` are emitted solely at timer events. When
  `⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.fbMsgs`, `.timerFeedback` has room `1 0` at **every** timer
  event deterministically (`always_hasRoom_timerFeedback`), discharging `TimersCanAsk` once the
  receiver has handled its first playback request (`timersCanAsk_of_asked_zero`,
  `measure_not_canAsk_le_asked_zero`). Likewise `always_hasRoom_report_nonSender` discharges
  non-sender `.report` room deterministically whenever `countP * (⌊rateBound / tick⌋₊ + 1) ≤
  p.reportMsgs`.
* **Section 2 — Fresh-audio lane calm-window room (`.audioFresh`):**
  `.audioFresh` is emitted solely at `stepHanded` on `cfg.sender`: at most `freshSymCount p s`
  symbols per block, all costing `cfg.capBlock` frames (`runHost_log_sublist_audioFresh`). By
  monotonicity of `w.source.handed`, a single-point gap
  `(w.clock cfg.sender).read (w.source.handed (b' - M)) < now - cfg.rateBound` (or `b' < M`)
  guarantees room for `p.fecParities + 1` symbols (`hasRoom_audioFresh_of_handed_gap`), and
  discharges `CanSend` for a block that the capture device still has (`canSend_of_handed_gap`).
* **Section 3 — Retransmission audio lane room (`.audioRetx`):**
  Every `.audioRetx` log entry on `cfg.sender` costs `cfg.capBlock` frames
  (`runHost_log_audioRetx_cost`), reducing `.audioRetx` room directly to message count
  (`hasRoom_audioRetx_of_msg_le`). -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld

/-! ## Section 1 — Generic Gate-Log Sublist & Deterministic Timer-Lane Room -/

section TimerLanes

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Gate log sublist bound: folding `gateStep` over `cands` leaves `log l d` a sublist of the old
log followed by `(now, cost c.2.2)` for each candidate `c ∈ cands` on lane `l` to `d`. -/
theorem gate_log_sublist_of_cands {K : Type} [Field K] [LinearOrder K]
    (budget : Lane → ℕ × ℕ) (cost : Option (ℕ × ℕ) → ℕ) (window now : K) (l : Lane) (d : H) :
    ∀ (cands : List (H × Msg H R K × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ))),
      ((cands.foldl (gateStep budget cost window now) acc).1 l d).Sublist
        (acc.1 l d ++ (cands.filter fun c => decide (c.2.1.lane = l ∧ c.1 = d)).map
          fun c => (now, cost c.2.2))
  | [], acc => by simp
  | c :: cands, acc => by
    refine (gate_log_sublist_of_cands budget cost window now l d cands _).trans ?_
    by_cases hc : c.2.1.lane = l ∧ c.1 = d
    · rw [List.filter_cons_of_pos (by simpa using hc), List.map_cons, List.append_cons]
      refine List.Sublist.append ?_ (List.Sublist.refl _)
      obtain ⟨rfl, rfl⟩ := hc
      simp only [gateStep]
      split_ifs
      · simp only [Function.update_self]
        exact List.filter_sublist.append (List.Sublist.refl _)
      · simp only [Function.update_self]
        exact List.filter_sublist.trans (List.sublist_append_left _ _)
    · rw [List.filter_cons_of_neg (by simpa using hc)]
      refine List.Sublist.append ?_ (List.Sublist.refl _)
      have hne : ∀ new : List (K × ℕ), Function.update acc.1 c.2.1.lane
          (Function.update (acc.1 c.2.1.lane) c.1 new) l d = acc.1 l d := by
        intro new
        by_cases hl : l = c.2.1.lane
        · subst hl
          rw [Function.update_self, Function.update_of_ne fun h => hc ⟨rfl, h.symm⟩]
        · rw [Function.update_of_ne hl]
      simp only [gateStep]
      split_ifs <;> simp only [hne] <;> exact List.Sublist.refl _

/-- Every candidate emitted by `stepHost` at a non-`.timer` event has lane `≠ .timerFeedback`. -/
private theorem cands_no_timerFeedback_of_ne_timer (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (h : H) (st : HostState H R ℝ) (e : HostEvent H R ℝ) (hne : e.obs ≠ .timer) :
    ∀ c ∈ handlerCands cfg h (handlerOutcome cfg p h st e), c.2.1.lane ≠ .timerFeedback := by
  intro c hc
  unfold handlerCands at hc
  rcases List.mem_append.1 hc with hm | hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    by_cases hh : h = cfg.sender
    · rw [ite_eq_left hh] at ha
      subst hh
      unfold handlerOutcome at ha; dsimp only at ha
      generalize (if st.ticking = true then st else { st with epochStart := e.reading }) = st0 at ha
      cases ho : e.obs with
      | handed frames rep =>
        rw [ho] at ha; dsimp only at ha
        obtain ⟨dst, -, ha'⟩ := List.mem_flatMap.1
          (show a ∈ cfg.remotes.flatMap (handedSymbols cfg p st0 e.reading frames rep) from ha)
        unfold handedSymbols at ha'; dsimp only at ha'
        split_ifs at ha'
        · exact absurd ha' List.not_mem_nil
        · rcases List.mem_cons.1 ha' with rfl | h1
          · exact nofun
          · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h1; exact nofun
        · rw [List.mem_singleton.1 ha']; exact nofun
      | asked r outs rep => rw [ho] at ha; exact absurd ha List.not_mem_nil
      | timer => exact absurd ho hne
      | received orig contents br stamp =>
        rw [ho] at ha; dsimp only at ha
        cases contents with
        | feedback ep miss stats =>
          have ha' : a ∈ ((retransmissionQueue st0 orig miss).foldl
              (retransmissionStep cfg p st0 orig e.reading) ([], st0.lastRetx orig)).1 := by
            unfold stepReceived at ha; dsimp only at ha; rw [ite_eq_left rfl] at ha
            have hrf := receiveFeedback_audio cfg p orig
              { st0 with held := addHeld p.cacheCap st0.held br } e.reading ep miss stats
            rw [hrf] at ha
            split_ifs at ha
            · exact ha
            · exact absurd ha List.not_mem_nil
          have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
              (∀ y ∈ acc.1, y.2.1.lane ≠ .timerFeedback) →
              ∀ y ∈ (q.foldl (retransmissionStep cfg p
                { st0 with held := addHeld p.cacheCap st0.held br } orig e.reading) acc).1,
                y.2.1.lane ≠ .timerFeedback := by
            intro q; induction q with
            | nil => intro acc hacc; exact hacc
            | cons s q ih =>
              intro acc hacc
              rw [List.foldl_cons]
              refine ih _ fun y hy => ?_
              unfold retransmissionStep at hy
              split_ifs at hy
              · split at hy
                · rcases List.mem_append.1 hy with h1 | h1
                  · exact hacc y h1
                  · rw [List.mem_singleton.1 h1]; exact nofun
                · exact hacc y hy
              · exact hacc y hy
          exact haux _ ([], st0.lastRetx orig) (fun _ h => absurd h List.not_mem_nil) a ha'
        | ping _ => exact absurd ha List.not_mem_nil
        | pong _ _ _ => exact absurd ha List.not_mem_nil
        | edgeReport _ _ =>
          unfold stepReceived at ha; dsimp only at ha
          split_ifs at ha <;> exact absurd ha List.not_mem_nil
        | sync _ => exact absurd ha List.not_mem_nil
        | audio _ _ _ _ _ _ =>
          unfold stepReceived at ha; dsimp only at ha
          split_ifs at ha <;> exact absurd ha List.not_mem_nil
    · rw [ite_eq_right hh] at ha; exact absurd ha List.not_mem_nil
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    unfold handlerOutcome at hx; dsimp only at hx
    generalize (if st.ticking then st else { st with epochStart := e.reading }) = st0 at hx
    cases ho : e.obs with
    | handed _ _ => rw [ho] at hx; exact absurd hx List.not_mem_nil
    | asked _ _ _ => rw [ho] at hx; exact absurd hx List.not_mem_nil
    | timer => exact absurd ho hne
    | received orig contents br stamp =>
      rw [ho] at hx; unfold stepReceived at hx
      cases contents with
      | ping _ => exact absurd hx List.not_mem_nil
      | pong _ _ _ =>
        unfold receivePong at hx; dsimp only at hx
        by_cases hh : h = cfg.sender
        · simp only [hh, ↓reduceIte] at hx
          split at hx
          · dsimp only at hx; split_ifs at hx
            · rw [List.mem_singleton.1 hx]; exact nofun
            · exact absurd hx List.not_mem_nil
          · exact absurd hx List.not_mem_nil
        · simp only [hh, ↓reduceIte] at hx; exact absurd hx List.not_mem_nil
      | edgeReport _ _ => dsimp only at hx; split_ifs at hx <;> exact absurd hx List.not_mem_nil
      | sync _ => exact absurd hx List.not_mem_nil
      | audio seq first capRead tgt fresh info =>
        dsimp only at hx; split_ifs at hx
        · exact absurd hx List.not_mem_nil
        · dsimp only at hx
          rw [(receiveAudio_fields cfg p h _ e.reading seq first capRead tgt br).2.2.2] at hx
          exact absurd hx List.not_mem_nil
      | feedback _ _ _ => dsimp only at hx; split_ifs at hx <;> exact absurd hx List.not_mem_nil

/-- At a `.timer` event of host `h ≠ cfg.sender`, filtering `handlerCands` to `.timerFeedback` and
`cfg.sender` produces at most one entry (cost `0`). -/
private theorem filter_cands_timerFeedback_timer (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {h : H} (hh : h ≠ cfg.sender) (st : HostState H R ℝ) (now : ℝ) :
    ((handlerCands cfg h (handlerOutcome cfg p h st ⟨now, .timer⟩)).filter
        fun c => decide (c.2.1.lane = .timerFeedback ∧ c.1 = cfg.sender)).Sublist
      [(cfg.sender, Msg.feedback (if st.ticking then st else { st with epochStart := now }).epochId
        (if st.ticking then st else { st with epochStart := now }).missing
        ((cfg.speakersOn h).map fun r =>
          (r, (if st.ticking then st else { st with epochStart := now }).epochStats r)),
        none)] := by
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have ha : (if h = cfg.sender then (handlerOutcome cfg p h st ⟨now, .timer⟩).audio else [])
      = [] := ite_eq_right hh
  have hc : (handlerOutcome cfg p h st ⟨now, .timer⟩).ctrl
      = (cfg.peers h).map (fun d => (d, Msg.ping now))
        ++ (if st0.ready then (cfg.peers h).filterMap fun d =>
              if d = cfg.sender then none else (peerEdge p now (st0.probes d)).map fun e =>
                (cfg.sender, Msg.edgeReport d e)
            else [])
        ++ (if !((cfg.speakersOn h).any fun r => 0 < (st0.epochStats r).total)
              ∧ st0.missing.isEmpty then []
            else [(cfg.sender, Msg.feedback st0.epochId st0.missing
              ((cfg.speakersOn h).map fun r => (r, st0.epochStats r)))])
        ++ ((cfg.peers h).filterMap fun d => (st0.pend d).map fun x =>
              (d, Msg.pong x.1 x.2 now)) := by
    unfold handlerOutcome stepTimer; dsimp only; rw [← hst0, ite_eq_right hh]
  unfold handlerCands
  rw [ha, List.map_nil, List.nil_append, hc, List.map_append, List.map_append,
    List.map_append, List.filter_append, List.filter_append, List.filter_append]
  have h4 : (((cfg.peers h).filterMap fun d => (st0.pend d).map fun x =>
      (d, Msg.pong x.1 x.2 now)).map
      fun c : H × Msg H R ℝ => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
      (fun c => decide (c.2.1.lane = .timerFeedback ∧ c.1 = cfg.sender)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hy
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 hd
    simp [Msg.lane]
  have h1 : (((cfg.peers h).map (fun d => (d, Msg.ping now))).map
      fun c : H × Msg H R ℝ => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
      (fun c => decide (c.2.1.lane = .timerFeedback ∧ c.1 = cfg.sender)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
    simp [Msg.lane]
  have h2 : ((if st0.ready then (cfg.peers h).filterMap fun d =>
      if d = cfg.sender then none else (peerEdge p now (st0.probes d)).map fun e =>
        (cfg.sender, Msg.edgeReport d e)
      else []).map fun c : H × Msg H R ℝ => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
      (fun c => decide (c.2.1.lane = .timerFeedback ∧ c.1 = cfg.sender)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    split_ifs at hy
    · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hy
      split_ifs at hd
      obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hd
      simp [Msg.lane]
    · exact absurd hy List.not_mem_nil
  rw [h1, h2, h4, List.nil_append, List.nil_append, List.append_nil]
  split_ifs
  · simp
  · simp [Msg.lane]

/-- Every `.timerFeedback` log entry at host `h ≠ cfg.sender` comes from a `.timer` event in `view`,
with frame cost `0`. -/
theorem runHost_log_sublist_timerFeedback (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {h : H} (hh : h ≠ cfg.sender) (view : List (HostEvent H R ℝ)) :
    ((runHost Nat.floor Int.floor cfg p h view).log .timerFeedback cfg.sender).Sublist
      ((timerObsReadings view).map fun r => (r, 0)) := by
  induction view using List.reverseRecOn with
  | nil => simp [runHost, runHostStep, HostState.init, timerObsReadings]
  | append_singleton xs e ih =>
    have hstep : (runHost Nat.floor Int.floor cfg p h (xs ++ [e])).log
        = (stepHost Nat.floor Int.floor cfg p h (runHost Nat.floor Int.floor cfg p h xs) e).1.log :=
      by unfold runHost runHostStep; rw [List.foldl_concat]
    rw [hstep]
    have hlog := gate_log_sublist_of_cands (laneBudget cfg p) (sendCost cfg) cfg.rateBound
      e.reading .timerFeedback cfg.sender
      (handlerCands cfg h (handlerOutcome cfg p h (runHost Nat.floor Int.floor cfg p h xs) e))
      ((handlerOutcome cfg p h (runHost Nat.floor Int.floor cfg p h xs) e).state.log, [])
    rw [handlerOutcome_log cfg p h] at hlog
    have heq : (stepHost Nat.floor Int.floor cfg p h
        (runHost Nat.floor Int.floor cfg p h xs) e).1.log .timerFeedback cfg.sender
        = ((handlerCands cfg h (handlerOutcome cfg p h
            (runHost Nat.floor Int.floor cfg p h xs) e)).foldl
          (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
          ((handlerOutcome cfg p h (runHost Nat.floor Int.floor cfg p h xs) e).state.log, [])).1
            .timerFeedback cfg.sender := by
      rcases e with ⟨now, obs⟩
      cases obs <;> rfl
    rw [heq, handlerOutcome_log cfg p h]
    cases ho : e.obs with
    | timer =>
      have htm : timerObsReadings (xs ++ [e]) = timerObsReadings xs ++ [e.reading] := by
        simp [timerObsReadings, ho]
      rw [htm, List.map_append, List.map_singleton]
      have hsub := filter_cands_timerFeedback_timer cfg p hh
        (runHost Nat.floor Int.floor cfg p h xs) e.reading
      have hmap := hsub.map fun c => (e.reading, sendCost cfg c.2.2)
      simp only [List.map_singleton, sendCost, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte] at hmap
      have he' : e = ⟨e.reading, .timer⟩ := by cases e; simp at ho; subst ho; rfl
      rw [he'] at hlog ⊢
      exact hlog.trans (ih.append hmap)
    | handed _ _ | asked _ _ _ | received _ _ _ _ =>
      have htm : timerObsReadings (xs ++ [e]) = timerObsReadings xs := by
        simp [timerObsReadings, ho]
      have hnil : ((handlerCands cfg h (handlerOutcome cfg p h
          (runHost Nat.floor Int.floor cfg p h xs) e)).filter
          fun c => decide (c.2.1.lane = .timerFeedback ∧ c.1 = cfg.sender)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc
        have hne := cands_no_timerFeedback_of_ne_timer cfg p h _ e (by rw [ho]; exact nofun) c hc
        simp [hne]
      rw [htm]
      rw [hnil, List.map_nil, List.append_nil] at hlog
      exact hlog.trans ih

omit [DecidableEq H] in
private theorem timerObsReadings_map_toHostEvent_pub
    (view : List (Event H R (Msg H R ℝ × CodedSend))) :
    timerObsReadings (view.map toHostEvent) = timerEventReadings view := by
  induction view with
  | nil => rfl
  | cons e view ih =>
    cases ho : e.observation <;>
      simp only [timerObsReadings, timerEventReadings, toHostEvent, toObs, List.map_cons,
        List.filterMap_cons, ho]
    all_goals first | exact ih | exact congrArg (e.reading :: ·) ih

private theorem length_filter_ticks_le_pub {tick W : ℝ} (htick : 0 < tick) (k₀ : ℤ) (N : ℕ) :
    (((List.range N).map fun l : ℕ => ((k₀ + (l : ℤ) : ℤ) : ℝ) * tick).filter
      fun r => decide (((k₀ + (N : ℤ) : ℤ) : ℝ) * tick - r ≤ W)).length ≤ ⌊W / tick⌋₊ := by
  set F := ⌊W / tick⌋₊ with hF
  rw [List.filter_map, List.length_map]
  have hsub : ((List.range N).filter
      ((fun r : ℝ => decide (((k₀ + (N : ℤ) : ℤ) : ℝ) * tick - r ≤ W))
      ∘ fun l : ℕ => ((k₀ + (l : ℤ) : ℤ) : ℝ) * tick)).Sublist
      ((List.range N).filter fun l => decide (N - F ≤ l)) := by
    refine List.monotone_filter_right _ fun l hl => ?_
    simp only [Function.comp_apply, decide_eq_true_eq] at hl ⊢
    by_contra hlt
    have hlt' : l + F + 1 ≤ N := by omega
    have h1 : ((l : ℝ) + F + 1) ≤ N := by exact_mod_cast hlt'
    have h2 : W / tick < F + 1 := by rw [hF]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ htick] at h2
    push_cast at hl
    nlinarith
  have hlen := ((List.nodup_range (n := N)).filter fun l => decide (N - F ≤ l)).subperm
    (l₂ := List.range' (N - F) F) (fun l hl => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hl
      have h3 := List.mem_range.1 h1
      have h4 : N - F ≤ l := of_decide_eq_true h2
      exact List.mem_range'_1.2 ⟨h4, by omega⟩) |>.length_le
  rw [List.length_range'] at hlen
  exact hsub.length_le.trans hlen

/-- **Deterministic `.timerFeedback` room at every timer event (`always_hasRoom_timerFeedback`):**
for any non-sender host `j ≠ cfg.sender` handling `.timer` at step `n`, if
`⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.fbMsgs` and `0 < p.tick`, then its dedicated `.timerFeedback`
lane to `cfg.sender` ALWAYS has room `1 0`. -/
theorem always_hasRoom_timerFeedback {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    {w : World H R} {la : ℕ+} (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c) (htick : 0 < p.tick)
    {j : H} (hj : j ≠ cfg.sender) (hroom : ⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.fbMsgs) {n : ℕ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n j .timer) :
    HasRoom cfg p (hostAt cfg p w la n j).log
      ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)) .timerFeedback
      cfg.sender 1 0 := by
  set st := (adaptiveCodedSolution cfg p).states w la n with hst
  -- Extract the firing timer `u` from `HandlesAt ... .timer`.
  obtain ⟨u, hu_mem, hu_host, hu_time⟩ :
      ∃ u ∈ st.timers, u.host = j ∧ u.time = (adaptiveCodedSolution cfg p).eventTime w la n := by
    obtain ⟨h', obs, hcase⟩ := step_eq_cases (adaptiveCodedSolution cfg p) w la n
    rcases hcase with ⟨_, hev, _, hs⟩ | ⟨_, _, hev, _, _, _, hs⟩ | ⟨_, _, hev, _, hs⟩
      | ⟨q, u, hu, huh, hut, hobs, hs⟩
    · exfalso
      have hne : obs ≠ .timer := by cases obs <;> simp [isTimerEvent] at hev ⊢
      have hview : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views j
          = st.views j ++ [⟨(w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n),
            .timer⟩] := hat
      rw [hs, handle_views_eq] at hview
      by_cases hj' : j = h'
      · subst hj'; rw [Function.update_self] at hview
        have := List.append_inj_right' hview rfl
        simp only [List.cons.injEq, and_true] at this
        exact hne (congrArg Event.observation this)
      · rw [Function.update_of_ne hj'] at hview
        have hlen := congrArg List.length hview; rw [← hst] at hlen; simp at hlen
    · exfalso
      have hne : obs ≠ .timer := by cases obs <;> simp [isTimerEvent] at hev ⊢
      have hview : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views j
          = st.views j ++ [⟨(w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n),
            .timer⟩] := hat
      rw [hs, handle_views_eq] at hview
      by_cases hj' : j = h'
      · subst hj'; rw [Function.update_self] at hview
        have := List.append_inj_right' hview rfl
        simp only [List.cons.injEq, and_true] at this
        exact hne (congrArg Event.observation this)
      · rw [Function.update_of_ne hj'] at hview
        have hlen := congrArg List.length hview; rw [← hst] at hlen; simp at hlen
    · exfalso
      have hne : obs ≠ .timer := by cases obs <;> simp [isTimerEvent] at hev ⊢
      have hview : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views j
          = st.views j ++ [⟨(w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n),
            .timer⟩] := hat
      rw [hs, handle_views_eq] at hview
      by_cases hj' : j = h'
      · subst hj'; rw [Function.update_self] at hview
        have := List.append_inj_right' hview rfl
        simp only [List.cons.injEq, and_true] at this
        exact hne (congrArg Event.observation this)
      · rw [Function.update_of_ne hj'] at hview
        have hlen := congrArg List.length hview; rw [← hst] at hlen; simp at hlen
    · have hview : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views j
          = st.views j ++ [⟨(w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n),
            .timer⟩] := hat
      rw [hs, handle_views_eq] at hview
      have hj' : j = h' := by
        by_contra hne
        rw [Function.update_of_ne hne] at hview
        have hlen := congrArg List.length hview; rw [← hst] at hlen; simp at hlen
      subst hj'
      exact ⟨u, List.mem_of_getElem? hu, huh, hut⟩
  have hmem : u ∈ st.timers.filter fun v => decide (v.host = j) :=
    List.mem_filter.2 ⟨hu_mem, by simpa using hu_host⟩
  rcases algo_timer_grid (cfg := cfg) (lookahead := la) hsurj htick n j with
    ⟨-, hf⟩ | ⟨e, rest, u', N, -, hr, hf, -, hread⟩
  · rw [← hst] at hf; rw [hf] at hmem; exact absurd hmem List.not_mem_nil
  rw [← hst] at hf hr
  rw [hf] at hmem
  obtain rfl := List.mem_singleton.1 hmem
  have hsub := runHost_log_sublist_timerFeedback cfg p hj ((st.views j).map toHostEvent)
  rw [timerObsReadings_map_toHostEvent_pub, hr] at hsub
  have hnow : (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      = ((⌊e.reading / p.tick⌋ + 1 + (N : ℤ) : ℤ) : ℝ) * p.tick := by
    rw [← hu_time, hread]
  have hfilt := hsub.filter (fun x : ℝ × ℕ => decide
    ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n) - x.1 ≤ cfg.rateBound))
  constructor
  · have hlen : ((hostAt cfg p w la n j).log .timerFeedback cfg.sender |>.filter
        fun x => decide ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - x.1 ≤ cfg.rateBound)).length ≤ ⌊cfg.rateBound / p.tick⌋₊ := by
      refine hfilt.length_le.trans ?_
      rw [List.filter_map, List.length_map, hnow]
      exact length_filter_ticks_le_pub htick (⌊e.reading / p.tick⌋ + 1) N
    exact (Nat.add_le_add_right hlen 1).trans hroom
  · have hzero : ∀ x ∈ ((hostAt cfg p w la n j).log .timerFeedback cfg.sender |>.filter
        fun x => decide ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - x.1 ≤ cfg.rateBound)), x.2 = 0 := fun x hx => by
      have hm := hfilt.subset hx
      obtain ⟨r, -, hr'⟩ := List.mem_map.1 (List.mem_filter.1 hm).1
      exact (Prod.mk.inj hr'.symm).2
    have hsum : ((((hostAt cfg p w la n j).log .timerFeedback cfg.sender).filter
        fun x => decide ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - x.1 ≤ cfg.rateBound)).map Prod.snd).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hzero x hx
    rw [hsum]; simp [laneBudget]

omit [DecidableEq H] in
/-- For `paramsOfTold` with `2 < p.pingMsgs`, `⌊rateBound / p.tick⌋₊ + 1 ≤ p.fbMsgs` (and
`≤ p.pingMsgs`, `≤ p.reportMsgs`). -/
theorem paramsOfTold_timerLane_room (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (hping : 2 < (paramsOfTold m la c u adaptTime).pingMsgs) :
    let p := paramsOfTold m la c u adaptTime
    ⌊(ToldConfig.ofTold m).rateBound / p.tick⌋₊ + 1 ≤ p.fbMsgs
      ∧ ⌊(ToldConfig.ofTold m).rateBound / p.tick⌋₊ + 1 ≤ p.pingMsgs
      ∧ ⌊(ToldConfig.ofTold m).rateBound / p.tick⌋₊ + 1 ≤ p.reportMsgs := by
  intro p
  have hrb : 0 < (ToldConfig.ofTold m).rateBound := Real.exp_pos m.clockTolerance
  have htick : p.tick = (ToldConfig.ofTold m).rateBound / ((p.pingMsgs - 2 : ℕ) : ℝ) := by
    change (if 2 < p.pingMsgs then (ToldConfig.ofTold m).rateBound / ((p.pingMsgs - 2 : ℕ) : ℝ)
      else adaptTime) = _
    rw [ite_eq_left hping]
  have hpos : (0 : ℝ) < ((p.pingMsgs - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < p.pingMsgs - 2 by exact Nat.sub_pos_of_lt hping)
  have hdiv : (ToldConfig.ofTold m).rateBound / p.tick = ((p.pingMsgs - 2 : ℕ) : ℝ) := by
    rw [htick, div_div_cancel₀ hrb.ne']
  have hfl : ⌊(ToldConfig.ofTold m).rateBound / p.tick⌋₊ = p.pingMsgs - 2 := by
    rw [hdiv, Nat.floor_natCast]
  have hfb : p.fbMsgs = p.pingMsgs := rfl
  have hrep : p.reportMsgs = p.pingMsgs := rfl
  rw [hfl, hfb, hrep]
  have hle : p.pingMsgs - 2 + 1 ≤ p.pingMsgs := by
    have : 2 < p.pingMsgs := hping
    omega
  exact ⟨hle, hle, hle⟩

/-- Every speaker `r`'s first playback block request (`b = 0`) is handled by `w.host r` at
`eventTime = (w.speaker r).asked 0` whenever the run passes every time. -/
theorem asked_zero_step (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n) (r : Fin R) :
    ∃ n, HandlesAt (adaptiveCodedSolution cfg p) w la n (w.host r)
        (.asked r ((w.speaker r).block 0) ((w.speaker r).reported 0))
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n = (w.speaker r).asked 0 := by
  obtain ⟨N, hN⟩ := hpass ((w.speaker r).asked 0)
  have hlt : 0 < ((adaptiveCodedSolution cfg p).states w la N).askedNext r := by
    by_contra hle
    have h0 : ((adaptiveCodedSolution cfg p).states w la N).askedNext r = 0 := by omega
    have h1 := ((adaptiveCodedSolution cfg p).eventTime_dueFrom w la N).2.1 r
    rw [h0] at h1
    linarith
  have hex : ∃ n, ((adaptiveCodedSolution cfg p).states w la n).askedNext r = 0
      ∧ ((adaptiveCodedSolution cfg p).states w la (n + 1)).askedNext r ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ k, ((adaptiveCodedSolution cfg p).states w la k).askedNext r = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => exact hall k ih
    exact absurd (hzero N) (by omega)
  obtain ⟨n, hn0, hn1⟩ := hex
  obtain ⟨h', obs, hcase⟩ := step_eq_cases (adaptiveCodedSolution cfg p) w la n
  rcases hcase with ⟨_, _, _, hs⟩ | ⟨r', htime, _, hhost, _, hobs, hs⟩
    | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, hs⟩
  · exfalso
    have h1 : ((adaptiveCodedSolution cfg p).states w la (n + 1)).askedNext r
        = ((adaptiveCodedSolution cfg p).states w la n).askedNext r := by
      rw [hs]; exact congrFun (handle_counts (adaptiveCodedSolution cfg p) w la _ _ _ _).2.1 r
    exact hn1 (h1.trans hn0)
  · by_cases hrr : r' = r
    · subst hrr
      refine ⟨n, ?_, by rw [htime, hn0]⟩
      change ((adaptiveCodedSolution cfg p).states w la (n + 1)).views (w.host r') = _
      rw [hs]; dsimp only
      rw [handle_views_eq, hhost, Function.update_self, hobs, hn0]
    · exfalso
      have h1 : ((adaptiveCodedSolution cfg p).states w la (n + 1)).askedNext r
          = ((adaptiveCodedSolution cfg p).states w la n).askedNext r := by
        rw [hs]
        change Function.update ((adaptiveCodedSolution cfg p).states w la n).askedNext r'
          (((adaptiveCodedSolution cfg p).states w la n).askedNext r' + 1) r = _
        exact Function.update_of_ne (Ne.symm hrr) _ _
      exact hn1 (h1.trans hn0)
  · exfalso
    have h1 : ((adaptiveCodedSolution cfg p).states w la (n + 1)).askedNext r
        = ((adaptiveCodedSolution cfg p).states w la n).askedNext r := by
      rw [hs]; exact congrFun (handle_counts (adaptiveCodedSolution cfg p) w la _ _ _ _).2.1 r
    exact hn1 (h1.trans hn0)
  · exfalso
    have h1 : ((adaptiveCodedSolution cfg p).states w la (n + 1)).askedNext r
        = ((adaptiveCodedSolution cfg p).states w la n).askedNext r := by
      rw [hs]; exact congrFun (handle_counts (adaptiveCodedSolution cfg p) w la _ _ _ _).2.1 r
    exact hn1 (h1.trans hn0)

/-- **Deterministic `TimersCanAsk` once speaker `r`'s first request occurs by `t₀`:** combines
`asked_zero_step`, `graceAtLeast_grace`, and `always_hasRoom_timerFeedback`. -/
theorem timersCanAsk_of_asked_zero [Fintype H] {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hB : Builds m f d w) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hd : d.Regular f) (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ}
    (hadapt : 0 < adaptTime) (la : ℕ+) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hping : 2 < (paramsOfTold m lookahead c u adaptTime).pingMsgs)
    (hgrace : (paramsOfTold m lookahead c u adaptTime).grace
      ≤ (paramsOfTold m lookahead c u adaptTime).cacheCap - 1)
    {K : ℕ} {t : ℕ → Time} {t₀ : Time} (hask : (w.speaker r).asked 0 ≤ t₀) :
    TimersCanAsk (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) w la (m.host r)
      (paramsOfTold m lookahead c u adaptTime).grace K t t₀ := by
  set p := paramsOfTold m lookahead c u adaptTime with hp
  have htick : 0 < p.tick := deriveProtocolParams_tick_pos Nat.floor Real.sqrt
    (ToldConfig.ofTold m) lookahead (ObjectiveWeights.ofWeights c) u adaptTime (Real.exp_pos _)
    hadapt
  have hpass := adaptive_passes hB hex hd lookahead c u hadapt la
  obtain ⟨n₀, hn₀, ht₀⟩ := asked_zero_step (ToldConfig.ofTold m) p w la hpass r
  have hhr : w.host r = m.host r := congrFun hB.host_eq r
  rw [hhr] at hn₀
  have hsurj : ∀ h c, ∃ t, (w.clock h).read t = c := fun h c =>
    ⟨d.timeOf f h c, by rw [hB.clock h]; exact hd.reading_timeOf h c⟩
  refine ⟨⟨n₀, _, hn₀, by rw [ht₀]; exact hask⟩, fun a _ _ n hat _ => ?_⟩
  refine ⟨graceAtLeast_grace (ToldConfig.ofTold m) p hgrace w la (m.host r) n, ?_⟩
  exact always_hasRoom_timerFeedback hsurj htick hr
    (paramsOfTold_timerLane_room m lookahead c u adaptTime hping).1 hat

/-- **Reduction of `P {¬ CanAsk}` to speaker `r`'s first request exceeding `capture(b) + Δ + G`:**
eliminates every timer-lane budget condition from `AlgorithmArqLate.measure_not_canAsk_le`. -/
theorem measure_not_canAsk_le_asked_zero [Fintype H] {m : Told H R} {f : Member m} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hping : 2 < (paramsOfTold m lookahead c u adaptTime).pingMsgs)
    (hgrace : (paramsOfTold m lookahead c u adaptTime).grace
      ≤ (paramsOfTold m lookahead c u adaptTime).cacheCap - 1)
    (b : ℕ) {K : ℕ} (hK : 0 < K) {Δ G δ ε : ℝ} (hΔ : 0 ≤ Δ) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hδtick : Real.exp m.clockTolerance * δ ≤ (paramsOfTold m lookahead c u adaptTime).tick)
    (hε : 0 < ε)
    (hlast : Δ + G + Real.exp m.clockTolerance
      * ((K - 1 : ℕ) * (paramsOfTold m lookahead c u adaptTime).tick) + ε
        ≤ Real.exp (-m.clockTolerance)
          * ((((paramsOfTold m lookahead c u adaptTime).grace + 1)
              * m.devBlockSize none - 1 : ℕ) / m.rate)) :
    let p := paramsOfTold m lookahead c u adaptTime
    let cfg := ToldConfig.ofTold m
    P {ω | ¬ CanAsk f cfg p b (AttemptPlan.ofCapture f (m.host r) p.tick hK p.fecK b Δ G δ) ε
        (world ω) la (D ω)}
      ≤ P {ω | (D ω).captureAt f (b * m.devBlockSize none) + (Δ + G)
        < ((world ω).speaker r).asked 0} := by
  intro p cfg
  have hgb : p.grace ≤ p.cacheCap := hgrace.trans (Nat.sub_le _ _)
  refine (measure_not_canAsk_le hD hB hex lookahead c u hadapt la b hK hΔ hG hδ hδtick hε hgb
    hlast).trans (measure_mono_ae ?_)
  filter_upwards [hD.ae_regular] with ω hd hnot
  by_contra hle
  rw [not_lt] at hle
  refine hnot (timersCanAsk_of_asked_zero (hB ω) hex hd lookahead c u hadapt la hr hping hgrace ?_)
  rwa [Draw.captureAtM_eq hd]

/-! ### Section 1b — Deterministic `.ping` and non-sender `.report` room -/

/-- Every candidate emitted by `stepHost` at a non-`.timer` event has lane `≠ .ping`. -/
private theorem cands_no_ping_of_ne_timer (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (h : H) (st : HostState H R ℝ) (e : HostEvent H R ℝ) (hne : e.obs ≠ .timer) :
    ∀ c ∈ handlerCands cfg h (handlerOutcome cfg p h st e), c.2.1.lane ≠ .ping := by
  intro c hc
  unfold handlerCands at hc
  rcases List.mem_append.1 hc with hm | hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    by_cases hh : h = cfg.sender
    · rw [ite_eq_left hh] at ha; subst hh
      unfold handlerOutcome at ha; dsimp only at ha
      generalize (if st.ticking = true then st else { st with epochStart := e.reading }) = st0 at ha
      cases ho : e.obs with
      | handed frames rep =>
        rw [ho] at ha; dsimp only at ha
        obtain ⟨dst, -, ha'⟩ := List.mem_flatMap.1
          (show a ∈ cfg.remotes.flatMap (handedSymbols cfg p st0 e.reading frames rep) from ha)
        unfold handedSymbols at ha'; dsimp only at ha'
        split_ifs at ha'
        · exact absurd ha' List.not_mem_nil
        · rcases List.mem_cons.1 ha' with rfl | h1
          · exact nofun
          · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h1; exact nofun
        · rw [List.mem_singleton.1 ha']; exact nofun
      | asked _ _ _ => rw [ho] at ha; exact absurd ha List.not_mem_nil
      | timer => exact absurd ho hne
      | received orig contents br stamp =>
        rw [ho] at ha; dsimp only at ha
        cases contents with
        | feedback ep miss stats =>
          unfold stepReceived at ha; dsimp only at ha; rw [ite_eq_left rfl] at ha
          rw [receiveFeedback_audio cfg p orig
            { st0 with held := addHeld p.cacheCap st0.held br } e.reading ep miss stats] at ha
          split_ifs at ha
          · have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
                (∀ y ∈ acc.1, y.2.1.lane ≠ .ping) →
                ∀ y ∈ (q.foldl (retransmissionStep cfg p
                  { st0 with held := addHeld p.cacheCap st0.held br } orig e.reading) acc).1,
                  y.2.1.lane ≠ .ping := by
              intro q; induction q with
              | nil => intro acc hacc; exact hacc
              | cons s q ih =>
                intro acc hacc; rw [List.foldl_cons]
                refine ih _ fun y hy => ?_
                unfold retransmissionStep at hy
                split_ifs at hy
                · split at hy
                  · rcases List.mem_append.1 hy with h1 | h1
                    · exact hacc y h1
                    · rw [List.mem_singleton.1 h1]; exact nofun
                  · exact hacc y hy
                · exact hacc y hy
            exact haux _ ([], st0.lastRetx orig) (fun _ h => absurd h List.not_mem_nil) a ha
          · exact absurd ha List.not_mem_nil
        | ping _ | pong _ _ _ | sync _ => exact absurd ha List.not_mem_nil
        | edgeReport _ _ =>
          unfold stepReceived at ha; dsimp only at ha
          split_ifs at ha <;> exact absurd ha List.not_mem_nil
        | audio _ _ _ _ _ _ =>
          unfold stepReceived at ha; dsimp only at ha
          split_ifs at ha <;> exact absurd ha List.not_mem_nil
    · rw [ite_eq_right hh] at ha; exact absurd ha List.not_mem_nil
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    unfold handlerOutcome at hx; dsimp only at hx
    generalize (if st.ticking then st else { st with epochStart := e.reading }) = st0 at hx
    cases ho : e.obs with
    | handed _ _ | asked _ _ _ => rw [ho] at hx; exact absurd hx List.not_mem_nil
    | timer => exact absurd ho hne
    | received orig contents br stamp =>
      rw [ho] at hx; unfold stepReceived at hx
      cases contents with
      | ping _ => exact absurd hx List.not_mem_nil
      | pong _ _ _ =>
        unfold receivePong at hx; dsimp only at hx
        by_cases hh : h = cfg.sender
        · simp only [hh, ↓reduceIte] at hx
          split at hx
          · dsimp only at hx; split_ifs at hx
            · rw [List.mem_singleton.1 hx]; exact nofun
            · exact absurd hx List.not_mem_nil
          · exact absurd hx List.not_mem_nil
        · simp only [hh, ↓reduceIte] at hx; exact absurd hx List.not_mem_nil
      | edgeReport _ _ => dsimp only at hx; split_ifs at hx <;> exact absurd hx List.not_mem_nil
      | sync _ => exact absurd hx List.not_mem_nil
      | audio seq first capRead tgt _ _ =>
        dsimp only at hx; split_ifs at hx
        · exact absurd hx List.not_mem_nil
        · dsimp only at hx
          rw [(receiveAudio_fields cfg p h _ e.reading seq first capRead tgt br).2.2.2] at hx
          exact absurd hx List.not_mem_nil
      | feedback _ _ _ => dsimp only at hx; split_ifs at hx <;> exact absurd hx List.not_mem_nil

/-- Every candidate emitted by `stepHost` on `h ≠ cfg.sender` at a non-`.timer` event has
lane `≠ .report`. -/
private theorem cands_no_report_nonSender_of_ne_timer (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) {h : H} (hh : h ≠ cfg.sender) (st : HostState H R ℝ)
    (e : HostEvent H R ℝ) (hne : e.obs ≠ .timer) :
    ∀ c ∈ handlerCands cfg h (handlerOutcome cfg p h st e), c.2.1.lane ≠ .report := by
  intro c hc
  unfold handlerCands at hc
  rcases List.mem_append.1 hc with hm | hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [ite_eq_right hh] at ha; exact absurd ha List.not_mem_nil
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    unfold handlerOutcome at hx; dsimp only at hx
    generalize (if st.ticking then st else { st with epochStart := e.reading }) = st0 at hx
    cases ho : e.obs with
    | handed _ _ | asked _ _ _ => rw [ho] at hx; exact absurd hx List.not_mem_nil
    | timer => exact absurd ho hne
    | received orig contents br stamp =>
      rw [ho] at hx; unfold stepReceived at hx
      cases contents with
      | ping _ => exact absurd hx List.not_mem_nil
      | pong _ _ _ =>
        unfold receivePong at hx; dsimp only at hx
        simp only [hh, ↓reduceIte] at hx; exact absurd hx List.not_mem_nil
      | edgeReport _ _ => dsimp only at hx; split_ifs at hx <;> exact absurd hx List.not_mem_nil
      | sync _ => exact absurd hx List.not_mem_nil
      | audio seq first capRead tgt _ _ =>
        dsimp only at hx; rw [ite_eq_right hh] at hx; dsimp only at hx
        rw [(receiveAudio_fields cfg p h _ e.reading seq first capRead tgt br).2.2.2] at hx
        exact absurd hx List.not_mem_nil
      | feedback _ _ _ => dsimp only at hx; split_ifs at hx <;> exact absurd hx List.not_mem_nil

private theorem length_filterMap_le_countP {α β : Type*} (f : α → Option β) (p : α → Bool)
    (h : ∀ a, (f a).isSome = true → p a = true) (l : List α) :
    (l.filterMap f).length ≤ l.countP p := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.filterMap_cons, List.countP_cons]
    cases hf : f a with
    | none => exact ih.trans (Nat.le_add_right _ _)
    | some b =>
      have hp : p a = true := h a (by rw [hf]; rfl)
      simp only [hp, ↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ ih

/-- At a `.timer` event of `h ≠ cfg.sender`, filtering `handlerCands` to `.report` and
`cfg.sender` produces at most `(cfg.peers h).countP (· ≠ cfg.sender)` entries (all cost `0`). -/
private theorem filter_cands_report_nonSender_timer_length (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) {h : H} (hh : h ≠ cfg.sender) (st : HostState H R ℝ) (now : ℝ) :
    let reps := (handlerCands cfg h (handlerOutcome cfg p h st ⟨now, .timer⟩)).filter
      fun c => decide (c.2.1.lane = .report ∧ c.1 = cfg.sender)
    reps.length ≤ (cfg.peers h).countP (fun d => decide (d ≠ cfg.sender))
      ∧ ∀ c ∈ reps, c.2.2 = none := by
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have ha : (if h = cfg.sender then (handlerOutcome cfg p h st ⟨now, .timer⟩).audio else [])
      = [] := ite_eq_right hh
  have hc : (handlerOutcome cfg p h st ⟨now, .timer⟩).ctrl
      = (cfg.peers h).map (fun d => (d, Msg.ping now))
        ++ (if st0.ready then (cfg.peers h).filterMap fun d =>
              if d = cfg.sender then none else (peerEdge p now (st0.probes d)).map fun e =>
                (cfg.sender, Msg.edgeReport d e)
            else [])
        ++ (if !((cfg.speakersOn h).any fun r => 0 < (st0.epochStats r).total)
              ∧ st0.missing.isEmpty then []
            else [(cfg.sender, Msg.feedback st0.epochId st0.missing
              ((cfg.speakersOn h).map fun r => (r, st0.epochStats r)))])
        ++ ((cfg.peers h).filterMap fun d => (st0.pend d).map fun x =>
              (d, Msg.pong x.1 x.2 now)) := by
    unfold handlerOutcome stepTimer; dsimp only; rw [← hst0, ite_eq_right hh]
  dsimp only
  unfold handlerCands
  rw [ha, List.map_nil, List.nil_append, hc, List.map_append, List.map_append,
    List.map_append, List.filter_append, List.filter_append, List.filter_append]
  have h4 : (((cfg.peers h).filterMap fun d => (st0.pend d).map fun x =>
      (d, Msg.pong x.1 x.2 now)).map
      fun c : H × Msg H R ℝ => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
      (fun c => decide (c.2.1.lane = .report ∧ c.1 = cfg.sender)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hy
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 hd
    simp [Msg.lane]
  have h1 : (((cfg.peers h).map (fun d => (d, Msg.ping now))).map
      fun c : H × Msg H R ℝ => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
      (fun c => decide (c.2.1.lane = .report ∧ c.1 = cfg.sender)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
    simp [Msg.lane]
  have h3 : ((if !((cfg.speakersOn h).any fun r => 0 < (st0.epochStats r).total)
        ∧ st0.missing.isEmpty then []
      else [(cfg.sender, Msg.feedback st0.epochId st0.missing
        ((cfg.speakersOn h).map fun r => (r, st0.epochStats r)))]).map
      fun c : H × Msg H R ℝ => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
      (fun c => decide (c.2.1.lane = .report ∧ c.1 = cfg.sender)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    split_ifs at hy
    · exact absurd hy List.not_mem_nil
    · rw [List.mem_singleton.1 hy]; simp [Msg.lane]
  rw [h1, h3, h4, List.nil_append, List.append_nil, List.append_nil]
  constructor
  · refine (List.length_filter_le _ _).trans ?_
    rw [List.length_map]
    split_ifs
    · exact length_filterMap_le_countP _ _ (fun a ha => by
        by_cases had : a = cfg.sender
        · rw [ite_eq_left had] at ha; cases ha
        · exact decide_eq_true had) (cfg.peers h)
    · simp
  · intro c hc
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
    rfl

/-- Every `.report` log entry on `h ≠ cfg.sender` to `cfg.sender` comes from `.timer` events, at
most `k = (cfg.peers h).countP (· ≠ cfg.sender)` per tick, all with frame cost `0`. -/
theorem runHost_log_sublist_report_nonSender (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {h : H} (hh : h ≠ cfg.sender) (view : List (HostEvent H R ℝ)) :
    ((runHost Nat.floor Int.floor cfg p h view).log .report cfg.sender).Sublist
      ((timerObsReadings view).flatMap fun r =>
        List.replicate ((cfg.peers h).countP (fun d => decide (d ≠ cfg.sender))) (r, 0)) := by
  induction view using List.reverseRecOn with
  | nil => simp [runHost, runHostStep, HostState.init, timerObsReadings]
  | append_singleton xs e ih =>
    have hstep : (runHost Nat.floor Int.floor cfg p h (xs ++ [e])).log
        = (stepHost Nat.floor Int.floor cfg p h (runHost Nat.floor Int.floor cfg p h xs) e).1.log :=
      by unfold runHost runHostStep; rw [List.foldl_concat]
    rw [hstep]
    have hlog := gate_log_sublist_of_cands (laneBudget cfg p) (sendCost cfg) cfg.rateBound
      e.reading .report cfg.sender
      (handlerCands cfg h (handlerOutcome cfg p h (runHost Nat.floor Int.floor cfg p h xs) e))
      ((handlerOutcome cfg p h (runHost Nat.floor Int.floor cfg p h xs) e).state.log, [])
    rw [handlerOutcome_log cfg p h] at hlog
    have heq : (stepHost Nat.floor Int.floor cfg p h
        (runHost Nat.floor Int.floor cfg p h xs) e).1.log .report cfg.sender
        = ((handlerCands cfg h (handlerOutcome cfg p h
            (runHost Nat.floor Int.floor cfg p h xs) e)).foldl
          (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
          ((handlerOutcome cfg p h (runHost Nat.floor Int.floor cfg p h xs) e).state.log, [])).1
            .report cfg.sender := by
      rcases e with ⟨now, obs⟩; cases obs <;> rfl
    rw [heq, handlerOutcome_log cfg p h]
    cases ho : e.obs with
    | timer =>
      have htm : timerObsReadings (xs ++ [e]) = timerObsReadings xs ++ [e.reading] := by
        simp [timerObsReadings, ho]
      rw [htm, List.flatMap_append, List.flatMap_singleton]
      have he' : e = ⟨e.reading, .timer⟩ := by cases e; simp at ho; subst ho; rfl
      rw [he'] at hlog ⊢
      obtain ⟨hlen, hnone⟩ := filter_cands_report_nonSender_timer_length cfg p hh
        (runHost Nat.floor Int.floor cfg p h xs) e.reading
      have hmap_eq : (((handlerCands cfg h (handlerOutcome cfg p h
            (runHost Nat.floor Int.floor cfg p h xs) ⟨e.reading, .timer⟩)).filter
          fun c => decide (c.2.1.lane = .report ∧ c.1 = cfg.sender)).map
            fun c => (e.reading, sendCost cfg c.2.2))
          = List.replicate (((handlerCands cfg h (handlerOutcome cfg p h
              (runHost Nat.floor Int.floor cfg p h xs) ⟨e.reading, .timer⟩)).filter
            fun c => decide (c.2.1.lane = .report ∧ c.1 = cfg.sender)).length) (e.reading, 0) := by
        refine List.eq_replicate_iff.2 ⟨by simp, fun y hy => ?_⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        rw [hnone c hc]; simp [sendCost]
      rw [hmap_eq] at hlog
      exact hlog.trans (ih.append (List.replicate_sublist_replicate _ |>.2 hlen))
    | handed _ _ | asked _ _ _ | received _ _ _ _ =>
      have htm : timerObsReadings (xs ++ [e]) = timerObsReadings xs := by
        simp [timerObsReadings, ho]
      have hnil : ((handlerCands cfg h (handlerOutcome cfg p h
          (runHost Nat.floor Int.floor cfg p h xs) e)).filter
          fun c => decide (c.2.1.lane = .report ∧ c.1 = cfg.sender)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc
        have hne := cands_no_report_nonSender_of_ne_timer cfg p hh _ e
          (by rw [ho]; exact nofun) c hc
        simp [hne]
      rw [htm]
      rw [hnil, List.map_nil, List.append_nil] at hlog
      exact hlog.trans ih

/-- **Deterministic `.report` room on `h ≠ cfg.sender` at every timer event**
(`always_hasRoom_report_nonSender`): when `(countP (· ≠ cfg.sender)) * (⌊rateBound / tick⌋₊ + 1)
≤ p.reportMsgs`, the dedicated `.report` lane to `cfg.sender` ALWAYS has room for all peer
edge-reports at every timer tick. -/
theorem always_hasRoom_report_nonSender {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    {w : World H R} {la : ℕ+} (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c) (htick : 0 < p.tick)
    {j : H} (hj : j ≠ cfg.sender)
    (hroom : (cfg.peers j).countP (fun d => decide (d ≠ cfg.sender))
      * (⌊cfg.rateBound / p.tick⌋₊ + 1) ≤ p.reportMsgs)
    {n : ℕ} (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n j .timer) :
    HasRoom cfg p (hostAt cfg p w la n j).log
      ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)) .report cfg.sender
      ((cfg.peers j).countP (fun d => decide (d ≠ cfg.sender))) 0 := by
  set st := (adaptiveCodedSolution cfg p).states w la n with hst
  set k := (cfg.peers j).countP (fun d => decide (d ≠ cfg.sender)) with hk
  obtain ⟨u, hu_mem, hu_host, hu_time⟩ :
      ∃ u ∈ st.timers, u.host = j ∧ u.time = (adaptiveCodedSolution cfg p).eventTime w la n := by
    obtain ⟨h', obs, hcase⟩ := step_eq_cases (adaptiveCodedSolution cfg p) w la n
    rcases hcase with ⟨_, hev, _, hs⟩ | ⟨_, _, hev, _, _, _, hs⟩ | ⟨_, _, hev, _, hs⟩
      | ⟨q, u, hu, huh, hut, hobs, hs⟩
    · exfalso
      have hne : obs ≠ .timer := by cases obs <;> simp [isTimerEvent] at hev ⊢
      have hview : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views j
          = st.views j ++ [⟨(w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n),
            .timer⟩] := hat
      rw [hs, handle_views_eq] at hview
      by_cases hj' : j = h'
      · subst hj'; rw [Function.update_self] at hview
        have := List.append_inj_right' hview rfl
        simp only [List.cons.injEq, and_true] at this
        exact hne (congrArg Event.observation this)
      · rw [Function.update_of_ne hj'] at hview
        have hlen := congrArg List.length hview; rw [← hst] at hlen; simp at hlen
    · exfalso
      have hne : obs ≠ .timer := by cases obs <;> simp [isTimerEvent] at hev ⊢
      have hview : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views j
          = st.views j ++ [⟨(w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n),
            .timer⟩] := hat
      rw [hs, handle_views_eq] at hview
      by_cases hj' : j = h'
      · subst hj'; rw [Function.update_self] at hview
        have := List.append_inj_right' hview rfl
        simp only [List.cons.injEq, and_true] at this
        exact hne (congrArg Event.observation this)
      · rw [Function.update_of_ne hj'] at hview
        have hlen := congrArg List.length hview; rw [← hst] at hlen; simp at hlen
    · exfalso
      have hne : obs ≠ .timer := by cases obs <;> simp [isTimerEvent] at hev ⊢
      have hview : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views j
          = st.views j ++ [⟨(w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n),
            .timer⟩] := hat
      rw [hs, handle_views_eq] at hview
      by_cases hj' : j = h'
      · subst hj'; rw [Function.update_self] at hview
        have := List.append_inj_right' hview rfl
        simp only [List.cons.injEq, and_true] at this
        exact hne (congrArg Event.observation this)
      · rw [Function.update_of_ne hj'] at hview
        have hlen := congrArg List.length hview; rw [← hst] at hlen; simp at hlen
    · have hview : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views j
          = st.views j ++ [⟨(w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n),
            .timer⟩] := hat
      rw [hs, handle_views_eq] at hview
      have hj' : j = h' := by
        by_contra hne
        rw [Function.update_of_ne hne] at hview
        have hlen := congrArg List.length hview; rw [← hst] at hlen; simp at hlen
      subst hj'
      exact ⟨u, List.mem_of_getElem? hu, huh, hut⟩
  have hmem : u ∈ st.timers.filter fun v => decide (v.host = j) :=
    List.mem_filter.2 ⟨hu_mem, by simpa using hu_host⟩
  rcases algo_timer_grid (cfg := cfg) (lookahead := la) hsurj htick n j with
    ⟨-, hf⟩ | ⟨e, rest, u', N, -, hr, hf, -, hread⟩
  · rw [← hst] at hf; rw [hf] at hmem; exact absurd hmem List.not_mem_nil
  rw [← hst] at hf hr; rw [hf] at hmem; obtain rfl := List.mem_singleton.1 hmem
  have hsub := runHost_log_sublist_report_nonSender cfg p hj ((st.views j).map toHostEvent)
  rw [timerObsReadings_map_toHostEvent_pub, hr] at hsub
  have hnow : (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      = ((⌊e.reading / p.tick⌋ + 1 + (N : ℤ) : ℤ) : ℝ) * p.tick := by rw [← hu_time, hread]
  have hfilt := hsub.filter (fun x : ℝ × ℕ => decide
    ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n) - x.1 ≤ cfg.rateBound))
  constructor
  · have hlen_flat : ∀ (l : List ℝ) (P : ℝ × ℕ → Bool),
        ((l.flatMap fun r => List.replicate k (r, 0)).filter P).length
        = k * (l.filter fun r => P (r, 0)).length := fun l P => by
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
        cases hP : P (a, 0)
        · simp [hP]
        · simp only [hP, List.filter_replicate, ↓reduceIte, List.length_replicate,
            List.length_cons]
          ring
    have hlen : ((hostAt cfg p w la n j).log .report cfg.sender |>.filter
          fun x => decide ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)
            - x.1 ≤ cfg.rateBound)).length ≤ k * ⌊cfg.rateBound / p.tick⌋₊ := by
      refine hfilt.length_le.trans ?_
      rw [hlen_flat, hnow]
      exact Nat.mul_le_mul_left k (length_filter_ticks_le_pub htick (⌊e.reading / p.tick⌋ + 1) N)
    calc _ ≤ k * ⌊cfg.rateBound / p.tick⌋₊ + k := Nat.add_le_add_right hlen k
      _ = k * (⌊cfg.rateBound / p.tick⌋₊ + 1) := by ring
      _ ≤ p.reportMsgs := hroom
  · have hzero : ∀ x ∈ ((hostAt cfg p w la n j).log .report cfg.sender |>.filter
        fun x => decide ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - x.1 ≤ cfg.rateBound)), x.2 = 0 := fun x hx => by
      have hm := hfilt.subset hx
      obtain ⟨r, -, hr'⟩ := List.mem_flatMap.1 (List.mem_filter.1 hm).1
      exact congrArg Prod.snd (List.eq_of_mem_replicate hr')
    have hsum : ((((hostAt cfg p w la n j).log .report cfg.sender).filter
        fun x => decide ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - x.1 ≤ cfg.rateBound)).map Prod.snd).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hzero x hx
    rw [hsum]; simp [laneBudget]

end TimerLanes

/-! ## Section 2 — Fresh-Audio Lane Calm-Window Room (`.audioFresh`) -/

section FreshAudioLane

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Readings of the `.handed` events in a host view, in order, each with whether the handover
brought no frames. -/
def handedObs {K : Type} (view : List (HostEvent H R K)) : List (K × Bool) :=
  view.filterMap fun e => match e.obs with
    | .handed frames _ => some (e.reading, frames.isEmpty)
    | _ => none

/-- Maximum number of `.audioFresh` symbols emitted to one remote per capture block `s`:
`1 + p.fecParities` on group-ending blocks `(s + 1) % fecK = 0`, and `1` otherwise. -/
def freshSymCount {K : Type} (p : ProtocolParams K) (s : ℕ) : ℕ :=
  if (s + 1) % (p.fecK : ℕ) = 0 then p.fecParities + 1 else 1

/-- Every candidate emitted by `stepHost` at a non-`.handed` event has lane `≠ .audioFresh`. -/
private theorem cands_no_audioFresh_of_ne_handed (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (h : H) (st : HostState H R ℝ) (e : HostEvent H R ℝ)
    (hne : ∀ frames rep, e.obs ≠ .handed frames rep) :
    ∀ c ∈ handlerCands cfg h (handlerOutcome cfg p h st e), c.2.1.lane ≠ .audioFresh := by
  intro c hc
  unfold handlerCands at hc
  rcases List.mem_append.1 hc with hm | hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    by_cases hh : h = cfg.sender
    · rw [ite_eq_left hh] at ha; subst hh
      unfold handlerOutcome at ha; dsimp only at ha
      generalize (if st.ticking = true then st else { st with epochStart := e.reading }) = st0 at ha
      cases ho : e.obs with
      | handed frames rep => exact absurd ho (hne frames rep)
      | asked _ _ _ => rw [ho] at ha; exact absurd ha List.not_mem_nil
      | timer =>
        rw [ho] at ha; unfold stepTimer at ha; dsimp only at ha
        rw [ite_eq_left rfl] at ha; exact absurd ha List.not_mem_nil
      | received orig contents br stamp =>
        rw [ho] at ha; dsimp only at ha
        cases contents with
        | feedback ep miss stats =>
          unfold stepReceived at ha; dsimp only at ha; rw [ite_eq_left rfl] at ha
          rw [receiveFeedback_audio cfg p orig
            { st0 with held := addHeld p.cacheCap st0.held br } e.reading ep miss stats] at ha
          split_ifs at ha
          · have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
                (∀ y ∈ acc.1, y.2.1.lane ≠ .audioFresh) →
                ∀ y ∈ (q.foldl (retransmissionStep cfg p
                  { st0 with held := addHeld p.cacheCap st0.held br } orig e.reading) acc).1,
                  y.2.1.lane ≠ .audioFresh := by
              intro q; induction q with
              | nil => intro acc hacc; exact hacc
              | cons s q ih =>
                intro acc hacc; rw [List.foldl_cons]
                refine ih _ fun y hy => ?_
                unfold retransmissionStep at hy
                split_ifs at hy
                · split at hy
                  · rcases List.mem_append.1 hy with h1 | h1
                    · exact hacc y h1
                    · rw [List.mem_singleton.1 h1]; exact nofun
                  · exact hacc y hy
                · exact hacc y hy
            exact haux _ ([], st0.lastRetx orig) (fun _ h => absurd h List.not_mem_nil) a ha
          · exact absurd ha List.not_mem_nil
        | ping _ | pong _ _ _ | sync _ => exact absurd ha List.not_mem_nil
        | edgeReport _ _ =>
          unfold stepReceived at ha; dsimp only at ha
          split_ifs at ha <;> exact absurd ha List.not_mem_nil
        | audio _ _ _ _ _ _ =>
          unfold stepReceived at ha; dsimp only at ha
          split_ifs at ha <;> exact absurd ha List.not_mem_nil
    · rw [ite_eq_right hh] at ha; exact absurd ha List.not_mem_nil
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    unfold handlerOutcome at hx; dsimp only at hx
    generalize (if st.ticking then st else { st with epochStart := e.reading }) = st0 at hx
    cases ho : e.obs with
    | handed frames rep => exact absurd ho (hne frames rep)
    | asked _ _ _ => rw [ho] at hx; exact absurd hx List.not_mem_nil
    | timer =>
      rw [ho] at hx; unfold stepTimer at hx; dsimp only at hx
      by_cases hh : h = cfg.sender
      · rw [ite_eq_left hh] at hx
        rcases List.mem_append.1 hx with h1 | h1
        · rcases List.mem_append.1 h1 with h1 | h1
          · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h1; exact nofun
          · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h1; exact nofun
        · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h1
          obtain ⟨y', -, rfl⟩ := Option.map_eq_some_iff.1 hd; exact nofun
      · rw [ite_eq_right hh] at hx
        rcases List.mem_append.1 hx with h0 | h0
        · rcases List.mem_append.1 h0 with h1 | h1
          · rcases List.mem_append.1 h1 with h2 | h2
            · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h2; exact nofun
            · split_ifs at h2
              · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h2
                split_ifs at hd
                obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.1 hd; exact nofun
              · exact absurd h2 List.not_mem_nil
          · split_ifs at h1
            · exact absurd h1 List.not_mem_nil
            · rw [List.mem_singleton.1 h1]; exact nofun
        · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h0
          obtain ⟨y', -, rfl⟩ := Option.map_eq_some_iff.1 hd; exact nofun
    | received orig contents br stamp =>
      rw [ho] at hx; unfold stepReceived at hx
      cases contents with
      | ping _ => exact absurd hx List.not_mem_nil
      | pong _ _ _ =>
        unfold receivePong at hx; dsimp only at hx
        by_cases hh : h = cfg.sender
        · simp only [hh, ↓reduceIte] at hx
          split at hx
          · dsimp only at hx; split_ifs at hx
            · rw [List.mem_singleton.1 hx]; exact nofun
            · exact absurd hx List.not_mem_nil
          · exact absurd hx List.not_mem_nil
        · simp only [hh, ↓reduceIte] at hx; exact absurd hx List.not_mem_nil
      | edgeReport _ _ => dsimp only at hx; split_ifs at hx <;> exact absurd hx List.not_mem_nil
      | sync _ => exact absurd hx List.not_mem_nil
      | audio seq first capRead tgt _ _ =>
        dsimp only at hx; split_ifs at hx
        · exact absurd hx List.not_mem_nil
        · dsimp only at hx
          rw [(receiveAudio_fields cfg p h _ e.reading seq first capRead tgt br).2.2.2] at hx
          exact absurd hx List.not_mem_nil
      | feedback _ _ _ => dsimp only at hx; split_ifs at hx <;> exact absurd hx List.not_mem_nil

/-- At a `.handed` event of `cfg.sender` (with `cfg.remotes.Nodup`), filtering `handlerCands` to
`.audioFresh` and destination `j` produces no entry when the handover brings no frames, and else
at most `freshSymCount p st.capCount` entries, each costing `cfg.capBlock` frames. -/
private theorem filter_cands_audioFresh_handed_length (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (hnodup : cfg.remotes.Nodup) (st : HostState H R ℝ) (now : ℝ)
    (frames : List (ℕ × ℝ)) (rep : ℝ) (j : H) :
    let out := (handlerCands cfg cfg.sender
      (handlerOutcome cfg p cfg.sender st ⟨now, .handed frames rep⟩)).filter
      fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = j)
    out.length ≤ (if frames.isEmpty then 0 else freshSymCount p st.capCount)
      ∧ ∀ c ∈ out, c.2.2.isSome = true := by
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have hcc : st0.capCount = st.capCount := by rw [hst0]; split_ifs <;> rfl
  dsimp only
  unfold handlerCands handlerOutcome stepHanded
  dsimp only
  rw [← hst0, ite_eq_left rfl, List.map_nil, List.append_nil]
  have hdst : ∀ (dst : H) (x : H × Msg H R ℝ × ℕ × ℕ),
      x ∈ handedSymbols cfg p st0 now frames rep dst → x.1 = dst := fun dst x hx => by
    unfold handedSymbols at hx; dsimp only at hx
    split_ifs at hx
    · exact absurd hx List.not_mem_nil
    · rcases List.mem_cons.1 hx with rfl | h1
      · rfl
      · obtain ⟨idx, -, rfl⟩ := List.mem_map.1 h1; rfl
    · rw [List.mem_singleton.1 hx]
  have hlen_one : ∀ dst : H, (handedSymbols cfg p st0 now frames rep dst).length
      ≤ (if frames.isEmpty then 0 else freshSymCount p st.capCount) := fun dst => by
    unfold handedSymbols freshSymCount
    dsimp only; rw [hcc]
    split_ifs <;> first | (simp [Nat.add_comm]; done) | (exfalso; tauto)
  have hfilt_sub : ∀ l : List H, l.Nodup →
      (((l.flatMap (handedSymbols cfg p st0 now frames rep)).map
        fun a => (a.1, a.2.1, some a.2.2)).filter
        fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = j)).length
      ≤ (if frames.isEmpty then 0 else freshSymCount p st.capCount) := fun l hl => by
    induction l with
    | nil => simp
    | cons d tl ih =>
      obtain ⟨hdnt, hnd⟩ := List.nodup_cons.1 hl
      rw [List.flatMap_cons, List.map_append, List.filter_append, List.length_append]
      by_cases hdj : d = j
      · subst hdj
        have htl_nil : (((tl.flatMap (handedSymbols cfg p st0 now frames rep)).map
            fun a => (a.1, a.2.1, some a.2.2)).filter
            fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = d)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro c hc
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
          obtain ⟨d', hd', ha'⟩ := List.mem_flatMap.1 ha
          have hne : a.1 ≠ d := by rw [hdst d' a ha']; exact fun h => hdnt (h ▸ hd')
          simp [hne]
        rw [htl_nil, add_zero]
        exact (List.length_filter_le _ _).trans (by rw [List.length_map]; exact hlen_one d)
      · have hd_nil : (((handedSymbols cfg p st0 now frames rep d).map
            fun a => (a.1, a.2.1, some a.2.2)).filter
            fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = j)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro c hc
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
          have hne : a.1 ≠ j := by rw [hdst d a ha]; exact hdj
          simp [hne]
        rw [hd_nil, zero_add]
        exact ih hnd
  exact ⟨hfilt_sub cfg.remotes hnodup, fun c hc => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1; rfl⟩

/-- Every `.audioFresh` log entry on `cfg.sender` to `j` comes from `.handed` events in `view`
that brought frames, at most `freshSymCount p s` entries for the `s`-th handover, all with frame
cost `cfg.capBlock`; and `capCount = (handedObs view).length`. -/
theorem runHost_log_sublist_audioFresh (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hnodup : cfg.remotes.Nodup) (j : H) (view : List (HostEvent H R ℝ)) :
    (runHost Nat.floor Int.floor cfg p cfg.sender view).capCount = (handedObs view).length
      ∧ ((runHost Nat.floor Int.floor cfg p cfg.sender view).log .audioFresh j).Sublist
        ((handedObs view).zipIdx.flatMap fun rs =>
          List.replicate (if rs.1.2 then 0 else freshSymCount p rs.2) (rs.1.1, cfg.capBlock)) := by
  induction view using List.reverseRecOn with
  | nil => simp [runHost, runHostStep, HostState.init, handedObs]
  | append_singleton xs e ih =>
    obtain ⟨hcc, hsub⟩ := ih
    have hstep : runHost Nat.floor Int.floor cfg p cfg.sender (xs ++ [e])
        = (stepHost Nat.floor Int.floor cfg p cfg.sender
            (runHost Nat.floor Int.floor cfg p cfg.sender xs) e).1 := by
      unfold runHost runHostStep; rw [List.foldl_concat]
    rw [hstep]
    have hlog := gate_log_sublist_of_cands (laneBudget cfg p) (sendCost cfg) cfg.rateBound
      e.reading .audioFresh j
      (handlerCands cfg cfg.sender
        (handlerOutcome cfg p cfg.sender (runHost Nat.floor Int.floor cfg p cfg.sender xs) e))
      ((handlerOutcome cfg p cfg.sender
        (runHost Nat.floor Int.floor cfg p cfg.sender xs) e).state.log, [])
    rw [handlerOutcome_log cfg p cfg.sender] at hlog
    have heq : (stepHost Nat.floor Int.floor cfg p cfg.sender
        (runHost Nat.floor Int.floor cfg p cfg.sender xs) e).1.log .audioFresh j
        = ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender
            (runHost Nat.floor Int.floor cfg p cfg.sender xs) e)).foldl
          (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
          ((handlerOutcome cfg p cfg.sender
            (runHost Nat.floor Int.floor cfg p cfg.sender xs) e).state.log, [])).1
            .audioFresh j := by
      rcases e with ⟨now, obs⟩; cases obs <;> rfl
    cases ho : e.obs with
    | handed frames rep =>
      have hhd : handedObs (xs ++ [e]) = handedObs xs ++ [(e.reading, frames.isEmpty)] := by
        simp [handedObs, ho]
      have hzip : (handedObs (xs ++ [e])).zipIdx
          = (handedObs xs).zipIdx ++ [((e.reading, frames.isEmpty), (handedObs xs).length)] := by
        rw [hhd, List.zipIdx_append]; simp
      have he' : e = ⟨e.reading, .handed frames rep⟩ := by
        cases e; simp at ho; subst ho; rfl
      constructor
      · rw [hhd, List.length_append, List.length_singleton, ← hcc, he']
        unfold stepHost stepHanded; dsimp only
        split_ifs <;> rfl
      · rw [heq, handlerOutcome_log cfg p cfg.sender, hzip, List.flatMap_append,
          List.flatMap_singleton, ← hcc]
        rw [he'] at hlog ⊢
        obtain ⟨hlen, hsome⟩ := filter_cands_audioFresh_handed_length cfg p hnodup
          (runHost Nat.floor Int.floor cfg p cfg.sender xs) e.reading frames rep j
        have hmap_eq : (((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender
              (runHost Nat.floor Int.floor cfg p cfg.sender xs)
                ⟨e.reading, .handed frames rep⟩)).filter
            fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = j)).map
              fun c => (e.reading, sendCost cfg c.2.2))
            = List.replicate (((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender
                (runHost Nat.floor Int.floor cfg p cfg.sender xs)
                  ⟨e.reading, .handed frames rep⟩)).filter
              fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = j)).length)
              (e.reading, cfg.capBlock) := by
          refine List.eq_replicate_iff.2 ⟨by simp, fun y hy => ?_⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
          simp [sendCost, hsome c hc]
        rw [hmap_eq] at hlog
        exact hlog.trans (hsub.append (List.replicate_sublist_replicate _ |>.2 hlen))
    | asked _ _ _ | timer | received _ _ _ _ =>
      have hne : ∀ frames rep, e.obs ≠ .handed frames rep := fun frames rep => by
        rw [ho]; exact nofun
      have hhd : handedObs (xs ++ [e]) = handedObs xs := by
        simp [handedObs, ho]
      constructor
      · have hsf := congrArg Prod.fst
          (stepHost_senderFields cfg p cfg.sender
            (runHost Nat.floor Int.floor cfg p cfg.sender xs) e hne)
        exact hsf.trans (hcc.trans (congrArg List.length hhd.symm))
      · have hnil : ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender
            (runHost Nat.floor Int.floor cfg p cfg.sender xs) e)).filter
            fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = j)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc
          have hne' := cands_no_audioFresh_of_ne_handed cfg p cfg.sender _ e hne c hc
          simp [hne']
        rw [heq, handlerOutcome_log cfg p cfg.sender, hhd]
        rw [hnil, List.map_nil, List.append_nil] at hlog
        exact hlog.trans hsub

/-- On a run of `adaptiveCodedSolution`, the `.handed` readings in `sender`'s view at step `n`
are exactly the sender clock readings of `w.source.handed s` for `s < handedNext`, each with
whether the handover of block `s` brought no frames. -/
theorem handedObs_run (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {w : World H R} (hs : w.sender = cfg.sender) (la : ℕ+) (n : ℕ) :
    handedObs ((((adaptiveCodedSolution cfg p).states w la n).views cfg.sender).map
        toHostEvent)
      = (List.range ((adaptiveCodedSolution cfg p).states w la n).handedNext).map
          fun s => ((w.clock cfg.sender).read (w.source.handed s),
            ((w.source.brings s).map fun k => (k, w.target k)).isEmpty) := by
  induction n with
  | zero => simp [CodedSolution.states, CodedState.start, State.start, handedObs]
  | succ n ih =>
    set st := (adaptiveCodedSolution cfg p).states w la n with hst
    change handedObs (((st.step (adaptiveCodedSolution cfg p) w la).views cfg.sender).map
        toHostEvent)
      = (List.range (st.step (adaptiveCodedSolution cfg p) w la).handedNext).map
          fun s => ((w.clock cfg.sender).read (w.source.handed s),
            ((w.source.brings s).map fun k => (k, w.target k)).isEmpty)
    unfold CodedState.step
    cases he : earliest (st.toState.key w) st.toState.due with
    | none => exact ih
    | some d =>
      cases d with
      | handed b =>
        have hearl : ∀ {α : Type} (key : α → Time × ℕ) (l : List α) (x : α),
            earliest key l = some x → x ∈ l := by
          intro α key l; induction l with
          | nil => intro _ h; cases h
          | cons a tl ih =>
            intro x hx; unfold earliest at hx
            cases htl : earliest key tl with
            | none => rw [htl] at hx; cases hx; exact List.mem_cons_self
            | some y =>
              rw [htl] at hx; dsimp only at hx; split_ifs at hx
              · cases hx; exact List.mem_cons_self
              · cases hx; exact List.mem_cons_of_mem _ (ih x htl)
        have hmem := hearl _ _ _ he
        have hb : b = st.handedNext := by
          unfold State.due at hmem
          rcases List.mem_cons.1 hmem with heq | h1
          · exact Due.handed.inj heq
          · rcases List.mem_append.1 h1 with h2 | h2
            · rcases List.mem_append.1 h2 with h3 | h3
              · obtain ⟨r, -, hr⟩ := List.mem_map.1 h3; cases hr
              · obtain ⟨q, -, hq⟩ := List.mem_map.1 h3; cases hq
            · obtain ⟨q, -, hq⟩ := List.mem_map.1 h2; cases hq
        dsimp only
        rw [handle_views_eq, hs, Function.update_self, hb, List.map_append, List.map_singleton,
          List.range_succ, List.map_append, List.map_singleton]
        simp only [handedObs, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, toHostEvent, toObs]
        exact congrArg (· ++ _) ih
      | asked r b =>
        dsimp only
        rw [handle_views_eq, (handle_counts (adaptiveCodedSolution cfg p) w la _ _ _ _).1, ← ih]
        by_cases hh : cfg.sender = w.host r
        · rw [hh, Function.update_self, List.map_append, List.map_singleton]
          simp [handedObs, toHostEvent, toObs]
        · rw [Function.update_of_ne hh]
      | arrival q =>
        dsimp only
        cases hq : st.inFlight[q]? with
        | none => exact ih
        | some u =>
          dsimp only
          rw [handle_views_eq, (handle_counts (adaptiveCodedSolution cfg p) w la _ _ _ _).1]
          dsimp only; rw [← ih]
          by_cases hh : cfg.sender = u.destination
          · rw [hh, Function.update_self, List.map_append, List.map_singleton]
            simp [handedObs, toHostEvent, toObs]
          · rw [Function.update_of_ne hh]
      | timer q =>
        dsimp only
        cases hq : st.timers[q]? with
        | none => exact ih
        | some u =>
          dsimp only
          rw [handle_views_eq, (handle_counts (adaptiveCodedSolution cfg p) w la _ _ _ _).1]
          dsimp only; rw [← ih]
          by_cases hh : cfg.sender = u.host
          · rw [hh, Function.update_self, List.map_append, List.map_singleton]
            simp [handedObs, toHostEvent, toObs]
          · rw [Function.update_of_ne hh]

/-- In any interval `[a, a + M)`, the sum of `freshSymCount p s` is at most
`M + p.fecParities * (M / p.fecK + 1)`. -/
theorem sum_freshSymCount_range'_le (p : ProtocolParams ℝ) (a M : ℕ) :
    ((List.range' a M).map (freshSymCount p)).sum ≤ M + p.fecParities * (M / (p.fecK : ℕ) + 1) := by
  set k : ℕ := (p.fecK : ℕ) with hk
  have hkpos : 0 < k := p.fecK.pos
  have hsplit : ((List.range' a M).map (freshSymCount p)).sum
      = M + p.fecParities * ((List.range' a M).countP fun s => decide ((s + 1) % k = 0)) := by
    induction M generalizing a with
    | zero => simp
    | succ M ih =>
      rw [List.range'_succ, List.map_cons, List.sum_cons, List.countP_cons, ih (a + 1)]
      unfold freshSymCount; rw [← hk]
      by_cases h : (a + 1) % k = 0
      · rw [ite_eq_left h, decide_eq_true h]; simp only [ite_true]; ring
      · rw [ite_eq_right h, decide_eq_false h]; simp only [Bool.false_eq_true, ite_false]; ring
  rw [hsplit]
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) M
  have hcard : ((List.range' a M).filter fun s => decide ((s + 1) % k = 0)).length
      ≤ M / k + 1 := by
    set L := (List.range' a M).filter fun s => decide ((s + 1) % k = 0) with hL
    have hnd : L.Nodup := (List.nodup_range' (s := a) (n := M)).filter _
    have hinj : (L.map fun s => (s + 1) / k).Nodup := by
      refine hnd.map_on fun s₁ hs₁ s₂ hs₂ heq => ?_
      have h1 : (s₁ + 1) % k = 0 := of_decide_eq_true (List.mem_filter.1 hs₁).2
      have h2 : (s₂ + 1) % k = 0 := of_decide_eq_true (List.mem_filter.1 hs₂).2
      have hd1 : k * ((s₁ + 1) / k) = s₁ + 1 := by
        have := Nat.div_add_mod (s₁ + 1) k; omega
      have hd2 : k * ((s₂ + 1) / k) = s₂ + 1 := by
        have := Nat.div_add_mod (s₂ + 1) k; omega
      rw [heq] at hd1; omega
    have hsub := hinj.subperm (l₂ := List.range' (a / k + 1) (M / k + 1)) fun q hq => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hq
      obtain ⟨hsr, hmod⟩ := List.mem_filter.1 hs
      obtain ⟨hlo, hhi⟩ := List.mem_range'_1.1 hsr
      have hmod0 : (s + 1) % k = 0 := of_decide_eq_true hmod
      have hqmul : k * ((s + 1) / k) = s + 1 := by
        have := Nat.div_add_mod (s + 1) k; omega
      have h1 : a / k + 1 ≤ (s + 1) / k := by
        have hma : k * (a / k) ≤ a := Nat.mul_div_le a k
        have hlt : k * (a / k) < k * ((s + 1) / k) := by omega
        have := (Nat.mul_lt_mul_left hkpos).1 hlt
        omega
      have h2 : (s + 1) / k < a / k + 1 + (M / k + 1) := by
        have hm1 : k * (a / k) + a % k = a := Nat.div_add_mod a k
        have hm2 : k * (M / k) + M % k = M := Nat.div_add_mod M k
        have hr1 : a % k < k := Nat.mod_lt a hkpos
        have hr2 : M % k < k := Nat.mod_lt M hkpos
        have hlt : k * ((s + 1) / k) < k * (a / k + 1 + (M / k + 1)) := by nlinarith
        exact (Nat.mul_lt_mul_left hkpos).1 hlt
      exact List.mem_range'_1.2 ⟨h1, h2⟩
    have := hsub.length_le
    rw [List.length_map, List.length_range'] at this
    exact this
  rwa [List.countP_eq_length_filter]

/-- Number of `.audioFresh` symbols to one remote at the handover of block `s`: none when the
handover brings no frames. -/
def broughtSymCount (p : ProtocolParams ℝ) (w : World H R) (s : ℕ) : ℕ :=
  if ((w.source.brings s).map fun k => (k, w.target k)).isEmpty then 0 else freshSymCount p s

/-- **`.audioFresh` room from the handovers that brought frames
(`hasRoom_audioFresh_of_window`):** when the sender handles block `b'` (at step `n` with
`handedNext = b'`), if every block more than `M` before `b'` whose handover brought frames was
handed over strictly more than `cfg.rateBound` sender-clock seconds earlier, and
`M + p.fecParities * (M / p.fecK + 1) + (p.fecParities + 1) ≤ p.freshMsgs` with
`p.freshMsgs * cfg.capBlock ≤ p.freshFrames`, then `.audioFresh` to `j` has room
`(p.fecParities + 1)` messages and `(p.fecParities + 1) * cfg.capBlock` frames. Handovers that
brought no frames do not count: the sender sends nothing for them. -/
theorem hasRoom_audioFresh_of_window {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    (hnodup : cfg.remotes.Nodup) {w : World H R} (hs : w.sender = cfg.sender) {la : ℕ+}
    (j : H) {b' M n : ℕ}
    (hnext : ((adaptiveCodedSolution cfg p).states w la n).handedNext = b')
    (htime : (adaptiveCodedSolution cfg p).eventTime w la n = w.source.handed b')
    (hwin : ∀ s, s + M < b' → w.source.brings s ≠ [] →
      (w.clock cfg.sender).read (w.source.handed s)
        < (w.clock cfg.sender).read (w.source.handed b') - cfg.rateBound)
    (hmsg : M + p.fecParities * (M / (p.fecK : ℕ) + 1) + (p.fecParities + 1) ≤ p.freshMsgs)
    (hfr : p.freshMsgs * cfg.capBlock ≤ p.freshFrames) :
    HasRoom cfg p (hostAt cfg p w la n cfg.sender).log
      ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) .audioFresh j
      (p.fecParities + 1) ((p.fecParities + 1) * cfg.capBlock) := by
  set now := (w.clock cfg.sender).read (w.source.handed b') with hnow
  rw [htime]
  have hsub := (runHost_log_sublist_audioFresh cfg p hnodup j
    ((((adaptiveCodedSolution cfg p).states w la n).views cfg.sender).map toHostEvent)).2
  rw [handedObs_run cfg p hs la n, hnext] at hsub
  have hzip_eq : ∀ (g : ℕ → ℝ × Bool) (m : ℕ),
      ((List.range m).map g).zipIdx = (List.range m).map fun s => (g s, s) := fun g m => by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.zipIdx_append, ih,
        List.map_append, List.map_singleton]
      simp
  rw [hzip_eq _ b', List.flatMap_map] at hsub
  have hfilt := hsub.filter (fun x : ℝ × ℕ => decide (now - x.1 ≤ cfg.rateBound))
  have hlen_flat : ∀ (l : List ℕ),
      ((l.flatMap fun s => List.replicate (broughtSymCount p w s)
          ((w.clock cfg.sender).read (w.source.handed s), cfg.capBlock)).filter
        fun x => decide (now - x.1 ≤ cfg.rateBound)).length
      = ((l.filter fun s =>
          decide (now - (w.clock cfg.sender).read (w.source.handed s) ≤ cfg.rateBound)).map
        (broughtSymCount p w)).sum := fun l => by
    induction l with
    | nil => simp
    | cons s tl ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
      by_cases hc : now - (w.clock cfg.sender).read (w.source.handed s) ≤ cfg.rateBound
      · have hct : decide (now - (w.clock cfg.sender).read (w.source.handed s) ≤ cfg.rateBound)
            = true := decide_eq_true hc
        rw [hct]; simp only [List.filter_replicate, hct, ↓reduceIte, List.length_replicate,
          List.map_cons, List.sum_cons]
      · have hcf : decide (now - (w.clock cfg.sender).read (w.source.handed s) ≤ cfg.rateBound)
            = false := decide_eq_false hc
        rw [hcf]; simp only [List.filter_replicate, hcf, Bool.false_eq_true, ↓reduceIte,
          List.length_nil, zero_add]
  have hsum : (((List.range b').filter fun s =>
        decide (now - (w.clock cfg.sender).read (w.source.handed s) ≤ cfg.rateBound)).map
      (broughtSymCount p w)).sum ≤ M + p.fecParities * (M / (p.fecK : ℕ) + 1) := by
    have hsplit : List.range b' = List.range (b' - M) ++ List.range' (b' - M) (min b' M) := by
      rw [List.range_eq_range', List.range_eq_range']
      have h := (List.range'_append (s := 0) (m := b' - M) (n := min b' M) (step := 1)).symm
      simpa [show b' - M + min b' M = b' by omega] using h
    rw [hsplit, List.filter_append, List.map_append, List.sum_append]
    have hpre : (((List.range (b' - M)).filter fun s =>
          decide (now - (w.clock cfg.sender).read (w.source.handed s) ≤ cfg.rateBound)).map
        (broughtSymCount p w)).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨s, hs_mem, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hs_r, hs_w⟩ := List.mem_filter.1 hs_mem
      have hslt : s < b' - M := List.mem_range.1 hs_r
      by_cases hl : ((w.source.brings s).map fun k => (k, w.target k)).isEmpty = true
      · exact ite_eq_left hl
      · exfalso
        have h1 := hwin s (by omega) fun h0 => hl (by rw [h0]; rfl)
        have h2 : now - (w.clock cfg.sender).read (w.source.handed s) ≤ cfg.rateBound :=
          of_decide_eq_true hs_w
        linarith
    rw [hpre, zero_add]
    have hle : (((List.range' (b' - M) (min b' M)).filter fun s =>
          decide (now - (w.clock cfg.sender).read (w.source.handed s) ≤ cfg.rateBound)).map
        (broughtSymCount p w)).sum
        ≤ (((List.range' (b' - M) (min b' M)).filter fun s =>
          decide (now - (w.clock cfg.sender).read (w.source.handed s) ≤ cfg.rateBound)).map
        (freshSymCount p)).sum := List.sum_le_sum fun s _ => by
      unfold broughtSymCount
      split_ifs
      · exact Nat.zero_le _
      · exact le_rfl
    refine hle.trans (((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans ?_)
    have hmin_sub : (List.range' (b' - M) (min b' M)).Sublist (List.range' (b' - M) M) := by
      have hsp : List.range' (b' - M) M
          = List.range' (b' - M) (min b' M) ++ List.range' (b' - M + min b' M) (M - min b' M) := by
        have h := (List.range'_append (s := b' - M) (m := min b' M) (n := M - min b' M)
          (step := 1)).symm
        simpa [show min b' M + (M - min b' M) = M by omega] using h
      rw [hsp]; exact List.sublist_append_left _ _
    exact ((hmin_sub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans
      (sum_freshSymCount_range'_le p (b' - M) M)
  have hlen : ((hostAt cfg p w la n cfg.sender).log .audioFresh j |>.filter
      fun x => decide (now - x.1 ≤ cfg.rateBound)).length
      ≤ M + p.fecParities * (M / (p.fecK : ℕ) + 1) :=
    (hfilt.length_le.trans (hlen_flat (List.range b')).le).trans hsum
  have hcost : ∀ x ∈ ((hostAt cfg p w la n cfg.sender).log .audioFresh j |>.filter
      fun x => decide (now - x.1 ≤ cfg.rateBound)), x.2 = cfg.capBlock := fun x hx => by
    have hm := hfilt.subset hx
    obtain ⟨s, -, hs'⟩ := List.mem_flatMap.1 (List.mem_filter.1 hm).1
    exact congrArg Prod.snd (List.eq_of_mem_replicate hs')
  have hsum_eq : ((((hostAt cfg p w la n cfg.sender).log .audioFresh j).filter
      fun x => decide (now - x.1 ≤ cfg.rateBound)).map Prod.snd).sum
      = (((hostAt cfg p w la n cfg.sender).log .audioFresh j).filter
        fun x => decide (now - x.1 ≤ cfg.rateBound)).length * cfg.capBlock := by
    set L := ((hostAt cfg p w la n cfg.sender).log .audioFresh j).filter
      fun x => decide (now - x.1 ≤ cfg.rateBound)
    have hrep : L.map Prod.snd = List.replicate L.length cfg.capBlock := by
      refine List.eq_replicate_iff.2 ⟨by simp, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hcost x hx
    rw [hrep, List.sum_replicate, smul_eq_mul]
  constructor
  · exact (Nat.add_le_add_right hlen _).trans hmsg
  · rw [hsum_eq, ← Nat.add_mul]
    exact (Nat.mul_le_mul_right cfg.capBlock ((Nat.add_le_add_right hlen _).trans hmsg)).trans hfr

/-- **Calm-window `.audioFresh` room (`hasRoom_audioFresh_of_handed_gap`):** the room of
`hasRoom_audioFresh_of_window` when either `b' < M` or block `b' - M` was handed over strictly
more than `cfg.rateBound` sender-clock seconds earlier. -/
theorem hasRoom_audioFresh_of_handed_gap {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    (hnodup : cfg.remotes.Nodup) {w : World H R} (hs : w.sender = cfg.sender) {la : ℕ+}
    (j : H) {b' M n : ℕ}
    (hnext : ((adaptiveCodedSolution cfg p).states w la n).handedNext = b')
    (htime : (adaptiveCodedSolution cfg p).eventTime w la n = w.source.handed b')
    (hgap : b' < M ∨ (w.clock cfg.sender).read (w.source.handed (b' - M))
      < (w.clock cfg.sender).read (w.source.handed b') - cfg.rateBound)
    (hmsg : M + p.fecParities * (M / (p.fecK : ℕ) + 1) + (p.fecParities + 1) ≤ p.freshMsgs)
    (hfr : p.freshMsgs * cfg.capBlock ≤ p.freshFrames) :
    HasRoom cfg p (hostAt cfg p w la n cfg.sender).log
      ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) .audioFresh j
      (p.fecParities + 1) ((p.fecParities + 1) * cfg.capBlock) := by
  refine hasRoom_audioFresh_of_window hnodup hs j hnext htime (fun s hsM _ => ?_) hmsg hfr
  rcases hgap with hlt | hlt
  · omega
  · exact lt_of_le_of_lt ((w.clock cfg.sender).strictMono.monotone
      (w.source.handed_mono (show s ≤ b' - M by omega))) hlt

/-- **Sufficient condition for `CanSend` from the handovers that brought frames**
(`canSend_of_window`): for any block `b'` that the capture device still has at its handover,
`CanSend` holds whenever (a) every block more than `M` before `b'` whose handover brought frames
was handed over more than `cfg.rateBound` sender-clock seconds earlier, and (b) `M` fits in
`p.freshMsgs` and `p.freshFrames`. -/
theorem canSend_of_window {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (p : ProtocolParams ℝ) (hnodup : (ToldConfig.ofTold m).remotes.Nodup)
    (la : ℕ+) (j : H) {b' M : ℕ} (hkept : w.source.kept b' = true)
    (hwin : ∀ s, s + M < b' → w.source.brings s ≠ [] →
      (w.clock m.sender).read (w.source.handed s)
        < (w.clock m.sender).read (w.source.handed b') - (ToldConfig.ofTold m).rateBound)
    (hmsg : M + p.fecParities * (M / (p.fecK : ℕ) + 1) + (p.fecParities + 1) ≤ p.freshMsgs)
    (hfr : p.freshMsgs * (ToldConfig.ofTold m).capBlock ≤ p.freshFrames) :
    CanSend (ToldConfig.ofTold m) p w la j b' := by
  intro n hat
  set cfg := ToldConfig.ofTold m with hcfg
  have hstep_hd : ((adaptiveCodedSolution cfg p).states w la n).handedNext = b'
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n = w.source.handed b' := by
    have hst := (adaptiveCodedSolution cfg p).states w la n
    have hview : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views cfg.sender
        = ((adaptiveCodedSolution cfg p).states w la n).views cfg.sender
          ++ [⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n),
            .handed ((w.source.brings b').map fun k => (k, w.target k)) (w.source.reported b')⟩] :=
      hat
    change (((adaptiveCodedSolution cfg p).states w la n).step (adaptiveCodedSolution cfg p)
        w la).views cfg.sender = _ at hview
    unfold CodedState.step at hview
    cases he : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
        ((adaptiveCodedSolution cfg p).states w la n).toState.due with
    | none =>
      rw [he] at hview
      have hlen := congrArg List.length hview; simp at hlen
    | some ev =>
      rw [he] at hview
      cases ev with
      | handed b =>
        dsimp only at hview
        have hcs : cfg.sender = m.sender := rfl
        rw [handle_views_eq, hw.sender_eq, ← hcs, Function.update_self] at hview
        have hcons := List.append_inj_right' hview rfl
        have hobs := congrArg Event.observation (List.cons.inj hcons).1
        have hblk_eq : (w.source.brings b).map (fun k => (k, w.target k))
            = (w.source.brings b').map (fun k => (k, w.target k)) :=
          (Observation.handed.inj hobs).1
        have hbb' : b = b' := CaptureDevice.eq_of_brings_eq hkept
          (List.map_injective_iff.2 (fun x y h => (Prod.mk.inj h).1) hblk_eq)
        subst hbb'
        have hearl : ∀ {α : Type} (key : α → Time × ℕ) (l : List α) (x : α),
            earliest key l = some x → x ∈ l := by
          intro α key l; induction l with
          | nil => intro _ h; cases h
          | cons a tl ih =>
            intro x hx; unfold earliest at hx
            cases htl : earliest key tl with
            | none => rw [htl] at hx; cases hx; exact List.mem_cons_self
            | some y =>
              rw [htl] at hx; dsimp only at hx; split_ifs at hx
              · cases hx; exact List.mem_cons_self
              · cases hx; exact List.mem_cons_of_mem _ (ih x htl)
        have hmem := hearl _ _ _ he
        have hbnext : b = ((adaptiveCodedSolution cfg p).states w la n).handedNext := by
          unfold State.due at hmem
          rcases List.mem_cons.1 hmem with h1 | h1
          · exact Due.handed.inj h1
          · rcases List.mem_append.1 h1 with h2 | h2
            · rcases List.mem_append.1 h2 with h3 | h3
              · obtain ⟨r, -, hr⟩ := List.mem_map.1 h3; cases hr
              · obtain ⟨q, -, hq⟩ := List.mem_map.1 h3; cases hq
            · obtain ⟨q, -, hq⟩ := List.mem_map.1 h2; cases hq
        refine ⟨hbnext.symm, ?_⟩
        unfold CodedSolution.eventTime
        rw [he]; rfl
      | asked r b =>
        dsimp only at hview; rw [handle_views_eq] at hview
        by_cases hh : cfg.sender = w.host r
        · rw [hh, Function.update_self] at hview
          have hcons := List.append_inj_right' hview rfl
          exact absurd (congrArg Event.observation (List.cons.inj hcons).1) nofun
        · rw [Function.update_of_ne hh] at hview
          have hlen := congrArg List.length hview; simp at hlen
      | arrival q =>
        dsimp only at hview
        cases hq : ((adaptiveCodedSolution cfg p).states w la n).inFlight[q]? with
        | none =>
          rw [hq] at hview; have hlen := congrArg List.length hview; simp at hlen
        | some u =>
          rw [hq] at hview; dsimp only at hview; rw [handle_views_eq] at hview
          by_cases hh : cfg.sender = u.destination
          · rw [hh, Function.update_self] at hview
            have hcons := List.append_inj_right' hview rfl
            exact absurd (congrArg Event.observation (List.cons.inj hcons).1) nofun
          · rw [Function.update_of_ne hh] at hview
            have hlen := congrArg List.length hview; simp at hlen
      | timer q =>
        dsimp only at hview
        cases hq : ((adaptiveCodedSolution cfg p).states w la n).timers[q]? with
        | none =>
          rw [hq] at hview; have hlen := congrArg List.length hview; simp at hlen
        | some u =>
          rw [hq] at hview; dsimp only at hview; rw [handle_views_eq] at hview
          by_cases hh : cfg.sender = u.host
          · rw [hh, Function.update_self] at hview
            have hcons := List.append_inj_right' hview rfl
            exact absurd (congrArg Event.observation (List.cons.inj hcons).1) nofun
          · rw [Function.update_of_ne hh] at hview
            have hlen := congrArg List.length hview; simp at hlen
  obtain ⟨hnext, htime⟩ := hstep_hd
  refine ⟨fun hnil => ?_,
    hasRoom_audioFresh_of_window hnodup hw.sender_eq j hnext htime hwin hmsg hfr⟩
  have hk := (handed_isEmpty_iff hw b').1 (by rw [hnil]; rfl)
  rw [hkept] at hk
  cases hk

/-- **Sufficient condition for `CanSend` via handed gap** (`canSend_of_handed_gap`):
`canSend_of_window` when block `b' - M` was handed over more than `cfg.rateBound` sender-clock
seconds earlier (or `b' < M`). -/
theorem canSend_of_handed_gap {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (p : ProtocolParams ℝ) (hnodup : (ToldConfig.ofTold m).remotes.Nodup)
    (la : ℕ+) (j : H) {b' M : ℕ} (hkept : w.source.kept b' = true)
    (hgap : b' < M ∨ (w.clock m.sender).read (w.source.handed (b' - M))
      < (w.clock m.sender).read (w.source.handed b') - (ToldConfig.ofTold m).rateBound)
    (hmsg : M + p.fecParities * (M / (p.fecK : ℕ) + 1) + (p.fecParities + 1) ≤ p.freshMsgs)
    (hfr : p.freshMsgs * (ToldConfig.ofTold m).capBlock ≤ p.freshFrames) :
    CanSend (ToldConfig.ofTold m) p w la j b' := by
  refine canSend_of_window hw p hnodup la j hkept (fun s hsM _ => ?_) hmsg hfr
  rcases hgap with hlt | hlt
  · omega
  · exact lt_of_le_of_lt ((w.clock m.sender).strictMono.monotone
      (w.source.handed_mono (show s ≤ b' - M by omega))) hlt

end FreshAudioLane

/-! ## Section 3 — Retransmission Audio Lane Room (`.audioRetx`) -/

section RetxAudioLane

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Every candidate emitted by `stepHost` on `cfg.sender` at a non-`.feedback` event has
lane `≠ .audioRetx`. -/
private theorem cands_no_audioRetx_of_ne_feedback (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ)
    (hne : ∀ orig ep miss stats br stp, e.obs ≠ .received orig (.feedback ep miss stats) br stp) :
    ∀ c ∈ handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e),
      c.2.1.lane ≠ .audioRetx := by
  intro c hc
  unfold handlerCands at hc
  rcases List.mem_append.1 hc with hm | hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [ite_eq_left rfl] at ha
    unfold handlerOutcome at ha; dsimp only at ha
    generalize (if st.ticking = true then st else { st with epochStart := e.reading }) = st0 at ha
    cases ho : e.obs with
    | handed frames rep =>
      rw [ho] at ha; dsimp only at ha
      obtain ⟨dst, -, ha'⟩ := List.mem_flatMap.1
        (show a ∈ cfg.remotes.flatMap (handedSymbols cfg p st0 e.reading frames rep) from ha)
      unfold handedSymbols at ha'; dsimp only at ha'
      split_ifs at ha'
      · exact absurd ha' List.not_mem_nil
      · rcases List.mem_cons.1 ha' with rfl | h1
        · exact nofun
        · obtain ⟨idx, -, rfl⟩ := List.mem_map.1 h1; exact nofun
      · rw [List.mem_singleton.1 ha']; exact nofun
    | asked _ _ _ => rw [ho] at ha; exact absurd ha List.not_mem_nil
    | timer =>
      rw [ho] at ha; unfold stepTimer at ha; dsimp only at ha
      rw [ite_eq_left rfl] at ha; exact absurd ha List.not_mem_nil
    | received orig contents br stamp =>
      rw [ho] at ha; dsimp only at ha
      cases contents with
      | feedback ep miss stats => exact absurd ho (hne orig ep miss stats br stamp)
      | ping _ | pong _ _ _ | sync _ => exact absurd ha List.not_mem_nil
      | edgeReport _ _ =>
        unfold stepReceived at ha; dsimp only at ha
        split_ifs at ha <;> exact absurd ha List.not_mem_nil
      | audio _ _ _ _ _ _ =>
        unfold stepReceived at ha; dsimp only at ha
        split_ifs at ha <;> exact absurd ha List.not_mem_nil
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    unfold handlerOutcome at hx; dsimp only at hx
    generalize (if st.ticking then st else { st with epochStart := e.reading }) = st0 at hx
    cases ho : e.obs with
    | handed _ _ | asked _ _ _ => rw [ho] at hx; exact absurd hx List.not_mem_nil
    | timer =>
      rw [ho] at hx; unfold stepTimer at hx; dsimp only at hx
      rw [ite_eq_left rfl] at hx
      rcases List.mem_append.1 hx with h1 | h1
      · rcases List.mem_append.1 h1 with h1 | h1
        · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h1; exact nofun
        · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h1; exact nofun
      · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h1
        obtain ⟨y', -, rfl⟩ := Option.map_eq_some_iff.1 hd; exact nofun
    | received orig contents br stamp =>
      rw [ho] at hx; unfold stepReceived at hx
      cases contents with
      | ping _ => exact absurd hx List.not_mem_nil
      | pong _ _ _ =>
        unfold receivePong at hx; dsimp only at hx
        simp only [↓reduceIte] at hx
        split at hx
        · dsimp only at hx; split_ifs at hx
          · rw [List.mem_singleton.1 hx]; exact nofun
          · exact absurd hx List.not_mem_nil
        · exact absurd hx List.not_mem_nil
      | edgeReport _ _ => dsimp only at hx; split_ifs at hx <;> exact absurd hx List.not_mem_nil
      | sync _ => exact absurd hx List.not_mem_nil
      | audio _ _ _ _ _ _ =>
        dsimp only at hx; simp only [↓reduceIte] at hx; exact absurd hx List.not_mem_nil
      | feedback ep miss stats => exact absurd ho (hne orig ep miss stats br stamp)

/-- Every entry in `st.log .audioRetx j` on `cfg.sender` has frame cost `cfg.capBlock`. -/
theorem runHost_log_audioRetx_cost (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (j : H)
    (view : List (HostEvent H R ℝ)) :
    ∀ x ∈ (runHost Nat.floor Int.floor cfg p cfg.sender view).log .audioRetx j,
      x.2 = cfg.capBlock := by
  induction view using List.reverseRecOn with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | append_singleton xs e ih =>
    intro x hx
    have hstep : (runHost Nat.floor Int.floor cfg p cfg.sender (xs ++ [e])).log
        = (stepHost Nat.floor Int.floor cfg p cfg.sender
            (runHost Nat.floor Int.floor cfg p cfg.sender xs) e).1.log := by
      unfold runHost runHostStep; rw [List.foldl_concat]
    rw [hstep] at hx
    have hlog := gate_log_sublist_of_cands (laneBudget cfg p) (sendCost cfg) cfg.rateBound
      e.reading .audioRetx j
      (handlerCands cfg cfg.sender
        (handlerOutcome cfg p cfg.sender (runHost Nat.floor Int.floor cfg p cfg.sender xs) e))
      ((handlerOutcome cfg p cfg.sender
        (runHost Nat.floor Int.floor cfg p cfg.sender xs) e).state.log, [])
    rw [handlerOutcome_log cfg p cfg.sender] at hlog
    have heq : (stepHost Nat.floor Int.floor cfg p cfg.sender
        (runHost Nat.floor Int.floor cfg p cfg.sender xs) e).1.log .audioRetx j
        = ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender
            (runHost Nat.floor Int.floor cfg p cfg.sender xs) e)).foldl
          (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
          ((handlerOutcome cfg p cfg.sender
            (runHost Nat.floor Int.floor cfg p cfg.sender xs) e).state.log, [])).1
            .audioRetx j := by
      rcases e with ⟨now, obs⟩; cases obs <;> rfl
    rw [heq, handlerOutcome_log cfg p cfg.sender] at hx
    rcases List.mem_append.1 (hlog.subset hx) with hold | hnew
    · exact ih x hold
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hnew
      have hlane : c.2.1.lane = .audioRetx := (of_decide_eq_true (List.mem_filter.1 hc).2).1
      unfold handlerCands at hc
      rcases List.mem_append.1 (List.mem_filter.1 hc).1 with ha | hctrl
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha; rfl
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hctrl
        exfalso
        have hno_ctrl : ∀ z ∈ (handlerOutcome cfg p cfg.sender
            (runHost Nat.floor Int.floor cfg p cfg.sender xs) e).ctrl, z.2.lane ≠ .audioRetx := by
          intro z hz
          unfold handlerOutcome at hz; dsimp only at hz
          generalize (if (runHost Nat.floor Int.floor cfg p cfg.sender xs).ticking then _ else _)
            = st0 at hz
          cases ho : e.obs with
          | handed _ _ | asked _ _ _ => rw [ho] at hz; exact absurd hz List.not_mem_nil
          | timer =>
            rw [ho] at hz; unfold stepTimer at hz; dsimp only at hz; rw [ite_eq_left rfl] at hz
            rcases List.mem_append.1 hz with h1 | h1
            · rcases List.mem_append.1 h1 with h1 | h1
              · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h1; exact nofun
              · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h1; exact nofun
            · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h1
              obtain ⟨y', -, rfl⟩ := Option.map_eq_some_iff.1 hd; exact nofun
          | received orig contents br stamp =>
            rw [ho] at hz; unfold stepReceived at hz
            cases contents with
            | ping _ => exact absurd hz List.not_mem_nil
            | pong _ _ _ =>
              unfold receivePong at hz; dsimp only at hz; simp only [↓reduceIte] at hz
              split at hz
              · dsimp only at hz; split_ifs at hz
                · rw [List.mem_singleton.1 hz]; exact nofun
                · exact absurd hz List.not_mem_nil
              · exact absurd hz List.not_mem_nil
            | edgeReport _ _ =>
              dsimp only at hz; split_ifs at hz <;> exact absurd hz List.not_mem_nil
            | sync _ => exact absurd hz List.not_mem_nil
            | audio _ _ _ _ _ _ =>
              dsimp only at hz; simp only [↓reduceIte] at hz; exact absurd hz List.not_mem_nil
            | feedback _ _ _ =>
              dsimp only at hz; simp only [↓reduceIte] at hz; exact absurd hz List.not_mem_nil
        exact hno_ctrl y hy hlane

/-- **`.audioRetx` room from message count alone** (`hasRoom_audioRetx_of_msg_le`): because every
`.audioRetx` log entry on `cfg.sender` costs exactly `cfg.capBlock` frames, whenever the recent
`.audioRetx` log length plus `k` is at most `p.retxMsgs` and `p.retxMsgs * cfg.capBlock ≤
p.retxFrames`, `.audioRetx` has room `k` messages and `k * cfg.capBlock` frames. -/
theorem hasRoom_audioRetx_of_msg_le (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (j : H) (n k : ℕ) (now : ℝ)
    (hmsg : (((hostAt cfg p w la n cfg.sender).log .audioRetx j).filter
        fun x => decide (now - x.1 ≤ cfg.rateBound)).length + k ≤ p.retxMsgs)
    (hfr : p.retxMsgs * cfg.capBlock ≤ p.retxFrames) :
    HasRoom cfg p (hostAt cfg p w la n cfg.sender).log now .audioRetx j k (k * cfg.capBlock) := by
  set L := ((hostAt cfg p w la n cfg.sender).log .audioRetx j).filter
    fun x => decide (now - x.1 ≤ cfg.rateBound) with hL
  have hcost : ∀ x ∈ L, x.2 = cfg.capBlock := fun x hx =>
    runHost_log_audioRetx_cost cfg p j _ x (List.mem_filter.1 hx).1
  have hsum : (L.map Prod.snd).sum = L.length * cfg.capBlock := by
    have hrep : L.map Prod.snd = List.replicate L.length cfg.capBlock := by
      refine List.eq_replicate_iff.2 ⟨by simp, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hcost x hx
    rw [hrep, List.sum_replicate, smul_eq_mul]
  refine ⟨hmsg, ?_⟩
  change (L.map Prod.snd).sum + k * cfg.capBlock ≤ p.retxFrames
  rw [hsum, ← Nat.add_mul]
  exact (Nat.mul_le_mul_right cfg.capBlock hmsg).trans hfr

private theorem foldl_retransmissionStep_length_le (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      acc.1.length ≤ p.arqBatchCap →
      (q.foldl (retransmissionStep cfg p st origin now) acc).1.length ≤ p.arqBatchCap
  | [], _, h => h
  | s :: q, acc, h => by
    rw [List.foldl_cons]
    refine foldl_retransmissionStep_length_le cfg p st origin now q _ ?_
    unfold retransmissionStep
    split_ifs with hc
    · cases st.cache.find? _ with
      | none => exact h
      | some e => simp only [List.length_append, List.length_singleton]; exact hc.1
    · exact h

private theorem foldl_retransmissionStep_dst (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      (∀ y ∈ acc.1, y.1 = origin) →
      ∀ y ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).1, y.1 = origin
  | [], _, h => h
  | s :: q, acc, h => by
    intro y hy; rw [List.foldl_cons] at hy
    refine foldl_retransmissionStep_dst cfg p st origin now q _ (fun z hz => ?_) y hy
    unfold retransmissionStep at hz
    split_ifs at hz
    · cases hf : st.cache.find? _ with
      | none => rw [hf] at hz; exact h z hz
      | some e =>
        rw [hf] at hz
        rcases List.mem_append.1 hz with hz1 | hz1
        · exact h z hz1
        · rw [List.mem_singleton.1 hz1]
    · exact h z hz

private theorem filter_cands_audioRetx_spec (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (j : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e)).filter
        fun c => decide (c.2.1.lane = .audioRetx ∧ c.1 = j)) = []
      ∨ (arqPaced p st j e.reading = true ∧
          ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e)).filter
            fun c => decide (c.2.1.lane = .audioRetx ∧ c.1 = j)).length ≤ p.arqBatchCap) := by
  by_cases hfb : ∃ orig ep miss stats br stp,
      e.obs = .received orig (.feedback ep miss stats) br stp
  · obtain ⟨orig, ep, miss, stats, br, stp, hobs⟩ := hfb
    set st0 := if st.ticking = true then st else { st with epochStart := e.reading } with hst0
    set st1 : HostState H R ℝ := { st0 with held := addHeld p.cacheCap st0.held br } with hst1
    have hlog1 : st1.log = st.log := by rw [hst1, hst0]; split_ifs <;> rfl
    have hctrl : (handlerOutcome cfg p cfg.sender st e).ctrl = [] := by
      rcases e with ⟨now, obs⟩; dsimp only at hobs; subst hobs
      unfold handlerOutcome stepReceived; simp only [↓reduceIte]
    have haudio : (handlerOutcome cfg p cfg.sender st e).audio =
        if arqPaced p st1 orig e.reading then
          ((retransmissionQueue st1 orig miss).foldl
            (retransmissionStep cfg p st1 orig e.reading) ([], st1.lastRetx orig)).1
        else [] := by
      rcases e with ⟨now, obs⟩; dsimp only at hobs; subst hobs
      unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
      exact receiveFeedback_audio cfg p orig st1 now ep miss stats
    have hcands : handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e) =
        (handlerOutcome cfg p cfg.sender st e).audio.map fun a => (a.1, a.2.1, some a.2.2) := by
      unfold handlerCands; rw [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil]
    by_cases hcond : orig = j ∧ arqPaced p st j e.reading = true
    · obtain ⟨rfl, hp⟩ := hcond
      refine Or.inr ⟨hp, ?_⟩
      have hp1 : arqPaced p st1 orig e.reading = true := by
        unfold arqPaced at hp ⊢; rw [hlog1]; exact hp
      rw [hcands, haudio, hp1]; simp only [↓reduceIte]
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_map]
      exact foldl_retransmissionStep_length_le cfg p st1 orig e.reading _ _ (Nat.zero_le _)
    · refine Or.inl (List.filter_eq_nil_iff.2 fun c hc => ?_)
      rw [hcands, haudio] at hc
      by_cases hp1 : arqPaced p st1 orig e.reading = true
      · rw [hp1] at hc; simp only [↓reduceIte] at hc
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
        have hdst : a.1 = orig :=
          foldl_retransmissionStep_dst cfg p st1 orig e.reading _ _
            (fun _ h => absurd h List.not_mem_nil) a ha
        have hne : orig ≠ j := fun heq => by
          subst heq
          apply hcond ⟨rfl, ?_⟩
          unfold arqPaced at hp1 ⊢; rw [← hlog1]; exact hp1
        simp [hdst, hne]
      · simp [Bool.eq_false_iff.2 hp1] at hc
  · refine Or.inl (List.filter_eq_nil_iff.2 fun c hc => ?_)
    have hne : c.2.1.lane ≠ .audioRetx :=
      cands_no_audioRetx_of_ne_feedback cfg p st e (fun orig ep miss stats br stp h =>
        hfb ⟨orig, ep, miss, stats, br, stp, h⟩) c hc
    simp [hne]

private theorem runHost_log_audioRetx_paced (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (j : H) (view : List (HostEvent H R ℝ)) :
    ∃ ts : List ℝ,
      ts.Pairwise (fun a b => a + 3 * p.tick / 4 ≤ b)
      ∧ (∀ x ∈ (runHost Nat.floor Int.floor cfg p cfg.sender view).log .audioRetx j, x.1 ∈ ts)
      ∧ (∀ t ∈ ts,
          (((runHost Nat.floor Int.floor cfg p cfg.sender view).log .audioRetx j).filter
            fun x => decide (x.1 = t)).length ≤ p.arqBatchCap)
      ∧ (∀ t ∈ ts, ∃ x ∈ (runHost Nat.floor Int.floor cfg p cfg.sender view).log .audioRetx j,
          x.1 = t) := by
  induction view using List.reverseRecOn with
  | nil => exact ⟨[], List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | append_singleton xs e ih =>
    obtain ⟨ts, hpw, hmem, hcnt, hex⟩ := ih
    set st := runHost Nat.floor Int.floor cfg p cfg.sender xs with hst
    set Lnew :=
      (runHost Nat.floor Int.floor cfg p cfg.sender (xs ++ [e])).log .audioRetx j with hLnew
    have hstep :
        Lnew = (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.log .audioRetx j := by
      rw [hLnew, hst]; unfold runHost runHostStep; rw [List.foldl_concat]
    have hsub0 := gate_log_sublist_of_cands (laneBudget cfg p) (sendCost cfg) cfg.rateBound
      e.reading .audioRetx j (handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e))
      ((handlerOutcome cfg p cfg.sender st e).state.log, [])
    rw [handlerOutcome_log cfg p cfg.sender] at hsub0
    have heq : Lnew = ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e)).foldl
        (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
        ((handlerOutcome cfg p cfg.sender st e).state.log, [])).1 .audioRetx j := by
      rw [hstep]; rcases e with ⟨now, obs⟩; cases obs <;> rfl
    rw [handlerOutcome_log cfg p cfg.sender] at heq
    rw [← heq] at hsub0
    have hfinish : ∀ ts' : List ℝ,
        ts'.Pairwise (fun a b => a + 3 * p.tick / 4 ≤ b) →
        (∀ x ∈ Lnew, x.1 ∈ ts') →
        (∀ t ∈ ts', (Lnew.filter fun x => decide (x.1 = t)).length ≤ p.arqBatchCap) →
        ∃ ts'' : List ℝ, ts''.Pairwise (fun a b => a + 3 * p.tick / 4 ≤ b)
          ∧ (∀ x ∈ Lnew, x.1 ∈ ts'')
          ∧ (∀ t ∈ ts'', (Lnew.filter fun x => decide (x.1 = t)).length ≤ p.arqBatchCap)
          ∧ (∀ t ∈ ts'', ∃ x ∈ Lnew, x.1 = t) := by
      intro ts' hpw' hmem' hcnt'
      refine ⟨ts'.filter fun t => Lnew.any fun x => decide (x.1 = t), hpw'.filter _,
        fun x hx => List.mem_filter.2 ⟨hmem' x hx, List.any_eq_true.2 ⟨x, hx, by simp⟩⟩,
        fun t ht => hcnt' t (List.mem_filter.1 ht).1, fun t ht => ?_⟩
      obtain ⟨x, hx, hxt⟩ := List.any_eq_true.1 (List.mem_filter.1 ht).2
      exact ⟨x, hx, of_decide_eq_true hxt⟩
    rcases filter_cands_audioRetx_spec cfg p j st e with hnil | ⟨hpaced, hlen⟩
    · rw [hnil, List.map_nil, List.append_nil] at hsub0
      exact hfinish ts hpw (fun x hx => hmem x (hsub0.subset hx))
        (fun t ht => (hsub0.filter _).length_le.trans (hcnt t ht))
    · have hgap : ∀ t ∈ ts, t + 3 * p.tick / 4 ≤ e.reading := by
        intro t ht
        obtain ⟨x, hx, rfl⟩ := hex t ht
        have h1 := of_decide_eq_true (List.all_eq_true.1 hpaced x hx)
        linarith
      have hpw' : (ts ++ [e.reading]).Pairwise (fun a b => a + 3 * p.tick / 4 ≤ b) :=
        List.pairwise_append.2 ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by
          rw [List.mem_singleton.1 hb]; exact hgap a ha⟩
      refine hfinish (ts ++ [e.reading]) hpw' (fun x hx => ?_) (fun t ht => ?_)
      · rcases List.mem_append.1 (hsub0.subset hx) with h1 | h1
        · exact List.mem_append_left _ (hmem x h1)
        · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
          exact List.mem_append_right _ (List.mem_singleton_self _)
      · refine (hsub0.filter _).length_le.trans ?_
        rw [List.filter_append, List.length_append]
        rcases List.mem_append.1 ht with ht1 | ht1
        · have hne : e.reading ≠ t := by linarith [hgap t ht1]
          have h0 : (((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e)).filter
              fun c => decide (c.2.1.lane = .audioRetx ∧ c.1 = j)).map
              fun c => (e.reading, sendCost cfg c.2.2)).filter (fun x => decide (x.1 = t)) = [] :=
            List.filter_eq_nil_iff.2 fun y hy => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; simp [hne]
          rw [h0, List.length_nil, add_zero]
          exact hcnt t ht1
        · rw [List.mem_singleton.1 ht1]
          have h0 : (st.log .audioRetx j).filter (fun x => decide (x.1 = e.reading)) = [] :=
            List.filter_eq_nil_iff.2 fun y hy => by
              have hg := hgap y.1 (hmem y hy)
              have hne : y.1 ≠ e.reading := by linarith
              simp [hne]
          rw [h0, List.length_nil, zero_add]
          exact (List.length_filter_le _ _).trans (by rw [List.length_map]; exact hlen)

private theorem pairwise_gap_length_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ (ts : List ℝ), ts.Pairwise (fun a b => a + δ ≤ b) →
      ∀ {lo hi : ℝ}, (∀ t ∈ ts, lo ≤ t ∧ t + δ ≤ hi) →
        (ts.length : ℝ) * δ ≤ max 0 (hi - lo)
  | [], _, _, _, _ => by simp
  | [a], _, lo, hi, hb => by
    have ha := hb a (List.mem_singleton_self a)
    simp only [List.length_singleton, Nat.cast_one, one_mul]
    exact le_max_of_le_right (by linarith)
  | a :: b :: rest, hpw, lo, hi, hb => by
    obtain ⟨hab, hpw'⟩ := List.pairwise_cons.1 hpw
    have ha := hb a List.mem_cons_self
    have hrec := pairwise_gap_length_le hδ (b :: rest) hpw' (lo := a + δ) (hi := hi) fun t ht =>
      ⟨hab t ht, (hb t (List.mem_cons_of_mem a ht)).2⟩
    have hhi_ge : 0 ≤ hi - (a + δ) := by
      have hb1 := hb b (List.mem_cons_of_mem a List.mem_cons_self)
      have hab1 := hab b List.mem_cons_self
      linarith
    rw [max_eq_right hhi_ge] at hrec
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hrec ⊢
    exact le_max_of_le_right (by linarith)

private theorem list_length_le_mul_of_mem_ts {α : Type*} (f : α → ℝ) (B : ℕ) :
    ∀ (ts : List ℝ) (L : List α), (∀ x ∈ L, f x ∈ ts) →
      (∀ t ∈ ts, (L.filter fun x => decide (f x = t)).length ≤ B) → L.length ≤ ts.length * B
  | [], L, hmem, _ => by
    cases L with
    | nil => simp
    | cons x _ => exact absurd (hmem x List.mem_cons_self) List.not_mem_nil
  | t :: rest, L, hmem, hcnt => by
    set L1 := L.filter fun x => decide (f x = t)
    set L2 := L.filter fun x => !decide (f x = t)
    have hsplit : L.length = L1.length + L2.length := by
      simpa [L1, L2] using (List.length_eq_length_filter_add (fun x => decide (f x = t)) (l := L))
    have h1 : L1.length ≤ B := hcnt t List.mem_cons_self
    have h2 : L2.length ≤ rest.length * B := by
      refine list_length_le_mul_of_mem_ts f B rest L2 (fun x hx => ?_) (fun s hs => ?_)
      · rcases List.mem_cons.1 (hmem x (List.mem_filter.1 hx).1) with hEq | hrest
        · exfalso; have := (List.mem_filter.1 hx).2; simp [hEq] at this
        · exact hrest
      · refine (List.Sublist.length_le (List.filter_sublist.filter _)).trans ?_
        exact hcnt s (List.mem_cons_of_mem t hs)
    rw [hsplit, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * B)]
    exact Nat.add_le_add h1 h2

/-- **Deterministic `.audioRetx` room under sender-paced ARQ (`always_hasRoom_audioRetx`):**
whenever `arqPaced p st j now = true` and `((⌊rateBound / (3 * tick / 4)⌋₊ + 1) * arqBatchCap)`
fits in `(p.retxMsgs, p.retxFrames / cfg.capBlock)`, the dedicated `.audioRetx` lane to `j`
deterministically has room for up to `k ≤ p.arqBatchCap` retransmissions (`P(¬ HasRoom) = 0`). -/
theorem always_hasRoom_audioRetx (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (hwin : 0 ≤ cfg.rateBound) (w : World H R) (la : ℕ+) (j : H) (n : ℕ)
    (now : ℝ) (hpaced : arqPaced p (hostAt cfg p w la n cfg.sender) j now = true) {k : ℕ}
    (hk : k ≤ p.arqBatchCap)
    (hmsg : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap ≤ p.retxMsgs)
    (hfr : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap * cfg.capBlock
      ≤ p.retxFrames) :
    HasRoom cfg p (hostAt cfg p w la n cfg.sender).log now .audioRetx j k (k * cfg.capBlock) := by
  have hδ : 0 < 3 * p.tick / 4 := by linarith
  obtain ⟨ts, hpw, hmem, hcnt, hex⟩ := runHost_log_audioRetx_paced cfg p htick j _
  set L := ((hostAt cfg p w la n cfg.sender).log .audioRetx j).filter
    fun x => decide (now - x.1 ≤ cfg.rateBound) with hL
  set tsR := ts.filter fun t => decide (now - t ≤ cfg.rateBound) with htsR
  have htsR_len : tsR.length ≤ Nat.floor (cfg.rateBound / (3 * p.tick / 4)) := by
    have hmul := pairwise_gap_length_le hδ tsR (hpw.filter _) (lo := now - cfg.rateBound)
      (hi := now) fun t ht => by
        obtain ⟨ht_ts, ht_rec⟩ := List.mem_filter.1 ht
        have hlo : now - cfg.rateBound ≤ t := by linarith [of_decide_eq_true ht_rec]
        obtain ⟨x, hx, rfl⟩ := hex t ht_ts
        have hhi : x.1 + 3 * p.tick / 4 ≤ now := by
          linarith [of_decide_eq_true (List.all_eq_true.1 hpaced x hx)]
        exact ⟨hlo, hhi⟩
    have hsub : now - (now - cfg.rateBound) = cfg.rateBound := by ring
    rw [hsub, max_eq_right hwin] at hmul
    exact Nat.le_floor ((le_div_iff₀ hδ).2 hmul)
  have hL_len : L.length ≤ tsR.length * p.arqBatchCap :=
    list_length_le_mul_of_mem_ts Prod.fst p.arqBatchCap tsR L
      (fun x hx => List.mem_filter.2 ⟨hmem x (List.mem_filter.1 hx).1, (List.mem_filter.1 hx).2⟩)
      (fun t ht => (List.Sublist.length_le (List.filter_sublist.filter _)).trans
        (hcnt t (List.mem_filter.1 ht).1))
  have htot :
      L.length + k ≤ (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap := by
    calc L.length + k
        ≤ tsR.length * p.arqBatchCap + p.arqBatchCap := Nat.add_le_add hL_len hk
      _ = (tsR.length + 1) * p.arqBatchCap := by ring
      _ ≤ (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right htsR_len 1)
  have hcost : ∀ x ∈ L, x.2 = cfg.capBlock := fun x hx =>
    runHost_log_audioRetx_cost cfg p j _ x (List.mem_filter.1 hx).1
  have hsum : (L.map Prod.snd).sum = L.length * cfg.capBlock := by
    have hrep : L.map Prod.snd = List.replicate L.length cfg.capBlock := by
      refine List.eq_replicate_iff.2 ⟨by simp, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact hcost x hx
    rw [hrep, List.sum_replicate, smul_eq_mul]
  refine ⟨htot.trans hmsg, ?_⟩
  change (L.map Prod.snd).sum + k * cfg.capBlock ≤ p.retxFrames
  rw [hsum, ← Nat.add_mul]
  exact (Nat.mul_le_mul_right cfg.capBlock htot).trans hfr

end RetxAudioLane

end Unisono.Solutions.Adaptive

end
