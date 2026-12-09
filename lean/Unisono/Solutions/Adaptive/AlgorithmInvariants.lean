/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm
public import Unisono.Spec.Models.StreamingCodedLower

/-!
# Run-level properties of the adaptive algorithm

The run of the adaptive coded solution `adaptiveCodedSolution` of `Algorithm` meets the conditions
of the compared class `CodedCompared` of `StreamingCodedLower`, and does not stall.

* **Speed bound** (`adaptiveCodedSolution_withinStep`, `adaptiveCodedSolutionOfTold_withinStep`):
  adjacent played samples of a speaker at positions `x` and `y` satisfy `|y - x - 1| ≤ speedBound`.
  Within a block this is `playSample_step_le`; across blocks, every step that does not handle the
  speaker's next request keeps its last played sample (`lastAt_succ_of_ne`).
* **Monotone playback** (`adaptiveCodedSolution_plays_mono`,
  `adaptiveCodedSolutionOfTold_plays_mono`): for `0 ≤ speedBound ≤ 1`, played positions do not
  decrease in the output sample (`playSample_ge_last`).
* **Network budget** (`adaptiveCodedSolution_withinBudget`,
  `adaptiveCodedSolutionOfTold_withinBudget`): every link carries at most `messages` messages and
  `frames` frames in every second of true time. The run's sends from a host are those that passed
  its per-lane budgets (`sent_forall₂_runSends`); these hold over every window of readings as long
  as the clock-rate bound `W` (`runSends_fits`); no host clock reads more than `W` over a second
  (`clock_read_sub_le_of_devices`); and the three lanes share the link's budget
  (`deriveProtocolParams_lanes`).
* **Progress** (`adaptiveCodedSolution_nonZeno`, `adaptiveCodedSolutionOfTold_nonZeno`): with a
  positive timer period, within the budget, and with blocks handed over and requested without end,
  the run passes every true time `T`. Each step by `T` lowers a count of what remains to happen by
  `T` (`remaining_step`); the count is finite because each host's timers are `tick` apart in its
  clock's readings (`timerSpacing_run`).
* **Source data only from the sender** (`adaptiveCodedSolutionOfTold_carriesFramesOn_def`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld

/-! ## Steps of a coded run -/

/-- Whether an event is a timer firing. -/
def isTimerEvent {H : Type} {R : ℕ} {Msg : Type} (e : Event H R Msg) : Bool :=
  match e.observation with
  | .timer => true
  | _ => false

section CodedRun

variable {H : Type} {R : ℕ} {Msg : Type} [DecidableEq H]

/-- The views after `handle`: the event joins the view of the host that handles it. -/
theorem handle_views_eq (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (st : CodedState H R Msg) (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).views
      = Function.update st.views h (st.views h ++ [⟨(w.clock h).read t, obs⟩]) := by
  have hsend : ∀ (sends : List (H × Msg × CodedSend)) (s : CodedState H R Msg),
      (s.sendAll w h t (st.held h ∪ obs.frames) sends).views = s.views := by
    intro sends
    induction sends with
    | nil => intro s; rfl
    | cons a l ih => intro s; exact ih _
  show ((st.observe w h t obs).sendAll w h t _ _).views = _
  rw [hsend]
  rfl

/-- The messages sent after `handle`: those before, then the sends of the host's action, at
the event's true time, each counting what the host can make of it. -/
theorem handle_sent_eq (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (st : CodedState H R Msg) (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).sent = st.sent
      ++ (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).sends.map
        fun s => (⟨t, h, s.1, (s.2.2.authorize (st.held h ∪ obs.frames)).cost⟩ : Sent H) := by
  have key : ∀ (sends : List (H × Msg × CodedSend)) (s : CodedState H R Msg),
      (s.sendAll w h t (st.held h ∪ obs.frames) sends).sent = s.sent ++ sends.map
        fun x => (⟨t, h, x.1, (x.2.2.authorize (st.held h ∪ obs.frames)).cost⟩ : Sent H) := by
    intro sends
    induction sends with
    | nil => intro s; simp [CodedState.sendAll]
    | cons a l ih =>
        intro s
        rw [show s.sendAll w h t (st.held h ∪ obs.frames) (a :: l)
          = (s.send w h t a.1 a.2.1 (a.2.2.authorize (st.held h ∪ obs.frames))).sendAll w h t
            (st.held h ∪ obs.frames) l from rfl, ih]
        simp [CodedState.send]
  show ((st.observe w h t obs).sendAll w h t _ _).sent = _
  rw [key]
  rfl

/-- `handle` keeps the next blocks, and sends at least as many messages as it puts in
transit. -/
theorem handle_counts (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (st : CodedState H R Msg) (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).handedNext = st.handedNext
      ∧ (st.handle σ w la h t obs).askedNext = st.askedNext
      ∧ (st.handle σ w la h t obs).inFlight.length + st.sent.length
        ≤ st.inFlight.length + (st.handle σ w la h t obs).sent.length := by
  have key : ∀ (sends : List (H × Msg × CodedSend)) (s : CodedState H R Msg),
      (s.sendAll w h t (st.held h ∪ obs.frames) sends).inFlight.length + s.sent.length
        ≤ s.inFlight.length + (s.sendAll w h t (st.held h ∪ obs.frames) sends).sent.length := by
    intro sends
    induction sends with
    | nil => exact fun s => le_rfl
    | cons a l ih =>
        intro s
        set s' := s.send w h t a.1 a.2.1 (a.2.2.authorize (st.held h ∪ obs.frames))
        have h1 := ih s'
        have h2 : s'.inFlight.length ≤ s.inFlight.length + 1 := by
          simp only [s', CodedState.send]
          split <;> simp
        have h3 : s'.sent.length = s.sent.length + 1 := by simp [s', CodedState.send]
        change (s'.sendAll w h t (st.held h ∪ obs.frames) l).inFlight.length + s.sent.length
          ≤ s.inFlight.length + (s'.sendAll w h t (st.held h ∪ obs.frames) l).sent.length
        omega
  have hf := CodedState.sendAll_fields w h t (st.held h ∪ obs.frames)
    (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).sends (st.observe w h t obs)
  exact ⟨hf.2.2.1, hf.2.2.2.1, key _ _⟩

/-- The timers after `handle`: those before, then those that the host's action sets, at the true
times at which its clock reads them. -/
theorem handle_timers_eq (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (st : CodedState H R Msg) (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).timers = st.timers
      ++ (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).timers.filterMap fun c =>
        if (w.clock h).read t < c then ((w.clock h).timeAt c).map fun u => (⟨u, h⟩ : Timer H)
        else none := by
  show ((st.observe w h t obs).sendAll w h t _ _).timers ++ _ = _
  rw [(CodedState.sendAll_fields w h t _ _ _).2.2.2.2]
  rfl

/-- **One step of a coded run** (`step_eq_cases`): host `h` handles the earliest pending event,
an observation `obs` at the step's true time: the next capture handover, the next request of a
speaker, the arrival of a message in transit at index `q`, or the pending timer at index `q`. -/
theorem step_eq_cases (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ) :
    ∃ (h : H) (obs : Observation H R (Msg × CodedSend)),
      let st := σ.states w la n
      let ev : Event H R (Msg × CodedSend) := ⟨(w.clock h).read (σ.eventTime w la n), obs⟩
      (σ.eventTime w la n = w.source.handed st.handedNext ∧ isTimerEvent ev = false
        ∧ (∀ r outs rep, obs ≠ .asked r outs rep)
        ∧ σ.states w la (n + 1) = { st.handle σ w la h (σ.eventTime w la n) obs with
          handedNext := st.handedNext + 1 })
      ∨ (∃ r, σ.eventTime w la n = (w.speaker r).asked (st.askedNext r) ∧ isTimerEvent ev = false
        ∧ h = w.host r
        ∧ earliest (st.toState.key w) st.toState.due = some (.asked r (st.askedNext r))
        ∧ obs = .asked r ((w.speaker r).block (st.askedNext r))
          ((w.speaker r).reported (st.askedNext r))
        ∧ σ.states w la (n + 1) = { st.handle σ w la h (σ.eventTime w la n) obs with
          askedNext := Function.update st.askedNext r (st.askedNext r + 1) })
      ∨ (∃ q < st.inFlight.length, isTimerEvent ev = false ∧ (∀ r outs rep, obs ≠ .asked r outs rep)
        ∧ σ.states w la (n + 1) = ({ st with inFlight := st.inFlight.eraseIdx q }).handle σ w la h
          (σ.eventTime w la n) obs)
      ∨ (∃ (q : ℕ) (u : Timer H), st.timers[q]? = some u ∧ u.host = h
        ∧ u.time = σ.eventTime w la n ∧ obs = .timer
        ∧ σ.states w la (n + 1) = ({ st with timers := st.timers.eraseIdx q }).handle σ w la h
          (σ.eventTime w la n) obs) := by
  set st := σ.states w la n with hst
  obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  have ht : σ.eventTime w la n = (st.toState.key w e).1 := by
    unfold CodedSolution.eventTime
    rw [← hst, he]
  have hs : σ.states w la (n + 1) = st.step σ w la := rfl
  rcases st.toState.mem_due (earliest_spec _ _ _ he).1 with rfl | ⟨r, rfl⟩ | ⟨q, hq, rfl⟩
    | ⟨q, hq, rfl⟩
  · refine ⟨w.sender, .handed ((w.source.brings st.handedNext).map fun k => (k, w.target k))
      (w.source.reported st.handedNext), Or.inl ⟨ht, rfl, fun _ _ _ => nofun, ?_⟩⟩
    rw [hs, show σ.eventTime w la n = w.source.handed st.handedNext from ht]
    unfold CodedState.step; rw [he]
  · refine ⟨w.host r, .asked r ((w.speaker r).block (st.askedNext r))
      ((w.speaker r).reported (st.askedNext r)), Or.inr (Or.inl ⟨r, ht, rfl, rfl, he, rfl, ?_⟩)⟩
    rw [hs, show σ.eventTime w la n = (w.speaker r).asked (st.askedNext r) from ht]
    unfold CodedState.step; rw [he]
  · have hm := List.getElem?_eq_getElem hq
    have ht' : σ.eventTime w la n = st.inFlight[q].arrival := by
      rw [ht]; simp only [State.key, hm, Option.map_some, Option.getD_some]
    refine ⟨st.inFlight[q].destination, .received st.inFlight[q].origin st.inFlight[q].contents
      (st.brought st.inFlight[q]) ((w.clock st.inFlight[q].destination).read
        st.inFlight[q].reached), Or.inr (Or.inr (Or.inl ⟨q, hq, rfl, fun _ _ _ => nofun, ?_⟩))⟩
    rw [hs, ht']; unfold CodedState.step; rw [he]; simp only [hm]
  · have hm := List.getElem?_eq_getElem hq
    have ht' : σ.eventTime w la n = st.timers[q].time := by
      rw [ht]; simp only [State.key, hm, Option.map_some, Option.getD_some]
    refine ⟨st.timers[q].host, .timer,
      Or.inr (Or.inr (Or.inr ⟨q, _, hm, rfl, ht'.symm, rfl, ?_⟩))⟩
    rw [hs, ht']; unfold CodedState.step; rw [he]; simp only [hm]

/-- **One step of a coded run, by views and messages sent** (`states_succ_cases`): a host `h`
handles an event `obs` at the step's true time `eventTime n`: the event joins `h`'s view, and the
sends of `h`'s action join the messages sent. A request of speaker `r` is handled only at `r`'s
host, when it is the earliest pending event. -/
theorem states_succ_cases (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ) :
    ∃ (h : H) (obs : Observation H R (Msg × CodedSend)),
      (σ.states w la (n + 1)).views = Function.update (σ.states w la n).views h
          ((σ.states w la n).views h ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])
      ∧ (σ.states w la (n + 1)).sent = (σ.states w la n).sent
          ++ (σ h ((σ.states w la n).views h
            ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])).sends.map
            (fun s => (⟨σ.eventTime w la n, h, s.1,
              (s.2.2.authorize ((σ.states w la n).held h ∪ obs.frames)).cost⟩ : Sent H))
      ∧ ∀ r outs rep, obs = .asked r outs rep → h = w.host r
          ∧ earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
            = some (.asked r ((σ.states w la n).askedNext r)) := by
  obtain ⟨h, obs, hcase⟩ := step_eq_cases σ w la n
  refine ⟨h, obs, ?_⟩
  rcases hcase with ⟨-, -, hna, hs⟩ | ⟨r, -, -, hh, he, rfl, hs⟩ | ⟨q, -, -, hna, hs⟩
    | ⟨q, u, -, -, -, rfl, hs⟩ <;> rw [hs] <;>
    refine ⟨handle_views_eq σ w la _ _ _ _, handle_sent_eq σ w la _ _ _ _, ?_⟩
  · exact fun r outs rep hobs => absurd hobs (hna r outs rep)
  · intro r' outs rep hobs
    injection hobs with hr
    subst hr
    exact ⟨hh, he⟩
  · exact fun r outs rep hobs => absurd hobs (hna r outs rep)
  · exact fun _ _ _ => nofun

/-- `askedNext r` stays, or the step handles the request of block `askedNext r` and moves on. -/
theorem askedNext_succ (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ)
    (r : Fin R) :
    (σ.states w la (n + 1)).askedNext r = (σ.states w la n).askedNext r
      ∨ (earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
          = some (.asked r ((σ.states w la n).askedNext r))
        ∧ (σ.states w la (n + 1)).askedNext r = (σ.states w la n).askedNext r + 1) := by
  obtain ⟨h, obs, hcase⟩ := step_eq_cases σ w la n
  rcases hcase with ⟨-, -, -, hs⟩ | ⟨r', -, -, -, he, -, hs⟩ | ⟨q, -, -, -, hs⟩
    | ⟨q, u, -, -, -, -, hs⟩ <;> rw [hs]
  · exact Or.inl (congrFun (handle_counts σ w la _ _ _ _).2.1 r)
  · by_cases hr : r' = r
    · subst hr
      exact Or.inr ⟨he, Function.update_self ..⟩
    · exact Or.inl (Function.update_of_ne (Ne.symm hr) _ _)
  all_goals exact Or.inl (congrFun (handle_counts σ w la _ _ _ _).2.1 r)

/-- `askedNext r` does not decrease along the run. -/
theorem askedNext_monotone (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (r : Fin R) :
    Monotone fun n => (σ.states w la n).askedNext r := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases askedNext_succ σ w la n r with h | ⟨_, h⟩
  · rw [h]
  · rw [h]; omega

/-- At the step that handles the request of block `b` of `r`, `askedNext r` moves to `b + 1`. -/
theorem askedNext_succ_of_asked (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    {r : Fin R} {b n : ℕ}
    (he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
      = some (.asked r b)) : (σ.states w la (n + 1)).askedNext r = b + 1 := by
  show ((σ.states w la n).step σ w la).askedNext r = b + 1
  unfold CodedState.step
  rw [he]
  simp [Function.update_self]

/-- **The request of a block is handled at one step** (`asked_step_eq`). -/
theorem asked_step_eq (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) {r : Fin R}
    {b n₁ n₂ : ℕ} (hb₁ : (σ.states w la n₁).askedNext r = b)
    (he₁ : earliest ((σ.states w la n₁).toState.key w) (σ.states w la n₁).toState.due
      = some (.asked r b))
    (hb₂ : (σ.states w la n₂).askedNext r = b)
    (he₂ : earliest ((σ.states w la n₂).toState.key w) (σ.states w la n₂).toState.due
      = some (.asked r b)) : n₁ = n₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := askedNext_succ_of_asked σ w la he₁
    have h2 := askedNext_monotone σ w la r (show n₁ + 1 ≤ n₂ by omega)
    simp only at h2
    omega
  · have h1 := askedNext_succ_of_asked σ w la he₂
    have h2 := askedNext_monotone σ w la r (show n₂ + 1 ≤ n₁ by omega)
    simp only at h2
    omega

/-- The views after the step that handles the request of block `b` of speaker `r`. -/
theorem asked_step_views (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) {r : Fin R}
    {b n : ℕ}
    (he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
      = some (.asked r b)) :
    (σ.states w la (n + 1)).views = Function.update (σ.states w la n).views (w.host r)
      ((σ.states w la n).views (w.host r) ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩]) := by
  show ((σ.states w la n).step σ w la).views = _
  unfold CodedState.step
  rw [he]
  exact handle_views_eq σ w la _ _ _ _

end CodedRun

/-! ## Playout along the run -/

section Playout

variable {H : Type} {R : ℕ}

/-- Splitting the samples `[s, s + m)` at one of them, `j`. -/
theorem range'_split {s m j : ℕ} (h1 : s ≤ j) (h2 : j < s + m) :
    List.range' s m = List.range' s (j - s) ++ j :: List.range' (j + 1) (s + m - (j + 1)) := by
  have hm : m = (j - s) + (s + m - (j + 1) + 1) := by omega
  conv_lhs => rw [hm]
  rw [← List.range'_append_1, show s + (j - s) = j by omega, List.range'_succ]

/-- A sample of block `b` lies in `[first b, first (b + 1))`. -/
theorem mem_block_iff (d : PlaybackDevice) (b k : ℕ) :
    k ∈ d.block b ↔ d.first b ≤ k ∧ k < d.first (b + 1) := by
  unfold PlaybackDevice.block
  rw [List.mem_range'_1]
  have := d.first_strictMono (Nat.lt_succ_self b)
  omega

/-- A fold that keeps the last played samples, the send logs and the timer flag keeps them. -/
theorem foldl_keeps {K α : Type} (F : HostState H R K → α → HostState H R K)
    (hF : ∀ s a, (F s a).lastPlayed = s.lastPlayed ∧ (F s a).log = s.log
      ∧ (F s a).ticking = s.ticking) :
    ∀ (l : List α) (st : HostState H R K), (l.foldl F st).lastPlayed = st.lastPlayed
      ∧ (l.foldl F st).log = st.log ∧ (l.foldl F st).ticking = st.ticking
  | [], _ => ⟨rfl, rfl, rfl⟩
  | a :: l, st => ⟨(foldl_keeps F hF l (F st a)).1.trans (hF st a).1,
      (foldl_keeps F hF l (F st a)).2.1.trans (hF st a).2.1,
      (foldl_keeps F hF l (F st a)).2.2.trans (hF st a).2.2⟩

variable [DecidableEq H]

/-- A pong keeps the last played samples, the send logs and the timer flag. -/
theorem receivePong_keeps {K : Type} [Field K] [LinearOrder K] (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h origin : H) (st : HostState H R K) (now : K) (x) :
    (receivePong cfg p h origin st now x).1.lastPlayed = st.lastPlayed
      ∧ (receivePong cfg p h origin st now x).1.log = st.log
      ∧ (receivePong cfg p h origin st now x).1.ticking = st.ticking := by
  by_cases hh : h = cfg.sender
  · simp only [receivePong, hh, ↓reduceIte]
    cases peerEdge p now _ <;> exact ⟨rfl, rfl, rfl⟩
  · simp only [receivePong, hh, ↓reduceIte, and_self]

/-- Message arrivals keep the last played samples, the send logs and the timer flag. -/
theorem stepReceived_keeps {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (st : HostState H R K) (now : K)
    (origin : H) (contents : Msg H R K) (brought : List ℕ) (stamp : K) :
    (stepReceived toNat cfg p h st now origin contents brought stamp).state.lastPlayed
        = st.lastPlayed
      ∧ (stepReceived toNat cfg p h st now origin contents brought stamp).state.log = st.log
      ∧ (stepReceived toNat cfg p h st now origin contents brought stamp).state.ticking
        = st.ticking := by
  unfold stepReceived
  cases contents with
  | ping t1 => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | pong t1 t2 t3 => exact receivePong_keeps cfg p h origin _ now _
  | edgeReport peer e => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | sync info =>
      dsimp only
      split_ifs
      · exact ⟨rfl, rfl, rfl⟩
      · unfold applySync; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | audio seq first capRead tgtLat fresh info =>
      dsimp only
      split_ifs
      · exact ⟨rfl, rfl, rfl⟩
      · unfold receiveAudio applySync; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | feedback fbEpoch missing stats =>
      dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- A capture handover keeps the last played samples, the send logs and the timer flag. -/
theorem stepHanded_keeps {K : Type} [Field K] [LinearOrder K] (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) (now : K) (frames : List (ℕ × K))
    (rep : K) :
    (stepHanded cfg p h st now frames rep).state.lastPlayed = st.lastPlayed
      ∧ (stepHanded cfg p h st now frames rep).state.log = st.log
      ∧ (stepHanded cfg p h st now frames rep).state.ticking = st.ticking :=
  ⟨rfl, rfl, rfl⟩

/-- The periodic timer keeps the last played samples, the send logs and the timer flag. -/
theorem stepTimer_keeps {K : Type} [Field K] [LinearOrder K] (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) (now : K) :
    (stepTimer cfg p h st now).state.lastPlayed = st.lastPlayed
      ∧ (stepTimer cfg p h st now).state.log = st.log
      ∧ (stepTimer cfg p h st now).state.ticking = st.ticking := by
  unfold stepTimer
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq H] in
private theorem stepHost_init_keeps {K : Type} (st : HostState H R K) (t : K) :
    (if st.ticking then st else { st with epochStart := t }).lastPlayed = st.lastPlayed
      ∧ (if st.ticking then st else { st with epochStart := t }).log = st.log
      ∧ (if st.ticking then st else { st with epochStart := t }).ticking = st.ticking
      ∧ (if st.ticking then st else { st with epochStart := t }).lqr = st.lqr := by
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Only a request of speaker `r` changes its last played sample**
(`stepHost_lastPlayed_of_ne`). -/
theorem stepHost_lastPlayed_of_ne (toNat : ℝ → ℕ) (floorInt : ℝ → ℤ) (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (h : H) (st : HostState H R ℝ) (e : HostEvent H R ℝ) (r : Fin R)
    (he : ∀ outs rep, e.obs ≠ .asked r outs rep) :
    (stepHost toNat floorInt cfg p h st e).1.lastPlayed r = st.lastPlayed r := by
  rcases e with ⟨now, obs⟩
  unfold stepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have h0 : st0.lastPlayed = st.lastPlayed := (stepHost_init_keeps st now).1
  cases obs with
  | handed frames rep =>
      exact (congrFun (stepHanded_keeps cfg p h st0 now frames rep).1 r).trans (congrFun h0 r)
  | asked r' outs rep =>
      have hne : r' ≠ r := fun hr => he outs rep (by rw [hr])
      show Function.update st0.lastPlayed r' _ r = _
      rw [Function.update_of_ne (Ne.symm hne), h0]
  | received origin contents brought stamp =>
      exact (congrFun (stepReceived_keeps toNat cfg p h st0 now origin contents brought stamp).1 r)
        |>.trans (congrFun h0 r)
  | timer => exact (congrFun (stepTimer_keeps cfg p h st0 now).1 r).trans (congrFun h0 r)

/-- **A request of speaker `r`** (`stepHost_asked_playout`): its plays, and the new last played
sample of `r`, come from one `playBlock` from the state's last played sample. -/
theorem stepHost_asked_playout (toNat : ℝ → ℕ) (floorInt : ℝ → ℤ) (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (h : H) (st : HostState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ)
    (rep : ℝ) :
    ∃ g tg, (stepHost toNat floorInt cfg p h st ⟨now, .asked r outs rep⟩).1.lastPlayed r
        = (playBlock p g tg (st.lastPlayed r) (st.lqr r) outs).1
      ∧ (stepHost toNat floorInt cfg p h st ⟨now, .asked r outs rep⟩).2.plays
        = (playBlock p g tg (st.lastPlayed r) (st.lqr r) outs).2.2 := by
  cases htick : st.ticking <;>
    simp only [stepHost, htick, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨_, _, by show Function.update _ r _ r = _; rw [Function.update_self], rfl⟩

/-- One output sample keeps the playout state or plays the sample, recording it. -/
theorem playSample_cases (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℝ) (k : ℕ)
    (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) :
    playSample p guard target k acc = acc
      ∨ ∃ y, (playSample p guard target k acc).1 = some (k, y)
        ∧ (playSample p guard target k acc).2.2 = acc.2.2 ++ [(k, y)] := by
  simp only [playSample]
  split_ifs
  · exact Or.inr ⟨_, rfl, rfl⟩
  · exact Or.inl rfl

/-- The samples that a fold plays were played before it or lie in its list. -/
theorem fold_plays_mem (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℕ → ℝ) :
    ∀ (l : List ℕ) (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) (e : ℕ × ℝ),
      e ∈ (l.foldl (fun acc k => playSample p guard (target k) k acc) acc).2.2 →
        e ∈ acc.2.2 ∨ e.1 ∈ l := by
  intro l
  induction l with
  | nil => exact fun acc e h => Or.inl h
  | cons k l ih =>
      intro acc e he
      rcases ih _ e he with h1 | h1
      · dsimp only at h1
        rcases playSample_cases p guard (target k) k acc with h2 | ⟨y, -, h2⟩
        · rw [h2] at h1
          exact Or.inl h1
        · rw [h2] at h1
          rcases List.mem_append.1 h1 with h3 | h3
          · exact Or.inl h3
          · rw [List.mem_singleton.1 h3]
            exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- **A played sample is played when it is processed** (`fold_emit`): over the samples
`pre ++ j :: post`, with `j` in neither part, from a state that played no sample `j`, a play of
`j` at `y` is the play of the step at `j`. -/
theorem fold_emit (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℕ → ℝ)
    {pre post : List ℕ} {j : ℕ} (hpre : j ∉ pre) (hpost : j ∉ post)
    {acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)} (hacc : ∀ e ∈ acc.2.2, e.1 ≠ j) {y : ℝ}
    (hy : (j, y) ∈ ((pre ++ j :: post).foldl
      (fun acc k => playSample p guard (target k) k acc) acc).2.2) :
    (playSample p guard (target j) j
      (pre.foldl (fun acc k => playSample p guard (target k) k acc) acc)).1 = some (j, y) := by
  rw [List.foldl_append, List.foldl_cons] at hy
  have hA : ∀ e ∈ (pre.foldl (fun acc k => playSample p guard (target k) k acc) acc).2.2,
      e.1 ≠ j := fun e he => by
    rcases fold_plays_mem p guard target pre acc e he with h2 | h2
    · exact hacc e h2
    · exact fun hej => hpre (hej ▸ h2)
  rcases fold_plays_mem p guard target post _ _ hy with h1 | h1
  · rcases playSample_cases p guard (target j) j
        (pre.foldl (fun acc k => playSample p guard (target k) k acc) acc) with h2 | ⟨z, hz1, hz2⟩
    · rw [h2] at h1
      exact absurd rfl (hA _ h1)
    · rw [hz2] at h1
      rcases List.mem_append.1 h1 with h3 | h3
      · exact absurd rfl (hA _ h3)
      · rw [hz1]
        simp only [List.mem_singleton, Prod.mk.injEq, true_and] at h3
        rw [h3]
  · exact absurd h1 hpost

/-- The position of the last played sample does not decrease from `a` to `b` (`PosLE`). -/
def PosLE (a b : Option (ℕ × ℝ)) : Prop :=
  ∀ k z, a = some (k, z) → ∃ k' z', b = some (k', z') ∧ z ≤ z'

/-- `PosLE` is reflexive. -/
theorem PosLE.refl (a : Option (ℕ × ℝ)) : PosLE a a := fun k z h => ⟨k, z, h, le_rfl⟩

/-- `PosLE` is transitive. -/
theorem PosLE.trans {a b c : Option (ℕ × ℝ)} (hab : PosLE a b) (hbc : PosLE b c) :
    PosLE a c := fun k z ha => by
  obtain ⟨k', z', hb, h1⟩ := hab k z ha
  obtain ⟨k'', z'', hc, h2⟩ := hbc k' z' hb
  exact ⟨k'', z'', hc, h1.trans h2⟩

/-- One output sample does not move the last played position back, for `0 ≤ u ≤ 1`. -/
theorem playSample_posLE {p : ProtocolParams ℝ} (hu0 : 0 ≤ p.speedBound)
    (hu1 : p.speedBound ≤ 1) (guard : ℝ → Bool) (target : ℝ) (k : ℕ)
    (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) :
    PosLE acc.1 (playSample p guard target k acc).1 := by
  intro k' z hacc
  rcases playSample_cases p guard target k acc with h | ⟨y, hy1, -⟩
  · exact ⟨k', z, by rw [h, hacc], le_rfl⟩
  · refine ⟨k, y, hy1, ?_⟩
    obtain ⟨a1, a2, a3⟩ := acc
    simp only at hacc
    subst hacc
    exact playSample_ge_last hu0 hu1 guard target hy1

/-- A fold does not move the last played position back, for `0 ≤ u ≤ 1`. -/
theorem fold_posLE {p : ProtocolParams ℝ} (hu0 : 0 ≤ p.speedBound) (hu1 : p.speedBound ≤ 1)
    (guard : ℝ → Bool) (target : ℕ → ℝ) :
    ∀ (l : List ℕ) (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)),
      PosLE acc.1 (l.foldl (fun acc k => playSample p guard (target k) k acc) acc).1 := by
  intro l
  induction l with
  | nil => exact fun acc => PosLE.refl _
  | cons k l ih =>
      exact fun acc => (playSample_posLE hu0 hu1 guard (target k) k acc).trans (ih _)

/-- **A played sample lies between the playout states around it** (`fold_emit_posLE`): over the
samples `[s, s + m)` from a state that played nothing, a play of `j` at `y` is at or after the
initial last played position and at or before the final one. -/
theorem fold_emit_posLE {p : ProtocolParams ℝ} (hu0 : 0 ≤ p.speedBound)
    (hu1 : p.speedBound ≤ 1) (guard : ℝ → Bool) (target : ℕ → ℝ) {s m j : ℕ}
    {acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)} (h0 : acc.2.2 = []) {y : ℝ}
    (hy : (j, y) ∈ ((List.range' s m).foldl
      (fun acc k => playSample p guard (target k) k acc) acc).2.2) :
    PosLE acc.1 (some (j, y))
      ∧ PosLE (some (j, y)) ((List.range' s m).foldl
        (fun acc k => playSample p guard (target k) k acc) acc).1 := by
  have hj : j ∈ List.range' s m := by
    rcases fold_plays_mem p guard target _ acc _ hy with h | h
    · rw [h0] at h; cases h
    · exact h
  obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hj
  rw [range'_split h1 h2] at hy ⊢
  have he := fold_emit p guard target (by rw [List.mem_range'_1]; omega)
    (by rw [List.mem_range'_1]; omega) (by rw [h0]; simp) hy
  rw [List.foldl_append, List.foldl_cons]
  refine ⟨?_, ?_⟩
  · have := (fold_posLE hu0 hu1 guard target (List.range' s (j - s)) acc).trans
      (playSample_posLE hu0 hu1 guard (target j) j _)
    rwa [he] at this
  · rw [← he]
    exact fold_posLE hu0 hu1 guard target _ _

/-- **Two played samples of one block keep their order** (`fold_emit_mono`). -/
theorem fold_emit_mono {p : ProtocolParams ℝ} (hu0 : 0 ≤ p.speedBound)
    (hu1 : p.speedBound ≤ 1) (guard : ℝ → Bool) (target : ℕ → ℝ) {s m j₁ j₂ : ℕ}
    (hlt : j₁ < j₂) {acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)} (h0 : acc.2.2 = [])
    {y₁ y₂ : ℝ}
    (hy₁ : (j₁, y₁) ∈ ((List.range' s m).foldl
      (fun acc k => playSample p guard (target k) k acc) acc).2.2)
    (hy₂ : (j₂, y₂) ∈ ((List.range' s m).foldl
      (fun acc k => playSample p guard (target k) k acc) acc).2.2) : y₁ ≤ y₂ := by
  have hj₂ : j₂ ∈ List.range' s m := by
    rcases fold_plays_mem p guard target _ acc _ hy₂ with h | h
    · rw [h0] at h; cases h
    · exact h
  obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hj₂
  rw [range'_split h1 h2] at hy₁ hy₂
  have he := fold_emit p guard target (by rw [List.mem_range'_1]; omega)
    (by rw [List.mem_range'_1]; omega) (by rw [h0]; simp) hy₂
  rw [List.foldl_append, List.foldl_cons] at hy₁
  have hin : (j₁, y₁) ∈ ((List.range' s (j₂ - s)).foldl
      (fun acc k => playSample p guard (target k) k acc) acc).2.2 := by
    rcases fold_plays_mem p guard target _ _ _ hy₁ with h | h
    · rcases playSample_cases p guard (target j₂) j₂ ((List.range' s (j₂ - s)).foldl
          (fun acc k => playSample p guard (target k) k acc) acc) with h3 | ⟨z, -, h3⟩
      · rwa [h3] at h
      · rw [h3] at h
        rcases List.mem_append.1 h with h4 | h4
        · exact h4
        · simp only [List.mem_singleton, Prod.mk.injEq] at h4
          omega
    · simp only [List.mem_range'_1] at h
      omega
  have hA := (fold_emit_posLE hu0 hu1 guard target h0 hin).2
  have hB := playSample_posLE hu0 hu1 guard (target j₂) j₂ ((List.range' s (j₂ - s)).foldl
    (fun acc k => playSample p guard (target k) k acc) acc)
  rw [he] at hB
  obtain ⟨k', z', hz', hle⟩ := (hA.trans hB) j₁ y₁ rfl
  simp only [Option.some.injEq, Prod.mk.injEq] at hz'
  rw [hz'.2]
  exact hle

/-- **The last sample of a block, when played, is the block's last played sample**
(`fold_emit_last`). -/
theorem fold_emit_last (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℕ → ℝ) {s m : ℕ}
    (hm : 0 < m) {acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)} (h0 : acc.2.2 = []) {x : ℝ}
    (hx : (s + m - 1, x) ∈ ((List.range' s m).foldl
      (fun acc k => playSample p guard (target k) k acc) acc).2.2) :
    ((List.range' s m).foldl (fun acc k => playSample p guard (target k) k acc) acc).1
      = some (s + m - 1, x) := by
  rw [range'_split (show s ≤ s + m - 1 by omega) (show s + m - 1 < s + m by omega)] at hx ⊢
  have he := fold_emit p guard target (by rw [List.mem_range'_1]; omega)
    (by rw [List.mem_range'_1]; omega) (by rw [h0]; simp) hx
  rw [List.foldl_append, List.foldl_cons, show s + m - (s + m - 1 + 1) = 0 by omega,
    List.range'_zero, List.foldl_nil]
  exact he

/-- **The first sample of a block after the last played sample `k` keeps the speed bound**
(`fold_emit_first`). -/
theorem fold_emit_first {p : ProtocolParams ℝ} (hu0 : 0 ≤ p.speedBound) (guard : ℝ → Bool)
    (target : ℕ → ℝ) {k m : ℕ} {x y : ℝ} {lqr : ℝ × ℝ}
    (hy : (k + 1, y) ∈ ((List.range' (k + 1) m).foldl
      (fun acc k => playSample p guard (target k) k acc) (some (k, x), lqr, [])).2.2) :
    |y - x - 1| ≤ p.speedBound := by
  have hm : 0 < m := by
    rcases fold_plays_mem p guard target _ _ _ hy with h | h
    · cases h
    · rw [List.mem_range'_1] at h; omega
  rw [range'_split (le_refl (k + 1)) (show k + 1 < k + 1 + m by omega), Nat.sub_self,
    List.range'_zero] at hy
  exact playSample_step_le hu0 guard (target (k + 1))
    (fold_emit p guard target (List.not_mem_nil) (by rw [List.mem_range'_1]; omega)
      (by simp) hy)

/-- **Two adjacent samples of one block keep the speed bound** (`fold_emit_step`). -/
theorem fold_emit_step {p : ProtocolParams ℝ} (hu0 : 0 ≤ p.speedBound) (guard : ℝ → Bool)
    (target : ℕ → ℝ) {s m k : ℕ} {acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)}
    (h0 : acc.2.2 = []) {x y : ℝ}
    (hx : (k, x) ∈ ((List.range' s m).foldl
      (fun acc k => playSample p guard (target k) k acc) acc).2.2)
    (hy : (k + 1, y) ∈ ((List.range' s m).foldl
      (fun acc k => playSample p guard (target k) k acc) acc).2.2) :
    |y - x - 1| ≤ p.speedBound := by
  have hmem : ∀ j z, (j, z) ∈ ((List.range' s m).foldl
      (fun acc k => playSample p guard (target k) k acc) acc).2.2 → s ≤ j ∧ j < s + m :=
    fun j z h => by
      rcases fold_plays_mem p guard target _ acc _ h with h' | h'
      · rw [h0] at h'; cases h'
      · exact List.mem_range'_1.1 h'
  obtain ⟨hk1, hk2⟩ := hmem k x hx
  obtain ⟨-, hk3⟩ := hmem (k + 1) y hy
  rw [range'_split hk1 hk2] at hx
  rw [range'_split (show s ≤ k + 1 by omega) hk3] at hy
  have hex := fold_emit p guard target (by rw [List.mem_range'_1]; omega)
    (by rw [List.mem_range'_1]; omega) (by rw [h0]; simp) hx
  have hey := fold_emit p guard target (by rw [List.mem_range'_1]; omega)
    (by rw [List.mem_range'_1]; omega) (by rw [h0]; simp) hy
  rw [show k + 1 - s = (k - s) + 1 by omega, List.range'_1_concat, show s + (k - s) = k by omega,
    List.foldl_append, List.foldl_cons, List.foldl_nil] at hey
  rcases hB : playSample p guard (target k) k ((List.range' s (k - s)).foldl
      (fun acc k => playSample p guard (target k) k acc) acc) with ⟨b1, b2, b3⟩
  rw [hB] at hex hey
  simp only at hex
  subst hex
  exact playSample_step_le hu0 guard (target (k + 1)) hey

/-- A sample in a later or the same block lies in a block no earlier. -/
theorem block_le {d : PlaybackDevice} {b₁ b₂ k₁ k₂ : ℕ} (h₁ : k₁ ∈ d.block b₁)
    (h₂ : k₂ ∈ d.block b₂) (hk : k₁ ≤ k₂) : b₁ ≤ b₂ := by
  rw [mem_block_iff] at h₁ h₂
  by_contra hb
  have := d.first_strictMono.monotone (show b₂ + 1 ≤ b₁ by omega)
  omega

/-- The next sample lies in the same block or starts the next one. -/
theorem block_succ {d : PlaybackDevice} {b₁ b₂ k : ℕ} (h₁ : k ∈ d.block b₁)
    (h₂ : k + 1 ∈ d.block b₂) : b₂ = b₁ ∨ (b₂ = b₁ + 1 ∧ d.first b₂ = k + 1) := by
  have hle := block_le h₁ h₂ (Nat.le_succ k)
  rw [mem_block_iff] at h₁ h₂
  rcases Nat.lt_or_ge b₁ b₂ with hlt | hge
  · right
    have hb : b₂ = b₁ + 1 := by
      by_contra hne
      have h4 := d.first_strictMono (show b₁ + 1 < b₂ by omega)
      omega
    subst hb
    exact ⟨rfl, by omega⟩
  · left
    omega

end Playout

/-! ## The speed bound and monotone playback -/

section PlayoutRun

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- The state after one more event. -/
theorem runHost_concat {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ) (floorInt : K → ℤ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (view : List (HostEvent H R K))
    (e : HostEvent H R K) :
    runHost toNat floorInt cfg p h (view ++ [e])
      = (stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h view) e).1 :=
  congrArg Prod.fst (runHostStep_append toNat floorInt cfg p h view e)

/-- The last played sample of speaker `r` in the state of its host at step `n` (`lastAt`). -/
def lastAt (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (r : Fin R) (n : ℕ) : Option (ℕ × ℝ) :=
  (runHost Nat.floor Int.floor cfg p (w.host r)
    ((((adaptiveCodedSolution cfg p).states w la n).views (w.host r)).map
      toHostEvent)).lastPlayed r

/-- **A step that is not a request of `r` keeps its last played sample**
(`lastAt_succ_of_ne`). -/
theorem lastAt_succ_of_ne (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (r : Fin R) (n : ℕ)
    (hn : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
      ((adaptiveCodedSolution cfg p).states w la n).toState.due
      ≠ some (.asked r (((adaptiveCodedSolution cfg p).states w la n).askedNext r))) :
    lastAt cfg p w la r (n + 1) = lastAt cfg p w la r n := by
  unfold lastAt
  obtain ⟨h, obs, hv, -, hask⟩ := states_succ_cases (adaptiveCodedSolution cfg p) w la n
  rw [hv]
  by_cases hh : w.host r = h
  · subst hh
    rw [Function.update_self, List.map_append, List.map_singleton, runHost_concat]
    refine stepHost_lastPlayed_of_ne Nat.floor Int.floor cfg p _ _ _ r fun outs rep hobs => ?_
    cases obs with
    | asked r' outs' rep' =>
        have hr : r' = r := by
          simp only [toHostEvent, toObs, Obs.asked.injEq] at hobs
          exact hobs.1
        subst hr
        exact hn (hask r' outs' rep' rfl).2
    | handed _ _ => simp [toHostEvent, toObs] at hobs
    | received _ _ _ _ => simp [toHostEvent, toObs] at hobs
    | timer => simp [toHostEvent, toObs] at hobs
  · rw [Function.update_of_ne hh]

/-- **The request of block `b` of speaker `r`** (`lastAt_asked`): the new last played sample of
`r` and the action's plays come from one `playBlock` over the block, from `lastAt n`. -/
theorem lastAt_asked (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) {r : Fin R} {b n : ℕ}
    (he : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
      ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.asked r b)) :
    ∃ g tg q, lastAt cfg p w la r (n + 1)
        = (playBlock p g tg (lastAt cfg p w la r n) q ((w.speaker r).block b)).1
      ∧ ∀ k, (adaptiveCodedSolution cfg p (w.host r)
          (((adaptiveCodedSolution cfg p).states w la n).views (w.host r)
            ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
              .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k
        = playAt (playBlock p g tg (lastAt cfg p w la r n) q ((w.speaker r).block b)).2.2 k := by
  set st := runHost Nat.floor Int.floor cfg p (w.host r)
    ((((adaptiveCodedSolution cfg p).states w la n).views (w.host r)).map toHostEvent)
  obtain ⟨g, tg, h1, h2⟩ := stepHost_asked_playout Nat.floor Int.floor cfg p (w.host r) st
    ((w.clock (w.host r)).read ((w.speaker r).asked b)) r ((w.speaker r).block b)
    ((w.speaker r).reported b)
  refine ⟨g, tg, st.lqr r, ?_, fun k => ?_⟩
  · unfold lastAt
    rw [asked_step_views _ w la he, Function.update_self, List.map_append, List.map_singleton,
      runHost_concat]
    exact h1
  · rw [adaptiveCodedSolution_append]
    exact congrArg (fun l => playAt l k) h2

/-- **The last played position does not go back along the run** (`lastAt_posLE`), for
`0 ≤ u ≤ 1`. -/
theorem lastAt_posLE (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (hu0 : 0 ≤ p.speedBound)
    (hu1 : p.speedBound ≤ 1) (w : World H R) (la : ℕ+) (r : Fin R) {n₁ n₂ : ℕ}
    (h : n₁ ≤ n₂) : PosLE (lastAt cfg p w la r n₁) (lastAt cfg p w la r n₂) := by
  induction n₂, h using Nat.le_induction with
  | base => exact PosLE.refl _
  | succ n _ ih =>
      refine ih.trans ?_
      by_cases hn : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
          ((adaptiveCodedSolution cfg p).states w la n).toState.due
          = some (.asked r (((adaptiveCodedSolution cfg p).states w la n).askedNext r))
      · obtain ⟨g, tg, q, h1, -⟩ := lastAt_asked cfg p w la hn
        rw [h1]
        exact fold_posLE hu0 hu1 g tg _ (lastAt cfg p w la r n, q, [])
      · rw [lastAt_succ_of_ne cfg p w la r n hn]
        exact PosLE.refl _

/-- Steps that handle no request of `r` keep its last played sample. -/
theorem lastAt_eq_of_no_asked (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (r : Fin R) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (hno : ∀ n, n₁ ≤ n → n < n₂ →
      earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
        ((adaptiveCodedSolution cfg p).states w la n).toState.due
        ≠ some (.asked r (((adaptiveCodedSolution cfg p).states w la n).askedNext r))) :
    lastAt cfg p w la r n₂ = lastAt cfg p w la r n₁ := by
  induction n₂, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      rw [lastAt_succ_of_ne cfg p w la r n (hno n hn (Nat.lt_succ_self n)),
        ih fun j hj hjn => hno j hj (by omega)]

/-- The request of a later block is handled at a later step. -/
theorem asked_step_lt (σ : CodedSolution H R (Msg H R ℝ)) (w : World H R) (la : ℕ+)
    {r : Fin R} {b₁ b₂ n₁ n₂ : ℕ} (hb₁ : (σ.states w la n₁).askedNext r = b₁)
    (hb₂ : (σ.states w la n₂).askedNext r = b₂) (hb : b₁ < b₂) : n₁ < n₂ := by
  by_contra hcon
  have := askedNext_monotone σ w la r (show n₂ ≤ n₁ by omega)
  simp only at this
  omega

/-- **Every run of the adaptive solution keeps the speed bound**
(`adaptiveCodedSolution_withinStep`): two adjacent played samples of a speaker are at most
`speedBound` away from a unit step. Within a block this is `playSample_step_le`; across blocks,
the last played sample is kept until the next request of the speaker. -/
theorem adaptiveCodedSolution_withinStep (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hu0 : 0 ≤ p.speedBound) (w : World H R) (la : ℕ+) :
    (adaptiveCodedSolution cfg p).WithinStep w la p.speedBound := by
  intro r k x y hx hy _ _
  obtain ⟨b₁, n₁, hk₁, hb₁, he₁, hx'⟩ := exists_asked_step_of_plays _ w la hx
  obtain ⟨b₂, n₂, hk₂, hb₂, he₂, hy'⟩ := exists_asked_step_of_plays _ w la hy
  obtain ⟨g, tg, q, hl, hp⟩ := lastAt_asked cfg p w la he₁
  rw [hp] at hx'
  rcases block_succ hk₁ hk₂ with rfl | ⟨rfl, hfirst⟩
  · obtain rfl := asked_step_eq _ w la hb₁ he₁ hb₂ he₂
    rw [hp] at hy'
    exact fold_emit_step hu0 g tg (acc := (lastAt cfg p w la r n₁, q, [])) rfl (playAt_mem hx')
      (playAt_mem hy')
  · have hlt₁ := (w.speaker r).first_strictMono (Nat.lt_add_one b₁)
    have hk : k = (w.speaker r).first b₁
        + ((w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁) - 1 := by omega
    have hx'' := playAt_mem hx'
    rw [hk] at hx''
    have hlast : lastAt cfg p w la r (n₁ + 1) = some (k, x) := by
      rw [hl, hk]
      exact fold_emit_last p g tg (by omega) (acc := (lastAt cfg p w la r n₁, q, [])) rfl hx''
    have hn := asked_step_lt _ w la hb₁ hb₂ (Nat.lt_succ_self b₁)
    have hsame : lastAt cfg p w la r n₂ = lastAt cfg p w la r (n₁ + 1) :=
      lastAt_eq_of_no_asked cfg p w la r hn fun n h1 h2 he => by
        have ha1 := askedNext_monotone (adaptiveCodedSolution cfg p) w la r h1
        have ha2 := askedNext_monotone (adaptiveCodedSolution cfg p) w la r h2.le
        simp only [askedNext_succ_of_asked _ w la he₁] at ha1 ha2
        have hbn : ((adaptiveCodedSolution cfg p).states w la n).askedNext r = b₁ + 1 := by
          omega
        rw [hbn] at he
        exact absurd (asked_step_eq _ w la hbn he hb₂ he₂) (by omega)
    obtain ⟨g₂, tg₂, q₂, -, hp₂⟩ := lastAt_asked cfg p w la he₂
    rw [hp₂] at hy'
    have hy'' := playAt_mem hy'
    rw [hsame, hlast] at hy''
    unfold playBlock PlaybackDevice.block at hy''
    rw [hfirst] at hy''
    exact fold_emit_first hu0 g₂ tg₂ hy''

/-- **Played positions do not go back** (`adaptiveCodedSolution_plays_mono`): with
`0 ≤ speedBound ≤ 1`, the positions that a speaker plays are nondecreasing in the output sample,
also across samples that play nothing. -/
theorem adaptiveCodedSolution_plays_mono (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hu0 : 0 ≤ p.speedBound) (hu1 : p.speedBound ≤ 1) (w : World H R) (la : ℕ+) (r : Fin R)
    {k₁ k₂ : ℕ} {x y : ℝ} (hlt : k₁ < k₂)
    (hx : (adaptiveCodedSolution cfg p).plays w la r k₁ = some x)
    (hy : (adaptiveCodedSolution cfg p).plays w la r k₂ = some y) : x ≤ y := by
  obtain ⟨b₁, n₁, hk₁, hb₁, he₁, hx'⟩ := exists_asked_step_of_plays _ w la hx
  obtain ⟨b₂, n₂, hk₂, hb₂, he₂, hy'⟩ := exists_asked_step_of_plays _ w la hy
  obtain ⟨g, tg, q, hl, hp⟩ := lastAt_asked cfg p w la he₁
  rw [hp] at hx'
  rcases (block_le hk₁ hk₂ hlt.le).lt_or_eq with hb | rfl
  · obtain ⟨g₂, tg₂, q₂, -, hp₂⟩ := lastAt_asked cfg p w la he₂
    rw [hp₂] at hy'
    have h1 : PosLE (some (k₁, x)) (lastAt cfg p w la r (n₁ + 1)) := by
      rw [hl]
      exact (fold_emit_posLE hu0 hu1 g tg (acc := (lastAt cfg p w la r n₁, q, [])) rfl
        (playAt_mem hx')).2
    have h2 := (fold_emit_posLE hu0 hu1 g₂ tg₂ (acc := (lastAt cfg p w la r n₂, q₂, [])) rfl
      (playAt_mem hy')).1
    have hn := asked_step_lt _ w la hb₁ hb₂ hb
    obtain ⟨_, _, hz, hxz⟩ :=
      (h1.trans ((lastAt_posLE cfg p hu0 hu1 w la r hn).trans h2)) k₁ x rfl
    cases hz
    exact hxz
  · obtain rfl := asked_step_eq _ w la hb₁ he₁ hb₂ he₂
    rw [hp] at hy'
    exact fold_emit_mono hu0 hu1 g tg hlt (acc := (lastAt cfg p w la r n₁, q, [])) rfl
      (playAt_mem hx') (playAt_mem hy')

/-- **The speed bound of the adaptive solution for the model `m`**
(`adaptiveCodedSolutionOfTold_withinStep`): for `0 ≤ u`, every run stays within the speed bound
`u`. -/
theorem adaptiveCodedSolutionOfTold_withinStep (m : Told H R) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu : 0 ≤ u) (adaptTime : ℝ) (w : World H R) (la : ℕ+) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).WithinStep w la u :=
  adaptiveCodedSolution_withinStep _ (paramsOfTold m lookahead c u adaptTime) hu w la

/-- **Played positions of the adaptive solution for the model `m` do not go back**
(`adaptiveCodedSolutionOfTold_plays_mono`), for `0 ≤ u ≤ 1`. -/
theorem adaptiveCodedSolutionOfTold_plays_mono (m : Told H R) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (adaptTime : ℝ) (w : World H R) (la : ℕ+)
    (r : Fin R) {k₁ k₂ : ℕ} {x y : ℝ} (hlt : k₁ < k₂)
    (hx : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).plays w la r k₁ = some x)
    (hy : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).plays w la r k₂ = some y) :
    x ≤ y :=
  adaptiveCodedSolution_plays_mono _ (paramsOfTold m lookahead c u adaptTime) hu0 hu1 w la r hlt
    hx hy

end PlayoutRun

/-! ## The network budget -/

section Budget

variable {H : Type} {R : ℕ}

/-- The frames that the budgets count for a send (`sendCost`): a capture block for an audio
symbol, none for a control message. -/
def sendCost {K : Type} (cfg : ToldConfig H R K) (s : Option (ℕ × ℕ)) : ℕ :=
  if s.isSome then cfg.capBlock else 0

/-- The readings and frame costs of the sends of lane `l` to host `d` in a list of sends with
their readings (`laneSends`). -/
def laneSends {K : Type} [DecidableEq H] (cost : Option (ℕ × ℕ) → ℕ) (l : Lane) (d : H)
    (G : List (K × H × Msg H R K × Option (ℕ × ℕ))) : List (K × ℕ) :=
  (G.filter fun x => x.2.2.1.lane = l ∧ x.2.1 = d).map fun x => (x.1, cost x.2.2.2)

/-- `laneSends` of two lists of sends, one after the other. -/
theorem laneSends_append {K : Type} [DecidableEq H] (cost : Option (ℕ × ℕ) → ℕ) (l : Lane)
    (d : H) (A B : List (K × H × Msg H R K × Option (ℕ × ℕ))) :
    laneSends cost l d (A ++ B) = laneSends cost l d A ++ laneSends cost l d B := by
  simp only [laneSends, List.filter_append, List.map_append]

/-- An entry of `laneSends` has the reading of a send of the list. -/
theorem mem_laneSends {K : Type} [DecidableEq H] {cost : Option (ℕ × ℕ) → ℕ} {l : Lane} {d : H}
    {G : List (K × H × Msg H R K × Option (ℕ × ℕ))} {x : K × ℕ} (hx : x ∈ laneSends cost l d G) :
    ∃ y ∈ G, y.1 = x.1 := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨y, (List.mem_filter.1 hy).1, rfl⟩

/-- A list of readings and frame costs fits the budget `b` of messages and frames. -/
def FitsBudget {K : Type} (b : ℕ × ℕ) (L : List (K × ℕ)) : Prop :=
  L.length ≤ b.1 ∧ (L.map Prod.snd).sum ≤ b.2

/-- A sublist of a list that fits a budget fits it. -/
theorem FitsBudget.of_sublist {K : Type} {b : ℕ × ℕ} {L₁ L₂ : List (K × ℕ)}
    (h : L₁.Sublist L₂) (h₂ : FitsBudget b L₂) : FitsBudget b L₁ :=
  ⟨h.length_le.trans h₂.1, ((h.map Prod.snd).sum_le_sum fun _ _ => Nat.zero_le _).trans h₂.2⟩

/-- **The gate invariant** (`GateInvariant`): at every reading `c` from `now` on, the send logs
hold exactly the sends of the history `G` within `W` before `c`, and those of each lane and
destination fit the lane's budget. -/
def GateInvariant {K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    (budget : Lane → ℕ × ℕ) (cost : Option (ℕ × ℕ) → ℕ) (W now : K)
    (log : Lane → H → List (K × ℕ)) (G : List (K × H × Msg H R K × Option (ℕ × ℕ))) : Prop :=
  ∀ c, now ≤ c → ∀ l d,
    (log l d).filter (fun x => decide (c - x.1 ≤ W))
        = (laneSends cost l d G).filter (fun x => decide (c - x.1 ≤ W))
      ∧ FitsBudget (budget l) ((laneSends cost l d G).filter fun x => decide (c - x.1 ≤ W))

/-- The sends within `W` before `now` that are within `W` before a later `c`. -/
theorem filter_recent_of_le {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W now c : K} (hc : now ≤ c) (L : List (K × ℕ)) :
    (L.filter fun x => decide (now - x.1 ≤ W)).filter (fun x => decide (c - x.1 ≤ W))
      = L.filter fun x => decide (c - x.1 ≤ W) := by
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases h : c - x.1 ≤ W
  · have h' : now - x.1 ≤ W := by linarith only [h, hc]
    simp only [h, h', decide_true, Bool.and_self]
  · simp only [h, decide_false, Bool.false_and]

/-- One candidate through `gateStep`: it passes or not, and when it passes, its lane's recent
sends to its destination with it fit the lane's budget. -/
theorem gateStep_eq {K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    (budget : Lane → ℕ × ℕ) (cost : Option (ℕ × ℕ) → ℕ) (W now : K)
    (acc : (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ)))
    (d' : H) (msg : Msg H R K) (o : Option (ℕ × ℕ)) :
    ∃ pass : Bool,
      gateStep budget cost W now acc (d', msg, o)
        = (Function.update acc.1 msg.lane (Function.update (acc.1 msg.lane) d'
            ((acc.1 msg.lane d').filter (fun x => decide (now - x.1 ≤ W))
              ++ if pass then [(now, cost o)] else [])),
          acc.2 ++ if pass then [(d', msg, o)] else [])
      ∧ (pass = true → FitsBudget (budget msg.lane)
          ((acc.1 msg.lane d').filter (fun x => decide (now - x.1 ≤ W)) ++ [(now, cost o)])) := by
  unfold gateStep
  dsimp only
  split_ifs with hpass
  · refine ⟨true, rfl, fun _ => ?_⟩
    simp only [FitsBudget, List.length_append, List.length_singleton, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton]
    exact hpass
  · exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil],
      fun h => absurd h Bool.false_ne_true⟩

/-- **One candidate through the budgets keeps the gate invariant** (`gateStep_invariant`). -/
theorem gateStep_invariant {K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {budget : Lane → ℕ × ℕ} {cost : Option (ℕ × ℕ) → ℕ} {W now : K}
    (G : List (K × H × Msg H R K × Option (ℕ × ℕ)))
    (acc : (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ)))
    (x : H × Msg H R K × Option (ℕ × ℕ)) (hacc : GateInvariant budget cost W now acc.1 G) :
    ∃ N, (gateStep budget cost W now acc x).2 = acc.2 ++ N
      ∧ GateInvariant budget cost W now (gateStep budget cost W now acc x).1
        (G ++ N.map (Prod.mk now)) := by
  obtain ⟨d', msg, o⟩ := x
  obtain ⟨pass, heq, hfit⟩ := gateStep_eq budget cost W now acc d' msg o
  refine ⟨if pass then [(d', msg, o)] else [], by rw [heq], ?_⟩
  rw [heq]
  dsimp only
  intro c hc l d
  obtain ⟨h1, h2⟩ := hacc c hc l d
  rw [laneSends_append]
  by_cases hld : msg.lane = l ∧ d' = d
  · obtain ⟨rfl, rfl⟩ := hld
    have hN : laneSends cost msg.lane d'
        ((if pass then [(d', msg, o)] else []).map (Prod.mk now))
          = if pass then [(now, cost o)] else [] := by
      cases pass <;> simp [laneSends]
    have hlog : ((acc.1 msg.lane d').filter fun x => decide (now - x.1 ≤ W)).filter
        (fun x => decide (c - x.1 ≤ W))
          = (laneSends cost msg.lane d' G).filter (fun x => decide (c - x.1 ≤ W)) := by
      rw [filter_recent_of_le hc, h1]
    rw [hN, Function.update_self, Function.update_self]
    refine ⟨by rw [List.filter_append, List.filter_append, hlog], ?_⟩
    cases pass with
    | false => simpa using h2
    | true =>
        refine FitsBudget.of_sublist ?_ (hfit rfl)
        rw [List.filter_append, ← hlog]
        exact List.filter_sublist.append List.filter_sublist
  · have hN : laneSends cost l d ((if pass then [(d', msg, o)] else []).map (Prod.mk now))
        = [] := by
      cases pass <;> simp [laneSends, hld]
    have hupd : Function.update acc.1 msg.lane (Function.update (acc.1 msg.lane) d'
        ((acc.1 msg.lane d').filter (fun x => decide (now - x.1 ≤ W))
          ++ if pass then [(now, cost o)] else [])) l d = acc.1 l d := by
      by_cases hl : l = msg.lane
      · subst hl
        rw [Function.update_self, Function.update_of_ne fun h => hld ⟨rfl, h.symm⟩]
      · rw [Function.update_of_ne hl]
    rw [hN, List.append_nil, hupd]
    exact ⟨h1, h2⟩

/-- **The budgets keep the gate invariant** (`gateSends_invariant`): when the logs before an
event hold the recent sends of the history `G`, the logs after it hold those of the history with
the sends that passed, at the event's reading. -/
theorem gateSends_invariant {K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {budget : Lane → ℕ × ℕ} {cost : Option (ℕ × ℕ) → ℕ} {W now : K}
    (G : List (K × H × Msg H R K × Option (ℕ × ℕ))) :
    ∀ (cands : List (H × Msg H R K × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ))),
      GateInvariant budget cost W now acc.1 (G ++ acc.2.map (Prod.mk now)) →
      GateInvariant budget cost W now (cands.foldl (gateStep budget cost W now) acc).1
        (G ++ (cands.foldl (gateStep budget cost W now) acc).2.map (Prod.mk now))
  | [], _, h => h
  | x :: cands, acc, h => by
      obtain ⟨N, hN, hinv⟩ := gateStep_invariant _ acc x h
      refine gateSends_invariant G cands _ ?_
      rw [hN, List.map_append, ← List.append_assoc]
      exact hinv

variable [DecidableEq H]

/-- **One event through the budgets** (`stepHost_gate`): the handler of an event keeps the send
logs, and the event's sends and new logs are those that `gateSends` gives from them at the
event's reading. -/
theorem stepHost_gate {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ) (floorInt : K → ℤ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (st : HostState H R K)
    (e : HostEvent H R K) :
    ∃ (log₀ : Lane → H → List (K × ℕ)) (cands : List (H × Msg H R K × Option (ℕ × ℕ))),
      log₀ = st.log
      ∧ (stepHost toNat floorInt cfg p h st e).1.log
        = (gateSends (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading log₀ cands).1
      ∧ (stepHost toNat floorInt cfg p h st e).2.sends
        = (gateSends (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading log₀ cands).2 := by
  refine ⟨_, _, ?_, rfl, rfl⟩
  rcases e with ⟨now, obs⟩
  dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have h0 := (stepHost_init_keeps st now).2.1
  cases obs with
  | handed frames rep => exact (stepHanded_keeps cfg p h st0 now frames rep).2.1.trans h0
  | asked r outs rep => exact h0
  | received origin contents brought stamp =>
      exact (stepReceived_keeps toNat cfg p h st0 now origin contents brought stamp).2.1.trans h0
  | timer => exact (stepTimer_keeps cfg p h st0 now).2.1.trans h0

/-- One step of `runSends`: the state after the event, and the sends so far. -/
def runSendsStep {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ) (floorInt : K → ℤ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (acc : HostState H R K × List (K × H × Msg H R K × Option (ℕ × ℕ)))
    (e : HostEvent H R K) : HostState H R K × List (K × H × Msg H R K × Option (ℕ × ℕ)) :=
  ((stepHost toNat floorInt cfg p h acc.1 e).1,
    acc.2 ++ (stepHost toNat floorInt cfg p h acc.1 e).2.sends.map (Prod.mk e.reading))

/-- The sends of host `h` over its view, each with the reading of its event (`runSends`). -/
def runSends {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ) (floorInt : K → ℤ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (view : List (HostEvent H R K)) :
    List (K × H × Msg H R K × Option (ℕ × ℕ)) :=
  (view.foldl (runSendsStep toNat floorInt cfg p h) (HostState.init cfg, [])).2

/-- The states in the fold of `runSends` are those of `runHost`. -/
theorem runSends_fst {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ) (floorInt : K → ℤ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (view : List (HostEvent H R K)) :
    (view.foldl (runSendsStep toNat floorInt cfg p h) (HostState.init cfg, [])).1
      = runHost toNat floorInt cfg p h view := by
  have key : ∀ (l : List (HostEvent H R K))
      (a : HostState H R K × List (K × H × Msg H R K × Option (ℕ × ℕ)))
      (b : HostState H R K × HostAction H R K), a.1 = b.1 →
      (l.foldl (runSendsStep toNat floorInt cfg p h) a).1
        = (l.foldl (fun acc e => stepHost toNat floorInt cfg p h acc.1 e) b).1 := by
    intro l
    induction l with
    | nil => exact fun a b hab => hab
    | cons e l ih => exact fun a b hab => ih _ _ (by simp only [runSendsStep, hab])
  exact key view _ _ rfl

/-- One more event adds the sends that passed the budgets, at its reading. -/
theorem runSends_append {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ) (floorInt : K → ℤ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (view : List (HostEvent H R K))
    (e : HostEvent H R K) :
    runSends toNat floorInt cfg p h (view ++ [e]) = runSends toNat floorInt cfg p h view
      ++ (stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h view) e).2.sends.map
        (Prod.mk e.reading) := by
  simp only [runSends, List.foldl_append, List.foldl_cons, List.foldl_nil, runSendsStep,
    runSends_fst]

/-- Every send of a view has the reading of one of its events. -/
theorem runSends_reading_le {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ) (floorInt : K → ℤ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) {c : K} :
    ∀ {view : List (HostEvent H R K)}, (∀ e ∈ view, e.reading ≤ c) →
      ∀ x ∈ runSends toNat floorInt cfg p h view, x.1 ≤ c := by
  intro view
  induction view using List.reverseRecOn with
  | nil => exact fun _ x hx => absurd hx List.not_mem_nil
  | append_singleton v e ih =>
      intro hc x hx
      rw [runSends_append, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ih (fun e' he' => hc e' (List.mem_append_left _ he')) x hx
      · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact hc e (List.mem_append_right _ (List.mem_singleton_self e))

/-- **The budgets of a host hold over every window of readings** (`runSends_fits`): over a view
whose readings do not decrease, the sends of each lane to each destination with readings in any
window `[c - W, c]`, `W` the clock-rate bound, fit the lane's budget; and from the last reading
on, the send logs hold the recent sends. -/
theorem runSends_fits {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) :
    ∀ {view : List (HostEvent H R K)}, view.Pairwise (fun a b => a.reading ≤ b.reading) →
      (∀ c, (∀ e ∈ view, e.reading ≤ c) →
        GateInvariant (laneBudget cfg p) (sendCost cfg) cfg.rateBound c
          (runHost toNat floorInt cfg p h view).log (runSends toNat floorInt cfg p h view))
      ∧ ∀ c l d, FitsBudget (laneBudget cfg p l)
        ((laneSends (sendCost cfg) l d (runSends toNat floorInt cfg p h view)).filter
          fun x => decide (x.1 ≤ c ∧ c - x.1 ≤ cfg.rateBound)) := by
  intro view
  induction view using List.reverseRecOn with
  | nil =>
      intro _
      exact ⟨fun _ _ _ _ _ _ => ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩,
        fun _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  | append_singleton v e ih =>
      intro hv
      rw [List.pairwise_append] at hv
      obtain ⟨hv, -, hle⟩ := hv
      obtain ⟨ih1, ih2⟩ := ih hv
      have hle' : ∀ a ∈ v, a.reading ≤ e.reading :=
        fun a ha => hle a ha e (List.mem_singleton_self e)
      obtain ⟨log₀, cands, hlog₀, hlog, hsends⟩ :=
        stepHost_gate toNat floorInt cfg p h (runHost toNat floorInt cfg p h v) e
      have hinv := gateSends_invariant (runSends toNat floorInt cfg p h v) cands (log₀, [])
        (by rw [List.map_nil, List.append_nil, hlog₀]; exact ih1 e.reading hle')
      change GateInvariant _ _ _ _ (gateSends (laneBudget cfg p) (sendCost cfg) cfg.rateBound
        e.reading log₀ cands).1 (runSends toNat floorInt cfg p h v ++ (gateSends (laneBudget cfg p)
          (sendCost cfg) cfg.rateBound e.reading log₀ cands).2.map (Prod.mk e.reading)) at hinv
      rw [← hlog, ← hsends, ← runSends_append, ← runHost_concat] at hinv
      refine ⟨fun c hc c' hc' => hinv c'
        ((hc e (List.mem_append_right _ (List.mem_singleton_self e))).trans hc'), fun c l d => ?_⟩
      rcases lt_or_ge c e.reading with hlt | hge
      · have hnil : (laneSends (sendCost cfg) l d
            ((stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h v) e).2.sends.map
              (Prod.mk e.reading))).filter
            (fun x => decide (x.1 ≤ c ∧ c - x.1 ≤ cfg.rateBound)) = [] := by
          refine List.filter_eq_nil_iff.2 fun x hx => ?_
          obtain ⟨y, hy, hyx⟩ := mem_laneSends hx
          obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
          simp only [decide_eq_true_eq, not_and, not_le]
          intro hxc
          exact absurd hxc (by rw [← hyx]; exact not_le.2 hlt)
        rw [runSends_append, laneSends_append, List.filter_append, hnil, List.append_nil]
        exact ih2 c l d
      · refine (hinv c hge l d).2.of_sublist (List.monotone_filter_right _ fun x hx => ?_)
        simp only [decide_eq_true_eq] at hx ⊢
        exact hx.2

end Budget

section BudgetRun

variable {H : Type} {R : ℕ} [DecidableEq H]

omit [DecidableEq H] in
/-- The frames of a coded send are at most those that the budgets counted for it. -/
theorem codedSendOf_cost_le (cfg : ToldConfig H R ℝ) (k : ℕ+) (held : Finset ℕ)
    (o : Option (ℕ × ℕ)) :
    ((codedSendOf k cfg.capBlock o).authorize held).cost ≤ sendCost cfg o := by
  rcases o with _ | ⟨g, i⟩
  · simp [codedSendOf, CodedSend.authorize, CodedSend.cost, sendCost]
  · simp only [codedSendOf, CodedSend.authorize, sendCost, Option.isSome_some, ↓reduceIte]
    split_ifs
    · show (Finset.univ.sup fun b => ((fecGroup k cfg.capBlock g).blockFrames b).card)
        ≤ cfg.capBlock
      refine Finset.sup_le fun b _ => ?_
      show (Finset.Ico ((g * k + b) * cfg.capBlock) ((g * k + b + 1) * cfg.capBlock)).card
        ≤ cfg.capBlock
      rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
    · simp [CodedSend.cost]

/-- **Readings along a view do not decrease** (`views_reading_sorted`), and none is past the
host's reading at the event of the current step. -/
theorem views_reading_sorted {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (i : H) (n : ℕ) :
    ((σ.states w la n).views i).Pairwise (fun a b => a.reading ≤ b.reading)
      ∧ ∀ e ∈ (σ.states w la n).views i, e.reading ≤ (w.clock i).read (σ.eventTime w la n) := by
  induction n with
  | zero => exact ⟨List.Pairwise.nil, fun e he => absurd he List.not_mem_nil⟩
  | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hmono : (w.clock i).read (σ.eventTime w la n)
          ≤ (w.clock i).read (σ.eventTime w la (n + 1)) :=
        (w.clock i).strictMono.monotone (CodedSolution.eventTime_mono σ w la (Nat.le_succ n))
      obtain ⟨h, obs, hv, -, -⟩ := states_succ_cases σ w la n
      rw [hv]
      by_cases hh : h = i
      · subst hh
        rw [Function.update_self]
        refine ⟨List.pairwise_append.2 ⟨ih1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩,
          fun e he => ?_⟩
        · rw [List.mem_singleton.1 hb]
          exact ih2 a ha
        · rcases List.mem_append.1 he with he | he
          · exact (ih2 e he).trans hmono
          · rw [List.mem_singleton.1 he]
            exact hmono
      · rw [Function.update_of_ne (Ne.symm hh)]
        exact ⟨ih1, fun e he => (ih2 e he).trans hmono⟩

/-- **The run's sends from host `i` are those that passed its budgets**
(`sent_forall₂_runSends`): in order, each send of the run from `i` is an entry of `runSends` of
`i`'s view, at a true time whose reading is the entry's, to the entry's destination, with at most
the frames that the budgets counted. -/
theorem sent_forall₂_runSends (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (i : H) (n : ℕ) :
    List.Forall₂ (fun (s : Sent H) (x : ℝ × H × Msg H R ℝ × Option (ℕ × ℕ)) =>
        (w.clock i).read s.time = x.1 ∧ s.destination = x.2.1 ∧ s.frames ≤ sendCost cfg x.2.2.2)
      (((adaptiveCodedSolution cfg p).states w la n).sent.filter fun s => s.origin = i)
      (runSends Nat.floor Int.floor cfg p i
        ((((adaptiveCodedSolution cfg p).states w la n).views i).map toHostEvent)) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih =>
      obtain ⟨h, obs, hv, hs, -⟩ := states_succ_cases (adaptiveCodedSolution cfg p) w la n
      rw [hv, hs, List.filter_append]
      by_cases hh : h = i
      · subst hh
        rw [Function.update_self, List.map_append, List.map_singleton, runSends_append,
          adaptiveCodedSolution_append]
        refine List.rel_append ih ?_
        rw [List.filter_eq_self.2 fun s hs => ?_]
        · simp only [HostAction.toCodedAction, List.map_map]
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
          exact fun x _ => ⟨rfl, rfl, codedSendOf_cost_le cfg _ _ _⟩
        · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs
          simp
      · rw [Function.update_of_ne (Ne.symm hh),
          (List.filter_eq_nil_iff (l := List.map _ _)).2 fun s hs => ?_, List.append_nil]
        · exact ih
        · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs
          simpa using hh

/-- The sums over a list split across the six dedicated lanes. -/
theorem sum_filter_lanes {α : Type} (lane : α → Lane) (f : α → ℕ) (q : α → Bool)
    (L : List α) :
    ((L.filter q).map f).sum
      = ((L.filter fun x => q x && decide (lane x = .ping)).map f).sum
        + ((L.filter fun x => q x && decide (lane x = .pong)).map f).sum
        + ((L.filter fun x => q x && decide (lane x = .report)).map f).sum
        + ((L.filter fun x => q x && decide (lane x = .timerFeedback)).map f).sum
        + ((L.filter fun x => q x && decide (lane x = .audioFresh)).map f).sum
        + ((L.filter fun x => q x && decide (lane x = .audioRetx)).map f).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
      rcases hq : q x with _ | _
      · simpa [List.filter_cons, hq] using ih
      · rcases hl : lane x with _ | _ | _ | _ | _ | _ <;> simp [hq, hl] at ih ⊢ <;> omega

/-- Counting a list as a sum of ones. -/
theorem sum_map_one {α : Type} (L : List α) : (L.map fun _ => (1 : ℕ)).sum = L.length := by
  simp

/-- Sums along lists related elementwise by `f a ≤ g b`. -/
theorem forall₂_sum_le {α β : Type} {Rel : α → β → Prop} {f : α → ℕ} {g : β → ℕ}
    (hR : ∀ a b, Rel a b → f a ≤ g b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rel l₁ l₂ → (l₁.map f).sum ≤ (l₂.map g).sum
  | _, _, .nil => le_rfl
  | _, _, .cons h hs => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hR _ _ h) (forall₂_sum_le hR hs)

/-- **Every run of the adaptive solution stays within the network's budget**
(`adaptiveCodedSolution_withinBudget`): when the six dedicated lanes share the link's message and
frame budgets and no host clock advances by more than the clock-rate bound over a second, every
link carries at most the link's messages and frames in every second of true time. -/
theorem adaptiveCodedSolution_withinBudget (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hlanes : p.pingMsgs + p.pongMsgs + p.reportMsgs + p.fbMsgs + p.freshMsgs + p.retxMsgs
        = cfg.messages ∧ p.freshFrames + p.retxFrames = cfg.frames)
    (w : World H R) (la : ℕ+)
    (hclock : ∀ i t, (w.clock i).read (t + 1) - (w.clock i).read t ≤ cfg.rateBound) :
    (adaptiveCodedSolution cfg p).WithinBudget w la cfg.messages cfg.frames := by
  intro n i j t
  dsimp only
  set st := (adaptiveCodedSolution cfg p).states w la n
  set G := runSends Nat.floor Int.floor cfg p i ((st.views i).map toHostEvent) with hG
  set q : ℝ × H × Msg H R ℝ × Option (ℕ × ℕ) → Bool := fun x =>
    decide (x.2.1 = j ∧ (w.clock i).read t ≤ x.1 ∧ x.1 < (w.clock i).read (t + 1)) with hq
  have hmono := (w.clock i).strictMono
  have hF := List.rel_filter
    (p := fun s : Sent H => decide (s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1)) (q := q)
    (fun s x hsx => by
      obtain ⟨h1, h2, -⟩ := hsx
      simp only [hq, decide_eq_true_eq]
      rw [← h1, ← h2, hmono.le_iff_le, hmono.lt_iff_lt]) (sent_forall₂_runSends cfg p w la i n)
  have hwin : (st.sent.filter fun s => s.origin = i ∧ s.destination = j ∧ t ≤ s.time
      ∧ s.time < t + 1) = (st.sent.filter fun s => s.origin = i).filter
        fun s => decide (s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1) := by
    rw [List.filter_filter]
    refine List.filter_congr fun s _ => ?_
    by_cases ho : s.origin = i <;> simp [ho]
  have hfits := (runSends_fits Nat.floor Int.floor cfg p i ((List.pairwise_map (f := toHostEvent)).2
    (views_reading_sorted (adaptiveCodedSolution cfg p) w la i n).1)).2
      ((w.clock i).read t + cfg.rateBound)
  have hlane : ∀ l, (G.filter fun x => q x && decide (x.2.2.1.lane = l)).length
        ≤ (laneBudget cfg p l).1
      ∧ ((G.filter fun x => q x && decide (x.2.2.1.lane = l)).map
        fun x => sendCost cfg x.2.2.2).sum ≤ (laneBudget cfg p l).2 := by
    intro l
    have hsub : ((G.filter fun x => q x && decide (x.2.2.1.lane = l)).map
        fun x => (x.1, sendCost cfg x.2.2.2)).Sublist
        ((laneSends (sendCost cfg) l j G).filter fun x =>
          decide (x.1 ≤ (w.clock i).read t + cfg.rateBound
            ∧ (w.clock i).read t + cfg.rateBound - x.1 ≤ cfg.rateBound)) := by
      rw [laneSends, List.filter_map, List.filter_filter]
      refine (List.monotone_filter_right _ fun x hx => ?_).map _
      simp only [hq, Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply] at hx ⊢
      obtain ⟨⟨hj, h1, h2⟩, hl⟩ := hx
      exact ⟨⟨by linarith only [h2, hclock i t], by linarith only [h1]⟩, hl, hj⟩
    obtain ⟨h1, h2⟩ := (hfits l j).of_sublist hsub
    rw [List.length_map] at h1
    rw [List.map_map] at h2
    exact ⟨h1, h2⟩
  rw [hwin]
  refine ⟨?_, (forall₂_sum_le (fun s x hsx => hsx.2.2) hF).trans ?_⟩
  · rw [hF.length_eq, ← sum_map_one, sum_filter_lanes (fun x => x.2.2.1.lane) _ q G,
      sum_map_one, sum_map_one, sum_map_one, sum_map_one, sum_map_one, sum_map_one, ← hlanes.1]
    have h1 := (hlane .ping).1; have h2 := (hlane .pong).1; have h3 := (hlane .report).1
    have h4 := (hlane .timerFeedback).1; have h5 := (hlane .audioFresh).1
    have h6 := (hlane .audioRetx).1
    simp only [laneBudget] at h1 h2 h3 h4 h5 h6
    omega
  · rw [sum_filter_lanes (fun x => x.2.2.1.lane) _ q G, ← hlanes.2]
    have h1 := (hlane .ping).2; have h2 := (hlane .pong).2; have h3 := (hlane .report).2
    have h4 := (hlane .timerFeedback).2; have h5 := (hlane .audioFresh).2
    have h6 := (hlane .audioRetx).2
    simp only [laneBudget] at h1 h2 h3 h4 h5 h6
    omega

omit [DecidableEq H] in
/-- **A host clock advances at most at the rate bound** (`clock_read_sub_le_of_devices`): in a
world built from a draw with continuous wander and log-rates in range, a host clock advances by
at most `exp m.clockTolerance * (t₂ - t₁)` over `[t₁, t₂]`. -/
theorem clock_read_sub_le_of_devices {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hdev : Devices m f d w) (hwander : ∀ h k, Continuous (d.wander h k))
    (hlogRate : ∀ h, d.logRate h ≤ f.rateSpread) (h : H) {t₁ t₂ : Time} (h12 : t₁ ≤ t₂) :
    (w.clock h).read t₂ - (w.clock h).read t₁ ≤ Real.exp m.clockTolerance * (t₂ - t₁) := by
  rw [hdev.clock h t₂, hdev.clock h t₁]
  unfold Draw.reading
  have hcont : Continuous fun x => Real.exp (d.logRateAt f h x) := by
    refine Real.continuous_exp.comp ?_
    unfold Draw.logRateAt
    exact continuous_const.add (continuous_finsetSum _ fun k _ =>
      continuous_smoothBand (f.wanderSize_nonneg h k) (f.wanderTime_pos h k) (hwander h k))
  have hsub : d.offset h + (∫ x in (0 : ℝ)..t₂, Real.exp (d.logRateAt f h x))
        - (d.offset h + (∫ x in (0 : ℝ)..t₁, Real.exp (d.logRateAt f h x)))
      = ∫ x in t₁..t₂, Real.exp (d.logRateAt f h x) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t₁)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) t₁ t₂)
    linarith only [hsplit]
  rw [hsub]
  have hpt : ∀ x ∈ Set.Icc t₁ t₂,
      Real.exp (d.logRateAt f h x) ≤ Real.exp m.clockTolerance := fun x _ => by
    refine Real.exp_le_exp.mpr ?_
    unfold Draw.logRateAt
    have h2 : ∑ k ∈ Finset.range f.scales,
        smoothBand (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) x
        ≤ ∑ k ∈ Finset.range f.scales, f.wanderSize h k :=
      Finset.sum_le_sum fun k _ =>
        (abs_le.mp (abs_smoothBand_le (f.wanderSize_nonneg h k) (f.wanderTime_pos h k) _ _)).2
    linarith only [hlogRate h, h2, f.hostClock_within_tolerance h]
  have hint := intervalIntegral.integral_mono_on h12
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) t₁ t₂) intervalIntegrable_const hpt
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hint

/-- **The adaptive solution for the model `m` stays within the network's budget in a world built
from a draw** (`adaptiveCodedSolutionOfTold_withinBudget_of_devices`), when the draw's wander is
continuous and its log-rates are in range. -/
theorem adaptiveCodedSolutionOfTold_withinBudget_of_devices (m : Told H R) (f : Member m)
    {d : Draw H R} {w : World H R} (hdev : Devices m f d w)
    (hwander : ∀ h k, Continuous (d.wander h k)) (hlogRate : ∀ h, d.logRate h ≤ f.rateSpread)
    (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) (la : ℕ+) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).WithinBudget w la m.messages
      m.frames :=
  adaptiveCodedSolution_withinBudget (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime)
    (deriveProtocolParams_lanes Nat.floor Real.sqrt _ lookahead _ u adaptTime) w la fun i t => by
      have := clock_read_sub_le_of_devices hdev hwander hlogRate i
        (le_add_of_nonneg_right zero_le_one : t ≤ t + 1)
      rwa [add_sub_cancel_left, mul_one] at this

/-- **The adaptive solution for the model `m` stays within the network's budget**
(`adaptiveCodedSolutionOfTold_withinBudget`): almost surely in every member `f`, every link
carries at most `m.messages` messages and `m.frames` frames in every second, as the compared class
`CodedCompared` asks. -/
theorem adaptiveCodedSolutionOfTold_withinBudget (m : Told H R) (f : Member m) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) :
    AlmostSurely m f fun w =>
      (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).WithinBudget w lookahead m.messages
        m.frames := by
  intro Ω _ P D world hD hB
  exact Filter.Eventually.of_forall fun ω =>
    adaptiveCodedSolutionOfTold_withinBudget_of_devices m f (hB ω).toDevices
      (fun h k => hD.wander_continuous ω h k) (fun h => (hD.logRate_mem ω h).2) lookahead c u
      adaptTime lookahead

end BudgetRun

/-! ## Progress of the run -/

section Progress

variable {H : Type} {R : ℕ} {Msg : Type}

/-- Lowering one term of a sum of differences by one. -/
theorem sum_sub_succ {ι : Type} [Fintype ι] [DecidableEq ι] (f g g' : ι → ℕ) (i : ι)
    (hi : g i < f i) (hgi : g' i = g i + 1) (hg : ∀ j, j ≠ i → g' j = g j) :
    ∑ j, (f j - g' j) + 1 = ∑ j, (f j - g j) := by
  rw [← Finset.add_sum_erase _ (fun j => f j - g' j) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => f j - g j) (Finset.mem_univ i),
    Finset.sum_congr rfl (g := fun j => f j - g j) fun j hj => by
      rw [hg j (Finset.ne_of_mem_erase hj)], hgi]
  omega

/-- Counting a list by the fibers of a map into a finite set that holds its values. -/
theorem length_le_sum_fibers {α β : Type} [DecidableEq β] (key : α → β) (S : Finset β) :
    ∀ L : List α, (∀ x ∈ L, key x ∈ S) →
      L.length ≤ ∑ b ∈ S, (L.filter fun x => key x = b).length
  | [], _ => Nat.zero_le _
  | x :: L, hL => by
      have ih := length_le_sum_fibers key S L fun y hy => hL y (List.mem_cons_of_mem _ hy)
      have h1 : ∀ b, ((x :: L).filter fun y => key y = b).length
          = (L.filter fun y => key y = b).length + if key x = b then 1 else 0 := fun b => by
        by_cases hb : key x = b <;> simp [hb]
      rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_add_distrib,
        Finset.sum_ite_eq S (key x) fun _ => 1, ite_eq_left (hL x List.mem_cons_self),
        List.length_cons]
      omega

/-- Erasing the entry at index `p` of a list removes it from the count. -/
theorem countP_eraseIdx {α : Type} (q : α → Bool) {l : List α} {p : ℕ} {a : α}
    (hp : l[p]? = some a) : (l.eraseIdx p).countP q + (if q a then 1 else 0) = l.countP q := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  conv_rhs => rw [← List.take_append_drop p l]
  rw [List.eraseIdx_eq_take_drop_succ, List.drop_eq_getElem_cons hlt]
  simp only [List.countP_append, List.countP_cons]
  omega

variable [DecidableEq H]

/-- The timer events of a view after one more event. -/
theorem countP_update (views : H → List (Event H R Msg)) (h' : H) (ev : Event H R Msg)
    (h : H) : (Function.update views h' (views h' ++ [ev]) h).countP isTimerEvent
      = (views h).countP isTimerEvent + if h = h' ∧ isTimerEvent ev = true then 1 else 0 := by
  by_cases hh : h = h'
  · subst hh
    simp [List.countP_append]
  · simp [hh]

/-- The messages of a run are sent at the true times of its steps. -/
theorem sent_time (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ) :
    ∀ s ∈ (σ.states w la n).sent, ∃ m < n, s.time = σ.eventTime w la m := by
  induction n with
  | zero => exact fun s hs => absurd hs List.not_mem_nil
  | succ n ih =>
      intro s hs
      obtain ⟨h, obs, -, hsent, -⟩ := states_succ_cases σ w la n
      rw [hsent, List.mem_append] at hs
      rcases hs with hs | hs
      · obtain ⟨m, hm, hmt⟩ := ih s hs
        exact ⟨m, by omega, hmt⟩
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs
        exact ⟨n, Nat.lt_succ_self n, rfl⟩

/-- What remains to happen by a true time (`remaining`): blocks to hand over out of `Bh` and to
request out of `Ba`, messages to send out of `S` and to deliver, and timer events out of `C`. -/
def remaining [Fintype H] (Bh S : ℕ) (Ba : Fin R → ℕ) (C : H → ℕ) (st : CodedState H R Msg) :
    ℕ :=
  (Bh - st.handedNext) + ∑ r, (Ba r - st.askedNext r) + (S - st.sent.length)
    + st.inFlight.length + ∑ h, (C h - (st.views h).countP isTimerEvent)

/-- **Each step by `T` lowers what remains** (`remaining_step`): when `Bh` blocks are handed over
and `Ba r` blocks requested after `T`, at most `S` messages are sent, and a timer that fires by
`T` finds fewer than `C` timer events at its host, a step by `T` lowers `remaining` by one. -/
theorem remaining_step [Fintype H] (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    {T : Time} {Bh S : ℕ} {Ba : Fin R → ℕ} {C : H → ℕ} (hBh : T < w.source.handed Bh)
    (hBa : ∀ r, T < (w.speaker r).asked (Ba r)) (n : ℕ) (hn : σ.eventTime w la n ≤ T)
    (hS : (σ.states w la (n + 1)).sent.length ≤ S)
    (hC : ∀ (q : ℕ) (u : Timer H), (σ.states w la n).timers[q]? = some u → u.time ≤ T →
      ((σ.states w la n).views u.host).countP isTimerEvent < C u.host) :
    remaining Bh S Ba C (σ.states w la (n + 1)) + 1 ≤ remaining Bh S Ba C (σ.states w la n) := by
  have hsame : ∀ (views : H → List (Event H R (Msg × CodedSend))) h' ev,
      isTimerEvent ev = false → ∑ h, (C h - (Function.update views h' (views h' ++ [ev]) h).countP
        isTimerEvent) = ∑ h, (C h - (views h).countP isTimerEvent) :=
    fun views h' ev hev => Finset.sum_congr rfl fun h _ => by rw [countP_update]; simp [hev]
  obtain ⟨h, obs, hcase⟩ := step_eq_cases σ w la n
  set st := σ.states w la n
  rcases hcase with ⟨ht, hev, -, hs⟩ | ⟨r, ht, hev, -, -, -, hs⟩ | ⟨q, hq, hev, -, hs⟩
    | ⟨q, u, hu, huh, hut, rfl, hs⟩
  · have hb : st.handedNext < Bh := lt_of_not_ge fun hge =>
      absurd (hn.trans_lt hBh) (not_lt.2 (ht ▸ w.source.handed_mono hge))
    obtain ⟨-, h2, h3⟩ := handle_counts σ w la st h (σ.eventTime w la n) obs
    rw [hs] at hS ⊢
    dsimp only [remaining] at hS ⊢
    rw [h2, handle_views_eq, hsame _ _ _ hev]
    omega
  · have hb : st.askedNext r < Ba r := lt_of_not_ge fun hge =>
      absurd (hn.trans_lt (hBa r)) (not_lt.2 (ht ▸ (w.speaker r).asked_mono hge))
    obtain ⟨h1, -, h3⟩ := handle_counts σ w la st h (σ.eventTime w la n) obs
    have hsum := sum_sub_succ Ba st.askedNext
      (Function.update st.askedNext r (st.askedNext r + 1)) r hb (Function.update_self ..)
      fun j hj => Function.update_of_ne hj _ _
    rw [hs] at hS ⊢
    dsimp only [remaining] at hS ⊢
    rw [h1, handle_views_eq, hsame _ _ _ hev]
    omega
  · obtain ⟨h1, h2, h3⟩ := handle_counts σ w la { st with inFlight := st.inFlight.eraseIdx q } h
      (σ.eventTime w la n) obs
    rw [hs] at hS ⊢
    dsimp only [remaining]
    rw [h1, h2, handle_views_eq, hsame _ _ _ hev]
    dsimp only at h3 ⊢
    rw [List.length_eraseIdx_of_lt hq] at h3
    omega
  · subst huh
    obtain ⟨h1, h2, h3⟩ := handle_counts σ w la { st with timers := st.timers.eraseIdx q } u.host
      (σ.eventTime w la n) .timer
    have hsum := sum_sub_succ C (fun h => (st.views h).countP isTimerEvent)
      (fun h => (Function.update st.views u.host (st.views u.host
        ++ [⟨(w.clock u.host).read (σ.eventTime w la n), .timer⟩]) h).countP isTimerEvent) u.host
      (hC q u hu (by rw [hut]; exact hn)) (by simp [isTimerEvent])
      fun j hj => by simp [hj]
    rw [hs] at hS ⊢
    dsimp only [remaining]
    rw [h1, h2, handle_views_eq]
    dsimp only at h3 hsum ⊢
    omega

end Progress

/-! ## Timers of the adaptive algorithm and progress -/

section Timers

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- The timers that one event sets: one snapped to the clock-aligned `tick` grid when it is a
timer event or the timer does not run yet. -/
theorem stepHost_timers_eq {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (e : HostEvent H R K) :
    (stepHost toNat floorInt cfg p h st e).2.timers
      = if (match e.obs with | .timer => true | _ => false) || !st.ticking
        then [nextTimer floorInt p.tick e.reading] else [] := by
  rcases e with ⟨now, obs⟩
  unfold stepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have h0 := (stepHost_init_keeps st now).2.2.1
  cases obs with
  | handed frames rep =>
      rw [(stepHanded_keeps cfg p h st0 now frames rep).2.2, h0]
  | asked r outs rep =>
      change (if (false || !st0.ticking) = true then _ else _) = _
      rw [h0]
  | received origin contents brought stamp =>
      rw [(stepReceived_keeps toNat cfg p h st0 now origin contents brought stamp).2.2, h0]
  | timer => rfl

/-- The timer runs after every event. -/
theorem stepHost_ticking {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ) (floorInt : K → ℤ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (st : HostState H R K)
    (e : HostEvent H R K) : (stepHost toNat floorInt cfg p h st e).1.ticking = true := rfl

/-- **The adaptive algorithm's timers** (`adaptiveCodedSolution_timers`): an event sets no timer,
or one snapped to `nextTimer Int.floor p.tick e.reading` when it is a timer event or the host's
first event. -/
theorem adaptiveCodedSolution_timers (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (view : List (Event H R (Msg H R ℝ × CodedSend))) (e : Event H R (Msg H R ℝ × CodedSend)) :
    (adaptiveCodedSolution cfg p h (view ++ [e])).timers = []
      ∨ ((adaptiveCodedSolution cfg p h (view ++ [e])).timers
            = [nextTimer Int.floor p.tick e.reading]
        ∧ (isTimerEvent e = true ∨ view = [])) := by
  rw [adaptiveCodedSolution_append]
  simp only [HostAction.toCodedAction, stepHost_timers_eq]
  rcases List.eq_nil_or_concat view with rfl | ⟨v, e', rfl⟩
  · exact Or.inr ⟨by simp [runHost, runHostStep, HostState.init, toHostEvent], Or.inr rfl⟩
  · rw [List.concat_eq_append, List.map_append, List.map_singleton, runHost_concat,
      stepHost_ticking]
    rcases e with ⟨ρ, obs⟩
    cases obs <;> simp [toHostEvent, toObs, isTimerEvent]

/-- The timers that the adaptive algorithm sets at an event of host `h'` at true time `t`: none,
or one that `h'`'s clock reads at `nextTimer Int.floor p.tick ((w.clock h').read t)`, at a timer
event or `h'`'s first event. -/
theorem adaptiveCodedSolution_newTimers (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (h' : H) (t : Time) (view : List (Event H R (Msg H R ℝ × CodedSend)))
    (obs : Observation H R (Msg H R ℝ × CodedSend)) :
    let ev : Event H R (Msg H R ℝ × CodedSend) := ⟨(w.clock h').read t, obs⟩
    let newT := (adaptiveCodedSolution cfg p h' (view ++ [ev])).timers.filterMap fun c =>
      if (w.clock h').read t < c then ((w.clock h').timeAt c).map fun u => (⟨u, h'⟩ : Timer H)
      else none
    newT = [] ∨ ∃ v, newT = [v] ∧ v.host = h'
      ∧ (w.clock h').read v.time = nextTimer Int.floor p.tick ((w.clock h').read t)
      ∧ (isTimerEvent ev = true ∨ view = []) := by
  intro ev newT
  rcases adaptiveCodedSolution_timers cfg p h' view ev with h0 | ⟨h1, hc⟩
  · exact Or.inl (by simp only [newT, h0, List.filterMap_nil])
  · simp only [newT, h1, List.filterMap_cons, List.filterMap_nil]
    by_cases hlt : (w.clock h').read t < nextTimer Int.floor p.tick ((w.clock h').read t)
    · rcases hu : (w.clock h').timeAt (nextTimer Int.floor p.tick ((w.clock h').read t))
        with _ | u
      · exact Or.inl (by simp [ev, hlt])
      · exact Or.inr ⟨⟨u, h'⟩, by simp [ev, hlt], rfl, Clock.read_timeAt hu, hc⟩
    · exact Or.inl (by simp [ev, hlt])

/-- **Timer spacing at host `h`** (`TimerSpacing`): `h` has at most one pending timer; it is
pending only after `h`'s first event, sits on the integer `tick` grid, and `h`'s clock reads it
strictly after `ρ₀ + k * tick`, where `k` counts the timer events in `h`'s view. -/
def TimerSpacing {Msg : Type} (w : World H R) (h : H) (ρ₀ tick : ℝ) (timers : List (Timer H))
    (views : H → List (Event H R Msg)) : Prop :=
  (∀ v ∈ timers, v.host = h → views h ≠ []
    ∧ (∃ m : ℤ, (w.clock h).read v.time = (m : ℝ) * tick)
    ∧ ρ₀ + ((views h).countP isTimerEvent : ℝ) * tick < (w.clock h).read v.time)
  ∧ timers.countP (fun v => v.host = h) ≤ 1

/-- **One handled event keeps the timer spacing** (`timerSpacing_handle`): the adaptive algorithm
handles at host `h'`, at a true time `t` that `h`'s clock reads after `ρ₀`, an event from a state
`st₁` with the views of `st` and some of its timers; a timer event at `h` fires a pending timer
of `h` at `t` that `st₁` no longer holds. -/
theorem timerSpacing_handle (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (htick : 0 < p.tick)
    (w : World H R) (la : ℕ+) {h h' : H} {ρ₀ : ℝ} {st st₁ : CodedState H R (Msg H R ℝ)}
    {t : Time} {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hinv : TimerSpacing w h ρ₀ p.tick st.timers st.views) (hv : st₁.views = st.views)
    (hsub : st₁.timers.Sublist st.timers) (hρ : ρ₀ ≤ (w.clock h).read t)
    (hfire : isTimerEvent (⟨(w.clock h').read t, obs⟩ : Event H R (Msg H R ℝ × CodedSend))
        = true → h' = h → ∃ u ∈ st.timers, u.host = h ∧ u.time = t
      ∧ st₁.timers.countP (fun v => v.host = h) + 1 = st.timers.countP (fun v => v.host = h)) :
    TimerSpacing w h ρ₀ p.tick (st₁.handle (adaptiveCodedSolution cfg p) w la h' t obs).timers
      (st₁.handle (adaptiveCodedSolution cfg p) w la h' t obs).views := by
  obtain ⟨ha, hb⟩ := hinv
  rw [handle_timers_eq, handle_views_eq, hv]
  have hnew := adaptiveCodedSolution_newTimers cfg p w h' t (st.views h') obs
  set ev : Event H R (Msg H R ℝ × CodedSend) := ⟨(w.clock h').read t, obs⟩
  have hte := countP_update st.views h' ev h
  have hne : st.views h ≠ [] → Function.update st.views h' (st.views h' ++ [ev]) h ≠ [] :=
    fun hne => by by_cases hh : h = h' <;> simp [hh, hne]
  have hold : ∀ v ∈ st₁.timers, v.host = h → ¬ (h = h' ∧ isTimerEvent ev = true) := by
    rintro v hv' hvh ⟨rfl, hT⟩
    obtain ⟨u, -, -, -, hc⟩ := hfire hT rfl
    have := (List.countP_pos_iff (p := fun v : Timer H => decide (v.host = h))).2
      ⟨v, hv', by simpa using hvh⟩
    omega
  have hkeep : ∀ v ∈ st₁.timers, v.host = h →
      Function.update st.views h' (st.views h' ++ [ev]) h ≠ []
        ∧ (∃ m : ℤ, (w.clock h).read v.time = (m : ℝ) * p.tick)
        ∧ ρ₀ + ((Function.update st.views h' (st.views h' ++ [ev]) h).countP isTimerEvent : ℝ)
            * p.tick < (w.clock h).read v.time := fun v hv' hvh => by
    obtain ⟨hne', hgrid, hlt⟩ := ha v (hsub.subset hv') hvh
    rw [hte, ite_eq_right (hold v hv' hvh), Nat.add_zero]
    exact ⟨hne hne', hgrid, hlt⟩
  rcases hnew with h0 | ⟨v₀, h1, hvh, hvr, hc⟩
  · rw [h0, List.append_nil]
    exact ⟨fun v hv' hvh => hkeep v hv' hvh, (hsub.countP_le).trans hb⟩
  rw [h1]
  by_cases hh : h' = h
  · subst hh
    have hfire' : isTimerEvent ev = true →
        (st.views h' ≠ [] ∧ (∃ m : ℤ, (w.clock h').read t = (m : ℝ) * p.tick)
          ∧ ρ₀ + ((st.views h').countP isTimerEvent : ℝ) * p.tick < (w.clock h').read t)
          ∧ st₁.timers.countP (fun v => v.host = h') = 0 := fun hT => by
      obtain ⟨u, hu, huh, hut, hc'⟩ := hfire hT rfl
      exact ⟨hut ▸ ha u hu huh, by omega⟩
    have hfirst : isTimerEvent ev = false → (st.views h').countP isTimerEvent = 0
        ∧ st₁.timers.countP (fun v => v.host = h') = 0 := fun hF => by
      have hnil := hc.resolve_left (by rw [hF]; exact Bool.false_ne_true)
      refine ⟨by rw [hnil]; rfl, Nat.eq_zero_of_le_zero ((hsub.countP_le).trans ?_)⟩
      exact (List.countP_eq_zero.2 fun v hv' hvh => (ha v hv' (by simpa using hvh)).1 hnil).le
    refine ⟨fun v hv' hvh' => ?_, ?_⟩
    · rcases List.mem_append.1 hv' with hv' | hv'
      · exact hkeep v hv' hvh'
      · rw [List.mem_singleton.1 hv', hte, hvr]
        refine ⟨by simp, ⟨Int.floor ((w.clock h').read t / p.tick) + 1, rfl⟩, ?_⟩
        cases hT : isTimerEvent ev
        · rw [(hfirst hT).1, ite_eq_right fun hc => Bool.false_ne_true hc.2]
          have hgt := nextTimer_gt (now := (w.clock h').read t) htick
          push_cast
          linarith only [hρ, hgt]
        · rw [ite_eq_left ⟨rfl, rfl⟩]
          obtain ⟨⟨-, ⟨m, hm⟩, hlt⟩, -⟩ := hfire' hT
          rw [hm, nextTimer_grid htick m]
          push_cast
          linarith only [hlt, hm]
    · rw [List.countP_append, List.countP_singleton]
      have h0 : st₁.timers.countP (fun v => v.host = h') = 0 := by
        cases hT : isTimerEvent ev
        · exact (hfirst hT).2
        · exact (hfire' hT).2
      rw [h0]
      split <;> omega
  · refine ⟨fun v hv' hvh' => ?_, ?_⟩
    · rcases List.mem_append.1 hv' with hv' | hv'
      · exact hkeep v hv' hvh'
      · exact absurd (hvh ▸ (List.mem_singleton.1 hv' ▸ hvh')) hh
    · rw [List.countP_append, List.countP_singleton]
      simp only [hvh, hh, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact (hsub.countP_le).trans hb

/-- **The adaptive algorithm's timers stay spaced along the run** (`timerSpacing_run`), from the
reading of `h`'s clock at the run's first event. -/
theorem timerSpacing_run (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (htick : 0 < p.tick)
    (w : World H R) (la : ℕ+) (h : H) (n : ℕ) :
    TimerSpacing w h ((w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la 0)) p.tick
      ((adaptiveCodedSolution cfg p).states w la n).timers
      ((adaptiveCodedSolution cfg p).states w la n).views := by
  induction n with
  | zero => exact ⟨fun v hv => absurd hv List.not_mem_nil, Nat.zero_le _⟩
  | succ n ih =>
      have hρ := (w.clock h).strictMono.monotone
        (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (Nat.zero_le n))
      obtain ⟨h', obs, hcase⟩ := step_eq_cases (adaptiveCodedSolution cfg p) w la n
      rcases hcase with ⟨-, hev, -, hs⟩ | ⟨r, -, hev, -, -, -, hs⟩ | ⟨q, -, hev, -, hs⟩
        | ⟨q, u, hu, huh, hut, rfl, hs⟩ <;> rw [hs]
      iterate 3 exact (timerSpacing_handle cfg p htick w la ih rfl (List.Sublist.refl _) hρ
        fun hT => absurd (hev.symm.trans hT) Bool.false_ne_true)
      · refine timerSpacing_handle cfg p htick w la ih rfl (List.eraseIdx_sublist _ _) hρ
          fun _ hh => ⟨u, List.mem_of_getElem? hu, huh.trans hh, hut, ?_⟩
        have := countP_eraseIdx (fun v : Timer H => decide (v.host = h)) hu
        rwa [ite_eq_left (by simpa using huh.trans hh)] at this

/-- **The adaptive solution does not stall** (`adaptiveCodedSolution_nonZeno`): when its timer
period is positive, its run stays within the network's budget, and the capture device hands over
blocks and every speaker requests blocks without end, the run passes every true time `T`. -/
theorem adaptiveCodedSolution_nonZeno [Fintype H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (w : World H R) (la : ℕ+)
    (hbud : (adaptiveCodedSolution cfg p).WithinBudget w la cfg.messages cfg.frames)
    (hhand : ∀ T : Time, ∃ b, T < w.source.handed b)
    (hask : ∀ r (T : Time), ∃ b, T < (w.speaker r).asked b) (T : Time) :
    ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n := by
  by_contra hall
  simp only [not_exists, not_lt] at hall
  obtain ⟨Bh, hBh⟩ := hhand T
  choose Ba hBa using fun r => hask r T
  have ht₀ : ∀ k, (adaptiveCodedSolution cfg p).eventTime w la 0
      ≤ (adaptiveCodedSolution cfg p).eventTime w la k :=
    fun k => CodedSolution.eventTime_mono _ w la (Nat.zero_le k)
  obtain ⟨S, hS⟩ : ∃ S, ∀ m, ((adaptiveCodedSolution cfg p).states w la m).sent.length ≤ S := by
    refine ⟨∑ _b ∈ Finset.univ ×ˢ Finset.univ ×ˢ Finset.range
      (⌊T - (adaptiveCodedSolution cfg p).eventTime w la 0⌋₊ + 1), cfg.messages,
        fun m => (length_le_sum_fibers (fun s : Sent H => (s.origin, s.destination,
          ⌊s.time - (adaptiveCodedSolution cfg p).eventTime w la 0⌋₊)) _ _
            fun s hs => ?_).trans (Finset.sum_le_sum fun b _ => ?_)⟩
    · obtain ⟨k, -, hk⟩ := sent_time _ w la m s hs
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor (by rw [hk]; linarith only [hall k]))
    · obtain ⟨i, j, k⟩ := b
      refine le_trans ?_ (hbud m i j ((adaptiveCodedSolution cfg p).eventTime w la 0 + k)).1
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      refine List.countP_mono_left fun s hs hsk => ?_
      obtain ⟨m', -, hm'⟩ := sent_time _ w la m s hs
      simp only [decide_eq_true_eq, Prod.mk.injEq] at hsk ⊢
      obtain ⟨rfl, rfl, hk⟩ := hsk
      have h0 : 0 ≤ s.time - (adaptiveCodedSolution cfg p).eventTime w la 0 := by
        rw [hm']; linarith only [ht₀ m']
      have h1 := Nat.floor_le h0
      have h2 := Nat.lt_floor_add_one (s.time - (adaptiveCodedSolution cfg p).eventTime w la 0)
      rw [hk] at h1 h2
      exact ⟨rfl, rfl, by linarith only [h1], by linarith only [h2]⟩
  obtain ⟨C, hC⟩ : ∃ C : H → ℕ, ∀ m (q : ℕ) (u : Timer H),
      ((adaptiveCodedSolution cfg p).states w la m).timers[q]? = some u → u.time ≤ T →
        (((adaptiveCodedSolution cfg p).states w la m).views u.host).countP isTimerEvent
          < C u.host := by
    refine ⟨fun h => ⌊((w.clock h).read T - (w.clock h).read
      ((adaptiveCodedSolution cfg p).eventTime w la 0)) / p.tick⌋₊ + 1, fun m q u hu hut => ?_⟩
    have h1 :=
      ((timerSpacing_run cfg p htick w la u.host m).1 u (List.mem_of_getElem? hu) rfl).2.2
    have h2 := (w.clock u.host).strictMono.monotone hut
    refine Nat.lt_succ_of_le (Nat.le_floor ?_)
    rw [le_div_iff₀ htick]
    linarith only [h1, h2]
  have hdec : ∀ m, remaining Bh S Ba C ((adaptiveCodedSolution cfg p).states w la m) + m
      ≤ remaining Bh S Ba C ((adaptiveCodedSolution cfg p).states w la 0) := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
        have := remaining_step (adaptiveCodedSolution cfg p) w la hBh hBa m (hall m) (hS (m + 1))
          (hC m)
        omega
  have := hdec (remaining Bh S Ba C ((adaptiveCodedSolution cfg p).states w la 0) + 1)
  omega

/-- **The adaptive solution for the model `m` does not stall**
(`adaptiveCodedSolutionOfTold_nonZeno`): for a positive `adaptTime`, in a world built from a draw
of member `f` with continuous wander and log-rates in range, whose capture device hands over
blocks and whose speakers request blocks without end, the run passes every true time `T`. -/
theorem adaptiveCodedSolutionOfTold_nonZeno [Fintype H] (m : Told H R) (f : Member m)
    {d : Draw H R} {w : World H R} (hdev : Devices m f d w)
    (hwander : ∀ h k, Continuous (d.wander h k)) (hlogRate : ∀ h, d.logRate h ≤ f.rateSpread)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hT : 0 < adaptTime) (la : ℕ+)
    (hhand : ∀ T : Time, ∃ b, T < w.source.handed b)
    (hask : ∀ r (T : Time), ∃ b, T < (w.speaker r).asked b) (T : Time) :
    ∃ n, T < (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).eventTime w la n :=
  adaptiveCodedSolution_nonZeno _ _
    (deriveProtocolParams_tick_pos Nat.floor Real.sqrt _ lookahead _ u adaptTime (Real.exp_pos _)
      hT)
    w la (adaptiveCodedSolutionOfTold_withinBudget_of_devices m f hdev hwander hlogRate lookahead
      c u adaptTime la) hhand hask T

/-- **Only the sender sends source data** (`adaptiveCodedSolutionOfTold_carriesFramesOn_def`): the
adaptive solution for the model `m` carries source frames only on links of the sender, the
condition `CarriesFramesOn` of the compared class `CodedCompared`. -/
theorem adaptiveCodedSolutionOfTold_carriesFramesOn_def (m : Told H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) :
    (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).CarriesFramesOn
      fun h dst => h = m.sender ∨ dst = m.sender :=
  adaptiveCodedSolution_carriesFramesOn (ToldConfig.ofTold m)
    (paramsOfTold m lookahead c u adaptTime)

end Timers

end Unisono.Solutions.Adaptive
