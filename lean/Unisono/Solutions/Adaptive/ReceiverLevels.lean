/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.SenderLevels

/-!
# The levels of every host are those of a round of the sender

In every run of the adaptive algorithm, in every world:

* `info_handled`: the sync information of a message that a host handles carries the round and
  the levels that the sender held at an earlier step (`handlerCands_info`: only the sender sends
  sync information, and it is that of its state before or after the event).
* `host_round`: the round and the levels of every host are those that the sender held at an
  earlier step.
* `host_epochId_mono`, `host_epochId_le_sender`: the round of a host does not go back and is
  never ahead of the sender's.
* `roundLevels`, `host_levels_eq_roundLevels`: the levels of a host are the levels of the
  sender's round with the number that the host holds.

What this file does not show: when a host learns of a round, and what its playback costs.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport

/-! ## One event -/

section OneEvent

variable {H : Type} {R : ℕ}

/-- The sync information that a message carries. -/
def Msg.info? : Msg H R ℝ → Option (SyncInfo R ℝ)
  | .sync info => some info
  | .audio _ _ _ _ _ info => some info
  | _ => none

/-- Sync information carries the round and the levels of a state. -/
def InfoOf (info : SyncInfo R ℝ) (s : HostState H R ℝ) : Prop :=
  info.epochId = s.epochId ∧ info.levels = (List.finRange R).map fun r => (r, s.levels r)

theorem InfoOf.congr {info : SyncInfo R ℝ} {s s' : HostState H R ℝ} (h : InfoOf info s)
    (he : s.epochId = s'.epochId) (hl : s.levels = s'.levels) : InfoOf info s' :=
  ⟨h.1.trans he, by rw [h.2, hl]⟩

/-- Updating a function at the indices of a list with the values of `L` gives `L` there. -/
theorem foldl_update_map (L : Fin R → ℝ) : ∀ (l : List (Fin R)) (base : Fin R → ℝ) (r : Fin R),
    (l.map fun r => (r, L r)).foldl (fun f x => Function.update f x.1 x.2) base r
      = if r ∈ l then L r else base r
  | [], base, r => by simp
  | a :: l, base, r => by
    rw [List.map_cons, List.foldl_cons, foldl_update_map L l]
    by_cases hl : r ∈ l
    · simp [hl]
    · by_cases ha : r = a
      · subst ha
        simp [hl]
      · simp [hl, ha]

/-- The levels of sync information that carries those of a state, taken up, are those levels. -/
theorem InfoOf.foldl_levels {info : SyncInfo R ℝ} {s : HostState H R ℝ} (h : InfoOf info s)
    (base : Fin R → ℝ) :
    info.levels.foldl (fun f x => Function.update f x.1 x.2) base = s.levels := by
  funext r
  rw [h.2, foldl_update_map s.levels, ite_eq_left (List.mem_finRange r)]

/-- **The round and the levels after sync information is applied**: both stay, or the
information is of a later round and both become its own. -/
theorem applySync_round (st : HostState H R ℝ) (info : SyncInfo R ℝ) :
    ((applySync st info).epochId = st.epochId ∧ (applySync st info).levels = st.levels)
      ∨ (st.epochId < info.epochId ∧ (applySync st info).epochId = info.epochId
        ∧ (applySync st info).levels
          = info.levels.foldl (fun f x => Function.update f x.1 x.2) st.levels) := by
  unfold applySync
  dsimp only
  split_ifs
  all_goals first
    | exact Or.inr ⟨by assumption, rfl, rfl⟩
    | exact Or.inl ⟨rfl, rfl⟩

variable [DecidableEq H]

theorem syncFor_infoOf (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {s s' : HostState H R ℝ}
    (he : s.epochId = s'.epochId) (hl : s.levels = s'.levels) (d : H) :
    InfoOf (syncFor cfg p s d) s' :=
  InfoOf.congr ⟨rfl, rfl⟩ he hl

/-- The round and the levels after an event are those of the outcome of its handler. -/
theorem stepHost_round_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.epochId
        = (handlerOutcome cfg p h st e).state.epochId
      ∧ (stepHost Nat.floor Int.floor cfg p h st e).1.levels
        = (handlerOutcome cfg p h st e).state.levels := by
  rcases e with ⟨now, obs⟩
  cases obs <;> exact ⟨rfl, rfl⟩

/-- An audio arrival keeps the round and the levels. -/
theorem receiveAudio_round (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (seq first : ℕ) (capRead tgtLat : ℝ) (brought : List ℕ) :
    (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1.epochId
        = st.epochId
      ∧ (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1.levels
        = st.levels := by
  unfold receiveAudio
  exact ⟨rfl, rfl⟩

/-- **The round and the levels of a host other than the sender at one event**: both stay, or
the event is the arrival of a message with sync information of a later round, and both become
those of the information. -/
theorem stepHost_round_of_ne (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {h : H}
    (hh : h ≠ cfg.sender) (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    ((stepHost Nat.floor Int.floor cfg p h st e).1.epochId = st.epochId
        ∧ (stepHost Nat.floor Int.floor cfg p h st e).1.levels = st.levels)
      ∨ ∃ origin contents brought stamp info,
        e.obs = .received origin contents brought stamp ∧ contents.info? = some info
          ∧ st.epochId < info.epochId
          ∧ (stepHost Nat.floor Int.floor cfg p h st e).1.epochId = info.epochId
          ∧ (stepHost Nat.floor Int.floor cfg p h st e).1.levels
            = info.levels.foldl (fun f x => Function.update f x.1 x.2) st.levels := by
  rw [(stepHost_round_eq cfg p h st e).1, (stepHost_round_eq cfg p h st e).2]
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome
  dsimp only
  set st0 := (if st.ticking then st else { st with epochStart := now }) with hst0
  have h0 : st0.epochId = st.epochId ∧ st0.levels = st.levels := by
    rw [hst0]
    split_ifs <;> exact ⟨rfl, rfl⟩
  rw [← h0.1, ← h0.2]
  cases obs with
  | handed frames rep => exact Or.inl ⟨rfl, rfl⟩
  | asked r outs rep => exact Or.inl ⟨rfl, rfl⟩
  | timer =>
    unfold stepTimer
    dsimp only
    rw [ite_eq_right hh]
    exact Or.inl ⟨rfl, rfl⟩
  | received origin contents brought stamp =>
    unfold stepReceived
    cases contents with
    | ping t1 => dsimp only; split_ifs <;> exact Or.inl ⟨rfl, rfl⟩
    | pong t1 t2 t3 =>
      dsimp only
      exact Or.inl ⟨(receivePong_round cfg p h origin _ now _).1,
        (receivePong_round cfg p h origin _ now _).2.1⟩
    | edgeReport peer e' => dsimp only; split_ifs <;> exact Or.inl ⟨rfl, rfl⟩
    | sync info =>
      dsimp only
      rw [ite_eq_right hh]
      rcases applySync_round { st0 with held := addHeld p.cacheCap st0.held brought } info
        with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨origin, .sync info, brought, stamp, info, rfl, rfl, h1⟩
    | audio seq first capRead tgtLat fresh info =>
      dsimp only
      rw [ite_eq_right hh]
      dsimp only
      rw [(receiveAudio_round cfg p h _ now seq first capRead tgtLat brought).1,
        (receiveAudio_round cfg p h _ now seq first capRead tgtLat brought).2]
      rcases applySync_round { st0 with held := addHeld p.cacheCap st0.held brought } info
        with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨origin, .audio seq first capRead tgtLat fresh info, brought, stamp, info,
          rfl, rfl, h1⟩
    | feedback fbEpoch missing stats =>
      dsimp only
      rw [ite_eq_right hh]
      exact Or.inl ⟨rfl, rfl⟩

/-! ### Sync information among the sends -/

/-- The symbols of a handover carry the sync information of the state. -/
theorem handedSymbols_info (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (st : HostState H R ℝ)
    (now : ℝ) (frames : List (ℕ × ℝ)) (reported : ℝ) (dst : H) {y : H × Msg H R ℝ × ℕ × ℕ}
    (hy : y ∈ handedSymbols cfg p st now frames reported dst) :
    y.2.1.info? = some (syncFor cfg p st dst) := by
  unfold handedSymbols at hy
  dsimp only at hy
  split_ifs at hy
  · exact absurd hy List.not_mem_nil
  · rcases List.mem_cons.1 hy with rfl | hy
    · rfl
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      rfl
  · rw [List.mem_singleton.1 hy]
    rfl

/-- The retransmissions of a list of blocks carry the sync information of the state. -/
theorem foldl_retransmissionStep_info (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      (∀ y ∈ acc.1, y.2.1.info? = some (syncFor cfg p st origin)) →
      ∀ y ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).1,
        y.2.1.info? = some (syncFor cfg p st origin)
  | [], _, h => h
  | s :: q, acc, h => by
    refine foldl_retransmissionStep_info cfg p st origin now q
      (retransmissionStep cfg p st origin now acc s) ?_
    unfold retransmissionStep
    split_ifs
    · split
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact h y hy
        · rw [List.mem_singleton.1 hy]
          rfl
      · exact h
    · exact h

/-- **The audio symbols of an event carry the round and the levels of the state before it.** -/
theorem handlerOutcome_audio_info (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) {a : H × Msg H R ℝ × ℕ × ℕ}
    (ha : a ∈ (handlerOutcome cfg p h st e).audio) {info : SyncInfo R ℝ}
    (hi : a.2.1.info? = some info) : InfoOf info st := by
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome at ha
  dsimp only at ha
  have h0 : (if st.ticking then st else { st with epochStart := now }).epochId = st.epochId
      ∧ (if st.ticking then st else { st with epochStart := now }).levels = st.levels := by
    split_ifs <;> exact ⟨rfl, rfl⟩
  generalize (if st.ticking then st else { st with epochStart := now }) = st0 at ha h0
  cases obs with
  | handed frames rep =>
    rw [stepHanded_audio] at ha
    obtain ⟨d, -, hy⟩ := List.mem_flatMap.1 ha
    rw [handedSymbols_info cfg p st0 now frames rep d hy] at hi
    rw [← Option.some.inj hi]
    exact syncFor_infoOf cfg p h0.1 h0.2 d
  | asked r outs rep => exact absurd ha List.not_mem_nil
  | timer =>
    unfold stepTimer at ha
    dsimp only at ha
    split_ifs at ha <;> exact absurd ha List.not_mem_nil
  | received origin contents brought stamp =>
    unfold stepReceived at ha
    cases contents with
    | ping _ => exact absurd ha List.not_mem_nil
    | pong _ _ _ => exact absurd ha List.not_mem_nil
    | edgeReport _ _ => dsimp only at ha; split_ifs at ha <;> exact absurd ha List.not_mem_nil
    | sync _ => exact absurd ha List.not_mem_nil
    | audio _ _ _ _ _ _ => dsimp only at ha; split_ifs at ha <;> exact absurd ha List.not_mem_nil
    | feedback ep miss stats =>
      dsimp only at ha
      split_ifs at ha
      · rw [receiveFeedback_audio] at ha
        split_ifs at ha
        · rw [foldl_retransmissionStep_info cfg p _ origin now _ _
            (fun y hy => absurd hy List.not_mem_nil) a ha] at hi
          rw [← Option.some.inj hi]
          exact syncFor_infoOf cfg p (Eq.trans rfl h0.1) (Eq.trans rfl h0.2) origin
        · exact absurd ha List.not_mem_nil
      · exact absurd ha List.not_mem_nil

/-- A sync message among the control messages of a pong comes from the sender and carries the
round and the levels of the state. -/
theorem receivePong_ctrl_info (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h origin : H)
    (st : HostState H R ℝ) (now : ℝ) (x) {c : H × Msg H R ℝ}
    (hc : c ∈ (receivePong cfg p h origin st now x).2) :
    h = cfg.sender ∧ ∃ s : HostState H R ℝ, s.epochId = st.epochId ∧ s.levels = st.levels
      ∧ c.2 = Msg.sync (syncFor cfg p s origin) := by
  by_cases hh : h = cfg.sender
  · refine ⟨hh, ?_⟩
    simp only [receivePong, hh, ↓reduceIte] at hc
    split at hc
    · dsimp only at hc
      split_ifs at hc
      · rw [List.mem_singleton] at hc
        refine ⟨_, ?_, ?_, by rw [hc]⟩ <;> rfl
      · exact absurd hc List.not_mem_nil
    · exact absurd hc List.not_mem_nil
  · simp only [receivePong, hh, ↓reduceIte] at hc
    exact absurd hc List.not_mem_nil

/-- **Sync information among the control messages of an event** comes from the sender and
carries the round and the levels of its state before or after the event. -/
theorem handlerOutcome_ctrl_info (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) {c : H × Msg H R ℝ}
    (hc : c ∈ (handlerOutcome cfg p h st e).ctrl) {info : SyncInfo R ℝ}
    (hi : c.2.info? = some info) :
    h = cfg.sender ∧ (InfoOf info st ∨ InfoOf info (handlerOutcome cfg p h st e).state) := by
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome at hc ⊢
  dsimp only at hc ⊢
  have h0 : (if st.ticking then st else { st with epochStart := now }).epochId = st.epochId
      ∧ (if st.ticking then st else { st with epochStart := now }).levels = st.levels := by
    split_ifs <;> exact ⟨rfl, rfl⟩
  generalize (if st.ticking then st else { st with epochStart := now }) = st0 at hc h0 ⊢
  cases obs with
  | handed frames rep => exact absurd hc List.not_mem_nil
  | asked r outs rep => exact absurd hc List.not_mem_nil
  | timer =>
    unfold stepTimer at hc ⊢
    dsimp only at hc ⊢
    by_cases hh : h = cfg.sender
    · refine ⟨hh, Or.inr ?_⟩
      simp only [hh, ↓reduceIte, List.mem_append, List.mem_map] at hc ⊢
      rcases hc with (⟨_, -, rfl⟩ | ⟨d, -, rfl⟩) | h4
      · cases hi
      · rw [← Option.some.inj hi]
        exact ⟨rfl, rfl⟩
      · rw [List.mem_filterMap] at h4
        obtain ⟨_, -, hd⟩ := h4
        simp only [Option.map_eq_some_iff] at hd
        obtain ⟨_, -, rfl⟩ := hd
        cases hi
    · simp only [hh, ↓reduceIte, List.mem_append, List.mem_map] at hc
      rcases hc with ((⟨_, -, rfl⟩ | h2) | h3) | h4
      · cases hi
      · split_ifs at h2
        · rw [List.mem_filterMap] at h2
          obtain ⟨_, -, hd⟩ := h2
          split_ifs at hd
          simp only [Option.map_eq_some_iff] at hd
          obtain ⟨_, -, rfl⟩ := hd
          cases hi
        · simp at h2
      · split_ifs at h3
        · simp at h3
        · simp only [List.mem_singleton] at h3
          subst h3
          cases hi
      · rw [List.mem_filterMap] at h4
        obtain ⟨_, -, hd⟩ := h4
        simp only [Option.map_eq_some_iff] at hd
        obtain ⟨_, -, rfl⟩ := hd
        cases hi
  | received origin contents brought stamp =>
    unfold stepReceived at hc
    cases contents with
    | ping _ => exact absurd hc List.not_mem_nil
    | pong _ _ _ =>
      dsimp only at hc
      obtain ⟨hs, s, he, hl, hcs⟩ := receivePong_ctrl_info cfg p h origin _ now _ hc
      rw [hcs] at hi
      refine ⟨hs, Or.inl ?_⟩
      rw [← Option.some.inj hi]
      exact syncFor_infoOf cfg p (he.trans h0.1) (hl.trans h0.2) origin
    | edgeReport _ _ | feedback _ _ _ =>
      dsimp only at hc
      split_ifs at hc <;> simp at hc
    | sync _ => simp at hc
    | audio _ _ _ _ _ _ =>
      by_cases hh : h = cfg.sender
      · simp [hh] at hc
      · simp only [hh, ↓reduceIte] at hc
        exact (fun stA (hc' : c ∈ (receiveAudio Nat.floor cfg p h stA now _ _ _ _ brought).2) => by
          unfold receiveAudio at hc'; simp at hc') _ hc

/-- **Sync information that a host sends** (`handlerCands_info`): the host is the sender, and
the information carries the round and the levels of its state before or after the event. -/
theorem handlerCands_info (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) {c : H × Msg H R ℝ × Option (ℕ × ℕ)}
    (hc : c ∈ handlerCands cfg h (handlerOutcome cfg p h st e)) {info : SyncInfo R ℝ}
    (hi : c.2.1.info? = some info) :
    h = cfg.sender ∧ (InfoOf info st ∨ InfoOf info (handlerOutcome cfg p h st e).state) := by
  unfold handlerCands at hc
  rcases List.mem_append.1 hc with hmem | hmem
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hmem
    split_ifs at ha with hs
    · exact ⟨hs, Or.inl (handlerOutcome_audio_info cfg p h st e ha hi)⟩
    · exact absurd ha List.not_mem_nil
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hmem
    exact handlerOutcome_ctrl_info cfg p h st e hc' hi

end OneEvent

/-! ## The run -/

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

omit [DecidableEq H] in
theorem toObs_eq_received {obs : Observation H R (Msg H R ℝ × CodedSend)} {origin : H}
    {contents : Msg H R ℝ} {brought : List ℕ} {stamp : ℝ}
    (h : toObs obs = .received origin contents brought stamp) :
    ∃ cs fr, obs = .received origin (contents, cs) fr stamp := by
  cases obs with
  | received o c b s =>
    simp only [toObs, Obs.received.injEq] at h
    obtain ⟨rfl, hc, -, rfl⟩ := h
    exact ⟨c.2, b, by rw [← hc]⟩
  | _ => cases h

/-- **The sync information of a message that a host handles carries the round and the levels
that the sender held at an earlier step** (`info_handled`). -/
theorem info_handled {n : ℕ} {h origin : H} {c : Msg H R ℝ × CodedSend} {fr : Finset ℕ}
    {stamp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h (.received origin c fr stamp))
    {info : SyncInfo R ℝ} (hi : c.1.info? = some info) :
    ∃ n' ≤ n, InfoOf info (hostAt cfg p w la n' cfg.sender) := by
  obtain ⟨msg, hmsg, hc⟩ := inFlight_of_handlesAt hat
  obtain ⟨n', hn', h', s, hs, hsc⟩ :=
    sent_of_inFlight (adaptiveCodedSolution cfg p) w la n msg hmsg
  obtain ⟨obs', hat'⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem hs)
  rw [sendsAt_adaptive cfg p w la hat', List.mem_map] at hs
  obtain ⟨x, hx, rfl⟩ := hs
  have hx1 : x.2.1.info? = some info := by
    have hxc : x.2.1 = c.1 := by
      rw [hc] at hsc
      exact hsc
    rw [hxc]
    exact hi
  obtain ⟨hsnd, hinfo⟩ :=
    handlerCands_info cfg p h' _ _ (mem_handlerCands_of_mem_sends hx) hx1
  subst hsnd
  rcases hinfo with h1 | h1
  · exact ⟨n', hn'.le, h1⟩
  · refine ⟨n' + 1, hn', ?_⟩
    rw [hostAt_succ cfg p w la hat']
    exact h1.congr (stepHost_round_eq cfg p _ _ _).1.symm (stepHost_round_eq cfg p _ _ _).2.symm

/-- **The round and the levels of every host are those that the sender held at an earlier
step** (`host_round`). -/
theorem host_round (n : ℕ) (h : H) :
    ∃ n' ≤ n, (hostAt cfg p w la n h).epochId = (hostAt cfg p w la n' cfg.sender).epochId
      ∧ (hostAt cfg p w la n h).levels = (hostAt cfg p w la n' cfg.sender).levels := by
  by_cases hs : h = cfg.sender
  · subst hs
    exact ⟨n, le_rfl, rfl, rfl⟩
  · induction n with
    | zero => exact ⟨0, le_rfl, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨k, hk, hke, hkl⟩ := ih
      obtain ⟨h', obs, hat, hother⟩ := hostAt_step cfg p w la n
      by_cases hh : h = h'
      · subst hh
        rw [hostAt_succ cfg p w la hat]
        rcases stepHost_round_of_ne cfg p hs (hostAt cfg p w la n h)
            ⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩
          with h1 | ⟨origin, contents, brought, stamp, info, hobs, hinfo, -, he, hl⟩
        · exact ⟨k, hk.trans (Nat.le_succ n), h1.1.trans hke, h1.2.trans hkl⟩
        · obtain ⟨cs, fr, rfl⟩ := toObs_eq_received hobs
          obtain ⟨n', hn', hof⟩ := info_handled cfg p w la hat hinfo
          exact ⟨n', hn'.trans (Nat.le_succ n), he.trans hof.1, hl.trans (hof.foldl_levels _)⟩
      · rw [hother h hh]
        exact ⟨k, hk.trans (Nat.le_succ n), hke, hkl⟩

/-- The round of a host does not go back. -/
theorem host_epochId_mono (h : H) : Monotone fun n => (hostAt cfg p w la n h).epochId := by
  by_cases hs : h = cfg.sender
  · subst hs
    exact sender_epochId_mono cfg p w la
  · refine monotone_nat_of_le_succ fun n => ?_
    obtain ⟨h', obs, hat, hother⟩ := hostAt_step cfg p w la n
    by_cases hh : h = h'
    · subst hh
      rw [hostAt_succ cfg p w la hat]
      rcases stepHost_round_of_ne cfg p hs (hostAt cfg p w la n h)
          ⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩
        with h1 | ⟨_, _, _, _, info, -, -, hlt, he, -⟩
      · exact h1.1.ge
      · rw [he]
        exact hlt.le
    · rw [hother h hh]

/-- The round of a host is never ahead of the sender's. -/
theorem host_epochId_le_sender (n : ℕ) (h : H) :
    (hostAt cfg p w la n h).epochId ≤ (hostAt cfg p w la n cfg.sender).epochId := by
  obtain ⟨n', hn', he, -⟩ := host_round cfg p w la n h
  rw [he]
  exact sender_epochId_mono cfg p w la hn'

/-- **The levels of round `e` of the sender**: those that it holds at the first step at which
its round is `e`; the target latency if it never reaches round `e`. -/
def roundLevels (e : ℕ) : Fin R → ℝ := by
  classical
  exact if hex : ∃ n, (hostAt cfg p w la n cfg.sender).epochId = e
    then (hostAt cfg p w la (Nat.find hex) cfg.sender).levels else fun _ => cfg.targetLatency

/-- The sender holds the levels of its round. -/
theorem sender_levels_eq_roundLevels (n : ℕ) :
    (hostAt cfg p w la n cfg.sender).levels
      = roundLevels cfg p w la (hostAt cfg p w la n cfg.sender).epochId := by
  classical
  have hex : ∃ m, (hostAt cfg p w la m cfg.sender).epochId
      = (hostAt cfg p w la n cfg.sender).epochId := ⟨n, rfl⟩
  unfold roundLevels
  rw [dite_eq_left hex]
  exact sender_levels_of_epochId_eq cfg p w la (Nat.find_min' hex rfl) (Nat.find_spec hex)

/-- **Every host holds the levels of the sender's round with the number that the host holds**
(`host_levels_eq_roundLevels`). -/
theorem host_levels_eq_roundLevels (n : ℕ) (h : H) :
    (hostAt cfg p w la n h).levels = roundLevels cfg p w la (hostAt cfg p w la n h).epochId := by
  obtain ⟨n', -, he, hl⟩ := host_round cfg p w la n h
  rw [hl, he]
  exact sender_levels_eq_roundLevels cfg p w la n'

end Run

end Unisono.Solutions.Adaptive
