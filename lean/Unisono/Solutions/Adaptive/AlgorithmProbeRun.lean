/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm
public import Unisono.Solutions.Optimal.ExactLaplacian
public import Unisono.Solutions.Optimal.PingPongClockV2

/-!
# The probes of the adaptive algorithm in its run

When the hosts of `Unisono.Solutions.Adaptive.Algorithm` probe each other in a run, and what the
observations that they keep mean.

* **The probe schedule depends on the clock alone.** Pings and pongs are sent at timer events only
  (`stepHost_send_spec`). The timer events of a host read the multiples of `tick` after the reading
  of its first event, one after the other, whatever the network does (`algo_timer_grid`). At every
  timer event the host pings every peer, as long as the ping lane admits one ping per timer event
  of a window (`algo_ping_schedule`). A host keeps, for each peer, the ping with the greatest
  reading of the peer that it has handled (`mem_runHost_pend`), and at every timer event it sends
  the peer a pong for that ping, under the same condition on the pong lane
  (`stepHost_pong_sent`). Pings and pongs have separate lanes, so a burst of handled pings neither
  keeps the host's own ping from being sent (`probe_lane_burst_rat_check`) nor adds a pong.
* **The observations that a host keeps are exchanges of the draw** (`algo_probes_sound`): a ping
  of the host, and a pong that the peer sent after it handled that ping
  (`Draw.replyExchange`), complete by the time of the step, with the message numbers of the run.
* **One valid pong makes the sender ready for its host** (`receivePong_ready`).

What this file does not show: that every exchange that the network delivers is among the
observations. That needs that the run reaches every true time, that the gate passes the pong too,
and that the cap on the observations per peer does not drop a recent one.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding slidingMinEnv pauseGateAccepts
open Unisono.Solutions.Optimal.ExactLaplacian

/-! ## The sends of one event -/

section OneEventProbes

variable {H : Type} {R : ℕ} {K : Type} [DecidableEq H] [Field K] [LinearOrder K]

/-- What the sends of one event `e` of host `h` look like, when `pd` holds the newest ping of
each peer before the event: they go to other hosts; a ping is sent at a timer event and carries
its reading; a pong is sent at a timer event, carries its reading and answers the newest ping of
its destination. -/
private def SendOk (pd : H → Option (K × K)) (h : H) (e : HostEvent H R K) (dst : H)
    (msg : Msg H R K) : Prop :=
  dst ≠ h ∧ (∀ t1, msg = .ping t1 → e.obs = .timer ∧ t1 = e.reading)
    ∧ ∀ t1 t2 t3, msg = .pong t1 t2 t3 →
      e.obs = .timer ∧ t3 = e.reading ∧ pd dst = some (t1, t2)

variable {pd : H → Option (K × K)}

omit [DecidableEq H] [Field K] [LinearOrder K] in
private theorem SendOk.audio {h : H} {e : HostEvent H R K} {dst : H} (hd : dst ≠ h)
    (seq first : ℕ) (cr tl : K) (fr : Bool) (info : SyncInfo R K) :
    SendOk pd h e dst (.audio seq first cr tl fr info) :=
  ⟨hd, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩

private theorem stepHanded_audio_ok (cfg : ToldConfig H R K) (p : ProtocolParams K) {h : H}
    (hh : h = cfg.sender) (st : HostState H R K) (e : HostEvent H R K) (frames : List (ℕ × K))
    (reported : K) {a : H × Msg H R K × ℕ × ℕ}
    (ha : a ∈ (stepHanded cfg p h st e.reading frames reported).audio) :
    SendOk pd h e a.1 a.2.1 := by
  have hrem : ∀ dst ∈ cfg.remotes, dst ≠ h := fun dst hd => by
    rw [hh]; exact of_decide_eq_true (List.mem_filter.1 hd).2
  obtain ⟨dst, hdst, ha⟩ := List.mem_flatMap.1 ha
  have hne := hrem dst hdst
  split_ifs at ha
  · exact absurd ha List.not_mem_nil
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact SendOk.audio hne _ _ _ _ _ _
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact SendOk.audio hne _ _ _ _ _ _
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact SendOk.audio hne _ _ _ _ _ _
    · exact absurd ha List.not_mem_nil

private theorem receiveFeedback_audio_ok (cfg : ToldConfig H R K) (p : ProtocolParams K)
    {h origin : H} (hne : origin ≠ h) (st : HostState H R K) (e : HostEvent H R K) (ep : ℕ)
    (missing : List ℕ) (stats : List (Fin R × SpeakerStats)) {a : H × Msg H R K × ℕ × ℕ}
    (ha : a ∈ (receiveFeedback cfg p origin st e.reading ep missing stats).2) :
    SendOk pd h e a.1 a.2.1 := by
  let A := List (H × Msg H R K × ℕ × ℕ) × List (ℕ × K)
  have key : ∀ (f : A → ℕ → A),
      (∀ acc s, (∀ x ∈ acc.1, SendOk pd h e x.1 x.2.1) →
        ∀ x ∈ (f acc s).1, SendOk pd h e x.1 x.2.1) →
      ∀ (l : List ℕ) (acc : A), (∀ x ∈ acc.1, SendOk pd h e x.1 x.2.1) →
        ∀ x ∈ (l.foldl f acc).1, SendOk pd h e x.1 x.2.1 := by
    intro f hf l
    induction l with
    | nil => exact fun acc h => h
    | cons a l ih => exact fun acc h => ih _ (hf acc a h)
  unfold receiveFeedback at ha
  dsimp only at ha
  by_cases hp : ((st.log .audioRetx origin).all
      fun x => decide (3 * p.tick / 4 ≤ e.reading - x.1)) = true
  swap
  · simp only [Bool.eq_false_iff.2 hp, Bool.false_eq_true, ↓reduceIte] at ha
    exact absurd ha List.not_mem_nil
  simp only [hp, ↓reduceIte] at ha
  refine key _ (fun acc s hacc x hx => ?_) _ ([], st.lastRetx origin)
    (fun x hx => absurd hx List.not_mem_nil) a ha
  by_cases hlen : acc.1.length < p.arqBatchCap ∧
      (!onRetxCooldown p.retxCooldown acc.2 e.reading s) = true
  · rw [ite_eq_left hlen] at hx
    cases hf : st.cache.find? fun e' => decide (e'.1 = s ∧ e.reading - e'.2.2.1 ≤ p.maxLat) with
    | none =>
      simp only [hf] at hx
      exact hacc x hx
    | some e' =>
      simp only [hf] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hacc x hx
      · rw [List.mem_singleton.1 hx]
        exact SendOk.audio hne _ _ _ _ _ _
  · rw [ite_eq_right hlen] at hx
    exact hacc x hx

private theorem receivePong_ctrl (cfg : ToldConfig H R K) (p : ProtocolParams K) (h origin : H)
    (st : HostState H R K) (now : K) (x : EdgeObs K) {c : H × Msg H R K}
    (hc : c ∈ (receivePong cfg p h origin st now x).2) :
    c.1 = origin ∧ ∃ info, c.2 = .sync info := by
  unfold receivePong at hc
  dsimp only at hc
  by_cases hs : h = cfg.sender
  · rw [ite_eq_left hs] at hc
    split at hc
    · dsimp only at hc
      split_ifs at hc
      · rw [List.mem_singleton] at hc
        subst hc
        exact ⟨rfl, _, rfl⟩
      · exact absurd hc List.not_mem_nil
    · exact absurd hc List.not_mem_nil
  · rw [ite_eq_right hs] at hc
    exact absurd hc List.not_mem_nil

private theorem eq_of_mem_ite_nil {α : Type*} {q : Prop} [Decidable q] {a c : α}
    (h : c ∈ if q then [] else [a]) : c = a := by
  split_ifs at h
  · exact absurd h List.not_mem_nil
  · exact List.mem_singleton.1 h

private theorem receiveAudio_ctrl (toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    (h : H) (st : HostState H R K) (now : K) (seq first : ℕ) (cr tl : K) (brought : List ℕ)
    {c : H × Msg H R K}
    (hc : c ∈ (receiveAudio toNat cfg p h st now seq first cr tl brought).2) : False :=
  List.not_mem_nil hc

private theorem stepTimer_audio (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (now : K) : (stepTimer cfg p h st now).audio = [] := by
  unfold stepTimer
  dsimp only
  split_ifs <;> rfl

private theorem stepReceived_ok (toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    {h origin : H} (hne : origin ≠ h) (st : HostState H R K) (e : HostEvent H R K)
    (contents : Msg H R K) (brought : List ℕ) (stamp : K)
    (ho : e.obs = .received origin contents brought stamp) :
    (∀ a ∈ (stepReceived toNat cfg p h st e.reading origin contents brought stamp).audio,
        SendOk pd h e a.1 a.2.1)
      ∧ ∀ c ∈ (stepReceived toNat cfg p h st e.reading origin contents brought stamp).ctrl,
        SendOk pd h e c.1 c.2 := by
  cases contents with
  | ping t1 =>
    exact ⟨fun a ha => by simp [stepReceived] at ha, fun a ha => by simp [stepReceived] at ha⟩
  | pong t1 t2 t3 =>
    refine ⟨fun a ha => by simp [stepReceived] at ha, fun c hc => ?_⟩
    obtain ⟨h1, info, h2⟩ := receivePong_ctrl cfg p h origin _ _ _ hc
    rw [SendOk, h1, h2]
    exact ⟨hne, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
  | edgeReport peer est =>
    simp only [stepReceived]
    split_ifs <;> exact ⟨fun a ha => absurd ha List.not_mem_nil,
      fun a ha => absurd ha List.not_mem_nil⟩
  | sync info =>
    exact ⟨fun a ha => by simp [stepReceived] at ha, fun a ha => by simp [stepReceived] at ha⟩
  | audio seq first cr tl fr info =>
    simp only [stepReceived]
    split_ifs with hs
    · exact ⟨fun a ha => absurd ha List.not_mem_nil, fun a ha => absurd ha List.not_mem_nil⟩
    · refine ⟨fun a ha => absurd ha List.not_mem_nil, fun c hc => ?_⟩
      exact (receiveAudio_ctrl toNat cfg p h
        (applySync { st with held := addHeld p.cacheCap st.held brought } info)
        e.reading seq first cr tl brought hc).elim
  | feedback ep missing stats =>
    simp only [stepReceived]
    split_ifs with hs
    · exact ⟨fun a ha => receiveFeedback_audio_ok cfg p hne _ e ep missing stats ha,
        fun a ha => absurd ha List.not_mem_nil⟩
    · exact ⟨fun a ha => absurd ha List.not_mem_nil, fun a ha => absurd ha List.not_mem_nil⟩

private theorem stepTimer_ctrl_ok (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (e : HostEvent H R K) (ho : e.obs = .timer)
    {c : H × Msg H R K} (hc : c ∈ (stepTimer cfg p h st e.reading).ctrl) :
    SendOk st.pend h e c.1 c.2 := by
  have hpong : ∀ x ∈ (cfg.peers h).filterMap (fun d =>
      (st.pend d).map fun y => ((d, Msg.pong y.1 y.2 e.reading) : H × Msg H R K)),
      SendOk st.pend h e x.1 x.2 := by
    intro x hx
    obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    refine ⟨of_decide_eq_true (List.mem_filter.1 hd).2, fun _ h => by simp at h,
      fun t1 t2 t3 ht => ?_⟩
    simp only [Msg.pong.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨ho, rfl, hy⟩
  have hping : ∀ x ∈ (cfg.peers h).map (fun d => ((d, Msg.ping e.reading) : H × Msg H R K)),
      SendOk st.pend h e x.1 x.2 := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    refine ⟨of_decide_eq_true (List.mem_filter.1 hd).2, fun t1 ht => ?_,
      fun _ _ _ h => by simp at h⟩
    simp only [Msg.ping.injEq] at ht
    exact ⟨ho, ht.symm⟩
  unfold stepTimer at hc
  dsimp only at hc
  by_cases hs : h = cfg.sender
  · rw [ite_eq_left hs] at hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact hping c hc
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
        refine ⟨?_, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
        rw [hs]
        exact of_decide_eq_true (List.mem_filter.1 hd).2
    · exact hpong c hc
  · rw [ite_eq_right hs] at hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · exact hping c hc
        · by_cases hr : st.ready = true
          · rw [ite_eq_left hr] at hc
            obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hc
            by_cases hds : d = cfg.sender
            · rw [ite_eq_left hds] at hd
              exact absurd hd (by simp)
            · rw [ite_eq_right hds] at hd
              obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hd
              exact ⟨fun hh => hs hh.symm, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
          · rw [ite_eq_right hr] at hc
            exact absurd hc List.not_mem_nil
      · rw [eq_of_mem_ite_nil hc]
        exact ⟨fun hh => hs hh.symm, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
    · exact hpong c hc

/-- **Where pings and pongs come from** (`stepHost_send_spec`): a message that an event of host `h`
sends goes to another host; a ping is sent at a timer event and carries its reading; a pong is
sent at a timer event, carries its reading and answers the newest ping of its destination that
the host holds before the event, with the reading of the ping and its kernel stamp. -/
theorem stepHost_send_spec (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) (e : HostEvent H R K)
    (hne : ∀ o m b s, e.obs = .received o m b s → o ≠ h) {c : H × Msg H R K × Option (ℕ × ℕ)}
    (hc : c ∈ (stepHost toNat floorInt cfg p h st e).2.sends) :
    c.1 ≠ h ∧ (∀ t1, c.2.1 = .ping t1 → e.obs = .timer ∧ t1 = e.reading)
      ∧ ∀ t1 t2 t3, c.2.1 = .pong t1 t2 t3 →
        e.obs = .timer ∧ t3 = e.reading ∧ st.pend c.1 = some (t1, t2) := by
  simp only [stepHost] at hc
  have hmem := gateSends_mem hc
  change SendOk st.pend h e c.1 c.2.1
  rcases List.mem_append.1 hmem with hm | hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    dsimp only
    by_cases hs : h = cfg.sender
    · rw [ite_eq_left hs] at ha
      cases ho : e.obs with
      | handed frames reported =>
        rw [ho] at ha
        exact stepHanded_audio_ok cfg p hs _ e frames reported ha
      | asked r outputs reported =>
        rw [ho] at ha
        exact absurd ha List.not_mem_nil
      | received origin contents brought stamp =>
        rw [ho] at ha
        exact (stepReceived_ok toNat cfg p (hne _ _ _ _ ho) _ e contents brought stamp ho).1 a ha
      | timer =>
        rw [ho] at ha
        rw [stepTimer_audio] at ha
        exact absurd ha List.not_mem_nil
    · rw [ite_eq_right hs] at ha
      exact absurd ha List.not_mem_nil
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    dsimp only
    cases ho : e.obs with
    | handed frames reported =>
      rw [ho] at ha
      exact absurd ha List.not_mem_nil
    | asked r outputs reported =>
      rw [ho] at ha
      exact absurd ha List.not_mem_nil
    | received origin contents brought stamp =>
      rw [ho] at ha
      exact (stepReceived_ok toNat cfg p (hne _ _ _ _ ho) _ e contents brought stamp ho).2 a ha
    | timer =>
      rw [ho] at ha
      have h1 := stepTimer_ctrl_ok cfg p h _ e ho ha
      refine (congrArg (fun pd => SendOk pd h e a.1 a.2) ?_).mp h1
      split_ifs <;> rfl

end OneEventProbes

/-! ## What a handler keeps -/

section Handlers

variable {H : Type} {R : ℕ} {K : Type} [DecidableEq H] [Field K] [LinearOrder K]

/-- The handler of an event. -/
private def handlerOutcome (toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (e : HostEvent H R K) : Outcome H R K :=
  match e.obs with
  | .handed frames reported => stepHanded cfg p h st e.reading frames reported
  | .asked r outputs reported => stepAsked toNat cfg p h st e.reading r outputs reported
  | .received origin contents brought stamp =>
      stepReceived toNat cfg p h st e.reading origin contents brought stamp
  | .timer => stepTimer cfg p h st e.reading

/-- The state that an event starts from. -/
private def initState (st : HostState H R K) (e : HostEvent H R K) : HostState H R K :=
  if st.ticking then st else { st with epochStart := e.reading }

omit [DecidableEq H] [Field K] [LinearOrder K] in
private theorem initState_keeps (st : HostState H R K) (e : HostEvent H R K) :
    (initState st e).ticking = st.ticking ∧ (initState st e).log = st.log
      ∧ (initState st e).probes = st.probes := by
  unfold initState
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq H] [Field K] in
private theorem applySync_keeps (s : HostState H R K) (info : SyncInfo R K) :
    (applySync s info).ticking = s.ticking ∧ (applySync s info).log = s.log
      ∧ (applySync s info).probes = s.probes := by
  unfold applySync
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- A handler keeps the ticking flag and the send logs, and changes the observations only at a
pong. -/
private theorem handlerOutcome_keeps (toNat : K → ℕ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) (e : HostEvent H R K) :
    (handlerOutcome toNat cfg p h st e).state.ticking = st.ticking
      ∧ (handlerOutcome toNat cfg p h st e).state.log = st.log
      ∧ ((∀ o t1 t2 t3 br s, e.obs ≠ .received o (.pong t1 t2 t3) br s) →
        (handlerOutcome toNat cfg p h st e).state.probes = st.probes) := by
  unfold handlerOutcome
  cases ho : e.obs with
  | handed frames reported => exact ⟨rfl, rfl, fun _ => rfl⟩
  | asked r outputs reported => exact ⟨rfl, rfl, fun _ => rfl⟩
  | timer =>
    dsimp only
    unfold stepTimer
    dsimp only
    by_cases hs : h = cfg.sender
    · rw [ite_eq_left hs]; exact ⟨rfl, rfl, fun _ => rfl⟩
    · rw [ite_eq_right hs]; exact ⟨rfl, rfl, fun _ => rfl⟩
  | received origin contents brought stamp =>
    dsimp only
    cases contents with
    | ping t1 => simp only [stepReceived]; split_ifs <;> exact ⟨rfl, rfl, fun _ => rfl⟩
    | pong t1 t2 t3 =>
      refine ⟨?_, ?_, fun hc => absurd rfl (hc _ _ _ _ _ _)⟩ <;>
      · simp only [stepReceived]
        unfold receivePong
        dsimp only
        by_cases hs : h = cfg.sender
        · rw [ite_eq_left hs]
          split <;> rfl
        · rw [ite_eq_right hs]
    | edgeReport peer est =>
      simp only [stepReceived]
      split_ifs <;> exact ⟨rfl, rfl, fun _ => rfl⟩
    | sync info =>
      simp only [stepReceived]
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]; exact ⟨rfl, rfl, fun _ => rfl⟩
      · rw [ite_eq_right hs]
        obtain ⟨h1, h2, h3⟩ := applySync_keeps
          { st with held := addHeld p.cacheCap st.held brought } info
        exact ⟨h1, h2, fun _ => h3⟩
    | audio seq first cr tl fr info =>
      simp only [stepReceived]
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]; exact ⟨rfl, rfl, fun _ => rfl⟩
      · rw [ite_eq_right hs]
        obtain ⟨h1, h2, h3⟩ := applySync_keeps
          { st with held := addHeld p.cacheCap st.held brought } info
        exact ⟨h1, h2, fun _ => h3⟩
    | feedback ep missing stats =>
      simp only [stepReceived]
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]; exact ⟨rfl, rfl, fun _ => rfl⟩
      · rw [ite_eq_right hs]; exact ⟨rfl, rfl, fun _ => rfl⟩

omit [DecidableEq H] [Field K] [LinearOrder K] in
private theorem initState_pend (st : HostState H R K) (e : HostEvent H R K) :
    (initState st e).pend = st.pend := by
  unfold initState
  split_ifs <;> rfl

omit [DecidableEq H] [Field K] in
private theorem applySync_pend (s : HostState H R K) (info : SyncInfo R K) :
    (applySync s info).pend = s.pend := by
  unfold applySync
  dsimp only
  split_ifs <;> rfl

/-- A handler changes the newest ping that the host holds of a peer only when a ping of the peer
arrives, and then to that ping. -/
private theorem handlerOutcome_pend (toNat : K → ℕ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) (e : HostEvent H R K) (j : H) :
    (handlerOutcome toNat cfg p h st e).state.pend j = st.pend j
      ∨ ∃ t1 br s, e.obs = .received j (.ping t1) br s
        ∧ (handlerOutcome toNat cfg p h st e).state.pend j = some (t1, s) := by
  unfold handlerOutcome
  cases ho : e.obs with
  | handed frames reported => exact Or.inl rfl
  | asked r outputs reported => exact Or.inl rfl
  | timer =>
    dsimp only
    unfold stepTimer
    dsimp only
    by_cases hs : h = cfg.sender
    · rw [ite_eq_left hs]; exact Or.inl rfl
    · rw [ite_eq_right hs]; exact Or.inl rfl
  | received origin contents brought stamp =>
    dsimp only
    cases contents with
    | ping t1 =>
      simp only [stepReceived]
      split_ifs
      · by_cases hj : j = origin
        · subst hj
          exact Or.inr ⟨t1, brought, stamp, rfl, Function.update_self _ _ _⟩
        · exact Or.inl (Function.update_of_ne hj _ _)
      · exact Or.inl rfl
    | pong t1 t2 t3 =>
      left
      simp only [stepReceived]
      unfold receivePong
      dsimp only
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]
        split <;> rfl
      · rw [ite_eq_right hs]
    | edgeReport peer est =>
      simp only [stepReceived]
      split_ifs <;> exact Or.inl rfl
    | sync info =>
      simp only [stepReceived]
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]; exact Or.inl rfl
      · rw [ite_eq_right hs]
        exact Or.inl (congrFun (applySync_pend
          { st with held := addHeld p.cacheCap st.held brought } info) j)
    | audio seq first cr tl fr info =>
      simp only [stepReceived]
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]; exact Or.inl rfl
      · rw [ite_eq_right hs]
        exact Or.inl (congrFun (applySync_pend
          { st with held := addHeld p.cacheCap st.held brought } info) j)
    | feedback ep missing stats =>
      simp only [stepReceived]
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]; exact Or.inl rfl
      · rw [ite_eq_right hs]; exact Or.inl rfl

/-- **The newest ping that a host holds of a peer is one that it handled** (`mem_runHost_pend`). -/
theorem mem_runHost_pend (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (view : List (HostEvent H R K)) {j : H} {t1 t2 : K}
    (hx : (runHost toNat floorInt cfg p h view).pend j = some (t1, t2)) :
    ∃ e ∈ view, ∃ br, e.obs = .received j (.ping t1) br t2 := by
  induction view using List.reverseRecOn with
  | nil => exact absurd hx (show ¬ ((none : Option (K × K)) = some (t1, t2)) from nofun)
  | append_singleton v e ih =>
    have hrun : runHost toNat floorInt cfg p h (v ++ [e])
        = (stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h v) e).1 := by
      unfold runHost
      rw [runHostStep_append]
      rfl
    rw [hrun] at hx
    have hx' : (handlerOutcome toNat cfg p h (initState (runHost toNat floorInt cfg p h v) e)
        e).state.pend j = some (t1, t2) := hx
    rcases handlerOutcome_pend toNat cfg p h (initState (runHost toNat floorInt cfg p h v) e) e j
      with h1 | ⟨t1', br, s', hob, h1⟩
    · rw [h1, initState_pend] at hx'
      obtain ⟨e', he', hrest⟩ := ih hx'
      exact ⟨e', List.mem_append_left _ he', hrest⟩
    · rw [h1] at hx'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx')
      exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), br, hob⟩

omit [Field K] in
/-- What the arrival of a ping does to the newest ping held of each peer: it stays or is replaced
by a strictly newer one, and that of the origin of the ping is then at least as new as the ping. -/
private theorem ping_pend (st : HostState H R K) (origin : H) (t1 stamp : K) (j : H) :
    let st' := if (st.pend origin).all fun x => decide (x.1 < t1)
      then { st with pend := Function.update st.pend origin (some (t1, stamp)) } else st
    (∀ x, st.pend j = some x → st'.pend j = some x ∨ ∃ y, st'.pend j = some y ∧ x.1 < y.1)
      ∧ (j = origin → ∃ y, st'.pend j = some y ∧ t1 ≤ y.1) := by
  intro st'
  by_cases hc : ((st.pend origin).all fun x => decide (x.1 < t1)) = true
  · have e : st' = { st with pend := Function.update st.pend origin (some (t1, stamp)) } :=
      ite_eq_left hc
    rw [e]
    refine ⟨fun x hx => ?_, fun hj => ?_⟩
    · by_cases hj : j = origin
      · subst hj
        rw [hx] at hc
        exact Or.inr ⟨(t1, stamp), Function.update_self _ _ _, of_decide_eq_true hc⟩
      · exact Or.inl ((Function.update_of_ne hj _ _).trans hx)
    · subst hj
      exact ⟨(t1, stamp), Function.update_self _ _ _, le_rfl⟩
  · have e : st' = st := ite_eq_right hc
    rw [e]
    refine ⟨fun x hx => Or.inl hx, fun hj => ?_⟩
    subst hj
    cases hp : st.pend j with
    | none =>
      rw [hp] at hc
      exact absurd rfl hc
    | some y =>
      rw [hp] at hc
      exact ⟨y, rfl, not_lt.1 fun h => hc (decide_eq_true h)⟩

/-- A handler keeps the newest ping that the host holds of a peer or replaces it by a strictly
newer one, and after a ping of the peer it holds one that is at least as new. -/
private theorem handlerOutcome_pend_mono (toNat : K → ℕ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) (e : HostEvent H R K) (j : H) :
    (∀ x, st.pend j = some x →
        (handlerOutcome toNat cfg p h st e).state.pend j = some x
          ∨ ∃ y, (handlerOutcome toNat cfg p h st e).state.pend j = some y ∧ x.1 < y.1)
      ∧ ∀ t1 br s, e.obs = .received j (.ping t1) br s →
        ∃ y, (handlerOutcome toNat cfg p h st e).state.pend j = some y ∧ t1 ≤ y.1 := by
  by_cases hping : ∃ t1 br s, e.obs = .received j (.ping t1) br s
  · obtain ⟨t1, br, s, ho⟩ := hping
    set st0 : HostState H R K := { st with held := addHeld p.cacheCap st.held br } with hst0
    have key := ping_pend st0 j t1 s j
    have hst : (handlerOutcome toNat cfg p h st e).state
        = if (st0.pend j).all fun x => decide (x.1 < t1)
          then { st0 with pend := Function.update st0.pend j (some (t1, s)) } else st0 := by
      unfold handlerOutcome
      rw [ho]
      simp only [stepReceived]
      rfl
    rw [hst]
    refine ⟨key.1, fun t1' br' s' ho' => ?_⟩
    rw [ho] at ho'
    simp only [Obs.received.injEq, Msg.ping.injEq] at ho'
    obtain ⟨-, rfl, -, -⟩ := ho'
    exact key.2 rfl
  · rcases handlerOutcome_pend toNat cfg p h st e j with h1 | ⟨t1, br, s, hob, -⟩
    · rw [h1]
      exact ⟨fun x hx => Or.inl hx, fun t1 br s ho => absurd ⟨t1, br, s, ho⟩ hping⟩
    · exact absurd ⟨t1, br, s, hob⟩ hping

/-- **The newest ping that a host holds of a peer stays or is replaced by a strictly newer one**
(`stepHost_pend_mono`). -/
theorem stepHost_pend_mono (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) (e : HostEvent H R K) {j : H}
    {x : K × K} (hx : st.pend j = some x) :
    (stepHost toNat floorInt cfg p h st e).1.pend j = some x
      ∨ ∃ y, (stepHost toNat floorInt cfg p h st e).1.pend j = some y ∧ x.1 < y.1 :=
  (handlerOutcome_pend_mono toNat cfg p h (initState st e) e j).1 x
    (by rw [initState_pend]; exact hx)

/-- **After a ping of a peer, a host holds a ping of the peer that is at least as new**
(`stepHost_pend_of_ping`). -/
theorem stepHost_pend_of_ping (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) (e : HostEvent H R K) {j : H}
    {t1 s : K} {br : List ℕ} (ho : e.obs = .received j (.ping t1) br s) :
    ∃ y, (stepHost toNat floorInt cfg p h st e).1.pend j = some y ∧ t1 ≤ y.1 :=
  (handlerOutcome_pend_mono toNat cfg p h (initState st e) e j).2 t1 br s ho

end Handlers

/-! ## Steps of a coded run -/

section RunSteps

variable {H : Type} {R : ℕ} {Msg' : Type} [DecidableEq H]

/-- **One step of a coded run** (`coded_states_succ`): at its event time, the run handles the next
handover of the capture device, the next request of a speaker, the arrival of a message in
transit, or a timer. -/
theorem coded_states_succ (σ : CodedSolution H R Msg') (w : World H R) (lookahead : ℕ+) (n : ℕ) :
    (∃ b, b = (σ.states w lookahead n).handedNext
        ∧ σ.eventTime w lookahead n = w.source.handed b
        ∧ σ.states w lookahead (n + 1) = { (σ.states w lookahead n).handle σ w lookahead w.sender
            (σ.eventTime w lookahead n)
            (.handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)) with
          handedNext := b + 1 })
      ∨ (∃ r b, b = (σ.states w lookahead n).askedNext r
        ∧ σ.eventTime w lookahead n = (w.speaker r).asked b
        ∧ σ.states w lookahead (n + 1) = { (σ.states w lookahead n).handle σ w lookahead (w.host r)
            (σ.eventTime w lookahead n)
            (.asked r ((w.speaker r).block b) ((w.speaker r).reported b)) with
          askedNext := Function.update (σ.states w lookahead n).askedNext r (b + 1) })
      ∨ (∃ (q : ℕ) (M : InFlight H (Msg' × CodedSend)),
        (σ.states w lookahead n).inFlight[q]? = some M
        ∧ σ.eventTime w lookahead n = M.arrival
        ∧ σ.states w lookahead (n + 1)
          = ({ σ.states w lookahead n with
              inFlight := (σ.states w lookahead n).inFlight.eraseIdx q }).handle σ w lookahead
            M.destination (σ.eventTime w lookahead n)
            (.received M.origin M.contents ((σ.states w lookahead n).brought M)
              ((w.clock M.destination).read M.reached)))
      ∨ ∃ (q : ℕ) (u : Unisono.Spec.Timer H), (σ.states w lookahead n).timers[q]? = some u
        ∧ σ.eventTime w lookahead n = u.time
        ∧ σ.states w lookahead (n + 1)
          = ({ σ.states w lookahead n with
              timers := (σ.states w lookahead n).timers.eraseIdx q }).handle σ w lookahead
            u.host (σ.eventTime w lookahead n) .timer := by
  set st := σ.states w lookahead n with hst
  obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  have hmem := (earliest_spec _ _ _ he).1
  have ht : σ.eventTime w lookahead n = (st.toState.key w e).1 := by
    simp only [CodedSolution.eventTime, ← hst, he]
  have hsucc : σ.states w lookahead (n + 1) = st.step σ w lookahead := rfl
  rw [hsucc, ht]
  unfold CodedState.step
  rw [he]
  rcases st.toState.mem_due hmem with rfl | ⟨r, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact Or.inl ⟨_, rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨r, _, rfl, rfl, rfl⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨q, st.inFlight[q], List.getElem?_eq_getElem hq, ?_, ?_⟩))
    · simp [State.key, List.getElem?_eq_getElem hq]
    · have hkey : (st.toState.key w (.arrival q)).1 = st.inFlight[q].arrival := by
        simp [State.key, List.getElem?_eq_getElem hq]
      rw [hkey]
      simp only [List.getElem?_eq_getElem hq]
  · refine Or.inr (Or.inr (Or.inr ⟨q, st.timers[q], List.getElem?_eq_getElem hq, ?_, ?_⟩))
    · simp [State.key, List.getElem?_eq_getElem hq]
    · have hkey : (st.toState.key w (.timer q)).1 = st.timers[q].time := by
        simp [State.key, List.getElem?_eq_getElem hq]
      rw [hkey]
      simp only [List.getElem?_eq_getElem hq]

/-- Handling an event adds it to the view of the host and leaves the other views. -/
theorem coded_handle_views (σ : CodedSolution H R Msg') (w : World H R) (lookahead : ℕ+)
    (st : CodedState H R Msg') (h : H) (t : Time) (obs : Observation H R (Msg' × CodedSend)) :
    (st.handle σ w lookahead h t obs).views
      = Function.update st.views h (st.views h ++ [⟨(w.clock h).read t, obs⟩]) := by
  have key : ∀ (sends : List (H × Msg' × CodedSend)) (s : CodedState H R Msg'),
      (s.sendAll w h t (st.held h ∪ obs.frames) sends).views = s.views := by
    intro sends
    induction sends with
    | nil => exact fun s => rfl
    | cons a l ih => exact fun s => ih _
  show ((st.observe w h t obs).sendAll w h t _ _).views = _
  rw [key]
  rfl

/-- The timers after handling an event: those before, and those that the action sets. -/
theorem coded_handle_timers (σ : CodedSolution H R Msg') (w : World H R) (lookahead : ℕ+)
    (st : CodedState H R Msg') (h : H) (t : Time) (obs : Observation H R (Msg' × CodedSend)) :
    (st.handle σ w lookahead h t obs).timers
      = st.timers ++ (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).timers.filterMap fun c =>
          if (w.clock h).read t < c then ((w.clock h).timeAt c).map fun u => ⟨u, h⟩ else none := by
  show (CodedState.sendAll w (st.observe w h t obs) h t _ _).timers ++ _ = _
  rw [(CodedState.sendAll_fields w h t _ _ _).2.2.2.2]
  rfl

/-- A message in transit after handling an event was in transit before, or is one of the action's
messages, delivered by the network. -/
theorem coded_mem_handle_inFlight (σ : CodedSolution H R Msg') (w : World H R) (lookahead : ℕ+)
    (st : CodedState H R Msg') (h : H) (t : Time) (obs : Observation H R (Msg' × CodedSend))
    {M : InFlight H (Msg' × CodedSend)} (hM : M ∈ (st.handle σ w lookahead h t obs).inFlight) :
    M ∈ st.inFlight ∨ ∃ s ∈ (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).sends,
      ∃ q, M.origin = h ∧ M.destination = s.1 ∧ M.contents.1 = s.2.1
        ∧ w.network.deliver h s.1 t q = some M.arrival
        ∧ M.reached = w.network.reach h s.1 t q := by
  have key : ∀ (sends : List (H × Msg' × CodedSend)) (s : CodedState H R Msg'),
      M ∈ (s.sendAll w h t (st.held h ∪ obs.frames) sends).inFlight →
      M ∈ s.inFlight ∨ ∃ a ∈ sends, ∃ q, M.origin = h ∧ M.destination = a.1
        ∧ M.contents.1 = a.2.1 ∧ w.network.deliver h a.1 t q = some M.arrival
        ∧ M.reached = w.network.reach h a.1 t q := by
    intro sends
    induction sends with
    | nil => exact fun s hm => Or.inl hm
    | cons a l ih =>
      intro s hm
      rcases ih _ hm with hm | ⟨b, hb, hrest⟩
      · simp only [CodedState.send] at hm
        split at hm
        · rename_i x hx
          rcases List.mem_append.1 hm with hm | hm
          · exact Or.inl hm
          · rw [List.mem_singleton.1 hm]
            exact Or.inr ⟨a, List.mem_cons_self, _, rfl, rfl, rfl, hx, rfl⟩
        · exact Or.inl hm
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hrest⟩
  exact key _ (st.observe w h t obs) hM

end RunSteps

/-! ## The timer grid -/

section TimerGrid

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **When a host arms its timer** (`stepHost_timers_of_tick`): at its first event and at every
timer event, at the next reading of the clock grid, and at no other event. -/
theorem stepHost_timers_of_tick {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (e : HostEvent H R K) :
    (e.obs = .timer ∨ st.ticking = false → (stepHost toNat floorInt cfg p h st e).2.timers
        = [nextTimer floorInt p.tick e.reading])
      ∧ (e.obs ≠ .timer → st.ticking = true →
        (stepHost toNat floorInt cfg p h st e).2.timers = []) := by
  have ht := (handlerOutcome_keeps toNat cfg p h (initState st e) e).1
  rw [(initState_keeps st e).1] at ht
  have hT : (stepHost toNat floorInt cfg p h st e).2.timers
      = if ((match e.obs with | .timer => true | _ => false) || !st.ticking) = true
        then [nextTimer floorInt p.tick e.reading] else [] := by
    rw [← ht]
    rfl
  rw [hT]
  constructor
  · rintro (h1 | h1) <;> rw [h1] <;> simp
  · intro h1 h2
    rw [h2]
    cases hob : e.obs with
    | timer => exact absurd hob h1
    | handed frames reported => simp
    | asked r outputs reported => simp
    | received origin contents brought stamp => simp

/-- A host that has handled an event is ticking, one that has handled none is not. -/
theorem runHost_ticking {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ) (floorInt : K → ℤ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (view : List (HostEvent H R K)) :
    (runHost toNat floorInt cfg p h view).ticking = !view.isEmpty := by
  rcases List.eq_nil_or_concat view with rfl | ⟨v, e, rfl⟩
  · rfl
  · rw [List.concat_eq_append]
    unfold runHost
    rw [runHostStep_append]
    simp [stepHost]

/-- The readings of the timer events of a view, in order. -/
def timerEventReadings (view : List (Event H R (Msg H R ℝ × CodedSend))) : List ℝ :=
  view.filterMap fun e => match e.observation with
    | .timer => some e.reading
    | _ => none

private theorem filter_eraseIdx_of_false {α : Type*} {l : List α} {q : ℕ} {a : α}
    (hq : l[q]? = some a) {P : α → Bool} (hP : P a = false) :
    (l.eraseIdx q).filter P = l.filter P := by
  obtain ⟨hlt, ha⟩ := List.getElem?_eq_some_iff.1 hq
  conv_rhs => rw [← List.take_append_drop q l, List.drop_eq_getElem_cons hlt, ha]
  rw [List.eraseIdx_eq_take_drop_succ, List.filter_append, List.filter_append,
    List.filter_cons_of_neg (by simp [hP])]

private theorem filter_eraseIdx_of_singleton {α : Type*} {l : List α} {q : ℕ} {a b : α}
    (hq : l[q]? = some a) {P : α → Bool} (hP : P a = true) (hl : l.filter P = [b]) :
    (l.eraseIdx q).filter P = [] ∧ a = b := by
  obtain ⟨hlt, ha⟩ := List.getElem?_eq_some_iff.1 hq
  rw [← List.take_append_drop q l, List.drop_eq_getElem_cons hlt, ha, List.filter_append,
    List.filter_cons_of_pos hP] at hl
  rw [List.eraseIdx_eq_take_drop_succ, List.filter_append]
  rcases hT : (l.take q).filter P with _ | ⟨x, xs⟩
  · rw [hT] at hl
    simp only [List.nil_append, List.cons.injEq] at hl
    exact ⟨by rw [hl.2]; rfl, hl.1⟩
  · rw [hT] at hl
    simp at hl

/-- **The timers of host `h` lie on its clock grid** (`OnTimerGrid`): either the host has handled no
event and has no timer, or it has exactly one timer, and for the reading `r` of its first event its
timer events so far have the readings `(⌊r / tick⌋ + 1 + l) tick`, `l < N`, and its timer fires at
the reading `(⌊r / tick⌋ + 1 + N) tick`. -/
def OnTimerGrid (w : World H R) (p : ProtocolParams ℝ)
    (st : CodedState H R (Msg H R ℝ)) (h : H) : Prop :=
  (st.views h = [] ∧ st.timers.filter (fun u => decide (u.host = h)) = [])
    ∨ ∃ e rest u, ∃ N : ℕ, st.views h = e :: rest
      ∧ timerEventReadings (st.views h)
        = (List.range N).map (fun l : ℕ => ((⌊e.reading / p.tick⌋ + 1 + (l : ℤ) : ℤ) : ℝ) * p.tick)
      ∧ st.timers.filter (fun u => decide (u.host = h)) = [u] ∧ u.host = h
      ∧ (w.clock h).read u.time = ((⌊e.reading / p.tick⌋ + 1 + (N : ℤ) : ℤ) : ℝ) * p.tick

variable {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {lookahead : ℕ+}

private theorem adaptive_timers (h : H) (view : List (Event H R (Msg H R ℝ × CodedSend)))
    (e : Event H R (Msg H R ℝ × CodedSend)) :
    (e.observation = .timer ∨ view = [] → (adaptiveCodedSolution cfg p h (view ++ [e])).timers
        = [nextTimer Int.floor p.tick e.reading])
      ∧ (e.observation ≠ .timer → view ≠ [] →
        (adaptiveCodedSolution cfg p h (view ++ [e])).timers = []) := by
  rw [adaptiveCodedSolution_append]
  have key := stepHost_timers_of_tick Nat.floor Int.floor cfg p h
    (runHost Nat.floor Int.floor cfg p h (view.map toHostEvent)) (toHostEvent e)
  rw [runHost_ticking] at key
  have h1 : (toHostEvent e).obs = .timer ↔ e.observation = .timer := by
    cases he : e.observation <;> simp [toHostEvent, toObs, he]
  refine ⟨fun h => key.1 ?_, fun h h' => key.2 (fun h2 => h (h1.1 h2)) ?_⟩
  · rcases h with h | h
    · exact Or.inl (h1.2 h)
    · exact Or.inr (by simp [h])
  · cases view with
    | nil => exact absurd rfl h'
    | cons a l => rfl

/-- Handling an event keeps the timers of the other hosts and arms that of its host on the grid. -/
private theorem timerInv_handle (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c) (htick : 0 < p.tick)
    {st : CodedState H R (Msg H R ℝ)} {h₀ : H} {t : Time}
    {obs : Observation H R (Msg H R ℝ × CodedSend)} (hobs : obs ≠ .timer)
    (hinv : ∀ h, OnTimerGrid w p st h) (h : H) :
    OnTimerGrid w p (st.handle (adaptiveCodedSolution cfg p) w lookahead h₀ t obs) h := by
  have hviews := coded_handle_views (adaptiveCodedSolution cfg p) w lookahead st h₀ t obs
  have htim := coded_handle_timers (adaptiveCodedSolution cfg p) w lookahead st h₀ t obs
  have hact := adaptive_timers (cfg := cfg) (p := p) h₀ (st.views h₀) ⟨(w.clock h₀).read t, obs⟩
  set e₀ : Event H R (Msg H R ℝ × CodedSend) := ⟨(w.clock h₀).read t, obs⟩ with he₀
  unfold OnTimerGrid
  rw [hviews, htim, List.filter_append]
  by_cases hh : h = h₀
  · subst hh
    rw [Function.update_self]
    rcases hinv h with ⟨hv, hf⟩ | ⟨e, rest, u, N, hv, hr, hf, hu, hread⟩
    · -- the first event arms the timer
      rw [hact.1 (Or.inr hv), hv, hf]
      have hgt : (w.clock h).read t < nextTimer Int.floor p.tick e₀.reading := nextTimer_gt htick
      obtain ⟨u, hu⟩ : ∃ u,
          (w.clock h).timeAt (nextTimer Int.floor p.tick e₀.reading) = some u := by
        unfold Clock.timeAt
        rw [dite_eq_left (hsurj h _)]
        exact ⟨_, rfl⟩
      refine Or.inr ⟨e₀, [], ⟨u, h⟩, 0, rfl, ?_, ?_, rfl, ?_⟩
      · cases hob : obs with
        | timer => exact absurd hob hobs
        | handed frames reported => simp [timerEventReadings, he₀, hob]
        | asked r outputs reported => simp [timerEventReadings, he₀, hob]
        | received origin contents brought stamp => simp [timerEventReadings, he₀, hob]
      · simp [hgt, hu]
      · rw [Clock.read_timeAt hu]
        simp [nextTimer]
    · rw [hact.2 hobs (by rw [hv]; exact List.cons_ne_nil _ _), hf, hv]
      refine Or.inr ⟨e, rest ++ [e₀], u, N, rfl, ?_, by simp, hu, hread⟩
      rw [hv] at hr
      have : timerEventReadings (e :: rest ++ [e₀]) = timerEventReadings (e :: rest) := by
        unfold timerEventReadings
        rw [List.filterMap_append]
        cases hob : obs with
        | timer => exact absurd hob hobs
        | handed frames reported => simp [he₀, hob]
        | asked r outputs reported => simp [he₀, hob]
        | received origin contents brought stamp => simp [he₀, hob]
      rw [this, hr]
  · rw [Function.update_of_ne hh]
    have hnew : ((adaptiveCodedSolution cfg p h₀ (st.views h₀ ++ [e₀])).timers.filterMap fun c =>
          if (w.clock h₀).read t < c then ((w.clock h₀).timeAt c).map fun u =>
            (⟨u, h₀⟩ : Unisono.Spec.Timer H) else none).filter
              (fun u => decide (u.host = h)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u hu
      obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 hu
      split_ifs at hc
      obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hc
      simpa using fun h' : h₀ = h => hh h'.symm
    rw [hnew, List.append_nil]
    exact hinv h

/-- **The timer grid of the run** (`algo_timer_grid`). In a world whose clocks read every value, at
every state of the run of the algorithm and for every host `h`: a host that has handled no event
has no timer; otherwise it has exactly one, and its timer events so far have the readings
`(⌊r / tick⌋ + 1 + l) tick` for `l = 0, 1, …`, where `r` is the reading of its first event. The
timer events of a host, at which it pings every peer (`stepHost_send_spec`), are thus fixed by its
clock and its first event alone. -/
theorem algo_timer_grid (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c) (htick : 0 < p.tick) (n : ℕ)
    (h : H) :
    OnTimerGrid w p ((adaptiveCodedSolution cfg p).states w lookahead n) h := by
  induction n generalizing h with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ n ih =>
    rcases coded_states_succ (adaptiveCodedSolution cfg p) w lookahead n with
      ⟨b, -, -, hs⟩ | ⟨r, b, -, -, hs⟩ | ⟨q, M, -, -, hs⟩ | ⟨q, u, hq, ht, hs⟩
    · rw [hs]
      have h1 := timerInv_handle (cfg := cfg) (lookahead := lookahead) (h₀ := w.sender)
        (t := (adaptiveCodedSolution cfg p).eventTime w lookahead n)
        (obs := .handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b))
        hsurj htick (by simp) ih h
      exact h1
    · rw [hs]
      have h1 := timerInv_handle (cfg := cfg) (lookahead := lookahead) (h₀ := w.host r)
        (t := (adaptiveCodedSolution cfg p).eventTime w lookahead n)
        (obs := .asked r ((w.speaker r).block b) ((w.speaker r).reported b))
        hsurj htick (by simp) ih h
      exact h1
    · rw [hs]
      have h1 := timerInv_handle (cfg := cfg) (lookahead := lookahead)
        (st := { (adaptiveCodedSolution cfg p).states w lookahead n with
          inFlight := ((adaptiveCodedSolution cfg p).states w lookahead n).inFlight.eraseIdx q })
        (h₀ := M.destination) (t := (adaptiveCodedSolution cfg p).eventTime w lookahead n)
        (obs := .received M.origin M.contents
          (((adaptiveCodedSolution cfg p).states w lookahead n).brought M)
          ((w.clock M.destination).read M.reached))
        hsurj htick (by simp) (fun h' => ih h') h
      exact h1
    · rw [hs, ht]
      set st := (adaptiveCodedSolution cfg p).states w lookahead n with hst
      set st' : CodedState H R (Msg H R ℝ) := { st with timers := st.timers.eraseIdx q } with hst'
      have hviews := coded_handle_views (adaptiveCodedSolution cfg p) w lookahead st' u.host u.time
        .timer
      have htim := coded_handle_timers (adaptiveCodedSolution cfg p) w lookahead st' u.host u.time
        .timer
      rw [(adaptive_timers (cfg := cfg) (p := p) u.host (st'.views u.host)
        ⟨(w.clock u.host).read u.time, .timer⟩).1 (Or.inl rfl)] at htim
      unfold OnTimerGrid
      rw [hviews, htim, List.filter_append]
      by_cases hh : h = u.host
      · subst hh
        rw [Function.update_self]
        have hmem : u ∈ st.timers.filter fun v => decide (v.host = u.host) :=
          List.mem_filter.2 ⟨List.mem_of_getElem? hq, by simp⟩
        rcases ih u.host with ⟨-, hf⟩ | ⟨e, rest, u', N, hv, hr, hf, hu', hread⟩
        · rw [hf] at hmem
          exact absurd hmem List.not_mem_nil
        obtain ⟨hnil, rfl⟩ := filter_eraseIdx_of_singleton hq
          (P := fun v => decide (v.host = u.host)) (by simp) hf
        have hv' : st'.views u.host = e :: rest := hv
        have hnil' : st'.timers.filter (fun v => decide (v.host = u.host)) = [] := hnil
        have hgrid : nextTimer Int.floor p.tick ((w.clock u.host).read u.time)
            = ((⌊e.reading / p.tick⌋ + 1 + ((N + 1 : ℕ) : ℤ) : ℤ) : ℝ) * p.tick := by
          rw [hread, nextTimer_grid htick]
          push_cast
          ring
        have hgt : (w.clock u.host).read u.time
            < nextTimer Int.floor p.tick ((w.clock u.host).read u.time) := nextTimer_gt htick
        obtain ⟨v, hvt⟩ : ∃ v, (w.clock u.host).timeAt
            (nextTimer Int.floor p.tick ((w.clock u.host).read u.time)) = some v := by
          unfold Clock.timeAt
          rw [dite_eq_left (hsurj u.host _)]
          exact ⟨_, rfl⟩
        rw [hv', hnil']
        refine Or.inr ⟨e, rest ++ [⟨(w.clock u.host).read u.time, .timer⟩], ⟨v, u.host⟩, N + 1, rfl,
          ?_, ?_, rfl, ?_⟩
        · rw [hv] at hr
          have : timerEventReadings (e :: rest ++ [⟨(w.clock u.host).read u.time, .timer⟩])
              = timerEventReadings (e :: rest) ++ [(w.clock u.host).read u.time] := by
            unfold timerEventReadings
            rw [List.filterMap_append]
            rfl
          rw [this, hr, hread, List.range_succ, List.map_append]
          rfl
        · simp [hgt, hvt]
        · rw [Clock.read_timeAt hvt, hgrid]
      · rw [Function.update_of_ne hh]
        have hnew : (([nextTimer Int.floor p.tick ((w.clock u.host).read u.time)] :
            List ℝ).filterMap fun c => if (w.clock u.host).read u.time < c then
              ((w.clock u.host).timeAt c).map fun v => (⟨v, u.host⟩ : Unisono.Spec.Timer H)
              else none).filter (fun v => decide (v.host = h)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro v hv
          obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 hv
          split_ifs at hc
          obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hc
          simpa using fun h' : u.host = h => hh h'.symm
        rw [hnew, List.append_nil]
        have herase : st'.timers.filter (fun v => decide (v.host = h))
            = st.timers.filter fun v => decide (v.host = h) :=
          filter_eraseIdx_of_false hq (by simpa using fun h' : u.host = h => hh h'.symm)
        rw [herase]
        exact ih h

end TimerGrid

/-! ## The observations of the probes -/

section ProbeSound

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Every event of a view was handled at the time of an earlier step, so its reading is at most that
of the host's clock at the time of the present step. -/
theorem coded_view_reading_le {Msg' : Type} (σ : CodedSolution H R Msg') (w : World H R)
    (lookahead : ℕ+) (n : ℕ) (h : H) {e : Event H R (Msg' × CodedSend)}
    (he : e ∈ (σ.states w lookahead n).views h) :
    e.reading ≤ (w.clock h).read (σ.eventTime w lookahead n) := by
  have key : ∀ n, ∀ e ∈ (σ.states w lookahead n).views h,
      ∃ k < n, e.reading = (w.clock h).read (σ.eventTime w lookahead k) := by
    intro n
    induction n with
    | zero => exact fun e he => absurd he List.not_mem_nil
    | succ n ih =>
      intro e he
      have hupd : ∀ (st : CodedState H R Msg') (h₀ : H) (obs : Observation H R (Msg' × CodedSend)),
          e ∈ (st.handle σ w lookahead h₀ (σ.eventTime w lookahead n) obs).views h →
          st.views = (σ.states w lookahead n).views →
          ∃ k < n + 1, e.reading = (w.clock h).read (σ.eventTime w lookahead k) := by
        intro st h₀ obs hmem hst
        rw [coded_handle_views, hst] at hmem
        by_cases hh : h = h₀
        · subst hh
          rw [Function.update_self] at hmem
          rcases List.mem_append.1 hmem with hmem | hmem
          · obtain ⟨k, hk, hr⟩ := ih e hmem
            exact ⟨k, by omega, hr⟩
          · rw [List.mem_singleton.1 hmem]
            exact ⟨n, by omega, rfl⟩
        · rw [Function.update_of_ne hh] at hmem
          obtain ⟨k, hk, hr⟩ := ih e hmem
          exact ⟨k, by omega, hr⟩
      rcases coded_states_succ σ w lookahead n with
        ⟨b, -, -, hs⟩ | ⟨r, b, -, -, hs⟩ | ⟨q, M, -, -, hs⟩ | ⟨q, u, -, -, hs⟩ <;> rw [hs] at he
      · exact hupd _ _ _ he rfl
      · exact hupd _ _ _ he rfl
      · exact hupd _ _ _ he rfl
      · exact hupd _ _ _ he rfl
  obtain ⟨k, hk, hr⟩ := key n e he
  rw [hr]
  exact (w.clock h).strictMono.monotone (σ.eventTime_mono w lookahead hk.le)

variable {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- **An exchange of a draw whose reply is sent later** (`Draw.replyExchange`): host `i` sends its
`q`-th message to host `j` at `s`, and `j` sends its `q'`-th message to `i` at `u`. -/
def Draw.replyExchange (d : Draw H R) (f : Member m) (i j : H) (s : ℝ) (q : ℕ) (u : ℝ) (q' : ℕ) :
    ProbeExchange :=
  ⟨s, d.reaches f i j s q - s, u, d.reaches f j i u q' - u⟩

omit [DecidableEq H] in
/-- Both messages of such an exchange of a shaped draw take at least the least delays. -/
theorem Draw.replyExchange_least (hd : d.Shaped f) (i j : H) (s : ℝ) (q : ℕ) (u : ℝ) (q' : ℕ) :
    Draw.leastDelay d f i j ≤ (Draw.replyExchange d f i j s q u q').fwd
      ∧ Draw.leastDelay d f j i ≤ (Draw.replyExchange d f i j s q u q').bwd :=
  ⟨Draw.leastDelay_le_reaches_sub hd i j s q, Draw.leastDelay_le_reaches_sub hd j i u q'⟩

/-- What a message in transit of the run means in the draw: it goes to another host; a ping carries
the reading of its origin when it was sent; a pong carries the stamps of a ping that its origin
had handled when it sent the pong, and the reading of its origin then. -/
private def MsgSound (f : Member m) (d : Draw H R) (w : World H R)
    (M : InFlight H (Msg H R ℝ × CodedSend)) : Prop :=
  M.origin ≠ M.destination
    ∧ (∀ t1, M.contents.1 = .ping t1 → ∃ s q, t1 = (w.clock M.origin).read s
      ∧ M.reached = d.reaches f M.origin M.destination s q
      ∧ M.arrival = d.observed f M.origin M.destination s q)
    ∧ ∀ t1 t2 t3, M.contents.1 = .pong t1 t2 t3 → ∃ s q u q', t1 = (w.clock M.destination).read s
      ∧ t2 = (w.clock M.origin).read (d.reaches f M.destination M.origin s q)
      ∧ d.observed f M.destination M.origin s q ≤ u
      ∧ t3 = (w.clock M.origin).read u
      ∧ M.reached = d.reaches f M.origin M.destination u q'
      ∧ M.arrival = d.observed f M.origin M.destination u q'

/-- **What the arrival of a ping or of a pong means in the draw** (`PongSound`): a ping that host
`h` handles carries the reading of its origin when it was sent, and is stamped and handled when
the draw says; the four stamps of a pong that `h` handles are those of an exchange of the draw
whose reply was sent after the ping was handled, with some send times and some message numbers,
and the pong is handled when the draw says. -/
def PongSound (f : Member m) (d : Draw H R) (w : World H R) (h : H)
    (e : Event H R (Msg H R ℝ × CodedSend)) : Prop :=
  ∀ o c fr stamp, e.observation = .received o c fr stamp → o ≠ h
    ∧ (∀ t1, c.1 = .ping t1 → ∃ s q, t1 = (w.clock o).read s
      ∧ stamp = (w.clock h).read (d.reaches f o h s q)
      ∧ e.reading = (w.clock h).read (d.observed f o h s q))
    ∧ ∀ t1 t2 t3, c.1 = .pong t1 t2 t3 → ∃ s q u q', t1 = (w.clock h).read s
      ∧ t2 = (w.clock o).read (d.reaches f h o s q)
      ∧ d.observed f h o s q ≤ u
      ∧ t3 = (w.clock o).read u
      ∧ stamp = (w.clock h).read (d.reaches f o h u q')
      ∧ e.reading = (w.clock h).read (d.observed f o h u q')

omit [DecidableEq H] in
private theorem delivery_some {i j : H} {s a : Time} {q : ℕ} (h : d.delivery f i j s q = some a) :
    a = d.observed f i j s q := by
  classical
  unfold Draw.delivery at h
  split_ifs at h
  exact (Option.some.inj h).symm

private theorem sound_handle (hB : Builds m f d w) {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    {lookahead : ℕ+} {st : CodedState H R (Msg H R ℝ)} {h : H} {t : Time}
    {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hfl : ∀ M ∈ st.inFlight, MsgSound f d w M)
    (hv : ∀ h, ∀ e ∈ st.views h, PongSound f d w h e)
    (he : PongSound f d w h ⟨(w.clock h).read t, obs⟩)
    (hle : ∀ e ∈ st.views h, e.reading ≤ (w.clock h).read t) :
    (∀ M ∈ (st.handle (adaptiveCodedSolution cfg p) w lookahead h t obs).inFlight,
        MsgSound f d w M)
      ∧ ∀ h', ∀ e ∈ (st.handle (adaptiveCodedSolution cfg p) w lookahead h t obs).views h',
        PongSound f d w h' e := by
  constructor
  · intro M hM
    rcases coded_mem_handle_inFlight _ w lookahead st h t obs hM with
      hM | ⟨s, hs, q, ho, hd, hc, ha, hr⟩
    · exact hfl M hM
    · rw [adaptiveCodedSolution_append] at hs
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hs
      dsimp only at hd hc ha hr
      have hspec := stepHost_send_spec Nat.floor Int.floor cfg p h _
        (toHostEvent ⟨(w.clock h).read t, obs⟩) (fun o c' b' s' hobs => by
          cases hob : obs with
          | handed frames reported => simp [toHostEvent, toObs, hob] at hobs
          | asked r outputs reported => simp [toHostEvent, toObs, hob] at hobs
          | timer => simp [toHostEvent, toObs, hob] at hobs
          | received o' c'' fr stamp =>
            simp only [toHostEvent, toObs, hob, Obs.received.injEq] at hobs
            rw [← hobs.1]
            exact (he o' c'' fr stamp hob).1) hcm
      obtain ⟨hne, hpg, hpo⟩ := hspec
      rw [hB.deliver] at ha
      rw [hB.reach] at hr
      have harr := delivery_some ha
      refine ⟨by rw [ho, hd]; exact hne.symm, fun t1 h1 => ?_, fun t1 t2 t3 h1 => ?_⟩
      · rw [hc] at h1
        obtain ⟨-, ht1⟩ := hpg t1 h1
        exact ⟨t, q, by rw [ht1, ho]; rfl, by rw [hr, ho, hd], by rw [harr, ho, hd]⟩
      · rw [hc] at h1
        obtain ⟨-, ht3, hpend⟩ := hpo t1 t2 t3 h1
        obtain ⟨e₀, he₀, br, hobs⟩ := mem_runHost_pend _ _ _ _ _ _ hpend
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he₀
        cases hob : e'.observation with
        | handed frames reported => simp [toHostEvent, toObs, hob] at hobs
        | asked r outputs reported => simp [toHostEvent, toObs, hob] at hobs
        | timer => simp [toHostEvent, toObs, hob] at hobs
        | received o' c'' fr stamp =>
          simp only [toHostEvent, toObs, hob, Obs.received.injEq] at hobs
          obtain ⟨ho', hc'', -, hst⟩ := hobs
          obtain ⟨s₀, q₀, h2, h3, h4⟩ := ((hv h e' he') o' c'' fr stamp hob).2.1 t1 hc''
          rw [ho'] at h2 h3 h4
          have h5 : d.observed f c.1 h s₀ q₀ ≤ t :=
            (w.clock h).strictMono.le_iff_le.1 (h4 ▸ hle e' he')
          refine ⟨s₀, q₀, t, q, by rw [hd]; exact h2, ?_, ?_, ?_, ?_, ?_⟩
          · rw [ho, hd, ← hst]; exact h3
          · rw [ho, hd]; exact h5
          · rw [ho]; exact ht3
          · rw [hr, ho, hd]
          · rw [harr, ho, hd]
  · intro h' e' he'
    rw [coded_handle_views] at he'
    by_cases hh : h' = h
    · subst hh
      rw [Function.update_self] at he'
      rcases List.mem_append.1 he' with he' | he'
      · exact hv _ e' he'
      · rw [List.mem_singleton.1 he']
        exact he
    · rw [Function.update_of_ne hh] at he'
      exact hv h' e' he'

/-- **The pings and the pongs of the run are messages of the draw** (`algo_pong_sound`). In a world
built from a draw, at every state of the run of the algorithm, every ping that a host has handled
carries the reading of its origin when it was sent, and every pong carries the stamps of an
exchange of the draw, with the message numbers of the run (`PongSound`). -/
theorem algo_pong_sound (hB : Builds m f d w) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (lookahead : ℕ+) (n : ℕ) (h : H) {e : Event H R (Msg H R ℝ × CodedSend)}
    (he : e ∈ ((adaptiveCodedSolution cfg p).states w lookahead n).views h) :
    PongSound f d w h e := by
  have key : ∀ n, (∀ M ∈ ((adaptiveCodedSolution cfg p).states w lookahead n).inFlight,
      MsgSound f d w M) ∧ ∀ h, ∀ e ∈ ((adaptiveCodedSolution cfg p).states w lookahead n).views h,
        PongSound f d w h e := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun M hM => absurd hM List.not_mem_nil, fun h e he => absurd he List.not_mem_nil⟩
    | succ n ih =>
      obtain ⟨hfl, hv⟩ := ih
      rcases coded_states_succ (adaptiveCodedSolution cfg p) w lookahead n with
        ⟨b, -, -, hs⟩ | ⟨r, b, -, -, hs⟩ | ⟨q, M, hq, ht, hs⟩ | ⟨q, u, -, -, hs⟩ <;> rw [hs]
      · exact sound_handle (lookahead := lookahead) hB hfl hv
          (fun o c fr stamp hobs => by simp at hobs)
          (fun e he => coded_view_reading_le _ w lookahead n _ he)
      · exact sound_handle (lookahead := lookahead) hB hfl hv
          (fun o c fr stamp hobs => by simp at hobs)
          (fun e he => coded_view_reading_le _ w lookahead n _ he)
      · have hM : MsgSound f d w M := hfl M (List.mem_of_getElem? hq)
        obtain ⟨hne, hpi, hpo⟩ := hM
        have hle : ∀ e ∈ ((adaptiveCodedSolution cfg p).states w lookahead n).views
            M.destination, e.reading ≤ (w.clock M.destination).read M.arrival := fun e he =>
          ht ▸ coded_view_reading_le _ w lookahead n _ he
        rw [ht]
        refine sound_handle (lookahead := lookahead) hB
          (fun M' hM' => hfl M' (List.mem_of_mem_eraseIdx hM')) hv ?_ hle
        intro o c fr stamp hobs
        simp only [Observation.received.injEq] at hobs
        obtain ⟨rfl, rfl, -, rfl⟩ := hobs
        refine ⟨hne, fun t1 h1 => ?_, fun t1 t2 t3 h1 => ?_⟩
        · obtain ⟨s, q, e1, e2, e3⟩ := hpi t1 h1
          exact ⟨s, q, e1, by rw [e2], by rw [e3]⟩
        · obtain ⟨s, q, u, q', e1, e2, e3, e4, e5, e6⟩ := hpo t1 t2 t3 h1
          exact ⟨s, q, u, q', e1, e2, e3, e4, by rw [e5], by rw [e6]⟩
      · exact sound_handle (lookahead := lookahead) hB hfl hv
          (fun o c fr stamp hobs => by simp at hobs)
          (fun e he => coded_view_reading_le _ w lookahead n _ he)
  exact (key n).2 h e he

/-- An observation that a host keeps of a peer comes from a pong that it handled. -/
theorem mem_runHost_probes {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (view : List (HostEvent H R K)) {j : H} {x : EdgeObs K}
    (hx : x ∈ (runHost toNat floorInt cfg p h view).probes j) :
    ∃ e ∈ view, ∃ t1 t2 t3 br stamp, e.obs = .received j (.pong t1 t2 t3) br stamp
      ∧ x = ⟨t1, t2, t3, stamp⟩ := by
  have hpong : ∀ (st : HostState H R K) (origin : H) (now : K) (y : EdgeObs K),
      x ∈ (receivePong cfg p h origin st now y).1.probes j →
      x ∈ st.probes j ∨ (j = origin ∧ x = y) := by
    intro st origin now y hy
    have hpr : (receivePong cfg p h origin st now y).1.probes = Function.update st.probes origin
        (((st.probes origin ++ [y]).filter fun z => decide (now - p.adaptTime ≤ z.sendTime)).drop
          (((st.probes origin ++ [y]).filter
            fun z => decide (now - p.adaptTime ≤ z.sendTime)).length - p.probeCap)) := by
      unfold receivePong
      dsimp only
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]
        split <;> rfl
      · rw [ite_eq_right hs]
    rw [hpr] at hy
    by_cases hj : j = origin
    · subst hj
      rw [Function.update_self] at hy
      rcases List.mem_append.1 (List.mem_of_mem_filter (List.mem_of_mem_drop hy)) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨rfl, List.mem_singleton.1 h1⟩
    · rw [Function.update_of_ne hj] at hy
      exact Or.inl hy
  have hstep : ∀ (st : HostState H R K) (e : HostEvent H R K),
      x ∈ (stepHost toNat floorInt cfg p h st e).1.probes j →
      x ∈ st.probes j ∨ ∃ t1 t2 t3 br stamp, e.obs = .received j (.pong t1 t2 t3) br stamp
        ∧ x = ⟨t1, t2, t3, stamp⟩ := by
    intro st e hst
    have hst' : x ∈ (handlerOutcome toNat cfg p h (initState st e) e).state.probes j := hst
    by_cases hp : ∃ o t1 t2 t3 br s, e.obs = .received o (.pong t1 t2 t3) br s
    · obtain ⟨o, t1, t2, t3, br, s, hob⟩ := hp
      have hout : handlerOutcome toNat cfg p h (initState st e) e
          = stepReceived toNat cfg p h (initState st e) e.reading o (.pong t1 t2 t3) br s := by
        unfold handlerOutcome; rw [hob]
      rw [hout] at hst'
      rcases hpong _ o e.reading ⟨t1, t2, t3, s⟩ hst' with h1 | ⟨rfl, h1⟩
      · left
        rw [← (initState_keeps st e).2.2]
        exact h1
      · exact Or.inr ⟨t1, t2, t3, br, s, hob, h1⟩
    · left
      rw [(handlerOutcome_keeps toNat cfg p h (initState st e) e).2.2
        fun o t1 t2 t3 br s hob => hp ⟨o, t1, t2, t3, br, s, hob⟩] at hst'
      rw [← (initState_keeps st e).2.2]
      exact hst'
  induction view using List.reverseRecOn with
  | nil => exact absurd hx List.not_mem_nil
  | append_singleton v e ih =>
    have hrun : runHost toNat floorInt cfg p h (v ++ [e])
        = (stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h v) e).1 := by
      unfold runHost
      rw [runHostStep_append]
      rfl
    rw [hrun] at hx
    rcases hstep _ e hx with h1 | h1
    · obtain ⟨e', he', hrest⟩ := ih h1
      exact ⟨e', List.mem_append_left _ he', hrest⟩
    · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), h1⟩

/-- A list whose members are all images under `g` of elements with a property is the image of a
list of such elements. -/
private theorem exists_map_eq {α β : Type*} {g : α → β} {P : α → Prop} {l : List β}
    (h : ∀ x ∈ l, ∃ y, P y ∧ x = g y) : ∃ w : List α, l = w.map g ∧ ∀ y ∈ w, P y := by
  induction l with
  | nil => exact ⟨[], rfl, fun y hy => absurd hy List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨y, hy, rfl⟩ := h a List.mem_cons_self
    obtain ⟨w, rfl, hw⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨y :: w, rfl, fun z hz => (List.mem_cons.1 hz).elim (fun h => h ▸ hy) (hw z)⟩

/-- **The observations that a host keeps are exchanges of the draw** (`algo_probes_sound`). In a
world built from a draw, at step `n` of the run of the algorithm, the observations that host `i`
keeps of host `j` are the stamps of ping-pong exchanges of the draw between them, complete by the
time of the step. -/
theorem algo_probes_sound (hB : Builds m f d w) (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (lookahead : ℕ+) (n : ℕ) (i j : H) :
    ∃ l : List ProbeExchange,
      (runHost Nat.floor Int.floor cfg p i
          ((((adaptiveCodedSolution cfg p).states w lookahead n).views i).map toHostEvent)).probes j
        = l.map (probeToEdgeObs (w.clock i) (w.clock j))
      ∧ ∀ x ∈ l, (∃ s q u q', x = Draw.replyExchange d f i j s q u q'
          ∧ d.observed f i j s q ≤ u)
        ∧ x.sendJ + x.bwd ≤ (adaptiveCodedSolution cfg p).eventTime w lookahead n := by
  refine exists_map_eq (P := fun x => (∃ s q u q', x = Draw.replyExchange d f i j s q u q'
      ∧ d.observed f i j s q ≤ u)
    ∧ x.sendJ + x.bwd ≤ (adaptiveCodedSolution cfg p).eventTime w lookahead n) fun x hx => ?_
  obtain ⟨e', he', t1, t2, t3, br, stamp, hobs, rfl⟩ := mem_runHost_probes _ _ _ _ _ _ hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  have hle := coded_view_reading_le _ w lookahead n i he
  have hs := algo_pong_sound hB cfg p lookahead n i he
  cases hob : e.observation with
  | handed frames reported => simp [toHostEvent, toObs, hob] at hobs
  | asked r outputs reported => simp [toHostEvent, toObs, hob] at hobs
  | timer => simp [toHostEvent, toObs, hob] at hobs
  | received o c fr st =>
    simp only [toHostEvent, toObs, hob, Obs.received.injEq] at hobs
    obtain ⟨rfl, hc, -, rfl⟩ := hobs
    obtain ⟨-, -, hp⟩ := hs o c fr st hob
    obtain ⟨s, q, u, q', e1, e2, e3, e4, e5, e6⟩ := hp t1 t2 t3 hc
    have hb : u + (d.reaches f o i u q' - u) = d.reaches f o i u q' := by ring
    refine ⟨Draw.replyExchange d f i o s q u q', ⟨⟨s, q, u, q', rfl, e3⟩, ?_⟩, ?_⟩
    · have hobs : d.reaches f o i u q' ≤ d.observed f o i u q' := by
        unfold Draw.observed
        exact le_add_of_nonneg_right (backlog_nonneg _ _)
      have : d.observed f o i u q'
          ≤ (adaptiveCodedSolution cfg p).eventTime w lookahead n := by
        rw [e6] at hle
        exact (w.clock i).strictMono.le_iff_le.1 hle
      show u + (d.reaches f o i u q' - u) ≤ _
      rw [hb]
      exact hobs.trans this
    · have ha : s + (d.reaches f i o s q - s) = d.reaches f i o s q := by ring
      simp only [probeToEdgeObs, Draw.replyExchange, ha, hb, e1, e2, e4, e5]

end ProbeSound

/-! ## The probe lane -/

section ProbeLane

variable {H : Type} {R : ℕ} {K : Type} [DecidableEq H] [Field K] [LinearOrder K]

/-- The gate changes the log of a lane and a destination only by candidates of that lane and
destination: the new log is a sublist of the old one followed by their entries. -/
private theorem gate_log_sublist (budget : Lane → ℕ × ℕ) (cost : Option (ℕ × ℕ) → ℕ)
    (window now : K) (l : Lane) (d : H) :
    ∀ (cands : List (H × Msg H R K × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ))),
      ((cands.foldl (gateStep budget cost window now) acc).1 l d).Sublist
        (acc.1 l d ++ (cands.filter fun c => decide (c.2.1.lane = l ∧ c.1 = d)).map
          fun c => (now, cost c.2.2))
  | [], acc => by simp
  | c :: cands, acc => by
    refine (gate_log_sublist budget cost window now l d cands _).trans ?_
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

/-- A candidate that no candidate of the same lane and destination precedes passes the gate when the
log of its lane and destination has room. -/
private theorem gate_passes (budget : Lane → ℕ × ℕ) (cost : Option (ℕ × ℕ) → ℕ) (window now : K)
    (log : Lane → H → List (K × ℕ)) (pre post : List (H × Msg H R K × Option (ℕ × ℕ)))
    (c : H × Msg H R K × Option (ℕ × ℕ))
    (hpre : ∀ x ∈ pre, ¬ (x.2.1.lane = c.2.1.lane ∧ x.1 = c.1))
    (hroom : ((log c.2.1.lane c.1).filter fun e => decide (now - e.1 ≤ window)).length + 1
        ≤ (budget c.2.1.lane).1
      ∧ (((log c.2.1.lane c.1).filter fun e => decide (now - e.1 ≤ window)).map Prod.snd).sum
        + cost c.2.2 ≤ (budget c.2.1.lane).2) :
    c ∈ (gateSends budget cost window now log (pre ++ c :: post)).2 := by
  have hkeep : ∀ (cands : List (H × Msg H R K × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ))),
      c ∈ acc.2 → c ∈ (cands.foldl (gateStep budget cost window now) acc).2 := by
    intro cands
    induction cands with
    | nil => exact fun acc h => h
    | cons x xs ih =>
      intro acc h
      refine ih _ ?_
      rcases gateStep_snd budget cost window now acc x with hx | hx <;> rw [hx]
      · exact List.mem_append_left _ h
      · exact h
  have hlog : ∀ (cands : List (H × Msg H R K × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ))),
      (∀ x ∈ cands, ¬ (x.2.1.lane = c.2.1.lane ∧ x.1 = c.1)) →
      (cands.foldl (gateStep budget cost window now) acc).1 c.2.1.lane c.1
        = acc.1 c.2.1.lane c.1 := by
    intro cands
    induction cands with
    | nil => exact fun acc _ => rfl
    | cons x xs ih =>
      intro acc h
      rw [List.foldl_cons, ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
      have hx := h x List.mem_cons_self
      have hne : ∀ new : List (K × ℕ), Function.update acc.1 x.2.1.lane
          (Function.update (acc.1 x.2.1.lane) x.1 new) c.2.1.lane c.1
          = acc.1 c.2.1.lane c.1 := by
        intro new
        by_cases hl : c.2.1.lane = x.2.1.lane
        · rw [hl, Function.update_self, Function.update_of_ne fun h => hx ⟨hl.symm, h.symm⟩]
        · rw [Function.update_of_ne hl]
      simp only [gateStep]
      split_ifs <;> simp only [hne]
  unfold gateSends
  rw [List.foldl_append, List.foldl_cons]
  refine hkeep post _ ?_
  simp only [gateStep, hlog pre (log, []) hpre]
  rw [ite_eq_left hroom]
  exact List.mem_append_right _ (List.mem_singleton_self c)

/-- **The events at which a host uses its dedicated `.ping` lane** (`timerObsReadings`): the
readings of its timer events, in order (zero dependence on incoming network traffic). -/
def timerObsReadings (view : List (HostEvent H R K)) : List K :=
  view.filterMap fun e => match e.obs with
    | .timer => some e.reading
    | _ => none

/-- The candidates of an event for the gate. -/
private def eventCands (toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (e : HostEvent H R K) : List (H × Msg H R K × Option (ℕ × ℕ)) :=
  ((if h = cfg.sender then (handlerOutcome toNat cfg p h st e).audio else []).map
      fun a => (a.1, a.2.1, some a.2.2))
    ++ (handlerOutcome toNat cfg p h st e).ctrl.map fun c => (c.1, c.2, none)

private theorem stepHost_eq_gate (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) (e : HostEvent H R K) :
    (stepHost toNat floorInt cfg p h st e).1.log
        = (gateSends (laneBudget cfg p) (fun s => if s.isSome then cfg.capBlock else 0)
          cfg.rateBound e.reading st.log (eventCands toNat cfg p h (initState st e) e)).1
      ∧ (stepHost toNat floorInt cfg p h st e).2.sends
        = (gateSends (laneBudget cfg p) (fun s => if s.isSome then cfg.capBlock else 0)
          cfg.rateBound e.reading st.log (eventCands toNat cfg p h (initState st e) e)).2 := by
  have hlog : (handlerOutcome toNat cfg p h (initState st e) e).state.log = st.log :=
    (handlerOutcome_keeps toNat cfg p h _ e).2.1.trans (initState_keeps st e).2.1
  rw [← hlog]
  exact ⟨rfl, rfl⟩

/-- The candidates of a timer event: a ping to every peer, and non-ping control messages. -/
private theorem eventCands_timer (toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    (h : H) (st : HostState H R K) {e : HostEvent H R K} (ho : e.obs = .timer) :
    ∃ more : List (H × Msg H R K), (∀ x ∈ more, x.2.lane ≠ .ping)
      ∧ eventCands toNat cfg p h st e
        = ((cfg.peers h).map (fun d => (d, Msg.ping e.reading)) ++ more).map
          fun c : H × Msg H R K => ((c.1, c.2, none) : H × Msg H R K × Option (ℕ × ℕ)) := by
  have hout : handlerOutcome toNat cfg p h st e = stepTimer cfg p h st e.reading := by
    unfold handlerOutcome; rw [ho]
  unfold eventCands
  rw [hout, stepTimer_audio, ite_self, List.map_nil, List.nil_append]
  unfold stepTimer
  dsimp only
  have hpong : ∀ x ∈ (cfg.peers h).filterMap (fun d =>
      (st.pend d).map fun y => ((d, Msg.pong y.1 y.2 e.reading) : H × Msg H R K)),
      x.2.lane ≠ .ping := by
    intro x hx
    obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hx
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    simp [Msg.lane]
  by_cases hs : h = cfg.sender
  · rw [ite_eq_left hs]
    refine ⟨_, fun x hx => ?_, by dsimp only; rw [List.append_assoc]⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      simp [Msg.lane]
    · exact hpong x hx
  · rw [ite_eq_right hs]
    refine ⟨_, fun x hx => ?_, by dsimp only; rw [List.append_assoc, List.append_assoc]⟩
    rcases List.mem_append.1 hx with hx | hx
    · by_cases hr : st.ready = true
      · rw [ite_eq_left hr] at hx
        obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hx
        by_cases hy' : y = cfg.sender
        · rw [ite_eq_left hy'] at hy; exact absurd hy (by simp)
        · rw [ite_eq_right hy'] at hy
          obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 hy
          simp [Msg.lane]
      · rw [ite_eq_right hr] at hx; exact absurd hx List.not_mem_nil
    · rcases List.mem_append.1 hx with hx | hx
      · rw [eq_of_mem_ite_nil hx]
        simp [Msg.lane]
      · exact hpong x hx

/-- The candidates of a timer event: control messages that are not pongs, and then a pong to
every peer of which the host holds a ping. -/
private theorem eventCands_timer_pong (toNat : K → ℕ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) {e : HostEvent H R K}
    (ho : e.obs = .timer) :
    ∃ pre : List (H × Msg H R K), (∀ x ∈ pre, x.2.lane ≠ .pong)
      ∧ eventCands toNat cfg p h st e
        = (pre ++ (cfg.peers h).filterMap fun d =>
            (st.pend d).map fun y => ((d, Msg.pong y.1 y.2 e.reading) : H × Msg H R K)).map
          fun c : H × Msg H R K => ((c.1, c.2, none) : H × Msg H R K × Option (ℕ × ℕ)) := by
  have hout : handlerOutcome toNat cfg p h st e = stepTimer cfg p h st e.reading := by
    unfold handlerOutcome; rw [ho]
  unfold eventCands
  rw [hout, stepTimer_audio, ite_self, List.map_nil, List.nil_append]
  unfold stepTimer
  dsimp only
  have hping : ∀ x ∈ (cfg.peers h).map (fun d => ((d, Msg.ping e.reading) : H × Msg H R K)),
      x.2.lane ≠ .pong := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    simp [Msg.lane]
  by_cases hs : h = cfg.sender
  · rw [ite_eq_left hs]
    refine ⟨_, fun x hx => ?_, rfl⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hping x hx
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      simp [Msg.lane]
  · rw [ite_eq_right hs]
    refine ⟨_, fun x hx => ?_, rfl⟩
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hping x hx
      · by_cases hr : st.ready = true
        · rw [ite_eq_left hr] at hx
          obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hx
          by_cases hy' : y = cfg.sender
          · rw [ite_eq_left hy'] at hy; exact absurd hy (by simp)
          · rw [ite_eq_right hy'] at hy
            obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 hy
            simp [Msg.lane]
        · rw [ite_eq_right hr] at hx; exact absurd hx List.not_mem_nil
    · rw [eq_of_mem_ite_nil hx]
      simp [Msg.lane]

private theorem eventCands_sendOk (toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    {h : H} (st : HostState H R K) (e : HostEvent H R K)
    (hne : ∀ o m b s, e.obs = .received o m b s → o ≠ h) :
    ∀ c ∈ eventCands toNat cfg p h st e, SendOk st.pend h e c.1 c.2.1 := by
  intro c hc
  unfold eventCands handlerOutcome at hc
  rcases List.mem_append.1 hc with hm | hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    by_cases hs : h = cfg.sender
    · rw [ite_eq_left hs] at ha
      cases ho : e.obs with
      | handed frames reported =>
        rw [ho] at ha; exact stepHanded_audio_ok cfg p hs _ e frames reported ha
      | asked r outputs reported => rw [ho] at ha; exact absurd ha List.not_mem_nil
      | received origin contents brought stamp =>
        rw [ho] at ha
        exact (stepReceived_ok toNat cfg p (hne _ _ _ _ ho) _ e contents brought stamp ho).1 a ha
      | timer =>
        rw [ho] at ha; dsimp only at ha; rw [stepTimer_audio] at ha
        exact absurd ha List.not_mem_nil
    · rw [ite_eq_right hs] at ha; exact absurd ha List.not_mem_nil
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    cases ho : e.obs with
    | handed frames reported => rw [ho] at ha; exact absurd ha List.not_mem_nil
    | asked r outputs reported => rw [ho] at ha; exact absurd ha List.not_mem_nil
    | received origin contents brought stamp =>
      rw [ho] at ha
      exact (stepReceived_ok toNat cfg p (hne _ _ _ _ ho) _ e contents brought stamp ho).2 a ha
    | timer =>
      rw [ho] at ha; exact stepTimer_ctrl_ok cfg p h _ e ho ha

/-- The candidates of the dedicated `.ping` lane: ONLY one ping at a timer event. -/
private theorem eventCands_pingLane (toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    {h : H} (st : HostState H R K) (e : HostEvent H R K)
    (hne : ∀ o m b s, e.obs = .received o m b s → o ≠ h) (d : H) :
    ((eventCands toNat cfg p h st e).filter
        fun c => decide (c.2.1.lane = .ping ∧ c.1 = d)).map (fun c => c.2.2) = []
      ∨ ((eventCands toNat cfg p h st e).filter
          fun c => decide (c.2.1.lane = .ping ∧ c.1 = d)).map (fun c => c.2.2) = [none]
        ∧ timerObsReadings [e] = [e.reading] := by
  have hok := eventCands_sendOk toNat cfg p st e hne
  by_cases hnil : (eventCands toNat cfg p h st e).filter
      (fun c => decide (c.2.1.lane = .ping ∧ c.1 = d)) = []
  · exact Or.inl (by rw [hnil]; rfl)
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hnil
  obtain ⟨hcm, hcp⟩ := List.mem_filter.1 hc
  obtain ⟨hl, hd⟩ := of_decide_eq_true hcp
  have ho : e.obs = .timer := by
    obtain ⟨-, h1, -⟩ := hok c hcm
    cases hm : c.2.1 with
    | ping t1 => exact (h1 t1 hm).1
    | pong _ _ _ => rw [hm] at hl; simp [Msg.lane] at hl
    | edgeReport _ _ => rw [hm] at hl; simp [Msg.lane] at hl
    | sync _ => rw [hm] at hl; simp [Msg.lane] at hl
    | audio _ _ _ _ fr _ => cases fr <;> (rw [hm] at hl; simp [Msg.lane] at hl)
    | feedback _ _ _ => rw [hm] at hl; simp [Msg.lane] at hl
  right
  refine ⟨?_, by simp [timerObsReadings, ho]⟩
  obtain ⟨more, hmore, hcands⟩ := eventCands_timer toNat cfg p h st ho
  have hnodup : (cfg.peers h).Nodup := (List.nodup_dedup _).filter _
  have hfil : ((eventCands toNat cfg p h st e).filter
      fun c => decide (c.2.1.lane = .ping ∧ c.1 = d)).map (fun c => c.2.2)
      = ((cfg.peers h).filter fun x => decide (x = d)).map
        fun _ => (none : Option (ℕ × ℕ)) := by
    rw [hcands, List.map_append, List.filter_append, List.filter_map, List.filter_map,
      List.filter_map]
    have h1 : more.filter ((fun c : H × Msg H R K × Option (ℕ × ℕ) =>
        decide (c.2.1.lane = .ping ∧ c.1 = d)) ∘ fun c => (c.1, c.2, none)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx hx'
      simp only [Function.comp_apply, decide_eq_true_eq] at hx'
      exact hmore x hx hx'.1
    rw [h1, List.map_nil, List.append_nil, List.map_map, List.map_map]
    congr 1
  have hmem : d ∈ cfg.peers h := by
    rw [hcands] at hcm
    obtain ⟨x, hx, hxc⟩ := List.mem_map.1 hcm
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; rw [← hd, ← hxc]; exact hy
    · rw [← hxc] at hl; exact absurd hl (hmore x hx)
  have hone : (cfg.peers h).filter (fun x => decide (x = d)) = [d] := by
    have := List.filter_beq (l := cfg.peers h) d
    rw [hnodup.count, ite_eq_left hmem] at this
    rw [← List.replicate_one, ← this]
    exact List.filter_congr fun x _ => by simp [beq_eq_decide]
  rw [hfil, hone]; rfl

omit [Field K] [LinearOrder K] in
/-- The pongs of a timer event to one host: at most one. -/
private theorem pongs_filter_length_le (cfg : ToldConfig H R K) (h d : H)
    (g : H → Option (H × Msg H R K)) (hg : ∀ x y, g x = some y → y.1 = x) :
    (((cfg.peers h).filterMap g).filter fun y => decide (y.1 = d)).length ≤ 1 := by
  have hnodup : (cfg.peers h).Nodup := (List.nodup_dedup _).filter _
  have h1 : ((cfg.peers h).filterMap g).filter (fun y => decide (y.1 = d))
      = ((cfg.peers h).filter fun x => decide (x = d)).filterMap g := by
    rw [List.filter_filterMap, List.filterMap_filter]
    congr 1
    funext x
    cases hx : g x with
    | none => simp
    | some y =>
      have := hg x y hx
      by_cases hd : x = d
      · have hy : y.1 = d := this.trans hd
        simp [hd, hy]
      · have hy : ¬ y.1 = d := fun h' => hd (this ▸ h')
        simp [hd, hy]
  rw [h1]
  refine (List.length_filterMap_le _ _).trans ?_
  have h2 : ((cfg.peers h).filter fun x => decide (x = d)).length = (cfg.peers h).count d := by
    rw [List.count_eq_length_filter]
    congr 1
  rw [h2]
  exact List.nodup_iff_count_le_one.1 hnodup d

/-- The candidates of the dedicated `.pong` lane: ONLY one pong at a timer event. -/
private theorem eventCands_pongLane (toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    {h : H} (st : HostState H R K) (e : HostEvent H R K)
    (hne : ∀ o m b s, e.obs = .received o m b s → o ≠ h) (d : H) :
    ((eventCands toNat cfg p h st e).filter
        fun c => decide (c.2.1.lane = .pong ∧ c.1 = d)).map (fun c => c.2.2) = []
      ∨ ((eventCands toNat cfg p h st e).filter
          fun c => decide (c.2.1.lane = .pong ∧ c.1 = d)).map (fun c => c.2.2) = [none]
        ∧ timerObsReadings [e] = [e.reading] := by
  have hok := eventCands_sendOk toNat cfg p st e hne
  by_cases hnil : (eventCands toNat cfg p h st e).filter
      (fun c => decide (c.2.1.lane = .pong ∧ c.1 = d)) = []
  · exact Or.inl (by rw [hnil]; rfl)
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hnil
  obtain ⟨hcm, hcp⟩ := List.mem_filter.1 hc
  obtain ⟨hl, hd⟩ := of_decide_eq_true hcp
  have ho : e.obs = .timer := by
    obtain ⟨-, -, h2⟩ := hok c hcm
    cases hm : c.2.1 with
    | pong t1 t2 t3 => exact (h2 t1 t2 t3 hm).1
    | ping _ => rw [hm] at hl; simp [Msg.lane] at hl
    | edgeReport _ _ => rw [hm] at hl; simp [Msg.lane] at hl
    | sync _ => rw [hm] at hl; simp [Msg.lane] at hl
    | audio _ _ _ _ fr _ => cases fr <;> (rw [hm] at hl; simp [Msg.lane] at hl)
    | feedback _ _ _ => rw [hm] at hl; simp [Msg.lane] at hl
  right
  refine ⟨?_, by simp [timerObsReadings, ho]⟩
  obtain ⟨pre, hpre, hcands⟩ := eventCands_timer_pong toNat cfg p h st ho
  set g : H → Option (H × Msg H R K) := fun x =>
    (st.pend x).map fun y => ((x, Msg.pong y.1 y.2 e.reading) : H × Msg H R K) with hg
  have hgx : ∀ x y, g x = some y → y.1 = x := fun x y hy => by
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    rfl
  have hfil : ((eventCands toNat cfg p h st e).filter
      fun c => decide (c.2.1.lane = .pong ∧ c.1 = d)).map (fun c => c.2.2)
      = ((((cfg.peers h).filterMap g).filter fun y => decide (y.1 = d)).map
        fun _ => (none : Option (ℕ × ℕ))) := by
    rw [hcands, List.map_append, List.filter_append, List.filter_map, List.filter_map]
    have h1 : pre.filter ((fun c : H × Msg H R K × Option (ℕ × ℕ) =>
        decide (c.2.1.lane = .pong ∧ c.1 = d)) ∘ fun c => (c.1, c.2, none)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx hx'
      simp only [Function.comp_apply, decide_eq_true_eq] at hx'
      exact hpre x hx hx'.1
    rw [h1, List.map_nil, List.nil_append, List.map_map]
    have h2 : ((cfg.peers h).filterMap g).filter ((fun c : H × Msg H R K × Option (ℕ × ℕ) =>
        decide (c.2.1.lane = .pong ∧ c.1 = d)) ∘ fun c => (c.1, c.2, none))
        = ((cfg.peers h).filterMap g).filter fun y => decide (y.1 = d) := by
      refine List.filter_congr fun y hy => ?_
      obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hy
      obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      simp [Msg.lane]
    rw [h2]
    rfl
  have hlen := pongs_filter_length_le cfg h d g hgx
  have hpos : (((cfg.peers h).filterMap g).filter fun y => decide (y.1 = d)) ≠ [] := by
    intro h0
    have h3 := hfil
    rw [h0] at h3
    exact hnil (List.map_eq_nil_iff.1 h3)
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.1
    (le_antisymm hlen (List.length_pos_iff.2 hpos))
  rw [hfil, hy]
  rfl

/-- **The `.ping` lane holds at most one entry per timer event** (`pingLog_sublist`). -/
theorem pingLog_sublist (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h d : H) :
    ∀ view : List (HostEvent H R K),
      (∀ e ∈ view, ∀ o m b s, e.obs = .received o m b s → o ≠ h) →
      ((runHost toNat floorInt cfg p h view).log .ping d).Sublist
        ((timerObsReadings view).map fun r => (r, 0)) := by
  intro view
  induction view using List.reverseRecOn with
  | nil => exact fun _ => List.Sublist.refl _
  | append_singleton v e ih =>
    intro hne
    have hrun : runHost toNat floorInt cfg p h (v ++ [e])
        = (stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h v) e).1 := by
      unfold runHost; rw [runHostStep_append]; rfl
    have hpr : timerObsReadings (v ++ [e]) = timerObsReadings v ++ timerObsReadings [e] := by
      unfold timerObsReadings; rw [List.filterMap_append]
    rw [hrun, (stepHost_eq_gate toNat floorInt cfg p h _ e).1, hpr, List.map_append]
    refine (gate_log_sublist _ _ _ _ .ping d _ _).trans (List.Sublist.append
      (ih fun e' he' => hne e' (List.mem_append_left _ he')) ?_)
    have hmap : ∀ l : List (H × Msg H R K × Option (ℕ × ℕ)),
        l.map (fun c => (e.reading, if c.2.2.isSome then cfg.capBlock else 0))
          = (l.map fun c => c.2.2).map
            fun s : Option (ℕ × ℕ) => (e.reading, if s.isSome then cfg.capBlock else 0) := by
      intro l; rw [List.map_map]; rfl
    rw [hmap]
    rcases eventCands_pingLane toNat cfg p (initState (runHost toNat floorInt cfg p h v) e) e
      (hne e (List.mem_append_right _ (List.mem_singleton_self e))) d with h1 | ⟨h1, h2⟩
    · rw [h1]; exact List.nil_sublist _
    · rw [h1, h2]; exact List.Sublist.refl _

/-- **The `.pong` lane holds at most one entry per timer event** (`pongLog_sublist`). -/
theorem pongLog_sublist (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h d : H) :
    ∀ view : List (HostEvent H R K),
      (∀ e ∈ view, ∀ o m b s, e.obs = .received o m b s → o ≠ h) →
      ((runHost toNat floorInt cfg p h view).log .pong d).Sublist
        ((timerObsReadings view).map fun r => (r, 0)) := by
  intro view
  induction view using List.reverseRecOn with
  | nil => exact fun _ => List.Sublist.refl _
  | append_singleton v e ih =>
    intro hne
    have hrun : runHost toNat floorInt cfg p h (v ++ [e])
        = (stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h v) e).1 := by
      unfold runHost; rw [runHostStep_append]; rfl
    have hpr : timerObsReadings (v ++ [e]) = timerObsReadings v ++ timerObsReadings [e] := by
      unfold timerObsReadings; rw [List.filterMap_append]
    rw [hrun, (stepHost_eq_gate toNat floorInt cfg p h _ e).1, hpr, List.map_append]
    refine (gate_log_sublist _ _ _ _ .pong d _ _).trans (List.Sublist.append
      (ih fun e' he' => hne e' (List.mem_append_left _ he')) ?_)
    have hmap : ∀ l : List (H × Msg H R K × Option (ℕ × ℕ)),
        l.map (fun c => (e.reading, if c.2.2.isSome then cfg.capBlock else 0))
          = (l.map fun c => c.2.2).map
            fun s : Option (ℕ × ℕ) => (e.reading, if s.isSome then cfg.capBlock else 0) := by
      intro l; rw [List.map_map]; rfl
    rw [hmap]
    rcases eventCands_pongLane toNat cfg p (initState (runHost toNat floorInt cfg p h v) e) e
      (hne e (List.mem_append_right _ (List.mem_singleton_self e))) d with h1 | ⟨h1, h2⟩
    · rw [h1]; exact List.nil_sublist _
    · rw [h1, h2]; exact List.Sublist.refl _

private theorem pingLane_room (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h d : H) {view : List (HostEvent H R K)}
    (hne : ∀ e ∈ view, ∀ o m b s, e.obs = .received o m b s → o ≠ h) {now : K}
    (hroom : ((timerObsReadings view).filter fun r => decide (now - r ≤ cfg.rateBound)).length + 1
      ≤ p.pingMsgs) :
    (((runHost toNat floorInt cfg p h view).log .ping d).filter
        fun e => decide (now - e.1 ≤ cfg.rateBound)).length + 1 ≤ (laneBudget cfg p .ping).1
      ∧ ((((runHost toNat floorInt cfg p h view).log .ping d).filter
          fun e => decide (now - e.1 ≤ cfg.rateBound)).map Prod.snd).sum + 0
        ≤ (laneBudget cfg p .ping).2 := by
  have hsub := (pingLog_sublist toNat floorInt cfg p h d view hne).filter
    (fun e => decide (now - e.1 ≤ cfg.rateBound))
  rw [List.filter_map] at hsub
  constructor
  · have hlen := hsub.length_le; rw [List.length_map] at hlen
    exact (Nat.add_le_add_right hlen 1).trans hroom
  · have hz : (((runHost toNat floorInt cfg p h view).log .ping d).filter
        fun e => decide (now - e.1 ≤ cfg.rateBound)).map Prod.snd
        = List.replicate (((runHost toNat floorInt cfg p h view).log .ping d).filter
          fun e => decide (now - e.1 ≤ cfg.rateBound)).length 0 := by
      rw [List.eq_replicate_iff]
      refine ⟨List.length_map _, fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 (hsub.subset hy)
      rfl
    rw [hz]; simp [laneBudget]

private theorem pongLane_room (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h d : H) {view : List (HostEvent H R K)}
    (hne : ∀ e ∈ view, ∀ o m b s, e.obs = .received o m b s → o ≠ h) {now : K}
    (hroom : ((timerObsReadings view).filter fun r => decide (now - r ≤ cfg.rateBound)).length + 1
      ≤ p.pongMsgs) :
    (((runHost toNat floorInt cfg p h view).log .pong d).filter
        fun e => decide (now - e.1 ≤ cfg.rateBound)).length + 1 ≤ (laneBudget cfg p .pong).1
      ∧ ((((runHost toNat floorInt cfg p h view).log .pong d).filter
          fun e => decide (now - e.1 ≤ cfg.rateBound)).map Prod.snd).sum + 0
        ≤ (laneBudget cfg p .pong).2 := by
  have hsub := (pongLog_sublist toNat floorInt cfg p h d view hne).filter
    (fun e => decide (now - e.1 ≤ cfg.rateBound))
  rw [List.filter_map] at hsub
  constructor
  · have hlen := hsub.length_le; rw [List.length_map] at hlen
    exact (Nat.add_le_add_right hlen 1).trans hroom
  · have hz : (((runHost toNat floorInt cfg p h view).log .pong d).filter
        fun e => decide (now - e.1 ≤ cfg.rateBound)).map Prod.snd
        = List.replicate (((runHost toNat floorInt cfg p h view).log .pong d).filter
          fun e => decide (now - e.1 ≤ cfg.rateBound)).length 0 := by
      rw [List.eq_replicate_iff]
      refine ⟨List.length_map _, fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 (hsub.subset hy)
      rfl
    rw [hz]; simp [laneBudget]

/-- **A timer event pings every peer on the dedicated `.ping` lane** (`stepHost_ping_sent`):
requires only at most `pingMsgs - 1` timer events in the last window (zero network dependence). -/
theorem stepHost_ping_sent (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) {view : List (HostEvent H R K)}
    (hne : ∀ e ∈ view, ∀ o m b s, e.obs = .received o m b s → o ≠ h) {e : HostEvent H R K}
    (ho : e.obs = .timer) {d : H} (hd : d ∈ cfg.peers h)
    (hroom : ((timerObsReadings view).filter
      fun r => decide (e.reading - r ≤ cfg.rateBound)).length + 1 ≤ p.pingMsgs) :
    (d, Msg.ping e.reading, none)
      ∈ (stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h view) e).2.sends := by
  rw [(stepHost_eq_gate toNat floorInt cfg p h _ e).2]
  obtain ⟨more, -, hcands⟩ := eventCands_timer toNat cfg p h
    (initState (runHost toNat floorInt cfg p h view) e) ho
  obtain ⟨l₁, l₂, hl, hl₁⟩ := List.eq_append_cons_of_mem hd
  rw [hcands, hl, List.map_append, List.map_append, List.map_append, List.map_cons, List.map_cons,
    List.append_assoc, List.cons_append]
  refine gate_passes _ _ _ _ _ _ _ (d, Msg.ping e.reading, none) (fun x hx => ?_)
    (pingLane_room toNat floorInt cfg p h d hne hroom)
  rw [List.map_map] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  intro h'
  have hyd : y = d := h'.2
  exact hl₁ (hyd ▸ hy)

/-- **A timer event answers the newest ping of every peer on the dedicated `.pong` lane**
(`stepHost_pong_sent`): requires only at most `pongMsgs - 1` timer events in the last window. -/
theorem stepHost_pong_sent (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) {view : List (HostEvent H R K)}
    (hne : ∀ e ∈ view, ∀ o m b s, e.obs = .received o m b s → o ≠ h) {e : HostEvent H R K}
    (ho : e.obs = .timer) {d : H} (hd : d ∈ cfg.peers h) {t1 t2 : K}
    (hpend : (runHost toNat floorInt cfg p h view).pend d = some (t1, t2))
    (hroom : ((timerObsReadings view).filter
      fun r => decide (e.reading - r ≤ cfg.rateBound)).length + 1 ≤ p.pongMsgs) :
    (d, Msg.pong t1 t2 e.reading, none)
      ∈ (stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h view) e).2.sends := by
  rw [(stepHost_eq_gate toNat floorInt cfg p h _ e).2]
  obtain ⟨pre, hpre, hcands⟩ := eventCands_timer_pong toNat cfg p h
    (initState (runHost toNat floorInt cfg p h view) e) ho
  obtain ⟨l₁, l₂, hl, hl₁⟩ := List.eq_append_cons_of_mem hd
  have hpd : (initState (runHost toNat floorInt cfg p h view) e).pend d = some (t1, t2) := by
    rw [initState_pend]; exact hpend
  rw [hcands, hl, List.filterMap_append, List.filterMap_cons_some (by rw [hpd]; rfl),
    ← List.append_assoc, List.map_append, List.map_cons]
  refine gate_passes _ _ _ _ _ _ _ (d, Msg.pong t1 t2 e.reading, none) (fun x hx => ?_)
    (pongLane_room toNat floorInt cfg p h d hne hroom)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  intro h'
  rcases List.mem_append.1 hy with hy | hy
  · exact hpre y hy h'.1
  · obtain ⟨z, hz, hzy⟩ := List.mem_filterMap.1 hy
    obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 hzy
    have hzd : z = d := h'.2
    exact hl₁ (hzd ▸ hz)

end ProbeLane

/-! ## The unconditional probe schedule -/

section PingSchedule

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **The pings of a peer that a host has handled** (`pingReadings`): the readings of the arrivals
of pings from `d`, in order. -/
def pingReadings (d : H) (view : List (Event H R (Msg H R ℝ × CodedSend))) : List ℝ :=
  view.filterMap fun e => match e.observation with
    | .received o c _ _ => match c.1 with
      | .ping _ => if o = d then some e.reading else none
      | _ => none
    | _ => none

omit [DecidableEq H] in
private theorem timerObsReadings_map_toHostEvent (view : List (Event H R (Msg H R ℝ × CodedSend))) :
    timerObsReadings (view.map toHostEvent) = timerEventReadings view := by
  induction view with
  | nil => rfl
  | cons e view ih =>
    cases ho : e.observation <;>
      simp only [timerObsReadings, timerEventReadings, toHostEvent, toObs, List.map_cons,
        List.filterMap_cons, ho]
    all_goals first | exact ih | exact congrArg (e.reading :: ·) ih

/-- Among the `N` ticks before a tick, at most `W / tick` are within `W` of it. -/
private theorem length_filter_ticks_le {tick W : ℝ} (htick : 0 < tick) (k₀ : ℤ) (N : ℕ) :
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

variable {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R} {cfg : ToldConfig H R ℝ}
  {p : ProtocolParams ℝ} {lookahead : ℕ+}

/-- **The unconditional probe schedule of the run** (`algo_ping_schedule`). Because pings use their
own dedicated `.ping` lane, whenever `⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.pingMsgs` (which holds
unconditionally for `paramsOfTold` whenever `2 < p.pingMsgs`), every timer event pings every peer
`j` regardless of network traffic or incoming ping bursts. -/
theorem algo_ping_schedule (hB : Builds m f d w) (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c)
    (htick : 0 < p.tick) (n : ℕ) {h : H} {u : Unisono.Spec.Timer H}
    (hu : u ∈ ((adaptiveCodedSolution cfg p).states w lookahead n).timers) (huh : u.host = h)
    {j : H} (hj : j ∈ cfg.peers h)
    (hroom : ⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.pingMsgs) :
    ∃ s ∈ (adaptiveCodedSolution cfg p h
        (((adaptiveCodedSolution cfg p).states w lookahead n).views h
          ++ [⟨(w.clock h).read u.time, .timer⟩])).sends,
      s.1 = j ∧ s.2.1 = .ping ((w.clock h).read u.time) := by
  set st := (adaptiveCodedSolution cfg p).states w lookahead n with hst
  have hmem : u ∈ st.timers.filter fun v => decide (v.host = h) :=
    List.mem_filter.2 ⟨hu, by simpa using huh⟩
  rcases algo_timer_grid (cfg := cfg) (lookahead := lookahead) hsurj htick n h with
    ⟨-, hf⟩ | ⟨e, rest, u', N, hv, hr, hf, -, hread⟩
  · rw [← hst] at hf; rw [hf] at hmem; exact absurd hmem List.not_mem_nil
  rw [← hst] at hf hr
  rw [hf] at hmem
  obtain rfl := List.mem_singleton.1 hmem
  rw [adaptiveCodedSolution_append]
  have hne : ∀ e ∈ (st.views h).map toHostEvent, ∀ o c b s,
      e.obs = .received o c b s → o ≠ h := by
    intro e he o c b s ho
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    have hs := algo_pong_sound hB cfg p lookahead n h he'
    cases hob : e'.observation with
    | handed frames reported => simp [toHostEvent, toObs, hob] at ho
    | asked r outputs reported => simp [toHostEvent, toObs, hob] at ho
    | timer => simp [toHostEvent, toObs, hob] at ho
    | received o' c' fr stamp =>
      simp only [toHostEvent, toObs, hob, Obs.received.injEq] at ho
      rw [← ho.1]
      exact (hs o' c' fr stamp hob).1
  have hping := stepHost_ping_sent Nat.floor Int.floor cfg p h hne
    (e := toHostEvent ⟨(w.clock h).read u.time, .timer⟩) rfl hj (by
      rw [timerObsReadings_map_toHostEvent]
      have hcount : ((timerEventReadings (st.views h)).filter
          fun r => decide ((w.clock h).read u.time - r ≤ cfg.rateBound)).length
          ≤ ⌊cfg.rateBound / p.tick⌋₊ := by
        rw [hr, hread]
        exact length_filter_ticks_le htick _ N
      exact (Nat.add_le_add_right hcount 1).trans hroom)
  exact ⟨_, List.mem_map.2 ⟨_, hping, rfl⟩, rfl, rfl⟩

/-- **The unconditional reply schedule of the run** (`algo_pong_schedule`). Because pongs use their
own dedicated lane, whenever `⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.pongMsgs`, every timer event of a
host answers the newest ping that it holds of every peer `j`, with the reading of the ping, its
kernel stamp and the reading of the timer event. -/
theorem algo_pong_schedule (hB : Builds m f d w) (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c)
    (htick : 0 < p.tick) (n : ℕ) {h : H} {u : Unisono.Spec.Timer H}
    (hu : u ∈ ((adaptiveCodedSolution cfg p).states w lookahead n).timers) (huh : u.host = h)
    {j : H} (hj : j ∈ cfg.peers h) {t1 t2 : ℝ}
    (hpend : (runHost Nat.floor Int.floor cfg p h
      ((((adaptiveCodedSolution cfg p).states w lookahead n).views h).map toHostEvent)).pend j
        = some (t1, t2))
    (hroom : ⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.pongMsgs) :
    ∃ s ∈ (adaptiveCodedSolution cfg p h
        (((adaptiveCodedSolution cfg p).states w lookahead n).views h
          ++ [⟨(w.clock h).read u.time, .timer⟩])).sends,
      s.1 = j ∧ s.2.1 = .pong t1 t2 ((w.clock h).read u.time) := by
  set st := (adaptiveCodedSolution cfg p).states w lookahead n with hst
  have hmem : u ∈ st.timers.filter fun v => decide (v.host = h) :=
    List.mem_filter.2 ⟨hu, by simpa using huh⟩
  rcases algo_timer_grid (cfg := cfg) (lookahead := lookahead) hsurj htick n h with
    ⟨-, hf⟩ | ⟨e, rest, u', N, hv, hr, hf, -, hread⟩
  · rw [← hst] at hf; rw [hf] at hmem; exact absurd hmem List.not_mem_nil
  rw [← hst] at hf hr
  rw [hf] at hmem
  obtain rfl := List.mem_singleton.1 hmem
  rw [adaptiveCodedSolution_append]
  have hne : ∀ e ∈ (st.views h).map toHostEvent, ∀ o c b s,
      e.obs = .received o c b s → o ≠ h := by
    intro e he o c b s ho
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    have hs := algo_pong_sound hB cfg p lookahead n h he'
    cases hob : e'.observation with
    | handed frames reported => simp [toHostEvent, toObs, hob] at ho
    | asked r outputs reported => simp [toHostEvent, toObs, hob] at ho
    | timer => simp [toHostEvent, toObs, hob] at ho
    | received o' c' fr stamp =>
      simp only [toHostEvent, toObs, hob, Obs.received.injEq] at ho
      rw [← ho.1]
      exact (hs o' c' fr stamp hob).1
  have hpong := stepHost_pong_sent Nat.floor Int.floor cfg p h hne
    (e := toHostEvent ⟨(w.clock h).read u.time, .timer⟩) rfl hj hpend (by
      rw [timerObsReadings_map_toHostEvent]
      have hcount : ((timerEventReadings (st.views h)).filter
          fun r => decide ((w.clock h).read u.time - r ≤ cfg.rateBound)).length
          ≤ ⌊cfg.rateBound / p.tick⌋₊ := by
        rw [hr, hread]
        exact length_filter_ticks_le htick _ N
      exact (Nat.add_le_add_right hcount 1).trans hroom)
  exact ⟨_, List.mem_map.2 ⟨_, hpong, rfl⟩, rfl, rfl⟩

end PingSchedule

/-! ## The first estimate of a link, and dedicated `.ping`-lane isolation -/

section FirstEstimate

variable {H : Type} {R : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- The peer estimate exists as soon as one observation has valid reply lag and positive RTT, and
its `refTime` is bounded below by `a` whenever every `y ∈ xs` satisfies `a ≤ y.sendTime` and
`a ≤ y.midTime`. -/
private theorem peerEdge_exists (p : ProtocolParams K) (now : K) {xs : List (EdgeObs K)}
    {x : EdgeObs K} (hx : x ∈ xs)
    (hv : 0 ≤ x.replyLag ∧ x.replyLag ≤ p.maxReplyLag ∧ 0 < x.rtt)
    {a : K} (ha : ∀ y ∈ xs, a ≤ y.sendTime ∧ a ≤ y.midTime) :
    ∃ e, peerEdge p now xs = some e ∧ a ≤ e.refTime := by
  have hmem : x ∈ validExchanges p.maxReplyLag xs := List.mem_filter.2 ⟨hx, decide_eq_true hv⟩
  unfold peerEdge oneWayMinEst
  dsimp only
  cases harg : (validExchanges p.maxReplyLag xs).argmin EdgeObs.rtt with
  | none => exact absurd (List.argmin_eq_none.1 harg) (List.ne_nil_of_mem hmem)
  | some best =>
    have hbm : best ∈ xs := (List.mem_filter.1 (List.argmin_mem harg)).1
    cases h1 : ((validExchanges p.maxReplyLag xs).filter
        fun y => decide (now - p.adaptTime / 4 ≤ y.sendTime)).argmin edgeFwdDelay <;>
      cases h2 : ((validExchanges p.maxReplyLag xs).filter
        fun y => decide (now - p.adaptTime / 4 ≤ y.sendTime)).argmin edgeBwdDelay
    all_goals try exact ⟨_, rfl, (ha best hbm).2⟩
    rename_i fN bN
    have hfNm : fN ∈ xs :=
      (List.mem_filter.1 (List.mem_filter.1 (List.argmin_mem h1)).1).1
    by_cases hc : fN.sendTime ≤ now ∧ bN.recvTime ≤ now
    · exact ⟨_, by dsimp only; rw [ite_eq_left hc], (ha fN hfNm).1.trans hc.1⟩
    · exact ⟨_, by dsimp only; rw [ite_eq_right hc], (ha best hbm).2⟩

variable [DecidableEq H]

/-- **One valid pong makes the sender ready for its host** (`receivePong_ready`). When the sender
handles a pong of host `j` whose reply lag is valid, RTT is positive, and ping is at most
`adaptTime` old, and the observations of `j` were received after their pings were sent, the sync
information for `j` is ready. -/
theorem receivePong_ready (cfg : ToldConfig H R K) (p : ProtocolParams K) (j : H)
    (st : HostState H R K) (now : K) {x : EdgeObs K} (hcap : 1 ≤ p.probeCap)
    (hx : now - p.adaptTime ≤ x.sendTime)
    (hv : 0 ≤ x.replyLag ∧ x.replyLag ≤ p.maxReplyLag ∧ 0 < x.rtt)
    (hord : ∀ y ∈ st.probes j ++ [x], y.sendTime ≤ y.recvTime) :
    (syncFor cfg p (receivePong cfg p cfg.sender j st now x).1 j).ready = true := by
  set kept := (st.probes j ++ [x]).filter fun y => decide (now - p.adaptTime ≤ y.sendTime)
    with hkept
  set xs := kept.drop (kept.length - p.probeCap) with hxs
  have hkx : ∃ pre, kept = pre ++ [x] := by
    rw [hkept, List.filter_append]
    exact ⟨_, by rw [List.filter_cons_of_pos (by simpa using hx), List.filter_nil]⟩
  have hxm : x ∈ xs := by
    obtain ⟨pre, hpre⟩ := hkx
    have hlen : kept.length = pre.length + 1 := by rw [hpre]; simp
    rw [hxs, hpre, List.drop_append_of_le_length (by rw [← hpre, hlen]; omega)]
    exact List.mem_append_right _ (List.mem_singleton_self x)
  have hmin : ∀ y ∈ xs, now - p.adaptTime ≤ y.sendTime ∧ now - p.adaptTime ≤ y.midTime :=
    fun y hy => by
      have hyk := List.mem_filter.1 (List.mem_of_mem_drop hy)
      have h1 : now - p.adaptTime ≤ y.sendTime := of_decide_eq_true hyk.2
      have h2 := hord y hyk.1
      have h3 : y.sendTime ≤ y.midTime := by
        unfold EdgeObs.midTime
        rw [le_div_iff₀ (by norm_num : (0 : K) < 2)]
        linarith
      exact ⟨h1, le_trans h1 h3⟩
  obtain ⟨e, he, href⟩ := peerEdge_exists p now hxm hv hmin
  have hfresh : now - e.refTime ≤ p.adaptTime := by linarith
  have hst : (receivePong cfg p cfg.sender j st now x).1.edges = setEdge st.edges cfg.sender j e
      ∧ (receivePong cfg p cfg.sender j st now x).1.blueRef = now := by
    have hpr : Function.update st.probes j xs j = xs := Function.update_self ..
    unfold receivePong
    dsimp only
    rw [ite_eq_left rfl, ← hkept, ← hxs, hpr, he]
    exact ⟨rfl, rfl⟩
  unfold syncFor
  dsimp only
  rw [hst.1, hst.2]
  have hmem : (cfg.sender, j, e) ∈ freshEdges p.adaptTime now (setEdge st.edges cfg.sender j e) :=
    List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_singleton_self _), decide_eq_true hfresh⟩
  have hsome : ((freshEdges p.adaptTime now (setEdge st.edges cfg.sender j e)).find?
      fun e => decide (e.1 = cfg.sender ∧ e.2.1 = j)).isSome :=
    List.find?_isSome.2 ⟨_, hmem, by simp⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
  unfold edgeLookup
  rw [hz]
  rfl

end FirstEstimate

/-- **Dedicated `.ping`-lane isolation under incoming ping bursts** (`probe_lane_burst_rat_check`):
even when a burst of incoming pings arrives right before a timer event, the host's outgoing ping
uses the dedicated `.ping` lane and is NEVER blocked by incoming pings (which use `.pong`). -/
theorem probe_lane_burst_rat_check :
    let cfg : ToldConfig Bool 1 ℚ :=
      { rate := 100, sender := false, host := fun _ => true, device := fun r => r,
        messages := 32, frames := 1000, devBlockSize := fun _ => 4, capBuffer := 2,
        speakerLead := fun _ => 1 / 10, targetLatency := 1 / 20, rateBound := 1001 / 1000,
        reportOutlierCap := 1 / 20, pairShape := fun _ _ => 0 }
    let p := deriveProtocolParams ratFloor ratSqrt cfg 1 ⟨1, 1, 0, 100, 10, 0⟩ (1 / 100) 30
    let block : HostEvent Bool 1 ℚ :=
      ⟨1 / 10, .handed [(0, 1 / 20), (1, 1 / 20), (2, 1 / 20), (3, 1 / 20)] (1 / 10)⟩
    let ping : HostEvent Bool 1 ℚ := ⟨1 / 10, .received true (.ping 0) [] (1 / 10)⟩
    let timer : HostEvent Bool 1 ℚ := ⟨p.tick, .timer⟩
    let pinged : List (HostEvent Bool 1 ℚ) → Bool := fun view =>
      (runHostStep ratFloor ratFloorInt cfg p false view).2.sends.any fun s =>
        decide (s.2.1 = .ping p.tick)
    p.pingMsgs = 4
      ∧ (runHostStep ratFloor ratFloorInt cfg p false [block]).2.timers = [p.tick]
      ∧ pinged [block, timer] = true
      ∧ pinged [block, ping, ping, ping, ping, ping, ping, ping, ping, timer] = true := by
  decide +kernel

end Unisono.Solutions.Adaptive
