/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RoundCount
public import Unisono.Solutions.Adaptive.AlgorithmRefAge

/-!
# The round of a host against the round in which its audio was captured

Every audio message carries the round that the sender held when it sent the message, and the
sender sends a block only after it has captured it. A host follows every later round that it
hears of. So the round that a host holds is never behind the round in which the block of its
capture reference was captured.

* `handlerOutcome_audio_block`: the audio symbols of an event are of blocks that have been
  captured, and an event that sends audio keeps the round.
* `CapturedBy`: block `b` was captured while the round of the sender was at most `ρ`.
* `audio_handled`: the block of an audio message that a host handles was captured while the round
  of the sender was at most the round of its sync information.
* `stepHost_capRef_of_ne`: what one event does to the capture reference of a host other than the
  sender.
* `capRef_capturedBy`: the block of the capture reference of a host was captured while the round
  of the sender was at most the round that the host holds.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld

section OneEvent

variable {H : Type} {R : ℕ}

/-- Sync information leaves the capture reference as it is. -/
theorem applySync_capRef (st : HostState H R ℝ) (info : SyncInfo R ℝ) :
    (applySync st info).capRef = st.capRef := by
  unfold applySync
  dsimp only
  split_ifs <;> rfl

/-- After sync information is applied, the round is at least the round of the information and
at least the round before. -/
theorem applySync_epochId_ge (st : HostState H R ℝ) (info : SyncInfo R ℝ) :
    info.epochId ≤ (applySync st info).epochId ∧ st.epochId ≤ (applySync st info).epochId := by
  unfold applySync
  dsimp only
  split_ifs
  all_goals first
    | exact ⟨le_rfl, Nat.le_of_lt (by assumption)⟩
    | exact ⟨Nat.le_of_not_lt (by assumption), le_rfl⟩

variable [DecidableEq H]

/-- A pong keeps the capture reference. -/
theorem receivePong_capRef (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h origin : H)
    (st : HostState H R ℝ) (now : ℝ) (x) :
    (receivePong cfg p h origin st now x).1.capRef = st.capRef := by
  by_cases hh : h = cfg.sender
  · simp only [receivePong, hh, ↓reduceIte]
    cases peerEdge p now _ <;> rfl
  · simp only [receivePong, hh, ↓reduceIte]

/-- The symbols of a handover are of the block that is handed over. -/
theorem handedSymbols_block (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (st : HostState H R ℝ)
    (now : ℝ) (frames : List (ℕ × ℝ)) (reported : ℝ) (dst : H) {y : H × Msg H R ℝ × ℕ × ℕ}
    (hy : y ∈ handedSymbols cfg p st now frames reported dst) :
    ∃ first cr tl fresh info, y.2.1 = Msg.audio st.capCount first cr tl fresh info := by
  unfold handedSymbols at hy
  dsimp only at hy
  split_ifs at hy
  · exact absurd hy List.not_mem_nil
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨_, _, _, _, _, rfl⟩
  · rw [List.mem_singleton.1 hy]
    exact ⟨_, _, _, _, _, rfl⟩

/-- The retransmissions of a list of blocks are of blocks of the cache. -/
theorem foldl_retransmissionStep_block (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      (∀ y ∈ acc.1, ∃ e ∈ st.cache, ∃ first cr tl fresh info,
        y.2.1 = Msg.audio e.1 first cr tl fresh info) →
      ∀ y ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).1,
        ∃ e ∈ st.cache, ∃ first cr tl fresh info, y.2.1 = Msg.audio e.1 first cr tl fresh info
  | [], _, h => h
  | s :: q, acc, h => by
    refine foldl_retransmissionStep_block cfg p st origin now q
      (retransmissionStep cfg p st origin now acc s) ?_
    unfold retransmissionStep
    split_ifs
    · split
      · next e heq =>
        intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact h y hy
        · rw [List.mem_singleton.1 hy]
          exact ⟨e, List.mem_of_find?_eq_some heq, _, _, _, _, _, rfl⟩
      · exact h
    · exact h

/-- **The audio symbols of an event are of captured blocks** (`handlerOutcome_audio_block`): when
the cache of the state holds only blocks that it has counted, an audio symbol of an event is of a
block that the state after the event has counted, and that state holds the round of the state
before. -/
theorem handlerOutcome_audio_block (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) (hcache : ∀ x ∈ st.cache, x.1 < st.capCount)
    {a : H × Msg H R ℝ × ℕ × ℕ} (ha : a ∈ (handlerOutcome cfg p h st e).audio)
    {seq first : ℕ} {cr tl : ℝ} {fresh : Bool} {info : SyncInfo R ℝ}
    (hm : a.2.1 = Msg.audio seq first cr tl fresh info) :
    seq < (handlerOutcome cfg p h st e).state.capCount
      ∧ (handlerOutcome cfg p h st e).state.epochId = st.epochId := by
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome at ha ⊢
  dsimp only at ha ⊢
  have h0 : (if st.ticking then st else { st with epochStart := now }).epochId = st.epochId
      ∧ (if st.ticking then st else { st with epochStart := now }).capCount = st.capCount
      ∧ (if st.ticking then st else { st with epochStart := now }).cache = st.cache := by
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  generalize (if st.ticking then st else { st with epochStart := now }) = st0 at ha h0 ⊢
  rw [← h0.1]
  have hcache0 : ∀ x ∈ st0.cache, x.1 < st0.capCount := by
    rw [h0.2.1, h0.2.2]
    exact hcache
  cases obs with
  | handed frames rep =>
    rw [stepHanded_audio] at ha
    obtain ⟨d, -, hy⟩ := List.mem_flatMap.1 ha
    obtain ⟨f1, c1, t1, fr1, i1, hy1⟩ := handedSymbols_block cfg p st0 now frames rep d hy
    rw [hm] at hy1
    injection hy1 with hseq
    subst hseq
    exact ⟨Nat.lt_succ_self _, rfl⟩
  | asked r outs rep => exact absurd ha List.not_mem_nil
  | timer =>
    unfold stepTimer at ha
    dsimp only at ha
    split_ifs at ha <;> exact absurd ha List.not_mem_nil
  | received origin contents brought stamp =>
    unfold stepReceived at ha ⊢
    cases contents with
    | ping _ => exact absurd ha List.not_mem_nil
    | pong _ _ _ => exact absurd ha List.not_mem_nil
    | edgeReport _ _ => dsimp only at ha; split_ifs at ha <;> exact absurd ha List.not_mem_nil
    | sync _ => exact absurd ha List.not_mem_nil
    | audio _ _ _ _ _ _ => dsimp only at ha; split_ifs at ha <;> exact absurd ha List.not_mem_nil
    | feedback ep miss stats =>
      dsimp only at ha ⊢
      split_ifs at ha ⊢
      · rw [receiveFeedback_audio] at ha
        split_ifs at ha
        · obtain ⟨x, hx, f1, c1, t1, fr1, i1, hy1⟩ :=
            foldl_retransmissionStep_block cfg p _ origin now _ _
              (fun y hy => absurd hy List.not_mem_nil) a ha
          rw [hm] at hy1
          injection hy1 with hseq
          subst hseq
          exact ⟨hcache0 x hx, rfl⟩
        · exact absurd ha List.not_mem_nil
      · exact absurd ha List.not_mem_nil

/-- The blocks that a state has counted after an event are those of the outcome of its
handler. -/
theorem stepHost_capCount_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.capCount
      = (handlerOutcome cfg p h st e).state.capCount := by
  rcases e with ⟨now, obs⟩
  cases obs <;> rfl

/-- **The capture reference of a host other than the sender at one event** that is not a
handover: it stays, or the event is the arrival of an audio message, the reference becomes that
of the message, and the round after the event is at least the round of the message. -/
theorem stepHost_capRef_of_ne (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {h : H}
    (hh : h ≠ cfg.sender) (st : HostState H R ℝ) (e : HostEvent H R ℝ)
    (hnh : ∀ frames rep, e.obs ≠ .handed frames rep) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.capRef = st.capRef
      ∨ ∃ origin seq first cr tl fresh info brought stamp,
        e.obs = .received origin (.audio seq first cr tl fresh info) brought stamp
          ∧ (stepHost Nat.floor Int.floor cfg p h st e).1.capRef = some (first, cr, tl)
          ∧ info.epochId ≤ (stepHost Nat.floor Int.floor cfg p h st e).1.epochId := by
  have hstep : (stepHost Nat.floor Int.floor cfg p h st e).1.capRef
        = (handlerOutcome cfg p h st e).state.capRef := by
    rcases e with ⟨now, obs⟩
    cases obs <;> rfl
  rw [hstep, (stepHost_round_eq cfg p h st e).1]
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome
  dsimp only
  set st0 := (if st.ticking then st else { st with epochStart := now }) with hst0
  have h0 : st0.capRef = st.capRef := by
    rw [hst0]
    split_ifs <;> rfl
  rw [← h0]
  cases obs with
  | handed frames rep => exact absurd rfl (hnh frames rep)
  | asked r outs rep => exact Or.inl rfl
  | timer =>
    unfold stepTimer
    dsimp only
    rw [ite_eq_right hh]
    exact Or.inl rfl
  | received origin contents brought stamp =>
    unfold stepReceived
    cases contents with
    | ping t1 => dsimp only; split_ifs <;> exact Or.inl rfl
    | pong t1 t2 t3 =>
      dsimp only
      exact Or.inl (receivePong_capRef cfg p h origin _ now _)
    | edgeReport peer e' => dsimp only; split_ifs <;> exact Or.inl rfl
    | sync info =>
      dsimp only
      rw [ite_eq_right hh]
      exact Or.inl (applySync_capRef _ info)
    | feedback fbEpoch missing stats =>
      dsimp only
      rw [ite_eq_right hh]
      exact Or.inl rfl
    | audio seq first capRead tgtLat fresh info =>
      dsimp only
      rw [ite_eq_right hh]
      dsimp only
      rw [(receiveAudio_round cfg p h _ now seq first capRead tgtLat brought).1]
      set st1 := applySync { st0 with held := addHeld p.cacheCap st0.held brought } info with hst1
      have hcap1 : st1.capRef = st0.capRef := applySync_capRef _ info
      have hcap : (receiveAudio Nat.floor cfg p h st1 now seq first capRead tgtLat brought).1.capRef
          = if st1.rxMax.all (· ≤ seq) then some (first, capRead, tgtLat) else st1.capRef := rfl
      rw [hcap]
      split_ifs
      · exact Or.inr ⟨origin, seq, first, capRead, tgtLat, fresh, info, brought, stamp, rfl, rfl,
          (applySync_epochId_ge _ info).1⟩
      · exact Or.inl hcap1

end OneEvent

/-! ## The run -/

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-- **Block `b` was captured while the round of the sender was at most `ρ`** (`CapturedBy`): at
some step the sender has counted more than `b` blocks and holds a round of at most `ρ`. -/
def CapturedBy (b ρ : ℕ) : Prop :=
  ∃ s, b < (hostAt cfg p w la s cfg.sender).capCount
    ∧ (hostAt cfg p w la s cfg.sender).epochId ≤ ρ

variable {cfg p w la}

theorem CapturedBy.mono {b ρ ρ' : ℕ} (h : CapturedBy cfg p w la b ρ) (hρ : ρ ≤ ρ') :
    CapturedBy cfg p w la b ρ' := by
  obtain ⟨s, h1, h2⟩ := h
  exact ⟨s, h1, h2.trans hρ⟩

theorem CapturedBy.anti {b b' ρ : ℕ} (h : CapturedBy cfg p w la b ρ) (hb : b' ≤ b) :
    CapturedBy cfg p w la b' ρ := by
  obtain ⟨s, h1, h2⟩ := h
  exact ⟨s, lt_of_le_of_lt hb h1, h2⟩

variable (cfg p w la)

/-- **Block `b` was captured by step `n` while the round of the sender was at most `ρ`**
(`CapturedBefore`): at some step up to `n` the sender has counted more than `b` blocks and holds
a round of at most `ρ`. -/
def CapturedBefore (n b ρ : ℕ) : Prop :=
  ∃ s ≤ n, b < (hostAt cfg p w la s cfg.sender).capCount
    ∧ (hostAt cfg p w la s cfg.sender).epochId ≤ ρ

variable {cfg p w la}

theorem CapturedBefore.capturedBy {n b ρ : ℕ} (h : CapturedBefore cfg p w la n b ρ) :
    CapturedBy cfg p w la b ρ := by
  obtain ⟨s, -, h1, h2⟩ := h
  exact ⟨s, h1, h2⟩

theorem CapturedBefore.mono {n n' b ρ ρ' : ℕ} (h : CapturedBefore cfg p w la n b ρ)
    (hn : n ≤ n') (hρ : ρ ≤ ρ') : CapturedBefore cfg p w la n' b ρ' := by
  obtain ⟨s, hs, h1, h2⟩ := h
  exact ⟨s, hs.trans hn, h1, h2.trans hρ⟩

variable (cfg p w la)

/-- The sender handles the capture handovers. -/
theorem handed_handledBy_sender {n : ℕ} {h : H} {frames : List (ℕ × ℝ)} {rep : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h (.handed frames rep)) :
    h = w.sender := by
  obtain ⟨h', obs', st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
    coded_step (adaptiveCodedSolution cfg p) w la n
  have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
      = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h'
        (((adaptiveCodedSolution cfg p).states w la n).views h'
          ++ [⟨(w.clock h').read ((adaptiveCodedSolution cfg p).eventTime w la n), obs'⟩]) := by
    rw [hv', handle_views_eq, hv]
  unfold HandlesAt at hat
  by_cases hh : h = h'
  · subst hh
    rw [hviews, Function.update_self] at hat
    have h1 := List.append_cancel_left hat
    have h2 : obs' = Observation.handed frames rep :=
      congrArg Event.observation (List.cons.inj h1).1
    rcases hnext with ⟨b, hb, -, -⟩ | ⟨-, hobs⟩
    · exact (hhand b hb).1
    · exact absurd h2 (hobs frames rep)
  · rw [hviews, Function.update_of_ne hh] at hat
    have h1 := congrArg List.length hat
    simp at h1

/-- **The block of an audio message that a host handles was captured before, while the round
of the sender was at most the round of its sync information** (`audio_handled_before`). -/
theorem audio_handled_before (hs : w.sender = cfg.sender) {n : ℕ} {h origin : H}
    {c : Msg H R ℝ × CodedSend} {fr : Finset ℕ} {stamp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h (.received origin c fr stamp))
    {seq first : ℕ} {cr tl : ℝ} {fresh : Bool} {info : SyncInfo R ℝ}
    (hc : c.1 = Msg.audio seq first cr tl fresh info) :
    CapturedBefore cfg p w la n seq info.epochId := by
  obtain ⟨msg, hmsg, hcm⟩ := inFlight_of_handlesAt hat
  obtain ⟨n', hn', h', s, hs', hsc⟩ :=
    sent_of_inFlight (adaptiveCodedSolution cfg p) w la n msg hmsg
  obtain ⟨obs', hat'⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem hs')
  rw [sendsAt_adaptive cfg p w la hat', List.mem_map] at hs'
  obtain ⟨x, hx, rfl⟩ := hs'
  have hxc : x.2.1 = Msg.audio seq first cr tl fresh info := by
    rw [hcm] at hsc
    exact hsc.trans hc
  have hcand := mem_handlerCands_of_mem_sends hx
  unfold handlerCands at hcand
  rcases List.mem_append.1 hcand with hmem | hmem
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hmem
    split_ifs at ha with hsnd
    · subst hsnd
      have ha1 : a.2.1 = Msg.audio seq first cr tl fresh info := hxc
      obtain ⟨hlt, hep⟩ := handlerOutcome_audio_block cfg p cfg.sender _ _
        (fun y hy => by
          rw [(hostAt_sender cfg p w la hs n').1]
          exact (hostAt_sender cfg p w la hs n').2 y hy) ha ha1
      have hinfo := handlerOutcome_audio_info cfg p cfg.sender _ _ ha
        (show a.2.1.info? = some info by rw [ha1]; rfl)
      refine ⟨n' + 1, hn', ?_, ?_⟩
      · rw [hostAt_succ cfg p w la hat', stepHost_capCount_eq]
        exact hlt
      · rw [hostAt_succ cfg p w la hat', (stepHost_round_eq cfg p _ _ _).1, hep]
        exact hinfo.1.ge
    · exact absurd ha List.not_mem_nil
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hmem
    have hl := ctrl_ne_audio cfg p h' _ _ c' hc'
    have hc2 : c'.2 = Msg.audio seq first cr tl fresh info := hxc
    rw [hc2] at hl
    cases fresh
    · exact absurd rfl hl.2
    · exact absurd rfl hl.1

/-- **The block of an audio message that a host handles was captured while the round of the
sender was at most the round of its sync information** (`audio_handled`). -/
theorem audio_handled (hs : w.sender = cfg.sender) {n : ℕ} {h origin : H}
    {c : Msg H R ℝ × CodedSend} {fr : Finset ℕ} {stamp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h (.received origin c fr stamp))
    {seq first : ℕ} {cr tl : ℝ} {fresh : Bool} {info : SyncInfo R ℝ}
    (hc : c.1 = Msg.audio seq first cr tl fresh info) :
    CapturedBy cfg p w la seq info.epochId :=
  (audio_handled_before cfg p w la hs hat hc).capturedBy

end Run

/-! ## The capture reference of a host -/

section Reference

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-- **The round of a host is not behind the round in which the block of its capture reference
was captured** (`capRef_capturedBefore`): for a host other than the sender with capture
reference at frame `ref` before step `n`, the block of `ref` was captured by step `n` while the
round of the sender was at most the round that the host holds. -/
theorem capRef_capturedBefore (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+) (n : ℕ)
    {h : H} (hh : h ≠ m.sender) {ref : ℕ} {cr tl : ℝ}
    (hc : (hostAt (ToldConfig.ofTold m) p w la n h).capRef = some (ref, cr, tl)) :
    CapturedBefore (ToldConfig.ofTold m) p w la n (ref / (ToldConfig.ofTold m).capBlock)
      (hostAt (ToldConfig.ofTold m) p w la n h).epochId := by
  have hpos : 0 < (ToldConfig.ofTold m).capBlock := by
    rw [capBlock_ofTold]
    exact m.devBlockSize_pos none
  have hsnd : w.sender = (ToldConfig.ofTold m).sender := hw.sender_eq
  induction n generalizing ref cr tl with
  | zero =>
    have h0 : (hostAt (ToldConfig.ofTold m) p w la 0 h).capRef = none := rfl
    rw [h0] at hc
    cases hc
  | succ n ih =>
    have hmono : (hostAt (ToldConfig.ofTold m) p w la n h).epochId
        ≤ (hostAt (ToldConfig.ofTold m) p w la (n + 1) h).epochId :=
      host_epochId_mono (ToldConfig.ofTold m) p w la h (Nat.le_succ n)
    obtain ⟨h', obs, hat, hother⟩ := hostAt_step (ToldConfig.ofTold m) p w la n
    by_cases hh' : h = h'
    · subst hh'
      have hnh : ∀ frames rep, toObs obs ≠ .handed frames rep := by
        intro frames rep hobs
        cases obs with
        | handed f' r' =>
          exact hh ((handed_handledBy_sender (ToldConfig.ofTold m) p w la hat).trans
            hw.sender_eq)
        | asked _ _ _ => cases hobs
        | received _ _ _ _ => cases hobs
        | timer => cases hobs
      rw [hostAt_succ (ToldConfig.ofTold m) p w la hat] at hc hmono ⊢
      rcases stepHost_capRef_of_ne (ToldConfig.ofTold m) p hh
          (hostAt (ToldConfig.ofTold m) p w la n h)
          ⟨(w.clock h).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n),
            toObs obs⟩ hnh
        with hkeep | ⟨origin, seq, first, cr', tl', fresh, info, brought, stamp, hobs, hcap, hep⟩
      · rw [hkeep] at hc
        exact (ih hc).mono (Nat.le_succ n) hmono
      · obtain ⟨cs, fr, rfl⟩ := toObs_eq_received hobs
        obtain ⟨msg, hmsg, hcm⟩ := inFlight_of_handlesAt hat
        have hfirst : first = seq * (ToldConfig.ofTold m).capBlock :=
          ((hostStateAt_capRef_invariants hw p la n).2.1 msg hmsg seq first cr' tl' fresh info
            (by rw [hcm])).1
        have hcapd := audio_handled_before (ToldConfig.ofTold m) p w la hsnd hat
          (show (Msg.audio seq first cr' tl' fresh info, cs).1
            = Msg.audio seq first cr' tl' fresh info from rfl)
        rw [hcap] at hc
        have href : first = ref := congrArg Prod.fst (Option.some.inj hc)
        have hdiv : ref / (ToldConfig.ofTold m).capBlock = seq := by
          rw [← href, hfirst, Nat.mul_div_cancel _ hpos]
        rw [hdiv]
        exact hcapd.mono (Nat.le_succ n) hep
    · rw [hother h hh'] at hc ⊢
      exact (ih hc).mono (Nat.le_succ n) le_rfl

/-- **The round of a host is not behind the round in which the block of its capture reference
was captured** (`capRef_capturedBy`): for a host other than the sender with capture reference at
frame `ref`, the block of `ref` was captured while the round of the sender was at most the round
that the host holds. -/
theorem capRef_capturedBy (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+) (n : ℕ) {h : H}
    (hh : h ≠ m.sender) {ref : ℕ} {cr tl : ℝ}
    (hc : (hostAt (ToldConfig.ofTold m) p w la n h).capRef = some (ref, cr, tl)) :
    CapturedBy (ToldConfig.ofTold m) p w la (ref / (ToldConfig.ofTold m).capBlock)
      (hostAt (ToldConfig.ofTold m) p w la n h).epochId :=
  (capRef_capturedBefore hw p la n hh hc).capturedBy

end Reference

end Unisono.Solutions.Adaptive
