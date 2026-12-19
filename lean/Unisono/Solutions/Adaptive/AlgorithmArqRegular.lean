/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmArqTicks

/-!
# What a receiver knows of the blocks, and what the sender answers

Facts of the adaptive algorithm that the attempts at a block need (`AlgorithmArqLate`).

* `rxMax_handed`, `le_rxMax_of_audio`: a receiver knows of the blocks of the audio messages that it
  has handled, and of blocks that have been handed over only.
* `retransmission_sent`, `answersBefore_lt_batch`: the sender answers a request for a block of its
  cache at once when its lane has room for the answers up to it; the block is always in the batch
  when `arqBatchCap` is at least `cacheCap`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Optimal.V2

/-! ## What the algorithm sends -/

section Sends

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **An audio message of a block before `c`, with a symbol of the block's group** (`AudioBefore`).
-/
def AudioBefore (p : ProtocolParams ℝ) (c : ℕ) (a : H × Msg H R ℝ × ℕ × ℕ) : Prop :=
  ∃ seq first capRead tgt fresh info, a.2.1 = .audio seq first capRead tgt fresh info
    ∧ seq < c ∧ a.2.2.1 = seq / (p.fecK : ℕ)

/-- The symbols of a handover are in audio messages of blocks up to the one handed over. -/
theorem handedSymbols_audioBefore (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) (dst : H) :
    ∀ a ∈ handedSymbols cfg p st now frames rep dst, AudioBefore p (st.capCount + 1) a := by
  intro a ha
  unfold handedSymbols at ha
  dsimp only at ha
  split_ifs at ha
  · exact absurd ha List.not_mem_nil
  · rcases List.mem_cons.1 ha with rfl | h1
    · exact ⟨_, _, _, _, _, _, rfl, Nat.lt_succ_self _, rfl⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h1
      exact ⟨_, _, _, _, _, _, rfl, Nat.lt_succ_self _, rfl⟩
  · rw [List.mem_singleton.1 ha]
    exact ⟨_, _, _, _, _, _, rfl, Nat.lt_succ_self _, rfl⟩

/-- The retransmissions of a list of blocks are audio messages of blocks in the cache. -/
theorem foldl_retransmissionStep_audioBefore (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) {c : ℕ} (hcache : ∀ x ∈ st.cache, x.1 < c) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      (∀ y ∈ acc.1, AudioBefore p c y) →
      ∀ y ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).1, AudioBefore p c y
  | [], _, h => h
  | s :: q, acc, h => by
    rw [List.foldl_cons]
    refine foldl_retransmissionStep_audioBefore cfg p st origin now hcache q _ fun y hy => ?_
    unfold retransmissionStep at hy
    split_ifs at hy
    · split at hy
      · rename_i x hx
        rcases List.mem_append.1 hy with hy | hy
        · exact h y hy
        · rw [List.mem_singleton.1 hy]
          exact ⟨_, _, _, _, _, _, rfl, hcache x (List.mem_of_find?_eq_some hx), rfl⟩
      · exact h y hy
    · exact h y hy

/-- **The audio messages of the sender at an event are of blocks handed over by then.** -/
theorem audio_audioBefore (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (st : HostState H R ℝ)
    (e : HostEvent H R ℝ) (hcache : ∀ x ∈ st.cache, x.1 < st.capCount) :
    ∀ a ∈ (handlerOutcome cfg p cfg.sender st e).audio,
      AudioBefore p (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.capCount a := by
  rcases e with ⟨now, obs⟩
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have hcap : st0.capCount = st.capCount := by rw [hst0]; split_ifs <;> rfl
  have hca : st0.cache = st.cache := by rw [hst0]; split_ifs <;> rfl
  intro a ha
  cases obs with
  | handed frames rep =>
    rw [(stepHost_handed_senderFields cfg p cfg.sender st now frames rep).1, ← hcap]
    obtain ⟨dst, -, ha'⟩ := List.mem_flatMap.1
      (show a ∈ cfg.remotes.flatMap (handedSymbols cfg p st0 now frames rep) from ha)
    exact handedSymbols_audioBefore cfg p st0 now frames rep dst a ha'
  | asked r outs rep => exact absurd ha List.not_mem_nil
  | received origin contents brought stamp =>
    rw [(Prod.mk.inj (stepHost_senderFields cfg p cfg.sender st
      ⟨now, .received origin contents brought stamp⟩ (fun _ _ => nofun))).1]
    cases contents with
    | feedback epoch missing stats =>
      set st1 : HostState H R ℝ :=
        { st0 with held := addHeld p.cacheCap st0.held brought } with hst1
      have haudio : (handlerOutcome cfg p cfg.sender st
          ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio
          = if arqPaced p st1 origin now then
              ((retransmissionQueue st1 origin missing).foldl
                (retransmissionStep cfg p st1 origin now) ([], st1.lastRetx origin)).1
            else [] := by
        unfold handlerOutcome stepReceived
        dsimp only
        rw [ite_eq_left rfl]
        exact receiveFeedback_audio cfg p origin st1 now epoch missing stats
      rw [haudio] at ha
      split_ifs at ha
      · exact foldl_retransmissionStep_audioBefore cfg p st1 origin now
          (by rw [show st1.cache = st.cache from hca]; exact hcache) _ ([], st1.lastRetx origin)
          (fun y hy => absurd hy List.not_mem_nil) a ha
      · exact absurd ha List.not_mem_nil
    | ping t1 => exact absurd ha List.not_mem_nil
    | pong t1 t2 t3 => exact absurd ha List.not_mem_nil
    | edgeReport peer e =>
      unfold handlerOutcome stepReceived at ha
      dsimp only at ha
      split_ifs at ha <;> exact absurd ha List.not_mem_nil
    | sync info => exact absurd ha List.not_mem_nil
    | audio seq first capRead tgt fresh info =>
      unfold handlerOutcome stepReceived at ha
      dsimp only at ha
      split_ifs at ha <;> exact absurd ha List.not_mem_nil
  | timer =>
    unfold handlerOutcome stepTimer at ha
    dsimp only at ha
    split_ifs at ha <;> exact absurd ha List.not_mem_nil

/-- No control message of an event is audio. -/
theorem ctrl_ne_audio (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    ∀ c ∈ (handlerOutcome cfg p h st e).ctrl,
      c.2.lane ≠ .audioFresh ∧ c.2.lane ≠ .audioRetx := by
  rcases e with ⟨now, obs⟩
  intro c hc
  unfold handlerOutcome at hc
  dsimp only at hc
  generalize (if st.ticking then st else { st with epochStart := now }) = st0 at hc
  cases obs with
  | handed frames rep => exact absurd hc List.not_mem_nil
  | asked r outs rep => exact absurd hc List.not_mem_nil
  | received origin contents brought stamp =>
    unfold stepReceived at hc
    cases contents with
    | ping t1 => exact absurd hc List.not_mem_nil
    | pong t1 t2 t3 =>
      unfold receivePong at hc
      dsimp only at hc
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte] at hc
        split at hc
        · dsimp only at hc
          split_ifs at hc
          · rw [List.mem_singleton.1 hc]
            exact ⟨nofun, nofun⟩
          · exact absurd hc List.not_mem_nil
        · exact absurd hc List.not_mem_nil
      · simp only [hh, ↓reduceIte] at hc
        exact absurd hc List.not_mem_nil
    | edgeReport peer e =>
      dsimp only at hc
      split_ifs at hc <;> exact absurd hc List.not_mem_nil
    | sync info => exact absurd hc List.not_mem_nil
    | audio seq first capRead tgt fresh info =>
      dsimp only at hc
      split_ifs at hc
      · exact absurd hc List.not_mem_nil
      · dsimp only at hc
        rw [(receiveAudio_fields cfg p h _ now seq first capRead tgt brought).2.2.2] at hc
        exact absurd hc List.not_mem_nil
    | feedback epoch missing stats =>
      dsimp only at hc
      split_ifs at hc <;> exact absurd hc List.not_mem_nil
  | timer =>
    unfold stepTimer at hc
    dsimp only at hc
    by_cases hh : h = cfg.sender
    · simp only [hh, ↓reduceIte, List.mem_append, List.mem_map] at hc
      rcases hc with (⟨d, -, rfl⟩ | ⟨d, -, rfl⟩) | hc
      · exact ⟨nofun, nofun⟩
      · exact ⟨nofun, nofun⟩
      · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hc
        obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hd
        exact ⟨nofun, nofun⟩
    · simp only [hh, ↓reduceIte, List.mem_append, List.mem_map] at hc
      rcases hc with ((⟨d, -, rfl⟩ | hc) | hc) | hc
      · exact ⟨nofun, nofun⟩
      · split_ifs at hc
        · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hc
          split_ifs at hd
          obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hd
          exact ⟨nofun, nofun⟩
        · exact absurd hc List.not_mem_nil
      · split_ifs at hc
        · exact absurd hc List.not_mem_nil
        · rw [List.mem_singleton.1 hc]
          exact ⟨nofun, nofun⟩
      · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hc
        obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hd
        exact ⟨nofun, nofun⟩

end Sends

/-! ## What a receiver knows of the blocks -/

section Known

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **A message in transit has been sent** at an earlier step of the run. -/
theorem sent_of_inFlight {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (n : ℕ) : ∀ msg ∈ (σ.states w la n).inFlight,
      ∃ n' < n, ∃ h, ∃ s ∈ sendsAt σ w la n' h, s.2.1 = msg.contents.1 := by
  induction n with
  | zero => exact fun msg hmsg => absurd hmsg List.not_mem_nil
  | succ n ih =>
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, hf, -, -, hsub, -⟩ := coded_step σ w la n
    intro msg hmsg
    rw [hf] at hmsg
    rcases mem_coded_sendAll_inFlight w h _ _ _ _ hmsg with h1 | ⟨s, hs, hc⟩
    · obtain ⟨n', hn', h2⟩ := ih msg (hsub msg h1)
      exact ⟨n', hn'.trans (Nat.lt_succ_self n), h2⟩
    · refine ⟨n, Nat.lt_succ_self n, h, s, ?_, (congrArg Prod.fst hc).symm⟩
      have hviews : (σ.states w la (n + 1)).views = Function.update (σ.states w la n).views h
          ((σ.states w la n).views h ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩]) := by
        rw [hv', handle_views_eq, hv]
      rw [hv] at hs
      simpa only [sendsAt, hviews, Function.update_self, List.length_append, List.length_singleton,
        Nat.add_eq_left, one_ne_zero, ↓reduceIte] using hs

/-- A message that a host handles was in transit. -/
theorem inFlight_of_handlesAt {Msg : Type} {σ : CodedSolution H R Msg} {w : World H R} {la : ℕ+}
    {n : ℕ} {h origin : H} {c : Msg × CodedSend} {fr : Finset ℕ} {stamp : ℝ}
    (hat : HandlesAt σ w la n h (.received origin c fr stamp)) :
    ∃ msg ∈ (σ.states w la n).inFlight, msg.contents = c := by
  set st := σ.states w la n with hst
  obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  have hs : σ.states w la (n + 1) = st.step σ w la := rfl
  have hcase : ∀ (h' : H) (t : Time) (obs : Observation H R (Msg × CodedSend)),
      (σ.states w la (n + 1)).views
        = Function.update st.views h' (st.views h' ++ [⟨(w.clock h').read t, obs⟩]) →
      obs = .received origin c fr stamp := fun h' t obs hviews => by
    unfold HandlesAt at hat
    rw [hviews, ← hst] at hat
    by_cases hh : h = h'
    · subst hh
      rw [Function.update_self] at hat
      exact (Event.mk.inj (List.singleton_injective (List.append_cancel_left hat))).2
    · rw [Function.update_of_ne hh] at hat
      exact absurd (congrArg List.length hat) (by simp)
  rcases st.toState.mem_due (earliest_spec _ _ _ he).1 with rfl | ⟨r, rfl⟩ | ⟨q, hq, rfl⟩
    | ⟨q, hq, rfl⟩
  · refine absurd (hcase w.sender (w.source.handed st.handedNext) (.handed ((w.source.brings
      st.handedNext).map fun k => (k, w.target k)) (w.source.reported st.handedNext)) ?_) nofun
    rw [hs]
    unfold CodedState.step
    rw [he]
    exact handle_views_eq σ w la _ _ _ _
  · refine absurd (hcase (w.host r) ((w.speaker r).asked (st.askedNext r)) (.asked r
      ((w.speaker r).block (st.askedNext r)) ((w.speaker r).reported (st.askedNext r))) ?_) nofun
    rw [hs]
    unfold CodedState.step
    rw [he]
    exact handle_views_eq σ w la _ _ _ _
  · have hm := List.getElem?_eq_getElem hq
    refine ⟨st.inFlight[q], List.getElem_mem hq, ?_⟩
    refine (Observation.received.inj (hcase st.inFlight[q].destination st.inFlight[q].arrival
      (.received st.inFlight[q].origin st.inFlight[q].contents (st.brought st.inFlight[q])
        ((w.clock st.inFlight[q].destination).read st.inFlight[q].reached)) ?_)).2.1
    rw [hs]
    unfold CodedState.step
    rw [he]
    simp only [hm]
    exact handle_views_eq σ w la _ _ _ _
  · have hm := List.getElem?_eq_getElem hq
    refine absurd (hcase st.timers[q].host st.timers[q].time .timer ?_) nofun
    rw [hs]
    unfold CodedState.step
    rw [he]
    simp only [hm]
    exact handle_views_eq σ w la _ _ _ _

variable {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+}

/-- **What a host sends**: the symbols that the sender sends are in audio messages of blocks of
their group, and the audio messages that a host sends are the sender's, of blocks handed over by
then. -/
theorem audio_of_sendsAt (hs : w.sender = cfg.sender) {n : ℕ} {h : H}
    {s : H × Msg H R ℝ × CodedSend} (hsend : s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n h) :
    (∀ g i, s.2.2 = .fec g i → ∃ seq first capRead tgt fresh info,
        s.2.1 = .audio seq first capRead tgt fresh info
        ∧ g = fecGroup p.fecK cfg.capBlock (seq / (p.fecK : ℕ)))
      ∧ ∀ seq first capRead tgt fresh info, s.2.1 = .audio seq first capRead tgt fresh info →
        seq < ((adaptiveCodedSolution cfg p).states w la (n + 1)).handedNext := by
  obtain ⟨obs, hat⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem hsend)
  rw [sendsAt_adaptive cfg p w la hat] at hsend
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hsend
  rcases List.mem_append.1 (mem_handlerCands_of_mem_sends hc) with h1 | h1
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
    by_cases hh : h = cfg.sender
    swap
    · rw [ite_eq_right hh] at ha
      exact absurd ha List.not_mem_nil
    subst hh
    rw [ite_eq_left rfl] at ha
    obtain ⟨seq, first, capRead, tgt, fresh, info, hmsg, hlt, hgrp⟩ := audio_audioBefore cfg p
      (hostAt cfg p w la n cfg.sender) _ (fun x hx => by
        rw [(hostAt_sender cfg p w la hs n).1]
        exact (hostAt_sender cfg p w la hs n).2 x hx) a ha
    rw [← hostAt_succ cfg p w la hat, (hostAt_sender cfg p w la hs (n + 1)).1] at hlt
    refine ⟨fun g i hgi => ⟨seq, first, capRead, tgt, fresh, info, hmsg, ?_⟩,
      fun seq' _ _ _ _ _ h => ?_⟩
    · rw [← hgrp]
      exact ((CodedSend.fec.inj hgi).1).symm
    · rw [(Msg.audio.inj (hmsg.symm.trans h)).1] at hlt
      exact hlt
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
    refine ⟨fun g i hgi => absurd hgi nofun, fun seq first capRead tgt fresh info hmsg => ?_⟩
    have hne := ctrl_ne_audio cfg p h _ _ a ha
    cases fresh
    · exact False.elim (hne.2 (by rw [show a.2 = _ from hmsg]; rfl))
    · exact False.elim (hne.1 (by rw [show a.2 = _ from hmsg]; rfl))

/-- **An audio message that a host handles is of a block handed over before.** -/
theorem seq_lt_of_handlesAt (hs : w.sender = cfg.sender) {n : ℕ} {h origin : H} {seq first : ℕ}
    {capRead tgt : ℝ} {fresh : Bool} {info : SyncInfo R ℝ} {cs : CodedSend} {fr : Finset ℕ}
    {stamp : ℝ} (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h
      (.received origin (.audio seq first capRead tgt fresh info, cs) fr stamp)) :
    seq < ((adaptiveCodedSolution cfg p).states w la n).handedNext := by
  obtain ⟨msg, hmsg, hc⟩ := inFlight_of_handlesAt hat
  obtain ⟨n', hn', h', s, hsend, hs'⟩ := sent_of_inFlight (adaptiveCodedSolution cfg p) w la n msg
    hmsg
  rw [hc] at hs'
  exact ((audio_of_sendsAt hs hsend).2 _ _ _ _ _ _ hs').trans_le
    (handedNext_mono (adaptiveCodedSolution cfg p) w la hn')

/-- A block that the capture device has handed over was handed over at an event of the run. -/
theorem handed_le_eventTime (hs : w.sender = cfg.sender)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n) {n s : ℕ}
    (hlt : s < ((adaptiveCodedSolution cfg p).states w la (n + 1)).handedNext) :
    w.source.handed s ≤ (adaptiveCodedSolution cfg p).eventTime w la n := by
  obtain ⟨n₀, -, ht, hcount⟩ := handover_step cfg p w la hs hpass s
  rw [← ht]
  refine CodedSolution.eventTime_mono _ w la (not_lt.1 fun hn => ?_)
  have h1 := handedNext_mono (adaptiveCodedSolution cfg p) w la (show n + 1 ≤ n₀ from hn)
  rw [(hostAt_sender cfg p w la hs n₀).1] at hcount
  simp only [hcount] at h1
  omega

/-- The newest block that a receiver knows of after an audio message. -/
theorem rxMax_succ_of_audio {j : H} (hj : j ≠ cfg.sender) {n : ℕ} {origin : H} {seq first : ℕ}
    {capRead tgt : ℝ} {fresh : Bool} {info : SyncInfo R ℝ} {cs : CodedSend} {fr : Finset ℕ}
    {stamp : ℝ} (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n j
      (.received origin (.audio seq first capRead tgt fresh info, cs) fr stamp)) :
    (hostAt cfg p w la (n + 1) j).rxMax
      = some (topAfter cfg (hostAt cfg p w la n j) seq (fr.sort (· ≤ ·))) := by
  rw [hostAt_succ cfg p w la hat]
  obtain ⟨st1, hb1, -, hb2⟩ := stepHost_audio_blockFields cfg p hj (hostAt cfg p w la n j)
    ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)) origin seq first capRead
    tgt fresh info (fr.sort (· ≤ ·)) stamp
  have h1 : st1.rxMax = (hostAt cfg p w la n j).rxMax := (Prod.mk.inj hb1).1
  refine (Prod.mk.inj hb2).1.trans ?_
  rw [(receiveAudio_fields cfg p j st1 _ seq first capRead tgt (fr.sort (· ≤ ·))).1]
  simp only [topAfter, h1]

/-- The newest block that a receiver knows of changes at audio messages only. -/
theorem rxMax_succ_cases {j : H} (hj : j ≠ cfg.sender) (n : ℕ) :
    (∃ origin seq first capRead tgt fresh info cs fr stamp,
      HandlesAt (adaptiveCodedSolution cfg p) w la n j
        (.received origin (.audio seq first capRead tgt fresh info, cs) fr stamp)
      ∧ (hostAt cfg p w la (n + 1) j).rxMax
        = some (topAfter cfg (hostAt cfg p w la n j) seq (fr.sort (· ≤ ·))))
    ∨ (hostAt cfg p w la (n + 1) j).rxMax = (hostAt cfg p w la n j).rxMax := by
  by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la n j obs
  swap
  · exact Or.inr (by rw [hostAt_succ_of_not cfg p w la n j hat])
  obtain ⟨obs, hat⟩ := hat
  by_cases haud : ∃ origin seq first capRead tgt fresh info cs fr stamp,
      obs = .received origin (.audio seq first capRead tgt fresh info, cs) fr stamp
  · obtain ⟨origin, seq, first, capRead, tgt, fresh, info, cs, fr, stamp, rfl⟩ := haud
    exact Or.inl ⟨origin, seq, first, capRead, tgt, fresh, info, cs, fr, stamp, hat,
      rxMax_succ_of_audio hj hat⟩
  · rw [hostAt_succ cfg p w la hat]
    refine Or.inr (Prod.mk.inj (stepHost_blockFields cfg p j (hostAt cfg p w la n j) _
      (Or.inr fun origin seq first capRead tgt fresh info brought stamp hobs => ?_))).1
    cases obs with
    | received o ct fr stp =>
      obtain ⟨c, cs⟩ := ct
      simp only [toObs, Obs.received.injEq] at hobs
      exact haud ⟨o, seq, first, capRead, tgt, fresh, info, cs, fr, stp, by rw [hobs.2.1]⟩
    | handed _ _ => exact absurd hobs nofun
    | asked _ _ _ => exact absurd hobs nofun
    | timer => exact absurd hobs nofun

/-- **A receiver knows of the blocks of the audio messages that it has handled.** -/
theorem le_rxMax_of_audio {j : H} (hj : j ≠ cfg.sender) {n₀ : ℕ} {origin : H} {seq first : ℕ}
    {capRead tgt : ℝ} {fresh : Bool} {info : SyncInfo R ℝ} {cs : CodedSend} {fr : Finset ℕ}
    {stamp : ℝ} (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n₀ j
      (.received origin (.audio seq first capRead tgt fresh info, cs) fr stamp)) {n : ℕ}
    (hn : n₀ < n) : ∃ M, (hostAt cfg p w la n j).rxMax = some M ∧ seq ≤ M := by
  induction hn with
  | refl =>
    have hfold : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a := fun l => by
      induction l with
      | nil => exact fun a => le_rfl
      | cons x l ih => exact fun a => (le_max_left a x).trans (ih _)
    exact ⟨_, rxMax_succ_of_audio hj hat, (hfold _ _).trans (le_max_left _ _)⟩
  | @step n _ ih =>
    obtain ⟨M, hM, hle⟩ := ih
    rcases rxMax_succ_cases hj n with ⟨_, _, _, _, _, _, _, _, _, _, -, hmax⟩ | hmax
    · refine ⟨_, hmax, hle.trans ?_⟩
      simp only [topAfter, hM, Option.getD_some]
      exact le_max_right _ _
    · exact ⟨M, hmax.trans hM, hle⟩

/-- **A receiver knows of blocks handed over only** (`rxMax_handed`): the newest block that it knows
of has been handed over at or before an event of the run. -/
theorem rxMax_handed (hs : w.sender = cfg.sender)
    (hfirst : ∀ b, w.source.first b = b * cfg.capBlock)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n) {j : H}
    (hj : j ≠ cfg.sender) (n : ℕ) : ∀ M, (hostAt cfg p w la n j).rxMax = some M →
      ∃ n' < n, w.source.handed M ≤ (adaptiveCodedSolution cfg p).eventTime w la n' := by
  induction n with
  | zero => exact fun M hM => absurd hM (by simp [hostAt, CodedSolution.states, CodedState.start,
      State.start, runHost, runHostStep, HostState.init])
  | succ n ih =>
    intro M hM
    rcases rxMax_succ_cases (cfg := cfg) (p := p) (w := w) (la := la) hj n with
      ⟨_, seq, _, _, _, _, _, _, fr, _, hat, hmax⟩ | hmax
    swap
    · obtain ⟨n', hn', h⟩ := ih M (hmax.symm.trans hM)
      exact ⟨n', hn'.trans (Nat.lt_succ_self n), h⟩
    refine ⟨n, Nat.lt_succ_self n, ?_⟩
    obtain rfl := Option.some.inj (hmax.symm.trans hM)
    set t := (adaptiveCodedSolution cfg p).eventTime w la n with ht
    have hseq : w.source.handed seq ≤ t := handed_le_eventTime hs hpass
      ((seq_lt_of_handlesAt hs hat).trans_le
        (handedNext_mono (adaptiveCodedSolution cfg p) w la (Nat.le_succ n)))
    have hfr : ∀ s ∈ ((fr.sort (· ≤ ·)).map fun x => x / cfg.capBlock).dedup,
        w.source.handed s ≤ t := fun s hmem => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hmem)
      have hheld : x ∈ ((adaptiveCodedSolution cfg p).states w la (n + 1)).held j := by
        refine views_frames_subset_held (adaptiveCodedSolution cfg p) w la (n + 1) j _
          (by rw [hat]; exact List.mem_append_right _ (List.mem_singleton_self _)) ?_
        exact (Finset.mem_sort _).1 hx
      obtain ⟨b, hxb, n', hn', hc⟩ :=
        coded_held_implies_causal_arrival (adaptiveCodedSolution cfg p) w la hheld
      rw [CaptureDevice.block, hfirst, hfirst, List.mem_range'_1] at hxb
      have hdiv : x / cfg.capBlock = b := Nat.div_eq_of_lt_le hxb.1 (by
        rw [Nat.succ_mul] at hxb ⊢
        omega)
      rw [hdiv]
      exact hc.le.trans (CodedSolution.eventTime_mono _ w la (Nat.le_of_lt_succ hn'))
    have hfold : ∀ (l : List ℕ) (a : ℕ), (∀ s ∈ l, w.source.handed s ≤ t) →
        w.source.handed a ≤ t → w.source.handed (l.foldl max a) ≤ t := fun l => by
      induction l with
      | nil => exact fun a _ ha => ha
      | cons x l ih =>
        intro a hl ha
        refine ih _ (fun s hs => hl s (List.mem_cons_of_mem _ hs)) ?_
        rcases max_choice a x with h | h <;> rw [h]
        exacts [ha, hl x List.mem_cons_self]
    have hbr := hfold _ seq hfr hseq
    unfold topAfter
    dsimp only
    cases hold : (hostAt cfg p w la n j).rxMax with
    | none => simpa using hbr
    | some M' =>
      obtain ⟨n', hn', h⟩ := ih M' hold
      have hM' := h.trans (CodedSolution.eventTime_mono _ w la hn'.le)
      rw [Option.getD_some]
      rcases max_choice (List.foldl max seq
        ((fr.sort (· ≤ ·)).map fun x => x / cfg.capBlock).dedup) M' with h' | h' <;> rw [h']
      exacts [hbr, hM']

end Known

/-! ## What the sender answers -/

section Answers

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **The number of retransmissions that the sender sends before that of block `b`**
(`answersBefore`), when it handles feedback of `origin` that lists the blocks `missing` at the
reading `now`: those of the blocks before `b` in the queue that are in the cache, not stale, and
not on per-block retransmission cooldown. -/
def answersBefore (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (st : HostState H R ℝ)
    (origin : H) (now : ℝ) (missing : List ℕ) (b : ℕ) : ℕ :=
  (((retransmissionQueue st origin missing).take ((retransmissionQueue st origin missing).idxOf b)
    ).foldl (retransmissionStep cfg p st origin now) ([], st.lastRetx origin)).1.length

/-- The retransmissions of a list of blocks come after those before, and they are of blocks in the
cache: not more than blocks of the list in the cache. -/
theorem foldl_retransmissionStep_append (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      ∃ L, (q.foldl (retransmissionStep cfg p st origin now) acc).1 = acc.1 ++ L
        ∧ L.length ≤ (q.filter fun s => decide (s ∈ st.cache.map Prod.fst)).length
  | [], acc => ⟨[], (List.append_nil _).symm, le_rfl⟩
  | s :: q, acc => by
    obtain ⟨L, hL, hlen⟩ := foldl_retransmissionStep_append cfg p st origin now q
      (retransmissionStep cfg p st origin now acc s)
    rw [List.foldl_cons, hL]
    have hle : (q.filter fun s => decide (s ∈ st.cache.map Prod.fst)).length
        ≤ ((s :: q).filter fun s => decide (s ∈ st.cache.map Prod.fst)).length :=
      ((List.sublist_cons_self s q).filter _).length_le
    unfold retransmissionStep
    split_ifs
    · split
      · rename_i x hx
        have hfind := List.find?_some hx
        simp only [decide_eq_true_eq] at hfind
        have hs : decide (s ∈ st.cache.map Prod.fst) = true := decide_eq_true
          (List.mem_map.2 ⟨x, List.mem_of_find?_eq_some hx, hfind.1⟩)
        refine ⟨_, List.append_assoc _ _ _, ?_⟩
        rw [List.filter_cons_of_pos (by exact hs), List.length_append, List.length_singleton,
          List.length_cons]
        omega
      · exact ⟨L, rfl, hlen.trans hle⟩
    · exact ⟨L, rfl, hlen.trans hle⟩

/-- Folding `retransmissionStep` over a list that does not contain `b` keeps `b` off cooldown. -/
theorem foldl_retransmissionStep_not_cooldown (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) {b : ℕ} :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      b ∉ q → onRetxCooldown p.retxCooldown acc.2 now b = false →
      onRetxCooldown p.retxCooldown
        (q.foldl (retransmissionStep cfg p st origin now) acc).2 now b = false
  | [], _, _, hcool => hcool
  | s :: q, acc, hnot, hcool => by
    rw [List.foldl_cons]
    have hne : s ≠ b := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : b ∉ q := fun h => hnot (List.mem_cons_of_mem _ h)
    exact foldl_retransmissionStep_not_cooldown cfg p st origin now q _ hnot'
      (onRetxCooldown_retransmissionStep_of_ne cfg p st origin now acc hne hcool)

/-- Sorting keeps the numbers of a list different. -/
theorem nodup_sortNat : ∀ {l : List ℕ}, l.Nodup → (sortNat l).Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    have hins : ∀ {l : List ℕ}, x ∉ l → l.Nodup → (insertSortedNat x l).Nodup := fun {l} => by
      induction l with
      | nil => exact fun _ _ => List.nodup_singleton x
      | cons y l ih =>
        intro hx hl
        unfold insertSortedNat
        split_ifs
        · exact List.nodup_cons.2 ⟨hx, hl⟩
        · refine List.nodup_cons.2 ⟨fun hmem => ?_, ih (fun h => hx (List.mem_cons_of_mem _ h))
            (List.nodup_cons.1 hl).2⟩
          rcases mem_insertSortedNat.1 hmem with h | h
          · exact hx (h ▸ List.mem_cons_self)
          · exact (List.nodup_cons.1 hl).1 h
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    exact hins (fun hx => h1 (mem_sortNat.1 hx)) (nodup_sortNat h2)

/-- **Fewer retransmissions go out before that of a block than there are blocks in the cache**, when
the block is in the cache. -/
theorem answersBefore_lt {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {st : HostState H R ℝ}
    {origin : H} {now : ℝ} {missing : List ℕ} {b : ℕ} (hb : b ∈ st.cache.map Prod.fst) :
    answersBefore cfg p st origin now missing b < st.cache.length := by
  set q := retransmissionQueue st origin missing with hq
  obtain ⟨L, hL, hlen⟩ := foldl_retransmissionStep_append cfg p st origin now
    (q.take (q.idxOf b)) ([], st.lastRetx origin)
  have hnodup : q.Nodup := nodup_sortNat (List.nodup_dedup _)
  have hnot : b ∉ q.take (q.idxOf b) := fun hmem => by
    obtain ⟨i, hi, hib⟩ := List.mem_take_iff_getElem.1 hmem
    have h := List.not_of_lt_findIdx (p := fun x => x == b) (xs := q) (i := i)
      (lt_of_lt_of_le hi (min_le_left _ _))
    simp [hib] at h
  have hsub : ((q.take (q.idxOf b)).filter fun s => decide (s ∈ st.cache.map Prod.fst)).toFinset
      ⊆ (st.cache.map Prod.fst).toFinset.erase b := fun s hs => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_toFinset.1 hs)
    exact Finset.mem_erase.2 ⟨fun h => hnot (h ▸ h1), List.mem_toFinset.2 (of_decide_eq_true h2)⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup ((hnodup.sublist (List.take_sublist _ _)).filter _),
    Finset.card_erase_of_mem (List.mem_toFinset.2 hb)] at hcard
  have hpos : 0 < (st.cache.map Prod.fst).toFinset.card :=
    Finset.card_pos.2 ⟨b, List.mem_toFinset.2 hb⟩
  have hle := List.toFinset_card_le (st.cache.map Prod.fst)
  rw [List.length_map] at hle
  unfold answersBefore
  rw [← hq, hL, List.nil_append]
  omega

/-- **A block of the cache is answered at once** when `arqBatchCap` is at least `cacheCap`: fewer
than `arqBatchCap` retransmissions go out before its own, whatever the queue. -/
theorem answersBefore_lt_batch {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R}
    {la : ℕ+} (hs : w.sender = cfg.sender) {n : ℕ} {origin : H} {now : ℝ} {missing : List ℕ}
    {b : ℕ} (hcap : p.cacheCap ≤ p.arqBatchCap)
    (hcache : ∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = b) :
    answersBefore cfg p (hostAt cfg p w la n cfg.sender) origin now missing b < p.arqBatchCap := by
  refine (answersBefore_lt (List.mem_map.2 hcache)).trans_le (le_trans ?_ hcap)
  rw [← List.length_map (f := Prod.fst), cache_blocks cfg p w la hs n, List.length_drop]
  omega

/-- **The retransmission of a block follows those before it**: the audio messages of the sender when
it handles feedback that lists a block of its cache that is not stale, not on cooldown, and for
which the batch leaves room. -/
theorem answer_audio {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {st : HostState H R ℝ}
    {now : ℝ} {origin : H} {epoch : ℕ} {missing : List ℕ} {stats : List (Fin R × SpeakerStats)}
    {brought : List ℕ} {stamp : ℝ} {b : ℕ} (hb : b ∈ missing)
    (hcache : ∃ e ∈ st.cache, e.1 = b ∧ now - e.2.2.1 ≤ p.maxLat)
    (hcool : onRetxCooldown p.retxCooldown (st.lastRetx origin) now b = false)
    (hpaced : arqPaced p st origin now = true)
    (hcap : answersBefore cfg p st origin now missing b < p.arqBatchCap) :
    ∃ A msg L, (handlerOutcome cfg p cfg.sender st
        ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio
        = (A ++ [(origin, msg, b / (p.fecK : ℕ), b % (p.fecK : ℕ))]) ++ L
      ∧ A.length = answersBefore cfg p st origin now missing b ∧ msg.lane = .audioRetx := by
  set st1 : HostState H R ℝ :=
    { (if st.ticking then st else { st with epochStart := now }) with
      held := addHeld p.cacheCap
        (if st.ticking then st else { st with epochStart := now }).held brought } with hst1
  set q := retransmissionQueue st origin missing with hq
  set step := retransmissionStep cfg p st origin now with hstep
  have hq1 : retransmissionQueue st1 origin missing = q := by
    rw [hst1]
    split_ifs <;> rfl
  have hstep1 : retransmissionStep cfg p st1 origin now = step := by
    rw [hst1]
    split_ifs <;> rfl
  have hlr1 : st1.lastRetx origin = st.lastRetx origin := by
    rw [hst1]
    split_ifs <;> rfl
  have hbq : b ∈ q := by
    rw [hq, retransmissionQueue, mem_sortNat, List.mem_dedup]
    exact hb
  have hsplit : q = q.take (q.idxOf b) ++ b :: q.drop (q.idxOf b + 1) := by
    have hlt := List.idxOf_lt_length_iff.2 hbq
    conv_lhs => rw [← List.take_append_drop (q.idxOf b) q, List.drop_eq_getElem_cons hlt,
      List.getElem_idxOf hlt]
  have hnot : b ∉ q.take (q.idxOf b) := fun hmem => by
    obtain ⟨i, hi, hib⟩ := List.mem_take_iff_getElem.1 hmem
    have h := List.not_of_lt_findIdx (p := fun x => x == b) (xs := q) (i := i)
      (lt_of_lt_of_le hi (min_le_left _ _))
    simp [hib] at h
  set acc := (q.take (q.idxOf b)).foldl step ([], st.lastRetx origin) with hacc
  have hacc_cool : onRetxCooldown p.retxCooldown acc.2 now b = false :=
    foldl_retransmissionStep_not_cooldown cfg p st origin now (q.take (q.idxOf b))
      ([], st.lastRetx origin) hnot hcool
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2
    (show ∃ e ∈ st.cache, decide (e.1 = b ∧ now - e.2.2.1 ≤ p.maxLat) = true from
      hcache.imp fun e he => ⟨he.1, decide_eq_true he.2⟩))
  have hfind := List.find?_some hx
  simp only [decide_eq_true_eq] at hfind
  set y : H × Msg H R ℝ × ℕ × ℕ := (origin, Msg.audio x.1 x.2.1 x.2.2.1 x.2.2.2 false
    (syncFor cfg p st origin), x.1 / (p.fecK : ℕ), x.1 % (p.fecK : ℕ)) with hy
  have hcond : acc.1.length < p.arqBatchCap ∧
      (!onRetxCooldown p.retxCooldown acc.2 now b) = true := ⟨hcap, by simp [hacc_cool]⟩
  have hadd : step acc b = (acc.1 ++ [y], recordRetx p.cacheCap acc.2 b now) := by
    rw [hstep]
    unfold retransmissionStep
    rw [ite_eq_left hcond, hx]
  obtain ⟨L, hL, -⟩ := foldl_retransmissionStep_append cfg p st origin now
    (q.drop (q.idxOf b + 1)) (acc.1 ++ [y], recordRetx p.cacheCap acc.2 b now)
  have hyb : (origin, y.2.1, b / (p.fecK : ℕ), b % (p.fecK : ℕ)) = y := by
    rw [hy, hfind.1]
  refine ⟨acc.1, y.2.1, L, ?_, rfl, rfl⟩
  have h1 : (handlerOutcome cfg p cfg.sender st
      ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio
      = ((retransmissionQueue st1 origin missing).foldl
          (retransmissionStep cfg p st1 origin now) ([], st1.lastRetx origin)).1 := by
    have hp1 : arqPaced p st1 origin now = true := by rw [hst1]; split_ifs <;> exact hpaced
    unfold handlerOutcome stepReceived
    dsimp only
    rw [ite_eq_left rfl, receiveFeedback_audio cfg p origin st1 now epoch missing stats, hp1]
    simp only [↓reduceIte]
  rw [hyb, h1, hq1, hstep1, hlr1, hsplit, List.foldl_append, List.foldl_cons, ← hacc, hadd]
  exact hL

/-- Any block whose systematic symbol appears in `handlerOutcome.audio` at position
`answersBefore` on lane `.audioRetx` is sent when `.audioRetx` has room up to that position. -/
theorem retransmission_sent_of_answer_audio {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    {st : HostState H R ℝ} {now : ℝ} {origin : H} {epoch : ℕ} {missing : List ℕ}
    {stats : List (Fin R × SpeakerStats)} {brought : List ℕ} {stamp : ℝ} {b : ℕ}
    {A L : List (H × Msg H R ℝ × ℕ × ℕ)} {msg : Msg H R ℝ}
    (haudio : (handlerOutcome cfg p cfg.sender st
        ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio
        = (A ++ [(origin, msg, b / (p.fecK : ℕ), b % (p.fecK : ℕ))]) ++ L)
    (hA : A.length = answersBefore cfg p st origin now missing b) (hlane : msg.lane = .audioRetx)
    (hroom : HasRoom cfg p st.log now .audioRetx origin
      (answersBefore cfg p st origin now missing b + 1)
      ((answersBefore cfg p st origin now missing b + 1) * cfg.capBlock)) :
    ∃ msg', (origin, msg', some (b / (p.fecK : ℕ), b % (p.fecK : ℕ)))
      ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st
        ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).2.sends := by
  set o := handlerOutcome cfg p cfg.sender st
    ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩ with ho
  set y : H × Msg H R ℝ × ℕ × ℕ := (origin, msg, b / (p.fecK : ℕ), b % (p.fecK : ℕ)) with hy
  set g : H × Msg H R ℝ × ℕ × ℕ → H × Msg H R ℝ × Option (ℕ × ℕ) :=
    fun a => (a.1, a.2.1, some a.2.2) with hg
  have hctrl : o.ctrl = [] := by
    rw [ho]
    unfold handlerOutcome stepReceived
    simp only [↓reduceIte]
  have hcands : handlerCands cfg cfg.sender o = (A ++ [y]).map g ++ L.map g := by
    rw [handlerCands, ite_eq_left rfl, hctrl, List.map_nil, List.append_nil, haudio,
      List.map_append]
  have hsends : (stepHost Nat.floor Int.floor cfg p cfg.sender st
      ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).2.sends
      = ((handlerCands cfg cfg.sender o).foldl
        (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now) (o.state.log, [])).2 := rfl
  have hlen : ((A ++ [y]).map g).length = answersBefore cfg p st origin now missing b + 1 := by
    rw [List.length_map, List.length_append, List.length_singleton, hA]
  refine ⟨msg, ?_⟩
  rw [show (origin, msg, some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))) = g y from rfl, hsends, hcands,
    List.foldl_append, show o.state.log = st.log from handlerOutcome_log cfg p cfg.sender st _]
  refine foldl_gateStep_mem _ _ (foldl_gateStep_mem_of_room _ _ (List.mem_map.2 ⟨y,
    List.mem_append_right _ (List.mem_singleton_self y), rfl⟩) ?_ ?_)
  · refine (Nat.add_le_add_left (List.length_filter_le _ _) _).trans ?_
    rw [hlen, show (g y).2.1.lane = .audioRetx from hlane]
    exact hroom.1
  · rw [show (g y).2.1.lane = .audioRetx from hlane]
    refine (Nat.add_le_add_left ?_ _).trans hroom.2
    refine (List.sum_le_length_nsmul _ cfg.capBlock fun z hz => ?_).trans ?_
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
      simp [hg, sendCost]
    · rw [smul_eq_mul, List.length_map]
      exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans hlen.le)

/-- **A request is answered at once when the lane has room for the answers up to it**
(`retransmission_sent`): when the sender handles feedback of host `origin` that lists block `b`, the
block is in the cache, its estimated capture is at most `maxLat` before, it is not on cooldown, and
fewer than `arqBatchCap` retransmissions go out before its own, for which the dedicated `.audioRetx`
lane to `origin` has room, the sender sends the block's systematic symbol to `origin`. -/
theorem retransmission_sent {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {st : HostState H R ℝ}
    {now : ℝ} {origin : H} {epoch : ℕ} {missing : List ℕ} {stats : List (Fin R × SpeakerStats)}
    {brought : List ℕ} {stamp : ℝ} {b : ℕ} (hb : b ∈ missing)
    (hcache : ∃ e ∈ st.cache, e.1 = b ∧ now - e.2.2.1 ≤ p.maxLat)
    (hcool : onRetxCooldown p.retxCooldown (st.lastRetx origin) now b = false)
    (hpaced : arqPaced p st origin now = true)
    (hcap : answersBefore cfg p st origin now missing b < p.arqBatchCap)
    (hroom : HasRoom cfg p st.log now .audioRetx origin
      (answersBefore cfg p st origin now missing b + 1)
      ((answersBefore cfg p st origin now missing b + 1) * cfg.capBlock)) :
    ∃ msg, (origin, msg, some (b / (p.fecK : ℕ), b % (p.fecK : ℕ)))
      ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st
        ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).2.sends := by
  obtain ⟨A, msg, L, haudio, hA, hlane⟩ := answer_audio (cfg := cfg) (p := p) (epoch := epoch)
    (stats := stats) (brought := brought) (stamp := stamp) hb hcache hcool hpaced hcap
  exact retransmission_sent_of_answer_audio haudio hA hlane hroom

/-- Any entry `(b, t)` present after folding `retransmissionStep` over a deduplicated queue `q`
was either already in `acc.2` or was newly recorded with `t = now` when `b ∈ q` passed the cache,
batch, and cooldown checks at its step in `q`. -/
private theorem foldl_retransmissionStep_lastRetx_mem (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (st : HostState H R ℝ) (origin : H) (now : ℝ) :
    ∀ (q : List ℕ), q.Nodup → ∀ (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))
      (b : ℕ) (t : ℝ),
      (b, t) ∈ (q.foldl (retransmissionStep cfg p st origin now) acc).2 →
      (b, t) ∈ acc.2
        ∨ (t = now ∧ b ∈ q ∧ ∃ A msg L,
            (q.foldl (retransmissionStep cfg p st origin now) acc).1
              = (acc.1 ++ A ++ [(origin, msg, b / (p.fecK : ℕ), b % (p.fecK : ℕ))]) ++ L
            ∧ (acc.1 ++ A).length = ((q.take (q.idxOf b)).foldl
                (retransmissionStep cfg p st origin now) acc).1.length
            ∧ msg.lane = .audioRetx)
  | [], _, acc, _, _, hmem => Or.inl hmem
  | s :: q, hnd, acc, b, t, hmem => by
    obtain ⟨hsq, hndq⟩ := List.nodup_cons.1 hnd
    rw [List.foldl_cons] at hmem ⊢
    rcases foldl_retransmissionStep_lastRetx_mem cfg p st origin now q hndq
        (retransmissionStep cfg p st origin now acc s) b t hmem with hprev | hnew
    · by_cases hsb : s = b
      · subst hsb
        unfold retransmissionStep at hprev
        split_ifs at hprev with hcond
        · cases hfind : st.cache.find? fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) with
          | none => rw [hfind] at hprev; exact Or.inl hprev
          | some x =>
            rw [hfind] at hprev
            have hmem' := List.mem_of_mem_drop hprev
            rcases List.mem_append.1 hmem' with hfilt | hsing
            · exact Or.inl (List.mem_filter.1 hfilt).1
            · obtain ⟨-, ht_eq⟩ := Prod.mk.inj (List.mem_singleton.1 hsing)
              have hx1 : x.1 = s := by
                have hf := List.find?_some hfind
                simp only [decide_eq_true_eq] at hf
                exact hf.1
              set y : H × Msg H R ℝ × ℕ × ℕ := (origin, Msg.audio x.1 x.2.1 x.2.2.1 x.2.2.2 false
                (syncFor cfg p st origin), x.1 / (p.fecK : ℕ), x.1 % (p.fecK : ℕ)) with hy
              obtain ⟨L, hL, -⟩ := foldl_retransmissionStep_append cfg p st origin now q
                (acc.1 ++ [y], recordRetx p.cacheCap acc.2 s now)
              refine Or.inr ⟨ht_eq, List.mem_cons_self, [], y.2.1, L, ?_, ?_, rfl⟩
              · have hstep : retransmissionStep cfg p st origin now acc s
                    = (acc.1 ++ [y], recordRetx p.cacheCap acc.2 s now) := by
                  unfold retransmissionStep
                  rw [ite_eq_left hcond, hfind]
                rw [hstep, hL, List.append_nil, hy, hx1]
              · simp [List.idxOf_cons_self]
        · exact Or.inl hprev
      · have hsub : (retransmissionStep cfg p st origin now acc s).2.Subset
            (acc.2 ++ [(s, now)]) := fun z hz => by
          unfold retransmissionStep at hz
          split_ifs at hz
          · split at hz
            · have hm := List.mem_of_mem_drop hz
              rcases List.mem_append.1 hm with hfilt | hsing
              · exact List.mem_append_left _ (List.mem_filter.1 hfilt).1
              · exact List.mem_append_right _ hsing
            · exact List.mem_append_left _ hz
          · exact List.mem_append_left _ hz
        rcases List.mem_append.1 (hsub hprev) with ha | hsing
        · exact Or.inl ha
        · exact absurd (Prod.mk.inj (List.mem_singleton.1 hsing)).1 (Ne.symm hsb)
    · obtain ⟨ht_eq, hbq, A, msg, L, haudio, hlen, hlane⟩ := hnew
      have hsb : s ≠ b := fun h => hsq (h ▸ hbq)
      obtain ⟨A₀, hA₀, -⟩ := foldl_retransmissionStep_append cfg p st origin now [s] acc
      simp only [List.foldl_cons, List.foldl_nil] at hA₀
      refine Or.inr ⟨ht_eq, List.mem_cons_of_mem _ hbq, A₀ ++ A, msg, L, ?_, ?_, hlane⟩
      · rw [haudio, hA₀]; simp only [List.append_assoc]
      · rw [List.idxOf_cons_ne _ hsb, List.take_succ_cons, List.foldl_cons, ← List.append_assoc,
          ← hA₀, hlen]

/-- One step at `cfg.sender` only inserts `(b, t)` into `lastRetx origin` when handling a
`.feedback` from `origin` at reading `t` that emits `b`'s retransmission at position
`answersBefore` on lane `.audioRetx`. -/
private theorem stepHost_lastRetx_mem (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) (origin : H) (b : ℕ) (t : ℝ)
    (hmem : (b, t) ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.lastRetx origin) :
    (b, t) ∈ st.lastRetx origin
      ∨ (t = e.reading ∧ ∃ epoch missing stats brought stamp,
          e.obs = .received origin (.feedback epoch missing stats) brought stamp
          ∧ b ∈ missing
          ∧ ∃ A msg L, (handlerOutcome cfg p cfg.sender st e).audio
              = (A ++ [(origin, msg, b / (p.fecK : ℕ), b % (p.fecK : ℕ))]) ++ L
            ∧ A.length = answersBefore cfg p st origin e.reading missing b
            ∧ msg.lane = .audioRetx) := by
  rcases e with ⟨now, obs⟩
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have hlr0 : st0.lastRetx = st.lastRetx := by rw [hst0]; split_ifs <;> rfl
  have hca0 : st0.cache = st.cache := by rw [hst0]; split_ifs <;> rfl
  have hstep_lr : (stepHost Nat.floor Int.floor cfg p cfg.sender st ⟨now, obs⟩).1.lastRetx
      = (handlerOutcome cfg p cfg.sender st ⟨now, obs⟩).state.lastRetx := by
    cases obs <;> rfl
  rw [hstep_lr] at hmem
  cases obs with
  | handed _ _ => exact Or.inl (by simpa [handlerOutcome, stepHanded, ← hst0, hlr0] using hmem)
  | asked _ _ _ => exact Or.inl (by simpa [handlerOutcome, stepAsked, ← hst0, hlr0] using hmem)
  | timer =>
    unfold handlerOutcome stepTimer at hmem; dsimp only at hmem
    rw [← hst0] at hmem; split_ifs at hmem <;> exact Or.inl (by simpa [hlr0] using hmem)
  | received orig contents brought stamp =>
    unfold handlerOutcome stepReceived at hmem; dsimp only at hmem; rw [← hst0] at hmem
    cases contents with
    | ping _ =>
      rw [apply_ite HostState.lastRetx] at hmem
      exact Or.inl (by simpa [hlr0] using hmem)
    | pong _ _ _ =>
      unfold receivePong at hmem; dsimp only at hmem
      simp only [↓reduceIte] at hmem
      cases hpe : peerEdge p now _ with
      | none => rw [hpe] at hmem; exact Or.inl (by simpa [hlr0] using hmem)
      | some e => rw [hpe] at hmem; exact Or.inl (by simpa [hlr0] using hmem)
    | edgeReport peer est =>
      dsimp only at hmem
      split_ifs at hmem <;> exact Or.inl (by simpa [hlr0] using hmem)
    | sync _ => exact Or.inl (by simpa [applySync, hlr0] using hmem)
    | audio _ _ _ _ _ _ =>
      simp only [↓reduceIte] at hmem; exact Or.inl (by simpa [hlr0] using hmem)
    | feedback epoch missing stats =>
      simp only [↓reduceIte] at hmem
      by_cases horig : orig = origin
      · subst horig
        set st1 : HostState H R ℝ :=
          { st0 with held := addHeld p.cacheCap st0.held brought } with hst1
        have hstep1 :
            retransmissionStep cfg p st1 orig now = retransmissionStep cfg p st orig now :=
          by rw [hst1, hst0]; split_ifs <;> rfl
        have hlr1 : st1.lastRetx orig = st.lastRetx orig := by rw [hst1, hst0]; split_ifs <;> rfl
        by_cases hp : arqPaced p st1 orig now = true
        · have hrf_lr : (receiveFeedback cfg p orig st1 now epoch missing stats).1.lastRetx orig
              = ((retransmissionQueue st orig missing).foldl
                  (retransmissionStep cfg p st orig now) ([], st.lastRetx orig)).2 := by
            unfold receiveFeedback retransmissionQueue
            dsimp only
            rw [Function.update_self, ← hstep1, ← hlr1]
            have hp' : ((st1.log .audioRetx orig).all
                fun x => decide (3 * p.tick / 4 ≤ now - x.1)) = true := hp
            simp only [hp', ↓reduceIte]
            refine congrArg (fun f => (List.foldl f ([], st1.lastRetx orig) _).2) ?_
            funext acc s; unfold retransmissionStep
            by_cases hc : acc.1.length < p.arqBatchCap ∧
                !(onRetxCooldown p.retxCooldown acc.2 now s)
            · rw [ite_eq_left hc, ite_eq_left hc]
              cases st1.cache.find? _ <;> rfl
            · rw [ite_eq_right hc, ite_eq_right hc]
          rw [hrf_lr] at hmem
          rcases foldl_retransmissionStep_lastRetx_mem cfg p st orig now
              (retransmissionQueue st orig missing) (nodup_sortNat (List.nodup_dedup _))
              ([], st.lastRetx orig) b t hmem with
              hold | ⟨ht_eq, hbq, A, msg, L, haudio, hlen, hlane⟩
          · exact Or.inl hold
          · refine Or.inr ⟨ht_eq, epoch, missing, stats, brought, stamp, rfl, ?_, A, msg, L, ?_, ?_,
              hlane⟩
            · rw [retransmissionQueue, mem_sortNat, List.mem_dedup] at hbq; exact hbq
            · have ha : (handlerOutcome cfg p cfg.sender st
                  ⟨now, .received orig (.feedback epoch missing stats) brought stamp⟩).audio
                  = ((retransmissionQueue st1 orig missing).foldl
                      (retransmissionStep cfg p st1 orig now) ([], st1.lastRetx orig)).1 := by
                unfold handlerOutcome stepReceived; dsimp only; rw [← hst0, ite_eq_left rfl]
                rw [receiveFeedback_audio cfg p orig st1 now epoch missing stats, hp]
                simp only [↓reduceIte]
              rw [ha, show retransmissionQueue st1 orig missing = retransmissionQueue st orig
                missing from rfl, hstep1, hlr1, haudio, List.nil_append]
            · simpa [answersBefore] using hlen
        · have hrf_lr : (receiveFeedback cfg p orig st1 now epoch missing stats).1.lastRetx orig
              = st.lastRetx orig := by
            unfold receiveFeedback; dsimp only; rw [Function.update_self]
            have hp' : ((st1.log .audioRetx orig).all
                fun x => decide (3 * p.tick / 4 ≤ now - x.1)) = false := Bool.eq_false_iff.2 hp
            simp only [hp', Bool.false_eq_true, ↓reduceIte, hlr1]
          rw [hrf_lr] at hmem
          exact Or.inl hmem
      · unfold receiveFeedback at hmem; dsimp only at hmem
        rw [Function.update_of_ne (Ne.symm horig)] at hmem
        exact Or.inl (by simpa [hlr0] using hmem)

/-- **Every entry `(b, t)` in `lastRetx origin` at step `n` came from an earlier feedback step
`n' < n`** at clock reading `t`, where `cfg.sender` emitted `b`'s retransmission at position
`answersBefore` on lane `.audioRetx`. -/
theorem mem_lastRetx_imp {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+}
    (origin : H) (b : ℕ) (t : ℝ) :
    ∀ n, (b, t) ∈ (hostAt cfg p w la n cfg.sender).lastRetx origin →
      ∃ n' < n, ∃ epoch missing stats cs brought stamp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n' cfg.sender
          (.received origin (.feedback epoch missing stats, cs) brought stamp)
        ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n') = t
        ∧ b ∈ missing
        ∧ ∃ A msg L,
            (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
              ⟨t, .received origin (.feedback epoch missing stats) (brought.sort (· ≤ ·))
                stamp⟩).audio
              = (A ++ [(origin, msg, b / (p.fecK : ℕ), b % (p.fecK : ℕ))]) ++ L
          ∧ A.length = answersBefore cfg p (hostAt cfg p w la n' cfg.sender) origin t missing b
          ∧ msg.lane = .audioRetx
  | 0, hmem => by
    have h0 : (hostAt cfg p w la 0 cfg.sender).lastRetx origin = [] := rfl
    rw [h0] at hmem; exact absurd hmem List.not_mem_nil
  | n + 1, hmem => by
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
          (((adaptiveCodedSolution cfg p).states w la n).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hh : h = cfg.sender
    · subst hh
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat] at hmem
      rcases stepHost_lastRetx_mem cfg p (hostAt cfg p w la n cfg.sender) _ origin b t hmem with
          hold | ⟨ht, epoch, missing, stats, brought, stamp, hobs, hbm, A, msg, L, haudio, hlen,
            hlane⟩
      · obtain ⟨n', hn', rest⟩ := mem_lastRetx_imp origin b t n hold
        exact ⟨n', hn'.trans (Nat.lt_succ_self n), rest⟩
      · cases obs with
        | handed _ _ => exact absurd hobs nofun
        | asked _ _ _ => exact absurd hobs nofun
        | timer => exact absurd hobs nofun
        | received orig' cont' br' st' =>
          dsimp only [toHostEvent, toObs] at hobs ht
          injection hobs with ho hc hbr hst
          rcases cont' with ⟨m', cs'⟩
          dsimp only at hc
          subst ho; subst hc; subst hst
          refine ⟨n, Nat.lt_succ_self n, epoch, missing, stats, cs', br', st', hat, ht.symm, hbm,
            A, msg, L, ?_, ?_, hlane⟩
          · rw [ht]; exact haudio
          · rw [ht]; exact hlen
    · have hsame : hostAt cfg p w la (n + 1) cfg.sender = hostAt cfg p w la n cfg.sender := by
        unfold hostAt; rw [hviews, Function.update_of_ne (Ne.symm hh)]
      rw [hsame] at hmem
      obtain ⟨n', hn', rest⟩ := mem_lastRetx_imp origin b t n hmem
      exact ⟨n', hn'.trans (Nat.lt_succ_self n), rest⟩

end Answers

end Unisono.Solutions.Adaptive

end
