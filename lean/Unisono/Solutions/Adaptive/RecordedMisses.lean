/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.ReceiverLevels
public import Unisono.Solutions.Adaptive.AlgorithmPlayoutBridge

/-!
# A block that playback has asked for is recorded as late

A host keeps, for each of its speakers, the largest position that the playback of the speaker
has asked for among the positions that pass the age check (`HostState.needTop`). A block whose
first frame lies below it plus the lookahead is recorded with a delay above the level that the
host holds for the speaker (`neededDelay`). This file shows what that gives in every run of the
adaptive algorithm, in every world.

* `le_playTop`, `cand_le_playTop`: one request of a playback block does not lower the largest
  position asked for, and raises it to every position of the block that passes the age check.
* `stepHost_needTop_asked`, `stepHost_needTop_of_ne`, `needTop_mono`: only a request of the
  speaker changes the largest position asked for, and it never goes down.
* `BlockRec.late_of_needed`: a record of a block that lies below the largest position asked for
  plus the lookahead is late at the level of the record.
* `needTop_ge_cand`: after the request of a playback block, the largest position asked for is at
  least the position of every sample of the block that passes the age check.
* `missing_frame_lt_needTop`: the frame that a muted sample lacks lies below the largest position
  asked for plus the lookahead, from the step after the request on.
* `rec_late_of_missing`: every record that the host makes for the block of such a frame after
  the request is late at the level of the record.
* `netList_level`: the level of a record is that of the sender's round with the number of the
  record.
* `receiver_block_status`, `sender_block_status`: before every step, a block is pending at a host
  other than the sender, or the host has made a record of it, or the host knew of a block that is
  not older while it was not ready; the sender has a record of exactly the blocks handed over.
* `some_rec_held`: a host other than the sender holds the blocks that it recorded with a delay.
* `missing_block_recorded`: when a sample is muted for a frame that its host does not hold, the
  host has, before every later step, made a record of the block of the frame that is late at the
  level of the record, or the block is unresolved (`Unresolved`).

What this file does not show: how many blocks are unresolved, how many samples one block mutes,
and what the samples cost.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport

/-! ## The largest position asked for in one request -/

section PlayTop

/-- One output sample in the fold of `playTop`: the state of the playback after it, and the
largest position asked for. -/
def topStep (p : ProtocolParams ℝ) (guard aged : ℝ → Bool) (target : ℕ → ℝ)
    (s : (Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) × ℝ) (k : ℕ) :
    (Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) × ℝ :=
  (playSample p guard (target k) k s.1,
    if aged (playCandPos p (target k) k s.1) then max s.2 (playCandPos p (target k) k s.1)
    else s.2)

theorem playTop_eq (p : ProtocolParams ℝ) (guard aged : ℝ → Bool) (target : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) (outs : List ℕ) (top : ℝ) :
    playTop p guard aged target last lqr outs top
      = (outs.foldl (topStep p guard aged target) ((last, lqr, []), top)).2 := rfl

theorem playCandPos_eq (p : ProtocolParams ℝ) (target : ℝ) (k : ℕ)
    (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) :
    playCandPos p target k acc = (playSampleCand p target k acc).1 := by
  rcases acc with ⟨_ | ⟨k', x⟩, lqr, plays⟩
  · rfl
  · unfold playCandPos playSampleCand
    dsimp only
    split_ifs <;> rfl

theorem foldl_topStep_fst (p : ProtocolParams ℝ) (guard aged : ℝ → Bool) (target : ℕ → ℝ) :
    ∀ (l : List ℕ) (s : (Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) × ℝ),
      (l.foldl (topStep p guard aged target) s).1
        = l.foldl (fun acc k => playSample p guard (target k) k acc) s.1
  | [], _ => rfl
  | k :: l, s => by
    rw [List.foldl_cons, List.foldl_cons]
    exact foldl_topStep_fst p guard aged target l _

theorem le_foldl_topStep_snd (p : ProtocolParams ℝ) (guard aged : ℝ → Bool) (target : ℕ → ℝ) :
    ∀ (l : List ℕ) (s : (Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)) × ℝ),
      s.2 ≤ (l.foldl (topStep p guard aged target) s).2
  | [], _ => le_rfl
  | k :: l, s => by
    rw [List.foldl_cons]
    refine le_trans ?_ (le_foldl_topStep_snd p guard aged target l _)
    unfold topStep
    dsimp only
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

/-- One request does not lower the largest position asked for. -/
theorem le_playTop (p : ProtocolParams ℝ) (guard aged : ℝ → Bool) (target : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) (outs : List ℕ) (top : ℝ) :
    top ≤ playTop p guard aged target last lqr outs top := by
  rw [playTop_eq]
  exact le_foldl_topStep_snd p guard aged target outs ((last, lqr, []), top)

/-- **One request raises the largest position asked for to every position of the block that
passes the age check** (`cand_le_playTop`). -/
theorem cand_le_playTop (p : ProtocolParams ℝ) (guard aged : ℝ → Bool) (target : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) (top : ℝ) {s m k : ℕ} (h1 : s ≤ k) (h2 : k < s + m)
    (hage : aged (playSampleCand p (target k) k
      (playBlockPreState p guard target last lqr s k)).1 = true) :
    (playSampleCand p (target k) k (playBlockPreState p guard target last lqr s k)).1
      ≤ playTop p guard aged target last lqr (List.range' s m) top := by
  rw [playTop_eq, range'_split h1 h2, List.foldl_append, List.foldl_cons]
  refine le_trans ?_ (le_foldl_topStep_snd p guard aged target _ _)
  set st := (List.range' s (k - s)).foldl (topStep p guard aged target) ((last, lqr, []), top)
  have hpre : st.1 = playBlockPreState p guard target last lqr s k :=
    foldl_topStep_fst p guard aged target _ _
  have h2 : (topStep p guard aged target st k).2
      = if aged (playCandPos p (target k) k st.1) then max st.2 (playCandPos p (target k) k st.1)
        else st.2 := rfl
  rw [h2, hpre, playCandPos_eq]
  simp only [hage, ↓reduceIte]
  exact le_max_right _ _

end PlayTop

/-! ## One event of a host -/

section OneEvent

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **A request of speaker `r`** sets the largest position asked for to `playTop`. -/
theorem stepHost_needTop_asked (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ) (rep : ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st ⟨now, .asked r outs rep⟩).1.needTop r
      = playTop p (askedGuard cfg p h st)
        (ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat st.capRef)
        (askedTarget cfg p h st now r outs rep) (st.lastPlayed r) (st.lqr r) outs
        (st.needTop r) := by
  unfold stepHost stepAsked askedGuard askedTarget offsetFromSender
  cases st.ticking <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact Function.update_self ..

omit [DecidableEq H] in
theorem applySync_needTop (st : HostState H R ℝ) (info : SyncInfo R ℝ) :
    (applySync st info).needTop = st.needTop := by
  unfold applySync
  dsimp only
  split_ifs <;> rfl

theorem stepReceived_needTop (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (origin : H) (contents : Msg H R ℝ)
    (brought : List ℕ) (stamp : ℝ) :
    (stepReceived Nat.floor cfg p h st now origin contents brought stamp).state.needTop
      = st.needTop := by
  unfold stepReceived
  cases contents with
  | ping _ => dsimp only; split_ifs <;> rfl
  | pong _ _ _ =>
    dsimp only
    by_cases hh : h = cfg.sender
    · simp only [receivePong, hh, ↓reduceIte]
      cases peerEdge p now _ <;> rfl
    · simp only [receivePong, hh, ↓reduceIte]
  | edgeReport _ _ => dsimp only; split_ifs <;> rfl
  | sync info =>
    dsimp only; split_ifs
    · rfl
    · unfold applySync; dsimp only; split_ifs <;> rfl
  | audio seq first capRead tgtLat fresh info =>
    dsimp only; split_ifs
    · rfl
    · unfold receiveAudio applySync; dsimp only; split_ifs <;> rfl
  | feedback fbEpoch missing stats =>
    dsimp only; split_ifs
    · unfold receiveFeedback; rfl
    · rfl

/-- **Only a request of speaker `r` changes its largest position asked for**. -/
theorem stepHost_needTop_of_ne (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) (r : Fin R)
    (he : ∀ outs rep, e.obs ≠ .asked r outs rep) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.needTop r = st.needTop r := by
  rcases e with ⟨now, obs⟩
  have hinit : (if st.ticking then st else { st with epochStart := now }).needTop
      = st.needTop := by
    split_ifs <;> rfl
  unfold stepHost; dsimp only
  cases obs with
  | handed frames rep => simp only [stepHanded, hinit]
  | asked r' outs rep =>
    have hne : r' ≠ r := fun hr => he outs rep (by rw [hr])
    simp only [stepAsked]
    show Function.update _ r' _ r = _
    rw [Function.update_of_ne (Ne.symm hne), hinit]
  | received origin contents brought stamp =>
    rw [stepReceived_needTop cfg p h _ now origin contents brought stamp, hinit]
  | timer => simp only [stepTimer, hinit]; split_ifs <;> rfl

/-- **The largest position asked for never goes down in an event**. -/
theorem stepHost_needTop_le (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) (r : Fin R) :
    st.needTop r ≤ (stepHost Nat.floor Int.floor cfg p h st e).1.needTop r := by
  by_cases he : ∀ outs rep, e.obs ≠ .asked r outs rep
  · exact (stepHost_needTop_of_ne cfg p h st e r he).ge
  · push Not at he
    obtain ⟨outs, rep, hobs⟩ := he
    rcases e with ⟨now, obs⟩
    dsimp only at hobs
    subst hobs
    rw [stepHost_needTop_asked]
    exact le_playTop ..

omit [DecidableEq H] in
/-- **A record of a block that lies below the largest position asked for plus the lookahead is
late at the level of the record** (`BlockRec.late_of_needed`). -/
theorem BlockRec.late_of_needed (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (r : Fin R)
    (hpad : 0 < estDelayPad cfg) {b : BlockRec}
    (hb : ((b.block * cfg.capBlock : ℕ) : ℝ) < b.top + ((p.lookahead : ℕ) : ℝ)) :
    blockLateAt b.level (b.outcome cfg p r) = true := by
  unfold BlockRec.outcome
  cases hnet : b.net with
  | none => rfl
  | some x =>
    simp only [Option.map_some, blockLateAt, decide_eq_true_eq]
    rw [ite_eq_left hb]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

omit [DecidableEq H] in
theorem recState_needTop (p : ProtocolParams ℝ) (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (recState p st e).needTop = st.needTop := by
  rcases e with ⟨now, obs⟩
  have hinit : (if st.ticking then st else { st with epochStart := now }).needTop
      = st.needTop := by
    split_ifs <;> rfl
  cases obs with
  | received origin contents brought stamp =>
    cases contents with
    | audio seq first capRead tgtLat fresh info =>
      show (applySync _ info).needTop = _
      rw [applySync_needTop]
      exact hinit
    | _ => exact hinit
  | _ => exact hinit

/-- A record keeps the largest position asked for of the state before its event. -/
theorem eventRecs_top (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) (r : Fin R) :
    ∀ b ∈ eventRecs cfg p h st e r, b.top = st.needTop r := by
  intro b hb
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
  exact congrFun (recState_needTop p st e) r

/-- **A record keeps the round and the level of the host** before its event or after it. -/
theorem eventRecs_round (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) (r : Fin R) :
    ∀ b ∈ eventRecs cfg p h st e r, (b.round = st.epochId ∧ b.level = st.levels r)
      ∨ (b.round = (stepHost Nat.floor Int.floor cfg p h st e).1.epochId
        ∧ b.level = (stepHost Nat.floor Int.floor cfg p h st e).1.levels r) := by
  intro b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
  rcases e with ⟨now, obs⟩
  have hinit : (if st.ticking then st else { st with epochStart := now }).epochId = st.epochId
      ∧ (if st.ticking then st else { st with epochStart := now }).levels = st.levels := by
    split_ifs <;> exact ⟨rfl, rfl⟩
  cases obs with
  | handed frames rep => exact Or.inl ⟨hinit.1, congrFun hinit.2 r⟩
  | asked r' outs rep => cases hx
  | timer => cases hx
  | received origin contents brought stamp =>
    cases contents with
    | audio seq first capRead tgtLat fresh info =>
      by_cases hh : h = cfg.sender
      · simp only [eventNet, hh, ↓reduceIte, List.not_mem_nil] at hx
      · right
        obtain ⟨h1, h2⟩ := stepHost_round_eq cfg p h st
          ⟨now, .received origin (.audio seq first capRead tgtLat fresh info) brought stamp⟩
        rw [h1, h2]
        unfold handlerOutcome stepReceived
        simp only [hh, ↓reduceIte]
        unfold receiveAudio
        exact ⟨rfl, rfl⟩
    | ping _ => cases hx
    | pong _ _ _ => cases hx
    | edgeReport _ _ => cases hx
    | sync _ => cases hx
    | feedback _ _ _ => cases hx

end OneEvent

/-! ## The run -/

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-- **The largest position asked for never goes down along the run** (`needTop_mono`). -/
theorem needTop_mono (h : H) (r : Fin R) :
    Monotone fun n => (hostAt cfg p w la n h).needTop r := by
  refine monotone_nat_of_le_succ fun n => ?_
  obtain ⟨h', obs, hat, hother⟩ := hostAt_step cfg p w la n
  by_cases hh : h = h'
  · subst hh
    rw [hostAt_succ cfg p w la hat]
    exact stepHost_needTop_le cfg p h _ _ r
  · rw [hother h hh]

/-- The state of the host of speaker `r` after the request of its block `b`. -/
theorem hostAt_succ_asked {r : Fin R} {b n : ℕ}
    (he : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
      ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.asked r b)) :
    hostAt cfg p w la (n + 1) (w.host r)
      = (stepHost Nat.floor Int.floor cfg p (w.host r) (hostAt cfg p w la n (w.host r))
        ⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).1 := by
  unfold hostAt
  rw [asked_step_views _ w la he, Function.update_self, List.map_append, List.map_singleton,
    runHost_concat]
  rfl

/-- **After the request of a playback block, the largest position asked for is at least the
position of every sample of the block that passes the age check** (`needTop_ge_cand`). -/
theorem needTop_ge_cand {r : Fin R} {b n k : ℕ} (hk : k ∈ (w.speaker r).block b)
    (he : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
      ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.asked r b))
    (hage : ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat
      (hostStateAt cfg p w la (w.host r) n).capRef (stepAskedCand cfg p w la r n b k).1 = true) :
    (stepAskedCand cfg p w la r n b k).1 ≤ (hostAt cfg p w la (n + 1) (w.host r)).needTop r := by
  rw [hostAt_succ_asked cfg p w la he, stepHost_needTop_asked]
  have hmem := (mem_block_iff (w.speaker r) b k).1 hk
  have hlt := (w.speaker r).first_strictMono (Nat.lt_succ_self b)
  exact cand_le_playTop p _ _ _ _ _ _ (s := (w.speaker r).first b)
    (m := (w.speaker r).first (b + 1) - (w.speaker r).first b) hmem.1 (by omega) hage

/-- **The frame that a muted sample lacks lies below the largest position asked for plus the
lookahead** (`missing_frame_lt_needTop`), from the step after the request on. -/
theorem missing_frame_lt_needTop {r : Fin R} {b n k j N : ℕ} (hk : k ∈ (w.speaker r).block b)
    (he : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
      ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.asked r b))
    (hage : ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat
      (hostStateAt cfg p w la (w.host r) n).capRef (stepAskedCand cfg p w la r n b k).1 = true)
    (hj : |(j : ℝ) - (stepAskedCand cfg p w la r n b k).1| < (p.lookahead : ℕ))
    (hN : n + 1 ≤ N) :
    (((j / cfg.capBlock) * cfg.capBlock : ℕ) : ℝ)
      < (hostAt cfg p w la N (w.host r)).needTop r + ((p.lookahead : ℕ) : ℝ) := by
  have h1 := needTop_ge_cand cfg p w la hk he hage
  have h2 := needTop_mono cfg p w la (w.host r) r hN
  have h3 : (((j / cfg.capBlock) * cfg.capBlock : ℕ) : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self j cfg.capBlock
  have h4 := (abs_lt.1 hj).2
  dsimp only at h2
  linarith

/-- The records of a speaker after an event of its host. -/
theorem netList_succ_handles {n : ℕ} {r : Fin R}
    {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n (cfg.host r) obs) :
    netList cfg p w la (n + 1) r = netList cfg p w la n r
      ++ eventRecs cfg p (cfg.host r) (hostAt cfg p w la n (cfg.host r))
        ⟨(w.clock (cfg.host r)).read ((adaptiveCodedSolution cfg p).eventTime w la n),
          toObs obs⟩ r := by
  unfold netList
  rw [hat, List.map_append, List.map_singleton, viewRecs_concat]
  rfl

/-- The records of a speaker after an event of another host. -/
theorem netList_succ_of_not {n : ℕ} {r : Fin R}
    (hnot : ¬ ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la n (cfg.host r) obs) :
    netList cfg p w la (n + 1) r = netList cfg p w la n r := by
  obtain ⟨h', obs, hviews, -⟩ := states_succ_cases (adaptiveCodedSolution cfg p) w la n
  by_cases hh : cfg.host r = h'
  · exact absurd ⟨obs, by rw [HandlesAt, hviews, hh, Function.update_self]⟩ hnot
  · unfold netList
    rw [hviews, Function.update_of_ne hh]

/-- **The records made from step `n` on keep a largest position asked for that is at least that
of step `n`**. -/
theorem netList_suffix_top (r : Fin R) {n N : ℕ} (h : n ≤ N) :
    ∃ l, netList cfg p w la N r = netList cfg p w la n r ++ l
      ∧ ∀ b ∈ l, (hostAt cfg p w la n (cfg.host r)).needTop r ≤ b.top := by
  induction N, h using Nat.le_induction with
  | base => exact ⟨[], (List.append_nil _).symm, fun b hb => by cases hb⟩
  | succ N hN ih =>
    obtain ⟨l, hl, hl2⟩ := ih
    by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la N (cfg.host r) obs
    · obtain ⟨obs, hat⟩ := hat
      refine ⟨l ++ _, by rw [netList_succ_handles cfg p w la hat, hl, List.append_assoc],
        fun b hb => ?_⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact hl2 b hb
      · rw [eventRecs_top cfg p _ _ _ r b hb]
        exact needTop_mono cfg p w la (cfg.host r) r hN
    · exact ⟨l, by rw [netList_succ_of_not cfg p w la hat, hl], hl2⟩

/-- **The level of a record is that of the sender's round with the number of the record**. -/
theorem netList_level (r : Fin R) (N : ℕ) :
    ∀ b ∈ netList cfg p w la N r, b.level = roundLevels cfg p w la b.round r := by
  induction N with
  | zero => intro b hb; cases hb
  | succ N ih =>
    by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la N (cfg.host r) obs
    · obtain ⟨obs, hat⟩ := hat
      intro b hb
      rw [netList_succ_handles cfg p w la hat] at hb
      rcases List.mem_append.1 hb with hb | hb
      · exact ih b hb
      · rcases eventRecs_round cfg p _ _ _ r b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, host_levels_eq_roundLevels]
        · rw [h1, h2, ← hostAt_succ cfg p w la hat, host_levels_eq_roundLevels]
    · rw [netList_succ_of_not cfg p w la hat]
      exact ih

/-- **Every record that the host makes for the block of a frame that a muted sample lacks, after
the request, is late at the level of the record** (`rec_late_of_missing`). -/
theorem rec_late_of_missing (hpad : 0 < estDelayPad cfg) {r : Fin R}
    (hhost : w.host r = cfg.host r) {b n k j N : ℕ} (hk : k ∈ (w.speaker r).block b)
    (he : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
      ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.asked r b))
    (hage : ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat
      (hostStateAt cfg p w la (w.host r) n).capRef (stepAskedCand cfg p w la r n b k).1 = true)
    (hj : |(j : ℝ) - (stepAskedCand cfg p w la r n b k).1| < (p.lookahead : ℕ))
    (hN : n + 1 ≤ N) :
    ∃ l, netList cfg p w la N r = netList cfg p w la (n + 1) r ++ l
      ∧ ∀ x ∈ l, x.block = j / cfg.capBlock →
        blockLateAt x.level (x.outcome cfg p r) = true := by
  obtain ⟨l, hl, hl2⟩ := netList_suffix_top cfg p w la r hN
  refine ⟨l, hl, fun x hx hblock => BlockRec.late_of_needed cfg p r hpad ?_⟩
  have h1 := missing_frame_lt_needTop cfg p w la hk he hage hj le_rfl
  have h2 := hl2 x hx
  rw [hhost] at h1
  rw [hblock]
  linarith

end Run

/-! ## The blocks that a receiver has not seen -/

section Classify

variable {H : Type} {R : ℕ}

/-- **A block is pending at a host** (`Pending`): it is newer than every block that the host
knows of, or it is among the missing blocks of the host. -/
def Pending (st : HostState H R ℝ) (s : ℕ) : Prop :=
  (∀ M, st.rxMax = some M → M < s) ∨ s ∈ st.missing

theorem Pending.congr {st st' : HostState H R ℝ} (h : blockFields st = blockFields st') {s : ℕ}
    (hp : Pending st s) : Pending st' s := by
  have h1 : st.rxMax = st'.rxMax := congrArg Prod.fst h
  have h3 : st.missing = st'.missing := congrArg (fun x => x.2.2) h
  unfold Pending at hp ⊢
  rw [← h1, ← h3]
  exact hp

theorem le_foldl_max : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨le_rfl, fun x hx => by cases hx⟩
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max a b)
    rw [List.foldl_cons]
    refine ⟨(le_max_left a b).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right a x).trans h1
    · exact h2 x hx

variable [DecidableEq H]

/-- **An audio message and a pending block that the host has not seen**
(`receiveAudio_classifies`): the block stays pending, or the host now knows of a block that is
not older and, when it is ready, records an outcome of the block. -/
theorem receiveAudio_classifies (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (seq first : ℕ) (capRead tgtLat : ℝ) (brought : List ℕ)
    {s : ℕ} (hns : s ∉ st.rxSeen) (hp : Pending st s) :
    Pending (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1 s
      ∨ ((∃ M, (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1.rxMax
            = some M ∧ s ≤ M)
        ∧ (st.ready = true → ∃ x ∈ audioNet cfg p h st now seq capRead brought, x.1 = s)) := by
  let bb := (brought.map fun n => n / cfg.capBlock).dedup
  let start := (st.rxMax.map (· + 1)).getD 0
  let mb := bb.foldl max seq
  let top := max mb (st.rxMax.getD mb)
  let seen := (st.rxSeen ++ bb).dedup
  let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
  let open1 := sortNat ((st.missing ++ gap).filter fun s => decide (s ∉ seen))
  have hrx : (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1.rxMax
      = some top := rfl
  have hmiss : (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1.missing
      = open1.filter fun s => decide (top < s + (p.cacheCap - 1)) := rfl
  have hnet : st.ready = true → audioNet cfg p h st now seq capRead brought
      = (bb.filter fun s => decide (s ∉ st.rxSeen ∧ (start ≤ s ∨ s ∈ st.missing))).map
          (fun (s : ℕ) => (s, some (now - offsetFromSender cfg h st now
            - (capRead - ((seq : ℝ) - (s : ℝ)) * cfg.blockDur))))
        ++ (open1.filter fun s => decide (s + (p.cacheCap - 1) ≤ top)).map fun s => (s, none) :=
    fun hr => by
      unfold audioNet
      simp only [hr, ↓reduceIte]
      rfl
  have hstart : (∀ M, st.rxMax = some M → M < s) → start ≤ s := fun hf => by
    show (st.rxMax.map (· + 1)).getD 0 ≤ s
    cases hM : st.rxMax with
    | none => simp
    | some M =>
      have := hf M hM
      simp only [Option.map_some, Option.getD_some]
      omega
  by_cases hle : s ≤ top
  · by_cases hb : s ∈ bb
    · refine Or.inr ⟨⟨top, hrx, hle⟩, fun hr => ?_⟩
      rw [hnet hr]
      refine ⟨(s, some _), List.mem_append_left _ (List.mem_map.2 ⟨s, List.mem_filter.2
        ⟨hb, decide_eq_true ⟨hns, hp.imp_left hstart⟩⟩, rfl⟩), rfl⟩
    · have hseen : s ∉ seen := fun hc =>
        (List.mem_append.1 (List.mem_dedup.1 hc)).elim hns hb
      have hopen : s ∈ open1 := by
        refine mem_sortNat.2 (List.mem_filter.2 ⟨List.mem_append.2 ?_, decide_eq_true hseen⟩)
        rcases hp with hf | hm
        · have h1 := hstart hf
          exact Or.inr (List.mem_filter.2 ⟨List.mem_range'_1.2 ⟨h1, by omega⟩,
            decide_eq_true hseen⟩)
        · exact Or.inl hm
      by_cases hexp : s + (p.cacheCap - 1) ≤ top
      · refine Or.inr ⟨⟨top, hrx, hle⟩, fun hr => ?_⟩
        rw [hnet hr]
        exact ⟨(s, none), List.mem_append_right _ (List.mem_map.2
          ⟨s, List.mem_filter.2 ⟨hopen, decide_eq_true hexp⟩, rfl⟩), rfl⟩
      · refine Or.inl (Or.inr ?_)
        rw [hmiss]
        exact List.mem_filter.2 ⟨hopen, decide_eq_true (not_le.1 hexp)⟩
  · refine Or.inl (Or.inl fun M hM => ?_)
    rw [hrx] at hM
    cases hM
    exact not_le.1 hle

/-- **An audio message at a host other than the sender**: what the host knows of the blocks
afterwards, whether it is ready, and the records that it makes. -/
theorem stepHost_audio_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {h : H}
    (hh : h ≠ cfg.sender) (st : HostState H R ℝ) (now : ℝ) (origin : H) (seq first : ℕ)
    (capRead tgt : ℝ) (fresh : Bool) (info : SyncInfo R ℝ) (brought : List ℕ) (stamp : ℝ)
    (r : Fin R) :
    blockFields (stepHost Nat.floor Int.floor cfg p h st
          ⟨now, .received origin (.audio seq first capRead tgt fresh info) brought stamp⟩).1
        = blockFields (receiveAudio Nat.floor cfg p h
          (recState p st ⟨now, .received origin (.audio seq first capRead tgt fresh info)
            brought stamp⟩) now seq first capRead tgt brought).1
      ∧ (stepHost Nat.floor Int.floor cfg p h st
          ⟨now, .received origin (.audio seq first capRead tgt fresh info) brought stamp⟩).1.ready
        = (recState p st ⟨now, .received origin (.audio seq first capRead tgt fresh info)
            brought stamp⟩).ready
      ∧ eventRecs cfg p h st
          ⟨now, .received origin (.audio seq first capRead tgt fresh info) brought stamp⟩ r
        = (audioNet cfg p h (recState p st ⟨now, .received origin
            (.audio seq first capRead tgt fresh info) brought stamp⟩) now seq capRead
            brought).map (BlockRec.of (recState p st ⟨now, .received origin
              (.audio seq first capRead tgt fresh info) brought stamp⟩) r)
      ∧ blockFields (recState p st ⟨now, .received origin
          (.audio seq first capRead tgt fresh info) brought stamp⟩) = blockFields st := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hstep : ∀ e : HostEvent H R ℝ, blockFields (stepHost Nat.floor Int.floor cfg p h st e).1
        = blockFields (handlerOutcome cfg p h st e).state := fun e => by
      rcases e with ⟨now, obs⟩
      cases obs <;> rfl
    rw [hstep]
    unfold handlerOutcome stepReceived
    dsimp only
    rw [ite_eq_right hh]
    rfl
  · have hstep : ∀ e : HostEvent H R ℝ, (stepHost Nat.floor Int.floor cfg p h st e).1.ready
        = (handlerOutcome cfg p h st e).state.ready := fun e => by
      rcases e with ⟨now, obs⟩
      cases obs <;> rfl
    rw [hstep]
    unfold handlerOutcome stepReceived
    dsimp only
    rw [ite_eq_right hh]
    rfl
  · unfold eventRecs eventNet
    dsimp only
    rw [ite_eq_right hh]
  · have h0 : blockFields (if st.ticking then st else { st with epochStart := now })
        = blockFields st := by
      split_ifs <;> rfl
    exact (applySync_blockFields _ info).trans h0

/-- **After an audio message, no block that the host has seen is pending**
(`receiveAudio_seen_not_pending`), when this held before. -/
theorem receiveAudio_seen_not_pending (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (seq first : ℕ) (capRead tgtLat : ℝ) (brought : List ℕ)
    (hold : ∀ s ∈ st.rxSeen, ¬ Pending st s) :
    ∀ s ∈ (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1.rxSeen,
      ¬ Pending (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1 s := by
  let bb := (brought.map fun n => n / cfg.capBlock).dedup
  let start := (st.rxMax.map (· + 1)).getD 0
  let mb := bb.foldl max seq
  let top := max mb (st.rxMax.getD mb)
  let seen := (st.rxSeen ++ bb).dedup
  let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
  let open1 := sortNat ((st.missing ++ gap).filter fun s => decide (s ∉ seen))
  have hrx : (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1.rxMax
      = some top := rfl
  have hmiss : (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1.missing
      = open1.filter fun s => decide (top < s + (p.cacheCap - 1)) := rfl
  have hseen' : (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1.rxSeen
      = seen.filter fun s => decide (top < s + p.cacheCap) := rfl
  intro s hs hp
  rw [hseen'] at hs
  have hsn : s ∈ seen := (List.mem_filter.1 hs).1
  rcases hp with hf | hm
  · have h1 : top < s := hf top hrx
    rcases List.mem_append.1 (List.mem_dedup.1 hsn) with h2 | h2
    · have h3 : ¬ ∀ M, st.rxMax = some M → M < s := fun hc => hold s h2 (Or.inl hc)
      push Not at h3
      obtain ⟨M, hM, hsM⟩ := h3
      have h4 : M ≤ top := by
        show M ≤ max mb (st.rxMax.getD mb)
        rw [hM]
        exact le_max_right _ _
      omega
    · have h3 : s ≤ mb := (le_foldl_max bb seq).2 s h2
      have h4 : mb ≤ top := le_max_left _ _
      omega
  · rw [hmiss] at hm
    have h1 := (List.mem_filter.1 (mem_sortNat.1 (List.mem_filter.1 hm).1)).2
    exact of_decide_eq_true h1 hsn

/-- The blocks of the outcomes with a delay that an audio message makes a host record have a
frame among those that the message brings. -/
theorem audioNet_some (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (seq : ℕ) (capRead : ℝ) (brought : List ℕ) :
    ∀ y ∈ audioNet cfg p h st now seq capRead brought, ∀ d, y.2 = some d →
      ∃ k ∈ brought, k / cfg.capBlock = y.1 := by
  intro y hy d hd
  unfold audioNet at hy
  dsimp only at hy
  split_ifs at hy
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
      obtain ⟨k, hk, hks⟩ := List.mem_map.1 (List.mem_dedup.1 (List.mem_filter.1 hs).1)
      exact ⟨k, hk, hks⟩
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
      cases hd
  · cases hy

/-- The record of a capture handover is that of the block with the number of the blocks handed
over before, without a delay when the handover brings no frames. -/
theorem eventRecs_handed (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) (r : Fin R) :
    ∃ x, eventRecs cfg p h st ⟨now, .handed frames rep⟩ r = [x] ∧ x.block = st.capCount
      ∧ (frames = [] → x.net = none) := by
  refine ⟨_, rfl, ?_, fun hf => ?_⟩
  · show (if st.ticking then st else { st with epochStart := now }).capCount = st.capCount
    split_ifs <;> rfl
  · subst hf
    rfl

/-- The sender makes records at capture handovers only. -/
theorem eventRecs_sender (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) (r : Fin R)
    (he : ∀ frames rep, e.obs ≠ .handed frames rep) :
    eventRecs cfg p cfg.sender st e r = [] := by
  rcases e with ⟨now, obs⟩
  cases obs with
  | handed frames rep => exact absurd rfl (he frames rep)
  | asked _ _ _ => rfl
  | timer => rfl
  | received origin contents brought stamp =>
    cases contents with
    | audio seq first capRead tgtLat fresh info =>
      unfold eventRecs eventNet
      dsimp only
      rw [ite_eq_left rfl]
      rfl
    | ping _ => rfl
    | pong _ _ _ => rfl
    | edgeReport _ _ => rfl
    | sync _ => rfl
    | feedback _ _ _ => rfl

end Classify

section ClassifyRun

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-- Only the sender handles capture handovers. -/
theorem handed_only_sender {n : ℕ} {h : H} {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h obs) (hh : h ≠ w.sender) :
    ∀ fr rep, obs ≠ .handed fr rep := by
  obtain ⟨h', obs', st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
    coded_step (adaptiveCodedSolution cfg p) w la n
  have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
      = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h'
        (((adaptiveCodedSolution cfg p).states w la n).views h'
          ++ [⟨(w.clock h').read ((adaptiveCodedSolution cfg p).eventTime w la n), obs'⟩]) := by
    rw [hv', handle_views_eq, hv]
  unfold HandlesAt at hat
  by_cases hne : h = h'
  · subst hne
    rw [hviews, Function.update_self] at hat
    have h1 := List.append_cancel_left hat
    simp only [List.cons.injEq, Event.mk.injEq, true_and, and_true] at h1
    subst h1
    rcases hnext with ⟨b, hb, -, -⟩ | ⟨-, hobs⟩
    · exact absurd (hhand b hb).1 hh
    · exact hobs
  · rw [hviews, Function.update_of_ne hne] at hat
    exact absurd hat (by simp)

/-- **No block that a host other than the sender has seen is pending** (`seen_not_pending`). -/
theorem seen_not_pending {h : H} (hh : h ≠ cfg.sender) (m : ℕ) :
    ∀ s ∈ (hostAt cfg p w la m h).rxSeen, ¬ Pending (hostAt cfg p w la m h) s := by
  have htrans : ∀ {a b : HostState H R ℝ}, blockFields a = blockFields b →
      (∀ s ∈ a.rxSeen, ¬ Pending a s) → ∀ s ∈ b.rxSeen, ¬ Pending b s := fun {a b} hab ha s hs hp =>
    ha s (by rw [show a.rxSeen = b.rxSeen from congrArg (fun x => x.2.1) hab]; exact hs)
      (hp.congr hab.symm)
  induction m with
  | zero =>
    intro s hs
    exact absurd hs (by simp [hostAt, CodedSolution.states, CodedState.start, State.start,
      runHost, runHostStep, HostState.init])
  | succ m ih =>
    by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la m h obs
    · obtain ⟨obs, hat⟩ := hat
      set now := (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la m)
      set st := hostAt cfg p w la m h
      have hsucc := hostAt_succ cfg p w la hat
      by_cases haud : ∃ origin seq first capRead tgt fresh info brought stamp,
          toObs obs = .received origin (.audio seq first capRead tgt fresh info) brought stamp
      · obtain ⟨origin, seq, first, capRead, tgt, fresh, info, brought, stamp, hobs⟩ := haud
        rw [hobs] at hsucc
        obtain ⟨st1, hbf0, -, hbf⟩ := stepHost_audio_blockFields cfg p hh st now origin seq first
          capRead tgt fresh info brought stamp
        rw [hsucc]
        exact htrans hbf.symm (receiveAudio_seen_not_pending cfg p h st1 now seq first capRead
          tgt brought (htrans hbf0.symm ih))
      · have hbf := stepHost_blockFields cfg p h st ⟨now, toObs obs⟩
          (Or.inr fun origin seq first capRead tgt fresh info brought stamp hc =>
            haud ⟨origin, seq, first, capRead, tgt, fresh, info, brought, stamp, hc⟩)
        rw [hsucc]
        exact htrans hbf.symm ih
    · rw [hostAt_succ_of_not cfg p w la m _ hat]
      exact ih

/-- **The status of a block at the host of a speaker other than the sender**
(`receiver_block_status`): before every step, the block is pending, or the host has made a
record of it for the speaker, or the host knew of a block that is not older at a step before
which it was not ready. -/
theorem receiver_block_status {r : Fin R} (hh : cfg.host r ≠ cfg.sender) (s m : ℕ) :
    Pending (hostAt cfg p w la m (cfg.host r)) s
      ∨ (∃ x ∈ netList cfg p w la m r, x.block = s)
      ∨ (∃ m' ≤ m, (hostAt cfg p w la m' (cfg.host r)).ready = false
        ∧ ∃ M, (hostAt cfg p w la m' (cfg.host r)).rxMax = some M ∧ s ≤ M) := by
  induction m with
  | zero =>
    refine Or.inl (Or.inl fun M hM => ?_)
    exact absurd hM (by simp [hostAt, CodedSolution.states, CodedState.start, State.start,
      runHost, runHostStep, HostState.init])
  | succ m ih =>
    rcases ih with hp | ⟨x, hx, hxs⟩ | ⟨m', hm', h1⟩
    · have hseen : s ∉ (hostAt cfg p w la m (cfg.host r)).rxSeen := fun hc =>
        seen_not_pending cfg p w la hh m s hc hp
      by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la m (cfg.host r) obs
      · obtain ⟨obs, hat⟩ := hat
        set now := (w.clock (cfg.host r)).read ((adaptiveCodedSolution cfg p).eventTime w la m)
        set st := hostAt cfg p w la m (cfg.host r) with hst
        have hsucc := hostAt_succ cfg p w la hat
        have hrecs := netList_succ_handles cfg p w la hat
        by_cases haud : ∃ origin seq first capRead tgt fresh info brought stamp,
            toObs obs = .received origin (.audio seq first capRead tgt fresh info) brought stamp
        · obtain ⟨origin, seq, first, capRead, tgt, fresh, info, brought, stamp, hobs⟩ := haud
          rw [hobs] at hsucc hrecs
          obtain ⟨hbf, hready, hev, hbf0⟩ := stepHost_audio_eq cfg p hh st now origin seq first
            capRead tgt fresh info brought stamp r
          set st' := recState p st
            ⟨now, .received origin (.audio seq first capRead tgt fresh info) brought stamp⟩
          have hns : s ∉ st'.rxSeen := by
            rw [show st'.rxSeen = st.rxSeen from congrArg (fun x => x.2.1) hbf0]
            exact hseen
          rcases receiveAudio_classifies cfg p (cfg.host r) st' now seq first capRead tgt brought
            hns (hp.congr hbf0.symm) with hp' | ⟨⟨M, hM, hsM⟩, hrec⟩
          · exact Or.inl (by rw [hsucc]; exact hp'.congr hbf.symm)
          · by_cases hr : st'.ready = true
            · obtain ⟨x, hx, hxs⟩ := hrec hr
              refine Or.inr (Or.inl ⟨BlockRec.of st' r x, ?_, hxs⟩)
              rw [hrecs, hev]
              exact List.mem_append_right _ (List.mem_map_of_mem hx)
            · refine Or.inr (Or.inr ⟨m + 1, le_rfl, ?_, M, ?_, hsM⟩)
              · rw [hsucc, hready]
                exact Bool.eq_false_iff.2 hr
              · rw [hsucc]
                exact (congrArg Prod.fst hbf).trans hM
        · have hbf := stepHost_blockFields cfg p (cfg.host r) st ⟨now, toObs obs⟩
            (Or.inr fun origin seq first capRead tgt fresh info brought stamp hc =>
              haud ⟨origin, seq, first, capRead, tgt, fresh, info, brought, stamp, hc⟩)
          exact Or.inl (by rw [hsucc]; exact hp.congr hbf.symm)
      · exact Or.inl (by rw [hostAt_succ_of_not cfg p w la m _ hat]; exact hp)
    · exact Or.inr (Or.inl
        ⟨x, (netList_prefix cfg p w la (Nat.le_succ m) r).subset hx, hxs⟩)
    · exact Or.inr (Or.inr ⟨m', hm'.trans (Nat.le_succ m), h1⟩)

/-- **A host other than the sender holds the blocks that it has recorded with a delay**
(`some_rec_held`). -/
theorem some_rec_held {r : Fin R} (hh : cfg.host r ≠ cfg.sender) (hs : w.sender = cfg.sender)
    (m : ℕ) : ∀ x ∈ netList cfg p w la m r, ∀ d, x.net = some d →
      Finset.Ico (x.block * cfg.capBlock) ((x.block + 1) * cfg.capBlock)
        ⊆ ((adaptiveCodedSolution cfg p).states w la m).held (cfg.host r) := by
  induction m with
  | zero => intro x hx; cases hx
  | succ m ih =>
    have hmono := codedSolution_held_mono (adaptiveCodedSolution cfg p) w la (cfg.host r)
      (Nat.le_succ m)
    by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la m (cfg.host r) obs
    · obtain ⟨obs, hat⟩ := hat
      intro x hx d hd
      rw [netList_succ_handles cfg p w la hat] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact (ih x hx d hd).trans hmono
      · have hnh := handed_only_sender cfg p w la hat (by rw [hs]; exact hh)
        cases obs with
        | handed fr rep => exact absurd rfl (hnh fr rep)
        | asked _ _ _ => cases hx
        | timer => cases hx
        | received o c fr stamp =>
          rcases c with ⟨c, cs⟩
          cases c with
          | audio seq first capRead tgt fresh info =>
            rw [show toObs (Observation.received o (Msg.audio seq first capRead tgt fresh info,
                cs) fr stamp) = .received o (.audio seq first capRead tgt fresh info)
                (fr.sort (· ≤ ·)) stamp from rfl,
              (stepHost_audio_eq cfg p hh _ _ o seq first capRead tgt fresh info
                (fr.sort (· ≤ ·)) stamp r).2.2.1] at hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            obtain ⟨k, hk, hks⟩ := audioNet_some cfg p _ _ _ _ _ _ y hy d hd
            rw [Finset.mem_sort] at hk
            have he : (⟨(w.clock (cfg.host r)).read
                ((adaptiveCodedSolution cfg p).eventTime w la m),
                .received o (Msg.audio seq first capRead tgt fresh info, cs) fr stamp⟩ :
                Event H R (Msg H R ℝ × CodedSend))
                ∈ ((adaptiveCodedSolution cfg p).states w la (m + 1)).views (cfg.host r) := by
              rw [hat]
              exact List.mem_append_right _ (List.mem_singleton_self _)
            have hclosed := views_blockClosed cfg p w la (m + 1) (cfg.host r) _ he o _ fr stamp
              rfl k hk
            rw [hks] at hclosed
            exact hclosed.trans (views_frames_subset_held _ w la (m + 1) (cfg.host r) _ he)
          | ping _ => cases hx
          | pong _ _ _ => cases hx
          | edgeReport _ _ => cases hx
          | sync _ => cases hx
          | feedback _ _ _ => cases hx
    · rw [netList_succ_of_not cfg p w la hat]
      exact fun x hx d hd => (ih x hx d hd).trans hmono

/-- **The records of a speaker on the sender** (`sender_block_status`): the sender has made a
record for each block handed over, and for no other. -/
theorem sender_block_status {r : Fin R} (hr : cfg.host r = cfg.sender) (m : ℕ) :
    (∀ x ∈ netList cfg p w la m r, x.block < (hostAt cfg p w la m cfg.sender).capCount)
      ∧ ∀ s < (hostAt cfg p w la m cfg.sender).capCount,
        ∃ x ∈ netList cfg p w la m r, x.block = s := by
  induction m with
  | zero => exact ⟨fun x hx => (by cases hx), fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | succ m ih =>
    by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la m (cfg.host r) obs
    · obtain ⟨obs, hat⟩ := hat
      have hrecs := netList_succ_handles cfg p w la hat
      rw [hr] at hat hrecs
      have hsucc := hostAt_succ cfg p w la hat
      by_cases hhand : ∃ fr rep, toObs obs = .handed fr rep
      · obtain ⟨fr, rep, hobs⟩ := hhand
        rw [hobs] at hsucc hrecs
        obtain ⟨x, hx, hxb, -⟩ := eventRecs_handed cfg p cfg.sender
          (hostAt cfg p w la m cfg.sender)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m)) fr rep r
        have hcap := (stepHost_handed_senderFields cfg p cfg.sender
          (hostAt cfg p w la m cfg.sender)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m))
          fr rep).1
        rw [hrecs, hsucc, hcap, hx]
        refine ⟨fun y hy => ?_, fun s hs => ?_⟩
        · rcases List.mem_append.1 hy with hy | hy
          · exact (ih.1 y hy).trans (Nat.lt_succ_self _)
          · rw [List.mem_singleton.1 hy, hxb]
            exact Nat.lt_succ_self _
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | hs
          · obtain ⟨y, hy, hys⟩ := ih.2 s hs
            exact ⟨y, List.mem_append_left _ hy, hys⟩
          · exact ⟨x, List.mem_append_right _ (List.mem_singleton_self x), hxb.trans hs.symm⟩
      · have hne : ∀ fr rep, (⟨(w.clock cfg.sender).read
            ((adaptiveCodedSolution cfg p).eventTime w la m), toObs obs⟩ :
            HostEvent H R ℝ).obs ≠ .handed fr rep := fun fr rep hc => hhand ⟨fr, rep, hc⟩
        have hkeep := congrArg Prod.fst (stepHost_senderFields cfg p cfg.sender
          (hostAt cfg p w la m cfg.sender) _ hne)
        have hcap : (hostAt cfg p w la (m + 1) cfg.sender).capCount
            = (hostAt cfg p w la m cfg.sender).capCount := by
          rw [hsucc]
          exact hkeep
        rw [hrecs, eventRecs_sender cfg p _ _ r hne, List.append_nil, hcap]
        exact ih
    · have hcap : hostAt cfg p w la (m + 1) cfg.sender = hostAt cfg p w la m cfg.sender := by
        rw [← hr]
        exact hostAt_succ_of_not cfg p w la m _ hat
      rw [netList_succ_of_not cfg p w la hat, hcap]
      exact ih

/-- A capture handover that a host handles is that of the next block. -/
theorem handed_obs_eq {n : ℕ} {h : H} {fr : List (ℕ × ℝ)} {rep : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h (.handed fr rep)) :
    fr = (w.source.brings ((adaptiveCodedSolution cfg p).states w la n).handedNext).map
      fun k => (k, w.target k) := by
  obtain ⟨h', obs', st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
    coded_step (adaptiveCodedSolution cfg p) w la n
  have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
      = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h'
        (((adaptiveCodedSolution cfg p).states w la n).views h'
          ++ [⟨(w.clock h').read ((adaptiveCodedSolution cfg p).eventTime w la n), obs'⟩]) := by
    rw [hv', handle_views_eq, hv]
  unfold HandlesAt at hat
  by_cases hne : h = h'
  · subst hne
    rw [hviews, Function.update_self] at hat
    have h1 := List.append_cancel_left hat
    simp only [List.cons.injEq, Event.mk.injEq, true_and, and_true] at h1
    subst h1
    rcases hnext with ⟨b, hb, -, hb0⟩ | ⟨-, hobs⟩
    · rw [hb0]
      exact (Observation.handed.inj (hhand b hb).2.1).1
    · exact absurd rfl (hobs fr rep)
  · rw [hviews, Function.update_of_ne hne] at hat
    exact absurd hat (by simp)

/-- **The sender records a delay only for a block whose handover brings its frames**
(`sender_rec_brought`). -/
theorem sender_rec_brought {r : Fin R} (hr : cfg.host r = cfg.sender) (hs : w.sender = cfg.sender)
    (m : ℕ) : ∀ x ∈ netList cfg p w la m r, ∀ d, x.net = some d →
      w.source.brings x.block ≠ [] := by
  induction m with
  | zero => intro x hx; cases hx
  | succ m ih =>
    by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la m (cfg.host r) obs
    · obtain ⟨obs, hat⟩ := hat
      have hrecs := netList_succ_handles cfg p w la hat
      rw [hr] at hat hrecs
      intro x hx d hd
      rw [hrecs] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ih x hx d hd
      · cases obs with
        | handed fr rep =>
          obtain ⟨y, hy, hyb, hnone⟩ := eventRecs_handed cfg p cfg.sender
            (hostAt cfg p w la m cfg.sender)
            ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m)) fr rep r
          have hxy : x = y := by
            have h1 : x ∈ [y] := hy ▸ hx
            exact List.mem_singleton.1 h1
          subst hxy
          rw [hyb, (hostAt_sender cfg p w la hs m).1]
          intro h0
          have hfr := handed_obs_eq cfg p w la hat
          rw [h0] at hfr
          rw [hnone hfr] at hd
          cases hd
        | asked _ _ _ =>
          rw [eventRecs_sender cfg p _ _ r (fun fr rep hc => by cases hc)] at hx
          cases hx
        | timer =>
          rw [eventRecs_sender cfg p _ _ r (fun fr rep hc => by cases hc)] at hx
          cases hx
        | received _ _ _ _ =>
          rw [eventRecs_sender cfg p _ _ r (fun fr rep hc => by cases hc)] at hx
          cases hx
    · rw [netList_succ_of_not cfg p w la hat]
      exact ih

/-- A request of a playback block makes no record. -/
theorem netList_succ_asked {r' : Fin R} {b n : ℕ}
    (he : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
      ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.asked r' b))
    (r : Fin R) : netList cfg p w la (n + 1) r = netList cfg p w la n r := by
  unfold netList
  rw [asked_step_views _ w la he]
  by_cases hh : cfg.host r = w.host r'
  · rw [hh, Function.update_self, List.map_append, List.map_singleton, viewRecs_concat]
    exact List.append_nil _
  · rw [Function.update_of_ne hh]

/-- **A block has no record yet for a reason that passes** (`Unresolved`): the sender has not
been handed it yet; or at a host other than the sender it is pending, or the host knew of a
block that is not older at a step before which it was not ready. -/
def Unresolved (r : Fin R) (s N : ℕ) : Prop :=
  (cfg.host r = cfg.sender ∧ (hostAt cfg p w la N cfg.sender).capCount ≤ s)
    ∨ (cfg.host r ≠ cfg.sender ∧ (Pending (hostAt cfg p w la N (cfg.host r)) s
      ∨ ∃ m' ≤ N, (hostAt cfg p w la m' (cfg.host r)).ready = false
        ∧ ∃ M, (hostAt cfg p w la m' (cfg.host r)).rxMax = some M ∧ s ≤ M))

/-- **The block of a frame that a muted sample lacks is recorded as late**
(`missing_block_recorded`). Let the request of a playback block of speaker `r` be handled at
step `n`, let a sample of the block have a position that passes the age check, and let a frame
`j` within the lookahead of the position not be held by the host of `r`. Then before every later
step the host has made a record of the block of `j` for `r` that is late at the level of the
record, or the block is unresolved. -/
theorem missing_block_recorded (hpad : 0 < estDelayPad cfg) (hcb : 0 < cfg.capBlock) {r : Fin R}
    (hhost : w.host r = cfg.host r) (hs : w.sender = cfg.sender)
    (hfirst : ∀ b, w.source.first b = b * cfg.capBlock) {b n k j N : ℕ}
    (hk : k ∈ (w.speaker r).block b)
    (he : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
      ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.asked r b))
    (hage : ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat
      (hostStateAt cfg p w la (w.host r) n).capRef (stepAskedCand cfg p w la r n b k).1 = true)
    (hj : |(j : ℝ) - (stepAskedCand cfg p w la r n b k).1| < (p.lookahead : ℕ))
    (hjh : j ∉ ((adaptiveCodedSolution cfg p).states w la n).held (w.host r))
    (hN : n + 1 ≤ N) :
    (∃ x ∈ netList cfg p w la N r, x.block = j / cfg.capBlock
        ∧ blockLateAt x.level (x.outcome cfg p r) = true)
      ∨ Unresolved cfg p w la r (j / cfg.capBlock) N := by
  obtain ⟨l, hl, hlate⟩ := rec_late_of_missing cfg p w la hpad hhost hk he hage hj hN
  have hn1 := netList_succ_asked cfg p w la he r
  have hjblock : j ∈ Finset.Ico (j / cfg.capBlock * cfg.capBlock)
      ((j / cfg.capBlock + 1) * cfg.capBlock) := by
    have h1 := Nat.lt_mul_div_succ j hcb
    rw [Nat.mul_comm] at h1
    exact Finset.mem_Ico.2 ⟨Nat.div_mul_le_self j cfg.capBlock, h1⟩
  by_cases hr : cfg.host r = cfg.sender
  · obtain ⟨-, h2⟩ := sender_block_status cfg p w la hr N
    by_cases hc : (hostAt cfg p w la N cfg.sender).capCount ≤ j / cfg.capBlock
    · exact Or.inr (Or.inl ⟨hr, hc⟩)
    · obtain ⟨x, hx, hxb⟩ := h2 _ (not_le.1 hc)
      refine Or.inl ⟨x, hx, hxb, ?_⟩
      rw [hl, hn1] at hx
      rcases List.mem_append.1 hx with hx | hx
      · have h3 := (sender_block_status cfg p w la hr n).1 x hx
        cases hnet : x.net with
        | none =>
          unfold BlockRec.outcome
          rw [hnet]
          rfl
        | some d =>
          have hkept := kept_of_brings_ne_nil (sender_rec_brought cfg p w la hr hs n x hx d hnet)
          rw [(hostAt_sender cfg p w la hs n).1] at h3
          have h5 := handed_frames_held (adaptiveCodedSolution cfg p) w la hfirst n x.block h3
            hkept
          rw [hxb] at h5
          exact absurd (by rw [hhost, hr, ← hs]; exact h5 hjblock) hjh
      · exact hlate x hx hxb
  · rcases receiver_block_status cfg p w la hr (j / cfg.capBlock) N with
      hp | ⟨x, hx, hxb⟩ | hu
    · exact Or.inr (Or.inr ⟨hr, Or.inl hp⟩)
    · refine Or.inl ⟨x, hx, hxb, ?_⟩
      rw [hl, hn1] at hx
      rcases List.mem_append.1 hx with hx | hx
      · cases hnet : x.net with
        | none =>
          unfold BlockRec.outcome
          rw [hnet]
          rfl
        | some d =>
          have h3 := some_rec_held cfg p w la hr hs n x hx d hnet
          rw [hxb] at h3
          exact absurd (by rw [hhost]; exact h3 hjblock) hjh
      · exact hlate x hx hxb
    · exact Or.inr (Or.inr ⟨hr, Or.inr hu⟩)

end ClassifyRun

end Unisono.Solutions.Adaptive
