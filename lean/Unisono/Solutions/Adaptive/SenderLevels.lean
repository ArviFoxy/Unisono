/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.LevelsFromObservations
public import Unisono.Solutions.Adaptive.AlgorithmArqRegular

/-!
# The statistics and the levels of the sender in a run

In every run of the adaptive algorithm, in every world:

* `ownStats_succ`: the statistics that the host of a speaker keeps for it only grow, by the
  outcomes that the host records at a step.
* `sender_stats_eq_ownStats`: the statistics that the sender holds for a speaker are those that
  the host of the speaker held at an earlier step (`feedback_handled_stats`: a report that
  arrives was sent by a host other than the sender with its own statistics).
* `obsSeq`, `sender_stats_eq`: the outcomes recorded for a speaker form one sequence, and the
  statistics of the sender are those of a prefix of it.
* `run_paid_le`: hence the decisions that minimise the cumulative cost at the sender at any
  steps `k 0 ≤ k 1 ≤ …` pay at most twice the cumulative cost of any fixed decision plus the
  terms of `obsRecords_paid_le`.
* `sender_round_step`, `sender_levels_eq_stepDecision`: the sender changes its levels only when
  a round ends, and then to the levels of the decision that minimises the cumulative cost at
  that step.

What this file does not show: what the playback of a run costs in terms of these records.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Adaptive.FollowLeader

/-! ## Statistics that grow -/

section Stats

variable {R : ℕ}

/-- `s'` is `s` after more outcomes are recorded. -/
def StatsExtends (maxLat : ℝ) (s s' : SpeakerStats) : Prop :=
  ∃ l : List (Option ℝ), s' = l.foldl (recordOutcome maxLat) s

theorem StatsExtends.refl (maxLat : ℝ) (s : SpeakerStats) : StatsExtends maxLat s s := ⟨[], rfl⟩

theorem StatsExtends.of_eq {maxLat : ℝ} {s s' : SpeakerStats} (h : s' = s) :
    StatsExtends maxLat s s' := ⟨[], h⟩

theorem StatsExtends.trans {maxLat : ℝ} {s s' s'' : SpeakerStats} (h₁ : StatsExtends maxLat s s')
    (h₂ : StatsExtends maxLat s' s'') : StatsExtends maxLat s s'' := by
  obtain ⟨l₁, rfl⟩ := h₁
  obtain ⟨l₂, rfl⟩ := h₂
  exact ⟨l₁ ++ l₂, by rw [List.foldl_append]⟩

/-- Recording outcomes does not lower the number of outcomes recorded. -/
theorem StatsExtends.total_le {maxLat : ℝ} {s s' : SpeakerStats} (h : StatsExtends maxLat s s') :
    s.total ≤ s'.total := by
  obtain ⟨l, rfl⟩ := h
  induction l generalizing s with
  | nil => exact le_rfl
  | cons o l ih =>
    rw [List.foldl_cons]
    refine le_trans ?_ ih
    cases o with
    | none =>
      rw [show recordOutcome maxLat s none = s.recordUnrecovered from rfl, recordUnrecovered_total]
      exact Nat.le_succ _
    | some d =>
      rw [show recordOutcome maxLat s (some d) = s.recordRecovered maxLat d from rfl,
        recordRecovered_total]
      exact Nat.le_succ _

/-- A fold of steps that each extend the statistics of every speaker extends them. -/
theorem foldl_statsExtends {maxLat : ℝ} {α : Type*}
    (F : (Fin R → SpeakerStats) → α → (Fin R → SpeakerStats))
    (hF : ∀ acc a r, StatsExtends maxLat (acc r) (F acc a r)) :
    ∀ (l : List α) (acc : Fin R → SpeakerStats) (r : Fin R),
      StatsExtends maxLat (acc r) (l.foldl F acc r)
  | [], _, _ => .refl _ _
  | a :: l, acc, r => (hF acc a r).trans (foldl_statsExtends F hF l (F acc a) r)

/-- A fold of steps that each keep the statistics of speaker `r` keeps them. -/
theorem foldl_apply_eq {α : Type*} (F : (Fin R → SpeakerStats) → α → (Fin R → SpeakerStats))
    (r : Fin R) (hF : ∀ acc a, F acc a r = acc r) :
    ∀ (l : List α) (acc : Fin R → SpeakerStats), l.foldl F acc r = acc r
  | [], _ => rfl
  | a :: l, acc => (foldl_apply_eq F r hF l (F acc a)).trans (hF acc a)

/-- A fold that updates the statistics of the speakers of a list keeps those of the others. -/
theorem foldl_update_apply_of_notMem (g : (Fin R → SpeakerStats) → Fin R → SpeakerStats)
    {r : Fin R} : ∀ (l : List (Fin R)) (acc : Fin R → SpeakerStats), r ∉ l →
      l.foldl (fun acc a => Function.update acc a (g acc a)) acc r = acc r
  | [], _, _ => rfl
  | a :: l, acc, h => by
    rw [List.foldl_cons,
      foldl_update_apply_of_notMem g l _ fun hm => h (List.mem_cons_of_mem _ hm)]
    exact Function.update_of_ne (fun he => h (by rw [he]; exact List.mem_cons_self)) _ _

/-- A fold that updates the statistics of the speakers of a list without repeats updates those
of each of them once. -/
theorem foldl_update_apply_of_mem (g : Fin R → SpeakerStats → SpeakerStats) {r : Fin R} :
    ∀ (l : List (Fin R)) (acc : Fin R → SpeakerStats), l.Nodup → r ∈ l →
      l.foldl (fun acc a => Function.update acc a (g a (acc a))) acc r = g r (acc r)
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, acc, hn, h => by
    rw [List.foldl_cons]
    rw [List.nodup_cons] at hn
    by_cases hra : r = a
    · subst hra
      rw [foldl_update_apply_of_notMem (fun acc a => g a (acc a)) l _ hn.1, Function.update_self]
    · have hm : r ∈ l := (List.mem_cons.1 h).resolve_left hra
      rw [foldl_update_apply_of_mem g l _ hn.2 hm, Function.update_of_ne hra]

/-- A fold over a list that, for each entry, updates the statistics of every speaker of a list
without repeats is, for each of these speakers, a fold of its own updates. -/
theorem foldl_speakers_apply {α : Type*} {spks : List (Fin R)} (hn : spks.Nodup)
    (g : α → Fin R → SpeakerStats → SpeakerStats) {r : Fin R} (hr : r ∈ spks) :
    ∀ (l : List α) (acc : Fin R → SpeakerStats),
      l.foldl (fun acc a =>
          spks.foldl (fun acc2 r' => Function.update acc2 r' (g a r' (acc2 r'))) acc) acc r
        = l.foldl (fun s a => g a r s) (acc r)
  | [], _ => rfl
  | a :: l, acc => by
    rw [List.foldl_cons, List.foldl_cons, foldl_speakers_apply hn g hr l,
      foldl_update_apply_of_mem (g a) spks acc hn hr]

theorem update_recovered_statsExtends {maxLat : ℝ} (acc : Fin R → SpeakerStats) (r' : Fin R)
    (d : ℝ) (r : Fin R) :
    StatsExtends maxLat (acc r)
      (Function.update acc r' ((acc r').recordRecovered maxLat d) r) := by
  by_cases h : r = r'
  · subst h
    rw [Function.update_self]
    exact ⟨[some d], rfl⟩
  · rw [Function.update_of_ne h]
    exact .refl _ _

theorem update_unrecovered_statsExtends {maxLat : ℝ} (acc : Fin R → SpeakerStats) (r' r : Fin R) :
    StatsExtends maxLat (acc r) (Function.update acc r' (acc r').recordUnrecovered r) := by
  by_cases h : r = r'
  · subst h
    rw [Function.update_self]
    exact ⟨[none], rfl⟩
  · rw [Function.update_of_ne h]
    exact .refl _ _

/-- The step of `receiveFeedback` on the statistics: a report replaces the statistics of its
speaker when it has recorded at least as many outcomes. -/
def keepLarger (acc : Fin R → SpeakerStats) (x : Fin R × SpeakerStats) : Fin R → SpeakerStats :=
  if (acc x.1).total ≤ x.2.total then Function.update acc x.1 x.2 else acc

/-- After the reports of a list, the statistics of a speaker are those before or those of one
of its reports, and have recorded at least as many outcomes as before. -/
theorem foldl_keepLarger (stats : List (Fin R × SpeakerStats)) (acc : Fin R → SpeakerStats)
    (r : Fin R) :
    (stats.foldl keepLarger acc r = acc r
        ∨ ∃ x ∈ stats, x.1 = r ∧ stats.foldl keepLarger acc r = x.2)
      ∧ (acc r).total ≤ (stats.foldl keepLarger acc r).total := by
  induction stats generalizing acc with
  | nil => exact ⟨Or.inl rfl, le_rfl⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (keepLarger acc x)
    have hstep : keepLarger acc x r = acc r
        ∨ (x.1 = r ∧ keepLarger acc x r = x.2 ∧ (acc r).total ≤ x.2.total) := by
      unfold keepLarger
      split_ifs with hle
      · by_cases hr : r = x.1
        · subst hr
          exact Or.inr ⟨rfl, Function.update_self _ _ _, hle⟩
        · exact Or.inl (Function.update_of_ne hr _ _)
      · exact Or.inl rfl
    rcases hstep with h0 | ⟨hx, h0, hle⟩
    · rw [h0] at h1 h2
      exact ⟨h1.imp id fun ⟨y, hy, hyr, he⟩ => ⟨y, List.mem_cons_of_mem _ hy, hyr, he⟩, h2⟩
    · rw [h0] at h1 h2
      refine ⟨Or.inr ?_, hle.trans h2⟩
      rcases h1 with h1 | ⟨y, hy, hyr, he⟩
      · exact ⟨x, List.mem_cons_self, hx, h1⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, hyr, he⟩

end Stats

/-! ## One event of a host -/

section OneEvent

variable {H : Type} {R : ℕ} [DecidableEq H]

theorem mem_speakersOn (cfg : ToldConfig H R ℝ) {h : H} {r : Fin R} :
    r ∈ cfg.speakersOn h ↔ cfg.host r = h := by
  simp [ToldConfig.speakersOn]

omit [DecidableEq H] in
theorem applySync_epochStats (st : HostState H R ℝ) (info : SyncInfo R ℝ) :
    (applySync st info).epochStats = st.epochStats := by
  unfold applySync
  dsimp only
  split_ifs <;> rfl

/-- A pong keeps the round, the levels and the statistics. -/
theorem receivePong_round (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h origin : H)
    (st : HostState H R ℝ) (now : ℝ) (x) :
    (receivePong cfg p h origin st now x).1.epochId = st.epochId
      ∧ (receivePong cfg p h origin st now x).1.levels = st.levels
      ∧ (receivePong cfg p h origin st now x).1.epochStats = st.epochStats := by
  by_cases hh : h = cfg.sender
  · simp only [receivePong, hh, ↓reduceIte]
    cases peerEdge p now _ <;> exact ⟨rfl, rfl, rfl⟩
  · simp only [receivePong, hh, ↓reduceIte, and_self]

/-- A capture handover records outcomes for the speakers of the host only. -/
theorem stepHanded_stats (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) (r : Fin R) :
    StatsExtends p.maxLat (st.epochStats r)
        ((stepHanded cfg p h st now frames rep).state.epochStats r)
      ∧ (r ∉ cfg.speakersOn h →
        (stepHanded cfg p h st now frames rep).state.epochStats r = st.epochStats r) := by
  unfold stepHanded
  dsimp only
  refine ⟨foldl_statsExtends _ (fun acc r' r => ?_) _ _ r,
    fun hr => foldl_update_apply_of_notMem _ _ _ hr⟩
  split_ifs
  · exact update_unrecovered_statsExtends acc r' r
  · exact update_recovered_statsExtends acc r' _ r

/-- An audio message records outcomes for the speakers of the host only. -/
theorem receiveAudio_stats (toNat : ℝ → ℕ) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (seq first : ℕ) (capRead tgtLat : ℝ) (brought : List ℕ)
    (r : Fin R) :
    StatsExtends p.maxLat (st.epochStats r)
        ((receiveAudio toNat cfg p h st now seq first capRead tgtLat brought).1.epochStats r)
      ∧ (r ∉ cfg.speakersOn h →
        (receiveAudio toNat cfg p h st now seq first capRead tgtLat brought).1.epochStats r
          = st.epochStats r) := by
  unfold receiveAudio
  dsimp only
  split_ifs
  · refine ⟨?_, fun hr => ?_⟩
    · refine (foldl_statsExtends _ ?_ _ _ r).trans (foldl_statsExtends _ ?_ _ _ r)
      · intro acc s r'
        exact foldl_statsExtends _
          (fun acc2 r'' r => update_recovered_statsExtends acc2 r'' _ r) _ acc r'
      · intro acc s r'
        exact foldl_statsExtends _
          (fun acc2 r'' r => update_unrecovered_statsExtends acc2 r'' r) _ acc r'
    · exact (foldl_apply_eq _ r (fun acc _ => foldl_update_apply_of_notMem _ _ acc hr) _ _).trans
        (foldl_apply_eq _ r (fun acc _ => foldl_update_apply_of_notMem _ _ acc hr) _ _)
  · exact ⟨.refl _ _, fun _ => rfl⟩

theorem receiveFeedback_epochStats (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (origin : H)
    (st : HostState H R ℝ) (now : ℝ) (ep : ℕ) (missing : List ℕ)
    (stats : List (Fin R × SpeakerStats)) :
    (receiveFeedback cfg p origin st now ep missing stats).1.epochStats
      = stats.foldl keepLarger st.epochStats := rfl

/-- A message other than a report at the sender records outcomes for the speakers of the host
only. -/
theorem stepReceived_stats (toNat : ℝ → ℕ) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (h : H) (st : HostState H R ℝ) (now : ℝ) (origin : H) (contents : Msg H R ℝ)
    (brought : List ℕ) (stamp : ℝ)
    (hfb : h = cfg.sender → ∀ ep miss stats, contents ≠ Msg.feedback ep miss stats) (r : Fin R) :
    StatsExtends p.maxLat (st.epochStats r)
        ((stepReceived toNat cfg p h st now origin contents brought stamp).state.epochStats r)
      ∧ (r ∉ cfg.speakersOn h →
        (stepReceived toNat cfg p h st now origin contents brought stamp).state.epochStats r
          = st.epochStats r) := by
  unfold stepReceived
  cases contents with
  | ping t1 => dsimp only; split_ifs <;> exact ⟨.refl _ _, fun _ => rfl⟩
  | pong t1 t2 t3 =>
    dsimp only
    rw [(receivePong_round cfg p h origin _ now _).2.2]
    exact ⟨.refl _ _, fun _ => rfl⟩
  | edgeReport peer e => dsimp only; split_ifs <;> exact ⟨.refl _ _, fun _ => rfl⟩
  | sync info =>
    dsimp only
    split_ifs
    · exact ⟨.refl _ _, fun _ => rfl⟩
    · rw [applySync_epochStats]
      exact ⟨.refl _ _, fun _ => rfl⟩
  | audio seq first capRead tgtLat fresh info =>
    dsimp only
    split_ifs
    · exact ⟨.refl _ _, fun _ => rfl⟩
    · have h1 := receiveAudio_stats toNat cfg p h
        (applySync { st with held := addHeld p.cacheCap st.held brought } info) now seq first
        capRead tgtLat brought r
      rw [applySync_epochStats] at h1
      exact h1
  | feedback fbEpoch missing stats =>
    dsimp only
    split_ifs with hh
    · exact absurd rfl (hfb hh fbEpoch missing stats)
    · exact ⟨.refl _ _, fun _ => rfl⟩

/-- A report: the statistics of a speaker are those before or those of one of its entries, and
have recorded at least as many outcomes as before. -/
theorem stepReceived_feedback_stats (toNat : ℝ → ℕ) (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (h : H) (st : HostState H R ℝ) (now : ℝ) (origin : H) (ep : ℕ)
    (miss : List ℕ) (stats : List (Fin R × SpeakerStats)) (brought : List ℕ) (stamp : ℝ)
    (r : Fin R) :
    ((stepReceived toNat cfg p h st now origin (.feedback ep miss stats) brought
          stamp).state.epochStats r = st.epochStats r
        ∨ ∃ x ∈ stats, x.1 = r ∧ (stepReceived toNat cfg p h st now origin
          (.feedback ep miss stats) brought stamp).state.epochStats r = x.2)
      ∧ (st.epochStats r).total ≤ ((stepReceived toNat cfg p h st now origin
          (.feedback ep miss stats) brought stamp).state.epochStats r).total := by
  unfold stepReceived
  dsimp only
  split_ifs
  · rw [receiveFeedback_epochStats]
    exact foldl_keepLarger stats _ r
  · exact ⟨Or.inl rfl, le_rfl⟩

theorem stepHost_epochStats (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.epochStats
      = (handlerOutcome cfg p h st e).state.epochStats := by
  rcases e with ⟨now, obs⟩
  cases obs <;> rfl

/-- **An event other than a report at the sender records outcomes for the speakers of the host
only** (`stepHost_stats`). -/
theorem stepHost_stats (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ)
    (hfb : h = cfg.sender → ∀ origin ep miss stats brought stamp,
      e.obs ≠ .received origin (.feedback ep miss stats) brought stamp) (r : Fin R) :
    StatsExtends p.maxLat (st.epochStats r)
        ((stepHost Nat.floor Int.floor cfg p h st e).1.epochStats r)
      ∧ (r ∉ cfg.speakersOn h →
        (stepHost Nat.floor Int.floor cfg p h st e).1.epochStats r = st.epochStats r) := by
  rw [stepHost_epochStats]
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome
  dsimp only
  set st0 := (if st.ticking then st else { st with epochStart := now }) with hst0
  have h0 : st0.epochStats = st.epochStats := by
    rw [hst0]
    split_ifs <;> rfl
  rw [← h0]
  cases obs with
  | handed frames rep => exact stepHanded_stats cfg p h st0 now frames rep r
  | asked r' outs rep => exact ⟨.refl _ _, fun _ => rfl⟩
  | received origin contents brought stamp =>
    exact stepReceived_stats Nat.floor cfg p h st0 now origin contents brought stamp
      (fun hh ep miss stats hc => hfb hh origin ep miss stats brought stamp (by rw [hc])) r
  | timer =>
    have ht : (stepTimer cfg p h st0 now).state.epochStats = st0.epochStats := by
      unfold stepTimer
      dsimp only
      split_ifs <;> rfl
    exact ⟨.of_eq (congrFun ht r), fun _ => congrFun ht r⟩

/-! ### The blocks whose outcomes an event records -/

/-- **The delay recorded for speaker `r`** from the net delay `x` of a block: the time from the
capture of the block to its arrival, in the clock of the sender as the host estimates it, plus
the lead of the speaker, one playback block, the lookahead and the padding `estDelayPad`. -/
def recDelay (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (r : Fin R) (x : ℝ) : ℝ :=
  max 0 (x + cfg.speakerLead r + cfg.outBlockDur r + ((p.lookahead : ℕ) : ℝ) / cfg.rate
    + estDelayPad cfg)

/-- **The blocks whose outcomes an audio message makes a ready host record**, in order: the
blocks that arrive for the first time, each with its net delay, and then the missing blocks that
expire, without one. -/
def audioNet (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H) (st : HostState H R ℝ)
    (now : ℝ) (seq : ℕ) (capRead : ℝ) (brought : List ℕ) : List (ℕ × Option ℝ) :=
  let broughtBlocks := (brought.map fun n => n / cfg.capBlock).dedup
  let start := (st.rxMax.map (· + 1)).getD 0
  let maxBrought := broughtBlocks.foldl max seq
  let top := max maxBrought (st.rxMax.getD maxBrought)
  let newlyArrived := broughtBlocks.filter fun s =>
    decide (s ∉ st.rxSeen ∧ (start ≤ s ∨ s ∈ st.missing))
  let seen := (st.rxSeen ++ broughtBlocks).dedup
  let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
  let open1 := sortNat ((st.missing ++ gap).filter fun s => decide (s ∉ seen))
  let expired := open1.filter fun s => decide (s + (p.cacheCap - 1) ≤ top)
  if st.ready then
    newlyArrived.map (fun (s : ℕ) => (s, some (now - offsetFromSender cfg h st now
        - (capRead - ((seq : ℝ) - (s : ℝ)) * cfg.blockDur))))
      ++ expired.map fun s => (s, none)
  else []

/-- **One recorded block**: the block, its net delay (none for a block that expired), and what the
recording host held when it recorded it: its round, its level for the speaker, and the largest
position that the playback of the speaker had asked for. -/
structure BlockRec where
  /-- The index of the block. -/
  block : ℕ
  /-- The net delay of the block, or none when the block expired. -/
  net : Option ℝ
  /-- The round of the host at the record. -/
  round : ℕ
  /-- The level of the speaker at the host at the record. -/
  level : ℝ
  /-- The largest position that the playback of the speaker had asked for at the record. -/
  top : ℝ

/-- The record of a block with net delay `x.2`, made for speaker `r` in state `st`. -/
def BlockRec.of (st : HostState H R ℝ) (r : Fin R) (x : ℕ × Option ℝ) : BlockRec :=
  ⟨x.1, x.2, st.epochId, st.levels r, st.needTop r⟩

/-- **The outcome that a record counts for speaker `r`**: none for an expired block, and else the
delay `recDelay` of its net delay, raised to the level of the record plus the padding when the
playback had asked for the block already. -/
def BlockRec.outcome (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (r : Fin R) (b : BlockRec) :
    Option ℝ :=
  b.net.map fun x => max (recDelay cfg p r x)
    (if ((b.block * cfg.capBlock : ℕ) : ℝ) < b.top + ((p.lookahead : ℕ) : ℝ)
      then b.level + estDelayPad cfg else 0)

/-- **The statistics after an audio message**: those before, with the outcomes of `audioNet`
recorded for each speaker of the host. -/
theorem receiveAudio_epochStats (toNat : ℝ → ℕ) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (h : H) (st : HostState H R ℝ) (now : ℝ) (seq first : ℕ) (capRead tgtLat : ℝ)
    (brought : List ℕ) {r : Fin R} (hr : r ∈ cfg.speakersOn h) :
    (receiveAudio toNat cfg p h st now seq first capRead tgtLat brought).1.epochStats r
      = ((audioNet cfg p h st now seq capRead brought).map fun x =>
          (BlockRec.of st r x).outcome cfg p r).foldl (recordOutcome p.maxLat)
        (st.epochStats r) := by
  have hn : (cfg.speakersOn h).Nodup := (List.nodup_finRange R).filter _
  unfold receiveAudio audioNet
  dsimp only
  split_ifs with hready
  · refine (foldl_speakers_apply hn (fun (_ : ℕ) _ x => x.recordUnrecovered) hr _ _).trans ?_
    erw [foldl_speakers_apply hn (fun (s : ℕ) r' x => x.recordRecovered p.maxLat
      (max (recDelay cfg p r' (now - offsetFromSender cfg h st now
        - (capRead - ((seq : ℝ) - (s : ℝ)) * cfg.blockDur))) (neededDelay cfg p st r' s))) hr]
    rw [List.map_append, List.foldl_append, List.map_map, List.map_map, List.foldl_map,
      List.foldl_map]
    rfl
  · rfl

/-- **The statistics after a capture handover**: one outcome more for each speaker of the host,
with the net delay from the estimated capture reading of the block to the handover, or none
when the handover brings no frames. -/
theorem stepHanded_epochStats (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) {r : Fin R}
    (hr : r ∈ cfg.speakersOn h) :
    (stepHanded cfg p h st now frames rep).state.epochStats r
      = recordOutcome p.maxLat (st.epochStats r)
        ((BlockRec.of st r (st.capCount, if frames.isEmpty then none
          else some (now - capReadAt cfg p st now frames rep))).outcome cfg p r) := by
  have hn : (cfg.speakersOn h).Nodup := (List.nodup_finRange R).filter _
  unfold stepHanded
  dsimp only
  refine (foldl_update_apply_of_mem (fun r' x => if frames.isEmpty then x.recordUnrecovered
    else x.recordRecovered p.maxLat
      (max (recDelay cfg p r' (now - capReadAt cfg p st now frames rep))
        (neededDelay cfg p st r' st.capCount))) _ _ hn hr).trans ?_
  cases frames.isEmpty <;> rfl

/-- **The state in which host `h` records at an event**: the state before the event, after the
start of the timer, and at an audio message after the frames and the levels that the message
brings are taken in. -/
def recState (p : ProtocolParams ℝ) (st : HostState H R ℝ)
    (e : HostEvent H R ℝ) : HostState H R ℝ :=
  let st0 := if st.ticking then st else { st with epochStart := e.reading }
  match e.obs with
  | .received _ (.audio _ _ _ _ _ info) brought _ =>
      applySync { st0 with held := addHeld p.cacheCap st0.held brought } info
  | _ => st0

/-- **The blocks whose outcomes host `h` records at an event**, each with its net delay or, for
an expired block or a block whose handover brings no frames, without one: the block of a capture
handover, and the blocks of `audioNet` at an audio message that reaches a host other than the
sender. -/
def eventNet (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H) (st : HostState H R ℝ)
    (e : HostEvent H R ℝ) : List (ℕ × Option ℝ) :=
  match e.obs with
  | .handed frames rep =>
      [((recState p st e).capCount, if frames.isEmpty then none
        else some (e.reading - capReadAt cfg p (recState p st e) e.reading frames rep))]
  | .received _ (.audio seq _ capRead _ _ _) brought _ =>
      if h = cfg.sender then []
      else audioNet cfg p h (recState p st e) e.reading seq capRead brought
  | _ => []

/-- **The records that host `h` makes for speaker `r` at an event**. -/
def eventRecs (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H) (st : HostState H R ℝ)
    (e : HostEvent H R ℝ) (r : Fin R) : List BlockRec :=
  (eventNet cfg p h st e).map (BlockRec.of (recState p st e) r)

/-- **The statistics after an event other than a report at the sender**
(`stepHost_epochStats_eq`): those before, with the outcomes of `eventRecs` recorded for each
speaker of the host. -/
theorem stepHost_epochStats_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ)
    (hfb : h = cfg.sender → ∀ origin ep miss stats brought stamp,
      e.obs ≠ .received origin (.feedback ep miss stats) brought stamp) {r : Fin R}
    (hr : r ∈ cfg.speakersOn h) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.epochStats r
      = ((eventRecs cfg p h st e r).map (BlockRec.outcome cfg p r)).foldl
        (recordOutcome p.maxLat) (st.epochStats r) := by
  rw [stepHost_epochStats]
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome eventRecs eventNet recState
  dsimp only
  set st0 := (if st.ticking then st else { st with epochStart := now }) with hst0
  have h0 : st0.epochStats = st.epochStats := by
    rw [hst0]
    split_ifs <;> rfl
  rw [← h0]
  cases obs with
  | handed frames rep => exact stepHanded_epochStats cfg p h st0 now frames rep hr
  | asked r' outs rep => rfl
  | timer =>
    have ht : (stepTimer cfg p h st0 now).state.epochStats = st0.epochStats := by
      unfold stepTimer
      dsimp only
      split_ifs <;> rfl
    exact congrFun ht r
  | received origin contents brought stamp =>
    unfold stepReceived
    cases contents with
    | ping t1 => dsimp only; split_ifs <;> rfl
    | pong t1 t2 t3 =>
      dsimp only
      rw [(receivePong_round cfg p h origin _ now _).2.2]
      rfl
    | edgeReport peer e => dsimp only; split_ifs <;> rfl
    | sync info =>
      dsimp only
      split_ifs
      · rfl
      · rw [applySync_epochStats]
        rfl
    | audio seq first capRead tgtLat fresh info =>
      dsimp only
      split_ifs
      · rfl
      · rw [receiveAudio_epochStats Nat.floor cfg p h _ now seq first capRead tgtLat brought hr,
          applySync_epochStats, List.map_map]
        rfl
    | feedback fbEpoch missing stats =>
      dsimp only
      split_ifs with hh
      · exact absurd rfl (hfb hh origin fbEpoch missing stats brought stamp)
      · rfl

/-- **A report** (`stepHost_feedback_stats`): the statistics of a speaker are those before or
those of one of its entries, and have recorded at least as many outcomes as before. -/
theorem stepHost_feedback_stats (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (origin : H) (ep : ℕ) (miss : List ℕ)
    (stats : List (Fin R × SpeakerStats)) (brought : List ℕ) (stamp : ℝ) (r : Fin R) :
    ((stepHost Nat.floor Int.floor cfg p h st
          ⟨now, .received origin (.feedback ep miss stats) brought stamp⟩).1.epochStats r
          = st.epochStats r
        ∨ ∃ x ∈ stats, x.1 = r ∧ (stepHost Nat.floor Int.floor cfg p h st
          ⟨now, .received origin (.feedback ep miss stats) brought stamp⟩).1.epochStats r = x.2)
      ∧ (st.epochStats r).total ≤ ((stepHost Nat.floor Int.floor cfg p h st
          ⟨now, .received origin (.feedback ep miss stats) brought stamp⟩).1.epochStats
            r).total := by
  have h0 : (if st.ticking then st else { st with epochStart := now }).epochStats
      = st.epochStats := by
    split_ifs <;> rfl
  have h1 := stepReceived_feedback_stats Nat.floor cfg p h
    (if st.ticking then st else { st with epochStart := now }) now origin ep miss stats brought
    stamp r
  rw [h0] at h1
  exact h1

/-- **The round and the levels of the sender at one event**: both stay, or a block has been
captured, the round ends and the levels become those of `chooseCumLevels` for the blocks
captured and the statistics held. -/
theorem stepHost_sender_round (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    ((stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.epochId = st.epochId
        ∧ (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.levels = st.levels)
      ∨ ((stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.epochId = st.epochId + 1
        ∧ 0 < st.capCount
        ∧ (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.levels
          = chooseCumLevels cfg p st.capCount st.epochStats) := by
  have hstep : (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.epochId
        = (handlerOutcome cfg p cfg.sender st e).state.epochId
      ∧ (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.levels
        = (handlerOutcome cfg p cfg.sender st e).state.levels := by
    rcases e with ⟨now, obs⟩
    cases obs <;> exact ⟨rfl, rfl⟩
  rw [hstep.1, hstep.2]
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome
  dsimp only
  set st0 := (if st.ticking then st else { st with epochStart := now }) with hst0
  have h0 : st0.epochId = st.epochId ∧ st0.levels = st.levels ∧ st0.capCount = st.capCount
      ∧ st0.epochStats = st.epochStats := by
    rw [hst0]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rw [← h0.1, ← h0.2.1, ← h0.2.2.1, ← h0.2.2.2]
  cases obs with
  | handed frames rep => exact Or.inl ⟨rfl, rfl⟩
  | asked r outs rep => exact Or.inl ⟨rfl, rfl⟩
  | timer =>
    unfold stepTimer
    dsimp only
    rw [ite_eq_left rfl]
    dsimp only
    by_cases hd : 0 < st0.capCount
        ∧ ((st0.epochId + 1 : ℕ) : ℝ) * p.adaptTime
          ≤ ((st0.capCount - st0.epochCap : ℕ) : ℝ) * cfg.blockDur
    · rw [decide_eq_true hd]
      exact Or.inr ⟨rfl, hd.1, rfl⟩
    · rw [decide_eq_false hd]
      exact Or.inl ⟨rfl, rfl⟩
  | received origin contents brought stamp =>
    unfold stepReceived
    cases contents with
    | ping t1 => dsimp only; split_ifs <;> exact Or.inl ⟨rfl, rfl⟩
    | pong t1 t2 t3 =>
      dsimp only
      exact Or.inl ⟨(receivePong_round cfg p cfg.sender origin _ now _).1,
        (receivePong_round cfg p cfg.sender origin _ now _).2.1⟩
    | edgeReport peer e' => dsimp only; split_ifs <;> exact Or.inl ⟨rfl, rfl⟩
    | sync info =>
      dsimp only
      rw [ite_eq_left rfl]
      exact Or.inl ⟨rfl, rfl⟩
    | audio seq first capRead tgtLat fresh info =>
      dsimp only
      rw [ite_eq_left rfl]
      exact Or.inl ⟨rfl, rfl⟩
    | feedback fbEpoch missing stats =>
      dsimp only
      rw [ite_eq_left rfl]
      exact Or.inl ⟨rfl, rfl⟩

/-- An event does not lower the number of blocks handed over. -/
theorem stepHost_capCount_le (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    st.capCount ≤ (stepHost Nat.floor Int.floor cfg p h st e).1.capCount := by
  rcases e with ⟨now, obs⟩
  by_cases hh : ∃ frames rep, obs = .handed frames rep
  · obtain ⟨frames, rep, rfl⟩ := hh
    rw [(stepHost_handed_senderFields cfg p h st now frames rep).1]
    exact Nat.le_succ _
  · exact (congrArg Prod.fst (stepHost_senderFields cfg p h st ⟨now, obs⟩
      fun f r' hc => hh ⟨f, r', hc⟩)).ge

/-! ### Reports among the sends -/

/-- The control messages of a pong are sync messages. -/
theorem receivePong_ctrl_sync (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h origin : H)
    (st : HostState H R ℝ) (now : ℝ) (x) {c : H × Msg H R ℝ}
    (hc : c ∈ (receivePong cfg p h origin st now x).2) : ∃ info, c.2 = Msg.sync info := by
  by_cases hh : h = cfg.sender
  · simp only [receivePong, hh, ↓reduceIte] at hc
    split at hc
    · dsimp only at hc
      split_ifs at hc
      · rw [List.mem_singleton] at hc
        exact ⟨_, by rw [hc]⟩
      · exact absurd hc List.not_mem_nil
    · exact absurd hc List.not_mem_nil
  · simp only [receivePong, hh, ↓reduceIte] at hc
    exact absurd hc List.not_mem_nil

/-- A report among the control messages of a timer comes from a host other than the sender and
carries its statistics. -/
theorem stepTimer_ctrl_feedback (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) {c : H × Msg H R ℝ}
    (hc : c ∈ (stepTimer cfg p h st now).ctrl) {ep : ℕ} {miss : List ℕ}
    {stats : List (Fin R × SpeakerStats)} (hfb : c.2 = Msg.feedback ep miss stats) :
    h ≠ cfg.sender ∧ stats = (cfg.speakersOn h).map fun r => (r, st.epochStats r) := by
  unfold stepTimer at hc
  dsimp only at hc
  by_cases hh : h = cfg.sender
  · simp only [hh, ↓reduceIte, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | h4
    · cases hfb
    · cases hfb
    · rw [List.mem_filterMap] at h4
      obtain ⟨_, -, hd⟩ := h4
      simp only [Option.map_eq_some_iff] at hd
      obtain ⟨_, -, rfl⟩ := hd
      cases hfb
  · simp only [hh, ↓reduceIte, List.mem_append, List.mem_map] at hc
    rcases hc with ((⟨_, -, rfl⟩ | h2) | h3) | h4
    · cases hfb
    · split_ifs at h2
      · rw [List.mem_filterMap] at h2
        obtain ⟨_, -, hd⟩ := h2
        split_ifs at hd
        simp only [Option.map_eq_some_iff] at hd
        obtain ⟨_, -, rfl⟩ := hd
        cases hfb
      · simp at h2
    · split_ifs at h3
      · simp at h3
      · simp only [List.mem_singleton] at h3
        subst h3
        have hfb' : Msg.feedback st.epochId st.missing
            ((cfg.speakersOn h).map fun r => (r, st.epochStats r))
            = Msg.feedback ep miss stats := hfb
        injection hfb' with _ _ hs
        exact ⟨hh, hs.symm⟩
    · rw [List.mem_filterMap] at h4
      obtain ⟨_, -, hd⟩ := h4
      simp only [Option.map_eq_some_iff] at hd
      obtain ⟨_, -, rfl⟩ := hd
      cases hfb

/-- The control messages of an arrival are no reports. -/
theorem stepReceived_ctrl_not_feedback (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (origin : H) (contents : Msg H R ℝ) (brought : List ℕ)
    (stamp : ℝ) {c : H × Msg H R ℝ}
    (hc : c ∈ (stepReceived Nat.floor cfg p h st now origin contents brought stamp).ctrl)
    (ep : ℕ) (miss : List ℕ) (stats : List (Fin R × SpeakerStats)) :
    c.2 ≠ Msg.feedback ep miss stats := by
  intro hmsg
  cases contents with
  | ping _ => simp [stepReceived] at hc
  | pong _ _ _ =>
    simp only [stepReceived] at hc
    obtain ⟨info, hi⟩ := receivePong_ctrl_sync cfg p h origin _ now _ hc
    rw [hi] at hmsg
    cases hmsg
  | edgeReport _ _ | feedback _ _ _ =>
    simp only [stepReceived] at hc
    split_ifs at hc <;> simp at hc
  | sync _ => simp [stepReceived] at hc
  | audio _ _ _ _ _ _ =>
    by_cases hh : h = cfg.sender
    · simp [stepReceived, hh] at hc
    · simp only [stepReceived, hh, ↓reduceIte] at hc
      exact (fun stA (hc' : c ∈ (receiveAudio Nat.floor cfg p h stA now _ _ _ _ brought).2) => by
        unfold receiveAudio at hc'; simp at hc') _ hc

/-- The audio symbols of an event are on the audio lanes. -/
theorem handlerOutcome_audio_lane (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) {a : H × Msg H R ℝ × ℕ × ℕ}
    (ha : a ∈ (handlerOutcome cfg p h st e).audio) :
    a.2.1.lane = .audioFresh ∨ a.2.1.lane = .audioRetx := by
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome at ha
  dsimp only at ha
  generalize (if st.ticking then st else { st with epochStart := now }) = st0 at ha
  cases obs with
  | handed frames rep =>
    rw [stepHanded_audio] at ha
    obtain ⟨d, -, hy⟩ := List.mem_flatMap.1 ha
    exact Or.inl ((handedSymbols_spec cfg p _ now frames rep d).2 a hy).2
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
        · exact Or.inr ((foldl_retransmissionStep_spec cfg p _ origin now _ _ (Nat.zero_le _)
            (by simp)).2.1 a ha).2
        · exact absurd ha List.not_mem_nil
      · exact absurd ha List.not_mem_nil

/-- **A report that a host sends carries its statistics** (`stepHost_sends_feedback`), and the
host is not the sender. -/
theorem stepHost_sends_feedback (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) {x : H × Msg H R ℝ × Option (ℕ × ℕ)}
    (hx : x ∈ (stepHost Nat.floor Int.floor cfg p h st e).2.sends) {ep : ℕ} {miss : List ℕ}
    {stats : List (Fin R × SpeakerStats)} (hfb : x.2.1 = Msg.feedback ep miss stats) :
    h ≠ cfg.sender ∧ stats = (cfg.speakersOn h).map fun r => (r, st.epochStats r) := by
  have hcand := mem_handlerCands_of_mem_sends hx
  unfold handlerCands at hcand
  rcases List.mem_append.1 hcand with hmem | hmem
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hmem
    have ha' : a ∈ (handlerOutcome cfg p h st e).audio := by
      split_ifs at ha
      · exact ha
      · exact absurd ha List.not_mem_nil
    have hl := handlerOutcome_audio_lane cfg p h st e ha'
    have hfb' : a.2.1 = Msg.feedback ep miss stats := hfb
    rw [hfb'] at hl
    rcases hl with hl | hl <;> cases hl
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hmem
    have hfb' : c.2 = Msg.feedback ep miss stats := hfb
    rcases e with ⟨now, obs⟩
    unfold handlerOutcome at hc
    dsimp only at hc
    have h0 : (if st.ticking then st else { st with epochStart := now }).epochStats
        = st.epochStats := by
      split_ifs <;> rfl
    cases obs with
    | handed frames rep => exact absurd hc List.not_mem_nil
    | asked r outs rep => exact absurd hc List.not_mem_nil
    | timer =>
      have := stepTimer_ctrl_feedback cfg p h _ now hc hfb'
      rw [h0] at this
      exact this
    | received origin contents brought stamp =>
      exact absurd hfb' (stepReceived_ctrl_not_feedback cfg p h _ now origin contents brought
        stamp hc ep miss stats)

end OneEvent

/-! ## The run -/

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-- One host handles the event of a step, and the states of the others stay. -/
theorem hostAt_step (n : ℕ) :
    ∃ (h' : H) (obs : Observation H R (Msg H R ℝ × CodedSend)),
      HandlesAt (adaptiveCodedSolution cfg p) w la n h' obs
        ∧ ∀ h, h ≠ h' → hostAt cfg p w la (n + 1) h = hostAt cfg p w la n h := by
  obtain ⟨h', obs, hviews, -⟩ := states_succ_cases (adaptiveCodedSolution cfg p) w la n
  refine ⟨h', obs, by rw [HandlesAt, hviews, Function.update_self], fun h hh => ?_⟩
  unfold hostAt
  rw [hviews, Function.update_of_ne hh]

omit [DecidableEq H] in
theorem toObs_eq_feedback {obs : Observation H R (Msg H R ℝ × CodedSend)} {origin : H} {ep : ℕ}
    {miss : List ℕ} {stats : List (Fin R × SpeakerStats)} {brought : List ℕ} {stamp : ℝ}
    (h : toObs obs = .received origin (.feedback ep miss stats) brought stamp) :
    ∃ cs fr, obs = .received origin (.feedback ep miss stats, cs) fr stamp := by
  cases obs with
  | received o c b s =>
    simp only [toObs, Obs.received.injEq] at h
    obtain ⟨rfl, hc, -, rfl⟩ := h
    exact ⟨c.2, b, by rw [← hc]⟩
  | _ => cases h

/-- **A report that arrives was sent by a host other than the sender with the statistics that
it held then** (`feedback_handled_stats`). -/
theorem feedback_handled_stats {n : ℕ} {h origin : H} {ep : ℕ} {miss : List ℕ}
    {stats : List (Fin R × SpeakerStats)} {cs : CodedSend} {fr : Finset ℕ} {stamp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h
      (.received origin (.feedback ep miss stats, cs) fr stamp)) :
    ∃ n' < n, ∃ h', h' ≠ cfg.sender
      ∧ stats = (cfg.speakersOn h').map fun r => (r, (hostAt cfg p w la n' h').epochStats r) := by
  obtain ⟨msg, hmsg, hc⟩ := inFlight_of_handlesAt hat
  obtain ⟨n', hn', h', s, hs, hsc⟩ :=
    sent_of_inFlight (adaptiveCodedSolution cfg p) w la n msg hmsg
  obtain ⟨obs', hat'⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem hs)
  rw [sendsAt_adaptive cfg p w la hat', List.mem_map] at hs
  obtain ⟨x, hx, rfl⟩ := hs
  have hx1 : x.2.1 = Msg.feedback ep miss stats := by
    rw [hc] at hsc
    exact hsc
  obtain ⟨hne, hst⟩ := stepHost_sends_feedback cfg p h' _ _ hx hx1
  exact ⟨n', hn', h', hne, hst⟩

/-- The statistics that the host of speaker `r` keeps for it before step `n`. -/
def ownStats (n : ℕ) (r : Fin R) : SpeakerStats :=
  (hostAt cfg p w la n (cfg.host r)).epochStats r

/-- **The statistics of one speaker at one host over one step**: outcomes are recorded, and none
unless the host is that of the speaker; or the host is the sender, and its statistics stay or
become those that the host of the speaker held at an earlier step. -/
theorem hostAt_stats_step (n : ℕ) (h : H) (r : Fin R) :
    (StatsExtends p.maxLat ((hostAt cfg p w la n h).epochStats r)
          ((hostAt cfg p w la (n + 1) h).epochStats r)
        ∧ (cfg.host r ≠ h → (hostAt cfg p w la (n + 1) h).epochStats r
          = (hostAt cfg p w la n h).epochStats r))
      ∨ (h = cfg.sender
        ∧ ((hostAt cfg p w la (n + 1) h).epochStats r = (hostAt cfg p w la n h).epochStats r
          ∨ ∃ n' < n, cfg.host r ≠ cfg.sender
            ∧ (hostAt cfg p w la (n + 1) h).epochStats r = ownStats cfg p w la n' r)
        ∧ ((hostAt cfg p w la n h).epochStats r).total
          ≤ ((hostAt cfg p w la (n + 1) h).epochStats r).total) := by
  obtain ⟨h', obs, hat, hother⟩ := hostAt_step cfg p w la n
  by_cases hh : h = h'
  · subst hh
    have hsucc := hostAt_succ cfg p w la hat
    by_cases hfbk : h = cfg.sender ∧ ∃ origin ep miss stats brought stamp,
        toObs obs = .received origin (.feedback ep miss stats) brought stamp
    · obtain ⟨hs, origin, ep, miss, stats, brought, stamp, hc⟩ := hfbk
      obtain ⟨cs, fr, rfl⟩ := toObs_eq_feedback hc
      obtain ⟨n', hn', h'', hne, hst⟩ := feedback_handled_stats cfg p w la hat
      have hB := stepHost_feedback_stats cfg p h (hostAt cfg p w la n h)
        ((w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n)) origin ep miss stats
        (fr.sort (· ≤ ·)) stamp r
      rw [hsucc]
      refine Or.inr ⟨hs, ?_, hB.2⟩
      rcases hB.1 with h1 | ⟨x, hx, hxr, hxe⟩
      · exact Or.inl h1
      · rw [hst] at hx
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hx
        have hrr : r' = r := hxr
        subst hrr
        have hhost : cfg.host r' = h'' := (mem_speakersOn cfg).1 hr'
        refine Or.inr ⟨n', hn', hhost ▸ hne, hxe.trans ?_⟩
        unfold ownStats
        rw [hhost]
    · have h1 := stepHost_stats cfg p h (hostAt cfg p w la n h)
        ⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩
        (fun hs origin ep miss stats brought stamp hc =>
          hfbk ⟨hs, origin, ep, miss, stats, brought, stamp, hc⟩) r
      rw [hsucc]
      exact Or.inl ⟨h1.1, fun hne => h1.2 fun hm => hne ((mem_speakersOn cfg).1 hm)⟩
  · rw [hother h hh]
    exact Or.inl ⟨.refl _ _, fun _ => rfl⟩

/-- **The statistics that the host of a speaker keeps for it only grow.** -/
theorem ownStats_succ (n : ℕ) (r : Fin R) :
    StatsExtends p.maxLat (ownStats cfg p w la n r) (ownStats cfg p w la (n + 1) r) := by
  rcases hostAt_stats_step cfg p w la n (cfg.host r) r with h | ⟨hs, h | ⟨n', -, hne, -⟩, -⟩
  · exact h.1
  · exact .of_eq h
  · exact absurd hs hne

/-- **The statistics that the sender holds for a speaker are those that the host of the speaker
held at an earlier step** (`sender_stats_eq_ownStats`). -/
theorem sender_stats_eq_ownStats (n : ℕ) (r : Fin R) :
    ∃ k ≤ n, (hostAt cfg p w la n cfg.sender).epochStats r = ownStats cfg p w la k r := by
  by_cases hr : cfg.host r = cfg.sender
  · exact ⟨n, le_rfl, by unfold ownStats; rw [hr]⟩
  · induction n with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ n ih =>
      obtain ⟨k, hk, hke⟩ := ih
      rcases hostAt_stats_step cfg p w la n cfg.sender r with h | ⟨-, h | ⟨n', hn', -, he⟩, -⟩
      · exact ⟨k, hk.trans (Nat.le_succ n), (h.2 hr).trans hke⟩
      · exact ⟨k, hk.trans (Nat.le_succ n), h.trans hke⟩
      · exact ⟨n', (Nat.le_of_lt hn').trans (Nat.le_succ n), he⟩

/-- The sender never holds fewer outcomes of a speaker than before. -/
theorem sender_total_mono (r : Fin R) :
    Monotone fun n => ((hostAt cfg p w la n cfg.sender).epochStats r).total :=
  monotone_nat_of_le_succ fun n => by
    rcases hostAt_stats_step cfg p w la n cfg.sender r with h | ⟨-, -, h⟩
    · exact h.1.total_le
    · exact h

/-- **The round and the levels of the sender over one step** (`sender_round_step`): both stay,
or a block has been captured, the round ends and the levels become those of `chooseCumLevels`
for the blocks captured and the statistics held. -/
theorem sender_round_step (n : ℕ) :
    ((hostAt cfg p w la (n + 1) cfg.sender).epochId = (hostAt cfg p w la n cfg.sender).epochId
        ∧ (hostAt cfg p w la (n + 1) cfg.sender).levels = (hostAt cfg p w la n cfg.sender).levels)
      ∨ ((hostAt cfg p w la (n + 1) cfg.sender).epochId
          = (hostAt cfg p w la n cfg.sender).epochId + 1
        ∧ 0 < (hostAt cfg p w la n cfg.sender).capCount
        ∧ (hostAt cfg p w la (n + 1) cfg.sender).levels
          = chooseCumLevels cfg p (hostAt cfg p w la n cfg.sender).capCount
            (hostAt cfg p w la n cfg.sender).epochStats) := by
  obtain ⟨h', obs, hat, hother⟩ := hostAt_step cfg p w la n
  by_cases hh : cfg.sender = h'
  · subst hh
    rw [hostAt_succ cfg p w la hat]
    exact stepHost_sender_round cfg p _ _
  · rw [hother _ hh]
    exact Or.inl ⟨rfl, rfl⟩

/-- The number of blocks handed over to the sender does not decrease. -/
theorem sender_capCount_mono : Monotone fun n => (hostAt cfg p w la n cfg.sender).capCount :=
  monotone_nat_of_le_succ fun n => by
    obtain ⟨h', obs, hat, hother⟩ := hostAt_step cfg p w la n
    by_cases hh : cfg.sender = h'
    · subst hh
      rw [hostAt_succ cfg p w la hat]
      exact stepHost_capCount_le cfg p _ _ _
    · rw [hother _ hh]

/-- The round of the sender does not go back. -/
theorem sender_epochId_mono : Monotone fun n => (hostAt cfg p w la n cfg.sender).epochId :=
  monotone_nat_of_le_succ fun n => by
    rcases sender_round_step cfg p w la n with h | h
    · exact h.1.ge
    · rw [h.1]
      exact Nat.le_succ _

/-- The levels of the sender stay within a round. -/
theorem sender_levels_of_epochId_eq {m m' : ℕ} (hm : m ≤ m')
    (he : (hostAt cfg p w la m cfg.sender).epochId = (hostAt cfg p w la m' cfg.sender).epochId) :
    (hostAt cfg p w la m' cfg.sender).levels = (hostAt cfg p w la m cfg.sender).levels := by
  induction m', hm using Nat.le_induction with
  | base => rfl
  | succ m' hm ih =>
    have h1 := sender_epochId_mono cfg p w la hm
    have h2 := sender_epochId_mono cfg p w la (Nat.le_succ m')
    dsimp only at h1 h2
    rcases sender_round_step cfg p w la m' with h | h
    · rw [h.2]
      exact ih (by omega)
    · omega

/-! ### The sequence of the outcomes of a speaker -/

/-- One event of the view of host `h`: the state after it, and the records made so far for
speaker `r`. -/
def viewRecsStep (h : H) (r : Fin R) (acc : HostState H R ℝ × List BlockRec)
    (e : HostEvent H R ℝ) : HostState H R ℝ × List BlockRec :=
  ((stepHost Nat.floor Int.floor cfg p h acc.1 e).1, acc.2 ++ eventRecs cfg p h acc.1 e r)

/-- **The records that host `h` makes for speaker `r` over the events of a view**, in order. -/
def viewRecs (h : H) (r : Fin R) (view : List (HostEvent H R ℝ)) : List BlockRec :=
  (view.foldl (viewRecsStep cfg p h r) (HostState.init cfg, [])).2

omit w la in
theorem foldl_viewRecsStep_fst (h : H) (r : Fin R) :
    ∀ (view : List (HostEvent H R ℝ)) (s : HostState H R ℝ) (l : List BlockRec)
      (a : HostAction H R ℝ),
    (view.foldl (viewRecsStep cfg p h r) (s, l)).1
      = (view.foldl (fun acc e => stepHost Nat.floor Int.floor cfg p h acc.1 e) (s, a)).1
  | [], _, _, _ => rfl
  | e :: view, s, l, a => by
    rw [List.foldl_cons, List.foldl_cons]
    exact foldl_viewRecsStep_fst h r view _ _ _

omit w la in
/-- One more event adds the records that it makes in the state after the view. -/
theorem viewRecs_concat (h : H) (r : Fin R) (view : List (HostEvent H R ℝ))
    (e : HostEvent H R ℝ) :
    viewRecs cfg p h r (view ++ [e])
      = viewRecs cfg p h r view
        ++ eventRecs cfg p h (runHost Nat.floor Int.floor cfg p h view) e r := by
  unfold viewRecs
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  show _ ++ eventRecs cfg p h
    (view.foldl (viewRecsStep cfg p h r) (HostState.init cfg, [])).1 e r = _
  rw [foldl_viewRecsStep_fst cfg p h r view _ [] ⟨[], [], []⟩]
  rfl

/-- **The records that the host of speaker `r` makes for it before step `n`**, in order. -/
def netList (n : ℕ) (r : Fin R) : List BlockRec :=
  viewRecs cfg p (cfg.host r) r
    ((((adaptiveCodedSolution cfg p).states w la n).views (cfg.host r)).map toHostEvent)

/-- The outcomes that the host of speaker `r` records for it before step `n`, in order. -/
def obsList (n : ℕ) (r : Fin R) : List (Option ℝ) :=
  (netList cfg p w la n r).map (BlockRec.outcome cfg p r)

/-- **One step of the records of a speaker**: the host of the speaker records the outcomes of
further blocks, and its statistics for the speaker are those before with these recorded. -/
theorem netList_succ (n : ℕ) (r : Fin R) :
    ∃ l : List BlockRec, netList cfg p w la (n + 1) r = netList cfg p w la n r ++ l
      ∧ ownStats cfg p w la (n + 1) r
        = (l.map (BlockRec.outcome cfg p r)).foldl (recordOutcome p.maxLat)
          (ownStats cfg p w la n r) := by
  obtain ⟨h', obs, hviews, -⟩ := states_succ_cases (adaptiveCodedSolution cfg p) w la n
  by_cases hh : cfg.host r = h'
  · have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n (cfg.host r) obs := by
      rw [HandlesAt, hviews, hh, Function.update_self]
    have hsucc := hostAt_succ cfg p w la hat
    have hr : r ∈ cfg.speakersOn (cfg.host r) := (mem_speakersOn cfg).2 rfl
    refine ⟨eventRecs cfg p (cfg.host r) (hostAt cfg p w la n (cfg.host r))
      ⟨(w.clock (cfg.host r)).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩ r,
      ?_, ?_⟩
    · unfold netList
      rw [hat, List.map_append, List.map_singleton, viewRecs_concat]
      rfl
    · unfold ownStats
      rw [hsucc]
      by_cases hfbk : cfg.host r = cfg.sender ∧ ∃ origin ep miss stats brought stamp,
          toObs obs = .received origin (.feedback ep miss stats) brought stamp
      · obtain ⟨hs, origin, ep, miss, stats, brought, stamp, hc⟩ := hfbk
        obtain ⟨cs, fr, rfl⟩ := toObs_eq_feedback hc
        obtain ⟨n', -, h'', hne, hst⟩ := feedback_handled_stats cfg p w la hat
        have hB := stepHost_feedback_stats cfg p (cfg.host r) (hostAt cfg p w la n (cfg.host r))
          ((w.clock (cfg.host r)).read ((adaptiveCodedSolution cfg p).eventTime w la n)) origin ep
          miss stats (fr.sort (· ≤ ·)) stamp r
        rcases hB.1 with h1 | ⟨x, hx, hxr, -⟩
        · exact h1
        · rw [hst] at hx
          obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hx
          have hrr : r' = r := hxr
          subst hrr
          exact absurd (((mem_speakersOn cfg).1 hr').symm.trans hs) hne
      · exact stepHost_epochStats_eq cfg p _ _ _
          (fun hs origin ep miss stats brought stamp hc =>
            hfbk ⟨hs, origin, ep, miss, stats, brought, stamp, hc⟩) hr
  · refine ⟨[], ?_, ?_⟩
    · unfold netList
      rw [hviews, Function.update_of_ne hh, List.append_nil]
    · unfold ownStats hostAt
      rw [hviews, Function.update_of_ne hh]
      rfl

theorem netList_prefix {n n' : ℕ} (h : n ≤ n') (r : Fin R) :
    netList cfg p w la n r <+: netList cfg p w la n' r := by
  induction n', h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n' _ ih =>
    obtain ⟨l, hl, -⟩ := netList_succ cfg p w la n' r
    rw [hl]
    exact ih.trans (List.prefix_append _ _)

/-- The statistics that the host of a speaker keeps are those of the outcomes it recorded. -/
theorem ownStats_eq (n : ℕ) (r : Fin R) :
    ownStats cfg p w la n r = epochStatsOfList p.maxLat (obsList cfg p w la n r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨l, hl, hs⟩ := netList_succ cfg p w la n r
    rw [hs, ih]
    unfold obsList epochStatsOfList
    rw [hl, List.map_append, List.foldl_append]

theorem obsList_prefix {n n' : ℕ} (h : n ≤ n') (r : Fin R) :
    obsList cfg p w la n r <+: obsList cfg p w la n' r :=
  (netList_prefix cfg p w la h r).map _

/-- **The sequence of the outcomes recorded for speaker `r`**: outcome `i` in the order in
which the host of `r` records them, and `none` beyond the last. -/
def obsSeq (r : Fin R) (i : ℕ) : Option ℝ :=
  (obsList cfg p w la (sInf {n | i < (obsList cfg p w la n r).length}) r).getD i none

theorem obsSeq_eq {n : ℕ} {r : Fin R} {i : ℕ} (hi : i < (obsList cfg p w la n r).length) :
    obsSeq cfg p w la r i = (obsList cfg p w la n r)[i] := by
  have hlen : i < (obsList cfg p w la (sInf {n | i < (obsList cfg p w la n r).length}) r).length :=
    Nat.sInf_mem (s := {n | i < (obsList cfg p w la n r).length}) ⟨n, hi⟩
  unfold obsSeq
  rw [List.getD_eq_getElem _ _ hlen]
  rcases le_total (sInf {n | i < (obsList cfg p w la n r).length}) n with hle | hle
  · exact (obsList_prefix cfg p w la hle r).getElem hlen
  · exact ((obsList_prefix cfg p w la hle r).getElem hi).symm

theorem map_range_obsSeq (n : ℕ) (r : Fin R) :
    (List.range (obsList cfg p w la n r).length).map (obsSeq cfg p w la r)
      = obsList cfg p w la n r := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range]
  exact obsSeq_eq cfg p w la h₂

/-- **The statistics that the sender holds for a speaker are those of a prefix of the sequence
of its outcomes** (`sender_stats_eq`), as long as the number of outcomes that they count. -/
theorem sender_stats_eq (hmax : 0 ≤ p.maxLat) (n : ℕ) (r : Fin R) :
    (hostAt cfg p w la n cfg.sender).epochStats r
      = epochStatsOfList p.maxLat
        ((List.range ((hostAt cfg p w la n cfg.sender).epochStats r).total).map
          (obsSeq cfg p w la r)) := by
  obtain ⟨k, -, hk⟩ := sender_stats_eq_ownStats cfg p w la n r
  have h1 : (hostAt cfg p w la n cfg.sender).epochStats r
      = epochStatsOfList p.maxLat (obsList cfg p w la k r) := hk.trans (ownStats_eq cfg p w la k r)
  have h2 : ((hostAt cfg p w la n cfg.sender).epochStats r).total
      = (obsList cfg p w la k r).length := by
    rw [h1, epochStatsOfList_total hmax]
  rw [h2, map_range_obsSeq]
  exact h1

/-! ### What the decisions of least cumulative cost pay -/

/-- The blocks captured before the steps `k`: none before round `0`, and before round `e + 1`
those captured before step `k e`. -/
def stepBlocks (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => (hostAt cfg p w la (k e) cfg.sender).capCount

/-- The outcomes of each speaker that the sender holds at the steps `k`. -/
def stepKnown (k : ℕ → ℕ) : ℕ → Fin R → ℕ
  | 0, _ => 0
  | e + 1, s => ((hostAt cfg p w la (k e) cfg.sender).epochStats s).total

/-- The decisions of least cumulative cost at the steps `k`: the decision of round `e + 1` is
`cumDecision` for the blocks captured and the statistics that the sender holds at step `k e`. -/
def stepDecision (k : ℕ → ℕ) : ℕ → Decision R
  | 0 => fun _ => 0
  | e + 1 => cumDecision cfg p (hostAt cfg p w la (k e) cfg.sender).capCount
      (hostAt cfg p w la (k e) cfg.sender).epochStats

/-- **What the decisions of least cumulative cost pay in a run** (`run_paid_le`). In every run
of the adaptive algorithm, take steps `k 0 ≤ k 1 ≤ …` with a block captured before step `k 0`,
and let the decision of round `e + 1` minimise the cumulative cost for the blocks captured and
the statistics that the sender holds at step `k e`. For the records made of the first `N s`
outcomes of each speaker `s`, each used in any round `use s i`, these decisions pay in the first
`n` rounds at most twice the cumulative cost of any fixed decision `y`, less the least cost of
holding, plus the cost of the first round, the cost of holding the decision of each later round
for as long as its round is longer than the round before, and `((R + 1) * gridSteps + 1)` times
the largest weight in flight. -/
theorem run_paid_le (hsync : 0 ≤ p.weights.sync) (hmax : 0 ≤ p.maxLat)
    (hlate : 0 ≤ p.weights.missed + p.weights.discontinuities) {k : ℕ → ℕ} (hk : Monotone k)
    (hpos : 0 < (hostAt cfg p w la (k 0) cfg.sender).capCount) (N : Fin R → ℕ)
    (use : Fin R → ℕ → ℕ) {n : ℕ} (hN : ∀ e ≤ n, ∀ s, stepKnown cfg p w la k e s ≤ N s)
    {amin F : ℝ} (hamin0 : 0 ≤ amin) (hamin : ∀ z, amin ≤ holdCost cfg p z)
    (hF : ∀ t ≤ n, (obsRecords cfg p N (obsSeq cfg p w la) (stepKnown cfg p w la k) use
      (stepBlocks cfg p w la k) n).inFlight t ≤ F) (y : Decision R) :
    (obsRecords cfg p N (obsSeq cfg p w la) (stepKnown cfg p w la k) use
          (stepBlocks cfg p w la k) n).paid (stepDecision cfg p w la k) n
        + stepBlocks cfg p w la k n * amin
      ≤ 2 * (obsRecords cfg p N (obsSeq cfg p w la) (stepKnown cfg p w la k) use
          (stepBlocks cfg p w la k) n).cum n y
        + ((stepBlocks cfg p w la k 1 : ℝ) - stepBlocks cfg p w la k 0)
          * holdCost cfg p (stepDecision cfg p w la k 0)
        + ∑ e ∈ Finset.range n, holdCost cfg p (stepDecision cfg p w la k (e + 1)) * max 0
            (((stepBlocks cfg p w la k (e + 2) : ℝ) - stepBlocks cfg p w la k (e + 1))
              - ((stepBlocks cfg p w la k (e + 1) : ℝ) - stepBlocks cfg p w la k e))
        + (((R + 1) * gridSteps : ℕ) + 1) * F := by
  refine obsRecords_paid_le cfg p hsync hmax hlate N (obsSeq cfg p w la)
    (stepKnown cfg p w la k) use (stepBlocks cfg p w la k) (stepDecision cfg p w la k) rfl
    ?_ ?_ (fun _ => rfl) ?_ hN ?_ hamin0 hamin hF y
  · intro e he _
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 he)
    exact lt_of_lt_of_le hpos (sender_capCount_mono cfg p w la (hk (Nat.zero_le e')))
  · intro e _
    cases e with
    | zero => exact Nat.zero_le _
    | succ e => exact sender_capCount_mono cfg p w la (hk (Nat.le_succ e))
  · intro e s
    cases e with
    | zero => exact Nat.zero_le _
    | succ e => exact sender_total_mono cfg p w la s (hk (Nat.le_succ e))
  · intro e he _
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 he)
    exact congrArg (cumDecision cfg p (hostAt cfg p w la (k e') cfg.sender).capCount)
      (funext fun s => sender_stats_eq cfg p w la hmax (k e') s)

/-- **The levels of the sender are those of the decision of least cumulative cost**
(`sender_levels_eq_stepDecision`): when round `e` ends at step `k e`, then at every later step
of round `e + 1` each speaker has the level of `stepDecision` for round `e + 1`. -/
theorem sender_levels_eq_stepDecision (hmax : 0 ≤ p.maxLat) {k : ℕ → ℕ} {e m : ℕ}
    (hk : (hostAt cfg p w la (k e) cfg.sender).epochId = e)
    (hk1 : (hostAt cfg p w la (k e + 1) cfg.sender).epochId = e + 1) (hkm : k e < m)
    (hm : (hostAt cfg p w la m cfg.sender).epochId = e + 1) :
    (hostAt cfg p w la m cfg.sender).levels
      = fun r => latencyGrid p.maxLat (stepDecision cfg p w la k (e + 1) (some r)) := by
  rw [sender_levels_of_epochId_eq cfg p w la (Nat.succ_le_of_lt hkm) (hk1.trans hm.symm)]
  rcases sender_round_step cfg p w la (k e) with h | h
  · omega
  · rw [h.2.2]
    refine chooseCumLevels_eq cfg p _ _ fun r => ?_
    rw [sender_stats_eq cfg p w la hmax (k e) r]
    exact epochStatsOfList_counts_length hmax _

end Run

end Unisono.Solutions.Adaptive
