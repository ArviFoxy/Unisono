/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.LateRecordsPaid
public import Unisono.Solutions.Adaptive.RunMismatch
public import Unisono.Solutions.Adaptive.RoundEnds

/-!
# The records that the sender does not know yet

The sender chooses the levels of a round from the records that it knows when the round begins.
A record that a host has made and the sender does not know yet is in flight. This file bounds
the number of records in flight in every run of the adaptive algorithm, by counting blocks.

A host other than the sender makes a record of a block only while the block is pending
(`Pending`): newer than every block that the host knows of, or among its missing blocks. The
block is not pending afterwards, and a block that is not pending never becomes pending again. So
the records made after a step are of distinct blocks that were pending at that step.

* `MissingWithin`, `receiveAudio_records`: what one audio message does to the pending blocks and
  which records it makes.
* `receiver_records_inv`: at every step the missing blocks of a host are distinct and not much
  older than the newest block that it knows of, its records are of distinct blocks, and no
  recorded block is pending.
* `new_records_pending`: the records made from step `n` on are of distinct blocks that were
  pending at step `n`.
* `card_new_records_le`: those of them with a block below `K` number at most `cacheCap - 1` plus
  the blocks below `K` that are newer than the newest block known at step `n`.
* `sender_records_inv`: a speaker on the sender has one record for each block handed over, in
  order.
* `record_capturedBefore`, `record_block_lt`: a record with a round of at most `t` is of a block
  below the blocks counted when round `t` ends, plus `fecK - 1`.
* `card_inFlight_le`: the records of one speaker that carry a round of at most `t` and that the
  sender does not hold when round `t` begins number at most `cacheCap + fecK - 2` plus the blocks
  counted when round `t` ends, less the blocks that the host of the speaker knew of at any step
  whose records the sender holds when round `t` begins.
* `runObsRecords_inFlight_le`: the weight of the records in flight in round `t` from these
  numbers.

What this file does not show: at which step the host of a speaker made the records that the
sender holds when a round begins. That depends on the feedback messages that reach the sender,
and so on the world.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport

/-! ## One audio message -/

section OneEvent

variable {H : Type} {R : ℕ}

/-- **The missing blocks are distinct and at most `c` blocks old** (`MissingWithin`): no block
is listed twice, and every missing block is at most the newest block `M` that the host knows of
and above `M - c`. -/
def MissingWithin (c : ℕ) (st : HostState H R ℝ) : Prop :=
  st.missing.Nodup ∧ ∀ s ∈ st.missing, ∃ M, st.rxMax = some M ∧ s ≤ M ∧ M < s + c

theorem MissingWithin.congr {c : ℕ} {st st' : HostState H R ℝ}
    (h : blockFields st = blockFields st') (hm : MissingWithin c st) : MissingWithin c st' := by
  have h1 : st.rxMax = st'.rxMax := congrArg Prod.fst h
  have h3 : st.missing = st'.missing := congrArg (fun x => x.2.2) h
  unfold MissingWithin at hm ⊢
  rw [← h1, ← h3]
  exact hm

/-- The first block that is newer than every block that the host knows of. -/
def nextBlock (st : HostState H R ℝ) : ℕ := (st.rxMax.map (· + 1)).getD 0

/-- A block is pending when it is at least `nextBlock` or among the missing blocks. -/
theorem pending_iff (st : HostState H R ℝ) (s : ℕ) :
    Pending st s ↔ nextBlock st ≤ s ∨ s ∈ st.missing := by
  unfold Pending nextBlock
  refine or_congr ?_ Iff.rfl
  cases hM : st.rxMax with
  | none => simp
  | some M =>
    simp only [Option.some.injEq, forall_eq', Option.map_some, Option.getD_some]
    omega

/-- At most `c` blocks are missing. -/
theorem MissingWithin.length_le {c : ℕ} {st : HostState H R ℝ} (hm : MissingWithin c st) :
    st.missing.length ≤ c := by
  rcases List.eq_nil_or_concat st.missing with h0 | ⟨l, a, ha⟩
  · rw [h0]
    exact Nat.zero_le _
  · obtain ⟨M, hM, -, -⟩ := hm.2 a (by rw [ha]; simp)
    have hsub : st.missing.toFinset ⊆ Finset.Icc (M + 1 - c) M := by
      intro s hs
      obtain ⟨M', hM', h1, h2⟩ := hm.2 s (List.mem_toFinset.1 hs)
      rw [hM] at hM'
      cases hM'
      rw [Finset.mem_Icc]
      omega
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hm.1, Nat.card_Icc] at hcard
    omega

/-- **Distinct pending blocks below `K`** number at most `c` plus the blocks below `K` that are
newer than every block that the host knows of. -/
theorem length_le_pending {l : List ℕ} (hl : l.Nodup) {c K : ℕ} {st : HostState H R ℝ}
    (hm : MissingWithin c st) (h : ∀ s ∈ l, s < K ∧ Pending st s) :
    l.length ≤ c + (K - nextBlock st) := by
  have hsub : l.toFinset ⊆ Finset.Ico (nextBlock st) K ∪ st.missing.toFinset := by
    intro s hs
    obtain ⟨h1, h2⟩ := h s (List.mem_toFinset.1 hs)
    rw [Finset.mem_union, Finset.mem_Ico, List.mem_toFinset]
    rcases (pending_iff st s).1 h2 with h3 | h3
    · exact Or.inl ⟨h3, h1⟩
    · exact Or.inr h3
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [List.toFinset_card_of_nodup hl, Nat.card_Ico] at hcard
  have h2 := (List.toFinset_card_le st.missing).trans hm.length_le
  omega

variable [DecidableEq H]

/-- **One audio message** (`receiveAudio_records`): the missing blocks stay distinct and at most
`cacheCap - 1` blocks old; a block that is pending afterwards was pending before; and the
blocks that the host records are distinct, were pending, and are not pending afterwards. -/
theorem receiveAudio_records (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (seq first : ℕ) (capRead tgtLat : ℝ) (brought : List ℕ)
    (hm : MissingWithin (p.cacheCap - 1) st) :
    MissingWithin (p.cacheCap - 1)
        (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1
      ∧ (∀ s, Pending (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1 s
        → Pending st s)
      ∧ ((audioNet cfg p h st now seq capRead brought).map Prod.fst).Nodup
      ∧ ∀ x ∈ audioNet cfg p h st now seq capRead brought, Pending st x.1
        ∧ ¬ Pending (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1
          x.1 := by
  let bb := (brought.map fun n => n / cfg.capBlock).dedup
  let start := (st.rxMax.map (· + 1)).getD 0
  let mb := bb.foldl max seq
  let top := max mb (st.rxMax.getD mb)
  let seen := (st.rxSeen ++ bb).dedup
  let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
  let open1 := sortNat ((st.missing ++ gap).filter fun s => decide (s ∉ seen))
  set st' := (receiveAudio Nat.floor cfg p h st now seq first capRead tgtLat brought).1 with hst'
  have hrx : st'.rxMax = some top := rfl
  have hmiss : st'.missing = open1.filter fun s => decide (top < s + (p.cacheCap - 1)) := rfl
  have hnext' : nextBlock st' = top + 1 := by
    unfold nextBlock
    rw [hrx]
    rfl
  have hnext : nextBlock st = start := rfl
  have hold : ∀ M, st.rxMax = some M → M ≤ top ∧ start = M + 1 := fun M hM => by
    refine ⟨?_, ?_⟩
    · show M ≤ max mb (st.rxMax.getD mb)
      rw [hM]
      exact le_max_right _ _
    · show (st.rxMax.map (· + 1)).getD 0 = M + 1
      rw [hM]
      rfl
  have hmlt : ∀ s ∈ st.missing, s < start ∧ s ≤ top := fun s hs => by
    obtain ⟨M, hM, h1, -⟩ := hm.2 s hs
    obtain ⟨h2, h3⟩ := hold M hM
    omega
  have hgap : ∀ s ∈ gap, start ≤ s ∧ s ≤ top := fun s hs => by
    have h1 := List.mem_range'_1.1 (List.mem_filter.1 hs).1
    omega
  have hopen : ∀ s, s ∈ open1 ↔ (s ∈ st.missing ∨ s ∈ gap) ∧ s ∉ seen := fun s => by
    show s ∈ sortNat _ ↔ _
    rw [mem_sortNat, List.mem_filter, List.mem_append, decide_eq_true_eq]
  have hopen_nd : open1.Nodup := by
    refine nodup_sortNat (List.Nodup.filter _ (List.Nodup.append hm.1
      (List.Nodup.filter _ List.nodup_range') ?_))
    intro a ha hb
    have h1 := (hmlt a ha).1
    have h2 := (hgap a hb).1
    omega
  have hbb : ∀ s ∈ bb, s ≤ top ∧ s ∈ seen := fun s hs =>
    ⟨((le_foldl_max bb seq).2 s hs).trans (le_max_left _ _),
      List.mem_dedup.2 (List.mem_append_right _ hs)⟩
  have hpend : ∀ s, Pending st' s ↔ top < s ∨ (s ∈ open1 ∧ top < s + (p.cacheCap - 1)) := by
    intro s
    rw [pending_iff, hnext', hmiss, List.mem_filter, decide_eq_true_eq]
    exact or_congr Nat.succ_le_iff Iff.rfl
  have hnet : st.ready = true → audioNet cfg p h st now seq capRead brought
      = (bb.filter fun s => decide (s ∉ st.rxSeen ∧ (start ≤ s ∨ s ∈ st.missing))).map
          (fun (s : ℕ) => (s, some (now - offsetFromSender cfg h st now
            - (capRead - ((seq : ℝ) - (s : ℝ)) * cfg.blockDur))))
        ++ (open1.filter fun s => decide (s + (p.cacheCap - 1) ≤ top)).map fun s => (s, none) :=
    fun hr => by
      unfold audioNet
      simp only [hr, ↓reduceIte]
      rfl
  have hnot : st.ready ≠ true → audioNet cfg p h st now seq capRead brought = [] :=
    fun hr => by
      unfold audioNet
      simp only [hr]
      rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hmiss]
    exact List.Nodup.filter _ hopen_nd
  · intro s hs
    rw [hmiss, List.mem_filter, decide_eq_true_eq, hopen] at hs
    refine ⟨top, hrx, ?_, hs.2⟩
    rcases hs.1.1 with h1 | h1
    · exact (hmlt s h1).2
    · exact (hgap s h1).2
  · intro s hs
    rw [hpend] at hs
    rw [pending_iff, hnext]
    rcases hs with h1 | ⟨h1, -⟩
    · left
      cases hM : st.rxMax with
      | none =>
        show (st.rxMax.map (· + 1)).getD 0 ≤ s
        rw [hM]
        exact Nat.zero_le _
      | some M =>
        obtain ⟨h2, h3⟩ := hold M hM
        omega
    · rcases ((hopen s).1 h1).1 with h2 | h2
      · exact Or.inr h2
      · exact Or.inl (hgap s h2).1
  · by_cases hr : st.ready = true
    · rw [hnet hr, List.map_append, List.map_map, List.map_map]
      refine List.Nodup.append ?_ ?_ ?_
      · exact (List.Nodup.filter _ (List.nodup_dedup _)).map fun a b hab => hab
      · exact (List.Nodup.filter _ hopen_nd).map fun a b hab => hab
      · intro a ha hb
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
        obtain ⟨s', hs', hss⟩ := List.mem_map.1 hb
        have h1 : s' = s := hss
        subst h1
        exact ((hopen s').1 (List.mem_filter.1 hs').1).2 (hbb s' (List.mem_filter.1 hs).1).2
    · rw [hnot hr]
      exact List.nodup_nil
  · intro x hx
    by_cases hr : st.ready = true
    · rw [hnet hr] at hx
      rw [hpend, pending_iff, hnext]
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
        obtain ⟨hsb, hsp⟩ := List.mem_filter.1 hs
        have hsp' := (of_decide_eq_true hsp).2
        refine ⟨hsp', ?_⟩
        rintro (h1 | ⟨h1, -⟩)
        · exact absurd (hbb s hsb).1 (not_le.2 h1)
        · exact ((hopen s).1 h1).2 (hbb s hsb).2
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
        obtain ⟨hso, hsx⟩ := List.mem_filter.1 hs
        have hsx' : s + (p.cacheCap - 1) ≤ top := of_decide_eq_true hsx
        refine ⟨?_, ?_⟩
        · rcases ((hopen s).1 hso).1 with h2 | h2
          · exact Or.inr h2
          · exact Or.inl (hgap s h2).1
        · rintro (h1 | ⟨-, h1⟩) <;> omega
    · rw [hnot hr] at hx
      cases hx

/-- A host other than the sender makes no record at an event that is neither a capture handover
nor an audio message. -/
theorem eventRecs_of_other (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) (r : Fin R)
    (hnh : ∀ frames rep, e.obs ≠ .handed frames rep)
    (hna : ∀ origin seq first capRead tgt fresh info brought stamp,
      e.obs ≠ .received origin (.audio seq first capRead tgt fresh info) brought stamp) :
    eventRecs cfg p h st e r = [] := by
  rcases e with ⟨now, obs⟩
  cases obs with
  | handed frames rep => exact absurd rfl (hnh frames rep)
  | asked _ _ _ => rfl
  | timer => rfl
  | received origin contents brought stamp =>
    cases contents with
    | audio seq first capRead tgtLat fresh info =>
      exact absurd rfl (hna origin seq first capRead tgtLat fresh info brought stamp)
    | ping _ => rfl
    | pong _ _ _ => rfl
    | edgeReport _ _ => rfl
    | sync _ => rfl
    | feedback _ _ _ => rfl

end OneEvent

/-! ## The run -/

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-- **One step at the host of a speaker other than the sender** (`receiver_records_step`): the
missing blocks stay distinct and at most `cacheCap - 1` blocks old; a block that is pending
afterwards was pending before; and the records that the host makes are of distinct blocks that
were pending and are not pending afterwards, and carry the round that the host holds
afterwards. -/
theorem receiver_records_step (hs : w.sender = cfg.sender) {r : Fin R}
    (hh : cfg.host r ≠ cfg.sender) (n : ℕ)
    (hm : MissingWithin (p.cacheCap - 1) (hostAt cfg p w la n (cfg.host r))) :
    MissingWithin (p.cacheCap - 1) (hostAt cfg p w la (n + 1) (cfg.host r))
      ∧ (∀ s, Pending (hostAt cfg p w la (n + 1) (cfg.host r)) s
        → Pending (hostAt cfg p w la n (cfg.host r)) s)
      ∧ ∃ l, netList cfg p w la (n + 1) r = netList cfg p w la n r ++ l
        ∧ (l.map BlockRec.block).Nodup
        ∧ ∀ x ∈ l, Pending (hostAt cfg p w la n (cfg.host r)) x.block
          ∧ ¬ Pending (hostAt cfg p w la (n + 1) (cfg.host r)) x.block
          ∧ x.round = (hostAt cfg p w la (n + 1) (cfg.host r)).epochId := by
  by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la n (cfg.host r) obs
  · obtain ⟨obs, hat⟩ := hat
    set now := (w.clock (cfg.host r)).read ((adaptiveCodedSolution cfg p).eventTime w la n)
    set st := hostAt cfg p w la n (cfg.host r) with hst
    have hsucc := hostAt_succ cfg p w la hat
    have hrecs := netList_succ_handles cfg p w la hat
    by_cases haud : ∃ origin seq first capRead tgt fresh info brought stamp,
        toObs obs = .received origin (.audio seq first capRead tgt fresh info) brought stamp
    · obtain ⟨origin, seq, first, capRead, tgt, fresh, info, brought, stamp, hobs⟩ := haud
      rw [hobs] at hsucc hrecs
      obtain ⟨hbf, -, hev, hbf0⟩ := stepHost_audio_eq cfg p hh st now origin seq first
        capRead tgt fresh info brought stamp r
      set st' := recState p st
        ⟨now, .received origin (.audio seq first capRead tgt fresh info) brought stamp⟩
      obtain ⟨h1, h2, h3, h4⟩ := receiveAudio_records cfg p (cfg.host r) st' now seq first
        capRead tgt brought (hm.congr hbf0.symm)
      have hround : st'.epochId = (hostAt cfg p w la (n + 1) (cfg.host r)).epochId := by
        rw [hsucc, (stepHost_round_eq cfg p (cfg.host r) st
          ⟨now, .received origin (.audio seq first capRead tgt fresh info) brought stamp⟩).1]
        unfold handlerOutcome stepReceived
        simp only [hh, ↓reduceIte]
        unfold receiveAudio
        rfl
      refine ⟨by rw [hsucc]; exact h1.congr hbf.symm,
        fun s hp => by rw [hsucc] at hp; exact (h2 s (hp.congr hbf)).congr hbf0, _, hrecs,
        ?_, fun x hx => ?_⟩
      · rw [hev, List.map_map]
        exact h3
      · rw [hev] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨h5, h6⟩ := h4 y hy
        refine ⟨h5.congr hbf0, fun hp => h6 ?_, hround⟩
        rw [hsucc] at hp
        exact hp.congr hbf
    · have hna : ∀ origin seq first capRead tgt fresh info brought stamp,
          toObs obs ≠ .received origin (.audio seq first capRead tgt fresh info) brought stamp :=
        fun origin seq first capRead tgt fresh info brought stamp hc =>
          haud ⟨origin, seq, first, capRead, tgt, fresh, info, brought, stamp, hc⟩
      have hnh : ∀ frames rep, toObs obs ≠ .handed frames rep := by
        intro frames rep hc
        cases obs with
        | handed fr rp =>
          exact handed_only_sender cfg p w la hat (by rw [hs]; exact hh) fr rp rfl
        | asked _ _ _ => cases hc
        | received _ _ _ _ => cases hc
        | timer => cases hc
      have hbf := stepHost_blockFields cfg p (cfg.host r) st ⟨now, toObs obs⟩ (Or.inr hna)
      refine ⟨by rw [hsucc]; exact hm.congr hbf.symm,
        fun s hp => by rw [hsucc] at hp; exact hp.congr hbf, [], ?_, List.nodup_nil,
        fun x hx => by cases hx⟩
      rw [hrecs, eventRecs_of_other cfg p _ _ _ r hnh hna]
  · rw [hostAt_succ_of_not cfg p w la n _ hat, netList_succ_of_not cfg p w la hat]
    exact ⟨hm, fun s hp => hp, [], (List.append_nil _).symm, List.nodup_nil,
      fun x hx => by cases hx⟩

/-- **The records and the pending blocks of a host other than the sender**
(`receiver_records_inv`): before every step the missing blocks are distinct and at most
`cacheCap - 1` blocks old, the records of a speaker are of distinct blocks, and no recorded
block is pending. -/
theorem receiver_records_inv (hs : w.sender = cfg.sender) {r : Fin R}
    (hh : cfg.host r ≠ cfg.sender) (n : ℕ) :
    MissingWithin (p.cacheCap - 1) (hostAt cfg p w la n (cfg.host r))
      ∧ ((netList cfg p w la n r).map BlockRec.block).Nodup
      ∧ ∀ x ∈ netList cfg p w la n r, ¬ Pending (hostAt cfg p w la n (cfg.host r)) x.block := by
  induction n with
  | zero =>
    have h0 : (hostAt cfg p w la 0 (cfg.host r)).missing = [] := rfl
    have h1 : netList cfg p w la 0 r = [] := rfl
    refine ⟨⟨?_, fun s hs' => ?_⟩, ?_, fun x hx => ?_⟩
    · rw [h0]
      exact List.nodup_nil
    · rw [h0] at hs'
      cases hs'
    · rw [h1]
      exact List.nodup_nil
    · rw [h1] at hx
      cases hx
  | succ n ih =>
    obtain ⟨hm, hnd, hnp⟩ := ih
    obtain ⟨hm', hanti, l, hl, hlnd, hlp⟩ := receiver_records_step cfg p w la hs hh n hm
    refine ⟨hm', ?_, fun x hx => ?_⟩
    · rw [hl, List.map_append]
      refine List.Nodup.append hnd hlnd fun a ha hb => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hb
      exact hnp x hx (hyx ▸ (hlp y hy).1)
    · rw [hl] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact fun hp => hnp x hx (hanti _ hp)
      · exact (hlp x hx).2.1

/-- A block that is pending at a host other than the sender was pending at every earlier
step. -/
theorem pending_of_le (hs : w.sender = cfg.sender) {r : Fin R} (hh : cfg.host r ≠ cfg.sender)
    {n n' : ℕ} (h : n ≤ n') {s : ℕ} (hp : Pending (hostAt cfg p w la n' (cfg.host r)) s) :
    Pending (hostAt cfg p w la n (cfg.host r)) s := by
  induction n', h using Nat.le_induction with
  | base => exact hp
  | succ n' _ ih =>
    exact ih ((receiver_records_step cfg p w la hs hh n'
      (receiver_records_inv cfg p w la hs hh n').1).2.1 s hp)

/-- **The records made from step `n` on** (`new_records_pending`) are of distinct blocks that
were pending at step `n`. -/
theorem new_records_pending (hs : w.sender = cfg.sender) {r : Fin R}
    (hh : cfg.host r ≠ cfg.sender) {n M : ℕ} (h : n ≤ M) :
    ∃ l, netList cfg p w la M r = netList cfg p w la n r ++ l
      ∧ (l.map BlockRec.block).Nodup
      ∧ ∀ x ∈ l, Pending (hostAt cfg p w la n (cfg.host r)) x.block := by
  induction M, h using Nat.le_induction with
  | base => exact ⟨[], (List.append_nil _).symm, List.nodup_nil, fun x hx => by cases hx⟩
  | succ M hM ih =>
    obtain ⟨l, hl, hlnd, hlp⟩ := ih
    obtain ⟨hm, -, hnp⟩ := receiver_records_inv cfg p w la hs hh M
    obtain ⟨-, -, l', hl', hlnd', hlp'⟩ := receiver_records_step cfg p w la hs hh M hm
    refine ⟨l ++ l', by rw [hl', hl, List.append_assoc], ?_, fun x hx => ?_⟩
    · rw [List.map_append]
      refine List.Nodup.append hlnd hlnd' fun a ha hb => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hb
      exact hnp x (by rw [hl]; exact List.mem_append_right _ hx) (hyx ▸ (hlp' y hy).1)
    · rcases List.mem_append.1 hx with hx | hx
      · exact hlp x hx
      · exact pending_of_le cfg p w la hs hh hM (hlp' x hx).1

/-- **The records with an index from `a` on and a block below `K`** (`card_new_records_le`),
where `a` is at least the number of records made before step `n`, number at most `cacheCap - 1`
plus the blocks below `K` that are newer than every block that the host knows of at step `n`. -/
theorem card_new_records_le (hs : w.sender = cfg.sender) {r : Fin R}
    (hh : cfg.host r ≠ cfg.sender) {n M : ℕ} (h : n ≤ M) (K : ℕ) {a : ℕ}
    (ha : (netList cfg p w la n r).length ≤ a) :
    ((Finset.range (netList cfg p w la M r).length).filter fun i =>
        a ≤ i ∧ (recSeq cfg p w la r i).block < K).card
      ≤ (p.cacheCap - 1) + (K - nextBlock (hostAt cfg p w la n (cfg.host r))) := by
  obtain ⟨l, hl, -, hlp⟩ := new_records_pending cfg p w la hs hh h
  obtain ⟨-, hnd, -⟩ := receiver_records_inv cfg p w la hs hh M
  have hm := (receiver_records_inv cfg p w la hs hh n).1
  set st := hostAt cfg p w la n (cfg.host r)
  have hcard : (Finset.Ico (nextBlock st) K ∪ st.missing.toFinset).card
      ≤ (p.cacheCap - 1) + (K - nextBlock st) := by
    have h1 := Finset.card_union_le (Finset.Ico (nextBlock st) K) st.missing.toFinset
    rw [Nat.card_Ico] at h1
    have h2 := (List.toFinset_card_le st.missing).trans hm.length_le
    omega
  refine le_trans (Finset.card_le_card_of_injOn
    (fun i => (recSeq cfg p w la r i).block) ?_ ?_) hcard
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hlt, hai, hK⟩ := hi
    have hx0 : (netList cfg p w la M r)[i]? = some (recSeq cfg p w la r i) := by
      rw [recSeq_eq cfg p w la hlt]
      exact List.getElem?_eq_getElem hlt
    rw [hl, List.getElem?_append_right (ha.trans hai)] at hx0
    have hp := hlp _ (List.mem_of_getElem? hx0)
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_Ico, List.mem_toFinset]
    rcases (pending_iff st _).1 hp with h3 | h3
    · exact Or.inl ⟨h3, hK⟩
    · exact Or.inr h3
  · intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    have heq' : (recSeq cfg p w la r i).block = (recSeq cfg p w la r j).block := heq
    rw [recSeq_eq cfg p w la hi.1, recSeq_eq cfg p w la hj.1] at heq'
    refine (List.Nodup.getElem_inj_iff hnd (hi := by rw [List.length_map]; exact hi.1)
      (hj := by rw [List.length_map]; exact hj.1)).1 ?_
    rw [List.getElem_map, List.getElem_map]
    exact heq'

/-! ### The records of a speaker on the sender -/

/-- A capture handover keeps the round of the sender. -/
theorem stepHost_handed_epochId (st : HostState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ))
    (rep : ℝ) :
    (stepHost Nat.floor Int.floor cfg p cfg.sender st ⟨now, .handed frames rep⟩).1.epochId
      = st.epochId := by
  rw [(stepHost_round_eq cfg p cfg.sender st ⟨now, .handed frames rep⟩).1]
  unfold handlerOutcome
  dsimp only
  split_ifs <;> rfl

/-- **The records of a speaker on the sender** (`sender_records_inv`): before every step they
are of the blocks handed over, in order, and each block was captured by then while the round of
the sender was at most the round of its record. -/
theorem sender_records_inv {r : Fin R} (hr : cfg.host r = cfg.sender) (n : ℕ) :
    (netList cfg p w la n r).map BlockRec.block
        = List.range (hostAt cfg p w la n cfg.sender).capCount
      ∧ ∀ x ∈ netList cfg p w la n r, CapturedBefore cfg p w la n x.block x.round := by
  induction n with
  | zero => exact ⟨rfl, fun x hx => by cases hx⟩
  | succ n ih =>
    by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la n (cfg.host r) obs
    · obtain ⟨obs, hat⟩ := hat
      have hrecs := netList_succ_handles cfg p w la hat
      rw [hr] at hat hrecs
      have hsucc := hostAt_succ cfg p w la hat
      by_cases hhand : ∃ fr rep, toObs obs = .handed fr rep
      · obtain ⟨fr, rep, hobs⟩ := hhand
        rw [hobs] at hsucc hrecs
        obtain ⟨x, hx, hxb, -⟩ := eventRecs_handed cfg p cfg.sender
          (hostAt cfg p w la n cfg.sender)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) fr rep r
        have hcap := (stepHost_handed_senderFields cfg p cfg.sender
          (hostAt cfg p w la n cfg.sender)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n))
          fr rep).1
        have hround := eventRecs_round cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
          ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n),
            .handed fr rep⟩ r x (by rw [hx]; exact List.mem_singleton_self x)
        have hep := stepHost_handed_epochId cfg p (hostAt cfg p w la n cfg.sender)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) fr rep
        refine ⟨?_, fun y hy => ?_⟩
        · rw [hrecs, hsucc, hcap, hx, List.map_append, ih.1, List.range_succ, List.map_singleton,
            hxb]
        · rw [hrecs, hx] at hy
          rcases List.mem_append.1 hy with hy | hy
          · exact (ih.2 y hy).mono (Nat.le_succ n) le_rfl
          · rw [List.mem_singleton.1 hy]
            refine ⟨n + 1, le_rfl, ?_, ?_⟩
            · rw [hsucc, hcap, hxb]
              exact Nat.lt_succ_self _
            · rw [hsucc]
              rcases hround with h1 | h1
              · rw [h1.1, hep]
              · rw [h1.1]
      · have hne : ∀ fr rep, (⟨(w.clock cfg.sender).read
            ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩ :
            HostEvent H R ℝ).obs ≠ .handed fr rep := fun fr rep hc => hhand ⟨fr, rep, hc⟩
        have hkeep := congrArg Prod.fst (stepHost_senderFields cfg p cfg.sender
          (hostAt cfg p w la n cfg.sender) _ hne)
        have hcap : (hostAt cfg p w la (n + 1) cfg.sender).capCount
            = (hostAt cfg p w la n cfg.sender).capCount := by
          rw [hsucc]
          exact hkeep
        rw [hrecs, eventRecs_sender cfg p _ _ r hne, List.append_nil, hcap]
        exact ⟨ih.1, fun y hy => (ih.2 y hy).mono (Nat.le_succ n) le_rfl⟩
    · have hcap : hostAt cfg p w la (n + 1) cfg.sender = hostAt cfg p w la n cfg.sender := by
        rw [← hr]
        exact hostAt_succ_of_not cfg p w la n _ hat
      rw [netList_succ_of_not cfg p w la hat, hcap]
      exact ⟨ih.1, fun y hy => (ih.2 y hy).mono (Nat.le_succ n) le_rfl⟩

/-- Record `i` of a speaker on the sender is of block `i`. -/
theorem sender_record_block {r : Fin R} (hr : cfg.host r = cfg.sender) {M i : ℕ}
    (hi : i < (netList cfg p w la M r).length) : (recSeq cfg p w la r i).block = i := by
  rw [recSeq_eq cfg p w la hi]
  have h1 : ((netList cfg p w la M r).map BlockRec.block)[i]'(by
      rw [List.length_map]; exact hi) = (netList cfg p w la M r)[i].block := List.getElem_map _
  rw [← h1, List.getElem_of_eq (sender_records_inv cfg p w la hr M).1, List.getElem_range]

/-- A speaker on the sender has one record for each block handed over. -/
theorem sender_records_length {r : Fin R} (hr : cfg.host r = cfg.sender) (M : ℕ) :
    (netList cfg p w la M r).length = (hostAt cfg p w la M cfg.sender).capCount := by
  have h := congrArg List.length (sender_records_inv cfg p w la hr M).1
  rwa [List.length_map, List.length_range] at h

/-- **The sender knows the records of its own speakers**: at the steps `k`, the outcomes that it
holds for a speaker on its host are as many as the blocks counted. -/
theorem stepKnown_sender (hmax : 0 ≤ p.maxLat) {r : Fin R} (hr : cfg.host r = cfg.sender)
    (k : ℕ → ℕ) (e : ℕ) : stepKnown cfg p w la k e r = stepBlocks cfg p w la k e := by
  cases e with
  | zero => rfl
  | succ e =>
    show ((hostAt cfg p w la (k e) cfg.sender).epochStats r).total
      = (hostAt cfg p w la (k e) cfg.sender).capCount
    have h1 : (hostAt cfg p w la (k e) cfg.sender).epochStats r = ownStats cfg p w la (k e) r := by
      unfold ownStats
      rw [hr]
    rw [h1, ownStats_eq, epochStatsOfList_total hmax]
    unfold obsList
    rw [List.length_map]
    exact sender_records_length cfg p w la hr (k e)

/-! ### The weight of the records in flight -/

/-- **The weight of the records in flight in round `t`** (`runObsRecords_inFlight_le`) is the
weight of a late block times the number of records, over the speakers, that carry a round of at
most `t` and that the sender does not hold when round `t` begins. -/
theorem runObsRecords_inFlight_le {k : ℕ → ℕ} (hk : Monotone k) (M : ℕ) {n t : ℕ} (ht : t ≤ n)
    (hlate : 0 ≤ p.weights.missed + p.weights.discontinuities) (B : Fin R → ℕ)
    (hB : ∀ r, ((Finset.range (netList cfg p w la M r).length).filter fun i =>
      (recSeq cfg p w la r i).round ≤ t ∧ stepKnown cfg p w la k t r ≤ i).card ≤ B r) :
    (runObsRecords cfg p w la k M n).inFlight t
      ≤ (p.weights.missed + p.weights.discontinuities) * ∑ r, (B r : ℝ) := by
  have hk0 : ∀ s, stepKnown cfg p w la k 0 s = 0 := fun _ => rfl
  have hkmono : ∀ e s, stepKnown cfg p w la k e s ≤ stepKnown cfg p w la k (e + 1) s := by
    intro e s
    cases e with
    | zero => exact Nat.zero_le _
    | succ e => exact sender_total_mono cfg p w la s (hk (Nat.le_succ e))
  have hsum : (runObsRecords cfg p w la k M n).inFlight t
      = ∑ r, ∑ i ∈ Finset.range (netList cfg p w la M r).length,
          if (recSeq cfg p w la r i).round ≤ t ∧ stepKnown cfg p w la k t r ≤ i
            then p.weights.missed + p.weights.discontinuities else 0 := by
    show ∑ ρ ∈ obsRecs fun r => (netList cfg p w la M r).length,
        (if (recSeq cfg p w la ρ.1 ρ.2).round ≤ t ∧ t ≤ obsStat (stepKnown cfg p w la k) n ρ
          then p.weights.missed + p.weights.discontinuities else 0) = _
    unfold obsRecs
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    have hiff : t ≤ obsStat (stepKnown cfg p w la k) n ⟨r, i⟩ ↔ stepKnown cfg p w la k t r ≤ i := by
      rw [← not_lt, obsStat_lt_iff hk0 hkmono ht ⟨r, i⟩, not_lt]
    exact if_congr (and_congr Iff.rfl hiff) rfl rfl
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB r) hlate

end Run

/-! ## The blocks of the records of a round -/

section Rounds

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-- **Every record is of a block near one captured in its round** (`record_capturedBefore`): the
block of a record made before step `n` is at most `fecK - 1` above a block that was captured by
step `n` while the round of the sender was at most the round of the record. -/
theorem record_capturedBefore (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+) (r : Fin R)
    (n : ℕ) : ∀ x ∈ netList (ToldConfig.ofTold m) p w la n r, ∃ r₀,
      x.block ≤ r₀ + ((p.fecK : ℕ) - 1)
        ∧ CapturedBefore (ToldConfig.ofTold m) p w la n r₀ x.round := by
  have hs : w.sender = (ToldConfig.ofTold m).sender := hw.sender_eq
  by_cases hr : (ToldConfig.ofTold m).host r = (ToldConfig.ofTold m).sender
  · exact fun x hx => ⟨x.block, Nat.le_add_right _ _,
      (sender_records_inv (ToldConfig.ofTold m) p w la hr n).2 x hx⟩
  · have hpos : 0 < (ToldConfig.ofTold m).capBlock := by
      rw [ofTold_capBlock]
      exact m.devBlockSize_pos none
    induction n with
    | zero => exact fun x hx => by cases hx
    | succ n ih =>
      obtain ⟨hmw, -, -⟩ := receiver_records_inv (ToldConfig.ofTold m) p w la hs hr n
      obtain ⟨-, -, l, hl, -, hlp⟩ :=
        receiver_records_step (ToldConfig.ofTold m) p w la hs hr n hmw
      intro x hx
      rw [hl] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨r₀, h1, h2⟩ := ih x hx
        exact ⟨r₀, h1, h2.mono (Nat.le_succ n) le_rfl⟩
      · obtain ⟨-, hnp, hround⟩ := hlp x hx
        have hM : ∃ M, (hostAt (ToldConfig.ofTold m) p w la (n + 1)
            ((ToldConfig.ofTold m).host r)).rxMax = some M ∧ x.block ≤ M := by
          by_contra hcon
          refine hnp (Or.inl fun M hM => ?_)
          by_contra hle
          exact hcon ⟨M, hM, not_lt.1 hle⟩
        obtain ⟨M, hM, hxM⟩ := hM
        obtain ⟨r₀, cr, tl, hcr, -, -, hMr⟩ :=
          hostStateAt_remote_rxMax_capRef hw p la (n + 1) (h := m.host r) hr hM
        have hcap := capRef_capturedBefore hw p la (n + 1) (h := m.host r) hr hcr
        rw [Nat.mul_div_cancel _ hpos] at hcap
        exact ⟨r₀, hxM.trans hMr, by rw [hround]; exact hcap⟩

/-- **A record with a round of at most `t` is of a block below those counted when round `t`
ends, plus `fecK - 1`** (`record_block_lt`), for the records made before step `M` and the end of
round `t` seen from step `M`. -/
theorem record_block_lt (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+) (r : Fin R)
    (M t : ℕ) : ∀ x ∈ netList (ToldConfig.ofTold m) p w la M r, x.round ≤ t →
      x.block < stepBlocks (ToldConfig.ofTold m) p w la
        (roundEnd (ToldConfig.ofTold m) p w la M) (t + 1) + ((p.fecK : ℕ) - 1) := by
  intro x hx hxt
  obtain ⟨r₀, h1, s, hsM, h2, h3⟩ := record_capturedBefore hw p la r M x hx
  have hcc : (hostAt (ToldConfig.ofTold m) p w la s (ToldConfig.ofTold m).sender).capCount
      ≤ (hostAt (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M t)
        (ToldConfig.ofTold m).sender).capCount := by
    refine sender_capCount_mono (ToldConfig.ofTold m) p w la ?_
    by_cases ht : t < (hostAt (ToldConfig.ofTold m) p w la M (ToldConfig.ofTold m).sender).epochId
    · obtain ⟨-, -, he1⟩ := roundEnd_spec (ToldConfig.ofTold m) p w la ht
      by_contra hlt
      have h4 := sender_epochId_mono (ToldConfig.ofTold m) p w la
        (show roundEnd (ToldConfig.ofTold m) p w la M t + 1 ≤ s by omega)
      dsimp only at h4
      omega
    · rw [roundEnd_of_le (ToldConfig.ofTold m) p w la (not_lt.1 ht)]
      exact hsM
  have hsb : stepBlocks (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M)
      (t + 1) = (hostAt (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M t)
        (ToldConfig.ofTold m).sender).capCount := rfl
  rw [hsb]
  omega

/-- **The records in flight of one speaker in round `t`** (`card_inFlight_le`): the records made
before step `M` that carry a round of at most `t` and that the sender does not hold when round
`t` begins number at most `cacheCap - 1` plus the blocks counted when round `t` ends, plus
`fecK - 1`, less: for a speaker on the sender, the blocks counted when round `t` begins; for
another speaker, the blocks that its host knows of at a step `ν` up to `M` whose records the
sender holds when round `t` begins. -/
theorem card_inFlight_le (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+)
    (hmax : 0 ≤ p.maxLat) (r : Fin R) {M t ν : ℕ} (hν : ν ≤ M)
    (hkn : (netList (ToldConfig.ofTold m) p w la ν r).length
      ≤ stepKnown (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M) t r) :
    ((Finset.range (netList (ToldConfig.ofTold m) p w la M r).length).filter fun i =>
        (recSeq (ToldConfig.ofTold m) p w la r i).round ≤ t
          ∧ stepKnown (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M) t r
            ≤ i).card
      ≤ (p.cacheCap - 1) + (stepBlocks (ToldConfig.ofTold m) p w la
          (roundEnd (ToldConfig.ofTold m) p w la M) (t + 1) + ((p.fecK : ℕ) - 1)
        - if (ToldConfig.ofTold m).host r = (ToldConfig.ofTold m).sender then
            stepBlocks (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M) t
          else nextBlock (hostAt (ToldConfig.ofTold m) p w la ν
            ((ToldConfig.ofTold m).host r))) := by
  set cfg := ToldConfig.ofTold m with hcfg
  set k := roundEnd cfg p w la M with hk
  set K := stepBlocks cfg p w la k (t + 1) + ((p.fecK : ℕ) - 1) with hK
  have hs : w.sender = cfg.sender := hw.sender_eq
  have hblock : ∀ i, i < (netList cfg p w la M r).length →
      (recSeq cfg p w la r i).round ≤ t → (recSeq cfg p w la r i).block < K := by
    intro i hi hit
    refine record_block_lt hw p la r M t _ ?_ hit
    rw [recSeq_eq cfg p w la hi]
    exact List.getElem_mem hi
  by_cases hr : cfg.host r = cfg.sender
  · rw [ite_eq_left hr]
    have hsub : ((Finset.range (netList cfg p w la M r).length).filter fun i =>
        (recSeq cfg p w la r i).round ≤ t ∧ stepKnown cfg p w la k t r ≤ i)
        ⊆ Finset.Ico (stepBlocks cfg p w la k t) K := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_Ico, ← stepKnown_sender cfg p w la hmax hr k t]
      refine ⟨hi.2.2, ?_⟩
      have h1 := hblock i hi.1 hi.2.1
      rwa [sender_record_block cfg p w la hr hi.1] at h1
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    omega
  · rw [ite_eq_right hr]
    refine le_trans (Finset.card_le_card fun i hi => ?_)
      (card_new_records_le cfg p w la hs hr hν K hkn)
    rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨hi.1, hi.2.2, hblock i hi.1 hi.2.1⟩

end Rounds

end Unisono.Solutions.Adaptive

end
