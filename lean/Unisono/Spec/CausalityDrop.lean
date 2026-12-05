/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Causality

/-!
# Causality across packet loss, outages, pauses and capture handovers

`Unisono.Spec.Causality` proves that two worlds with identical capture
handovers that either both drop a message or both deliver it at or after `T`
produce identical playbacks before `T`. This file removes both restrictions
by tracking only the messages in transit that arrive strictly before `T`, in
their order of transmission:

* `World.NetworkSameBefore`: each message is either delivered identically
  (with the same kernel arrival time) in both worlds, or in each world is
  either dropped or handled at or after `T`.
* `World.SourceHandedSameBefore`: the capture devices agree on captures and
  blocks, and for each capture block hand it over and report it identically in
  both worlds or hand it over at or after `T` in both.
* `State.AgreesBefore`: two states agree before `T`: all fields match except
  that `inFlight` matches after filtering to messages arriving before `T`.
* `Solution.plays_eq_of_agreesBefore`: every solution plays identically in
  both worlds at every output sample of every playback block requested
  strictly before `T`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec

open Classical

variable {H : Type} {R : ℕ} {Msg : Type}

/-! ## Filtering and erasing in lists -/

/-- Filtering a list after erasing an element that satisfies `p` erases its
corresponding position in the filtered list. -/
theorem filter_eraseIdx_of_true {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), p l[i] = true →
      (l.eraseIdx i).filter p = (l.filter p).eraseIdx ((l.take i).countP p)
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: l, 0, _, hp => by
      have hpa : p a = true := hp
      simp [hpa]
  | a :: l, i + 1, hi, hp => by
      have ih := filter_eraseIdx_of_true p l i (Nat.lt_of_succ_lt_succ hi) hp
      cases hpa : p a <;> simp [hpa, ih]

/-- The element at position `(l.take i).countP p` of `l.filter p` is `l[i]`,
whenever `p l[i] = true`. -/
theorem getElem?_filter_countP {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), p l[i] = true →
      (l.filter p)[(l.take i).countP p]? = some l[i]
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: l, 0, _, hp => by
      have hpa : p a = true := hp
      simp [hpa]
  | a :: l, i + 1, hi, hp => by
      have ih := getElem?_filter_countP p l i (Nat.lt_of_succ_lt_succ hi) hp
      cases hpa : p a <;> simp [hpa, ih]

/-- Every position `k < (l.filter p).length` comes from an index `i < l.length`
with `p l[i] = true`, `(l.take i).countP p = k`, and `l[i] = (l.filter p)[k]`. -/
theorem exists_index_of_filter {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k : ℕ) (hk : k < (l.filter p).length),
      ∃ (i : ℕ) (hi : i < l.length),
        p l[i] = true ∧ (l.take i).countP p = k ∧ l[i] = (l.filter p)[k]
  | [], _, hk => by simp at hk
  | a :: l, k, hk => by
      cases hpa : p a with
      | true =>
        cases k with
        | zero =>
          refine ⟨0, Nat.zero_lt_succ _, hpa, by simp, ?_⟩
          simp [hpa]
        | succ k =>
          have hk' : k < (l.filter p).length := by
            simp only [List.filter_cons, hpa, List.length_cons, ↓reduceIte] at hk
            omega
          obtain ⟨i, hi, hp, hc, heq⟩ := exists_index_of_filter p l k hk'
          refine ⟨i + 1, Nat.succ_lt_succ hi, hp, ?_, ?_⟩
          · simp [hpa, hc]
          · simp [hpa, heq]
      | false =>
        have hk' : k < (l.filter p).length := by simpa [hpa] using hk
        obtain ⟨i, hi, hp, hc, heq⟩ := exists_index_of_filter p l k hk'
        refine ⟨i + 1, Nat.succ_lt_succ hi, hp, ?_, ?_⟩
        · simp [hpa, hc]
        · simp [hpa, heq]

/-- Strictly ordered indices whose first element satisfies `p` map to strictly
ordered positions in `l.filter p`. -/
theorem countP_take_lt_of_lt {α : Type} (p : α → Bool) :
    ∀ (l : List α) {i j : ℕ} (hi : i < j) (hj : j < l.length),
      p l[i] = true → (l.take i).countP p < (l.take j).countP p
  | [], _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | a :: l, 0, j + 1, _, _, hpi => by
      have hpa : p a = true := hpi
      simp [hpa]
  | a :: l, i + 1, j + 1, hij, hj, hpi => by
      have ih := countP_take_lt_of_lt p l (Nat.lt_of_succ_lt_succ hij)
        (Nat.lt_of_succ_lt_succ hj) hpi
      cases hpa : p a <;> simp [hpa, ih]

theorem lt_of_countP_take_lt {α : Type} (p : α → Bool) (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hpj : p l[j] = true)
    (h : (l.take i).countP p < (l.take j).countP p) : i < j := by
  by_contra hge
  rcases Nat.eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
  · exact lt_irrefl _ h
  · exact absurd (countP_take_lt_of_lt p l hlt hi hpj) (not_lt.mpr h.le)

/-! ## Earliest element on lists -/

/-- Lexicographic strict order on `Time × ℕ`. -/
def keyLt (x y : Time × ℕ) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

/-- Lexicographic weak order on `Time × ℕ`. -/
def keyLe (x y : Time × ℕ) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

theorem keyLe_of_keyLt {x y : Time × ℕ} (h : keyLt x y) : keyLe x y :=
  h.imp id fun ⟨h1, h2⟩ => ⟨h1, h2.le⟩

theorem keyLe_trans {x y z : Time × ℕ} (h1 : keyLe x y) (h2 : keyLe y z) : keyLe x z := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2a ▸ h1)
  · exact Or.inl (h1a ▸ h2)
  · exact Or.inr ⟨h1a.trans h2a, h1b.trans h2b⟩

theorem keyLt_of_not_keyLe {x y : Time × ℕ} (h : ¬ keyLe x y) : keyLt y x := by
  rcases lt_trichotomy y.1 x.1 with h1 | h1 | h1
  · exact Or.inl h1
  · refine Or.inr ⟨h1, ?_⟩
    by_contra hge
    exact h (Or.inr ⟨h1.symm, not_lt.mp hge⟩)
  · exact absurd (Or.inl h1) h

theorem not_keyLe_of_keyLt {x y : Time × ℕ} (h : keyLt x y) : ¬ keyLe y x := by
  rintro (h1 | ⟨h1a, h1b⟩)
  · rcases h with h | ⟨ha, -⟩
    · exact lt_asymm h h1
    · rw [ha] at h1; exact lt_irrefl _ h1
  · rcases h with h | ⟨-, hb⟩
    · rw [h1a] at h; exact lt_irrefl _ h
    · omega

/-- `earliest` picks the first element in `l` whose key is minimal. -/
theorem earliest_eq_some_iff {α : Type} (key : α → Time × ℕ) :
    ∀ (l : List α) (a : α), earliest key l = some a ↔
      ∃ (i : ℕ) (hi : i < l.length), l[i] = a
        ∧ (∀ (j : ℕ) (hj : j < i), keyLt (key a) (key (l[j]'(hj.trans hi))))
        ∧ (∀ (j : ℕ) (hj : j < l.length), i ≤ j → keyLe (key a) (key l[j]))
  | [], a => by simp [earliest]
  | c :: l, a => by
      constructor
      · intro h
        simp only [earliest] at h
        cases hl : earliest key l with
        | none =>
          simp only [hl, Option.some.injEq] at h
          subst h
          cases l with
          | nil =>
            refine ⟨0, Nat.zero_lt_succ 0, rfl, fun j hj => absurd hj (Nat.not_lt_zero j),
              fun j hj _ => ?_⟩
            have hj0 : j = 0 := by simpa using hj
            subst hj0; exact Or.inr ⟨rfl, le_rfl⟩
          | cons d l' => exact absurd hl (earliest_ne_none key d l')
        | some b =>
          simp only [hl] at h
          obtain ⟨ib, hib, rfl, hprev, hnext⟩ := (earliest_eq_some_iff key l b).mp hl
          split_ifs at h with hc
          · simp only [Option.some.injEq] at h; subst h
            refine ⟨0, Nat.zero_lt_succ _, rfl, fun j hj => absurd hj (Nat.not_lt_zero j),
              fun j hj _ => ?_⟩
            cases j with
            | zero => exact Or.inr ⟨rfl, le_rfl⟩
            | succ j =>
              have hj' : j < l.length := Nat.lt_of_succ_lt_succ hj
              have hmin : keyLe (key l[ib]) (key l[j]) := by
                rcases lt_or_ge j ib with hlt | hge
                · exact keyLe_of_keyLt (hprev j hlt)
                · exact hnext j hj' hge
              exact keyLe_trans hc hmin
          · simp only [Option.some.injEq] at h; subst h
            refine ⟨ib + 1, Nat.succ_lt_succ hib, rfl, fun j hj => ?_, fun j hj hij => ?_⟩
            · cases j with
              | zero => exact keyLt_of_not_keyLe hc
              | succ j => exact hprev j (Nat.lt_of_succ_lt_succ hj)
            · cases j with
              | zero => omega
              | succ j => exact hnext j (Nat.lt_of_succ_lt_succ hj) (Nat.le_of_succ_le_succ hij)
      · rintro ⟨i, hi, rfl, hprev, hnext⟩
        cases l with
        | nil =>
          have hi0 : i = 0 := by simpa using hi
          subst hi0; simp [earliest]
        | cons d l' =>
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (earliest_ne_none key d l')
          obtain ⟨ib, hib, rfl, hbp, hbn⟩ := (earliest_eq_some_iff key (d :: l') b).mp hb
          change (match earliest key (d :: l') with
            | none => some c
            | some b => if (key c).1 < (key b).1 ∨ ((key c).1 = (key b).1 ∧ (key c).2 ≤ (key b).2)
                then some c else some b) = _
          rw [hb]
          cases i with
          | zero =>
            have hle : keyLe (key c) (key (d :: l')[ib]) :=
              hnext (ib + 1) (Nat.succ_lt_succ hib) (Nat.zero_le _)
            exact ite_eq_left hle
          | succ i =>
            have hi' : i < (d :: l').length := Nat.lt_of_succ_lt_succ hi
            have hlt : keyLt (key (d :: l')[i]) (key c) := hprev 0 (Nat.zero_lt_succ i)
            have hi_eq : i = ib := by
              rcases lt_trichotomy i ib with h1 | h1 | h1
              · exact absurd (hnext (ib + 1) (Nat.succ_lt_succ hib) (Nat.succ_le_succ h1.le))
                  (not_keyLe_of_keyLt (hbp i h1))
              · exact h1
              · exact absurd (hbn i hi' h1.le) (not_keyLe_of_keyLt (hprev (ib + 1)
                  (Nat.succ_lt_succ h1)))
            subst hi_eq
            exact ite_eq_right (not_keyLe_of_keyLt hlt)

/-! ## Worlds and states that agree before `T` -/

/-- Two worlds have capture devices that agree on captures and blocks, and for
each block hand it over and report it identically, or hand it over at or after
`T` in both. -/
structure World.SourceHandedSameBefore (T : Time) (w₁ w₂ : World H R) : Prop where
  capture : w₂.source.capture = w₁.source.capture
  first : w₂.source.first = w₁.source.first
  reported : ∀ b, w₁.source.reported b = w₂.source.reported b
    ∨ (T ≤ w₁.source.handed b ∧ T ≤ w₂.source.handed b)
  handed : ∀ b, w₁.source.handed b = w₂.source.handed b
    ∨ (T ≤ w₁.source.handed b ∧ T ≤ w₂.source.handed b)
  kept : ∀ b, w₁.source.kept b = w₂.source.kept b
    ∨ (T ≤ w₁.source.handed b ∧ T ≤ w₂.source.handed b)

theorem World.SourceHandedSameBefore.of_eq {T : Time} {w₁ w₂ : World H R}
    (h : w₂.source = w₁.source) : World.SourceHandedSameBefore T w₁ w₂ where
  capture := by rw [h]
  first := by rw [h]
  reported := fun _ => Or.inl (by rw [h])
  handed := fun _ => Or.inl (by rw [h])
  kept := fun _ => Or.inl (by rw [h])

theorem World.SourceHandedSameBefore.symm {T : Time} {w₁ w₂ : World H R}
    (h : World.SourceHandedSameBefore T w₁ w₂) : World.SourceHandedSameBefore T w₂ w₁ where
  capture := h.capture.symm
  first := h.first.symm
  reported := fun b => (h.reported b).imp Eq.symm And.symm
  handed := fun b => (h.handed b).imp Eq.symm And.symm
  kept := fun b => (h.kept b).imp Eq.symm And.symm

/-- Two worlds have playback devices that agree on output times and blocks, and
for each block request and report it identically, or request it at or after `T`
in both. -/
structure World.SpeakerAskedSameBefore (T : Time) (w₁ w₂ : World H R) : Prop where
  out : ∀ r, (w₂.speaker r).out = (w₁.speaker r).out
  first : ∀ r, (w₂.speaker r).first = (w₁.speaker r).first
  reported : ∀ r b, (w₁.speaker r).reported b = (w₂.speaker r).reported b
    ∨ (T ≤ (w₁.speaker r).asked b ∧ T ≤ (w₂.speaker r).asked b)
  asked : ∀ r b, (w₁.speaker r).asked b = (w₂.speaker r).asked b
    ∨ (T ≤ (w₁.speaker r).asked b ∧ T ≤ (w₂.speaker r).asked b)

theorem World.SpeakerAskedSameBefore.of_eq {T : Time} {w₁ w₂ : World H R}
    (h : w₂.speaker = w₁.speaker) : World.SpeakerAskedSameBefore T w₁ w₂ where
  out := fun r => by rw [h]
  first := fun r => by rw [h]
  reported := fun _ _ => Or.inl (by rw [h])
  asked := fun r _ => Or.inl (by rw [h])

theorem World.SpeakerAskedSameBefore.symm {T : Time} {w₁ w₂ : World H R}
    (h : World.SpeakerAskedSameBefore T w₁ w₂) : World.SpeakerAskedSameBefore T w₂ w₁ where
  out := fun r => (h.out r).symm
  first := fun r => (h.first r).symm
  reported := fun r b => (h.reported r b).imp Eq.symm And.symm
  asked := fun r b => (h.asked r b).imp Eq.symm And.symm

/-- Two worlds deliver every message identically (with the same kernel
arrival time), or in each world either drop it or handle it at or after `T`. -/
def World.NetworkSameBefore (T : Time) (w₁ w₂ : World H R) : Prop :=
  ∀ i j t q,
    (w₁.network.deliver i j t q = w₂.network.deliver i j t q
      ∧ ∀ a, w₁.network.deliver i j t q = some a →
        w₁.network.reach i j t q = w₂.network.reach i j t q) ∨
    ((∀ a₁, w₁.network.deliver i j t q = some a₁ → T ≤ a₁)
      ∧ (∀ a₂, w₂.network.deliver i j t q = some a₂ → T ≤ a₂))

theorem World.NetworkSameBefore.of_deliversSameBefore {T : Time} {w₁ w₂ : World H R}
    (h : World.DeliversSameBefore T w₁ w₂) : World.NetworkSameBefore T w₁ w₂ := by
  intro i j t q
  rcases h i j t q with h1 | ⟨a₁, a₂, h1, h2, hT1, hT2⟩
  · exact Or.inl h1
  · right
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [h1] at ha; obtain rfl := Option.some.inj ha; exact hT1
    · rw [h2] at ha; obtain rfl := Option.some.inj ha; exact hT2

/-- Predicate selecting messages in transit that arrive strictly before `T`. -/
def arrivesBefore (T : Time) (m : InFlight H Msg) : Bool :=
  decide (m.arrival < T)

/-- Two states agree before `T`: all fields match, and the lists of messages
in transit that arrive strictly before `T` are identical. -/
structure State.AgreesBefore (T : Time) (st₁ st₂ : State H R Msg) : Prop where
  views : st₁.views = st₂.views
  handedNext : st₁.handedNext = st₂.handedNext
  askedNext : st₁.askedNext = st₂.askedNext
  inFlight : st₁.inFlight.filter (arrivesBefore T) = st₂.inFlight.filter (arrivesBefore T)
  timers : st₁.timers = st₂.timers
  sentCount : st₁.sentCount = st₂.sentCount
  held : st₁.held = st₂.held
  plays : st₁.plays = st₂.plays
  sent : st₁.sent = st₂.sent

theorem State.AgreesBefore.symm {T : Time} {st₁ st₂ : State H R Msg}
    (h : st₁.AgreesBefore T st₂) : st₂.AgreesBefore T st₁ :=
  ⟨h.views.symm, h.handedNext.symm, h.askedNext.symm, h.inFlight.symm, h.timers.symm,
    h.sentCount.symm, h.held.symm, h.plays.symm, h.sent.symm⟩

section Run

variable [DecidableEq H]

theorem State.AgreesBefore.send {T : Time} {w₁ w₂ : World H R}
    (hnet : World.NetworkSameBefore T w₁ w₂) {st₁ st₂ : State H R Msg}
    (h : st₁.AgreesBefore T st₂) (i : H) (t : Time) (j : H) (c : Msg) (F : Finset ℕ) :
    (st₁.send w₁ i t j c F).AgreesBefore T (st₂.send w₂ i t j c F) := by
  have hcount : st₂.sentCount i j = st₁.sentCount i j := by rw [h.sentCount]
  refine ⟨h.views, h.handedNext, h.askedNext, ?_, h.timers, ?_, h.held, h.plays, ?_⟩
  · simp only [State.send]
    rw [hcount]
    rcases hnet i j t (st₁.sentCount i j) with ⟨heq, hreach⟩ | ⟨hT1, hT2⟩
    · rw [← heq]
      cases hdel : w₁.network.deliver i j t (st₁.sentCount i j) with
      | none => exact h.inFlight
      | some a =>
        rw [← hreach a hdel, List.filter_append, List.filter_append, h.inFlight]
    · have hf : ∀ (w : World H R) (hT : ∀ a, w.network.deliver i j t (st₁.sentCount i j) = some a →
          T ≤ a) (l : List (InFlight H Msg)),
          (match w.network.deliver i j t (st₁.sentCount i j) with
            | some a => l ++ [InFlight.mk a (w.network.reach i j t (st₁.sentCount i j)) i j c F]
            | none => l).filter (arrivesBefore T) = l.filter (arrivesBefore T) := by
        intro w hT l
        cases hdel : w.network.deliver i j t (st₁.sentCount i j) with
        | none => rfl
        | some a =>
          let msg : InFlight H Msg :=
            ⟨a, w.network.reach i j t (st₁.sentCount i j), i, j, c, F⟩
          have hnot : arrivesBefore T msg = false := by
            simp [arrivesBefore, msg, not_lt.mpr (hT a hdel)]
          change (l ++ [msg]).filter (arrivesBefore T) = l.filter (arrivesBefore T)
          simp [hnot]
      exact (hf w₁ hT1 st₁.inFlight).trans (h.inFlight.trans (hf w₂ hT2 st₂.inFlight).symm)
  · simp only [State.send]
    rw [h.sentCount]
  · simp only [State.send]
    rw [h.sent]

theorem State.AgreesBefore.sendAll {T : Time} {w₁ w₂ : World H R}
    (hnet : World.NetworkSameBefore T w₁ w₂) (i : H) (t : Time) (held : Finset ℕ) :
    ∀ (sends : List (H × Msg × Finset ℕ)) {st₁ st₂ : State H R Msg}, st₁.AgreesBefore T st₂ →
      (st₁.sendAll w₁ i t held sends).AgreesBefore T (st₂.sendAll w₂ i t held sends)
  | [], _, _, h => h
  | s :: rest, _, _, h => by
      simp only [State.sendAll, List.foldl_cons]
      exact State.AgreesBefore.sendAll hnet i t held rest (h.send hnet i t s.1 s.2.1 _)

theorem State.AgreesBefore.handle {T : Time} {w₁ w₂ : World H R} (hclock : w₂.clock = w₁.clock)
    (hspk : World.SpeakerAskedSameBefore T w₁ w₂) (hnet : World.NetworkSameBefore T w₁ w₂)
    (σ : Solution H R Msg) (lookahead : ℕ+) {st₁ st₂ : State H R Msg}
    (h : st₁.AgreesBefore T st₂) (i : H) (t : Time) (obs : Observation H R Msg) :
    (st₁.handle σ w₁ lookahead i t obs).AgreesBefore T (st₂.handle σ w₂ lookahead i t obs) := by
  have hbase : ({ st₁ with
        views := Function.update st₁.views i (st₁.views i ++ [⟨(w₁.clock i).read t, obs⟩])
        held := Function.update st₁.held i (st₁.held i ∪ obs.frames) } :
        State H R Msg).AgreesBefore T
      ({ st₂ with
        views := Function.update st₂.views i (st₁.views i ++ [⟨(w₁.clock i).read t, obs⟩])
        held := Function.update st₂.held i (st₁.held i ∪ obs.frames) } : State H R Msg) :=
    ⟨by simp only [h.views], h.handedNext, h.askedNext, h.inFlight, h.timers, h.sentCount,
      by simp only [h.held], h.plays, h.sent⟩
  have hsends := State.AgreesBefore.sendAll hnet i t (st₁.held i ∪ obs.frames)
    (σ i (st₁.views i ++ [⟨(w₁.clock i).read t, obs⟩])).sends hbase
  have hv : st₂.views i = st₁.views i := by rw [h.views]
  have hh : st₂.held i = st₁.held i := by rw [h.held]
  dsimp only [State.handle]
  rw [hclock, hv, hh]
  refine ⟨hsends.views, hsends.handedNext, hsends.askedNext, hsends.inFlight, ?_,
    hsends.sentCount, hsends.held, ?_, hsends.sent⟩
  · simp only [hsends.timers]
  · cases obs with
    | asked r outs st => simp only [hsends.plays, hspk.out r]
    | _ => simp only [hsends.plays]

end Run

/-! ## Canonical positions in `State.due` -/

private theorem due_length (st : State H R Msg) :
    st.due.length = 1 + R + st.inFlight.length + st.timers.length := by
  simp [State.due]
  omega

private theorem due_getElem_zero (st : State H R Msg) :
    st.due[0]'(by rw [due_length]; omega) = Due.handed st.handedNext := by
  simp [State.due]

private theorem due_getElem_asked (st : State H R Msg) (r : Fin R) :
    st.due[1 + r.1]'(by rw [due_length]; omega) = Due.asked r (st.askedNext r) := by
  have h1 : 1 + r.1 = r.1 + 1 := by omega
  simp only [State.due, h1]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp)]
  simp

private theorem due_getElem_arrival (st : State H R Msg) (p : ℕ) (hp : p < st.inFlight.length) :
    st.due[1 + R + p]'(by rw [due_length]; omega) = Due.arrival p := by
  simp only [State.due]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_map, List.length_finRange, List.getElem_map,
    List.getElem_range]
  congr 1; omega

private theorem due_getElem_timer (st : State H R Msg) (p : ℕ) (hp : p < st.timers.length) :
    st.due[1 + R + st.inFlight.length + p]'(by rw [due_length]; omega) = Due.timer p := by
  simp only [State.due]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_cons, List.length_map, List.length_finRange,
    List.length_range, List.getElem_map, List.getElem_range]
  congr 1; omega

/-- Canonical position of a `< T` pending event in the reduced order
`(category, localIndex)` shared by `st₁` and `st₂`. -/
private def canonRank (T : Time) (st : State H R Msg) (idx : ℕ) : ℕ × ℕ :=
  if idx = 0 then (0, 0)
  else if idx < 1 + R then (1, idx - 1)
  else if idx < 1 + R + st.inFlight.length then
    (2, (st.inFlight.take (idx - (1 + R))).countP (arrivesBefore T))
  else (3, idx - (1 + R + st.inFlight.length))

private theorem canonRank_lt_of_lt [DecidableEq H] {T : Time} {w : World H R} {st : State H R Msg}
    {i j : ℕ} (hij : i < j) (hj : j < st.due.length)
    (hiT : (st.key w (st.due[i]'(hij.trans hj))).1 < T) :
    Prod.Lex (· < ·) (· < ·) (canonRank T st i) (canonRank T st j) := by
  have hlen := due_length st
  unfold canonRank
  by_cases hi0 : i = 0
  · subst hi0
    have hj0 : j ≠ 0 := by omega
    rw [ite_eq_left rfl, ite_eq_right hj0]
    split_ifs <;> exact Prod.Lex.left _ _ (by omega)
  · have hj0 : j ≠ 0 := by omega
    rw [ite_eq_right hi0, ite_eq_right hj0]
    by_cases hi1 : i < 1 + R
    · rw [ite_eq_left hi1]
      by_cases hj1 : j < 1 + R
      · rw [ite_eq_left hj1]; exact Prod.Lex.right _ (by omega)
      · rw [ite_eq_right hj1]; split_ifs <;> exact Prod.Lex.left _ _ (by omega)
    · have hj1 : ¬ (j < 1 + R) := by omega
      rw [ite_eq_right hi1, ite_eq_right hj1]
      by_cases hi2 : i < 1 + R + st.inFlight.length
      · rw [ite_eq_left hi2]
        by_cases hj2 : j < 1 + R + st.inFlight.length
        · rw [ite_eq_left hj2]
          have hpi : i - (1 + R) < st.inFlight.length := by omega
          have hpj : j - (1 + R) < st.inFlight.length := by omega
          have hdue : st.due[i]'(hij.trans hj) = Due.arrival (i - (1 + R)) := by
            have := due_getElem_arrival st (i - (1 + R)) hpi
            convert this using 2
            omega
          rw [hdue] at hiT
          have hpred : arrivesBefore T st.inFlight[i - (1 + R)] = true := by
            simp only [arrivesBefore, decide_eq_true_eq]
            simpa [State.key, List.getElem?_eq_getElem hpi] using hiT
          exact Prod.Lex.right _ (countP_take_lt_of_lt (arrivesBefore T) st.inFlight
            (by omega) hpj hpred)
        · rw [ite_eq_right hj2]; exact Prod.Lex.left _ _ (by omega)
      · have hj2 : ¬ (j < 1 + R + st.inFlight.length) := by omega
        rw [ite_eq_right hi2, ite_eq_right hj2]
        exact Prod.Lex.right _ (by omega)

/-- Every `< T` pending event in `st₁.due` corresponds to an event in `st₂.due`
with the exact same `key` and exact same `canonRank`. -/
private theorem exists_match_due [DecidableEq H] {T : Time} {w₁ w₂ : World H R}
    (hsender : w₂.sender = w₁.sender) (hhost : w₂.host = w₁.host)
    (hsrc : World.SourceHandedSameBefore T w₁ w₂) (hspk : World.SpeakerAskedSameBefore T w₁ w₂)
    {st₁ st₂ : State H R Msg} (h : st₁.AgreesBefore T st₂) :
    ∀ (idx₁ : ℕ) (hidx₁ : idx₁ < st₁.due.length), (st₁.key w₁ st₁.due[idx₁]).1 < T →
      ∃ (idx₂ : ℕ) (hidx₂ : idx₂ < st₂.due.length),
        st₂.key w₂ st₂.due[idx₂] = st₁.key w₁ st₁.due[idx₁]
        ∧ canonRank T st₂ idx₂ = canonRank T st₁ idx₁ := by
  have hidx_eq : w₂.hostIndex = w₁.hostIndex := by
    funext x; unfold World.hostIndex; rw [hsender, hhost]
  intro idx₁ hidx₁ hlt
  have hlen₁ := due_length st₁
  by_cases h0 : idx₁ = 0
  · subst h0
    refine ⟨0, by rw [due_length]; omega, ?_, by simp [canonRank]⟩
    rw [due_getElem_zero, due_getElem_zero, h.handedNext]
    simp only [State.key]
    rw [due_getElem_zero] at hlt; simp only [State.key] at hlt
    rcases hsrc.handed st₁.handedNext with heq | ⟨hT, -⟩
    · rw [← h.handedNext, heq]
    · exact absurd hlt (not_lt.mpr hT)
  · by_cases h1 : idx₁ < 1 + R
    · let r : Fin R := ⟨idx₁ - 1, by omega⟩
      have heq1 : idx₁ = 1 + r.1 := by dsimp [r]; omega
      have hdue1 : st₁.due[idx₁] = Due.asked r (st₁.askedNext r) := by
        simpa [heq1] using due_getElem_asked st₁ r
      refine ⟨1 + r.1, by rw [due_length]; omega, ?_, ?_⟩
      · rw [due_getElem_asked, hdue1]
        simp only [State.key]
        rw [hdue1] at hlt; simp only [State.key] at hlt
        rcases hspk.asked r (st₁.askedNext r) with heq | ⟨hT, -⟩
        · rw [← h.askedNext, heq]
        · exact absurd hlt (not_lt.mpr hT)
      · simp [canonRank, h0, h1, r]; omega
    · by_cases h2 : idx₁ < 1 + R + st₁.inFlight.length
      · let p₁ : ℕ := idx₁ - (1 + R)
        have hp₁ : p₁ < st₁.inFlight.length := by omega
        have heq1 : idx₁ = 1 + R + p₁ := by omega
        have hdue1 : st₁.due[idx₁] = Due.arrival p₁ := by
          simpa [heq1] using due_getElem_arrival st₁ p₁ hp₁
        rw [hdue1] at hlt ⊢
        have harr : st₁.inFlight[p₁].arrival < T := by
          simpa [State.key, List.getElem?_eq_getElem hp₁] using hlt
        have hpred : arrivesBefore T st₁.inFlight[p₁] = true := by
          simp [arrivesBefore, harr]
        let k := (st₁.inFlight.take p₁).countP (arrivesBefore T)
        have hkget := getElem?_filter_countP (arrivesBefore T) st₁.inFlight p₁ hp₁ hpred
        have hklt₁ : k < (st₁.inFlight.filter (arrivesBefore T)).length := by
          by_contra hge; rw [List.getElem?_eq_none (not_lt.mp hge)] at hkget; cases hkget
        have hklt₂ : k < (st₂.inFlight.filter (arrivesBefore T)).length := by rwa [← h.inFlight]
        obtain ⟨p₂, hp₂, -, hcount₂, hm₂⟩ :=
          exists_index_of_filter (arrivesBefore T) st₂.inFlight k hklt₂
        have hmeq : st₁.inFlight[p₁] = st₂.inFlight[p₂] := by
          have hkget' : (st₂.inFlight.filter (arrivesBefore T))[k]? = some st₁.inFlight[p₁] := by
            rwa [← h.inFlight]
          rw [List.getElem?_eq_getElem hklt₂, Option.some.injEq] at hkget'
          exact hkget'.symm.trans hm₂.symm
        refine ⟨1 + R + p₂, by rw [due_length]; omega, ?_, ?_⟩
        · rw [due_getElem_arrival st₂ p₂ hp₂]
          simp [State.key, List.getElem?_eq_getElem hp₁, List.getElem?_eq_getElem hp₂,
            hmeq, hidx_eq]
        · unfold canonRank
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
          simp [p₁, hcount₂, k]
      · let p : ℕ := idx₁ - (1 + R + st₁.inFlight.length)
        have hp : p < st₁.timers.length := by omega
        have hp₂ : p < st₂.timers.length := by rwa [← h.timers]
        have heq1 : idx₁ = 1 + R + st₁.inFlight.length + p := by omega
        have hdue1 : st₁.due[idx₁] = Due.timer p := by
          simpa [heq1] using due_getElem_timer st₁ p hp
        refine ⟨1 + R + st₂.inFlight.length + p, by rw [due_length]; omega, ?_, ?_⟩
        · rw [due_getElem_timer st₂ p hp₂, hdue1]
          simp [State.key, h.timers]
        · unfold canonRank
          have hne0 : ¬ (1 + R + st₂.inFlight.length + p = 0) := by omega
          have hge1 : ¬ (1 + R + st₂.inFlight.length + p < 1 + R) := by omega
          have hge2 : ¬ (1 + R + st₂.inFlight.length + p < 1 + R + st₂.inFlight.length) := by omega
          rw [ite_eq_right hne0, ite_eq_right hge1, ite_eq_right hge2,
            ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
          simp [p]

section Step

variable [DecidableEq H]

/-- **One step keeps two agreeing states in agreement before `T`.** -/
theorem State.AgreesBefore.step {T : Time} {w₁ w₂ : World H R}
    (hsender : w₂.sender = w₁.sender) (hhost : w₂.host = w₁.host)
    (hclock : w₂.clock = w₁.clock) (hsrc : World.SourceHandedSameBefore T w₁ w₂)
    (hspk : World.SpeakerAskedSameBefore T w₁ w₂) (htgt : w₂.target = w₁.target)
    (hnet : World.NetworkSameBefore T w₁ w₂) (σ : Solution H R Msg) (lookahead : ℕ+)
    {st₁ st₂ : State H R Msg} (h : st₁.AgreesBefore T st₂) {e₁ : Due R}
    (he₁ : earliest (st₁.key w₁) st₁.due = some e₁) (hT : (st₁.key w₁ e₁).1 < T) :
    (st₁.step σ w₁ lookahead).AgreesBefore T (st₂.step σ w₂ lookahead) := by
  obtain ⟨idx₁, hidx₁, rfl, hprev₁, hnext₁⟩ := (earliest_eq_some_iff _ _ _).mp he₁
  obtain ⟨idx₂, hidx₂, hkeyeq, hrank⟩ :=
    exists_match_due hsender hhost hsrc hspk h idx₁ hidx₁ hT
  have hlex_asymm : ∀ {a b : ℕ × ℕ},
      Prod.Lex (· < ·) (· < ·) a b → ¬ Prod.Lex (· < ·) (· < ·) b a := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h1 h2
    cases h1 <;> cases h2 <;> omega
  have hlex_irrefl : ∀ (a : ℕ × ℕ), ¬ Prod.Lex (· < ·) (· < ·) a a := by
    rintro ⟨a1, a2⟩ h1; cases h1 <;> omega
  have he₂ : earliest (st₂.key w₂) st₂.due = some st₂.due[idx₂] := by
    rw [earliest_eq_some_iff]
    refine ⟨idx₂, hidx₂, rfl, fun j₂ hj₂ => ?_, fun j₂ hj₂ _ => ?_⟩
    · by_cases hjT : (st₂.key w₂ (st₂.due[j₂]'(hj₂.trans hidx₂))).1 < T
      · obtain ⟨j₁, hj₁, hjkey, hjrank⟩ :=
          exists_match_due hsender.symm hhost.symm hsrc.symm hspk.symm h.symm j₂
            (hj₂.trans hidx₂) hjT
        have hlt2 := canonRank_lt_of_lt hj₂ hidx₂ hjT
        rw [← hjrank, hrank] at hlt2
        have hj1lt : j₁ < idx₁ := by
          rcases lt_trichotomy j₁ idx₁ with h1 | rfl | h1
          · exact h1
          · exact absurd hlt2 (hlex_irrefl _)
          · exact absurd (canonRank_lt_of_lt h1 hj₁ hT) (hlex_asymm hlt2)
        rw [hkeyeq, ← hjkey]
        exact hprev₁ j₁ hj1lt
      · left; rw [hkeyeq]; exact lt_of_lt_of_le hT (not_lt.mp hjT)
    · by_cases hjT : (st₂.key w₂ st₂.due[j₂]).1 < T
      · obtain ⟨j₁, hj₁, hjkey, -⟩ :=
          exists_match_due hsender.symm hhost.symm hsrc.symm hspk.symm h.symm j₂ hj₂ hjT
        rw [hkeyeq, ← hjkey]
        rcases lt_or_ge j₁ idx₁ with hlt | hge
        · exact keyLe_of_keyLt (hprev₁ j₁ hlt)
        · exact hnext₁ j₁ hj₁ hge
      · left; rw [hkeyeq]; exact lt_of_lt_of_le hT (not_lt.mp hjT)
  have hlen₁ := due_length st₁
  have hlen₂ := due_length st₂
  unfold State.step
  rw [he₁, he₂]
  by_cases h0 : idx₁ = 0
  · subst h0
    have h0₂ : idx₂ = 0 := by
      unfold canonRank at hrank; simp only [ite_true] at hrank
      by_contra hne; rw [ite_eq_right hne] at hrank
      split_ifs at hrank <;> exact absurd (congrArg Prod.fst hrank) (by simp)
    subst h0₂
    have hT0 : (st₁.key w₁ (Due.handed st₁.handedNext)).1 < T := by
      rwa [due_getElem_zero] at hT
    rw [due_getElem_zero, due_getElem_zero]
    dsimp only
    have hkept : w₂.source.kept st₂.handedNext = w₁.source.kept st₁.handedNext := by
      rw [← h.handedNext]
      simp only [State.key] at hT0
      rcases hsrc.kept st₁.handedNext with heq | ⟨h1, -⟩
      · exact heq.symm
      · exact absurd hT0 (not_lt.mpr h1)
    have hblk : w₂.source.brings st₂.handedNext = w₁.source.brings st₁.handedNext := by
      unfold CaptureDevice.brings CaptureDevice.block; rw [hkept, hsrc.first, h.handedNext]
    have hhand : w₂.source.handed st₂.handedNext = w₁.source.handed st₁.handedNext := by
      rw [← h.handedNext]
      simp only [State.key] at hT0
      rcases hsrc.handed st₁.handedNext with heq | ⟨h1, -⟩
      · exact heq.symm
      · exact absurd hT0 (not_lt.mpr h1)
    have hrep : w₂.source.reported st₂.handedNext = w₁.source.reported st₁.handedNext := by
      rw [← h.handedNext]
      simp only [State.key] at hT0
      rcases hsrc.reported st₁.handedNext with heq | ⟨h1, -⟩
      · exact heq.symm
      · exact absurd hT0 (not_lt.mpr h1)
    rw [hsender, hblk, hhand, hrep, h.handedNext, htgt]
    have hh := h.handle hclock hspk hnet σ lookahead w₁.sender (w₁.source.handed st₂.handedNext)
      (.handed ((w₁.source.brings st₂.handedNext).map fun n => (n, w₁.target n))
        (w₁.source.reported st₂.handedNext))
    exact ⟨hh.views, rfl, hh.askedNext, hh.inFlight, hh.timers, hh.sentCount, hh.held,
      hh.plays, hh.sent⟩
  · by_cases h1 : idx₁ < 1 + R
    · have h1₂ : idx₂ = idx₁ := by
        unfold canonRank at hrank
        rw [ite_eq_right h0, ite_eq_left h1] at hrank
        split_ifs at hrank with c0 c1 c2
        · exact absurd (congrArg Prod.fst hrank) (by simp)
        · have := congrArg Prod.snd hrank; dsimp only at this; omega
        · exact absurd (congrArg Prod.fst hrank) (by simp)
        · exact absurd (congrArg Prod.fst hrank) (by simp)
      let r : Fin R := ⟨idx₁ - 1, by omega⟩
      have heq1 : idx₁ = 1 + r.1 := by dsimp [r]; omega
      have heq2 : idx₂ = 1 + r.1 := by dsimp [r]; omega
      have hd1 : st₁.due[idx₁] = Due.asked r (st₁.askedNext r) := by
        simpa [heq1] using due_getElem_asked st₁ r
      have hd2 : st₂.due[idx₂] = Due.asked r (st₂.askedNext r) := by
        simpa [heq2] using due_getElem_asked st₂ r
      have hTr : (st₁.key w₁ (Due.asked r (st₁.askedNext r))).1 < T := by
        rwa [hd1] at hT
      have hblk : (w₂.speaker r).block (st₂.askedNext r) = (w₁.speaker r).block (st₁.askedNext r) := by
        unfold PlaybackDevice.block; rw [hspk.first r, h.askedNext]
      have hask : (w₂.speaker r).asked (st₂.askedNext r) = (w₁.speaker r).asked (st₁.askedNext r) := by
        rw [← h.askedNext]
        simp only [State.key] at hTr
        rcases hspk.asked r (st₁.askedNext r) with heq | ⟨h1', -⟩
        · exact heq.symm
        · exact absurd hTr (not_lt.mpr h1')
      have hrep : (w₂.speaker r).reported (st₂.askedNext r)
          = (w₁.speaker r).reported (st₁.askedNext r) := by
        rw [← h.askedNext]
        simp only [State.key] at hTr
        rcases hspk.reported r (st₁.askedNext r) with heq | ⟨h1', -⟩
        · exact heq.symm
        · exact absurd hTr (not_lt.mpr h1')
      rw [hd1, hd2]
      dsimp only
      rw [hhost, hblk, hask, hrep, h.askedNext]
      have hh := h.handle hclock hspk hnet σ lookahead (w₁.host r)
        ((w₁.speaker r).asked (st₂.askedNext r))
        (.asked r ((w₁.speaker r).block (st₂.askedNext r))
          ((w₁.speaker r).reported (st₂.askedNext r)))
      exact ⟨hh.views, hh.handedNext, rfl, hh.inFlight, hh.timers,
        hh.sentCount, hh.held, hh.plays, hh.sent⟩
    · by_cases h2 : idx₁ < 1 + R + st₁.inFlight.length
      · have h2₂ : ¬ idx₂ = 0 ∧ ¬ idx₂ < 1 + R ∧ idx₂ < 1 + R + st₂.inFlight.length
            ∧ (st₂.inFlight.take (idx₂ - (1 + R))).countP (arrivesBefore T)
              = (st₁.inFlight.take (idx₁ - (1 + R))).countP (arrivesBefore T) := by
          unfold canonRank at hrank
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] at hrank
          split_ifs at hrank with c0 c1 c2
          · exact absurd (congrArg Prod.fst hrank) (by simp)
          · exact absurd (congrArg Prod.fst hrank) (by simp)
          · exact ⟨c0, c1, c2, congrArg Prod.snd hrank⟩
          · exact absurd (congrArg Prod.fst hrank) (by simp)
        let p₁ := idx₁ - (1 + R)
        let p₂ := idx₂ - (1 + R)
        have hp₁ : p₁ < st₁.inFlight.length := by omega
        have hp₂ : p₂ < st₂.inFlight.length := by omega
        have heq1 : idx₁ = 1 + R + p₁ := by omega
        have heq2 : idx₂ = 1 + R + p₂ := by omega
        have hd1 : st₁.due[idx₁] = Due.arrival p₁ := by
          simpa [heq1] using due_getElem_arrival st₁ p₁ hp₁
        have hd2 : st₂.due[idx₂] = Due.arrival p₂ := by
          simpa [heq2] using due_getElem_arrival st₂ p₂ hp₂
        rw [hd1] at hT hkeyeq ⊢
        rw [hd2] at hkeyeq ⊢
        have hpred₁ : arrivesBefore T st₁.inFlight[p₁] = true := by
          simp only [arrivesBefore, decide_eq_true_eq]
          simpa [State.key, List.getElem?_eq_getElem hp₁] using hT
        have hpred₂ : arrivesBefore T st₂.inFlight[p₂] = true := by
          simp only [arrivesBefore, decide_eq_true_eq]
          rw [← hkeyeq] at hT
          simpa [State.key, List.getElem?_eq_getElem hp₂] using hT
        have hmeq : st₁.inFlight[p₁] = st₂.inFlight[p₂] := by
          have g1 := getElem?_filter_countP (arrivesBefore T) st₁.inFlight p₁ hp₁ hpred₁
          have g2 := getElem?_filter_countP (arrivesBefore T) st₂.inFlight p₂ hp₂ hpred₂
          rw [h.inFlight, ← h2₂.2.2.2] at g1
          exact Option.some.inj (g1.symm.trans g2)
        dsimp only
        rw [List.getElem?_eq_getElem hp₁, List.getElem?_eq_getElem hp₂]
        dsimp only
        rw [← hmeq, hclock]
        have herase : (st₁.inFlight.eraseIdx p₁).filter (arrivesBefore T)
            = (st₂.inFlight.eraseIdx p₂).filter (arrivesBefore T) := by
          rw [filter_eraseIdx_of_true (arrivesBefore T) st₁.inFlight p₁ hp₁ hpred₁,
            filter_eraseIdx_of_true (arrivesBefore T) st₂.inFlight p₂ hp₂ hpred₂,
            h.inFlight, h2₂.2.2.2]
        have hrel : State.AgreesBefore T
            ({ st₁ with inFlight := st₁.inFlight.eraseIdx p₁ } : State H R Msg)
            { st₂ with inFlight := st₂.inFlight.eraseIdx p₂ } :=
          ⟨h.views, h.handedNext, h.askedNext, herase, h.timers, h.sentCount, h.held,
            h.plays, h.sent⟩
        exact hrel.handle hclock hspk hnet σ lookahead _ _ _
      · have h3₂ : ¬ idx₂ = 0 ∧ ¬ idx₂ < 1 + R ∧ ¬ idx₂ < 1 + R + st₂.inFlight.length
            ∧ idx₂ - (1 + R + st₂.inFlight.length) = idx₁ - (1 + R + st₁.inFlight.length) := by
          unfold canonRank at hrank
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2] at hrank
          split_ifs at hrank with c0 c1 c2
          · exact absurd (congrArg Prod.fst hrank) (by simp)
          · exact absurd (congrArg Prod.fst hrank) (by simp)
          · exact absurd (congrArg Prod.fst hrank) (by simp)
          · exact ⟨c0, c1, c2, congrArg Prod.snd hrank⟩
        let p := idx₁ - (1 + R + st₁.inFlight.length)
        have hp₁ : p < st₁.timers.length := by omega
        have hp₂ : p < st₂.timers.length := by rwa [← h.timers]
        have heq1 : idx₁ = 1 + R + st₁.inFlight.length + p := by omega
        have heq2 : idx₂ = 1 + R + st₂.inFlight.length + p := by omega
        have hd1 : st₁.due[idx₁] = Due.timer p := by
          simpa [heq1] using due_getElem_timer st₁ p hp₁
        have hd2 : st₂.due[idx₂] = Due.timer p := by
          simpa [heq2] using due_getElem_timer st₂ p hp₂
        rw [hd1, hd2]
        dsimp only
        rw [← h.timers]
        cases hu : st₁.timers[p]? with
        | none => exact h
        | some u =>
          dsimp only
          have hrel : State.AgreesBefore T
              ({ st₁ with timers := st₁.timers.eraseIdx p } : State H R Msg)
              { st₂ with timers := st₁.timers.eraseIdx p } :=
            ⟨h.views, h.handedNext, h.askedNext, h.inFlight, rfl, h.sentCount, h.held,
              h.plays, h.sent⟩
          exact hrel.handle hclock hspk hnet σ lookahead _ _ _

/-- **The two runs agree before `T` while their events occur before `T`.** -/
theorem Solution.agreesBefore_states (σ : Solution H R Msg) {T : Time} {w₁ w₂ : World H R}
    (hsender : w₂.sender = w₁.sender) (hhost : w₂.host = w₁.host)
    (hclock : w₂.clock = w₁.clock) (hsrc : World.SourceHandedSameBefore T w₁ w₂)
    (hspk : World.SpeakerAskedSameBefore T w₁ w₂) (htgt : w₂.target = w₁.target)
    (hnet : World.NetworkSameBefore T w₁ w₂) (lookahead : ℕ+) :
    ∀ n, (∀ j < n, σ.eventTime w₁ lookahead j < T) →
      (σ.states w₁ lookahead n).AgreesBefore T (σ.states w₂ lookahead n)
  | 0, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | n + 1, hT => by
      have ih := Solution.agreesBefore_states σ hsender hhost hclock hsrc hspk htgt hnet
        lookahead n fun j hj => hT j (Nat.lt_succ_of_lt hj)
      obtain ⟨e, he⟩ := earliest_exists ((σ.states w₁ lookahead n).key w₁)
        (σ.states w₁ lookahead n).due_ne_nil
      have hTn := hT n (Nat.lt_succ_self n)
      simp only [Solution.eventTime, he] at hTn
      exact ih.step hsender hhost hclock hsrc hspk htgt hnet σ lookahead he hTn

/-- **What a speaker plays before `T` does not depend on later deliveries,
drops, capture handovers, or playback requests.** -/
theorem Solution.plays_eq_of_agreesBefore_asked (σ : Solution H R Msg) {T : Time} {w₁ w₂ : World H R}
    (hsender : w₂.sender = w₁.sender) (hhost : w₂.host = w₁.host)
    (hclock : w₂.clock = w₁.clock) (hsrc : World.SourceHandedSameBefore T w₁ w₂)
    (hspk : World.SpeakerAskedSameBefore T w₁ w₂) (htgt : w₂.target = w₁.target)
    (hnet : World.NetworkSameBefore T w₁ w₂) (lookahead : ℕ+) {r : Fin R} {b k : ℕ}
    (hb : (w₁.speaker r).asked b < T) (hk : k ∈ (w₁.speaker r).block b) :
    σ.plays w₂ lookahead r k = σ.plays w₁ lookahead r k := by
  have hTime : ∀ n, (σ.states w₁ lookahead n).askedNext r ≤ b →
      σ.eventTime w₁ lookahead n < T := by
    intro n hn
    have h1 := (σ.eventTime_dueFrom w₁ lookahead n).2.1 r
    have h2 : (w₁.speaker r).asked ((σ.states w₁ lookahead n).askedNext r)
        ≤ (w₁.speaker r).asked b := (w₁.speaker r).asked_mono hn
    linarith
  have hpending : ∀ n, ¬ k < (w₁.speaker r).first ((σ.states w₁ lookahead n).askedNext r) →
      (σ.states w₁ lookahead n).askedNext r ≤ b := by
    intro n hn
    by_contra hlt
    have h1 : b + 1 ≤ (σ.states w₁ lookahead n).askedNext r := by omega
    have h2 := (w₁.speaker r).first_strictMono.monotone h1
    unfold PlaybackDevice.block at hk
    rw [List.mem_range'_1] at hk
    have := (w₁.speaker r).first_strictMono (Nat.lt_succ_self b)
    omega
  have hsame : ∀ n, (∀ j < n,
        ¬ k < (w₁.speaker r).first ((σ.states w₁ lookahead j).askedNext r)) →
      (σ.states w₁ lookahead n).AgreesBefore T (σ.states w₂ lookahead n) := fun n hn =>
    σ.agreesBefore_states hsender hhost hclock hsrc hspk htgt hnet lookahead n
      fun j hj => hTime j (hpending j (hn j hj))
  unfold Solution.plays
  rw [hspk.first r]
  by_cases hex : ∃ n, k < (w₁.speaker r).first ((σ.states w₁ lookahead n).askedNext r)
  · have hmin : ∀ j < Nat.find hex,
        ¬ k < (w₁.speaker r).first ((σ.states w₁ lookahead j).askedNext r) :=
      fun j hj => Nat.find_min hex hj
    have hS := hsame (Nat.find hex) hmin
    have hex₂ : ∃ n, k < (w₁.speaker r).first ((σ.states w₂ lookahead n).askedNext r) :=
      ⟨Nat.find hex, by rw [← hS.askedNext]; exact Nat.find_spec hex⟩
    have hfind : Nat.find hex₂ = Nat.find hex := by
      rw [Nat.find_eq_iff]
      refine ⟨by rw [← hS.askedNext]; exact Nat.find_spec hex, fun j hj => ?_⟩
      have hSj := hsame j fun i hi => hmin i (hi.trans hj)
      rw [← hSj.askedNext]
      exact hmin j hj
    rw [dite_eq_left hex₂, dite_eq_left hex, hfind, hS.plays]
  · have hall : ∀ n, ¬ k < (w₁.speaker r).first ((σ.states w₁ lookahead n).askedNext r) :=
      fun n hn => hex ⟨n, hn⟩
    have hex₂ : ¬ ∃ n, k < (w₁.speaker r).first ((σ.states w₂ lookahead n).askedNext r) := by
      rintro ⟨n, hn⟩
      have hS := hsame n fun j _ => hall j
      rw [← hS.askedNext] at hn
      exact hall n hn
    rw [dite_eq_right hex₂, dite_eq_right hex]

/-- **What a speaker plays before `T` does not depend on later deliveries,
drops, or capture handovers.** -/
theorem Solution.plays_eq_of_agreesBefore (σ : Solution H R Msg) {T : Time} {w₁ w₂ : World H R}
    (hsender : w₂.sender = w₁.sender) (hhost : w₂.host = w₁.host)
    (hclock : w₂.clock = w₁.clock) (hsrc : World.SourceHandedSameBefore T w₁ w₂)
    (hspk : w₂.speaker = w₁.speaker) (htgt : w₂.target = w₁.target)
    (hnet : World.NetworkSameBefore T w₁ w₂) (lookahead : ℕ+) {r : Fin R} {b k : ℕ}
    (hb : (w₁.speaker r).asked b < T) (hk : k ∈ (w₁.speaker r).block b) :
    σ.plays w₂ lookahead r k = σ.plays w₁ lookahead r k :=
  σ.plays_eq_of_agreesBefore_asked hsender hhost hclock hsrc
    (World.SpeakerAskedSameBefore.of_eq hspk) htgt hnet lookahead hb hk

end Step

end Unisono.Spec
