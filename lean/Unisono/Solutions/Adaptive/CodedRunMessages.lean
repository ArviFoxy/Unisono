/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.ChosenMessages
public import Unisono.Solutions.Adaptive.AlgorithmCodedDelivery
public import Unisono.Solutions.Adaptive.AlgorithmInvariants

/-!
# Messages on the run of a coded solution

* `coded_step`: one step of the run of a coded solution in full.
* `sendsAt`: what a host sends at a step; `inFlight_of_sendsAt`, `inFlight_handled`,
  `message_arrives`: a message that the network delivers is in transit and is handled when it
  arrives.
* `HandlesAt`: a host handles an observation at a step.
* `SentIn`, `FirstSent`: a message of a kind that the run sends in a window of true time, and the
  first one; `SendRule.mem_isAt_iff`: the message that a run chooses by a rule, read from the draw,
  is the first one of its kind.
* `block_held_of_arrivals`: enough symbols that arrive give back the block.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Optimal.V2

/-! ## Messages on the run of a coded solution -/

section CodedRun

variable {H : Type} {R : ℕ} {Msg : Type} [DecidableEq H]

/-- **One step of a coded run in full** (`coded_step`): a host `h` handles an observation `obs` at
the time of the step. Its view grows by the event, its sends join the messages, and it holds the
frames of the event; when the event is an arrival, the symbol that arrives is recorded. -/
theorem coded_step (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ) :
    ∃ (h : H) (obs : Observation H R (Msg × CodedSend)) (st' : CodedState H R Msg),
      st'.views = (σ.states w la n).views ∧ st'.sentCount = (σ.states w la n).sentCount
      ∧ st'.held = (σ.states w la n).held ∧ st'.symbols = (σ.states w la n).symbols
      ∧ (∀ msg ∈ (σ.states w la n).inFlight, msg ∈ st'.inFlight
        ∨ ∃ p, earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
            = some (.arrival p) ∧ (σ.states w la n).inFlight[p]? = some msg
          ∧ σ.eventTime w la n = msg.arrival ∧ h = msg.destination
          ∧ obs = .received msg.origin msg.contents ((σ.states w la n).brought msg)
              ((w.clock msg.destination).read msg.reached))
      ∧ (σ.states w la (n + 1)).views
          = (st'.handle σ w la h (σ.eventTime w la n) obs).views
      ∧ (σ.states w la (n + 1)).sentCount
          = (st'.handle σ w la h (σ.eventTime w la n) obs).sentCount
      ∧ (σ.states w la (n + 1)).held = (st'.handle σ w la h (σ.eventTime w la n) obs).held
      ∧ (σ.states w la (n + 1)).symbols
          = (st'.handle σ w la h (σ.eventTime w la n) obs).symbols
      ∧ (σ.states w la (n + 1)).inFlight
          = (st'.handle σ w la h (σ.eventTime w la n) obs).inFlight
      ∧ (∀ b, earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
          = some (.handed b) → h = w.sender ∧ obs = .handed
            ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)
            ∧ σ.eventTime w la n = w.source.handed b)
      ∧ ((∃ b, earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
            = some (.handed b) ∧ (σ.states w la (n + 1)).handedNext = b + 1
            ∧ (σ.states w la n).handedNext = b)
          ∨ (σ.states w la (n + 1)).handedNext = (σ.states w la n).handedNext
            ∧ ∀ fr rep, obs ≠ .handed fr rep)
      ∧ (∀ msg ∈ st'.inFlight, msg ∈ (σ.states w la n).inFlight)
      ∧ ∀ o c fr s, obs = .received o c fr s →
        ∃ msg ∈ (σ.states w la n).inFlight, fr = (σ.states w la n).brought msg := by
  set st := σ.states w la n with hst
  obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  have ht : σ.eventTime w la n = (st.toState.key w e).1 := by
    unfold CodedSolution.eventTime
    rw [← hst, he]
  have hs : σ.states w la (n + 1) = st.step σ w la := rfl
  rcases st.toState.mem_due (earliest_spec _ _ _ he).1 with rfl | ⟨r, rfl⟩ | ⟨q, hq, rfl⟩
    | ⟨q, hq, rfl⟩
  · have ht' : σ.eventTime w la n = w.source.handed st.handedNext := ht
    refine ⟨w.sender, .handed ((w.source.brings st.handedNext).map fun k => (k, w.target k))
      (w.source.reported st.handedNext), st, rfl, rfl, rfl, rfl, fun msg hmsg => Or.inl hmsg, ?_⟩
    rw [hs, ht']
    unfold CodedState.step
    rw [he]
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun b hb => ?_, Or.inl ⟨_, rfl, rfl, rfl⟩, fun _ h => h,
      fun _ _ _ _ h => (nomatch h)⟩
    obtain rfl := Due.handed.inj (Option.some.inj hb)
    exact ⟨rfl, rfl, rfl⟩
  · have ht' : σ.eventTime w la n = (w.speaker r).asked (st.askedNext r) := ht
    refine ⟨w.host r, .asked r ((w.speaker r).block (st.askedNext r))
      ((w.speaker r).reported (st.askedNext r)), st, rfl, rfl, rfl, rfl,
      fun msg hmsg => Or.inl hmsg, ?_⟩
    rw [hs, ht']
    unfold CodedState.step
    rw [he]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun b hb => (nomatch hb),
      Or.inr ⟨(handle_counts σ w la st _ _ _).1, fun _ _ => nofun⟩, fun _ h => h,
      fun _ _ _ _ h => (nomatch h)⟩
  · have hm := List.getElem?_eq_getElem hq
    have ht' : σ.eventTime w la n = st.inFlight[q].arrival := by
      rw [ht]; simp only [State.key, hm, Option.map_some, Option.getD_some]
    refine ⟨st.inFlight[q].destination, .received st.inFlight[q].origin st.inFlight[q].contents
      (st.brought st.inFlight[q]) ((w.clock st.inFlight[q].destination).read
        st.inFlight[q].reached), { st with inFlight := st.inFlight.eraseIdx q }, rfl, rfl, rfl,
      rfl, fun msg hmsg => ?_, ?_⟩
    · by_cases hin : msg ∈ st.inFlight.eraseIdx q
      · exact Or.inl hin
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmsg
        have hiq : i = q := by
          by_contra hne
          exact hin (List.mem_eraseIdx_iff_getElem.mpr ⟨i, hi, hne, rfl⟩)
        subst hiq
        exact Or.inr ⟨i, he, hm, ht', rfl, rfl⟩
    rw [hs, ht']
    unfold CodedState.step
    rw [he]
    simp only [hm]
    refine ⟨trivial, trivial, trivial, trivial, trivial, fun b hb => (nomatch hb), Or.inr ?_,
      fun _ h => List.mem_of_mem_eraseIdx h, fun o c fr s h => ?_⟩
    · exact ⟨(handle_counts σ w la _ _ _ _).1, fun _ _ => nofun⟩
    · obtain ⟨-, -, rfl, -⟩ := Observation.received.inj h
      exact ⟨_, List.getElem_mem hq, rfl⟩
  · have hm := List.getElem?_eq_getElem hq
    have ht' : σ.eventTime w la n = st.timers[q].time := by
      rw [ht]; simp only [State.key, hm, Option.map_some, Option.getD_some]
    refine ⟨st.timers[q].host, .timer, { st with timers := st.timers.eraseIdx q }, rfl, rfl, rfl,
      rfl, fun msg hmsg => Or.inl hmsg, ?_⟩
    rw [hs, ht']
    unfold CodedState.step
    rw [he]
    simp only [hm]
    exact ⟨trivial, trivial, trivial, trivial, trivial, fun b hb => (nomatch hb),
      Or.inr ⟨(handle_counts σ w la _ _ _ _).1, fun _ _ => nofun⟩, fun _ h => h,
      fun _ _ _ _ h => (nomatch h)⟩

/-- What host `h` sends at step `n` of the run of a coded solution in a world: the sends of its
action at the event of the step, when it handles that event, and nothing otherwise. -/
def sendsAt (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ) (h : H) :
    List (H × Msg × CodedSend) :=
  if ((σ.states w la (n + 1)).views h).length = ((σ.states w la n).views h).length then []
  else (σ h ((σ.states w la (n + 1)).views h)).sends

/-- Sending messages does not remove messages in transit. -/
theorem coded_sendAll_inFlight_mem (w : World H R) (h : H) (t : Time) (held : Finset ℕ) :
    ∀ (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg)
      {msg : InFlight H (Msg × CodedSend)}, msg ∈ st.inFlight →
      msg ∈ (st.sendAll w h t held sends).inFlight
  | [], _, _, hm => hm
  | s :: l, st, _, hm => by
    refine coded_sendAll_inFlight_mem w h t held l
      (st.send w h t s.1 s.2.1 (s.2.2.authorize held)) ?_
    simp only [CodedState.send]
    split
    · exact List.mem_append_left _ hm
    · exact hm

/-- **The messages a host sends at an event, and their delivery** (`coded_sendAll_delivered`): the
entry `l` of `sends`, to host `j`, has on the link the number `sentCount` plus the number of earlier
entries to `j`; if the network delivers it, it is in transit after the event. -/
theorem coded_sendAll_delivered (w : World H R) (h : H) (t : Time) (held : Finset ℕ) :
    ∀ (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg) (l : ℕ)
      {s : H × Msg × CodedSend}, sends[l]? = some s → ∀ {a : Time},
      w.network.deliver h s.1 t (st.sentCount h s.1 + countTo sends l s.1) = some a →
      (⟨a, w.network.reach h s.1 t (st.sentCount h s.1 + countTo sends l s.1), h, s.1,
          (s.2.1, s.2.2.authorize held), (s.2.2.authorize held).rawFrames⟩ :
            InFlight H (Msg × CodedSend))
        ∈ (st.sendAll w h t held sends).inFlight
  | [], _, _, _, hs, _, _ => by simp at hs
  | x :: xs, st, 0, s, hs, a, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    have hc : countTo (x :: xs) 0 x.1 = 0 := by simp [countTo]
    rw [hc, Nat.add_zero] at ha ⊢
    refine coded_sendAll_inFlight_mem w h t held xs
      (st.send w h t x.1 x.2.1 (x.2.2.authorize held)) ?_
    simp only [CodedState.send, ha]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  | x :: xs, st, l + 1, s, hs, a, ha => by
    simp only [List.getElem?_cons_succ] at hs
    have hcount : (st.send w h t x.1 x.2.1 (x.2.2.authorize held)).sentCount h s.1
        + countTo xs l s.1 = st.sentCount h s.1 + countTo (x :: xs) (l + 1) s.1 := by
      rw [countTo_eq_countP, countTo_eq_countP, List.take_succ_cons, List.countP_cons]
      by_cases hx : x.1 = s.1
      · simp only [CodedState.send, hx, Function.update_self, decide_true, ↓reduceIte]
        omega
      · simp only [CodedState.send, Function.update_self, Function.update_of_ne (Ne.symm hx), hx,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
    have h := coded_sendAll_delivered w h t held xs
      (st.send w h t x.1 x.2.1 (x.2.2.authorize held)) l hs (a := a) (by rw [hcount]; exact ha)
    rw [hcount] at h
    exact h

/-- **A message that a run sends and the network delivers is in transit**
(`inFlight_of_sendsAt`). -/
theorem inFlight_of_sendsAt (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) {n l : ℕ} {h : H}
    {s : H × Msg × CodedSend} (hs : (sendsAt σ w la n h)[l]? = some s) {a : Time}
    (ha : w.network.deliver h s.1 (σ.eventTime w la n)
      ((σ.states w la n).sentCount h s.1 + countTo (sendsAt σ w la n h) l s.1) = some a) :
    ∃ msg ∈ (σ.states w la (n + 1)).inFlight, msg.arrival = a ∧ msg.origin = h
      ∧ msg.destination = s.1
      ∧ msg.contents = (s.2.1, s.2.2.authorize ((σ.states w la (n + 1)).held h)) := by
  obtain ⟨h', obs, st', hv, hc, hh, -, -, hv', -, hh', -, hf', -⟩ := coded_step σ w la n
  have hviews : (σ.states w la (n + 1)).views = Function.update (σ.states w la n).views h'
      ((σ.states w la n).views h' ++ [⟨(w.clock h').read (σ.eventTime w la n), obs⟩]) := by
    rw [hv', handle_views_eq, hv]
  have hhh : h = h' := by
    by_contra hne
    have hnil : sendsAt σ w la n h = [] := by
      simp only [sendsAt, hviews, Function.update_of_ne hne, ↓reduceIte]
    simp [hnil] at hs
  subst hhh
  have hsends : sendsAt σ w la n h = (σ h (st'.views h
      ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])).sends := by
    simp only [sendsAt, hviews, Function.update_self, hv, List.length_append, List.length_singleton,
      Nat.add_eq_left, one_ne_zero, ↓reduceIte]
  have hheld : (σ.states w la (n + 1)).held h = st'.held h ∪ obs.frames := by
    rw [hh', CodedState.handle_held]
    simp
  rw [hsends] at hs ha
  have key := coded_sendAll_delivered w h (σ.eventTime w la n) (st'.held h ∪ obs.frames)
    (σ h (st'.views h ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])).sends
    (st'.observe w h (σ.eventTime w la n) obs) l hs (a := a) (by
      show w.network.deliver h s.1 _ (st'.sentCount h s.1 + _) = _
      rw [hc]
      exact ha)
  refine ⟨_, by rw [hf']; exact key, rfl, rfl, rfl, ?_⟩
  rw [hheld]

/-- **A message in transit is handled when it arrives** (`inFlight_handled`), in a run that passes
every true time. -/
theorem inFlight_handled (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (hpass : ∀ T : Time, ∃ n, T < σ.eventTime w la n) {n : ℕ}
    {msg : InFlight H (Msg × CodedSend)} (hmsg : msg ∈ (σ.states w la n).inFlight) :
    ∃ n' p, n ≤ n' ∧ earliest ((σ.states w la n').toState.key w) (σ.states w la n').toState.due
        = some (.arrival p)
      ∧ (σ.states w la n').inFlight[p]? = some msg ∧ σ.eventTime w la n' = msg.arrival := by
  by_contra hnone
  have hin : ∀ k, n ≤ k → msg ∈ (σ.states w la k).inFlight := by
    intro k hk
    induction hk with
    | refl => exact hmsg
    | @step k hk ih =>
      obtain ⟨h, obs, st', -, -, -, -, hmem, -, -, -, -, hf, -⟩ := coded_step σ w la k
      rcases hmem msg ih with h1 | ⟨p, hp, hp', ht, -⟩
      · rw [hf]
        exact coded_sendAll_inFlight_mem w _ _ _ _ _ h1
      · exact absurd ⟨k, p, hk, hp, hp', ht⟩ hnone
  obtain ⟨N, hN⟩ := hpass msg.arrival
  have hk := hin (max n N) (le_max_left _ _)
  have h1 := (σ.eventTime_dueFrom w la (max n N)).2.2.1 msg hk
  have h2 := CodedSolution.eventTime_mono σ w la (le_max_right n N)
  linarith

/-- **What the arrival of a message does** (`arrival_step`): its destination holds the frames that
it brings and records its symbol, and its view grows by the arrival. -/
theorem arrival_step (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) {n p : ℕ}
    {msg : InFlight H (Msg × CodedSend)}
    (he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
      = some (.arrival p)) (hp : (σ.states w la n).inFlight[p]? = some msg) :
    σ.eventTime w la n = msg.arrival
      ∧ (σ.states w la (n + 1)).views = Function.update (σ.states w la n).views msg.destination
        ((σ.states w la n).views msg.destination ++ [⟨(w.clock msg.destination).read msg.arrival,
          .received msg.origin msg.contents ((σ.states w la n).brought msg)
            ((w.clock msg.destination).read msg.reached)⟩])
      ∧ (σ.states w la (n + 1)).symbols msg.destination
        = (σ.states w la n).symbolsAfter msg.destination (.received msg.origin msg.contents
          ((σ.states w la n).brought msg) ((w.clock msg.destination).read msg.reached)) := by
  have ht : σ.eventTime w la n = msg.arrival := by
    unfold CodedSolution.eventTime
    rw [he]
    simp only [State.key, hp, Option.map_some, Option.getD_some]
  refine ⟨ht, ?_, ?_⟩
  · show ((σ.states w la n).step σ w la).views = _
    unfold CodedState.step
    rw [he]
    simp only [hp]
    rw [handle_views_eq]
  · show ((σ.states w la n).step σ w la).symbols msg.destination = _
    unfold CodedState.step
    rw [he]
    simp only [hp]
    rw [CodedState.handle_symbols]
    simp only [↓reduceIte]
    rfl

/-- A host keeps the symbols it has received. -/
theorem symbols_mono (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (h : H) (g : FecGroup)
    {n k : ℕ} (hnk : n ≤ k) :
    (σ.states w la n).symbols h g ⊆ (σ.states w la k).symbols h g := by
  classical
  induction hnk with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih =>
    refine ih.trans ?_
    obtain ⟨h', obs, st', -, -, -, hsy, -, -, -, -, hsy', -⟩ := coded_step σ w la k
    rw [hsy', CodedState.handle_symbols, ← hsy]
    split_ifs with hh
    · subst hh
      unfold CodedState.symbolsAfter
      split
      · rename_i o c g' i fr stamp
        by_cases hg : g = g'
        · subst hg
          rw [Function.update_self]
          exact Finset.subset_insert _ _
        · rw [Function.update_of_ne hg]
      · exact Finset.Subset.refl _
    · exact Finset.Subset.refl _

/-- A message in transit after a host sends was in transit before, or is one of its sends. -/
theorem mem_coded_sendAll_inFlight (w : World H R) (h : H) (t : Time) (held : Finset ℕ) :
    ∀ (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg)
      {msg : InFlight H (Msg × CodedSend)}, msg ∈ (st.sendAll w h t held sends).inFlight →
      msg ∈ st.inFlight ∨ ∃ s ∈ sends, msg.contents = (s.2.1, s.2.2.authorize held)
  | [], _, _, hm => Or.inl hm
  | x :: l, st, msg, hm => by
    rcases mem_coded_sendAll_inFlight w h t held l
      (st.send w h t x.1 x.2.1 (x.2.2.authorize held)) hm with h1 | ⟨s, hs, hc⟩
    · simp only [CodedState.send] at h1
      split at h1
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact Or.inl h1
        · rw [List.mem_singleton.1 h1]
          exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
      · exact Or.inl h1
    · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hc⟩

/-- **A host holds the frames that the events of its view bring** (`views_frames_subset_held`). -/
theorem views_frames_subset_held (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ)
    (h : H) : ∀ e ∈ (σ.states w la n).views h, e.observation.frames ⊆ (σ.states w la n).held h := by
  induction n with
  | zero => exact fun e he => absurd he List.not_mem_nil
  | succ n ih =>
    obtain ⟨h', obs, st', hv, -, hh, -, -, hv', -, hh', -⟩ := coded_step σ w la n
    intro e he
    rw [hv', handle_views_eq, hv] at he
    rw [hh', CodedState.handle_held, hh]
    by_cases hhh : h = h'
    · subst hhh
      rw [Function.update_self] at he
      rw [ite_eq_left rfl]
      rcases List.mem_append.1 he with he | he
      · exact (ih e he).trans Finset.subset_union_left
      · rw [List.mem_singleton.1 he]
        exact Finset.subset_union_right
    · rw [Function.update_of_ne hhh] at he
      rw [ite_eq_right hhh]
      exact ih e he

end CodedRun

/-! ## The events that the hosts handle -/

section Handles

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **Host `h` handles the observation `obs` at step `n` of the run** (`HandlesAt`). -/
def HandlesAt {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ) (h : H)
    (obs : Observation H R (Msg × CodedSend)) : Prop :=
  (σ.states w la (n + 1)).views h
    = (σ.states w la n).views h ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩]

/-- The events of a view are handled at earlier steps: a host with a view that is not empty has
handled an event. -/
theorem exists_handlesAt {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ)
    (h : H) (hv : (σ.states w la n).views h ≠ []) : ∃ n' < n, ∃ obs, HandlesAt σ w la n' h obs := by
  induction n with
  | zero => exact absurd rfl hv
  | succ n ih =>
    obtain ⟨h', obs, hviews, -⟩ := states_succ_cases σ w la n
    by_cases hh : h = h'
    · subst hh
      exact ⟨n, Nat.lt_succ_self n, obs, by rw [HandlesAt, hviews, Function.update_self]⟩
    · rw [hviews, Function.update_of_ne hh] at hv
      obtain ⟨n', hn', h1⟩ := ih hv
      exact ⟨n', hn'.trans (Nat.lt_succ_self n), h1⟩

/-- A host that has handled an event has a view that is not empty. -/
theorem views_ne_nil_of_handlesAt {Msg : Type} {σ : CodedSolution H R Msg} {w : World H R} {la : ℕ+}
    {n' n : ℕ} {h : H} {obs : Observation H R (Msg × CodedSend)} (hat : HandlesAt σ w la n' h obs)
    (hn : n' < n) : (σ.states w la n).views h ≠ [] := by
  induction hn with
  | refl => rw [hat]; simp
  | @step n _ ih =>
    obtain ⟨h', obs', hviews, -⟩ := states_succ_cases σ w la n
    rw [hviews]
    by_cases hh : h = h'
    · subst hh
      simp
    · rwa [Function.update_of_ne hh]

end Handles

/-! ## The first message of a kind that a run sends in a window -/

section FirstSent

variable {H : Type} {R : ℕ} {Msg : Type} [DecidableEq H]

/-- **A message of a kind that the run sends in a window** (`SentIn`): entry `l` of what host `h`
sends at step `n` of the run goes to host `dest` with a content in `C`, at a true time from `t₀` to
before `t₁`. -/
def SentIn (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (h dest : H)
    (C : Set (Msg × CodedSend)) (t₀ t₁ : Time) (n l : ℕ) : Prop :=
  (∃ s, (sendsAt σ w la n h)[l]? = some s ∧ s.1 = dest ∧ s.2 ∈ C)
    ∧ t₀ ≤ σ.eventTime w la n ∧ σ.eventTime w la n < t₁

/-- **The first message of a kind that the run sends in a window** (`FirstSent`): it is one, and no
other is sent before it. -/
def FirstSent (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (h dest : H)
    (C : Set (Msg × CodedSend)) (t₀ t₁ : Time) (n l : ℕ) : Prop :=
  SentIn σ w la h dest C t₀ t₁ n l
    ∧ ∀ n' l', SentIn σ w la h dest C t₀ t₁ n' l' → n < n' ∨ n = n' ∧ l ≤ l'

/-- The number, among the messages from host `h` to host `dest`, of the message at entry `l` of what
`h` sends at step `n`. -/
def numberAt (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (h dest : H) (n l : ℕ) : ℕ :=
  (σ.states w la n).sentCount h dest + countTo (sendsAt σ w la n h) l dest

/-- When the run sends a message of a kind in a window, there is a first one. -/
theorem SentIn.exists_first {σ : CodedSolution H R Msg} {w : World H R} {la : ℕ+} {h dest : H}
    {C : Set (Msg × CodedSend)} {t₀ t₁ : Time} {n l : ℕ}
    (hs : SentIn σ w la h dest C t₀ t₁ n l) :
    ∃ n' l', FirstSent σ w la h dest C t₀ t₁ n' l' := by
  classical
  have hN : ∃ n, ∃ l, SentIn σ w la h dest C t₀ t₁ n l := ⟨n, l, hs⟩
  have hL : ∃ l, SentIn σ w la h dest C t₀ t₁ (Nat.find hN) l := Nat.find_spec hN
  refine ⟨Nat.find hN, Nat.find hL, Nat.find_spec hL, fun n' l' h' => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.find_min' hN ⟨l', h'⟩) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, Nat.find_min' hL (h1 ▸ h')⟩

/-- A host that sends something at a step handles the event of the step. -/
theorem handlesAt_of_sendsAt {σ : CodedSolution H R Msg} {w : World H R} {la : ℕ+} {n : ℕ} {h : H}
    (hs : sendsAt σ w la n h ≠ []) : ∃ obs, HandlesAt σ w la n h obs := by
  obtain ⟨h', obs, st', hv, -, -, -, -, hv', -⟩ := coded_step σ w la n
  have hviews : (σ.states w la (n + 1)).views = Function.update (σ.states w la n).views h'
      ((σ.states w la n).views h' ++ [⟨(w.clock h').read (σ.eventTime w la n), obs⟩]) := by
    rw [hv', handle_views_eq, hv]
  by_cases hh : h = h'
  · subst hh
    refine ⟨obs, ?_⟩
    unfold HandlesAt
    rw [hviews, Function.update_self]
  · refine absurd ?_ hs
    simp only [sendsAt, hviews, Function.update_of_ne hh, ↓reduceIte]

/-- **A message that the run sends and the network delivers arrives** (`message_arrives`), in a run
that passes every true time. -/
theorem message_arrives (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (hpass : ∀ T : Time, ∃ n, T < σ.eventTime w la n) {n l : ℕ} {h : H}
    {s : H × Msg × CodedSend} (hs : (sendsAt σ w la n h)[l]? = some s) {a : Time}
    (ha : w.network.deliver h s.1 (σ.eventTime w la n) (numberAt σ w la h s.1 n l) = some a) :
    ∃ n' q msg, n + 1 ≤ n' ∧ earliest ((σ.states w la n').toState.key w)
          (σ.states w la n').toState.due = some (.arrival q)
        ∧ (σ.states w la n').inFlight[q]? = some msg ∧ σ.eventTime w la n' = a
        ∧ msg.origin = h ∧ msg.destination = s.1
        ∧ msg.contents = (s.2.1, s.2.2.authorize ((σ.states w la (n + 1)).held h)) := by
  obtain ⟨msg, hmem, harr, horig, hdest, hcont⟩ := inFlight_of_sendsAt σ w la hs ha
  obtain ⟨n', q, hn', he, hq, ht⟩ := inFlight_handled σ w la hpass hmem
  exact ⟨n', q, msg, hn', he, hq, ht.trans harr, horig, hdest, hcont⟩

/-- A symbol that arrives is recorded. -/
theorem mem_symbols_of_arrival (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) {n q : ℕ}
    {msg : InFlight H (Msg × CodedSend)}
    (he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
      = some (.arrival q)) (hq : (σ.states w la n).inFlight[q]? = some msg) {grp : FecGroup}
    {idx : ℕ} (hc : msg.contents.2 = .fec grp idx) :
    idx ∈ (σ.states w la (n + 1)).symbols msg.destination grp := by
  classical
  rw [(arrival_step σ w la he hq).2.2]
  have hcs : msg.contents = (msg.contents.1, .fec grp idx) := by
    rw [← hc]
  unfold CodedState.symbolsAfter
  rw [hcs]
  simp only [Function.update_self, Finset.mem_insert, true_or]

/-- **Enough symbols that arrive give back the block** (`block_held_of_arrivals`): when at least `k`
distinct symbols of the group of block `b` arrive at host `j`, then `j` holds the block after one of
these arrivals. -/
theorem block_held_of_arrivals (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (k : ℕ+)
    (bs b : ℕ) {j : H} {S : Finset ℕ} (hS : (k : ℕ) ≤ S.card) {n q : ℕ → ℕ}
    {msg : ℕ → InFlight H (Msg × CodedSend)}
    (he : ∀ idx ∈ S, earliest ((σ.states w la (n idx)).toState.key w)
      (σ.states w la (n idx)).toState.due = some (.arrival (q idx)))
    (hq : ∀ idx ∈ S, (σ.states w la (n idx)).inFlight[q idx]? = some (msg idx))
    (hdest : ∀ idx ∈ S, (msg idx).destination = j)
    (hcont : ∀ idx ∈ S, (msg idx).contents.2 = .fec (fecGroup k bs (b / k)) idx) :
    ∃ idx ∈ S, Finset.Ico (b * bs) ((b + 1) * bs) ⊆ (σ.states w la (n idx + 1)).held j := by
  have hne : S.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le k.pos hS)
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image n hne
  refine ⟨i, hi, ?_⟩
  have hsub : S ⊆ insert i ((σ.states w la (n i)).symbols (msg i).destination
      (fecGroup k bs (b / k))) := by
    intro idx hidx
    rcases Nat.lt_or_eq_of_le (hmax idx hidx) with h1 | h1
    · refine Finset.mem_insert_of_mem (symbols_mono σ w la _ _ h1 ?_)
      rw [hdest i hi, ← hdest idx hidx]
      exact mem_symbols_of_arrival σ w la (he idx hidx) (hq idx hidx) (hcont idx hidx)
    · have h2 := he idx hidx
      have h3 := hq idx hidx
      rw [h1, he i hi] at h2
      rw [h1, ← Due.arrival.inj (Option.some.inj h2), hq i hi] at h3
      have h4 := hcont idx hidx
      rw [← Option.some.inj h3, hcont i hi] at h4
      rw [(CodedSend.fec.inj h4).2]
      exact Finset.mem_insert_self _ _
  have h := codedState_blockFrames_subset_held_of_arrival σ w la k bs b (n i) (q i) (msg i) i
    (he i hi) (hq i hi) (hcont i hi) (Or.inr (hS.trans (Finset.card_le_card hsub)))
    (N := n i + 1) le_rfl
  rwa [hdest i hi] at h

variable {m : Told H R} {f : Member m} {σ : CodedSolution H R Msg} {w : World H R} {la : ℕ+}
  {d : Draw H R}

/-- What a host sends at a step, read from the draw, is what it sends in the run. -/
theorem emitted_eq_sendsAt (hst : ∀ n, σ.states w la n = codedStatesM σ m f la n d) (n : ℕ)
    (h : H) : emitted σ m f la n h d = sendsAt σ w la n h := by
  simp only [emitted, sendsAt, hst]

/-- The number of a message on its link, read from the draw, is its number in the run. -/
theorem sentBefore_eq_numberAt (hst : ∀ n, σ.states w la n = codedStatesM σ m f la n d)
    (n l : ℕ) (h dest : H) :
    sentBefore σ m f la (toLex (n, l)) d (h, dest) = numberAt σ w la h dest n l := by
  simp only [sentBefore, numberAt, ofLex_toLex, emitted_eq_sendsAt hst, hst]

/-- Whether a message satisfies the conditions of a rule, read from the draw, for the readings of
the clock of its host at the ends of a window. -/
theorem SendRule.mem_hit_iff (hst : ∀ n, σ.states w la n = codedStatesM σ m f la n d)
    {x : SendRule H R Msg} {t₀ t₁ : Time} (h₀ : x.start d = (w.clock x.host).read t₀)
    (h₁ : x.stop d = (w.clock x.host).read t₁) (n l : ℕ) :
    d ∈ x.hit σ m f la (toLex (n, l)) ↔ SentIn σ w la x.host x.dest x.content t₀ t₁ n l := by
  simp only [SendRule.hit, Set.mem_ofPred_eq, ofLex_toLex, emitted_eq_sendsAt hst, SentIn]
  have hsome : (∃ s, (s.1 = x.dest ∧ s.2 ∈ x.content) ∧ (sendsAt σ w la n x.host)[l]? = some s)
      ↔ ∃ s, (sendsAt σ w la n x.host)[l]? = some s ∧ s.1 = x.dest ∧ s.2 ∈ x.content :=
    exists_congr fun s => and_comm
  rw [hsome]
  refine and_congr_right fun ⟨s, hs, _⟩ => ?_
  obtain ⟨obs, hat⟩ := handlesAt_of_sendsAt (σ := σ) (w := w) (la := la) (n := n) (h := x.host)
    fun hnil => by simp [hnil] at hs
  have hlast : lastReading σ m f la n x.host d = (w.clock x.host).read (σ.eventTime w la n) := by
    unfold lastReading
    rw [← hst, hat]
    simp
  rw [hlast, h₀, h₁, (w.clock x.host).strictMono.le_iff_le, (w.clock x.host).strictMono.lt_iff_lt]

/-- The message that a run chooses by a rule, read from the draw, is the first message of its kind
that the run sends in the window. -/
theorem SendRule.mem_isAt_iff [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace Msg] (hσ : CodedMeasurableSolution σ)
    (hst : ∀ n, σ.states w la n = codedStatesM σ m f la n d)
    {x : SendRule H R Msg} (hx : x.Decided) {t₀ t₁ : Time}
    (h₀ : x.start d = (w.clock x.host).read t₀) (h₁ : x.stop d = (w.clock x.host).read t₁)
    (n l : ℕ) :
    d ∈ (x.message hσ m f la hx).isAt (toLex (n, l))
      ↔ FirstSent σ w la x.host x.dest x.content t₀ t₁ n l := by
  have hhit := x.mem_hit_iff hst h₀ h₁
  simp only [SendRule.message, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, FirstSent,
    hhit]
  refine and_congr_right fun _ => ⟨fun h n' l' hs => ?_, fun h t' hs => ?_⟩
  · by_contra hnot
    have hlt : toLex (n', l') < toLex (n, l) := not_le.1 fun hle =>
      hnot (by simpa only [Prod.Lex.le_iff, ofLex_toLex] using hle)
    exact h ⟨toLex (n', l'), hlt⟩ ((hhit n' l').2 hs)
  · obtain ⟨t', ht'⟩ := t'
    have h1 := h (ofLex t').1 (ofLex t').2 ((hhit _ _).1 hs)
    refine absurd ht' (not_lt.2 ?_)
    rw [Prod.Lex.le_iff]
    simpa only [ofLex_toLex] using h1

end FirstSent

end Unisono.Solutions.Adaptive

end
