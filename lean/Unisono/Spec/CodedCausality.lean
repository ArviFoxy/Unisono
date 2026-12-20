/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.CodedTransport
public import Unisono.Spec.ShiftedPlayback

@[expose] public noncomputable section

namespace Unisono.Spec.Streaming

open MeasureTheory Filter Topology CodedTransport
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-- Single-event step reconstructing a host's coded view, received FEC symbols,
and coded held-frame set from an event of the uncoded simulation run. -/
def reconstructCodedStep {Msg : Type}
    (acc : List (Event H R (Msg × CodedSend)) × (FecGroup → Finset ℕ) × Finset ℕ)
    (e : Event H R (Msg × CodedSend)) :
    List (Event H R (Msg × CodedSend)) × (FecGroup → Finset ℕ) × Finset ℕ := by
  classical
  exact match e.observation with
    | .handed _ _ => (acc.1 ++ [e], acc.2.1, acc.2.2 ∪ e.observation.frames)
    | .asked _ _ _ => (acc.1 ++ [e], acc.2.1, acc.2.2)
    | .received origin contents _ stamp =>
        match contents.2 with
        | .raw F =>
            let e' : Event H R (Msg × CodedSend) :=
              ⟨e.reading, .received origin contents F stamp⟩
            (acc.1 ++ [e'], acc.2.1, acc.2.2 ∪ F)
        | .fec g i =>
            let syms' := Function.update acc.2.1 g (insert i (acc.2.1 g))
            let br := g.recovered (insert i (acc.2.1 g))
            let e' : Event H R (Msg × CodedSend) :=
              ⟨e.reading, .received origin contents br stamp⟩
            (acc.1 ++ [e'], syms', acc.2.2 ∪ br)
    | .timer => (acc.1 ++ [e], acc.2.1, acc.2.2)

/-- Reconstruct a host's coded view, received FEC symbols, and coded held set
from its event history in the uncoded simulation run. -/
def reconstructCodedView {Msg : Type} (v : List (Event H R (Msg × CodedSend))) :
    List (Event H R (Msg × CodedSend)) × (FecGroup → Finset ℕ) × Finset ℕ :=
  v.foldl reconstructCodedStep ([], fun _ => ∅, ∅)

private theorem reconstructCodedView_append_singleton {Msg : Type}
    (v : List (Event H R (Msg × CodedSend))) (e : Event H R (Msg × CodedSend)) :
    reconstructCodedView (v ++ [e]) = reconstructCodedStep (reconstructCodedView v) e := by
  simp [reconstructCodedView, List.foldl_append]

private theorem needs_authorize_subset (held : Finset ℕ) (s : CodedSend) :
    (s.authorize held).needs ⊆ s.needs := by
  cases s with
  | raw F => exact Finset.filter_subset _ _
  | fec g i =>
    by_cases h : g.needs i ⊆ held <;> simp [CodedSend.authorize, CodedSend.needs, h]

private theorem playable_playable_of_subset (lookahead : ℕ+) {held uheld : Finset ℕ}
    (hsub : held ⊆ uheld) (opt : Option ℝ) :
    playable lookahead uheld (playable lookahead held opt) = playable lookahead held opt := by
  cases opt with
  | none => rfl
  | some x =>
    unfold playable
    dsimp only
    split_ifs with h1
    · dsimp only
      exact ite_eq_left ⟨h1.1, fun n hn => hsub (h1.2 n hn)⟩
    · rfl

/-- **Exact uncoded simulator of a coded solution.** Given a coded solution `τ`
and `lookahead`, `τ.toUncoded lookahead` reconstructs `τ`'s exact coded view,
received FEC symbols, and coded held set from its own view, pre-authorizes each
send against the coded held set and carries `s'.needs` raw, and pre-filters
each play choice through `playable lookahead codedHeld`. It produces the exact
same event schedule, playback decisions, and cost as `τ` in every world. -/
def _root_.Unisono.Spec.CodedTransport.CodedSolution.toUncoded {Msg : Type}
    (τ : CodedSolution H R Msg) (lookahead : ℕ+) : Solution H R (Msg × CodedSend) :=
  fun h v =>
    let r := reconstructCodedView v
    let act := τ h r.1
    { sends := act.sends.map fun x =>
        let s' := x.2.2.authorize r.2.2
        (x.1, (x.2.1, s'), s'.needs)
      timers := act.timers
      plays := fun k => playable lookahead r.2.2 (act.plays k) }

private def simMapInFlight {Msg : Type}
    (m : InFlight H (Msg × CodedSend)) : InFlight H (Msg × CodedSend) :=
  ⟨m.arrival, m.reached, m.origin, m.destination, m.contents, m.contents.2.needs⟩

private structure SimState {Msg : Type}
    (cst : CodedState H R Msg) (ust : State H R (Msg × CodedSend)) : Prop where
  views : ∀ h, reconstructCodedView (ust.views h) = (cst.views h, cst.symbols h, cst.held h)
  held_sub : ∀ h, cst.held h ⊆ ust.held h
  syms_sub : ∀ h g, ∀ i ∈ cst.symbols h g, g.needs i ⊆ ust.held h
  handedNext : ust.handedNext = cst.handedNext
  askedNext : ust.askedNext = cst.askedNext
  timers : ust.timers = cst.timers
  sentCount : ust.sentCount = cst.sentCount
  plays : ust.plays = cst.plays
  inFlight : ust.inFlight = cst.inFlight.map simMapInFlight

private theorem simState_due {Msg : Type} {cst : CodedState H R Msg}
    {ust : State H R (Msg × CodedSend)} (hsim : SimState cst ust) :
    ust.due = cst.toState.due := by
  simp [State.due, hsim.handedNext, hsim.askedNext, hsim.inFlight, hsim.timers]

private theorem simState_key [DecidableEq H] {Msg : Type} (w : World H R)
    {cst : CodedState H R Msg} {ust : State H R (Msg × CodedSend)}
    (hsim : SimState cst ust) :
    ust.key w = cst.toState.key w := by
  funext e
  cases e <;>
    simp [State.key, hsim.inFlight, hsim.timers, simMapInFlight, Option.map_map, Function.comp_def]

private theorem simState_send [DecidableEq H] {Msg : Type} (w : World H R)
    (h : H) (t : Time) (j : H) (msg : Msg) (s : CodedSend) (uheld : Finset ℕ)
    (hs : s.needs ⊆ uheld) {cst : CodedState H R Msg} {ust : State H R (Msg × CodedSend)}
    (hsim : SimState cst ust) :
    SimState (cst.send w h t j msg s)
      (ust.send w h t j (msg, s) (s.needs.filter (· ∈ uheld))) := by
  have hfilt : s.needs.filter (· ∈ uheld) = s.needs :=
    Finset.filter_true_of_mem fun n hn => hs hn
  refine
    { views := hsim.views
      held_sub := hsim.held_sub
      syms_sub := hsim.syms_sub
      handedNext := hsim.handedNext
      askedNext := hsim.askedNext
      timers := hsim.timers
      sentCount := by simp [CodedState.send, State.send, hsim.sentCount]
      plays := hsim.plays
      inFlight := ?_ }
  simp only [CodedState.send, State.send, hsim.sentCount, hsim.inFlight, hfilt]
  cases w.network.deliver h j t (cst.sentCount h j) with
  | none => rfl
  | some a => simp [simMapInFlight]

private theorem simState_sendAll [DecidableEq H] {Msg : Type} (w : World H R)
    (h : H) (t : Time) (cheld uheld : Finset ℕ) (hsub : cheld ⊆ uheld) :
    ∀ (sends : List (H × Msg × CodedSend)) (cst : CodedState H R Msg)
      (ust : State H R (Msg × CodedSend)),
      SimState cst ust →
      SimState (cst.sendAll w h t cheld sends)
        (ust.sendAll w h t uheld (sends.map fun x =>
          let s' := x.2.2.authorize cheld; (x.1, (x.2.1, s'), s'.needs)))
  | [], _, _, hsim => hsim
  | x :: l, cst, ust, hsim => by
    have hs' : (x.2.2.authorize cheld).needs ⊆ uheld :=
      (CodedSend.needs_authorize cheld x.2.2).trans hsub
    exact simState_sendAll w h t cheld uheld hsub l _ _
      (simState_send w h t x.1 x.2.1 (x.2.2.authorize cheld) uheld hs' hsim)

private theorem simState_handle [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) {cst : CodedState H R Msg}
    {ust : State H R (Msg × CodedSend)} (hsim : SimState cst ust)
    (h : H) (t : Time) (cobs uobs : Observation H R (Msg × CodedSend))
    (hstep : reconstructCodedStep (cst.views h, cst.symbols h, cst.held h)
        ⟨(w.clock h).read t, uobs⟩
      = (cst.views h ++ [⟨(w.clock h).read t, cobs⟩],
          cst.symbolsAfter h cobs, cst.held h ∪ cobs.frames))
    (hsub : cst.held h ∪ cobs.frames ⊆ ust.held h ∪ uobs.frames)
    (hsyms : ∀ g, ∀ i ∈ cst.symbolsAfter h cobs g, g.needs i ⊆ ust.held h ∪ uobs.frames)
    (hasked : (∃ r out rep, cobs = .asked r out rep ∧ uobs = .asked r out rep) ∨
      ((∀ r out rep, cobs ≠ .asked r out rep) ∧ (∀ r out rep, uobs ≠ .asked r out rep))) :
    SimState (cst.handle τ w lookahead h t cobs)
      (ust.handle (τ.toUncoded lookahead) w lookahead h t uobs) := by
  have hrec : reconstructCodedView (ust.views h ++ [⟨(w.clock h).read t, uobs⟩])
      = (cst.views h ++ [⟨(w.clock h).read t, cobs⟩],
          cst.symbolsAfter h cobs, cst.held h ∪ cobs.frames) := by
    rw [reconstructCodedView_append_singleton, hsim.views h, hstep]
  have hobs : SimState (cst.observe w h t cobs)
      ({ ust with
         views := Function.update ust.views h (ust.views h ++ [⟨(w.clock h).read t, uobs⟩])
         held := Function.update ust.held h (ust.held h ∪ uobs.frames) } :
        State H R (Msg × CodedSend)) := by
    refine
      { views := fun h' => ?_
        held_sub := fun h' => ?_
        syms_sub := fun h' g i hi => ?_
        handedNext := hsim.handedNext
        askedNext := hsim.askedNext
        timers := hsim.timers
        sentCount := hsim.sentCount
        plays := hsim.plays
        inFlight := hsim.inFlight }
    · by_cases hh : h' = h
      · subst hh; simp [CodedState.observe, hrec]
      · simp [CodedState.observe, hh, hsim.views h']
    · by_cases hh : h' = h
      · subst hh; simp [CodedState.observe, hsub]
      · simp [CodedState.observe, hh, hsim.held_sub h']
    · by_cases hh : h' = h
      · subst hh
        simp only [CodedState.observe, Function.update_self] at hi ⊢
        exact hsyms g i hi
      · simp only [CodedState.observe, Function.update_of_ne hh] at hi ⊢
        exact hsim.syms_sub h' g i hi
  have hsend := simState_sendAll w h t (cst.held h ∪ cobs.frames) (ust.held h ∪ uobs.frames)
    hsub (τ h (cst.views h ++ [⟨(w.clock h).read t, cobs⟩])).sends _ _ hobs
  have hact_sends : ((τ.toUncoded lookahead) h
        (ust.views h ++ [⟨(w.clock h).read t, uobs⟩])).sends
      = (τ h (cst.views h ++ [⟨(w.clock h).read t, cobs⟩])).sends.map fun x =>
          let s' := x.2.2.authorize (cst.held h ∪ cobs.frames)
          (x.1, (x.2.1, s'), s'.needs) := by
    simp [CodedSolution.toUncoded, hrec]
  have hact_timers : ((τ.toUncoded lookahead) h
        (ust.views h ++ [⟨(w.clock h).read t, uobs⟩])).timers
      = (τ h (cst.views h ++ [⟨(w.clock h).read t, cobs⟩])).timers := by
    simp [CodedSolution.toUncoded, hrec]
  have hact_plays : ∀ k, ((τ.toUncoded lookahead) h
        (ust.views h ++ [⟨(w.clock h).read t, uobs⟩])).plays k
      = playable lookahead (cst.held h ∪ cobs.frames)
          ((τ h (cst.views h ++ [⟨(w.clock h).read t, cobs⟩])).plays k) := fun k => by
    simp [CodedSolution.toUncoded, hrec]
  refine
    { views := fun h' => by
        simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.views h'
      held_sub := fun h' => by
        simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.held_sub h'
      syms_sub := fun h' g i hi => by
        simp only [CodedState.handle, State.handle, hact_sends] at hi ⊢
        exact hsend.syms_sub h' g i hi
      handedNext := by
        simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.handedNext
      askedNext := by simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.askedNext
      timers := by
        simp only [CodedState.handle, State.handle, hact_sends, hact_timers, hsend.timers]
      sentCount := by simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.sentCount
      plays := ?_
      inFlight := by simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.inFlight }
  simp only [CodedState.handle, State.handle, hact_sends]
  rcases hasked with ⟨r, out, rep, rfl, rfl⟩ | ⟨hc, hu⟩
  · funext r' k
    simp only [hsend.plays, hact_plays]
    split_ifs
    · exact playable_playable_of_subset lookahead hsub _
    · rfl
    · rfl
  · cases cobs <;> cases uobs
    all_goals try exact absurd rfl (hc _ _ _)
    all_goals try exact absurd rfl (hu _ _ _)
    all_goals exact hsend.plays

private theorem simState_step [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) {cst : CodedState H R Msg}
    {ust : State H R (Msg × CodedSend)} (hsim : SimState cst ust) :
    SimState (cst.step τ w lookahead) (ust.step (τ.toUncoded lookahead) w lookahead) := by
  unfold CodedState.step State.step
  rw [simState_key w hsim, simState_due hsim]
  rcases earliest (cst.toState.key w) cst.toState.due with _ | (b | ⟨r, b⟩ | p | p)
  · exact hsim
  · have hh := simState_handle τ w lookahead hsim w.sender (w.source.handed b)
      (.handed ((w.source.brings b).map fun n => (n, w.target n)) (w.source.reported b))
      (.handed ((w.source.brings b).map fun n => (n, w.target n)) (w.source.reported b))
      (by simp [reconstructCodedStep, CodedState.symbolsAfter])
      (Finset.union_subset_union_left (hsim.held_sub w.sender))
      (fun g i hi => (hsim.syms_sub w.sender g i hi).trans Finset.subset_union_left)
      (Or.inr ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
    exact
      { views := hh.views
        held_sub := hh.held_sub
        syms_sub := hh.syms_sub
        handedNext := rfl
        askedNext := hh.askedNext
        timers := hh.timers
        sentCount := hh.sentCount
        plays := hh.plays
        inFlight := hh.inFlight }
  · have hh := simState_handle τ w lookahead hsim (w.host r) ((w.speaker r).asked b)
      (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))
      (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))
      (by simp [reconstructCodedStep, CodedState.symbolsAfter, Observation.frames])
      (by simpa [Observation.frames] using hsim.held_sub (w.host r))
      (fun g i hi => by
        simpa [CodedState.symbolsAfter, Observation.frames] using hsim.syms_sub (w.host r) g i hi)
      (Or.inl ⟨r, (w.speaker r).block b, (w.speaker r).reported b, rfl, rfl⟩)
    exact
      { views := hh.views
        held_sub := hh.held_sub
        syms_sub := hh.syms_sub
        handedNext := hh.handedNext
        askedNext := by simp [hsim.askedNext]
        timers := hh.timers
        sentCount := hh.sentCount
        plays := hh.plays
        inFlight := hh.inFlight }
  · dsimp only
    have hget : ust.inFlight[p]? = cst.inFlight[p]?.map simMapInFlight := by
      simp [hsim.inFlight]
    rw [hget]
    rcases hm : cst.inFlight[p]? with _ | m
    · exact hsim
    · dsimp only
      have herase : SimState ({ cst with inFlight := cst.inFlight.eraseIdx p } :
            CodedState H R Msg)
          ({ ust with inFlight := ust.inFlight.eraseIdx p } :
            State H R (Msg × CodedSend)) :=
        { views := hsim.views
          held_sub := hsim.held_sub
          syms_sub := hsim.syms_sub
          handedNext := hsim.handedNext
          askedNext := hsim.askedNext
          timers := hsim.timers
          sentCount := hsim.sentCount
          plays := hsim.plays
          inFlight := by simp [hsim.inFlight, List.eraseIdx_map] }
      obtain ⟨arr, rch, orig, dst, ⟨msg, sd⟩, rawF⟩ := m
      cases sd with
      | raw F =>
        exact simState_handle τ w lookahead herase dst arr
          (.received orig (msg, .raw F) F ((w.clock dst).read rch))
          (.received orig (msg, .raw F) F ((w.clock dst).read rch))
          (by simp [reconstructCodedStep, CodedState.symbolsAfter, Observation.frames])
          (Finset.union_subset_union_left (hsim.held_sub dst))
          (fun g i hi => by
            simp only [CodedState.symbolsAfter] at hi
            exact (hsim.syms_sub dst g i hi).trans Finset.subset_union_left)
          (Or.inr ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
      | fec g i =>
        classical
        refine simState_handle τ w lookahead herase dst arr
          (.received orig (msg, .fec g i) (g.recovered (insert i (cst.symbols dst g)))
            ((w.clock dst).read rch))
          (.received orig (msg, .fec g i) (g.needs i) ((w.clock dst).read rch))
          ?_ ?_ ?_ (Or.inr ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
        · simp only [reconstructCodedStep, CodedState.symbolsAfter, Observation.frames]
        · intro n hn
          simp only [Observation.frames, Finset.mem_union] at hn ⊢
          rcases hn with hn | hn
          · exact Or.inl (hsim.held_sub dst hn)
          · obtain ⟨i', hi', hni'⟩ := FecGroup.exists_needs_of_mem_recovered hn
            rcases Finset.mem_insert.mp hi' with rfl | hi'
            · exact Or.inr hni'
            · exact Or.inl (hsim.syms_sub dst g i' hi' hni')
        · intro g' i' hi'
          simp only [CodedState.symbolsAfter, Observation.frames, Function.update_apply] at hi' ⊢
          split_ifs at hi' with hg
          · subst hg
            rcases Finset.mem_insert.mp hi' with rfl | hi'
            · exact Finset.subset_union_right
            · exact (hsim.syms_sub dst g' i' hi').trans Finset.subset_union_left
          · exact (hsim.syms_sub dst g' i' hi').trans Finset.subset_union_left
  · dsimp only
    have hget : ust.timers[p]? = cst.timers[p]? := by rw [hsim.timers]
    rw [hget]
    rcases cst.timers[p]? with _ | u
    · exact hsim
    · dsimp only
      have herase : SimState ({ cst with timers := cst.timers.eraseIdx p } :
            CodedState H R Msg)
          ({ ust with timers := ust.timers.eraseIdx p } :
            State H R (Msg × CodedSend)) :=
        { views := hsim.views
          held_sub := hsim.held_sub
          syms_sub := hsim.syms_sub
          handedNext := hsim.handedNext
          askedNext := hsim.askedNext
          timers := by simp [hsim.timers]
          sentCount := hsim.sentCount
          plays := hsim.plays
          inFlight := hsim.inFlight }
      exact simState_handle τ w lookahead herase u.host u.time .timer .timer
        (by simp [reconstructCodedStep, CodedState.symbolsAfter, Observation.frames])
        (by simpa [Observation.frames] using hsim.held_sub u.host)
        (fun g i hi => by
          simpa [CodedState.symbolsAfter, Observation.frames] using hsim.syms_sub u.host g i hi)
        (Or.inr ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)

private theorem toUncoded_simState [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) :
    ∀ n, SimState (τ.states w lookahead n) ((τ.toUncoded lookahead).states w lookahead n)
  | 0 =>
    { views := fun _ => rfl
      held_sub := fun _ => Finset.Subset.refl _
      syms_sub := fun _ _ _ hi => by simp [CodedSolution.states, CodedState.start] at hi
      handedNext := rfl
      askedNext := rfl
      timers := rfl
      sentCount := rfl
      plays := rfl
      inFlight := rfl }
  | n + 1 => simState_step τ w lookahead (toUncoded_simState τ w lookahead n)

/-- `τ.toUncoded` processes events at the exact same true times as `τ`. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.toUncoded_eventTime_eq
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (n : ℕ) :
    (τ.toUncoded lookahead).eventTime w lookahead n = τ.eventTime w lookahead n := by
  have hsim := toUncoded_simState τ w lookahead n
  simp only [Solution.eventTime, CodedSolution.eventTime, simState_key w hsim, simState_due hsim]
  rfl

/-- At every event the uncoded simulation holds every authorized coded
frame, including frames reconstructed from parity. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.held_subset_toUncoded
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (n : ℕ) (h : H) :
    (τ.states w lookahead n).held h ⊆ ((τ.toUncoded lookahead).states w lookahead n).held h :=
  (toUncoded_simState τ w lookahead n).held_sub h

/-- `τ.toUncoded` produces the exact same playback decisions as `τ`. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.toUncoded_plays_eq
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) :
    (τ.toUncoded lookahead).plays w lookahead = τ.plays w lookahead := by
  funext r k
  have ha : ∀ n, ((τ.toUncoded lookahead).states w lookahead n).askedNext
      = (τ.states w lookahead n).askedNext := fun n =>
    (toUncoded_simState τ w lookahead n).askedNext
  have hp : ∀ n, ((τ.toUncoded lookahead).states w lookahead n).plays
      = (τ.states w lookahead n).plays := fun n => (toUncoded_simState τ w lookahead n).plays
  have hcond : (∃ n, k < (w.speaker r).first
        (((τ.toUncoded lookahead).states w lookahead n).askedNext r))
      ↔ ∃ n, k < (w.speaker r).first ((τ.states w lookahead n).askedNext r) := by
    simp only [ha]
  simp only [Solution.plays, CodedSolution.plays, hp]
  by_cases hex : ∃ n, k < (w.speaker r).first ((τ.states w lookahead n).askedNext r)
  · rw [dite_eq_left (hcond.mpr hex), dite_eq_left hex]
    have hfind : Nat.find (hcond.mpr hex) = Nat.find hex :=
      le_antisymm (Nat.find_mono fun n hn => by rw [ha]; exact hn)
        (Nat.find_mono fun n hn => by rw [← ha]; exact hn)
    rw [hfind]
  · rw [dite_eq_right fun h => hex (hcond.mp h), dite_eq_right hex]

/-- `τ.toUncoded` preserves `CarriesFramesOn` for any link graph `adj`. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.toUncoded_carriesFramesOn
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    {adj : H → H → Prop} (hframes : τ.CarriesFramesOn adj) :
    (τ.toUncoded lookahead).CarriesFramesOn adj := by
  intro h v dst msg F hmem hne
  simp only [CodedSolution.toUncoded, List.mem_map] at hmem
  obtain ⟨⟨dst', msg', s⟩, hsends, heq⟩ := hmem
  rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
  rcases Prod.mk.inj heq2 with ⟨_, hF⟩
  rw [← hF] at hne
  exact hframes h (reconstructCodedView v).1 dst' msg' s hsends
    (hne.mono (needs_authorize_subset _ s))

/-- A coded solution plays the source only at nonnegative positions. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.nonneg_of_plays
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) {r : Fin R} {k : ℕ} {x : ℝ}
    (h : τ.plays w lookahead r k = some x) : 0 ≤ x :=
  (τ.toUncoded lookahead).nonneg_of_plays w lookahead (by rwa [τ.toUncoded_plays_eq])

/-- An output sample that leaves at or before its block request plays nothing. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.plays_eq_none_of_out_le
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) {r : Fin R} {b k : ℕ} (hk : k ∈ (w.speaker r).block b)
    (hle : (w.speaker r).out k ≤ (w.speaker r).asked b) :
    τ.plays w lookahead r k = none := by
  rw [← τ.toUncoded_plays_eq]
  exact (τ.toUncoded lookahead).plays_eq_none_of_out_le w lookahead hk hle

/-- **A stalled coded run decides nothing after its stall time `T`.** -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.plays_eq_none_of_stalled
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) {T : Time} (hT : ∀ n, τ.eventTime w lookahead n ≤ T) (r : Fin R)
    {b₀ : ℕ} (hb₀ : T < (w.speaker r).asked b₀) {k : ℕ} (hk : (w.speaker r).first b₀ ≤ k) :
    τ.plays w lookahead r k = none := by
  rw [← τ.toUncoded_plays_eq]
  exact (τ.toUncoded lookahead).plays_eq_none_of_stalled w lookahead
    (fun n => by rw [τ.toUncoded_eventTime_eq]; exact hT n) r hb₀ hk

/-- **Host clock/network time-shift invariance for every coded solution**
(star, peer-to-peer, or arbitrary multi-hop relaying!). -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.plays_shiftHosts
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (Δ : H → ℝ) (hΔs : Δ w.sender = 0)
    (hnet : ∀ i j s q a, w.network.deliver i j s q = some a →
      s + Δ i < w.network.reach i j s q + Δ j)
    (hprog₁ : ∀ T : Time, ∃ n, T < τ.eventTime w lookahead n)
    (hprog₂ : ∀ T : Time, ∃ n, T < τ.eventTime (w.shiftHosts Δ hnet) lookahead n) :
    τ.plays (w.shiftHosts Δ hnet) lookahead = τ.plays w lookahead := by
  have h1 : ∀ T : Time, ∃ n, T < (τ.toUncoded lookahead).eventTime w lookahead n := by
    simpa only [τ.toUncoded_eventTime_eq] using hprog₁
  have h2 : ∀ T : Time, ∃ n,
      T < (τ.toUncoded lookahead).eventTime (w.shiftHosts Δ hnet) lookahead n := by
    simpa only [τ.toUncoded_eventTime_eq] using hprog₂
  rw [← τ.toUncoded_plays_eq, ← τ.toUncoded_plays_eq]
  exact (τ.toUncoded lookahead).plays_shiftHosts w lookahead Δ hΔs hnet h1 h2

/-- If a coded solution plays `some x` at output sample `k` of speaker `r`, then
`0 ≤ x`, sample `k` belongs to some playback block `b` handled at a step `n`
before `(w.speaker r).out k`, and at step `n` host `w.host r` holds every source
frame within `lookahead` of `x`. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.coded_plays_implies_held
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) {r : Fin R} {k : ℕ} {x : ℝ}
    (hplay : τ.plays w lookahead r k = some x) :
    0 ≤ x ∧ ∃ b n, k ∈ (w.speaker r).block b
      ∧ (w.speaker r).asked b < (w.speaker r).out k
      ∧ τ.eventTime w lookahead n = (w.speaker r).asked b
      ∧ ∀ f : ℕ, |(f : ℝ) - x| < (lookahead : ℕ) →
          f ∈ (τ.states w lookahead n).held (w.host r) := by
  set σ := τ.toUncoded lookahead
  have hplay' : σ.plays w lookahead r k = some x := by
    dsimp only [σ]; rw [τ.toUncoded_plays_eq]; exact hplay
  obtain ⟨b, n, hkb, _, hearly, hact⟩ := exists_asked_of_plays_some σ w lookahead hplay'
  have hlt : (w.speaker r).asked b < (w.speaker r).out k :=
    σ.asked_lt_out_of_plays w lookahead hkb hplay'
  have hev : τ.eventTime w lookahead n = (w.speaker r).asked b := by
    rw [← τ.toUncoded_eventTime_eq]
    change σ.eventTime w lookahead n = _
    unfold Solution.eventTime
    rw [hearly]; rfl
  have hsim := toUncoded_simState τ w lookahead n
  have hrec : (reconstructCodedView ((σ.states w lookahead n).views (w.host r)
        ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).2.2
      = (τ.states w lookahead n).held (w.host r) := by
    rw [reconstructCodedView_append_singleton, hsim.views (w.host r)]
    rfl
  dsimp only [σ, CodedSolution.toUncoded] at hact
  rw [hrec] at hact
  cases hch : (τ (w.host r) (reconstructCodedView
      (((τ.toUncoded lookahead).states w lookahead n).views (w.host r)
        ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).1).plays k with
  | none => simp [playable, hch] at hact
  | some y =>
    simp only [playable, hch] at hact
    split_ifs at hact with hcond
    injection hact with hyx
    subst hyx
    exact ⟨hcond.1, b, n, hkb, hlt, hev, hcond.2⟩

private theorem speaker_block_unique (d : PlaybackDevice) {k b₁ b₂ : ℕ}
    (h1 : k ∈ d.block b₁) (h2 : k ∈ d.block b₂) : b₁ = b₂ := by
  unfold PlaybackDevice.block at h1 h2
  rw [List.mem_range'_1] at h1 h2
  have hlt1 : d.first b₁ < d.first (b₁ + 1) := d.first_strictMono (Nat.lt_succ_self b₁)
  have hlt2 : d.first b₂ < d.first (b₂ + 1) := d.first_strictMono (Nat.lt_succ_self b₂)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : d.first (b₁ + 1) ≤ d.first b₂ := d.first_strictMono.monotone h
    omega
  · have hle : d.first (b₂ + 1) ≤ d.first b₁ := d.first_strictMono.monotone h
    omega

/-- **Direct sender-link causal arrival for `CodedSolution` with `CarriesFramesOn`:**
if a coded solution carries source frames/symbols only on sender-incident links
and plays `some x` at sample `k` of a remote speaker `r` (`w.host r ≠ w.sender`),
then every frame `n` within `lookahead` of `x` (in capture block `b_cap`)
arrived via a direct delivered message from `w.sender` to `w.host r` sent at or
after `w.source.handed b_cap` and delivered strictly before
`(w.speaker r).asked b_play < (w.speaker r).out k`. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.coded_plays_implies_causal_arrival
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+)
    (hframes : τ.CarriesFramesOn fun h dst => h = w.sender ∨ dst = w.sender)
    {r : Fin R} (hr : w.host r ≠ w.sender) {k : ℕ} {x : ℝ}
    (hplay : τ.plays w lookahead r k = some x) :
    0 ≤ x ∧ ∃ b_play, k ∈ (w.speaker r).block b_play
      ∧ (w.speaker r).asked b_play < (w.speaker r).out k
      ∧ ∀ n b_cap : ℕ, |(n : ℝ) - x| < (lookahead : ℕ) → n ∈ w.source.block b_cap →
          ∃ s q a, w.source.handed b_cap ≤ s
            ∧ w.network.deliver w.sender (w.host r) s q = some a
            ∧ a < (w.speaker r).asked b_play := by
  set σ := τ.toUncoded lookahead
  have hplay' : σ.plays w lookahead r k = some x := by
    dsimp only [σ]; rw [τ.toUncoded_plays_eq]; exact hplay
  have hframes' : σ.CarriesFramesOn fun h dst => h = w.sender ∨ dst = w.sender :=
    τ.toUncoded_carriesFramesOn lookahead hframes
  obtain ⟨hx0, b_play, _, hkb, hlt_out, _, _⟩ := τ.coded_plays_implies_held w lookahead hplay
  refine ⟨hx0, b_play, hkb, hlt_out, fun n b_cap hn hnb => ?_⟩
  by_contra hno
  push Not at hno
  let E : H → Time → Time := fun h T =>
    if h = w.host r ∧ w.source.handed b_cap ≤ T then max T ((w.speaker r).asked b_play) else T
  have hle : ∀ h T, T ≤ E h T := fun h T => by
    dsimp only [E]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hE : ∀ h s q a, w.network.deliver w.sender h s q = some a → ∀ T ≤ s, E h T ≤ a := by
    intro h s q a hdel T hTs
    have hTa : T ≤ a := hTs.trans (w.network.after _ _ _ _ _ hdel).le
    dsimp only [E]
    split_ifs with hc
    · rcases hc with ⟨rfl, hhand⟩
      exact max_le hTa (hno s q a (hhand.trans hTs) hdel)
    · exact hTa
  obtain ⟨_, b', hkb', hlt⟩ := σ.earliest_lt_asked_of_plays w lookahead hE hle hframes' hr hplay'
  have hbeq : b' = b_play := speaker_block_unique (w.speaker r) hkb' hkb
  subst hbeq
  have hlt' := hlt n b_cap hn hnb
  have hge : (w.speaker r).asked b' ≤ E (w.host r) (w.source.handed b_cap) := by
    simp [E]
  linarith

end Unisono.Spec.Streaming
