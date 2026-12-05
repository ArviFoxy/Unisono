/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.World
public import Unisono.Spec.Solution
public import Unisono.Spec.Run
public import Unisono.Spec.Objectives
public import Unisono.Spec.FrameArrival
public import Mathlib.Data.List.InsertIdx
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Coded transport: solutions that send erasure-coded symbols

A solution of `Unisono.Spec.Solution` sends the data of frames as they are. A
transport can also send forward error correction (FEC): from `k` blocks of
frames, a maximum distance separable (MDS) erasure code, such as a Reed–Solomon
code, computes symbols the size of one block, and any `k` distinct symbols give
back all `k` blocks. This file widens the solutions to such codes.

* **The model.** A message carries raw frames or one symbol of a group of blocks
  (`CodedSend`). The code is systematic: symbol `i < k` is block `i`, and every
  other symbol is computed from all `k` blocks (`FecGroup.needs`). A host sends a
  symbol only if it holds the frames that the symbol is computed from, as it
  sends only frames that it holds. A symbol counts the size of the largest block
  of its group against the network's capacity (`CodedSend.cost`). A host that
  has received the distinct symbols `S` of a group holds every frame of the
  group once `S` has `k` elements, and the blocks among `S` before that
  (`FecGroup.recovered`). Symbol `i` of a group is a fixed function of its
  frames, so symbols from different hosts combine. Otherwise the run
  (`CodedSolution.states`) and the objectives (`World.cost`) are those of
  `Solution`.
* **Every solution is a coded solution** with the same run, playback, cost,
  link-graph routing and use of capacity (`Solution.toCoded`,
  `CodedSolution.CarriesFramesOn`, `Solution.toCoded_carriesFramesOn_iff`,
  `toCoded_states`, `toCoded_plays_eq`, `toCoded_cost_eq`,
  `toCoded_withinBudget_iff`).
* **Coding does not beat causality.** A host holds a frame only after a chain of
  messages that the network delivers has led to it from the handover of the
  frame's block (`coded_held_implies_causal_arrival`), so no code brings a frame
  earlier than such a chain can (`coded_earliest_arrival_ge`).
* **What coding gains when nothing is sent twice**
  (`mdsFec_advantage_over_uncoded`). Packets that carry `k` blocks of `s` frames
  are each lost independently with probability `q`, and a frame budget
  `B < 2ks` forbids two copies of every block. Sent as they are, the blocks lose
  at least `(2k - B/s) q` blocks on average; a `(k + p, k)` MDS code with
  `(k + p) s ≤ B` loses blocks only when more than `p` of its packets are lost,
  with probability at most `(k + p choose p + 1) q ^ (p + 1)`. This compares one
  round of sending; it is not a statement about `World.cost`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.CodedTransport

open MeasureTheory
open scoped ENNReal

variable {H : Type} {R : ℕ} {Msg : Type}

/-! ## Groups of blocks under an MDS code -/

/-- A group of `k` blocks of frames that a systematic maximum distance separable
(MDS) erasure code, such as a Reed–Solomon code, protects together. Coded symbol
`i < k` of the group is block `i`; every symbol `i ≥ k` is a parity symbol
computed from all `k` blocks. Any `k` distinct symbols give back all blocks. -/
structure FecGroup where
  /-- Tells apart groups of the same blocks, such as two encodings of them. -/
  groupId : ℕ
  /-- The number of blocks. -/
  k : ℕ+
  /-- The frames of the source in each block. -/
  blockFrames : Fin k → Finset ℕ

namespace FecGroup

/-- The frames of the source in the group: those of its `k` blocks. -/
def frames (g : FecGroup) : Finset ℕ := Finset.univ.biUnion g.blockFrames

/-- The number of frames in the largest block. The code pads every block to
this size, so each coded symbol has the size of this many frames. -/
def maxBlockSize (g : FecGroup) : ℕ := Finset.univ.sup fun i => (g.blockFrames i).card

/-- The frames from which coded symbol `i` is computed: block `i` for `i < k`,
and every frame of the group for a parity symbol. -/
def needs (g : FecGroup) (i : ℕ) : Finset ℕ :=
  if h : i < (g.k : ℕ) then g.blockFrames ⟨i, h⟩ else g.frames

/-- The frames that a host gets back from the distinct symbols `S` of the group:
every frame of the group once it has `k` of them, and before that the blocks
among them. With disjoint blocks this is what an MDS code gives back: fewer
than `k` symbols determine no block whose own symbol is missing. -/
def recovered (g : FecGroup) (S : Finset ℕ) : Finset ℕ :=
  if (g.k : ℕ) ≤ S.card then g.frames else (S.filter (· < (g.k : ℕ))).biUnion g.needs

/-- **Decoding creates no data.** Every frame that a host gets back from some
symbols is among the frames from which one of those symbols is computed. -/
theorem exists_needs_of_mem_recovered {g : FecGroup} {S : Finset ℕ} {n : ℕ}
    (hn : n ∈ g.recovered S) : ∃ i ∈ S, n ∈ g.needs i := by
  unfold recovered at hn
  split_ifs at hn with hk
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hn
    by_cases hjS : (j : ℕ) ∈ S
    · exact ⟨j, hjS, by simpa [needs, j.isLt] using hj⟩
    · -- `S` has `k` elements but misses the source symbol `j`: one is parity.
      obtain ⟨i, hi, hki⟩ : ∃ i ∈ S, (g.k : ℕ) ≤ i := by
        by_contra hall
        simp only [not_exists, not_and, not_le] at hall
        have hsub : S ⊆ (Finset.range g.k).erase j := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hjS (h ▸ hi), Finset.mem_range.mpr (hall i hi)⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr j.isLt), Finset.card_range] at this
        have := g.k.pos
        omega
      exact ⟨i, hi, by simpa [needs, not_lt.mpr hki] using hn⟩
  · obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.mp hn
    exact ⟨i, (Finset.mem_filter.mp hi).1, hni⟩

/-- **Any `k` symbols give back the whole group.** -/
theorem recovered_of_le {g : FecGroup} {S : Finset ℕ} (h : (g.k : ℕ) ≤ S.card) :
    g.recovered S = g.frames := by
  simp [recovered, h]

end FecGroup

/-! ## Coded messages, actions and solutions -/

/-- What a message carries of the source: the data of frames as they are, or
coded symbol number `packetIdx` of the group `g`. -/
inductive CodedSend where
  /-- The data of these frames, as a message of `Solution` carries them. -/
  | raw (frames : Finset ℕ)
  /-- Coded symbol `packetIdx` of the group `g`. -/
  | fec (g : FecGroup) (packetIdx : ℕ)

namespace CodedSend

/-- The frames from which a message is made: those it carries raw, or those
from which its symbol is computed. -/
def needs : CodedSend → Finset ℕ
  | raw F => F
  | fec g i => g.needs i

/-- What a message counts against the network's capacity, in frames: the frames
it carries raw, or the size of the largest block of the group of its symbol. -/
def cost : CodedSend → ℕ
  | raw F => F.card
  | fec g _ => g.maxBlockSize

/-- The frames that a message carries raw. -/
def rawFrames : CodedSend → Finset ℕ
  | raw F => F
  | fec _ _ => ∅

/-- What a host that holds the frames `held` actually sends: the raw frames that
it holds, or the symbol if it holds every frame the symbol is computed from, and
nothing of the source otherwise. -/
def authorize (held : Finset ℕ) : CodedSend → CodedSend
  | raw F => raw (F.filter (· ∈ held))
  | fec g i => if g.needs i ⊆ held then fec g i else raw ∅

/-- A host sends only what it can make from the frames it holds. -/
theorem needs_authorize (held : Finset ℕ) (s : CodedSend) : (s.authorize held).needs ⊆ held := by
  cases s with
  | raw F => exact fun n hn => (Finset.mem_filter.mp hn).2
  | fec g i => by_cases h : g.needs i ⊆ held <;> simp [authorize, needs, h]

end CodedSend

/-- What a host does at an event of a coded solution: as in `Action`, except
that each message carries a `CodedSend` in place of a set of frames. -/
structure CodedAction (H : Type) (Msg : Type) where
  /-- The messages it sends: to which host, with what payload, carrying what of
  the source. -/
  sends : List (H × Msg × CodedSend)
  /-- Readings of its clock at which timers fire. -/
  timers : List ℝ
  /-- When a playback device requests a block: what each of its output samples
  plays, as in `Action.plays`. -/
  plays : ℕ → Option ℝ

/-- A coded solution: what each host does at an event, given its view. A
message that arrives shows its payload with what it carries of the source, and
the frames of the event are those that the host gets with it. -/
def CodedSolution (H : Type) (R : ℕ) (Msg : Type) : Type :=
  H → List (Event H R (Msg × CodedSend)) → CodedAction H Msg

/-- The state of the run of a coded solution: a state of a run whose messages
carry `Msg × CodedSend` (a message in transit has in `frames` the frames it
carries raw), with the distinct symbols of each group that each host received. -/
structure CodedState (H : Type) (R : ℕ) (Msg : Type) extends State H R (Msg × CodedSend) where
  /-- The distinct symbols of each group that each host has received. -/
  symbols : H → FecGroup → Finset ℕ

namespace CodedState

variable [DecidableEq H] (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)
  (st : CodedState H R Msg)

/-- The state before anything happens. -/
def start : CodedState H R Msg := { toState := State.start, symbols := fun _ _ => ∅ }

/-- Host `h` sends, at true time `t`, a message to host `j` with payload
`contents` that carries `s`, as `State.send` does, counting `s.cost` frames. -/
def send (h : H) (t : Time) (j : H) (contents : Msg) (s : CodedSend) : CodedState H R Msg :=
  { st with
    sentCount := Function.update st.sentCount h
      (Function.update (st.sentCount h) j (st.sentCount h j + 1))
    inFlight := match w.network.deliver h j t (st.sentCount h j) with
      | some a => st.inFlight
          ++ [⟨a, w.network.reach h j t (st.sentCount h j), h, j, (contents, s), s.rawFrames⟩]
      | none => st.inFlight
    sent := st.sent ++ [⟨t, h, j, s.cost⟩] }

/-- Host `h` sends, at true time `t`, the messages `sends`, each with only what
it can make from the frames `held`. -/
def sendAll (h : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) :
    CodedState H R Msg :=
  sends.foldl (fun s m => s.send w h t m.1 m.2.1 (m.2.2.authorize held)) st

/-- The symbols of each group that host `h` has after it observes `obs`. -/
def symbolsAfter (h : H) (obs : Observation H R (Msg × CodedSend)) : FecGroup → Finset ℕ := by
  classical
  exact match obs with
    | .received _ (_, .fec g i) _ _ => Function.update (st.symbols h) g (insert i (st.symbols h g))
    | _ => st.symbols h

/-- Host `h` observes `obs` at true time `t`: it adds the event to its view,
holds the frames that the event brings, and records a symbol that arrives. -/
def observe (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) :
    CodedState H R Msg :=
  { st with
    views := Function.update st.views h (st.views h ++ [⟨(w.clock h).read t, obs⟩])
    held := Function.update st.held h (st.held h ∪ obs.frames)
    symbols := Function.update st.symbols h (st.symbolsAfter h obs) }

/-- Host `h` handles an event at true time `t` at which it observes `obs`, as in
`State.handle`: it also records a symbol that arrives. -/
def handle (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) : CodedState H R Msg :=
  let act := σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])
  let held := st.held h ∪ obs.frames
  let afterSends := (st.observe w h t obs).sendAll w h t held act.sends
  { afterSends with
    timers := afterSends.timers ++ act.timers.filterMap fun c =>
      if (w.clock h).read t < c then ((w.clock h).timeAt c).map fun u => ⟨u, h⟩ else none
    plays := match obs with
      | .asked r outputs _ => fun r' k =>
          if r' = r ∧ k ∈ outputs then
            if t < (w.speaker r).out k then playable lookahead held (act.plays k) else none
          else afterSends.plays r' k
      | _ => afterSends.plays }

/-- The frames that the arrival of the message `m` gives its destination: those
it carries raw, or those that the destination gets back with its symbol. -/
def brought (m : InFlight H (Msg × CodedSend)) : Finset ℕ :=
  match m.contents.2 with
  | .raw F => F
  | .fec g i => g.recovered (insert i (st.symbols m.destination g))

/-- The next event is processed, as in `State.step`. -/
def step : CodedState H R Msg :=
  match earliest (st.toState.key w) st.toState.due with
  | some (.handed b) =>
      { st.handle σ w lookahead w.sender (w.source.handed b)
          (.handed ((w.source.brings b).map fun n => (n, w.target n)) (w.source.reported b)) with
        handedNext := b + 1 }
  | some (.asked r b) =>
      { st.handle σ w lookahead (w.host r) ((w.speaker r).asked b)
          (.asked r ((w.speaker r).block b) ((w.speaker r).reported b)) with
        askedNext := Function.update st.askedNext r (b + 1) }
  | some (.arrival p) =>
      match st.inFlight[p]? with
      | some m => ({ st with inFlight := st.inFlight.eraseIdx p }).handle σ w lookahead
          m.destination m.arrival
          (.received m.origin m.contents (st.brought m) ((w.clock m.destination).read m.reached))
      | none => st
  | some (.timer p) =>
      match st.timers[p]? with
      | some u => ({ st with timers := st.timers.eraseIdx p }).handle σ w lookahead u.host
          u.time .timer
      | none => st
  | none => st

end CodedState

section Run

variable [DecidableEq H]

/-- The run of a coded solution in a world: its state after each number of
events. -/
def CodedSolution.states (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+) :
    ℕ → CodedState H R Msg
  | 0 => CodedState.start
  | n + 1 => (σ.states w lookahead n).step σ w lookahead

/-- The true time of the event that the run processes at its step `n`. -/
def CodedSolution.eventTime (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)
    (n : ℕ) : Time :=
  match earliest ((σ.states w lookahead n).toState.key w) (σ.states w lookahead n).toState.due with
  | some e => ((σ.states w lookahead n).toState.key w e).1
  | none => 0

/-- What speaker `r` plays at output sample `k` in the run, as in
`Solution.plays`. -/
def CodedSolution.plays (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)
    (r : Fin R) (k : ℕ) : Option ℝ := by
  classical
  exact if h : ∃ n, k < (w.speaker r).first ((σ.states w lookahead n).askedNext r) then
    (σ.states w lookahead (Nat.find h)).plays r k else none

/-- The run stays within the network's capacity, as in `Solution.WithinBudget`:
a coded symbol counts the size of the largest block of its group. -/
def CodedSolution.WithinBudget (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)
    (messages frames : ℕ) : Prop :=
  ∀ n i j (t : Time),
    let inWindow := (σ.states w lookahead n).sent.filter fun s =>
      s.origin = i ∧ s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1
    inWindow.length ≤ messages ∧ (inWindow.map Sent.frames).sum ≤ frames

/-- The run stays within the speed bound `uMax`, as in `Solution.WithinStep`. -/
def CodedSolution.WithinStep (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)
    (uMax : ℝ) : Prop :=
  ∀ r k x y, σ.plays w lookahead r k = some x → σ.plays w lookahead r (k + 1) = some y →
    x < y → y < x + 2 → |y - x - 1| ≤ uMax

/-- The cost of a coded solution in a world: the cost (`World.cost`) of what its
speakers play in its run there. -/
def CodedSolution.cost (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)
    (c : Weights) : ℝ≥0∞ :=
  w.cost (σ.plays w lookahead) c

/-- The expected cost of a coded solution when the world is `world ω`, with `ω`
drawn from `P`, as in `Solution.expectedCost`. -/
def CodedSolution.expectedCost {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (world : Ω → World H R) (σ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) :
    ℝ≥0∞ :=
  ∫⁻ ω, σ.cost (world ω) lookahead c ∂P

end Run

/-! ## Every solution is a coded solution -/

section Embedding

/-- What a solution of `Solution` observes of an event of a coded run: the same,
with the payload of an arriving message but not what it carries of the source. -/
def forgetObservation : Observation H R (Msg × CodedSend) → Observation H R Msg
  | .handed frames reported => .handed frames reported
  | .asked r outputs reported => .asked r outputs reported
  | .received i contents frames stamp => .received i contents.1 frames stamp
  | .timer => .timer

/-- An event of a coded run, as a solution of `Solution` observes it. -/
def forgetEvent (e : Event H R (Msg × CodedSend)) : Event H R Msg :=
  ⟨e.reading, forgetObservation e.observation⟩

/-- A message in transit of a coded run, as a run of `Solution` has it. -/
def forgetInFlight (m : InFlight H (Msg × CodedSend)) : InFlight H Msg :=
  ⟨m.arrival, m.reached, m.origin, m.destination, m.contents.1, m.frames⟩

/-- The state of a run of `Solution` that a state of a coded run corresponds to:
the same, without what messages carry of the source and without the symbols. -/
def CodedState.forget (st : CodedState H R Msg) : State H R Msg where
  views h := (st.views h).map forgetEvent
  handedNext := st.handedNext
  askedNext := st.askedNext
  inFlight := st.inFlight.map forgetInFlight
  timers := st.timers
  sentCount := st.sentCount
  held := st.held
  plays := st.plays
  sent := st.sent

/-- Every message in transit carries raw the frames in its `frames`. -/
def CodedState.AllRaw (st : CodedState H R Msg) : Prop :=
  ∀ m ∈ st.inFlight, m.contents.2 = .raw m.frames

/-- The coded solution that does what `σ` does: it sends every message raw. -/
def _root_.Unisono.Spec.Solution.toCoded (σ : Solution H R Msg) : CodedSolution H R Msg :=
  fun h view =>
    let act := σ h (view.map forgetEvent)
    { sends := act.sends.map fun s => (s.1, s.2.1, .raw s.2.2)
      timers := act.timers
      plays := act.plays }

/-- **A coded solution carries source data only on links of `adj`**: every
message sent from `h` to `dst` whose `CodedSend` needs at least one source
frame (`s.needs.Nonempty`) satisfies `adj h dst`. Messages with `s.needs = ∅`
(pure control/timing messages) may go between arbitrary host pairs. -/
def CodedSolution.CarriesFramesOn (τ : CodedSolution H R Msg) (adj : H → H → Prop) : Prop :=
  ∀ h view dst msg s, (dst, msg, s) ∈ (τ h view).sends → s.needs.Nonempty → adj h dst

private def liftRawObservation :
    Observation H R Msg → Observation H R (Msg × CodedSend)
  | .handed frames rep => .handed frames rep
  | .asked r outputs rep => .asked r outputs rep
  | .received i contents frames stamp => .received i (contents, .raw frames) frames stamp
  | .timer => .timer

private def liftRawEvent (e : Event H R Msg) : Event H R (Msg × CodedSend) :=
  ⟨e.reading, liftRawObservation e.observation⟩

private theorem forgetEvent_liftRawEvent (e : Event H R Msg) :
    forgetEvent (liftRawEvent e) = e := by
  cases e with
  | mk _ obs => cases obs <;> rfl

/-- `σ.toCoded` carries source frames on `adj` if and only if `σ` does. -/
theorem _root_.Unisono.Spec.Solution.toCoded_carriesFramesOn_iff
    (σ : Solution H R Msg) (adj : H → H → Prop) :
    σ.toCoded.CarriesFramesOn adj ↔ σ.CarriesFramesOn adj := by
  constructor
  · intro h h₀ view dst msg frames hmem hne
    have hmap : (view.map liftRawEvent).map forgetEvent = view := by
      simp [List.map_map, Function.comp_def, forgetEvent_liftRawEvent]
    have hmem' : (dst, msg, CodedSend.raw frames)
        ∈ (σ.toCoded h₀ (view.map liftRawEvent)).sends := by
      simp only [Solution.toCoded, hmap, List.mem_map]
      exact ⟨(dst, msg, frames), hmem, rfl⟩
    exact h h₀ (view.map liftRawEvent) dst msg (.raw frames) hmem' hne
  · intro h h₀ view dst msg s hmem hne
    simp only [Solution.toCoded, List.mem_map] at hmem
    obtain ⟨⟨dst', msg', frames⟩, hmem', heq⟩ := hmem
    rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
    rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
    exact h h₀ (view.map forgetEvent) dst' msg' frames hmem' hne

/-- The pending events of a coded state are those of the state it corresponds
to. -/
theorem forget_due (st : CodedState H R Msg) : st.forget.due = st.toState.due := by
  simp [State.due, CodedState.forget]

variable [DecidableEq H] (w : World H R) (lookahead : ℕ+)

/-- The pending events of a coded state occur when, and in the order in which,
those of the state it corresponds to occur. -/
theorem forget_key (st : CodedState H R Msg) : st.forget.key w = st.toState.key w := by
  funext e
  cases e <;> simp [State.key, CodedState.forget, forgetInFlight, Option.map_map,
    Function.comp_def]

/-- Sending raw frames does what `State.send` does. -/
theorem forget_send (st : CodedState H R Msg) (h : H) (t : Time) (j : H) (c : Msg)
    (F : Finset ℕ) : (st.send w h t j c (.raw F)).forget = st.forget.send w h t j c F := by
  simp only [CodedState.send, State.send, CodedState.forget]
  rcases w.network.deliver h j t (st.sentCount h j) with _ | a <;>
    simp [forgetInFlight, CodedSend.rawFrames, CodedSend.cost]

/-- Sending messages raw does what `State.sendAll` does. -/
theorem forget_sendAll (h : H) (t : Time) (held : Finset ℕ) :
    ∀ (sends : List (H × Msg × Finset ℕ)) (st : CodedState H R Msg),
      (st.sendAll w h t held (sends.map fun s => (s.1, s.2.1, .raw s.2.2))).forget
        = st.forget.sendAll w h t held sends
  | [], _ => rfl
  | s :: l, st => by
    have hc : st.sendAll w h t held ((s :: l).map fun s => (s.1, s.2.1, .raw s.2.2))
        = (st.send w h t s.1 s.2.1 (.raw (s.2.2.filter (· ∈ held)))).sendAll w h t held
          (l.map fun s => (s.1, s.2.1, .raw s.2.2)) := rfl
    have hu : st.forget.sendAll w h t held (s :: l)
        = (st.forget.send w h t s.1 s.2.1 (s.2.2.filter (· ∈ held))).sendAll w h t held l := rfl
    rw [hc, hu, forget_sendAll h t held l, forget_send]

/-- Sending messages raw keeps every message in transit raw. -/
theorem allRaw_sendAll (h : H) (t : Time) (held : Finset ℕ) :
    ∀ (sends : List (H × Msg × Finset ℕ)) (st : CodedState H R Msg), st.AllRaw →
      (st.sendAll w h t held (sends.map fun s => (s.1, s.2.1, .raw s.2.2))).AllRaw
  | [], _, hst => hst
  | s :: l, st, hst => allRaw_sendAll h t held l _ fun m hm => by
    simp only [CodedState.send] at hm
    split at hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hst m hm
      · rw [List.mem_singleton.mp hm]
        rfl
    · exact hst m hm

/-- **One event of the run of `σ.toCoded` is one event of the run of `σ`.** -/
theorem forget_handle (σ : Solution H R Msg) (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ.toCoded w lookahead h t obs).forget
      = st.forget.handle σ w lookahead h t (forgetObservation obs) := by
  have hv : (st.views h ++ [(⟨(w.clock h).read t, obs⟩ : Event H R (Msg × CodedSend))]).map
      forgetEvent = st.forget.views h ++ [⟨(w.clock h).read t, forgetObservation obs⟩] := by
    simp [CodedState.forget, forgetEvent]
  have hf : (forgetObservation obs).frames = obs.frames := by cases obs <;> rfl
  have hbase : (st.observe w h t obs).forget = { st.forget with
      views := Function.update st.forget.views h
        (st.forget.views h ++ [⟨(w.clock h).read t, forgetObservation obs⟩])
      held := Function.update st.forget.held h (st.forget.held h ∪ (forgetObservation obs).frames) }
      := by
    rw [hf, ← hv]
    simp only [CodedState.observe, CodedState.forget, State.mk.injEq, and_true]
    funext h'
    by_cases hh : h' = h
    · subst hh
      simp
    · simp [hh]
  have has := forget_sendAll w h t (st.forget.held h ∪ (forgetObservation obs).frames)
    (σ h (st.forget.views h ++ [⟨(w.clock h).read t, forgetObservation obs⟩])).sends
    (st.observe w h t obs)
  rw [hbase] at has
  dsimp only at has
  simp only [CodedState.handle, State.handle, Unisono.Spec.Solution.toCoded, hv]
  rw [← has]
  cases obs <;> rfl

/-- Handling an event in the run of `σ.toCoded` keeps every message in transit
raw. -/
theorem allRaw_handle (σ : Solution H R Msg) (st : CodedState H R Msg) (hst : st.AllRaw)
    (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ.toCoded w lookahead h t obs).AllRaw := fun m hm =>
  allRaw_sendAll w h t (st.held h ∪ obs.frames)
    (σ h ((st.views h ++ [(⟨(w.clock h).read t, obs⟩ : Event H R (Msg × CodedSend))]).map
      forgetEvent)).sends (st.observe w h t obs) hst m hm

/-- **One step of the run of `σ.toCoded` is one step of the run of `σ`.** -/
theorem forget_step (σ : Solution H R Msg) (st : CodedState H R Msg) (hst : st.AllRaw) :
    (st.step σ.toCoded w lookahead).forget = st.forget.step σ w lookahead
      ∧ (st.step σ.toCoded w lookahead).AllRaw := by
  unfold CodedState.step State.step
  rw [forget_key, forget_due]
  rcases earliest (st.toState.key w) st.toState.due with _ | (b | ⟨r, b⟩ | p | p)
  · exact ⟨rfl, hst⟩
  · exact ⟨congrArg (fun x : State H R Msg => { x with handedNext := b + 1 })
      (forget_handle w lookahead σ st _ _ _), allRaw_handle w lookahead σ st hst _ _ _⟩
  · exact ⟨congrArg (fun x : State H R Msg =>
      { x with askedNext := Function.update st.askedNext r (b + 1) })
      (forget_handle w lookahead σ st _ _ _), allRaw_handle w lookahead σ st hst _ _ _⟩
  · dsimp only
    have hget : st.forget.inFlight[p]? = st.inFlight[p]?.map forgetInFlight := by
      simp [CodedState.forget]
    rw [hget]
    rcases hm : st.inFlight[p]? with _ | m
    · exact ⟨rfl, hst⟩
    · have hb : st.brought m = m.frames := by
        simp [CodedState.brought, hst m (List.mem_of_getElem? hm)]
      have herase : ({ st with inFlight := st.inFlight.eraseIdx p } : CodedState H R Msg).forget
          = { st.forget with inFlight := st.forget.inFlight.eraseIdx p } := by
        simp [CodedState.forget, List.eraseIdx_map]
      have hraw : ({ st with inFlight := st.inFlight.eraseIdx p } : CodedState H R Msg).AllRaw :=
        fun m' hm' => hst m' (List.mem_of_mem_eraseIdx hm')
      refine ⟨?_, allRaw_handle w lookahead σ _ hraw _ _ _⟩
      dsimp only
      rw [forget_handle, herase, hb]
      rfl
  · dsimp only
    rw [show st.forget.timers = st.timers from rfl]
    rcases st.timers[p]? with _ | u
    · exact ⟨rfl, hst⟩
    · dsimp only
      exact ⟨by rw [forget_handle]; rfl,
        allRaw_handle w lookahead σ ({ st with timers := st.timers.eraseIdx p } :
          CodedState H R Msg) (fun m hm => hst m hm) _ _ _⟩

/-- The run of `σ.toCoded` in a world corresponds, step by step, to the run of
`σ`, and its messages in transit are raw. -/
theorem toCoded_states_allRaw (σ : Solution H R Msg) :
    ∀ n, (σ.toCoded.states w lookahead n).forget = σ.states w lookahead n
      ∧ (σ.toCoded.states w lookahead n).AllRaw
  | 0 => ⟨rfl, fun _ hm => by simp [CodedSolution.states, CodedState.start, State.start] at hm⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := toCoded_states_allRaw σ n
    have hs := forget_step w lookahead σ _ h2
    rw [h1] at hs
    exact hs

/-- **Every solution is a coded solution.** At every step, the state of the run
of `σ.toCoded` is that of the run of `σ`: the same views, events, messages in
transit, timers, frames held, plays and messages sent. -/
theorem toCoded_states (σ : Solution H R Msg) (n : ℕ) :
    (σ.toCoded.states w lookahead n).forget = σ.states w lookahead n :=
  (toCoded_states_allRaw w lookahead σ n).1

/-- The hosts of `σ.toCoded` hold the frames that those of `σ` hold. -/
theorem toCoded_held_eq (σ : Solution H R Msg) (n : ℕ) :
    (σ.toCoded.states w lookahead n).held = (σ.states w lookahead n).held :=
  congrArg State.held (toCoded_states w lookahead σ n)

/-- The run of `σ.toCoded` processes its events at the true times at which the
run of `σ` does. -/
theorem toCoded_eventTime_eq (σ : Solution H R Msg) (n : ℕ) :
    σ.toCoded.eventTime w lookahead n = σ.eventTime w lookahead n := by
  simp only [CodedSolution.eventTime, Solution.eventTime, ← toCoded_states, forget_key,
    forget_due]
  cases earliest (State.key w (σ.toCoded.states w lookahead n).toState)
    (σ.toCoded.states w lookahead n).toState.due <;> rfl

/-- **`σ.toCoded` plays what `σ` plays.** -/
theorem toCoded_plays_eq (σ : Solution H R Msg) :
    σ.toCoded.plays w lookahead = σ.plays w lookahead := by
  funext r k
  have ha : ∀ n, (σ.toCoded.states w lookahead n).askedNext
      = (σ.states w lookahead n).askedNext :=
    fun n => congrArg State.askedNext (toCoded_states w lookahead σ n)
  have hp : ∀ n, (σ.toCoded.states w lookahead n).plays = (σ.states w lookahead n).plays :=
    fun n => congrArg State.plays (toCoded_states w lookahead σ n)
  have hcond : (∃ n, k < (w.speaker r).first ((σ.toCoded.states w lookahead n).askedNext r))
      ↔ ∃ n, k < (w.speaker r).first ((σ.states w lookahead n).askedNext r) := by
    simp only [ha]
  simp only [CodedSolution.plays, Solution.plays, hp]
  by_cases hex : ∃ n, k < (w.speaker r).first ((σ.states w lookahead n).askedNext r)
  · rw [dite_eq_left (hcond.mpr hex), dite_eq_left hex]
    have hfind : Nat.find (hcond.mpr hex) = Nat.find hex :=
      le_antisymm (Nat.find_mono fun n hn => by rw [ha]; exact hn)
        (Nat.find_mono fun n hn => by rw [← ha]; exact hn)
    rw [hfind]
  · rw [dite_eq_right fun h => hex (hcond.mp h), dite_eq_right hex]

/-- **`σ.toCoded` costs what `σ` costs.** -/
theorem toCoded_cost_eq (σ : Solution H R Msg) (c : Weights) :
    σ.toCoded.cost w lookahead c = σ.cost w lookahead c := by
  simp only [CodedSolution.cost, Solution.cost, toCoded_plays_eq]

/-- `σ.toCoded` has the expected cost of `σ` in every random world. -/
theorem toCoded_expectedCost_eq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (world : Ω → World H R) (σ : Solution H R Msg) (c : Weights) :
    σ.toCoded.expectedCost P world lookahead c = σ.expectedCost P world lookahead c := by
  simp only [CodedSolution.expectedCost, Solution.expectedCost, toCoded_cost_eq]

/-- **`σ.toCoded` uses the network's capacity as `σ` does**: its messages count
the frames that those of `σ` count. -/
theorem toCoded_withinBudget_iff (σ : Solution H R Msg) (messages frames : ℕ) :
    σ.toCoded.WithinBudget w lookahead messages frames
      ↔ σ.WithinBudget w lookahead messages frames := by
  have hs : ∀ n, (σ.toCoded.states w lookahead n).sent = (σ.states w lookahead n).sent :=
    fun n => congrArg State.sent (toCoded_states w lookahead σ n)
  simp only [CodedSolution.WithinBudget, Solution.WithinBudget, hs]

/-- `σ.toCoded` keeps the speed bound exactly when `σ` does. -/
theorem toCoded_withinStep_iff (σ : Solution H R Msg) (uMax : ℝ) :
    σ.toCoded.WithinStep w lookahead uMax ↔ σ.WithinStep w lookahead uMax := by
  simp only [CodedSolution.WithinStep, Solution.WithinStep, toCoded_plays_eq]

end Embedding

/-! ## Coding does not beat causality -/

section Causality

/-- **A chain of deliveries.** `Chain w i t₀ j a` says that what host `i` has at
true time `t₀` can be at host `j` at true time `a` through messages that the
network delivers: either `j` is `i` and `a` is `t₀`, or a chain reaches some host
`k` at a true time, `k` sends a message to `j` then or later, and the network has
`j` handle it at `a`. -/
inductive Chain (w : World H R) (i : H) (t₀ : Time) : H → Time → Prop
  /-- Host `i` has at `t₀` what it has at `t₀`. -/
  | refl : Chain w i t₀ i t₀
  /-- A host reached at `a` sends at `s ≥ a` a message that `j` handles at `a'`. -/
  | hop {k j : H} {a s a' : Time} (q : ℕ) : Chain w i t₀ k a → a ≤ s →
      w.network.deliver k j s q = some a' → Chain w i t₀ j a'

/-- A chain of deliveries ends no earlier than it starts. -/
theorem Chain.le {w : World H R} {i j : H} {t₀ a : Time} (hc : Chain w i t₀ j a) : t₀ ≤ a := by
  induction hc with
  | refl => exact le_rfl
  | hop q _ hs hd ih => exact ih.trans (hs.trans (w.network.after _ _ _ _ _ hd).le)

/-- A chain of deliveries that ends at another host ends with a message that the
network delivers to that host, sent at or after the chain starts. -/
theorem Chain.last {w : World H R} {i j : H} {t₀ a : Time} (hc : Chain w i t₀ j a)
    (hj : j ≠ i) : ∃ k s q, t₀ ≤ s ∧ w.network.deliver k j s q = some a := by
  cases hc with
  | refl => exact absurd rfl hj
  | hop q hc' hs hd => exact ⟨_, _, q, hc'.le.trans hs, hd⟩

/-- **When every link into a host is quiet.** Every chain of deliveries from host
`i`, started at `t₀`, reaches another host `h` at `tMin` or later if the network
has `h` handle every message sent to it at or after `t₀` only at `tMin` or later:
for example while every link into `h` is down, or `h` is paused, until `tMin`. -/
theorem Chain.ge_of_links {w : World H R} {i h : H} {t₀ tMin a : Time} (hh : h ≠ i)
    (hlinks : ∀ k s q a', w.network.deliver k h s q = some a' → t₀ ≤ s → tMin ≤ a')
    (hc : Chain w i t₀ h a) : tMin ≤ a := by
  obtain ⟨k, s, q, hs, hd⟩ := hc.last hh
  exact hlinks k s q a hd hs

/-- A frame is in one block of the capture device only. -/
theorem block_eq_of_mem {d : CaptureDevice} {n b b' : ℕ} (h : n ∈ d.block b)
    (h' : n ∈ d.block b') : b = b' := by
  unfold CaptureDevice.block at h h'
  rw [List.mem_range'_1] at h h'
  have h1 : d.first b < d.first (b + 1) := d.first_strictMono (Nat.lt_succ_self b)
  have h2 : d.first b' < d.first (b' + 1) := d.first_strictMono (Nat.lt_succ_self b')
  have h3 : b < b' → d.first (b + 1) ≤ d.first b' := fun h => d.first_strictMono.monotone h
  have h4 : b' < b → d.first (b' + 1) ≤ d.first b := fun h => d.first_strictMono.monotone h
  omega

variable [DecidableEq H] (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)

namespace CodedState

/-- Sending messages changes neither the views, the frames held, the symbols, the
devices' next events nor the timers. -/
theorem sendAll_fields (h : H) (t : Time) (held : Finset ℕ) :
    ∀ (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg),
      (st.sendAll w h t held sends).held = st.held
        ∧ (st.sendAll w h t held sends).symbols = st.symbols
        ∧ (st.sendAll w h t held sends).handedNext = st.handedNext
        ∧ (st.sendAll w h t held sends).askedNext = st.askedNext
        ∧ (st.sendAll w h t held sends).timers = st.timers
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | _ :: l, _ => sendAll_fields h t held l _

/-- A message in transit after host `h` sends at true time `t` was in transit
before, or `h` sent it then: the network delivers it, and it is made from frames
in `held`. -/
theorem mem_sendAll_inFlight (h : H) (t : Time) (held : Finset ℕ) :
    ∀ (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg)
      {m : InFlight H (Msg × CodedSend)}, m ∈ (st.sendAll w h t held sends).inFlight →
      m ∈ st.inFlight ∨ (m.origin = h
        ∧ (∃ q, w.network.deliver h m.destination t q = some m.arrival)
        ∧ m.contents.2.needs ⊆ held)
  | [], _, _, hm => Or.inl hm
  | s :: l, st, m, hm => by
    rcases mem_sendAll_inFlight h t held l _ hm with hm | hm
    · simp only [CodedState.send] at hm
      split at hm
      · rename_i a ha
        rcases List.mem_append.mp hm with hm | hm
        · exact Or.inl hm
        · rw [List.mem_singleton.mp hm]
          exact Or.inr ⟨rfl, ⟨_, ha⟩, CodedSend.needs_authorize held _⟩
      · exact Or.inl hm
    · exact Or.inr hm

variable (st : CodedState H R Msg)

/-- A host that handles an event keeps every frame it held and adds the frames
that the event brings. -/
theorem handle_held (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) (h' : H) :
    (st.handle σ w lookahead h t obs).held h'
      = if h' = h then st.held h ∪ obs.frames else st.held h' := by
  show ((st.observe w h t obs).sendAll w h t _ _).held h' = _
  rw [(sendAll_fields w h t _ _ _).1]
  simp only [observe, Function.update_apply]

/-- A host that handles an event records the symbol that it brings. -/
theorem handle_symbols (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend)) (h' : H) :
    (st.handle σ w lookahead h t obs).symbols h'
      = if h' = h then st.symbolsAfter h obs else st.symbols h' := by
  show ((st.observe w h t obs).sendAll w h t _ _).symbols h' = _
  rw [(sendAll_fields w h t _ _ _).2.1]
  simp only [observe, Function.update_apply]

/-- A message in transit after a host handles an event at true time `t` was in
transit before, or the host sent it then, made from frames that it held after the
event. -/
theorem mem_handle_inFlight (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend))
    {m : InFlight H (Msg × CodedSend)} (hm : m ∈ (st.handle σ w lookahead h t obs).inFlight) :
    m ∈ st.inFlight ∨ (m.origin = h
      ∧ (∃ q, w.network.deliver h m.destination t q = some m.arrival)
      ∧ m.contents.2.needs ⊆ st.held h ∪ obs.frames) :=
  mem_sendAll_inFlight w h t _ _ (st.observe w h t obs) hm

/-- A host that handles an event at true time `t` adds only events after `t`. -/
theorem handle_dueFrom {h : H} {t : Time} {obs : Observation H R (Msg × CodedSend)}
    (hst : st.toState.DueFrom w t) : (st.handle σ w lookahead h t obs).toState.DueFrom w t := by
  obtain ⟨h1, h2, h3, h4⟩ := hst
  have hf := sendAll_fields w h t (st.held h ∪ obs.frames)
    (σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).sends (st.observe w h t obs)
  refine ⟨?_, fun r => ?_, fun m hm => ?_, fun u hu => ?_⟩
  · exact (congrArg (fun x => t ≤ w.source.handed x) hf.2.2.1).mpr h1
  · exact (congrArg (fun x => t ≤ (w.speaker r).asked (x r)) hf.2.2.2.1).mpr (h2 r)
  · rcases mem_handle_inFlight σ w lookahead st h t obs hm with hm | ⟨-, ⟨q, hq⟩, -⟩
    · exact h3 m hm
    · exact (w.network.after _ _ _ _ _ hq).le
  · simp only [handle, List.mem_append, List.mem_filterMap] at hu
    rw [hf.2.2.2.2] at hu
    rcases hu with hu | ⟨c, _, hc⟩
    · exact h4 u hu
    · split_ifs at hc with hlt
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hc
      have hread := Clock.read_timeAt hv
      exact ((w.clock h).strictMono.lt_iff_lt.mp (hread ▸ hlt)).le

/-- After the earliest pending event is handled, every pending event occurs no
earlier than it. -/
theorem step_dueFrom {e : Due R} (he : earliest (st.toState.key w) st.toState.due = some e)
    (hst : st.toState.DueFrom w (st.toState.key w e).1) :
    (st.step σ w lookahead).toState.DueFrom w (st.toState.key w e).1 := by
  have hmem := (earliest_spec _ _ _ he).1
  unfold step
  rw [he]
  rcases st.toState.mem_due hmem with rfl | ⟨r, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · have hm := handle_dueFrom σ w lookahead st (h := w.sender)
      (obs := .handed ((w.source.brings st.handedNext).map fun n => (n, w.target n))
        (w.source.reported st.handedNext)) hst
    exact ⟨w.source.handed_mono (Nat.le_succ _), hm.2.1, hm.2.2.1, hm.2.2.2⟩
  · have hm := handle_dueFrom σ w lookahead st (h := w.host r)
      (obs := .asked r ((w.speaker r).block (st.askedNext r))
        ((w.speaker r).reported (st.askedNext r))) hst
    refine ⟨hm.1, fun r' => ?_, hm.2.2.1, hm.2.2.2⟩
    by_cases hr : r' = r
    · subst hr
      simp only [Function.update_self]
      exact (w.speaker r').asked_mono (Nat.le_succ _)
    · simp only [Function.update_of_ne hr]
      exact hst.2.1 r'
  · simp only [List.getElem?_eq_getElem hp]
    have hkey : (st.toState.key w (.arrival p)).1 = st.inFlight[p].arrival := by
      simp [State.key, List.getElem?_eq_getElem hp]
    rw [hkey] at hst ⊢
    apply handle_dueFrom
    exact ⟨hst.1, hst.2.1, fun m hm => hst.2.2.1 m (List.mem_of_mem_eraseIdx hm), hst.2.2.2⟩
  · simp only [List.getElem?_eq_getElem hp]
    have hkey : (st.toState.key w (.timer p)).1 = st.timers[p].time := by
      simp [State.key, List.getElem?_eq_getElem hp]
    rw [hkey] at hst ⊢
    apply handle_dueFrom
    exact ⟨hst.1, hst.2.1, hst.2.2.1, fun u hu => hst.2.2.2 u (List.mem_of_mem_eraseIdx hu)⟩

end CodedState

/-- Every pending event of the run at step `n` occurs at or after the event of
step `n`. -/
theorem CodedSolution.eventTime_dueFrom (n : ℕ) :
    (σ.states w lookahead n).toState.DueFrom w (σ.eventTime w lookahead n) := by
  apply State.dueFrom_of_le_key
  intro e he
  obtain ⟨e₀, he₀⟩ := earliest_exists ((σ.states w lookahead n).toState.key w)
    (σ.states w lookahead n).toState.due_ne_nil
  simp only [CodedSolution.eventTime, he₀]
  exact (earliest_spec _ _ _ he₀).2 e he

/-- **The coded run processes events in chronological order.** -/
theorem CodedSolution.eventTime_mono : Monotone (σ.eventTime w lookahead) := by
  refine monotone_nat_of_le_succ fun n => ?_
  set st := σ.states w lookahead n with hst
  obtain ⟨e₀, he₀⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  have ht : σ.eventTime w lookahead n = (st.toState.key w e₀).1 := by
    simp only [CodedSolution.eventTime, ← hst, he₀]
  have hA := σ.eventTime_dueFrom w lookahead n
  rw [← hst, ht] at hA
  have hB := st.step_dueFrom σ w lookahead he₀ hA
  obtain ⟨e₁, he₁⟩ := earliest_exists ((σ.states w lookahead (n + 1)).toState.key w)
    (σ.states w lookahead (n + 1)).toState.due_ne_nil
  have ht₁ : σ.eventTime w lookahead (n + 1)
      = ((σ.states w lookahead (n + 1)).toState.key w e₁).1 := by
    simp only [CodedSolution.eventTime, he₁]
  rw [ht, ht₁]
  exact hB.le_key w (earliest_spec _ _ _ he₁).1

/-- Frame `n` can be at host `h` by step `N` of the run: it is a frame of some
block `b`, and a chain of deliveries leads from the sender's host at the handover
of `b` to `h`, ending at the true time of an event handled before step `N`. -/
def Reached (N n : ℕ) (h : H) : Prop :=
  ∃ b, n ∈ w.source.block b ∧ ∃ j < N,
    Chain w w.sender (w.source.handed b) h (σ.eventTime w lookahead j)

/-- What can be at a host by a step can be there by the next step. -/
theorem Reached.succ {N n : ℕ} {h : H} (hr : Reached σ w lookahead N n h) :
    Reached σ w lookahead (N + 1) n h := by
  obtain ⟨b, hb, j, hj, hc⟩ := hr
  exact ⟨b, hb, j, Nat.lt_succ_of_lt hj, hc⟩

/-- A message in transit was sent at some true time `s` by a host that a chain of
deliveries had reached by `s` with each frame the message is made from. -/
def SentFrom (m : InFlight H (Msg × CodedSend)) : Prop :=
  ∃ s q, w.network.deliver m.origin m.destination s q = some m.arrival ∧
    ∀ n ∈ m.contents.2.needs, ∃ b, n ∈ w.source.block b ∧ ∃ a ≤ s,
      Chain w w.sender (w.source.handed b) m.origin a

/-- The invariant of the run of a coded solution at its step `N`. -/
structure Inv (N : ℕ) (st : CodedState H R Msg) : Prop where
  /-- Every frame that a host holds got to it through a chain of deliveries. -/
  held : ∀ h, ∀ n ∈ st.held h, Reached σ w lookahead N n h
  /-- So did every frame that a symbol a host received is computed from. -/
  symbols : ∀ h g, ∀ i ∈ st.symbols h g, ∀ n ∈ g.needs i, Reached σ w lookahead N n h
  /-- Every message in transit was made from frames that had got to its origin. -/
  inFlight : ∀ m ∈ st.inFlight, SentFrom w m

/-- The invariant holds a step later for a state that changed none of what it
speaks of. -/
theorem Inv.succ {N : ℕ} {st : CodedState H R Msg} (hinv : Inv σ w lookahead N st) :
    Inv σ w lookahead (N + 1) st :=
  ⟨fun h n hn => (hinv.held h n hn).succ, fun h g i hi n hn => (hinv.symbols h g i hi n hn).succ,
    hinv.inFlight⟩

/-- Handling the event of step `N` keeps the invariant, when what the event brings
got to the host through a chain of deliveries. -/
theorem Inv.handle {N : ℕ} {st : CodedState H R Msg} (hinv : Inv σ w lookahead N st) {h : H}
    {obs : Observation H R (Msg × CodedSend)}
    (hobs : ∀ n ∈ obs.frames, Reached σ w lookahead (N + 1) n h)
    (hsym : ∀ g, ∀ i ∈ st.symbolsAfter h obs g, ∀ n ∈ g.needs i,
      Reached σ w lookahead (N + 1) n h) :
    Inv σ w lookahead (N + 1) (st.handle σ w lookahead h (σ.eventTime w lookahead N) obs) := by
  have hheld : ∀ n ∈ st.held h ∪ obs.frames, Reached σ w lookahead (N + 1) n h := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn | hn
    · exact (hinv.held h n hn).succ
    · exact hobs n hn
  refine ⟨fun h' n hn => ?_, fun h' g i hi n hn => ?_, fun m hm => ?_⟩
  · rw [CodedState.handle_held] at hn
    split_ifs at hn with hh
    · exact hh ▸ hheld n hn
    · exact (hinv.held h' n hn).succ
  · rw [CodedState.handle_symbols] at hi
    split_ifs at hi with hh
    · exact hh ▸ hsym g i hi n hn
    · exact (hinv.symbols h' g i hi n hn).succ
  · rcases CodedState.mem_handle_inFlight σ w lookahead st h _ obs hm with
      hm | ⟨ho, ⟨q, hq⟩, hneeds⟩
    · exact hinv.inFlight m hm
    · refine ⟨σ.eventTime w lookahead N, q, by rw [ho]; exact hq, fun n hn => ?_⟩
      obtain ⟨b, hb, j, hj, hc⟩ := hheld n (hneeds hn)
      exact ⟨b, hb, _, σ.eventTime_mono w lookahead (Nat.lt_succ_iff.mp hj), by rw [ho]; exact hc⟩

/-- **One step of the run keeps the invariant.** -/
theorem Inv.step {N : ℕ} (hinv : Inv σ w lookahead N (σ.states w lookahead N)) :
    Inv σ w lookahead (N + 1) (σ.states w lookahead (N + 1)) := by
  set st := σ.states w lookahead N with hst
  obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  have ht : σ.eventTime w lookahead N = (st.toState.key w e).1 := by
    simp only [CodedSolution.eventTime, ← hst, he]
  show Inv σ w lookahead (N + 1) (st.step σ w lookahead)
  unfold CodedState.step
  rw [he]
  rcases e with b | ⟨r, b⟩ | p | p
  · have ht' : w.source.handed b = σ.eventTime w lookahead N := by rw [ht]; rfl
    dsimp only
    rw [ht']
    have hh := hinv.handle σ w lookahead (h := w.sender)
      (obs := .handed ((w.source.brings b).map fun n => (n, w.target n)) (w.source.reported b))
      (fun n hn => ⟨b, (CaptureDevice.mem_brings.1 (by simpa [Observation.frames] using hn)).2,
        N, Nat.lt_succ_self N,
        by rw [← ht']; exact Chain.refl⟩)
      (fun g i hi n hn => (hinv.symbols w.sender g i hi n hn).succ)
    exact ⟨hh.held, hh.symbols, hh.inFlight⟩
  · have ht' : (w.speaker r).asked b = σ.eventTime w lookahead N := by rw [ht]; rfl
    dsimp only
    rw [ht']
    have hh := hinv.handle σ w lookahead (h := w.host r)
      (obs := .asked r ((w.speaker r).block b) ((w.speaker r).reported b))
      (fun n hn => by simp [Observation.frames] at hn)
      (fun g i hi n hn => (hinv.symbols (w.host r) g i hi n hn).succ)
    exact ⟨hh.held, hh.symbols, hh.inFlight⟩
  · dsimp only
    rcases hm : st.inFlight[p]? with _ | m
    · exact hinv.succ σ w lookahead
    · have ht' : m.arrival = σ.eventTime w lookahead N := by simp [ht, State.key, hm]
      obtain ⟨s, q, hd, hneeds⟩ := hinv.inFlight m (List.mem_of_getElem? hm)
      -- What the message is made from reaches its destination when it arrives.
      have hreach : ∀ n ∈ m.contents.2.needs, Reached σ w lookahead (N + 1) n m.destination := by
        intro n hn
        obtain ⟨b, hb, a, ha, hc⟩ := hneeds n hn
        exact ⟨b, hb, N, Nat.lt_succ_self N, by rw [← ht']; exact Chain.hop q hc ha hd⟩
      have hinv₀ : Inv σ w lookahead N
          ({ st with inFlight := st.inFlight.eraseIdx p } : CodedState H R Msg) :=
        ⟨hinv.held, hinv.symbols, fun m' hm' => hinv.inFlight m' (List.mem_of_mem_eraseIdx hm')⟩
      dsimp only
      rw [ht']
      obtain ⟨a, rch, o, d, ⟨c, sd⟩, F⟩ := m
      cases sd with
      | raw F' =>
        exact hinv₀.handle σ w lookahead
          (fun n hn => hreach n (by simpa [Observation.frames, CodedState.brought,
            CodedSend.needs] using hn))
          (fun g i hi n hn => (hinv.symbols d g i hi n hn).succ)
      | fec g i =>
        refine hinv₀.handle σ w lookahead (fun n hn => ?_) (fun g' i' hi' n hn => ?_)
        · -- A frame got back by decoding is one that a received symbol is made from.
          simp only [Observation.frames, CodedState.brought] at hn
          obtain ⟨i', hi', hn'⟩ := FecGroup.exists_needs_of_mem_recovered hn
          rcases Finset.mem_insert.mp hi' with rfl | hi'
          · exact hreach n hn'
          · exact (hinv.symbols d g i' hi' n hn').succ
        · simp only [CodedState.symbolsAfter, Function.update_apply] at hi'
          split_ifs at hi' with hg
          · subst hg
            rcases Finset.mem_insert.mp hi' with rfl | hi'
            · exact hreach n hn
            · exact (hinv.symbols d g' i' hi' n hn).succ
          · exact (hinv.symbols d g' i' hi' n hn).succ
  · dsimp only
    rcases hu : st.timers[p]? with _ | u
    · exact hinv.succ σ w lookahead
    · have ht' : u.time = σ.eventTime w lookahead N := by simp [ht, State.key, hu]
      dsimp only
      rw [ht']
      have hinv₀ : Inv σ w lookahead N
          ({ st with timers := st.timers.eraseIdx p } : CodedState H R Msg) :=
        ⟨hinv.held, hinv.symbols, hinv.inFlight⟩
      exact hinv₀.handle σ w lookahead (fun n hn => by simp [Observation.frames] at hn)
        (fun g i hi n hn => (hinv.symbols u.host g i hi n hn).succ)

/-- The invariant holds at every step of the run of every coded solution. -/
theorem inv_states : ∀ N, Inv σ w lookahead N (σ.states w lookahead N)
  | 0 => ⟨fun _ n hn => by simp [CodedSolution.states, CodedState.start, State.start] at hn,
      fun _ _ i hi => by simp [CodedSolution.states, CodedState.start] at hi,
      fun m hm => by simp [CodedSolution.states, CodedState.start, State.start] at hm⟩
  | N + 1 => (inv_states N).step σ w lookahead

/-- **Coding does not beat causality.** If host `h` holds frame `n` at step `N` of
the run of a coded solution, then `n` is a frame of some block `b` of the capture
device, and a chain of deliveries leads from the sender's host, at the handover of
`b`, to `h`, ending at the true time of an event that the run handled before step
`N`. For `h` other than the sender's host, the chain ends with a message that the
network delivers to `h`, sent at or after the handover (`Chain.last`). This holds
whatever the coded solution sends and whatever the network does. -/
theorem coded_held_implies_causal_arrival {N n : ℕ} {h : H}
    (hn : n ∈ (σ.states w lookahead N).held h) :
    ∃ b, n ∈ w.source.block b ∧ ∃ j < N,
      Chain w w.sender (w.source.handed b) h (σ.eventTime w lookahead j) :=
  (inv_states σ w lookahead N).held h n hn

/-- **No code brings a frame before the network can.** Let `n` be a frame of block
`b`, and suppose every chain of deliveries from the sender's host, started at the
handover of `b`, reaches host `h` at `tMin` or later. Then at no step before which
every event of the run occurred before `tMin` does `h` hold `n`, whatever the
coded solution. -/
theorem coded_earliest_arrival_ge {h : H} {b n : ℕ} (hnb : n ∈ w.source.block b) {tMin : Time}
    (hslow : ∀ a, Chain w w.sender (w.source.handed b) h a → tMin ≤ a) {N : ℕ}
    (hN : ∀ j < N, σ.eventTime w lookahead j < tMin) : n ∉ (σ.states w lookahead N).held h := by
  intro hn
  obtain ⟨b', hb', j, hj, hc⟩ := coded_held_implies_causal_arrival σ w lookahead hn
  rw [block_eq_of_mem hb' hnb] at hc
  exact absurd (hslow _ hc) (not_le.mpr (hN j hj))

/-- **No code beats a quiet host.** If the network has host `h`, other than the
sender's host, handle every message sent to it at or after the handover of block
`b` only at `tMin` or later (every link into `h` is down, or `h` is paused, until
`tMin`), then no coded solution holds a frame of `b` at `h` at any step before
which every event occurred before `tMin`. -/
theorem coded_earliest_arrival_ge_of_links {h : H} (hh : h ≠ w.sender) {b n : ℕ}
    (hnb : n ∈ w.source.block b) {tMin : Time}
    (hlinks : ∀ k s q a, w.network.deliver k h s q = some a → w.source.handed b ≤ s → tMin ≤ a)
    {N : ℕ} (hN : ∀ j < N, σ.eventTime w lookahead j < tMin) :
    n ∉ (σ.states w lookahead N).held h :=
  coded_earliest_arrival_ge σ w lookahead hnb (fun _ hc => Chain.ge_of_links hh hlinks hc) hN

end Causality

/-! ## What coding gains when nothing is sent twice -/

section OneShot

/-- Independent losses of `N` packets that are each sent once: `ω i = true` when
packet `i` is lost, which happens with probability `q`, independently of the other
packets. -/
def lossLaw (N : ℕ) (q : unitInterval) : Measure (Fin N → Bool) :=
  Measure.pi fun _ => ProbabilityTheory.bernoulliMeasure true false q

/-- Every packet of a set `A` is lost with probability `q ^ #A`. -/
theorem lossLaw_allLost (N : ℕ) (q : unitInterval) (A : Finset (Fin N)) :
    lossLaw N q {ω | ∀ i ∈ A, ω i = true} = ENNReal.ofReal q ^ A.card := by
  classical
  have hset : {ω : Fin N → Bool | ∀ i ∈ A, ω i = true}
      = Set.univ.pi fun i => if i ∈ A then {true} else Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    refine ⟨fun h i => ?_, fun h i hi => by simpa [hi] using h i⟩
    split_ifs with hi
    · exact h i hi
    · trivial
  have hone : ∀ i, ProbabilityTheory.bernoulliMeasure true false q
      (if i ∈ A then {true} else Set.univ) = if i ∈ A then ENNReal.ofReal q else 1 := by
    intro i
    split_ifs
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem q
        (measurableSet_singleton _) rfl (by simp), ← unitInterval.coe_toNNReal q,
        ENNReal.ofReal_coe_nnreal]
    · exact measure_univ
  rw [hset, lossLaw, Measure.pi_pi]
  simp_rw [hone]
  rw [Fintype.prod_ite_mem, Finset.prod_const]

/-- The number of the `N` packets that are lost. -/
def lostCount {N : ℕ} (ω : Fin N → Bool) : ℕ := (Finset.univ.filter fun i => ω i = true).card

/-- At least `m` of `N` packets are lost with probability at most
`(N choose m) q ^ m`. -/
theorem lossLaw_lostCount_ge (N m : ℕ) (q : unitInterval) :
    lossLaw N q {ω | m ≤ lostCount ω} ≤ N.choose m * ENNReal.ofReal q ^ m := by
  classical
  calc lossLaw N q {ω | m ≤ lostCount ω}
      ≤ lossLaw N q (⋃ A ∈ Finset.univ.powersetCard m, {ω | ∀ i ∈ A, ω i = true}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter
          fun i => ω i = true) hω
        simp only [Set.mem_iUnion]
        exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
          fun i hi => (Finset.mem_filter.mp (hA hi)).2⟩
    _ ≤ ∑ A ∈ Finset.univ.powersetCard m, lossLaw N q {ω | ∀ i ∈ A, ω i = true} :=
        measure_biUnion_finset_le _ _
    _ = N.choose m * ENNReal.ofReal q ^ m := by
        rw [Finset.sum_congr rfl fun A hA => by
          rw [lossLaw_allLost, (Finset.mem_powersetCard.mp hA).2]]
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- Block `b` is lost when the blocks are sent as they are, packet `i` carrying the
blocks `carries i`, and every packet that carries `b` is lost. -/
def uncodedLost {k N : ℕ} (carries : Fin N → Finset (Fin k)) (b : Fin k) :
    Set (Fin N → Bool) :=
  {ω | ∀ i ∈ Finset.univ.filter fun i => b ∈ carries i, ω i = true}

/-- The chord of `c ↦ q ^ c` through `c = 1` and `c = 2` lies below it at every
natural number `c`. -/
theorem chord_le_pow {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (c : ℕ) :
    2 * q - q ^ 2 - (q - q ^ 2) * c ≤ q ^ c := by
  have key (c : ℕ) : q - (q - q ^ 2) * c ≤ q ^ (c + 1) := by
    induction c with
    | zero => simp
    | succ c ih =>
      have hqc : q ^ (c + 1) ≤ q := pow_le_of_le_one h0 h1 (Nat.succ_ne_zero c)
      have h2 := mul_le_mul_of_nonneg_right hqc (sub_nonneg.mpr h1)
      have hpow : q ^ (c + 1 + 1) = q ^ (c + 1) * q := pow_succ q (c + 1)
      push_cast
      nlinarith
  rcases c with _ | c
  · simp only [Nat.cast_zero, mul_zero, sub_zero, pow_zero]
    nlinarith [sq_nonneg (1 - q)]
  · push_cast
    linarith [key c]

/-- **Sending blocks as they are loses blocks.** Whatever packets carry the `k`
blocks, if they carry at most `C` blocks in all and each is lost with probability
`q`, the expected number of lost blocks is at least `(2k - C) q + (C - k) q ^ 2`. -/
theorem uncodedLost_ge {k N : ℕ} (q : unitInterval) (carries : Fin N → Finset (Fin k)) {C : ℝ}
    (hC : (∑ i, (carries i).card : ℝ) ≤ C) :
    ENNReal.ofReal ((2 * k - C) * q + (C - k) * q ^ 2)
      ≤ ∑ b, lossLaw N q (uncodedLost carries b) := by
  classical
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  set c : Fin k → ℕ := fun b => (Finset.univ.filter fun i => b ∈ carries i).card with hc
  have hsum : (∑ b, c b : ℝ) = ∑ i, ((carries i).card : ℝ) := by
    norm_cast
    simp only [hc, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have hterm : ∀ b, lossLaw N q (uncodedLost carries b) = ENNReal.ofReal ((q : ℝ) ^ c b) := by
    intro b
    rw [ENNReal.ofReal_pow hq0]
    exact lossLaw_allLost N q _
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => pow_nonneg hq0 _]
  refine ENNReal.ofReal_le_ofReal ?_
  have hchord := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => chord_le_pow hq0 hq1 (c b)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum] at hchord
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hchord
  have hqq : 0 ≤ (q : ℝ) - q ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hC hqq]

/-- The symbols that arrive when the `N` packets of a group, packet `i` carrying
symbol `i`, are each sent once and `ω` says which are lost. -/
def arrived {N : ℕ} (ω : Fin N → Bool) : Finset ℕ :=
  (Finset.univ.filter fun i => ω i = false).map Fin.valEmbedding

/-- **An MDS code needs only enough packets.** When the `k + p` symbols `0, …,
k + p - 1` of a group are sent once and at most `p` of them are lost, the arriving
symbols give back every frame of the group. -/
theorem mds_recovers (g : FecGroup) {p : ℕ} (ω : Fin (g.k + p) → Bool) (hlost : lostCount ω ≤ p) :
    g.recovered (arrived ω) = g.frames := by
  classical
  refine FecGroup.recovered_of_le ?_
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin (g.k + p) => ω i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hsplit
  simp only [arrived, Finset.card_map]
  unfold lostCount at hlost
  omega

/-- **What an MDS code gains when nothing is sent twice.** Take a group `g` of `k`
blocks of `s` frames each, packets that are each lost independently with
probability `q > 0` and are sent once, and a frame budget `B` for the group of less
than two copies of every block (`B < 2ks`).

* Every scheme that sends the blocks as they are within `B`, in any packets that
  carry any blocks, loses at least `(2k - B/s) q` blocks on average, a positive
  number.
* The `(k + p, k)` MDS code that sends symbols `0, …, k + p - 1` once fits the
  budget when `(k + p) s ≤ B`. It gives back every frame of the group whenever at
  most `p` of its packets are lost, so it fails with probability at most
  `(k + p choose p + 1) q ^ (p + 1)` and loses at most `k` times that many blocks
  on average. -/
theorem mdsFec_advantage_over_uncoded (g : FecGroup) {s p B N : ℕ}
    (hs : ∀ b, (g.blockFrames b).card = s) (hs0 : 0 < s) (hB : B < 2 * g.k * s)
    (hcode : (g.k + p) * s ≤ B) (q : unitInterval) (hq : 0 < (q : ℝ))
    (carries : Fin N → Finset (Fin g.k))
    (hcost : ∑ i, ∑ b ∈ carries i, (g.blockFrames b).card ≤ B) :
    0 < (2 * g.k - B / s : ℝ) * q
      ∧ ENNReal.ofReal ((2 * g.k - B / s : ℝ) * q) ≤ ∑ b, lossLaw N q (uncodedLost carries b)
      ∧ (g.k + p) * g.maxBlockSize ≤ B
      ∧ (∀ ω : Fin (g.k + p) → Bool, lostCount ω ≤ p → g.recovered (arrived ω) = g.frames)
      ∧ lossLaw (g.k + p) q {ω | g.recovered (arrived ω) ≠ g.frames}
          ≤ ENNReal.ofReal ((g.k + p).choose (p + 1) * q ^ (p + 1))
      ∧ ∑ b, lossLaw (g.k + p) q {ω | ¬ g.blockFrames b ⊆ g.recovered (arrived ω)}
          ≤ ENNReal.ofReal (g.k * (g.k + p).choose (p + 1) * q ^ (p + 1)) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hBs : (B : ℝ) / s < 2 * g.k := by
    rw [div_lt_iff₀ hsR]
    exact_mod_cast hB
  have hkBs : ((g.k : ℕ) : ℝ) ≤ B / s := by
    rw [le_div_iff₀ hsR]
    have : (g.k : ℕ) * s ≤ B := le_trans (Nat.mul_le_mul_right s (Nat.le_add_right _ p)) hcode
    exact_mod_cast this
  -- The failure of the code needs more than `p` lost packets.
  have hfail : lossLaw (g.k + p) q {ω | g.recovered (arrived ω) ≠ g.frames}
      ≤ ENNReal.ofReal ((g.k + p).choose (p + 1) * q ^ (p + 1)) := by
    calc lossLaw (g.k + p) q {ω | g.recovered (arrived ω) ≠ g.frames}
        ≤ lossLaw (g.k + p) q {ω | p + 1 ≤ lostCount ω} := by
          refine measure_mono fun ω hω => ?_
          by_contra hle
          exact hω (mds_recovers g ω (by simp only [Set.mem_ofPred_eq] at hle; omega))
      _ ≤ (g.k + p).choose (p + 1) * ENNReal.ofReal q ^ (p + 1) := lossLaw_lostCount_ge _ _ q
      _ = ENNReal.ofReal ((g.k + p).choose (p + 1) * q ^ (p + 1)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow q.2.1, ENNReal.ofReal_natCast]
  refine ⟨mul_pos (by linarith) hq, ?_, ?_, fun ω => mds_recovers g ω, hfail, ?_⟩
  · -- The blocks sent as they are fill at most `B / s` blocks' worth.
    have hC : (∑ i, (carries i).card : ℝ) ≤ B / s := by
      rw [le_div_iff₀ hsR]
      have : ∑ i, (carries i).card * s ≤ B := by simpa [hs, Finset.sum_const] using hcost
      rw [← Finset.sum_mul] at this
      exact_mod_cast this
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (uncodedLost_ge q carries hC)
    nlinarith [sq_nonneg (q : ℝ)]
  · have hmax : g.maxBlockSize = s := by
      have hne : (Finset.univ : Finset (Fin g.k)).Nonempty := ⟨⟨0, g.k.pos⟩, Finset.mem_univ _⟩
      simp only [FecGroup.maxBlockSize, hs, Finset.sup_const hne]
    rw [hmax]
    exact hcode
  · calc ∑ b, lossLaw (g.k + p) q {ω | ¬ g.blockFrames b ⊆ g.recovered (arrived ω)}
        ≤ ∑ _b : Fin g.k, lossLaw (g.k + p) q {ω | g.recovered (arrived ω) ≠ g.frames} := by
          refine Finset.sum_le_sum fun b _ => measure_mono fun ω hω heq => hω ?_
          rw [heq]
          exact Finset.subset_biUnion_of_mem g.blockFrames (Finset.mem_univ b)
      _ ≤ ∑ _b : Fin g.k, ENNReal.ofReal ((g.k + p).choose (p + 1) * q ^ (p + 1)) :=
          Finset.sum_le_sum fun _ _ => hfail
      _ = ENNReal.ofReal (g.k * (g.k + p).choose (p + 1) * q ^ (p + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

end OneShot

end Unisono.Spec.CodedTransport
