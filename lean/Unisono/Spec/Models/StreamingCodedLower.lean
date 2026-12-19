/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingEndToEndLower
public import Unisono.Spec.CodedTransport

/-!
# Coded-transport comparison class, relay invariance, and end-to-end lower bounds

Lifts the `StreamingWorld` comparison class (`Compared`, `OptimalWithin`) and
full end-to-end lower bounds from uncoded `Solution` to erasure-coded
`CodedSolution` (from `Unisono.Spec.CodedTransport`), and establishes explicit
relay-invariance bounds for unrestricted multi-hop relaying coded solutions.

* **Coded comparison class & uncoded embedding:** `CodedSolution.CarriesFramesOn`,
  `CodedSolutionClass`, `codedMeasurableCost`, `codedMeasurablePlays`,
  `CodedCompared`, `CodedOptimalWithin`, `Compared.toCoded`,
  `CodedCompared.ofToCoded`, `CodedOptimalWithin.toUncoded`, and
  `CodedOptimalWithin.toOptimalWithin`.
* **Exact uncoded simulation (`CodedSolution.toUncoded`):** every coded solution
  `τ : CodedSolution H R Msg` is simulated step-for-step by an uncoded solution
  `τ.toUncoded lookahead : Solution H R (Msg × CodedSend)` with identical event
  times, playback decisions, per-world costs, expected costs, speed-bound
  membership, and `CarriesFramesOn` graph restriction (note that `toUncoded`
  does not need to preserve `WithinBudget` because none of the lower-bound
  horizon lemmas depend on `WithinBudget`).
* **World-invariance & causality:** `CodedSolution.nonneg_of_plays`,
  `CodedSolution.plays_eq_none_of_out_le`, `CodedSolution.plays_eq_none_of_stalled`,
  `CodedSolution.plays_shiftHosts`, `CodedSolution.plays_gaugeShift_eq`,
  `CodedSolution.coded_plays_implies_held`,
  `CodedSolution.coded_plays_implies_sender_handover`,
  `CodedSolution.coded_plays_implies_causal_arrival`, and
  `CodedSolution.no_relay_bypass_quiet_host`.
* **Relay-invariance & unrestricted lower bounds:**
  `CodedSolution.asymmetry_lower_bound`,
  `CodedSolution.rxXrunFloor_le_leastExpectedCost`, and
  `CodedSolution.no_relay_bypass_asymmetry_and_rx` prove that even an
  unrestricted multi-hop relaying coded solution (with no `CarriesFramesOn`
  hypothesis) still obeys the full peer-graph Bayes asymmetry floor, the
  all-speaker receiver-xrun floor, and causal capture-handover arrival.
* **End-to-end lower bounds for `CodedCompared`:**
  `CodedCompared.asymmetry_lower_bound`,
  `CodedCompared.rxXrunFloor_le_leastExpectedCost`,
  `CodedCompared.joint_level_lower_bound`,
  `CodedCompared.joint_level_lower_bound_uncapped`,
  `CodedCompared.end_to_end_lower_bound`,
  `CodedCompared.end_to_end_lower_bound_uncapped`, and
  `CodedCompared.end_to_end_combined_lower_bound`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology CodedTransport
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf Tame)

variable {H : Type} {R : ℕ}

/-! ## 1. Coded comparison class, optimality, and uncoded embedding -/

/-- A class of coded solutions: for each message type, which coded solutions belong. -/
abbrev CodedSolutionClass (H : Type) (R : ℕ) : Type 1 :=
  ∀ (Msg : Type), CodedSolution H R Msg → Prop

/-- Coded solutions whose cost is a measurable function of the draw in member `f`. -/
def codedMeasurableCost [DecidableEq H] (m : Told H R) (f : Member m) (lookahead : ℕ+)
    (c : Weights) : CodedSolutionClass H R :=
  fun _ τ => ∃ F : Draw H R → ℝ≥0∞, Measurable F ∧
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
      (world : Ω' → World H R),
      Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
        ∀ᵐ ω ∂P, τ.cost (world ω) lookahead c = F (D ω)

/-- Coded solutions whose playback at each output sample is a measurable function
of the draw in member `f`. -/
def codedMeasurablePlays [DecidableEq H] (m : Told H R) (f : Member m) (lookahead : ℕ+) :
    CodedSolutionClass H R :=
  fun _ τ => ∃ (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ),
    (∀ r k, MeasurableSet (S r k)) ∧ (∀ r k, Measurable (G r k)) ∧
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
      (world : Ω' → World H R),
      Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
        ∀ r k, ∀ᵐ ω ∂P, ∀ x : ℝ,
          τ.plays (world ω) lookahead r k = some x ↔ D ω ∈ S r k ∧ G r k (D ω) = x

/-- **The compared class of coded solutions at member `f`**: measurable cost and
playback, step bound `u`, network budget `(m.messages, m.frames)` (where each
MDS coded symbol counts `g.maxBlockSize`), and direct source-frame/symbol
delivery on sender-incident links (with unrestricted peer-to-peer control and
timing messages). -/
structure CodedCompared [DecidableEq H] (m : Told H R) (f : Member m) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (Msg : Type) (τ : CodedSolution H R Msg) : Prop where
  measurable : codedMeasurableCost m f lookahead c Msg τ
  playsMeasurable : codedMeasurablePlays m f lookahead Msg τ
  withinStep : AlmostSurely m f fun w => τ.WithinStep w lookahead u
  withinBudget : AlmostSurely m f fun w => τ.WithinBudget w lookahead m.messages m.frames
  carriesFrames : τ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender

/-- **Optimality over coded solutions under the streaming model.** -/
def CodedOptimalWithin [DecidableEq H] (m : Told H R)
    (allowed : Member m → CodedSolutionClass H R) (lookahead : ℕ+) (c : Weights)
    (ε : Member m → ℝ≥0∞) {Msg : Type} (σ : CodedSolution H R Msg) : Prop :=
  (∀ f, ε f ≠ ⊤ → allowed f Msg σ) ∧
    ∀ (f : Member m) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (world : Ω → World H R),
      Holds m f P world → ∀ (Msg' : Type) (τ : CodedSolution H R Msg'), allowed f Msg' τ →
        σ.expectedCost P world lookahead c ≤ τ.expectedCost P world lookahead c + ε f

/-- **Optimality over coded solutions under the streaming model, for the average
expected cost** (`CodedSolution.avgExpectedCost`): as `CodedOptimalWithin`, with the
long-run average of the mean cost accrued in place of the mean of the long-run
average. -/
def CodedOptimalWithinAvg [DecidableEq H] (m : Told H R)
    (allowed : Member m → CodedSolutionClass H R) (lookahead : ℕ+) (c : Weights)
    (ε : Member m → ℝ≥0∞) {Msg : Type} (σ : CodedSolution H R Msg) : Prop :=
  (∀ f, ε f ≠ ⊤ → allowed f Msg σ) ∧
    ∀ (f : Member m) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (world : Ω → World H R),
      Holds m f P world → ∀ (Msg' : Type) (τ : CodedSolution H R Msg'), allowed f Msg' τ →
        σ.avgExpectedCost P world lookahead c ≤ τ.avgExpectedCost P world lookahead c + ε f

/-- **Every uncoded `Compared` solution is automatically `CodedCompared`** via
`Solution.toCoded`, with identical plays, cost, and expected cost. -/
theorem Compared.toCoded [DecidableEq H] {m : Told H R} {f : Member m} {lookahead : ℕ+}
    {c : Weights} {u : ℝ} {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ) :
    CodedCompared m f lookahead c u Msg τ.toCoded := by
  refine ⟨?_, ?_, ?_, ?_, (τ.toCoded_carriesFramesOn_iff _).mpr hτ.carriesFrames⟩
  · obtain ⟨F, hFm, hFeq⟩ := hτ.measurable
    refine ⟨F, hFm, fun Ω' _ P D world hD hB => ?_⟩
    filter_upwards [hFeq Ω' P D world hD hB] with ω hω
    rw [toCoded_cost_eq]; exact hω
  · obtain ⟨S, G, hSm, hGm, hSG⟩ := hτ.playsMeasurable
    refine ⟨S, G, hSm, hGm, fun Ω' _ P D world hD hB r k => ?_⟩
    filter_upwards [hSG Ω' P D world hD hB r k] with ω hω x
    rw [toCoded_plays_eq]; exact hω x
  · intro Ω' _ P D world hD hB
    filter_upwards [hτ.withinStep Ω' P D world hD hB] with ω hω
    exact (toCoded_withinStep_iff (world ω) lookahead τ u).mpr hω
  · intro Ω' _ P D world hD hB
    filter_upwards [hτ.withinBudget Ω' P D world hD hB] with ω hω
    exact (toCoded_withinBudget_iff (world ω) lookahead τ m.messages m.frames).mpr hω

/-- Conversely, an uncoded solution whose coded embedding is `CodedCompared`
belongs to `Compared`. -/
theorem CodedCompared.ofToCoded [DecidableEq H] {m : Told H R} {f : Member m} {lookahead : ℕ+}
    {c : Weights} {u : ℝ} {Msg : Type} {τ : Solution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ.toCoded) :
    Compared m f lookahead c u Msg τ := by
  refine ⟨?_, ?_, ?_, ?_, (τ.toCoded_carriesFramesOn_iff _).mp hτ.carriesFrames⟩
  · obtain ⟨F, hFm, hFeq⟩ := hτ.measurable
    refine ⟨F, hFm, fun Ω' _ P D world hD hB => ?_⟩
    filter_upwards [hFeq Ω' P D world hD hB] with ω hω
    rw [← toCoded_cost_eq]; exact hω
  · obtain ⟨S, G, hSm, hGm, hSG⟩ := hτ.playsMeasurable
    refine ⟨S, G, hSm, hGm, fun Ω' _ P D world hD hB r k => ?_⟩
    filter_upwards [hSG Ω' P D world hD hB r k] with ω hω x
    rw [← toCoded_plays_eq]; exact hω x
  · intro Ω' _ P D world hD hB
    filter_upwards [hτ.withinStep Ω' P D world hD hB] with ω hω
    exact (toCoded_withinStep_iff (world ω) lookahead τ u).mp hω
  · intro Ω' _ P D world hD hB
    filter_upwards [hτ.withinBudget Ω' P D world hD hB] with ω hω
    exact (toCoded_withinBudget_iff (world ω) lookahead τ m.messages m.frames).mp hω

/-- **Coded optimality implies optimality against every uncoded `Compared`
solution.** -/
theorem CodedOptimalWithin.toUncoded [DecidableEq H] {m : Told H R} {u : Member m → ℝ}
    {lookahead : ℕ+} {c : Weights} {ε : Member m → ℝ≥0∞} {Msg : Type}
    {σ : CodedSolution H R Msg}
    (hopt : CodedOptimalWithin m (fun f => CodedCompared m f lookahead c (u f))
      lookahead c ε σ) :
    ∀ (f : Member m) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (world : Ω → World H R),
      Holds m f P world → ∀ (Msg' : Type) (τ : Solution H R Msg'),
        Compared m f lookahead c (u f) Msg' τ →
          σ.expectedCost P world lookahead c ≤ τ.expectedCost P world lookahead c + ε f := by
  intro f Ω _ P world hW Msg' τ hτ
  rw [← toCoded_expectedCost_eq lookahead P world τ c]
  exact hopt.2 f Ω P world hW Msg' τ.toCoded hτ.toCoded

/-- For an uncoded solution `σ`, `CodedOptimalWithin` for `σ.toCoded` implies
`StreamingWorld.OptimalWithin` for `σ` over `Compared`. -/
theorem CodedOptimalWithin.toOptimalWithin [DecidableEq H] {m : Told H R} {u : Member m → ℝ}
    {lookahead : ℕ+} {c : Weights} {ε : Member m → ℝ≥0∞} {Msg : Type}
    {σ : Solution H R Msg}
    (hopt : CodedOptimalWithin m (fun f => CodedCompared m f lookahead c (u f))
      lookahead c ε σ.toCoded) :
    OptimalWithin m (fun f => Compared m f lookahead c (u f)) lookahead c ε σ := by
  refine ⟨fun f hfin => (hopt.1 f hfin).ofToCoded, fun f Ω _ P world hW Msg' τ hτ => ?_⟩
  rw [← toCoded_expectedCost_eq lookahead P world σ c]
  exact hopt.toUncoded f Ω P world hW Msg' τ hτ

/-! ## 2. Exact uncoded simulation (`CodedSolution.toUncoded`) -/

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

/-- `τ.toUncoded` incurs the exact same per-world cost as `τ`. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.toUncoded_cost_eq
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (c : Weights) :
    (τ.toUncoded lookahead).cost w lookahead c = τ.cost w lookahead c := by
  simp only [Solution.cost, CodedSolution.cost, τ.toUncoded_plays_eq]

/-- `τ.toUncoded` has the exact same expected cost as `τ`. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.toUncoded_expectedCost_eq
    [DecidableEq H] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (world : Ω → World H R) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    (c : Weights) :
    (τ.toUncoded lookahead).expectedCost P world lookahead c
      = τ.expectedCost P world lookahead c := by
  simp only [Solution.expectedCost, CodedSolution.expectedCost, τ.toUncoded_cost_eq]

/-- `τ.toUncoded` has the same smaller cost as `τ`: the same expected cost and the same
average expected cost. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.toUncoded_leastExpectedCost_eq
    [DecidableEq H] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (world : Ω → World H R) {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+)
    (c : Weights) :
    (τ.toUncoded lookahead).leastExpectedCost P world lookahead c
      = τ.leastExpectedCost P world lookahead c := by
  simp only [Solution.leastExpectedCost, CodedSolution.leastExpectedCost,
    Solution.avgExpectedCost, CodedSolution.avgExpectedCost, τ.toUncoded_expectedCost_eq,
    τ.toUncoded_plays_eq]

/-- `τ.toUncoded` satisfies `WithinStep` if and only if `τ` does. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.toUncoded_withinStep_iff
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (uMax : ℝ) :
    (τ.toUncoded lookahead).WithinStep w lookahead uMax ↔ τ.WithinStep w lookahead uMax := by
  simp only [Solution.WithinStep, CodedSolution.WithinStep, τ.toUncoded_plays_eq]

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

/-- `τ.toUncoded` preserves cost measurability. -/
theorem toUncoded_measurableCost [DecidableEq H] {m : Told H R} {f : Member m}
    {lookahead : ℕ+} {c : Weights} {Msg : Type} {τ : CodedSolution H R Msg}
    (hm : codedMeasurableCost m f lookahead c Msg τ) :
    measurableCost m f lookahead c (Msg × CodedSend) (τ.toUncoded lookahead) := by
  obtain ⟨F, hFm, hFeq⟩ := hm
  refine ⟨F, hFm, fun Ω' _ P D world hD hB => ?_⟩
  filter_upwards [hFeq Ω' P D world hD hB] with ω hω
  rw [τ.toUncoded_cost_eq]; exact hω

/-- `τ.toUncoded` preserves playback measurability. -/
theorem toUncoded_measurablePlays [DecidableEq H] {m : Told H R} {f : Member m}
    {lookahead : ℕ+} {Msg : Type} {τ : CodedSolution H R Msg}
    (hm : codedMeasurablePlays m f lookahead Msg τ) :
    measurablePlays m f lookahead (Msg × CodedSend) (τ.toUncoded lookahead) := by
  obtain ⟨S, G, hSm, hGm, hSG⟩ := hm
  refine ⟨S, G, hSm, hGm, fun Ω' _ P D world hD hB r k => ?_⟩
  filter_upwards [hSG Ω' P D world hD hB r k] with ω hω x
  rw [τ.toUncoded_plays_eq]; exact hω x

/-! ## 3. Fundamental world-invariance and causality lemmas for `CodedSolution` -/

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

/-- **Gauge-shift invariance in `StreamingWorld` for every coded solution**
(with no `CarriesFramesOn` restriction). -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.plays_gaugeShift_eq
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R}
    (hr : d.Regular f) (lookahead : ℕ+) (Δ : H → ℝ) (hΔs : Δ m.sender = 0)
    (hsplit : ∀ i j, d.split i j + (Δ j - Δ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1)
    (hint : ∀ i j, ∃ k : ℤ, d.jitterCount i j (-Δ i) = (k : ℝ))
    (htxint : ∀ h, ∃ k : ℤ, d.txJitterCount h (-Δ h) = (k : ℝ))
    (hrxint : ∀ h, ∃ k : ℤ, d.rxJitterCount h (-Δ h) = (k : ℝ))
    (hprog₁ : ∀ T : Time, ∃ n, T < τ.eventTime (drawWorld m f hex d hr) lookahead n)
    (hprog₂ : ∀ T : Time, ∃ n, T < τ.eventTime
      (drawWorld m f hex (d.gaugeShift m f Δ) (hr.gaugeShift Δ hsplit)) lookahead n) :
    τ.plays (drawWorld m f hex (d.gaugeShift m f Δ) (hr.gaugeShift Δ hsplit)) lookahead
      = τ.plays (drawWorld m f hex d hr) lookahead := by
  have heq := drawWorld_gaugeShift hex hr Δ hΔs hsplit hint htxint hrxint
  rw [heq] at hprog₂ ⊢
  exact τ.plays_shiftHosts (drawWorld m f hex d hr) lookahead Δ
    (by rw [(drawWorld_builds m f hex d hr).sender_eq]; exact hΔs)
    (hnet_of_gaugeShift hex hr Δ fun i j => (hsplit i j).1) hprog₁ hprog₂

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

/-- **Unrestricted causal capture-handover arrival (no `CarriesFramesOn` needed!):**
even for an arbitrary multi-hop relaying coded solution, every frame `n` in the
lookahead window of a played position `x` at sample `k` of speaker `r` was
captured in a block `b_cap` handed over at or before `(w.speaker r).asked b_play
< (w.speaker r).out k` and transported via a causal delivery `Chain` from
`w.sender` to `w.host r`. Thus no relay or FEC code can bypass sender
`hostPaused` or capture handover latency. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.coded_plays_implies_sender_handover
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) {r : Fin R} {k : ℕ} {x : ℝ}
    (hplay : τ.plays w lookahead r k = some x) :
    0 ≤ x ∧ ∃ b_play, k ∈ (w.speaker r).block b_play
      ∧ (w.speaker r).asked b_play < (w.speaker r).out k
      ∧ ∀ n : ℕ, |(n : ℝ) - x| < (lookahead : ℕ) →
          ∃ b_cap, n ∈ w.source.block b_cap
            ∧ w.source.handed b_cap ≤ (w.speaker r).asked b_play
            ∧ ∃ t ≤ (w.speaker r).asked b_play,
                Chain w w.sender (w.source.handed b_cap) (w.host r) t := by
  obtain ⟨hx0, b_play, step, hkb, hlt, hev, hheld⟩ := τ.coded_plays_implies_held w lookahead hplay
  refine ⟨hx0, b_play, hkb, hlt, fun n hn => ?_⟩
  obtain ⟨b_cap, hb_cap, j, hj, hchain⟩ :=
    coded_held_implies_causal_arrival τ w lookahead (hheld n hn)
  have ht_le : τ.eventTime w lookahead j ≤ (w.speaker r).asked b_play :=
    (τ.eventTime_mono w lookahead hj.le).trans_eq hev
  exact ⟨b_cap, hb_cap, hchain.le.trans ht_le, τ.eventTime w lookahead j, ht_le, hchain⟩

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

/-- **No relay or FEC code beats a quiet remote host (unrestricted!):**
if `w.host r ≠ w.sender`, frame `n` lies in capture block `b_cap`, and every
message delivered to `w.host r` from any host `k` sent at or after
`w.source.handed b_cap` arrives at `tMin` or later (e.g., `w.host r` is paused
or its shared radio/link is down until `tMin`), then no multi-hop coded
solution can play a position within `lookahead` of `n` at a sample whose block
request was handled strictly before `tMin`. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.no_relay_bypass_quiet_host
    [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) {r : Fin R} (hr : w.host r ≠ w.sender) {b_cap n : ℕ}
    (hnb : n ∈ w.source.block b_cap) {tMin : Time}
    (hlinks : ∀ j s q a, w.network.deliver j (w.host r) s q = some a →
      w.source.handed b_cap ≤ s → tMin ≤ a)
    {b_play k : ℕ} (hkb : k ∈ (w.speaker r).block b_play)
    (hbefore : (w.speaker r).asked b_play < tMin) {x : ℝ}
    (hplay : τ.plays w lookahead r k = some x) :
    (lookahead : ℕ) ≤ |(n : ℝ) - x| := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, b', hkb', _, hreach⟩ := τ.coded_plays_implies_sender_handover w lookahead hplay
  have hbeq : b' = b_play := speaker_block_unique (w.speaker r) hkb' hkb
  subst hbeq
  obtain ⟨b_cap', hb_cap', _, t, ht_le, hchain⟩ := hreach n hlt
  rw [block_eq_of_mem hb_cap' hnb] at hchain
  have ht_ge : tMin ≤ t := Chain.ge_of_links hr hlinks hchain
  linarith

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

/-! ## 4. Unrestricted asymmetry, receiver-xrun, and relay-invariance theorems -/

private theorem coded_measurable_gaugeShiftM_ext [DecidableEq H] (m : Told H R) (f : Member m) :
    Measurable fun p : Draw H R × (NonSender m → ℝ) =>
      p.1.gaugeShiftM m f (extendDelta m p.2) := by
  have hext : Measurable fun p : Draw H R × (NonSender m → ℝ) => extendDelta m p.2 :=
    measurable_pi_iff.mpr fun h => (measurable_extendDelta m h).comp measurable_snd
  exact (measurable_gaugeShiftM m f).comp (measurable_fst.prodMk hext)

private theorem coded_measurable_gaugeShiftM_ext_at [DecidableEq H] (m : Told H R) (f : Member m)
    (d : Draw H R) :
    Measurable fun δ : NonSender m → ℝ => d.gaugeShiftM m f (extendDelta m δ) :=
  (coded_measurable_gaugeShiftM_ext m f).comp ((measurable_const (a := d)).prodMk measurable_id)

/-- Extract a measurable cost function `F` and measurable null set `N` for any
coded solution with measurable cost and almost-sure speed bound `u` (with NO
`CarriesFramesOn` or `WithinBudget` requirement). -/
theorem exists_measurableNull_of_codedCost [DecidableEq H] [Countable H]
    {m : Told H R} {f : Member m} {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type}
    {τ : CodedSolution H R Msg}
    (hmeas : codedMeasurableCost m f lookahead c Msg τ)
    (hstep : AlmostSurely m f fun w => τ.WithinStep w lookahead u)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ (F : Draw H R → ℝ≥0∞) (N : Set (Draw H R)),
      Measurable F ∧ MeasurableSet N ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R),
        Prior m f P D → P (D ⁻¹' N) = 0) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R)
        (world : Ω → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ᵐ ω ∂P, τ.cost (world ω) lookahead c = F (D ω)) ∧
      ∀ (d : Draw H R) (hr : d.Regular f), d.Shaped f → d ∉ N →
        τ.cost (drawWorld m f hex d hr) lookahead c = F d
          ∧ τ.WithinStep (drawWorld m f hex d hr) lookahead u := by
  obtain ⟨F, hFm, hFeq⟩ := hmeas
  have hP := shapedPrior m f
  have hae_cost := hFeq (ShapedDraw m f) (shapedMeasure m f) Subtype.val
    (fun x => drawWorld m f hex x.1 x.2.1) hP
    (fun x => drawWorld_builds m f hex x.1 x.2.1)
  rw [ae_iff] at hae_cost
  obtain ⟨M₁, hsub₁, hM₁m, hM₁0⟩ := exists_measurable_superset_of_null hae_cost
  rcases MeasurableSpace.measurableSet_comap.mp hM₁m with ⟨N₁, hN₁m, hN₁pre⟩
  obtain ⟨N₂, hN₂m, hN₂0, hN₂ok⟩ := exists_measurableNull_of_almostSurely hex hstep
  refine ⟨F, N₁ ∪ N₂, hFm, hN₁m.union hN₂m, ?_, hFeq, ?_⟩
  · intro Ω _ P D hD
    have hN₁0 : P (D ⁻¹' N₁) = 0 := by
      have hmap := hD.map_draw_eq hP
      rw [← Measure.map_apply_of_aemeasurable hD.aemeasurable hN₁m, hmap,
        Measure.map_apply_of_aemeasurable hP.aemeasurable hN₁m, hN₁pre]
      exact hM₁0
    exact measure_union_null hN₁0 (hN₂0 Ω P D hD)
  · intro d hr hs hdN
    have hd1 : d ∉ N₁ := fun h => hdN (Or.inl h)
    have hd2 : d ∉ N₂ := fun h => hdN (Or.inr h)
    refine ⟨?_, hN₂ok d hr hs hd2⟩
    by_contra hne
    have hmem : (⟨d, hr, hs⟩ : ShapedDraw m f) ∈ M₁ := hsub₁ hne
    rw [← hN₁pre] at hmem
    exact hd1 hmem

/-- Extract measurable playback `(S, G)` and a single measurable null set `N`
from `CodedCompared` (for `τ.toUncoded lookahead`), outside which every regular
shaped draw matches `playsSG S G`, satisfies `WithinStep u`, has tame outages
on every sender link, and has all host offsets in `[-f.offsetRange, f.offsetRange]`. -/
theorem exists_measurableSG_of_coded [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ) (N : Set (Draw H R)),
      (∀ r k, MeasurableSet (S r k)) ∧ (∀ r k, Measurable (G r k)) ∧ MeasurableSet N ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R),
        Prior m f P D → P (D ⁻¹' N) = 0) ∧
      ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
        (∀ r k, (τ.toUncoded lookahead).plays (drawWorld m f hex d hd) lookahead r k
            = playsSG S G d r k)
          ∧ (τ.toUncoded lookahead).WithinStep (drawWorld m f hex d hd) lookahead u
          ∧ (∀ r : Fin R, Tame (d.outage m.sender (m.host r)))
          ∧ (∀ h : H, |d.offset h| ≤ f.offsetRange) := by
  classical
  obtain ⟨S, G, hSm, hGm, hSG_ae⟩ := toUncoded_measurablePlays hτ.playsMeasurable
  obtain ⟨N₀, hN₀m, hN₀0, hN₀ok⟩ := exists_measurableNull_of_almostSurely hex hτ.withinStep
  have hP := shapedPrior m f
  have hpl_ae : ∀ᵐ x : ShapedDraw m f ∂(shapedMeasure m f),
      ∀ r k, (τ.toUncoded lookahead).plays (drawWorld m f hex x.1 x.2.1) lookahead r k
        = playsSG S G x.1 r k := by
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro k
    have h1 := hSG_ae (ShapedDraw m f) (shapedMeasure m f) Subtype.val
      (fun x => drawWorld m f hex x.1 x.2.1) hP
      (fun x => drawWorld_builds m f hex x.1 x.2.1) r k
    exact h1.mono fun x hx => by
      cases hp : (τ.toUncoded lookahead).plays (drawWorld m f hex x.1 x.2.1) lookahead r k with
      | none =>
        by_cases hS : x.1 ∈ S r k
        · have hsome := (hx (G r k x.1)).mpr ⟨hS, rfl⟩
          rw [hp] at hsome; exact absurd hsome (by simp)
        · simp [playsSG, hS]
      | some v =>
        obtain ⟨hS, hGv⟩ := (hx v).mp hp
        simp [playsSG, hS, hGv]
  rw [ae_iff] at hpl_ae
  obtain ⟨M₁, hsub₁, hM₁m, hM₁0⟩ := exists_measurable_superset_of_null hpl_ae
  rcases MeasurableSpace.measurableSet_comap.mp hM₁m with ⟨N₁, hN₁m, hN₁pre⟩
  have htame_ae : ∀ᵐ x : ShapedDraw m f ∂(shapedMeasure m f),
      ∀ r : Fin R, Tame (x.1.outage m.sender (m.host r)) := by
    rw [ae_all_iff]; intro r
    exact hP.ae_outage_tame m.sender (m.host r)
  rw [ae_iff] at htame_ae
  obtain ⟨M₂, hsub₂, hM₂m, hM₂0⟩ := exists_measurable_superset_of_null htame_ae
  rcases MeasurableSpace.measurableSet_comap.mp hM₂m with ⟨N₂, hN₂m, hN₂pre⟩
  let N₃ : Set (Draw H R) := {d | ¬ ∀ h : H, |d.offset h| ≤ f.offsetRange}
  have hN₃m : MeasurableSet N₃ := by
    have heq : N₃ = (⋂ h : H, {d : Draw H R | |d.offset h| ≤ f.offsetRange})ᶜ := by
      ext d; simp [N₃]
    rw [heq]
    exact (MeasurableSet.iInter fun h =>
      measurableSet_le ((measurable_pi_apply h).comp measurable_draw_offset).abs
        measurable_const).compl
  have hN₃0 : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R),
      Prior m f P D → P (D ⁻¹' N₃) = 0 := by
    intro Ω _ P D hD
    have hae : ∀ᵐ ω ∂P, ∀ h : H, |(D ω).offset h| ≤ f.offsetRange := by
      rw [ae_all_iff]; intro h
      have hunif := hD.offset_law h
      have hmem : ∀ᵐ ω ∂P, (D ω).offset h ∈ Set.Icc (-f.offsetRange) f.offsetRange := by
        rw [ae_iff]
        have hpre : {ω | (D ω).offset h ∉ Set.Icc (-f.offsetRange) f.offsetRange}
            = (fun ω => (D ω).offset h) ⁻¹' (Set.Icc (-f.offsetRange) f.offsetRange)ᶜ := rfl
        rw [hpre, ← Measure.map_apply_of_aemeasurable hunif.aemeasurable measurableSet_Icc.compl,
          hunif.map_eq]
        exact ae_iff.mp (ProbabilityTheory.ae_cond_mem (μ := volume) measurableSet_Icc)
      exact hmem.mono fun ω hω => abs_le.mpr hω
    exact ae_iff.mp hae
  refine ⟨S, G, N₀ ∪ N₁ ∪ N₂ ∪ N₃, hSm, hGm, ((hN₀m.union hN₁m).union hN₂m).union hN₃m, ?_, ?_⟩
  · intro Ω _ P D hD
    have hmap := hD.map_draw_eq hP
    have h01 : P (D ⁻¹' N₁) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hD.aemeasurable hN₁m, hmap,
        Measure.map_apply_of_aemeasurable hP.aemeasurable hN₁m, hN₁pre]
      exact hM₁0
    have h02 : P (D ⁻¹' N₂) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hD.aemeasurable hN₂m, hmap,
        Measure.map_apply_of_aemeasurable hP.aemeasurable hN₂m, hN₂pre]
      exact hM₂0
    exact measure_union_null (measure_union_null (measure_union_null (hN₀0 Ω P D hD) h01) h02)
      (hN₃0 Ω P D hD)
  · intro d hd hs hdN
    have hn0 : d ∉ N₀ := fun h => hdN (Or.inl (Or.inl (Or.inl h)))
    have hn1 : d ∉ N₁ := fun h => hdN (Or.inl (Or.inl (Or.inr h)))
    have hn2 : d ∉ N₂ := fun h => hdN (Or.inl (Or.inr h))
    have hn3 : d ∉ N₃ := fun h => hdN (Or.inr h)
    refine ⟨?_, (τ.toUncoded_withinStep_iff _ lookahead u).mpr (hN₀ok d hd hs hn0), ?_,
      not_not.mp hn3⟩
    · by_contra hnot
      have hmem : (⟨d, hd, hs⟩ : ShapedDraw m f) ∈ M₁ := hsub₁ hnot
      rw [← hN₁pre] at hmem; exact hn1 hmem
    · by_contra hnot
      have hmem : (⟨d, hd, hs⟩ : ShapedDraw m f) ∈ M₂ := hsub₂ hnot
      rw [← hN₂pre] at hmem; exact hn2 hmem

/-- **Unconditional receiver-xrun lower bound for EVERY coded solution** (no
`CodedCompared`, `CarriesFramesOn`, `WithinStep`, `WithinBudget`, or
measurability needed — multi-hop relays and FEC cannot bypass local receiver
device xruns!). -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.rxXrunFloor_le_leastExpectedCost
    [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {world : Ω → World H R} (hW : Holds m f P world)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) :
    rxXrunFloor m f c ≤ τ.leastExpectedCost P world lookahead c := by
  rw [← τ.toUncoded_leastExpectedCost_eq P world lookahead c]
  exact StreamingWorld.rxXrunFloor_le_leastExpectedCost hW (τ.toUncoded lookahead) lookahead c

/-- Receiver-xrun lower bound stated directly on `CodedCompared`. -/
theorem CodedCompared.rxXrunFloor_le_leastExpectedCost [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {Msg : Type} {τ : CodedSolution H R Msg}
    (_hτ : CodedCompared m f lookahead c u Msg τ) (hW : Holds m f P world) :
    rxXrunFloor m f c ≤ τ.leastExpectedCost P world lookahead c :=
  τ.rxXrunFloor_le_leastExpectedCost hW lookahead c

/-- **Unrestricted peer-graph Bayes asymmetry lower bound for coded solutions**
(NO `CarriesFramesOn`, NO `WithinBudget`, NO `playsMeasurable` required —
holds even for arbitrary multi-hop relaying and arbitrary MDS/FEC coding!). -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.asymmetry_lower_bound
    [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type}
    (τ : CodedSolution H R Msg)
    (hmeas : codedMeasurableCost m f lookahead c Msg τ)
    (hstep : AlmostSurely m f fun w => τ.WithinStep w lookahead u)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
        ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    interiorProb m f * bayesAsymRisk m f c ≤ τ.expectedCost P world lookahead c := by
  obtain ⟨D, hD, hB⟩ := hW
  have hprob := hD.prob
  have hm := hD.aemeasurable
  obtain ⟨F, N, hFm, hNm, hN0, hFeq, hNok⟩ :=
    exists_measurableNull_of_codedCost hmeas hstep hex
  let Φ (g : Draw H R → ℝ≥0∞) (d : Draw H R) : ℝ≥0∞ :=
    (interiorOffsets m f).indicator
      (fun d => (fiberZ m f d.edgeSplits)⁻¹ * ∫⁻ δ,
        fiberWeight m f d.edgeSplits δ * g (d.gaugeShiftM m f (extendDelta m δ)) ∂volume)
      d
  have hΦ_meas : ∀ {g : Draw H R → ℝ≥0∞}, Measurable g → Measurable (Φ g) := fun hg => by
    have harg_w : Measurable fun p : Draw H R × (NonSender m → ℝ) => (p.1.edgeSplits, p.2) :=
      (measurable_edgeSplits.comp measurable_fst).prodMk measurable_snd
    have hbody_m := ((measurable_fiberWeight m f).comp harg_w).mul
      (hg.comp (coded_measurable_gaugeShiftM_ext m f))
    have hZinv_m : Measurable fun d : Draw H R => (fiberZ m f d.edgeSplits)⁻¹ :=
      ((measurable_fiberZ m f).comp measurable_edgeSplits).inv
    exact (hZinv_m.mul hbody_m.lintegral_prod_right').indicator (measurableSet_interiorOffsets m f)
  have hΦ_eq : ∀ {g : Draw H R → ℝ≥0∞}, Measurable g → ∀ ω,
      Φ g (D ω) = (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, g (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits))
        (D ω) := fun {g} hg ω => by
    by_cases hmem : D ω ∈ interiorOffsets m f
    · simp only [Φ, Set.indicator_of_mem hmem, fiberMeasure, lintegral_smul_measure, smul_eq_mul]
      congr 1
      have harg_w : Measurable fun δ : NonSender m → ℝ => ((D ω).edgeSplits, δ) :=
        (measurable_const (a := (D ω).edgeSplits)).prodMk measurable_id
      have hfw_m := (measurable_fiberWeight m f).comp harg_w
      have hsh_m := hg.comp (coded_measurable_gaugeShiftM_ext_at m f (D ω))
      have hrew : (fun δ => g ((D ω).gaugeShift m f (extendDelta m δ)))
          = fun δ => g ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
        funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
      rw [hrew]
      exact (lintegral_withDensity_eq_lintegral_mul volume hfw_m hsh_m).symm
    · simp only [Φ, Set.indicator_of_notMem hmem]
  have hind_m : Measurable (N.indicator (fun _ : Draw H R => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hNm
  have hN_fiber_zero : ∫⁻ ω, Φ (N.indicator (fun _ => (1 : ℝ≥0∞))) (D ω) ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    simp_rw [hΦ_eq hind_m]
    calc _ ≤ ∫⁻ ω, N.indicator (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P :=
          lintegral_gaugeFiber_le hD hind_m
      _ = P (D ⁻¹' N) := by
          rw [← lintegral_map' hind_m.aemeasurable hm]
          change ∫⁻ d, N.indicator (1 : Draw H R → ℝ≥0∞) d ∂(P.map D) = _
          rw [lintegral_indicator_one hNm, Measure.map_apply_of_aemeasurable hm hNm]
      _ = 0 := hN0 Ω P D hD
  have hae_N_fiber : ∀ᵐ ω ∂P, D ω ∈ interiorOffsets m f →
      ∀ᵐ δ ∂(fiberMeasure m f (D ω).edgeSplits),
        (D ω).gaugeShift m f (extendDelta m δ) ∉ N := by
    have hzero := (lintegral_eq_zero_iff' ((hΦ_meas hind_m).comp_aemeasurable hm)).mp hN_fiber_zero
    filter_upwards [hzero] with ω hω hmem
    simp only [Function.comp_apply, Pi.zero_apply] at hω
    rw [hΦ_eq hind_m, Set.indicator_of_mem hmem] at hω
    have hmeas_ind : Measurable fun δ : NonSender m → ℝ =>
        N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).gaugeShift m f (extendDelta m δ)) := by
      have heq : (fun δ => N.indicator (fun _ => (1 : ℝ≥0∞))
            ((D ω).gaugeShift m f (extendDelta m δ)))
          = fun δ => N.indicator (fun _ => (1 : ℝ≥0∞))
            ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
        funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
      rw [heq]; exact hind_m.comp (coded_measurable_gaugeShiftM_ext_at m f (D ω))
    filter_upwards [(lintegral_eq_zero_iff hmeas_ind).mp hω] with δ hδ hmemN
    rw [Set.indicator_of_mem hmemN] at hδ; exact one_ne_zero hδ
  let o := refOrientation H
  have hlaw_s : P.map (fun ω => (D ω).edgeSplits) = splitPrior m := by
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    have hind_s : iIndepFun (fun (z : Edge H) ω => (D ω).part o (.split z)) P :=
      (hD.independent o).precomp fun _ _ h => by injection h
    have hmap := hind_s.map_fun_eq_infinitePi_map₀ hXsm
    have _ : ∀ z : Edge H, IsProbabilityMeasure (P.map fun ω => (D ω).edgeSplits z) :=
      fun z => (Measure.isProbabilityMeasure_map_iff (hXsm.eval z)).mpr hprob
    rw [hmap, Measure.infinitePi_eq_pi]
    congr 1; funext z
    have hne : (o z).1.1 ≠ (o z).1.2 := fun he =>
      z.2 (by rw [← (o z).2, he]; exact Sym2.mk_isDiag_iff.mpr rfl)
    rw [m.edgeShape_orient o z]
    exact (hD.split_law _ _ hne).map_eq
  have hae_Z : ∀ᵐ ω ∂P,
      0 < fiberZ m f (D ω).edgeSplits ∧ fiberZ m f (D ω).edgeSplits < ⊤ := by
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    exact (QuasiMeasurePreserving.ae ⟨hXsm, by rw [hlaw_s]⟩
      (ae_fiberZ_pos_lt_top m f)).mono fun _ h => h.2
  have hpoint : ∀ᵐ ω ∂P,
      (interiorOffsets m f).indicator
        (fun d => ENNReal.ofReal (bayesAsymRiskAt m f c d.edgeSplits)) (D ω)
      ≤ (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, F (d.gaugeShift m f (extendDelta m δ))
            ∂(fiberMeasure m f d.edgeSplits)) (D ω) := by
    filter_upwards [hD.ae_regular, hD.ae_jitterCount_int_all, hD.ae_txJitterCount_int_all,
      hD.ae_rxJitterCount_int_all, hae_Z, hae_N_fiber]
      with ω hr hint htxint hrxint ⟨hZpos, hZfin⟩ hNfib
    by_cases hmem : D ω ∈ interiorOffsets m f
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      exact fiber_asym_lower_bound (τ := τ.toUncoded lookahead) hFm hex (fun d hr hs hd =>
        ⟨by rw [τ.toUncoded_cost_eq]; exact (hNok d hr hs hd).1,
         (τ.toUncoded_withinStep_iff _ lookahead u).mpr (hNok d hr hs hd).2⟩)
        hR hu0 hu1 hmissed hr (hD.shaped ω) hint htxint hrxint hZpos hZfin (hNfib hmem)
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hlhs : ∫⁻ ω, (interiorOffsets m f).indicator
        (fun d => ENNReal.ofReal (bayesAsymRiskAt m f c d.edgeSplits)) (D ω) ∂P
      = interiorProb m f * bayesAsymRisk m f c := by
    let S₀ : Set (Part H R) := {p | match p with | .split _ => true | _ => false}
    let S₁ : Set (Part H R) := {p | match p with | .offset _ => true | _ => false}
    have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun p h0 h1 => by
      cases p <;> simp_all [S₀, S₁]
    have hind : IndepFun (fun ω => (D ω).edgeSplits) (fun ω => (D ω).offset) P := by
      have h1 := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
        fun p => (measurable_part o p).comp_aemeasurable hm
      have hφ : Measurable fun (v : (p : S₀) → p.1.Val) (z : Edge H) =>
          (v ⟨.split z, rfl⟩ : ℝ) :=
        measurable_pi_iff.mpr fun z => measurable_pi_apply (⟨.split z, rfl⟩ : S₀)
      have hψ : Measurable fun (v : (p : S₁) → p.1.Val) (h : H) =>
          (v ⟨.offset h, rfl⟩ : ℝ) :=
        measurable_pi_iff.mpr fun h => measurable_pi_apply (⟨.offset h, rfl⟩ : S₁)
      exact h1.comp hφ hψ
    let Iθ : Set (H → ℝ) := {θ | ∀ h : NonSender m,
      |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
    have hIθ : MeasurableSet Iθ := by
      have : Iθ = ⋂ h : NonSender m, {θ : H → ℝ | |θ h.1|
          ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
        ext θ; simp [Iθ]
      rw [this]
      exact MeasurableSet.iInter fun h =>
        measurableSet_le (measurable_pi_apply h.1).abs measurable_const
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    have hXθm : AEMeasurable (fun ω => (D ω).offset) P :=
      measurable_draw_offset.comp_aemeasurable hm
    have hprod : P.map (fun ω => ((D ω).edgeSplits, (D ω).offset))
        = (splitPrior m).prod (P.map fun ω => (D ω).offset) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hXsm hXθm).mp hind, hlaw_s]
    have hrew : ∀ ω, (interiorOffsets m f).indicator
          (fun d => ENNReal.ofReal (bayesAsymRiskAt m f c d.edgeSplits)) (D ω)
        = (fun q : (Edge H → ℝ) × (H → ℝ) =>
            ENNReal.ofReal (bayesAsymRiskAt m f c q.1) * Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞) q.2)
          ((D ω).edgeSplits, (D ω).offset) := fun ω => by
      by_cases hmem : D ω ∈ interiorOffsets m f
      · have hmem' : (D ω).offset ∈ Iθ := hmem
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      · have hmem' : (D ω).offset ∉ Iθ := hmem
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    have haem1 := aemeasurable_bayesAsymRiskAt m f c hR
    have haem2 : AEMeasurable (Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞))
        (P.map fun ω => (D ω).offset) := (measurable_const.indicator hIθ).aemeasurable
    have _ : IsProbabilityMeasure (P.map fun ω => (D ω).offset) :=
      (Measure.isProbabilityMeasure_map_iff hXθm).mpr hprob
    have hpair_aem : AEMeasurable
        (fun q : (Edge H → ℝ) × (H → ℝ) =>
          ENNReal.ofReal (bayesAsymRiskAt m f c q.1) * Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞) q.2)
        (P.map fun ω => ((D ω).edgeSplits, (D ω).offset)) := by
      rw [hprod]
      exact (haem1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (haem2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    simp_rw [hrew]
    rw [← lintegral_map' hpair_aem (hXsm.prodMk hXθm), hprod,
      lintegral_prod_mul haem1 haem2, lintegral_indicator_one hIθ,
      Measure.map_apply_of_aemeasurable hXθm hIθ]
    have hpre_eq : (fun ω => (D ω).offset) ⁻¹' Iθ = D ⁻¹' interiorOffsets m f := rfl
    rw [hpre_eq, hD.measure_interiorOffsets, mul_comm]; rfl
  calc interiorProb m f * bayesAsymRisk m f c
      = ∫⁻ ω, (interiorOffsets m f).indicator
          (fun d => ENNReal.ofReal (bayesAsymRiskAt m f c d.edgeSplits)) (D ω) ∂P := hlhs.symm
    _ ≤ ∫⁻ ω, (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, F (d.gaugeShift m f (extendDelta m δ))
            ∂(fiberMeasure m f d.edgeSplits)) (D ω) ∂P := lintegral_mono_ae hpoint
    _ ≤ ∫⁻ ω, F (D ω) ∂P := lintegral_gaugeFiber_le hD hFm
    _ = τ.expectedCost P world lookahead c :=
        (lintegral_congr_ae (hFeq Ω P D world hD hB)).symm

/-- Peer-graph Bayes asymmetry lower bound lifted to `CodedCompared`. -/
theorem CodedCompared.asymmetry_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type}
    {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
        ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    interiorProb m f * bayesAsymRisk m f c ≤ τ.expectedCost P world lookahead c :=
  τ.asymmetry_lower_bound hτ.measurable hτ.withinStep hW hex hR hu0 hu1 hmissed

/-- **Relay-invariance theorem (no relay shortcut for asymmetry, receiver xruns,
or sender handover latency):** for ANY unrestricted multi-hop relaying coded
solution `τ` (with NO `CarriesFramesOn` restriction and NO `WithinBudget`
assumption), all three fundamental physical bounds hold simultaneously:
1. the full peer-graph Bayes asymmetry floor `interiorProb * bayesAsymRisk`,
2. the all-speaker receiver-xrun floor `rxXrunFloor`, and
3. causal capture-handover arrival (`w.source.handed b_cap ≤ (w.speaker r).asked
   b_play < (w.speaker r).out k` plus a causal delivery `Chain`) for every
   frame in the lookahead window of every played output sample. -/
theorem _root_.Unisono.Spec.CodedTransport.CodedSolution.no_relay_bypass_asymmetry_and_rx
    [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type}
    (τ : CodedSolution H R Msg)
    (hmeas : codedMeasurableCost m f lookahead c Msg τ)
    (hstep : AlmostSurely m f fun w => τ.WithinStep w lookahead u)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
        ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    interiorProb m f * bayesAsymRisk m f c ≤ τ.expectedCost P world lookahead c
      ∧ rxXrunFloor m f c ≤ τ.expectedCost P world lookahead c
      ∧ ∀ (w : World H R) (r : Fin R) (k : ℕ) (x : ℝ),
          τ.plays w lookahead r k = some x →
          0 ≤ x ∧ ∃ b_play, k ∈ (w.speaker r).block b_play
            ∧ (w.speaker r).asked b_play < (w.speaker r).out k
            ∧ ∀ n : ℕ, |(n : ℝ) - x| < (lookahead : ℕ) →
                ∃ b_cap, n ∈ w.source.block b_cap
                  ∧ w.source.handed b_cap ≤ (w.speaker r).asked b_play
                  ∧ ∃ t ≤ (w.speaker r).asked b_play,
                      Chain w w.sender (w.source.handed b_cap) (w.host r) t :=
  ⟨τ.asymmetry_lower_bound hmeas hstep hW hex hR hu0 hu1 hmissed,
   (τ.rxXrunFloor_le_leastExpectedCost hW lookahead c).trans τ.leastExpectedCost_le_expectedCost,
   fun w _ _ _ hplay => τ.coded_plays_implies_sender_handover w lookahead hplay⟩

/-! ## 5. Joint level-disturbance and true additive end-to-end lower bounds -/

private theorem coded_const_mul_liminf_le (a : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    a * liminf u atTop ≤ liminf (fun n => a * u n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  refine iSup_mono fun n => ?_
  exact le_iInf fun m => le_iInf fun hm => mul_le_mul_right (iInf₂_le m hm) a

private theorem coded_add_liminf_le (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n => u n + v n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat,
    Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add]
  refine iSup_le fun n₁ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun n₂ => ?_
  exact le_iSup_of_le (max n₁ n₂) (le_iInf fun m => le_iInf fun hm =>
    add_le_add (iInf₂_le m (le_trans (le_max_left _ _) hm))
      (iInf₂_le m (le_trans (le_max_right _ _) hm)))

private theorem coded_limsup_add_le (u v : ℕ → ℝ≥0∞) :
    limsup (fun n => u n + v n) atTop ≤ limsup u atTop + limsup v atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
    Filter.limsup_eq_iInf_iSup_of_nat, ENNReal.iInf_add]
  refine le_iInf fun n₁ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun n₂ => ?_
  exact iInf_le_of_le (max n₁ n₂) (iSup₂_le fun m hm =>
    add_le_add (le_iSup₂_of_le m (le_trans (le_max_left _ _) hm) le_rfl)
      (le_iSup₂_of_le m (le_trans (le_max_right _ _) hm) le_rfl))

private theorem coded_liminf_add_zero_le {u v : ℕ → ℝ≥0∞} (hv : Tendsto v atTop (𝓝 0)) :
    liminf (fun n => u n + v n) atTop ≤ liminf u atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hev : ∀ᶠ n in atTop, v n ≤ (ε : ℝ≥0∞) :=
    (ENNReal.tendsto_nhds_zero.mp hv) (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat]
  refine iSup_le fun N => ?_
  have h1 : (⨅ m, ⨅ (_ : N ≤ m), (u m + v m))
      ≤ ⨅ m, ⨅ (_ : max N N₀ ≤ m), (u m + (ε : ℝ≥0∞)) := by
    refine le_iInf fun m => le_iInf fun hm => ?_
    exact (iInf₂_le m (le_trans (le_max_left _ _) hm)).trans
      (add_le_add le_rfl (hN₀ m (le_trans (le_max_right _ _) hm)))
  have h2 : (⨅ m, ⨅ (_ : max N N₀ ≤ m), (u m + (ε : ℝ≥0∞)))
      = (⨅ m, ⨅ (_ : max N N₀ ≤ m), u m) + (ε : ℝ≥0∞) := by
    have hinner : ∀ m, (⨅ (_ : max N N₀ ≤ m), (u m + (ε : ℝ≥0∞)))
        = (⨅ (_ : max N N₀ ≤ m), u m) + (ε : ℝ≥0∞) := fun m => by
      by_cases hm : max N N₀ ≤ m <;> simp [hm]
    simp_rw [hinner]
    rw [ENNReal.iInf_add]
  rw [h2] at h1
  exact h1.trans (add_le_add (le_iSup (fun k => ⨅ m, ⨅ (_ : k ≤ m), u m) (max N N₀)) le_rfl)

private theorem coded_grid_schedule_limits {ℓ ρ_lo B_sz t0 Rtt_max Δ₀ rate_hi C_lvl : ℝ}
    (hℓ : 0 < ℓ) (hρlo : 0 < ρ_lo) (hBpos : 0 < B_sz)
    (J₀ padJ M : ℕ) (hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ)
    (ht0_nn : 0 ≤ t0) (hRtt_pos : 0 < Rtt_max) (hΔ₀ : 0 < Δ₀) :
    let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
    let J : ℕ → ℕ := fun n => J₁ n + padJ
    let T : ℕ → ℝ := fun n => ((J n + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
    let nBlk : ℕ → ℕ := fun n => ⌊(T n - t0) * ρ_lo / B_sz⌋₊
    let K_ub : ℕ → ℝ := fun n => 1 + rate_hi * ((J n : ℝ) * ℓ + Rtt_max + t0)
    Tendsto T atTop atTop
      ∧ Tendsto (fun n => (J n : ℝ)) atTop atTop
      ∧ Tendsto (fun n => (J n : ℝ) * ℓ / T n) atTop (𝓝 1)
      ∧ Tendsto (fun n => ((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n) atTop (𝓝 1)
      ∧ Tendsto (fun n => (nBlk n : ℝ) / T n) atTop (𝓝 (ρ_lo / B_sz))
      ∧ Tendsto (fun n => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop
          (𝓝 (ENNReal.ofReal (5 * rate_hi * ℓ * C_lvl))) := by
  intro J₁ J T nBlk K_ub
  have hT_gt_t0 : ∀ n, t0 + 1 < T n := fun n => by
    have hJ0_le : (J₀ : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show J₀ ≤ J n + M by dsimp only [J, J₁]; omega)) hℓ.le
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by linarith [hT_gt_t0 n]
  have hJ_tendsto : Tendsto (fun n : ℕ => (J n : ℝ)) atTop atTop := by
    have hge : ∀ n : ℕ, (n : ℝ) ≤ (J n : ℝ) := fun n => by
      exact_mod_cast (show n ≤ J n by dsimp only [J, J₁]; omega)
    exact tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
  have hT_tendsto : Tendsto T atTop atTop := by
    have hge : ∀ n : ℕ, (n : ℝ) * ℓ ≤ T n := fun n => by
      have h1 : (n : ℝ) ≤ ((J n + M : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ J n + M by dsimp only [J, J₁]; omega)
      dsimp only [T]; nlinarith [hRtt_pos, hΔ₀]
    exact tendsto_atTop_mono hge (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ)
  have hJ_ratio : Tendsto (fun n : ℕ => (J n : ℝ) * ℓ / T n) atTop (𝓝 1) := by
    have hrew : ∀ n, (J n : ℝ) * ℓ / T n
        = 1 - ((M : ℝ) * ℓ + Rtt_max + Δ₀ + 1) / T n := fun n => by
      have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      have hTn_eq : T n = (J n : ℝ) * ℓ + ((M : ℝ) * ℓ + Rtt_max + Δ₀ + 1) := by
        dsimp only [T]; rw [Nat.cast_add]; ring
      rw [hTn_eq] at hTn_ne ⊢
      field_simp [hTn_ne]; ring
    simp_rw [hrew]
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hT_tendsto)
  have hlim_ratio : Tendsto (fun n : ℕ => ((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n) atTop (𝓝 1) := by
    have hrew : ∀ n : ℕ, ((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n
        = 1 / (1 + (((J₀ + padJ + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1)
            / (((n + 1 : ℕ) : ℝ) * ℓ)) := by
      intro n
      have hsub : J₁ n - J₀ = n + 1 := by dsimp only [J₁]; omega
      have hJM : J n + M = (n + 1) + (J₀ + padJ + M) := by dsimp only [J, J₁]; omega
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ℓ := by positivity
      have hTn_pos : 0 < T n := zero_lt_one.trans (hT_pos n)
      have hTn_eq : T n = ((n + 1 : ℕ) : ℝ) * ℓ
          + (((J₀ + padJ + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1) := by
        dsimp only [T]; rw [hJM, Nat.cast_add]; ring
      rw [hsub, hTn_eq]
      have hden_ne : ((n + 1 : ℕ) : ℝ) * ℓ
          + (((J₀ + padJ + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1) ≠ 0 := by
        rw [← hTn_eq]; exact hTn_pos.ne'
      field_simp [hn1_pos.ne', hden_ne]
    simp_rw [hrew]
    have hden : Tendsto (fun n : ℕ =>
          1 + (((J₀ + padJ + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1)
            / (((n + 1 : ℕ) : ℝ) * ℓ))
        atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
      exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hℓ
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
    rw [add_zero, div_one] at hdiv
    exact hdiv
  have hlim_blk : Tendsto (fun n : ℕ => (nBlk n : ℝ) / T n) atTop (𝓝 (ρ_lo / B_sz)) := by
    have hlo : ∀ n, ((T n - t0) * ρ_lo / B_sz - 1) / T n ≤ (nBlk n : ℝ) / T n := fun n =>
      div_le_div_of_nonneg_right
        (by linarith [Nat.lt_floor_add_one ((T n - t0) * ρ_lo / B_sz)])
        (zero_lt_one.trans (hT_pos n)).le
    have hhi : ∀ n, (nBlk n : ℝ) / T n ≤ ((T n - t0) * ρ_lo / B_sz) / T n := fun n =>
      div_le_div_of_nonneg_right
        (Nat.floor_le (div_nonneg (mul_nonneg (by linarith [hT_gt_t0 n]) hρlo.le) hBpos.le))
        (zero_lt_one.trans (hT_pos n)).le
    have hlim_hi : Tendsto (fun n : ℕ => ((T n - t0) * ρ_lo / B_sz) / T n)
        atTop (𝓝 (ρ_lo / B_sz)) := by
      have hrew : ∀ n, ((T n - t0) * ρ_lo / B_sz) / T n
          = ρ_lo / B_sz - (t0 * ρ_lo / B_sz) / T n := fun n => by
        have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
        field_simp [hTn_ne, hBpos.ne']
      simp_rw [hrew]
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hT_tendsto)
    have hlim_lo : Tendsto (fun n : ℕ => ((T n - t0) * ρ_lo / B_sz - 1) / T n)
        atTop (𝓝 (ρ_lo / B_sz)) := by
      have hrew : ∀ n, ((T n - t0) * ρ_lo / B_sz - 1) / T n
          = ((T n - t0) * ρ_lo / B_sz) / T n - 1 / T n := fun n => sub_div _ _ _
      simp_rw [hrew]
      simpa only [sub_zero] using hlim_hi.sub (tendsto_const_nhds.div_atTop hT_tendsto)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi hlo hhi
  have hlim_K : Tendsto (fun n : ℕ => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop
      (𝓝 (ENNReal.ofReal (5 * rate_hi * ℓ * C_lvl))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hrew : ∀ n, 5 * K_ub n * ℓ * C_lvl / T n
        = (5 * rate_hi * ℓ * C_lvl) * ((J n : ℝ) * ℓ / T n)
          + (5 * (1 + rate_hi * (Rtt_max + t0)) * ℓ * C_lvl) / T n := fun n => by
      have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      dsimp only [K_ub]; field_simp [hTn_ne]; ring
    simp_rw [hrew]
    simpa only [mul_one, add_zero] using
      (tendsto_const_nhds.mul hJ_ratio).add (tendsto_const_nhds.div_atTop hT_tendsto)
  exact ⟨hT_tendsto, hJ_tendsto, hJ_ratio, hlim_ratio, hlim_blk, hlim_K⟩

/-- Shared Stage-2 + Stage-3 finiteness, expectation lower bound, and limit on
the deterministic grid `(J₀, J₁, J, T, nBlk)` for any `wM_loc ≥ 0`. -/
private theorem coded_stage23_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u wM wM_loc C_cap C_lvl ℓ : ℝ} {M : ℕ}
    {Msg : Type} (σ : Solution H R Msg)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM)
    (hC : 0 ≤ C_lvl) (hCcap : 0 ≤ C_cap) (hℓ : 0 < ℓ) (hM : 1 ≤ M)
    (hℓ_rtt : ∀ r : Fin R, m.host r ≠ m.sender → ℓ ≤ f.roundTrip m.sender (m.host r))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0P : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h : H, |d.offset h| ≤ f.offsetRange))
    {J₀ : ℕ} {J₁ J : ℕ → ℕ} {T : ℕ → ℝ} {nBlk : Fin R → ℕ → ℕ}
    (hJ₀J₁ : ∀ n, J₀ ≤ J₁ n) (hJ₁J : ∀ n, J₁ n ≤ J n)
    (hJ₀_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J₀ : ℝ) * ℓ)
    (hJ₁_J : ∀ n r, (J₁ n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + Real.exp m.clockTolerance / m.rate < (J n : ℝ) * ℓ)
    (hJT : ∀ n r, ((J n + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + Real.exp m.clockTolerance / m.rate < T n)
    (hT_pos : ∀ n, 1 < T n)
    (hlim_ratio : Tendsto (fun n => ((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n) atTop (𝓝 1))
    (hlim_blk : ∀ r : Fin R, Tendsto (fun n => (nBlk r n : ℝ) / T n) atTop
      (𝓝 (m.rate * Real.exp (-m.clockTolerance)
        / (m.devBlockSize (some (m.device r)) : ℝ)))) :
    let t0 := allStartMax m f hR
    let Rtt_max := maxHostRtt m f
    let K_ub : ℕ → ℝ := fun n =>
      1 + m.rate * Real.exp m.clockTolerance * ((J n : ℝ) * ℓ + Rtt_max + t0)
    let capR : ℕ → ℝ≥0∞ := fun n =>
      ENNReal.ofReal (C_lvl * (T n + t0) + (J n : ℝ) * C_cap
        + ((J₁ n - J₀ : ℕ) : ℝ) * ℓ * C_lvl)
    let stage23Obs : ℕ → Ω → ℝ≥0∞ := fun n ω =>
      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r n) (D ω)
        else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
          J₀ (J₁ n) (J n) (capR n) (D ω)) / ENNReal.ofReal (T n)
    let lhs23 : ℕ → ℝ≥0∞ := fun n =>
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if m.host r = m.sender then
          ENNReal.ofReal ((nBlk r n : ℝ) / T n)
            * (ENNReal.ofReal wM_loc * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                rxSampleMissProb m f r
                  (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))
        else
          ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
            * remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r
    (∀ n, lhs23 n ≤ (∫⁻ ω, stage23Obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n))
      ∧ Tendsto lhs23 atTop
          (𝓝 ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
            else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)) := by
  classical
  intro t0 Rtt_max K_ub capR stage23Obs lhs23
  have hm := hD.aemeasurable
  have hs23_int_ge : ∀ n, lhs23 n
      ≤ (∫⁻ ω, stage23Obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) := by
    intro n
    have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
    have hTn_ne : ENNReal.ofReal (T n) ≠ 0 := (ENNReal.ofReal_pos.mpr hTn0).ne'
    have hdiv_eq : ∫⁻ ω, stage23Obs n ω ∂P
        = ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ∫⁻ ω, (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r n) (D ω)
              else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
                J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P) / ENNReal.ofReal (T n) := by
      dsimp only [stage23Obs]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hTn_ne),
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
        lintegral_finsetSum' _ fun r _ => by
          by_cases hr : m.host r = m.sender
          · simp_rw [ite_eq_left hr]
            exact (measurable_localHorizonObs m f wM_loc r (nBlk r n)).comp_aemeasurable hm
          · simp_rw [ite_eq_right hr]
            exact (measurable_remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl
              ℓ M r hSm hGm J₀ (J₁ n) (J n) (capR n)).comp_aemeasurable hm]
    rw [hdiv_eq]
    have hper_r : ∀ r : Fin R,
        (if m.host r = m.sender then
          ENNReal.ofReal ((nBlk r n : ℝ) / T n)
            * (ENNReal.ofReal wM_loc * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
                rxSampleMissProb m f r
                  (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))
         else
          ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
            * remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
        ≤ (∫⁻ ω, (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r n) (D ω)
            else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
              J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P) / ENNReal.ofReal (T n)
          + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) := by
      intro r
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr]; simp_rw [ite_eq_left hr]
        rw [local_horizon_expectation hD wM_loc r (nBlk r n),
          ENNReal.ofReal_div_of_pos hTn0, ENNReal.ofReal_natCast]
        refine le_trans ?_ le_self_add
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact le_of_eq (by ring)
      · rw [ite_eq_right hr]; simp_rw [ite_eq_right hr]
        have hrem := remote_horizon_lower hex hR hD σ lookahead c hu0 hu1 hwM
          c.discontinuities.coe_nonneg hC hCcap hℓ hM hr (hℓ_rtt r hr) hframes
          hSm hGm hNm hN0P hNok (hJ₀J₁ n) (hJ₁J n) hJ₀_lo (hJ₁_J n r) (hJT n r)
        dsimp only at hrem
        have hKub_le : ENNReal.ofReal (5 * (1 + m.rate * Real.exp m.clockTolerance
              * ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + t0)) * ℓ * C_lvl)
            ≤ ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
          have h2 : 0 ≤ m.rate * Real.exp m.clockTolerance :=
            mul_nonneg m.rate_pos.le (Real.exp_pos _).le
          have h3 : 0 ≤ ℓ * C_lvl := mul_nonneg hℓ.le hC
          have h4 : 1 + m.rate * Real.exp m.clockTolerance
              * ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + t0) ≤ K_ub n := by
            dsimp only [K_ub]; nlinarith
          have h5 : (5 * (1 + m.rate * Real.exp m.clockTolerance
              * ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + t0))) * (ℓ * C_lvl)
              ≤ (5 * K_ub n) * (ℓ * C_lvl) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) h3
          linarith
        have hdiv := ENNReal.div_le_div_right (hrem.trans (add_le_add le_rfl hKub_le))
          (ENNReal.ofReal (T n))
        rw [ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hTn0] at hdiv
        refine le_trans ?_ hdiv
        rw [ENNReal.ofReal_div_of_pos hTn0, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    calc lhs23 n
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ((∫⁻ ω, (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r n) (D ω)
              else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
                J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P) / ENNReal.ofReal (T n)
              + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) :=
          mul_le_mul_right (Finset.sum_le_sum fun r _ => hper_r r) _
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add, ← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞),
            ENNReal.inv_mul_cancel hRne hRtop, one_mul]
          congr 1; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, mul_assoc]
  have hrx_fin : ∀ r : Fin R, ENNReal.ofReal wM_loc
      * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
          rxSampleMissProb m f r
            (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) ≠ ⊤ := fun r => by
    have hprob1 : ∀ j : ℕ, rxSampleMissProb m f r
        (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) ≤ 1 := fun j => by
      have _ := f.deviceJitterLaw_prob (some (m.device r))
      have _ := f.hostPauseLength_prob (m.host r)
      have _ : IsProbabilityMeasure (GenerativeWorld.cellsLaw
          (Real.toNNReal (f.hostPauseRate (m.host r))) (f.hostPauseLength (m.host r))) := by
        unfold GenerativeWorld.cellsLaw; infer_instance
      calc _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(f.deviceJitterLaw (some (m.device r))) :=
            lintegral_mono fun _ => prob_le_one
        _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
    have hsum_fin : ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
        rxSampleMissProb m f r
          (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top (m.devBlockSize (some (m.device r))))
        ((Finset.sum_le_sum fun j _ => hprob1 j).trans_eq (by simp))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_fin
  have hrem_fin : ∀ r : Fin R,
      remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r ≠ ⊤ := fun r => by
    unfold remoteLevelFloorDisc
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr]; simp
    · rw [ite_eq_right hr]; dsimp only
      have _ : IsProbabilityMeasure
          (betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r))) :=
        isProbabilityMeasureBeta (m.pairShape_pos _ _) (m.pairShape_pos _ _)
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal C_lvl) ENNReal.ofReal_ne_top ?_
      calc _ ≤ ∫⁻ _, ENNReal.ofReal C_lvl
                ∂(betaMeasure (m.pairShape m.sender (m.host r))
                  (m.pairShape m.sender (m.host r))) := by
            refine lintegral_mono fun x => ?_
            have h3 := v3Disc_le_cap (wM := wM) (wD := c.discontinuities) (C_cap := C_cap)
              m f c hC hℓ.le hu0 hu1 M r (x * f.roundTrip m.sender (m.host r))
            have h2 := (v2Disc_le_v3Disc m f c wM c.discontinuities u C_cap C_lvl ℓ M r _).trans h3
            have h1 := (v1Disc_le_v2Disc m f c wM c.discontinuities u C_cap C_lvl ℓ M r _).trans h2
            calc _ ≤ ENNReal.ofReal (1 - hostClearProb m f r) * ENNReal.ofReal C_lvl
                    + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
                        * ENNReal.ofReal C_lvl
                    + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
                        * ENNReal.ofReal C_lvl :=
                  add_le_add (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _))
                    (mul_le_mul_right h3 _)
              _ = (ENNReal.ofReal (1 - hostClearProb m f r)
                    + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
                    + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r))
                    * ENNReal.ofReal C_lvl := by ring
              _ = ENNReal.ofReal C_lvl := by
                  have hpH0 := (hostClearProb_pos m f r).le
                  have hpH1 := hostClearProb_le_one m f r
                  have hpL0 := (linkIdleProb_pos m f r).le
                  have hpL1 := linkIdleProb_le_one m f r
                  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hpH1)
                        (mul_nonneg hpH0 (sub_nonneg.mpr hpL1)),
                    ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hpH1)
                        (mul_nonneg hpH0 (sub_nonneg.mpr hpL1)))
                      (mul_nonneg hpH0 hpL0),
                    show (1 - hostClearProb m f r) + hostClearProb m f r * (1 - linkIdleProb m f r)
                      + hostClearProb m f r * linkIdleProb m f r = 1 by ring,
                    ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal C_lvl := by rw [lintegral_const, measure_univ, mul_one]
  have hlhs23_lim : Tendsto lhs23 atTop
      (𝓝 ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
         else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r))) := by
    refine ENNReal.Tendsto.const_mul ?_
      (Or.inr (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')))
    refine tendsto_finsetSum Finset.univ fun r _ => ?_
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]
      have h1 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp (hlim_blk r))
        (Or.inr (hrx_fin r))
      have hlim_eq : ENNReal.ofReal (m.rate * Real.exp (-m.clockTolerance)
            / (m.devBlockSize (some (m.device r)) : ℝ))
          * (ENNReal.ofReal wM_loc * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
              rxSampleMissProb m f r
                (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))
          = ENNReal.ofReal wM_loc * rxXrunRateLower m f r := by
        unfold rxXrunRateLower; ring
      rw [← hlim_eq]
      exact h1.congr fun _ => rfl
    · simp_rw [ite_eq_right hr]
      have h1 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp hlim_ratio)
        (Or.inr (hrem_fin r))
      rw [ENNReal.ofReal_one, one_mul] at h1
      exact h1.congr fun _ => rfl
  exact ⟨hs23_int_ge, hlhs23_lim⟩

private theorem coded_stage23_uniform_bound [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hR : 0 < R)
    {c : Weights} {u wM wM_loc C_cap C_lvl ℓ : ℝ} {M : ℕ}
    (hwM_loc : 0 ≤ wM_loc) (hC : 0 ≤ C_lvl) (hCcap : 0 ≤ C_cap) (hℓ : 0 < ℓ)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    {J₀ J₁ J : ℕ} {T : ℝ} {nBlk : Fin R → ℕ}
    (hJ₁J : J₁ ≤ J) (hJ_le_T : (J : ℝ) * ℓ ≤ T) (hT_gt1 : 1 < T)
    (hnBlk_le : ∀ r, allStartMax m f hR
        + ((nBlk r * m.devBlockSize (some (m.device r)) : ℕ) : ℝ)
            / (m.rate * Real.exp (-m.clockTolerance)) ≤ T)
    (d : Draw H R) :
    let t0 := allStartMax m f hR
    let ρ_lo := m.rate * Real.exp (-m.clockTolerance)
    let capR : ℝ≥0∞ := ENNReal.ofReal (C_lvl * (T + t0) + (J : ℝ) * C_cap
      + ((J₁ - J₀ : ℕ) : ℝ) * ℓ * C_lvl)
    let M_23 : ℝ := C_lvl * (2 + t0) + C_cap / ℓ + wM_loc * ρ_lo + 1
    ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r) d
      else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
        J₀ J₁ J capR d) / ENNReal.ofReal T
      ≤ ENNReal.ofReal M_23 := by
  intro t0 ρ_lo capR M_23
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hT0 : 0 < T := zero_lt_one.trans hT_gt1
  have hJ_div : (J : ℝ) ≤ T / ℓ := (le_div_iff₀ hℓ).mpr hJ_le_T
  have hJ1_le : ((J₁ - J₀ : ℕ) : ℝ) * ℓ ≤ T := by
    have h1 : ((J₁ - J₀ : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show J₁ - J₀ ≤ J by omega)
    nlinarith
  have hcap_le : capR ≤ ENNReal.ofReal (M_23 * T) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (J : ℝ) * C_cap ≤ (C_cap / ℓ) * T := by
      have := mul_le_mul_of_nonneg_right hJ_div hCcap
      linarith [show T / ℓ * C_cap = C_cap / ℓ * T by ring]
    have h1t : T + t0 ≤ (1 + t0) * T := by nlinarith
    have h2 : C_lvl * (T + t0) ≤ C_lvl * (1 + t0) * T :=
      (mul_le_mul_of_nonneg_left h1t hC).trans_eq (by ring)
    have h3 : 0 ≤ wM_loc * ρ_lo * T := by positivity
    dsimp only [M_23]; nlinarith
  have hloc_le : ∀ r, localHorizonObs m f wM_loc r (nBlk r) d ≤ ENNReal.ofReal (M_23 * T) :=
    fun r => by
      refine (localHorizonObs_le_cap m f wM_loc r (nBlk r) d).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hwM_loc]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ((nBlk r * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) ≤ ρ_lo * T := by
        have h := hnBlk_le r
        have hdiv : ((nBlk r * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo ≤ T := by
          linarith
        exact ((div_le_iff₀ hρlo).mp hdiv).trans_eq (by ring)
      rw [Nat.cast_mul] at h1
      have h2 : wM_loc * ((nBlk r : ℝ) * (m.devBlockSize (some (m.device r)) : ℝ))
          ≤ wM_loc * ρ_lo * T := by nlinarith [hwM_loc]
      have h3 : 0 ≤ (C_lvl * (2 + t0) + C_cap / ℓ + 1) * T := by positivity
      dsimp only [M_23]; linarith
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hT0).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by dsimp only [M_23]; positivity)]
  calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (M_23 * T) :=
        mul_le_mul_right (Finset.sum_le_sum fun r _ => by
          split_ifs
          · exact hloc_le r
          · exact (min_le_right _ _).trans hcap_le) _
    _ = ENNReal.ofReal (M_23 * T) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]

private theorem coded_joint_level_lower_fixed_grid [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    {wM C_cap C_lvl ℓ : ℝ} {M : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM)
    (hC : 0 ≤ C_lvl) (hCcap : 0 ≤ C_cap) (hℓ : 0 < ℓ) (hM : 1 ≤ M)
    (hℓ_rtt : ∀ r : Fin R, m.host r ≠ m.sender → ℓ ≤ f.roundTrip m.sender (m.host r))
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_budget : wM + (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
        * C_lvl / m.rate + ℓ * C_lvl ≤ (c.missed : ℝ)) :
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then (c.missed : ℝ≥0∞) * rxXrunRateLower m f r
         else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
        + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
  classical
  set σ := τ.toUncoded lookahead
  have hframes := τ.toUncoded_carriesFramesOn lookahead hτ.carriesFrames
  obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_of_coded hτ hex
  have hN0P : P (D ⁻¹' N) = 0 := hN0 Ω P D hD
  have hN_ae : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]
    have hset : {ω | ¬ D ω ∉ N} = D ⁻¹' N := by ext ω; simp
    rw [hset]; exact hN0P
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set ρ_lo := m.rate * Real.exp (-m.clockTolerance)
  set Rtt_max := maxHostRtt m f
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have hBposR : ∀ r : Fin R, (0 : ℝ) < (m.devBlockSize (some (m.device r)) : ℝ) := fun r => by
    exact_mod_cast m.devBlockSize_pos (some (m.device r))
  set J₀ : ℕ := ⌊(t0 + Δ₀) / ℓ⌋₊ + 2
  set padJ : ℕ := ⌊(Rtt_max + Δ₀) / ℓ⌋₊ + 2
  let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
  let J : ℕ → ℕ := fun n => J₁ n + padJ
  let T : ℕ → ℝ := fun n => ((J n + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
  let nBlk : Fin R → ℕ → ℕ := fun r n =>
    ⌊(T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ)⌋₊
  let K_ub : ℕ → ℝ := fun n =>
    1 + m.rate * Real.exp m.clockTolerance * ((J n : ℝ) * ℓ + Rtt_max + t0)
  have hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ := by
    have h1 : (t0 + Δ₀) / ℓ < (J₀ : ℝ) := by
      dsimp only [J₀]; push_cast; linarith [Nat.lt_floor_add_one ((t0 + Δ₀) / ℓ)]
    exact (div_lt_iff₀ hℓ).mp h1
  obtain ⟨hT_tendsto, _, _, hlim_ratio, _, hlim_K⟩ :=
    coded_grid_schedule_limits (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR ⟨0, hR⟩) J₀ padJ M hJ₀_lo ht0_nn hRtt_pos hΔ₀
  have hlim_blk : ∀ r : Fin R, Tendsto (fun n : ℕ => (nBlk r n : ℝ) / T n) atTop
      (𝓝 (ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ))) := fun r =>
    (coded_grid_schedule_limits (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR r) J₀ padJ M hJ₀_lo ht0_nn hRtt_pos hΔ₀).2.2.2.2.1
  have hJ₁_J : ∀ n r, (J₁ n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + Δ₀ < (J n : ℝ) * ℓ := by
    intro n r
    have h1 : (Rtt_max + Δ₀) / ℓ < (padJ : ℝ) := by
      dsimp only [padJ]; push_cast; linarith [Nat.lt_floor_add_one ((Rtt_max + Δ₀) / ℓ)]
    have h2 : Rtt_max + Δ₀ < (padJ : ℝ) * ℓ := (div_lt_iff₀ hℓ).mp h1
    have h3 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    dsimp only [J]; push_cast; nlinarith
  have hJT : ∀ n r, ((J n + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + Δ₀ < T n := by
    intro n r
    have h3 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    dsimp only [T]; linarith
  have hT_gt_t0 : ∀ n, t0 + 1 < T n := fun n => by
    have hJ0_le : (J₀ : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show J₀ ≤ J n + M by dsimp only [J, J₁]; omega)) hℓ.le
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by linarith [hT_gt_t0 n]
  have hnBlk_le : ∀ n r, t0 + ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ)
      / ρ_lo ≤ T n := fun n r => by
    have hfl : (nBlk r n : ℝ) ≤ (T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ) :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith [hT_gt_t0 n]) hρlo.le) (hBposR r).le)
    have hmul : (nBlk r n : ℝ) * (m.devBlockSize (some (m.device r)) : ℝ) ≤ (T n - t0) * ρ_lo :=
      (le_div_iff₀ (hBposR r)).mp hfl
    have hdiv : ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo ≤ T n - t0 := by
      rw [Nat.cast_mul]; exact (div_le_iff₀ hρlo).mpr hmul
    linarith
  let capR : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (C_lvl * (T n + t0) + (J n : ℝ) * C_cap + ((J₁ n - J₀ : ℕ) : ℝ) * ℓ * C_lvl)
  let obs : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then localHorizonObs m f (c.missed : ℝ) r (nBlk r n) (D ω)
      else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
        J₀ (J₁ n) (J n) (capR n) (D ω)) / ENNReal.ofReal (T n)
  set M_bd : ℝ := C_lvl * (2 + t0) + C_cap / ℓ + (c.missed : ℝ) * ρ_lo + 1
  have hM_bound : ∀ n ω, obs n ω ≤ ENNReal.ofReal M_bd := fun n ω => by
    have hJ_le_T : (J n : ℝ) * ℓ ≤ T n := by
      have h1 : (J n : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M) hℓ.le
      dsimp only [T]; linarith
    exact coded_stage23_uniform_bound hR c.missed.coe_nonneg hC hCcap hℓ
      (show J₁ n ≤ J n by dsimp only [J]; omega) hJ_le_T (hT_pos n) (hnBlk_le n) (D ω)
  have hcost_ae : ∀ᵐ ω ∂P, ∀ n, obs n ω
      ≤ (world ω).accruedCost (σ.plays (world ω) lookahead) c (T n) / ENNReal.ofReal (T n)
        + ENNReal.ofReal ((bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) / T n) := by
    filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
    have hs := hD.shaped ω
    have hw_eq : world ω = drawWorld m f hex (D ω) hd := (hB ω).eq_drawWorld hex hd
    have hok := hNok (D ω) hd hs hNotN
    let costNum : ℝ → ℝ≥0∞ := fun t =>
      (c.latency : ℝ≥0∞)
          * (world ω).accruedFrames ((world ω).latencyCost (σ.plays (world ω) lookahead)) t
        + (c.tracking : ℝ≥0∞)
          * (world ω).accruedFrames ((world ω).trackingCost (σ.plays (world ω) lookahead)) t
        + (c.missed : ℝ≥0∞)
          * (world ω).accruedOutputs
              (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
        + (c.discontinuities : ℝ≥0∞)
          * (world ω).accruedOutputs
              (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
    have hpt : ∀ n, obs n ω ≤ costNum (T n) / ENNReal.ofReal (T n)
        + ENNReal.ofReal ((bridgeRateErr m c C_lvl u * (T n + t0)
            + bridgeConst m c C_lvl u) / T n) := by
      intro n
      have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
      set w := drawWorld m f hex (D ω) hd
      set plays := σ.plays w lookahead
      have hper_r : ∀ r : Fin R,
          (if m.host r = m.sender then localHorizonObs m f (c.missed : ℝ) r (nBlk r n) (D ω)
           else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
             J₀ (J₁ n) (J n) (capR n) (D ω))
          ≤ (c.latency : ℝ≥0∞) * (∑' m', if w.source.capture m' < T n then
                w.latencyAt plays r m'
                  * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
            + (c.tracking : ℝ≥0∞) * (∑' m', if w.source.capture m' < T n then
                w.trackingAt plays r m'
                  * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
            + (c.missed : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T n then
                (missedAt (plays r) k : ℝ≥0∞) else 0)
            + (c.discontinuities : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T n then
                (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T n + t0)
                + bridgeConst m c C_lvl u) := by
        intro r
        by_cases hr : m.host r = m.sender
        · rw [ite_eq_left hr]
          have hloc := localHorizonObs_le_accrued (wM_loc := (c.missed : ℝ)) hex hR hd hs σ
            lookahead (hok.2.2.2 (m.host r)) (hnBlk_le n r)
          rw [ENNReal.ofReal_coe_nnreal] at hloc
          exact hloc.trans (le_add_right (le_add_right le_add_self))
        · rw [ite_eq_right hr]
          have hrem := remoteHorizonObs_le_accrued (C_cap := C_cap) hex hR hd hs σ lookahead c
            hu0 hu1 hC hℓ hM hr hpos hframes (hok.1 r) hok.2.1 (hok.2.2.1 r) hok.2.2.2
            (show J₀ ≤ J₁ n by dsimp only [J₁]; omega) (show J₁ n ≤ J n by dsimp only [J]; omega)
            hJ₀_lo (hJT n r) hwM_budget le_rfl hwM (capR n)
          dsimp only at hrem
          refine hrem.trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add
            (mul_nonneg (bridgeRateErr_nonneg m c hC) (by linarith))
            (bridgeConst_nonneg m c hC hu1)]
      have hR_sum : ∑ r : Fin R,
            (if m.host r = m.sender then localHorizonObs m f (c.missed : ℝ) r (nBlk r n) (D ω)
             else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
               J₀ (J₁ n) (J n) (capR n) (D ω))
          ≤ (c.latency : ℝ≥0∞) * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
                w.latencyAt plays r m'
                  * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
            + (c.tracking : ℝ≥0∞) * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
                w.trackingAt plays r m'
                  * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
            + (c.missed : ℝ≥0∞) * (∑ r : Fin R, ∑' k, if (w.speaker r).out k < T n then
                (missedAt (plays r) k : ℝ≥0∞) else 0)
            + (c.discontinuities : ℝ≥0∞) * (∑ r : Fin R, ∑' k, if (w.speaker r).out k < T n then
                (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
            + (R : ℝ≥0∞) * ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T n + t0)
                + bridgeConst m c C_lvl u) := by
        calc _ ≤ ∑ r : Fin R, _ := Finset.sum_le_sum fun r _ => hper_r r
          _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hlat_eq : (R : ℝ≥0∞)⁻¹ * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
            w.latencyAt plays r m'
              * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
          = w.accruedFrames (w.latencyCost plays) (T n) := by
        unfold World.accruedFrames World.latencyCost
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
          ← ENNReal.tsum_mul_left]
        congr 1; funext m'
        by_cases hc : w.source.capture m' < T n
        · simp only [ite_eq_left hc, ← Finset.sum_mul, mul_assoc]
        · simp [ite_eq_right hc]
      have htrk_eq : (R : ℝ≥0∞)⁻¹ * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
            w.trackingAt plays r m'
              * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
          = w.accruedFrames (w.trackingCost plays) (T n) := by
        unfold World.accruedFrames World.trackingCost
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
          ← ENNReal.tsum_mul_left]
        congr 1; funext m'
        by_cases hc : w.source.capture m' < T n
        · simp only [ite_eq_left hc, ← Finset.sum_mul, mul_assoc]
        · simp [ite_eq_right hc]
      have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
      have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      dsimp only [obs, costNum]
      rw [hw_eq]
      calc _ ≤ ((R : ℝ≥0∞)⁻¹ * _) / ENNReal.ofReal (T n) :=
            ENNReal.div_le_div_right (mul_le_mul_right hR_sum _) _
        _ = _ := by
            rw [mul_add, mul_add, mul_add, mul_add, ← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞),
              ENNReal.inv_mul_cancel hRne hRtop, one_mul,
              mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.latency : ℝ≥0∞), hlat_eq,
              mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.tracking : ℝ≥0∞), htrk_eq,
              mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.missed : ℝ≥0∞),
              mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.discontinuities : ℝ≥0∞),
              ENNReal.add_div, ENNReal.ofReal_div_of_pos hTn0]
            rfl
    have hpart : ∀ t, costNum t
        ≤ (world ω).accruedCost (σ.plays (world ω) lookahead) c t := fun t => by
      dsimp only [costNum]
      unfold World.accruedCost
      exact add_le_add
        (add_le_add ((add_le_add le_add_self le_rfl).trans le_self_add) le_rfl) le_rfl
    exact fun n => (hpt n).trans (add_le_add (ENNReal.div_le_div_right (hpart _) _) le_rfl)
  have herr_lim : Tendsto (fun n => ENNReal.ofReal ((bridgeRateErr m c C_lvl u * (T n + t0)
        + bridgeConst m c C_lvl u) / T n)) atTop
      (𝓝 (ENNReal.ofReal (bridgeRateErr m c C_lvl u))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hrew : ∀ n, (bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) / T n
        = bridgeRateErr m c C_lvl u
          + (bridgeRateErr m c C_lvl u * t0 + bridgeConst m c C_lvl u) / T n := fun n => by
      have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      field_simp [hne]; ring
    simp_rw [hrew]
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hT_tendsto)
  obtain ⟨hs23_int_ge, hlhs23_lim⟩ := coded_stage23_lower_bound (wM_loc := (c.missed : ℝ))
    hD hex hR σ hu0 hu1 hwM hC hCcap hℓ hM hℓ_rtt hframes hSm hGm hNm hN0P hNok
    (fun n => by dsimp only [J₁]; omega) (fun n => by dsimp only [J]; omega)
    hJ₀_lo hJ₁_J hJT hT_pos hlim_ratio hlim_blk
  have _ := hD.prob
  have hrf := σ.limsup_lintegral_le_leastExpectedCost (c := c) hT_tendsto
    (M := ENNReal.ofReal M_bd) ENNReal.ofReal_ne_top hM_bound hcost_ae
  rw [herr_lim.limsup_eq, τ.toUncoded_leastExpectedCost_eq] at hrf
  have hlhs_eq : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then (c.missed : ℝ≥0∞) * rxXrunRateLower m f r
         else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
      = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then ENNReal.ofReal (c.missed : ℝ) * rxXrunRateLower m f r
         else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r) := by
    simp only [ENNReal.ofReal_coe_nnreal]
  rw [hlhs_eq]
  calc _ = limsup _ atTop := hlhs23_lim.limsup_eq.symm
    _ ≤ limsup (fun n => (∫⁻ ω, obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n))
          atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hs23_int_ge)
          (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
          (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    _ ≤ limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
          + limsup (fun n => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        coded_limsup_add_le _ _
    _ = limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
          + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
        have h5 : 5 * (m.rate * Real.exp m.clockTolerance) * ℓ * C_lvl
            = 5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl := by ring
        rw [hlim_K.limsup_eq, h5]
    _ ≤ _ := add_le_add hrf le_rfl

/-- **Stage-2 + Local-Stage-3 joint level-disturbance lower bound for every
`CodedCompared` solution:** lifts `Compared.joint_level_lower_bound` from
uncoded `Solution` to erasure-coded `CodedSolution`. -/
theorem CodedCompared.joint_level_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeight m c C_lvl u) :
    jointLevelAndRxFloor m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
  classical
  obtain ⟨D, hD, hB⟩ := hW
  set wM₀ := effMissedWeight m c C_lvl u
  have hα_bound : ∀ α : ℝ, 0 < α → α < 1 →
      ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl
        ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
    intro α hα0 hα1
    set minRtt : ℝ :=
      Finset.univ.inf' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (fun r => f.roundTrip m.sender (m.host r))
    have hminRtt_pos : 0 < minRtt := by
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf'
        (⟨⟨0, hR⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin R)).Nonempty)
        (fun r => f.roundTrip m.sender (m.host r))
      change minRtt = f.roundTrip m.sender (m.host r) at hr
      rw [hr]; exact f.roundTrip_pos _ _
    have hminRtt_le : ∀ r : Fin R, minRtt ≤ f.roundTrip m.sender (m.host r) := fun r =>
      Finset.inf'_le (fun r' => f.roundTrip m.sender (m.host r')) (Finset.mem_univ r)
    set gap : ℝ := (1 - α) * wM₀
    have hgap_pos : 0 < gap := mul_pos (sub_pos.mpr hα1) hwM_pos
    set ℓ₀ : ℝ := min minRtt (gap / (C_lvl + 1))
    have hℓ₀_pos : 0 < ℓ₀ := lt_min hminRtt_pos (div_pos hgap_pos (by linarith))
    let ℓ : ℕ → ℝ := fun n => ℓ₀ / ((n : ℝ) + 1)
    let M : ℕ → ℕ := fun n => (n + 1) * (n + 1) + 1
    let C : ℕ → ℝ := fun n => (n : ℝ)
    have hℓ_pos : ∀ n, 0 < ℓ n := fun n => div_pos hℓ₀_pos (by positivity)
    have hℓ_le_ℓ₀ : ∀ n, ℓ n ≤ ℓ₀ := fun n =>
      div_le_self hℓ₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hℓ_lim : Tendsto ℓ atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat ℓ₀ |>.comp (tendsto_add_atTop_nat 1)).congr
        fun n => by simp only [Function.comp_apply, ℓ, Nat.cast_add, Nat.cast_one]
    have hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop := by
      have hrew : ∀ n : ℕ, ((M n - 1 : ℕ) : ℝ) * ℓ n = ((n : ℝ) + 1) * ℓ₀ := fun n => by
        have h1 : M n - 1 = (n + 1) * (n + 1) := by dsimp only [M]; omega
        rw [h1]; dsimp only [ℓ]; push_cast
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      simp_rw [hrew]
      exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hℓ₀_pos
    have hC_lim : Tendsto C atTop atTop := tendsto_natCast_atTop_atTop
    have hgrid : ∀ n : ℕ,
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then (c.missed : ℝ≥0∞) * rxXrunRateLower m f r
             else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl
               (ℓ n) (M n) r)
          ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl) := by
      intro n
      have hℓ_rtt : ∀ r : Fin R, m.host r ≠ m.sender → ℓ n ≤ f.roundTrip m.sender (m.host r) :=
        fun r _ => (hℓ_le_ℓ₀ n).trans ((min_le_left _ _).trans (hminRtt_le r))
      have hℓC : ℓ n * C_lvl ≤ gap := by
        have h1 : ℓ n ≤ gap / (C_lvl + 1) := (hℓ_le_ℓ₀ n).trans (min_le_right _ _)
        have h2 : ℓ n * (C_lvl + 1) ≤ gap := (le_div_iff₀ (by linarith)).mp h1
        nlinarith [hℓ_pos n]
      have hbud : α * wM₀ + (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
            * C_lvl / m.rate + ℓ n * C_lvl ≤ (c.missed : ℝ) := by
        dsimp only [wM₀, effMissedWeight, gap] at hℓC ⊢; linarith
      exact coded_joint_level_lower_fixed_grid hD hB hex hR hτ hu0 hu1
        (mul_nonneg hα0.le hwM_pos.le) hC (Nat.cast_nonneg n) (hℓ_pos n)
        (by dsimp only [M]; omega) hℓ_rtt hpos hbud
    have hlim_err : Tendsto (fun n : ℕ =>
          τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl))
        atTop (𝓝 (τ.leastExpectedCost P world lookahead c
          + ENNReal.ofReal (bridgeRateErr m c C_lvl u))) := by
      have h0 : Tendsto (fun n : ℕ =>
            ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl))
          atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have hrew : ∀ n, 5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl
            = (5 * m.rate * Real.exp m.clockTolerance * C_lvl) * ℓ n := fun _ => by ring
        simp_rw [hrew]
        simpa using tendsto_const_nhds.mul hℓ_lim
      simpa only [add_zero] using tendsto_const_nhds.add h0
    have hliminf_lhs : jointLevelAndRxFloor m f c (α * wM₀) (c.missed : ℝ) u C_lvl
        ≤ liminf (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then (c.missed : ℝ≥0∞) * rxXrunRateLower m f r
             else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl
               (ℓ n) (M n) r)) atTop := by
      unfold jointLevelAndRxFloor
      refine le_trans ?_ (coded_const_mul_liminf_le _ _)
      refine mul_le_mul_right ?_ _
      have hsum_liminf : ∀ (s : Finset (Fin R)) (g : Fin R → ℕ → ℝ≥0∞),
          ∑ r ∈ s, liminf (fun n => g r n) atTop ≤ liminf (fun n => ∑ r ∈ s, g r n) atTop := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons]; simp_rw [Finset.sum_cons]
          exact (add_le_add le_rfl ih).trans (coded_add_liminf_le _ _)
      refine le_trans ?_ (hsum_liminf Finset.univ _)
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr]; simp_rw [ite_eq_left hr]
        rw [ENNReal.ofReal_coe_nnreal, Filter.liminf_const]
      · rw [ite_eq_right hr]; simp_rw [ite_eq_right hr]
        exact liminf_remoteLevelFloorDisc_ge m f c (mul_nonneg hα0.le hwM_pos.le)
          c.discontinuities.coe_nonneg hu0 hu1 hC hpos (fun n => (hℓ_pos n).le)
          hℓ_lim hRM_lim hC_lim r
    have hscale : ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl
        ≤ jointLevelAndRxFloor m f c (α * wM₀) (c.missed : ℝ) u C_lvl := by
      unfold jointLevelAndRxFloor
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr, ite_eq_left hr]
        have hαle1 : ENNReal.ofReal α ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα1.le
        exact (mul_le_mul_left hαle1 _).trans_eq (one_mul _)
      · rw [ite_eq_right hr, ite_eq_right hr]
        exact mul_remoteLevelFloor_le m f c hα0.le hα1.le c.discontinuities.coe_nonneg hu1 r
    calc ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl
        ≤ jointLevelAndRxFloor m f c (α * wM₀) (c.missed : ℝ) u C_lvl := hscale
      _ ≤ liminf (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then (c.missed : ℝ≥0∞) * rxXrunRateLower m f r
             else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl
               (ℓ n) (M n) r)) atTop := hliminf_lhs
      _ ≤ liminf (fun n => τ.leastExpectedCost P world lookahead c
            + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl)) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hgrid)
            (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
            (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
      _ = τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) :=
          hlim_err.liminf_eq
  let αseq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hα_lim : Tendsto (fun k => ENNReal.ofReal (αseq k)) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  rcases eq_or_ne (jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl) ⊤ with htop | hfin
  · have hhalf := hα_bound (1 / 2) (by norm_num) (by norm_num)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at hhalf
    rw [htop]; exact hhalf
  · have hlim_lhs : Tendsto (fun k => ENNReal.ofReal (αseq k)
          * jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl)
        atTop (𝓝 (jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl)) := by
      simpa only [one_mul] using ENNReal.Tendsto.mul_const hα_lim (Or.inr hfin)
    refine le_of_tendsto hlim_lhs (Eventually.of_forall fun k => ?_)
    have hk0 : 0 < αseq k := by
      dsimp only [αseq]
      have h1 : 1 / ((k : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hk1 : αseq k < 1 := by
      dsimp only [αseq]
      have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    exact hα_bound (αseq k) hk0 hk1

/-- **Uncapped joint level-disturbance lower bound for `CodedCompared`.** -/
theorem CodedCompared.joint_level_lower_bound_uncapped [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeight m c C_lvl u)
    (hcap : ∀ r : Fin R, m.host r ≠ m.sender →
      ∀ δ ∈ Set.Ioo (0 : ℝ) (f.roundTrip m.sender (m.host r)),
        v3Uncapped m f c (effMissedWeight m c C_lvl u) c.discontinuities u r δ
          ≤ ENNReal.ofReal C_lvl) :
    jointLevelAndRxFloorUncapped m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u
      ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
  have heq : jointLevelAndRxFloor m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u C_lvl
      = jointLevelAndRxFloorUncapped m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u := by
    unfold jointLevelAndRxFloor jointLevelAndRxFloorUncapped
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]
      exact remoteLevelFloor_eq_uncapped_of_le m f c (hcap r hr)
  rw [← heq]
  exact hτ.joint_level_lower_bound hW hex hR hu0 hu1 hC hpos hwM_pos

/-- Fiberwise `liminf` lower bound on `asymHorizonObs / T n` taking only
`hframes : σ.CarriesFramesOn ...` (without requiring `WithinBudget`), used to
lift the true additive end-to-end lower bound to `CodedCompared`. -/
private theorem coded_fiber_asym_horizon_liminf_ge [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u C_lvl ℓ : ℝ} {M : ℕ} {Msg : Type}
    {σ : Solution H R Msg}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hℓ : 0 < ℓ)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hC_sync : 0 < maxSyncFrameCost m f c)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNok : ∀ d : Draw H R, (hd : d.Regular f) → d.Shaped f → d ∉ N →
      (∀ r k, σ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
      ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    {J : ℕ → ℕ} {T : ℕ → ℝ}
    (hT_eq : ∀ n, T n = ((J n + M : ℕ) : ℝ) * ℓ + maxHostRtt m f
        + Real.exp m.clockTolerance / m.rate + 1)
    (hT_pos : ∀ n, 0 < T n) (hT_tendsto : Tendsto T atTop atTop)
    (hJ_tendsto : Tendsto (fun n => (J n : ℝ)) atTop atTop)
    (hJ_ratio : Tendsto (fun n => (J n : ℝ) * ℓ / T n) atTop (𝓝 1))
    {d : Draw H R} (hr : d.Regular f) (hs : d.Shaped f)
    (hint : ∀ i j t, ∃ k : ℤ, d.jitterCount i j t = (k : ℝ))
    (htxint : ∀ i t, ∃ k : ℤ, d.txJitterCount i t = (k : ℝ))
    (hrxint : ∀ j t, ∃ k : ℤ, d.rxJitterCount j t = (k : ℝ))
    (hZpos : 0 < fiberZ m f d.edgeSplits) (hZfin : fiberZ m f d.edgeSplits < ⊤)
    (hae_good : ∀ᵐ δ ∂(fiberMeasure m f d.edgeSplits),
      d.gaugeShift m f (extendDelta m δ) ∉ N) :
    ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)
      ≤ liminf (fun n => ∫⁻ δ, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
            (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n)
          ∂(fiberMeasure m f d.edgeSplits)) atTop := by
  classical
  have _ := isProbabilityMeasure_fiberMeasure hZpos hZfin
  let s := d.edgeSplits
  let μ := fiberMeasure m f s
  have hs_ioo : ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1 := fun z => hr.split_mem _ _
  set C_sync := maxSyncFrameCost m f c
  set C_tot := e2eLevelCap m f c C_lvl
  set C_loc := localExcessCap m f c u
  set Rtt_max := maxHostRtt m f
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hCloc_nn : 0 ≤ C_loc := localExcessCap_nonneg m f c hu1
  have hsyncW_div : syncMissWeight m f c u / (R : ℝ) = 2 * syncMissCoeff u * C_sync * Δ₀ := by
    unfold syncMissWeight; dsimp only [C_sync, Δ₀]
    field_simp [hRpos.ne', m.rate_pos.ne']
  have hsyncW_ge24 : 24 * C_sync * Δ₀ ≤ syncMissWeight m f c u / (R : ℝ) := by
    rw [hsyncW_div]
    have h12 := syncMissCoeff_ge_12 u
    have : 0 ≤ C_sync * Δ₀ := by positivity
    nlinarith
  have hshiftM_eq : ∀ δ,
      d.gaugeShiftM m f (extendDelta m δ) = d.gaugeShift m f (extendDelta m δ) :=
    fun δ => Draw.gaugeShiftM_eq_gaugeShift hs _
  let H_stall : Set (NonSender m → ℝ) :=
    shiftBox m f ∩ (fun δ => d.gaugeShiftM m f (extendDelta m δ)) ⁻¹' StallSet S
  let Q : Set (NonSender m → ℝ) := shiftBox m f \ H_stall
  have hHm : MeasurableSet H_stall :=
    (measurableSet_shiftBox m f).inter
      ((measurableSet_stallSet hSm).preimage (coded_measurable_gaugeShiftM_ext_at m f d))
  have hQm : MeasurableSet Q := (measurableSet_shiftBox m f).diff hHm
  set α := (μ H_stall).toReal
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  let U_feas : Set (NonSender m → ℝ) :=
    {δ | ∀ z : Edge H, shiftEdgeSplits m f s δ z ∈ Set.Ioo (0 : ℝ) 1}
  have hU_meas : MeasurableSet U_feas := by
    have : U_feas = ⋂ z : Edge H,
        (fun δ => shiftEdgeSplits m f s δ z) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
      ext δ; simp [U_feas]
    rw [this]
    exact MeasurableSet.iInter fun z => measurableSet_Ioo.preimage
      (measurable_const.add
        (((measurable_extendDelta m _).sub (measurable_extendDelta m _)).div_const _))
  have hU_ae : ∀ᵐ δ ∂μ, δ ∈ U_feas := by
    rw [ae_iff]
    change (fiberZ m f s)⁻¹ * (volume.withDensity (fiberWeight m f s)) U_feasᶜ = 0
    rw [withDensity_apply _ hU_meas.compl]
    have h0 : ∫⁻ δ in U_feasᶜ, fiberWeight m f s δ ∂volume = 0 :=
      setLIntegral_eq_zero hU_meas.compl fun δ hδ => by
        simp only [Set.mem_compl_iff, U_feas, Set.mem_ofPred_eq, not_forall] at hδ
        obtain ⟨z, hz⟩ := hδ
        exact fiberWeight_eq_zero_of_notMem_Ioo hz
    rw [h0, mul_zero]
  have hbox_meas : μ (shiftBox m f) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (measurableSet_shiftBox m f)
    rw [fiberMeasure_compl_shiftBox hs_ioo, add_zero, measure_univ] at h1
    exact h1
  have hQH_disj : Disjoint Q H_stall := disjoint_sdiff_self_left
  have hQH_union : Q ∪ H_stall = shiftBox m f := Set.sdiff_union_of_subset Set.inter_subset_left
  have hμQ_add : μ Q + μ H_stall = 1 := by
    rw [← measure_union hQH_disj hHm, hQH_union, hbox_meas]
  have hμQ_real : (μ Q).toReal = 1 - α := by
    have h1 := congrArg ENNReal.toReal hμQ_add
    rw [ENNReal.toReal_add (measure_ne_top μ Q) (measure_ne_top μ H_stall),
      ENNReal.toReal_one] at h1
    linarith
  have hsplit_all : ∀ δ ∈ U_feas,
      ∀ i j, d.split i j + (extendDelta m δ j - extendDelta m δ i) / f.roundTrip i j
        ∈ Set.Ioo (0 : ℝ) 1 := fun δ hδ =>
    (shiftEdgeSplits_mem_Ioo_iff hs.split_swap (fun i => hr.split_mem i i) δ).mp hδ
  have hhr_δ : ∀ δ ∈ U_feas, (d.gaugeShift m f (extendDelta m δ)).Regular f :=
    fun δ hδ => hr.gaugeShift (extendDelta m δ) (hsplit_all δ hδ)
  have hhs_δ : ∀ δ ∈ U_feas, (d.gaugeShift m f (extendDelta m δ)).Shaped f :=
    fun δ hδ => hs.gaugeShift (extendDelta m δ) (hsplit_all δ hδ)
  set w := drawWorld m f hex d hr
  have hworld_eq : ∀ δ (hδ : δ ∈ U_feas),
      drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδ)
        = w.shiftHosts (extendDelta m δ)
            (hnet_of_gaugeShift hex hr (extendDelta m δ) fun i j => (hsplit_all δ hδ i j).1) :=
    fun δ hδ => drawWorld_gaugeShift hex hr (extendDelta m δ) (extendDelta_sender m δ)
      (hsplit_all δ hδ) (fun i j => hint i j _) (fun i => htxint i _) (fun j => hrxint j _)
  have hobs_meas : ∀ n, Measurable fun δ : NonSender m → ℝ =>
      asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (d.gaugeShift m f (extendDelta m δ))
        / ENNReal.ofReal (T n) := fun n => by
    have heq : (fun δ => asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
          (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n))
        = fun δ => asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
          (d.gaugeShiftM m f (extendDelta m δ)) / ENNReal.ofReal (T n) :=
      funext fun δ => by rw [hshiftM_eq δ]
    rw [heq]
    exact ((measurable_asymHorizonObs m f c u C_lvl ℓ hSm hGm (J n) (T n)).comp
      (coded_measurable_gaugeShiftM_ext_at m f d)).div_const _
  have hH_liminf : ENNReal.ofReal (24 * α * C_sync)
      ≤ liminf (fun n => ∫⁻ δ in H_stall,
          asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (d.gaugeShift m f (extendDelta m δ))
            / ENNReal.ofReal (T n) ∂μ) atTop := by
    have hpt_stall : ∀ᵐ δ ∂(μ.restrict H_stall),
        ENNReal.ofReal (24 * C_sync)
          ≤ liminf (fun n => asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
              (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n)) atTop := by
      refine ((ae_restrict_mem hHm).and (ae_restrict_of_ae hU_ae)).mono fun δ ⟨hδH, hδU⟩ => ?_
      set d' := d.gaugeShift m f (extendDelta m δ)
      have hd' : d'.Regular f := hhr_δ δ hδU
      have hst : d' ∈ StallSet S := by dsimp only [d']; rw [← hshiftM_eq δ]; exact hδH.2
      obtain ⟨r₀, K₀, hK₀⟩ := hst
      have hout_d' : ∀ k, d'.outAt f r₀ k = d.outAt f r₀ k + extendDelta m δ (m.host r₀) :=
        fun k => by
          change ((drawWorld m f hex d' hd').speaker r₀).out k = _
          rw [hworld_eq δ hδU]; rfl
      have hδ_abs : |extendDelta m δ (m.host r₀)| ≤ Rtt_max :=
        abs_extendDelta_le_maxHostRtt hδH.1 (m.host r₀)
      let C_off : ℝ := |d.outAt f r₀ 0| + Rtt_max + (K₀ : ℝ) * Δ₀
      have hpt_n : ∀ n,
          ENNReal.ofReal (24 * C_sync * ((J n : ℝ) * ℓ - C_off) / T n)
            ≤ asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) d' / ENNReal.ofReal (T n) := by
        intro n
        have hTn0 : 0 < T n := hT_pos n
        rw [ENNReal.ofReal_div_of_pos hTn0]
        refine ENNReal.div_le_div_right ?_ _
        set K_r := outSampleFromM m f d' r₀ ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r₀))
        have hK_ge : (J n : ℝ) * ℓ - (|d.outAt f r₀ 0| + Rtt_max) ≤ (K_r : ℝ) * Δ₀ := by
          have h1 : (J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r₀) ≤ d'.outAt f r₀ K_r :=
            le_outAt_outSampleFromM hd' r₀ _
          have h2 : d'.outAt f r₀ K_r - d'.outAt f r₀ 0 ≤ (K_r : ℝ) * Δ₀ := by
            have htele : d'.outAt f r₀ K_r - d'.outAt f r₀ 0
                = ∑ k ∈ Finset.range K_r, (d'.outAt f r₀ (k + 1) - d'.outAt f r₀ k) :=
              (Finset.sum_range_sub (d'.outAt f r₀) K_r).symm
            rw [htele]
            calc _ ≤ ∑ _k ∈ Finset.range K_r, Δ₀ :=
                  Finset.sum_le_sum fun k _ => (hd'.outAt_succ_sub_bounds r₀ k).2
              _ = (K_r : ℝ) * Δ₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have h3 : d'.outAt f r₀ 0 ≤ |d.outAt f r₀ 0| + Rtt_max := by
            rw [hout_d' 0]
            linarith [le_abs_self (d.outAt f r₀ 0), le_abs_self (extendDelta m δ (m.host r₀))]
          linarith [f.roundTrip_pos m.sender (m.host r₀)]
        have hmiss_ge : ((K_r : ℝ) - (K₀ : ℝ)) ≤ (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by
          rcases le_or_gt K_r K₀ with hle | hgt
          · have h1 : (K_r : ℝ) - (K₀ : ℝ) ≤ 0 := by
              have : (K_r : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hle
              linarith
            exact h1.trans (Nat.cast_nonneg _)
          · have hnat : K_r - K₀ ≤ missedBefore (playsSG S G d' r₀) K_r := by
              unfold missedBefore
              have hsub : Finset.Ico K₀ K_r ⊆ Finset.range K_r := fun k hk =>
                Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
              calc K_r - K₀ = ∑ _k ∈ Finset.Ico K₀ K_r, 1 := by simp [Nat.card_Ico]
                _ ≤ ∑ k ∈ Finset.Ico K₀ K_r, missedAt (playsSG S G d' r₀) k :=
                    Finset.sum_le_sum fun k hk => by
                      have hge : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
                      have hnone : playsSG S G d' r₀ k = none := by simp [playsSG, hK₀ k hge]
                      rw [missedAt_of_none hnone]
                _ ≤ ∑ k ∈ Finset.range K_r, missedAt (playsSG S G d' r₀) k :=
                    Finset.sum_le_sum_of_subset hsub
            have hcast : ((K_r - K₀ : ℕ) : ℝ) ≤ (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by
              exact_mod_cast hnat
            rwa [Nat.cast_sub hgt.le] at hcast
        have hmiss_bound : ENNReal.ofReal (24 * C_sync * ((J n : ℝ) * ℓ - C_off))
            ≤ ENNReal.ofReal (syncMissWeight m f c u)
                * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r
                    (fun d₁ => outSampleFromM m f d₁ r
                      ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d') := by
          have h1 : 24 * C_sync * ((J n : ℝ) * ℓ - C_off)
              ≤ (syncMissWeight m f c u / (R : ℝ))
                  * (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by
            have h2 : (J n : ℝ) * ℓ - C_off ≤ ((K_r : ℝ) - (K₀ : ℝ)) * Δ₀ := by
              dsimp only [C_off]; linarith
            have h3 : ((K_r : ℝ) - (K₀ : ℝ)) * Δ₀
                ≤ (missedBefore (playsSG S G d' r₀) K_r : ℝ) * Δ₀ :=
              mul_le_mul_of_nonneg_right hmiss_ge hΔ₀.le
            calc 24 * C_sync * ((J n : ℝ) * ℓ - C_off)
                ≤ 24 * C_sync * ((missedBefore (playsSG S G d' r₀) K_r : ℝ) * Δ₀) :=
                  mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
              _ = (24 * C_sync * Δ₀) * (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by ring
              _ ≤ (syncMissWeight m f c u / (R : ℝ))
                    * (missedBefore (playsSG S G d' r₀) K_r : ℝ) :=
                  mul_le_mul_of_nonneg_right hsyncW_ge24 (Nat.cast_nonneg _)
          have hRinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
          have hsingle : (missedBefore (playsSG S G d' r₀) K_r : ℝ≥0∞)
              ≤ ∑ r : Fin R, missedSumSG S G r
                  (fun d₁ => outSampleFromM m f d₁ r
                    ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d' := by
            rw [← missedSumSG_eq_missedBefore S G r₀
              (fun d₁ => outSampleFromM m f d₁ r₀
                ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r₀))) d']
            exact Finset.single_le_sum
              (f := fun r : Fin R => missedSumSG S G r
                (fun d₁ => outSampleFromM m f d₁ r
                  ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d')
              (fun _ _ => zero_le) (Finset.mem_univ r₀)
          calc ENNReal.ofReal (24 * C_sync * ((J n : ℝ) * ℓ - C_off))
              ≤ ENNReal.ofReal ((syncMissWeight m f c u / (R : ℝ))
                  * (missedBefore (playsSG S G d' r₀) K_r : ℝ)) := ENNReal.ofReal_le_ofReal h1
            _ = ENNReal.ofReal (syncMissWeight m f c u * (1 / (R : ℝ)))
                  * (missedBefore (playsSG S G d' r₀) K_r : ℝ≥0∞) := by
                rw [ENNReal.ofReal_mul (div_nonneg (syncMissWeight_nonneg m f c u) hRpos.le),
                  ENNReal.ofReal_natCast, div_eq_mul_one_div]
            _ = ENNReal.ofReal (syncMissWeight m f c u)
                  * ((R : ℝ≥0∞)⁻¹ * (missedBefore (playsSG S G d' r₀) K_r : ℝ≥0∞)) := by
                rw [ENNReal.ofReal_mul (syncMissWeight_nonneg m f c u), ← hRinv, mul_assoc]
            _ ≤ _ := mul_le_mul_right (mul_le_mul_right hsingle _) _
        have hcap_ge : ENNReal.ofReal (24 * C_sync * ((J n : ℝ) * ℓ - C_off))
            ≤ ENNReal.ofReal (asymObsRateCap m f c u * T n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hJ_le_T : (J n : ℝ) * ℓ ≤ T n := by
            have h1 : (J n : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M) hℓ.le
            rw [hT_eq n]; linarith
          have hCoff_nn : 0 ≤ C_off := by
            dsimp only [C_off]
            linarith [abs_nonneg (d.outAt f r₀ 0), mul_nonneg (Nat.cast_nonneg K₀) hΔ₀.le]
          have h24_le : 24 * C_sync ≤ asymObsRateCap m f c u := by
            unfold asymObsRateCap; dsimp only [C_sync]; linarith [hCloc_nn]
          nlinarith [hTn0]
        unfold asymHorizonObs
        exact le_min (hmiss_bound.trans le_add_self) hcap_ge
      have hlim : Tendsto (fun n => ENNReal.ofReal (24 * C_sync * ((J n : ℝ) * ℓ - C_off) / T n))
          atTop (𝓝 (ENNReal.ofReal (24 * C_sync))) := by
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have hrew : ∀ n, 24 * C_sync * ((J n : ℝ) * ℓ - C_off) / T n
            = (24 * C_sync) * ((J n : ℝ) * ℓ / T n) - (24 * C_sync * C_off) / T n := fun n => by
          have hne : T n ≠ 0 := (hT_pos n).ne'
          field_simp [hne]
        simp_rw [hrew]
        simpa only [mul_one, sub_zero] using
          (tendsto_const_nhds.mul hJ_ratio).sub (tendsto_const_nhds.div_atTop hT_tendsto)
      rw [← hlim.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall hpt_n)
        (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
        (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
    calc ENNReal.ofReal (24 * α * C_sync)
        = ENNReal.ofReal (24 * C_sync) * μ H_stall := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ H_stall),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [α]; ring
      _ = ∫⁻ _ in H_stall, ENNReal.ofReal (24 * C_sync) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ δ in H_stall, liminf (fun n => asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
            (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n)) atTop ∂μ :=
          lintegral_mono_ae hpt_stall
      _ ≤ _ := lintegral_liminf_le hobs_meas
  have hbar_le : bayesAsymRiskAt m f (syncWeights c) s ≤ C_sync :=
    bayesAsymRiskAt_le_maxAsymFrameCost hs_ioo hZpos hZfin (syncWeights c) hR
  by_cases hH_suff : 1 / 2 ≤ α ∨ bayesAsymRiskAt m f (syncWeights c) s ≤ 2 * α * C_sync
  · have h1 : bayesAsymRiskAt m f (syncWeights c) s ≤ 24 * α * C_sync := by
      rcases hH_suff with hα_big | hbar_small <;> nlinarith
    exact (ENNReal.ofReal_le_ofReal h1).trans (hH_liminf.trans
      (Filter.liminf_le_liminf (Eventually.of_forall fun n => setLIntegral_le_lintegral H_stall _)
        (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
        (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))))
  · push Not at hH_suff
    obtain ⟨hα_lt, hbar_gt⟩ := hH_suff
    have hμQ_pos : 0 < μ Q := by
      by_contra h0
      have hQ0 : μ Q = 0 := le_antisymm (not_lt.mp h0) zero_le
      rw [hQ0, ENNReal.toReal_zero] at hμQ_real
      linarith
    have hQ_good_ae : ∀ᵐ δ ∂(μ.restrict Q),
        δ ∈ U_feas ∧ d.gaugeShift m f (extendDelta m δ) ∉ N :=
      ae_restrict_of_ae (hU_ae.and hae_good)
    have hne_Q : ∃ δ₀ ∈ Q, δ₀ ∈ U_feas ∧ d.gaugeShift m f (extendDelta m δ₀) ∉ N := by
      have hsub : ∀ᵐ δ ∂(μ.restrict Q),
          δ ∈ Q ∧ δ ∈ U_feas ∧ d.gaugeShift m f (extendDelta m δ) ∉ N :=
        (ae_restrict_mem hQm).and hQ_good_ae
      by_contra hno; push Not at hno; rw [ae_iff] at hsub
      have huniv : {δ | ¬ (δ ∈ Q ∧ δ ∈ U_feas
          ∧ d.gaugeShift m f (extendDelta m δ) ∉ N)} = Set.univ := by
        ext δ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rintro ⟨h1, h2, h3⟩; exact h3 (hno δ h1 h2)
      rw [huniv, Measure.restrict_apply_univ] at hsub
      exact hμQ_pos.ne' hsub
    obtain ⟨δ₀, hδ₀Q, hδ₀U, hδ₀N⟩ := hne_Q
    have hprog_of_Q : ∀ δ (hδQ : δ ∈ Q) (hδU : δ ∈ U_feas)
        (hδN : d.gaugeShift m f (extendDelta m δ) ∉ N),
        ∀ T_ev : Time, ∃ step,
          T_ev < σ.eventTime
            (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδU))
            lookahead step := by
      intro δ hδQ hδU hδN
      by_contra hno
      push Not at hno
      obtain ⟨T₀, hT₀⟩ := hno
      set d' := d.gaugeShift m f (extendDelta m δ)
      have hd' := hhr_δ δ hδU
      set wδ := drawWorld m f hex d' hd'
      let r₀ : Fin R := ⟨0, hR⟩
      obtain ⟨b₀, hb₀⟩ := hd'.asked_unbounded hex r₀ T₀
      have hstall : d' ∈ StallSet S := by
        refine ⟨r₀, (wδ.speaker r₀).first b₀, fun k hk => ?_⟩
        have hnone : σ.plays wδ lookahead r₀ k = none :=
          σ.plays_eq_none_of_stalled wδ lookahead hT₀ r₀ hb₀ hk
        have hsg := (hNok d' hd' (hhs_δ δ hδU) hδN).1 r₀ k
        rw [hnone] at hsg
        intro hSk; simp [playsSG, hSk] at hsg
      exact hδQ.2 ⟨hδQ.1, by simp only [Set.mem_preimage, hshiftM_eq δ]; exact hstall⟩
    set d₀ := d.gaugeShift m f (extendDelta m δ₀)
    have hd₀ := hhr_δ δ₀ hδ₀U
    set w₀ := drawWorld m f hex d₀ hd₀
    set p := playsSG S G d₀
    have hplays_δ₀ : ∀ r k, σ.plays w₀ lookahead r k = p r k :=
      (hNok d₀ hd₀ (hhs_δ δ₀ hδ₀U) hδ₀N).1
    have hstep_δ₀ : σ.WithinStep w₀ lookahead u := (hNok d₀ hd₀ (hhs_δ δ₀ hδ₀U) hδ₀N).2
    have hprog₀ := hprog_of_Q δ₀ hδ₀Q hδ₀U hδ₀N
    have hplays_eq : ∀ δ (hδQ : δ ∈ Q) (hδU : δ ∈ U_feas)
        (hδN : d.gaugeShift m f (extendDelta m δ) ∉ N),
        playsSG S G (d.gaugeShift m f (extendDelta m δ)) = p := by
      intro δ hδQ hδU hδN
      set d' := d.gaugeShift m f (extendDelta m δ)
      have hd' := hhr_δ δ hδU
      set wδ := drawWorld m f hex d' hd'
      have hprog_δ := hprog_of_Q δ hδQ hδU hδN
      have hw0_eq := hworld_eq δ₀ hδ₀U
      have hwδ_eq := hworld_eq δ hδU
      have hcomp := World.shiftHosts_shiftHosts w (extendDelta m δ₀) (extendDelta m δ)
        (hnet_of_gaugeShift hex hr (extendDelta m δ₀) fun i j => (hsplit_all δ₀ hδ₀U i j).1)
        (hnet_of_gaugeShift hex hr (extendDelta m δ) fun i j => (hsplit_all δ hδU i j).1)
      have hnet_rel : ∀ i j t q a, w₀.network.deliver i j t q = some a →
          t + (extendDelta m δ i - extendDelta m δ₀ i)
            < w₀.network.reach i j t q + (extendDelta m δ j - extendDelta m δ₀ j) := by
        intro i j t q a ha
        dsimp only [w₀] at ha ⊢
        rw [hw0_eq] at ha ⊢
        simp only [World.shiftHosts, Option.map_eq_some_iff] at ha ⊢
        obtain ⟨a₀, ha₀, rfl⟩ := ha
        have h1 := hnet_of_gaugeShift hex hr (extendDelta m δ)
          (fun i j => (hsplit_all δ hδU i j).1) i j (t - extendDelta m δ₀ i) q a₀ ha₀
        linarith
      have hrel : wδ = w₀.shiftHosts
          (fun h => extendDelta m δ h - extendDelta m δ₀ h) hnet_rel := by
        have hsh_congr : ∀ {w₁ w₂ : World H R} (hw : w₁ = w₂) (Δ' : H → ℝ) h1 h2,
            w₁.shiftHosts Δ' h1 = w₂.shiftHosts Δ' h2 := by
          rintro _ _ rfl _ _ _; rfl
        exact (hwδ_eq.trans hcomp.symm).trans (hsh_congr hw0_eq.symm _ _ _)
      have hΔs : extendDelta m δ w₀.sender - extendDelta m δ₀ w₀.sender = 0 := by
        have hsnd : w₀.sender = m.sender := rfl
        rw [hsnd, extendDelta_sender, extendDelta_sender, sub_self]
      have hprog' : ∀ T_ev : Time, ∃ step,
          T_ev < σ.eventTime (w₀.shiftHosts
            (fun h => extendDelta m δ h - extendDelta m δ₀ h) hnet_rel) lookahead step := by
        rw [← hrel]; exact hprog_δ
      have hsh := σ.plays_shiftHosts w₀ lookahead
        (fun h => extendDelta m δ h - extendDelta m δ₀ h) hΔs hnet_rel hprog₀ hprog'
      rw [← hrel] at hsh
      funext r k
      rw [← (hNok d' hd' (hhs_δ δ hδU) hδN).1 r k, hsh, hplays_δ₀ r k]
    let outMax : ℝ := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (fun r => |d.outAt f r 0|)
    have houtMax_ge : ∀ r : Fin R, |d.outAt f r 0| ≤ outMax :=
      fun r => Finset.le_sup' (fun r => |d.outAt f r 0|) (Finset.mem_univ r)
    have hev_n : ∀ᶠ n : ℕ in atTop,
        outMax + 2 * Rtt_max < (J n : ℝ) * ℓ ∧ |d.captureAt f 0| + Δ₀ < T n
          ∧ outMax + 2 * Rtt_max < T n :=
      ((hJ_tendsto.atTop_mul_const hℓ).eventually (eventually_gt_atTop _)).and
        ((hT_tendsto.eventually (eventually_gt_atTop _)).and
          (hT_tendsto.eventually (eventually_gt_atTop _)))
    set L_thr := max (levelThreshold c m.targetLatency C_tot)
      (levelThreshold c m.targetLatency C_loc + 2 * Δ₀)
    let Const_d : ℝ := ∑ r : Fin R, 2 * C_sync * (Δ₀ * (firstFrames (p r) : ℝ) + L_thr
      + 4 * Rtt_max + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀
      + |d.outAt f r 0| + |d.captureAt f 0|)
    have hQ_per_n : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
            * (1 - d.captureAt f 0 / T n))
          ≤ (∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ)
            + ENNReal.ofReal (Const_d / T n) := by
      filter_upwards [hev_n] with n ⟨hJn_lo, hTn_cap, hTn_out⟩
      have hTn0 : 0 < T n := hT_pos n
      let F_cap := Nat.find (hr.capture_unbounded (T n))
      let K_min : Fin R → ℕ := fun r => outSampleFromM m f d r ((J n : ℝ) * ℓ - Rtt_max)
      let M_tot : ℝ≥0∞ := ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ))
        * ∑ r : Fin R, (missedBefore (p r) (K_min r) : ℝ≥0∞)
      have hΔcap_nn : ∀ i, 0 ≤ d.captureAt f (i + 1) - d.captureAt f i := fun i => by
        linarith [(hr.captureAt_succ_sub_bounds i).1,
          div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
      by_cases hM_big : ENNReal.ofReal (24 * C_sync * T n) ≤ M_tot
      · have hpt_big : ∀ᵐ δ ∂(μ.restrict Q),
            ENNReal.ofReal (24 * C_sync)
              ≤ asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                  (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) := by
          refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
          set d' := d.gaugeShift m f (extendDelta m δ)
          have hd' := hhr_δ δ hδU
          have hp_d' := hplays_eq δ hδQ hδU hδN
          have hK_le : ∀ r, K_min r
              ≤ outSampleFromM m f d' r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)) := by
            intro r; by_contra hgt
            have hlt := not_le.mp hgt
            have h1 := outAt_lt_of_lt_outSampleFromM hr r _ hlt
            have h2 := le_outAt_outSampleFromM hd' r
              ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
            have hout_d' : d'.outAt f r (outSampleFromM m f d' r
                  ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)))
                = d.outAt f r (outSampleFromM m f d' r
                    ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)))
                  + extendDelta m δ (m.host r) := by
              change ((drawWorld m f hex d' hd').speaker r).out _ = _
              rw [hworld_eq δ hδU]; rfl
            rw [hout_d'] at h2
            have h3 : extendDelta m δ (m.host r) ≤ Rtt_max :=
              (le_abs_self _).trans (abs_extendDelta_le_maxHostRtt hδQ.1 (m.host r))
            linarith [f.roundTrip_pos m.sender (m.host r)]
          have hmiss_ge : M_tot ≤ ENNReal.ofReal (syncMissWeight m f c u)
              * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r
                  (fun d₁ => outSampleFromM m f d₁ r
                    ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d') := by
            have hRinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
            have hcoeff : ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ))
                = ENNReal.ofReal (syncMissWeight m f c u) * (R : ℝ≥0∞)⁻¹ := by
              rw [div_eq_mul_one_div, ENNReal.ofReal_mul (syncMissWeight_nonneg m f c u), hRinv]
            dsimp only [M_tot]
            rw [hcoeff, mul_assoc]
            refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _) _
            rw [missedSumSG_eq_missedBefore, hp_d']
            exact_mod_cast missedBefore_mono (p r) (hK_le r)
          have hcap_ge : ENNReal.ofReal (24 * C_sync * T n)
              ≤ ENNReal.ofReal (asymObsRateCap m f c u * T n) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have : 24 * C_sync ≤ asymObsRateCap m f c u := by
              unfold asymObsRateCap; dsimp only [C_sync]; linarith [hCloc_nn]
            nlinarith [hTn0]
          rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hTn0).ne')
            (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)]
          unfold asymHorizonObs
          exact le_min ((hM_big.trans hmiss_ge).trans le_add_self) hcap_ge
        have hQ_ge : ENNReal.ofReal ((1 - α) * (24 * C_sync))
            ≤ ∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ := by
          calc ENNReal.ofReal ((1 - α) * (24 * C_sync))
              = ENNReal.ofReal (24 * C_sync) * μ Q := by
                rw [← ENNReal.ofReal_toReal (measure_ne_top μ Q), hμQ_real,
                  ← ENNReal.ofReal_mul (by positivity), mul_comm]
            _ = ∫⁻ _ in Q, ENNReal.ofReal (24 * C_sync) ∂μ := (setLIntegral_const _ _).symm
            _ ≤ _ := lintegral_mono_ae hpt_big
        have h1 : (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
            * (1 - d.captureAt f 0 / T n) ≤ (1 - α) * (24 * C_sync) := by
          have hfrac : 1 - d.captureAt f 0 / T n ≤ 2 := by
            have h1' : -d.captureAt f 0 / T n ≤ 1 := by
              rw [div_le_one hTn0]; linarith [neg_le_abs (d.captureAt f 0)]
            linarith [show -d.captureAt f 0 / T n = -(d.captureAt f 0 / T n) by ring]
          have hbar_sub : bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync ≤ C_sync := by
            nlinarith
          nlinarith [hbar_gt]
        exact (ENNReal.ofReal_le_ofReal h1).trans (hQ_ge.trans le_self_add)
      · have hM_lt : M_tot ≤ ENNReal.ofReal (24 * C_sync * T n) := (not_le.mp hM_big).le
        let K_r : Fin R → Draw H R → ℕ := fun r d₁ =>
          outSampleFromM m f d₁ r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
        let B_obs : (NonSender m → ℝ) → ℝ≥0∞ := fun δ =>
          (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then
              localFrameLvlSG m f c C_loc S G r (T n) (d.gaugeShift m f (extendDelta m δ))
             else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r)
               (d.gaugeShift m f (extendDelta m δ)))
        have hA_meas : Measurable fun δ : NonSender m → ℝ =>
            frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ)) := by
          have heq : (fun δ => frameCapSyncSG m f c S G (T n)
                (d.gaugeShift m f (extendDelta m δ)))
              = fun δ => frameCapSyncSG m f c S G (T n)
                (d.gaugeShiftM m f (extendDelta m δ)) :=
            funext fun δ => by rw [hshiftM_eq δ]
          rw [heq]
          exact (measurable_frameCapSyncSG m f c hSm hGm (T n)).comp
            (coded_measurable_gaugeShiftM_ext_at m f d)
        have hunclip : ∀ᵐ δ ∂(μ.restrict Q),
            frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ)) + B_obs δ + M_tot
              ≤ asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                  (d.gaugeShift m f (extendDelta m δ)) := by
          refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
          set d' := d.gaugeShift m f (extendDelta m δ)
          have hd' := hhr_δ δ hδU
          have hp_d' := hplays_eq δ hδQ hδU hδN
          have hcap_d' : ∀ i, d'.captureAt f i = d.captureAt f i := fun i => by
            change (drawWorld m f hex d' hd').source.capture i = _
            rw [hworld_eq δ hδU]; rfl
          have hout_d' : ∀ r k, d'.outAt f r k = d.outAt f r k + extendDelta m δ (m.host r) :=
            fun r k => by
              change ((drawWorld m f hex d' hd').speaker r).out k = _
              rw [hworld_eq δ hδU]; rfl
          have hmiss_ge : M_tot ≤ ENNReal.ofReal (syncMissWeight m f c u)
              * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d') := by
            have hRinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
            have hcoeff : ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ))
                = ENNReal.ofReal (syncMissWeight m f c u) * (R : ℝ≥0∞)⁻¹ := by
              rw [div_eq_mul_one_div, ENNReal.ofReal_mul (syncMissWeight_nonneg m f c u), hRinv]
            dsimp only [M_tot]; rw [hcoeff, mul_assoc]
            refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _) _
            rw [missedSumSG_eq_missedBefore, hp_d']
            have hK_le : K_min r ≤ K_r r d' := by
              by_contra hgt; have hlt := not_le.mp hgt
              have h1 := outAt_lt_of_lt_outSampleFromM hr r _ hlt
              have h2 := le_outAt_outSampleFromM hd' r
                ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
              rw [hout_d'] at h2
              have h3 : extendDelta m δ (m.host r) ≤ Rtt_max :=
                (le_abs_self _).trans (abs_extendDelta_le_maxHostRtt hδQ.1 (m.host r))
              linarith [f.roundTrip_pos m.sender (m.host r)]
            exact_mod_cast missedBefore_mono (p r) hK_le
          have hFcap_lt : d.captureAt f F_cap < T n + Δ₀ := by
            have hF0 : F_cap ≠ 0 := by
              intro h0
              have hspec : T n ≤ d.captureAt f 0 := by
                simpa [F_cap, h0] using Nat.find_spec (hr.capture_unbounded (T n))
              linarith [le_abs_self (d.captureAt f 0)]
            have hprev : d.captureAt f (F_cap - 1) < T n :=
              not_le.mp (Nat.find_min (hr.capture_unbounded (T n)) (by omega))
            have hst := (hr.captureAt_succ_sub_bounds (F_cap - 1)).2
            rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hF0)] at hst
            linarith
          have hcap_span : d.captureAt f F_cap - d.captureAt f 0 ≤ 2 * T n := by
            linarith [neg_le_abs (d.captureAt f 0)]
          have hA_le : frameCapSyncSG m f c S G (T n) d'
              ≤ ENNReal.ofReal (20 * C_sync * T n) := by
            unfold frameCapSyncSG
            rw [tsum_eq_sum (s := Finset.range F_cap) fun i hi => by
              refine ite_eq_right fun hcond => ?_
              have hge : F_cap ≤ i := not_lt.mp fun hlt => hi (Finset.mem_range.mpr hlt)
              have h1 : T n ≤ d.captureAt f F_cap := Nat.find_spec (hr.capture_unbounded (T n))
              have h2 : d.captureAt f F_cap ≤ d.captureAt f i :=
                (hr.deviceTime_strict none _).monotone
                  (div_le_div_of_nonneg_right (by exact_mod_cast hge) m.rate_pos.le)
              rw [Draw.captureAtM_eq hd', hcap_d'] at hcond
              linarith [hcond.1]]
            calc _ ≤ ∑ i ∈ Finset.range F_cap,
                    ENNReal.ofReal (10 * C_sync)
                      * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  split_ifs
                  · rw [Draw.captureAtM_eq hd', Draw.captureAtM_eq hd', hcap_d', hcap_d']
                    exact mul_le_mul_left (min_le_left _ _) _
                  · exact zero_le
              _ = ENNReal.ofReal (10 * C_sync)
                    * ENNReal.ofReal (d.captureAt f F_cap - d.captureAt f 0) := by
                  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hΔcap_nn i),
                    Finset.sum_range_sub (d.captureAt f)]
              _ ≤ ENNReal.ofReal (10 * C_sync) * ENNReal.ofReal (2 * T n) :=
                  mul_le_mul_right (ENNReal.ofReal_le_ofReal hcap_span) _
              _ = ENNReal.ofReal (20 * C_sync * T n) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          have hB_le : B_obs δ ≤ ENNReal.ofReal (2 * C_loc * T n) := by
            have hper_r : ∀ r : Fin R,
                (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r (T n) d'
                 else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d')
                  ≤ ENNReal.ofReal (2 * C_loc * T n) := by
              intro r
              by_cases hloc : m.host r = m.sender
              · rw [ite_eq_left hloc]; unfold localFrameLvlSG
                rw [tsum_eq_sum (s := Finset.range F_cap) fun i hi => by
                  refine ite_eq_right fun hcond => ?_
                  have hge : F_cap ≤ i := not_lt.mp fun hlt => hi (Finset.mem_range.mpr hlt)
                  have h1 : T n ≤ d.captureAt f F_cap := Nat.find_spec (hr.capture_unbounded (T n))
                  have h2 : d.captureAt f F_cap ≤ d.captureAt f i :=
                    (hr.deviceTime_strict none _).monotone
                      (div_le_div_of_nonneg_right (by exact_mod_cast hge) m.rate_pos.le)
                  rw [Draw.captureAtM_eq hd', hcap_d'] at hcond; linarith [hcond.1]]
                calc _ ≤ ∑ i ∈ Finset.range F_cap,
                        ENNReal.ofReal C_loc
                          * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i) := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      split_ifs
                      · rw [Draw.captureAtM_eq hd', Draw.captureAtM_eq hd', hcap_d', hcap_d']
                        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _
                      · exact zero_le
                  _ = ENNReal.ofReal C_loc
                        * ENNReal.ofReal (d.captureAt f F_cap - d.captureAt f 0) := by
                      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hΔcap_nn i),
                        Finset.sum_range_sub (d.captureAt f)]
                  _ ≤ ENNReal.ofReal C_loc * ENNReal.ofReal (2 * T n) :=
                      mul_le_mul_right (ENNReal.ofReal_le_ofReal hcap_span) _
                  _ = ENNReal.ofReal (2 * C_loc * T n) := by
                      rw [← ENNReal.ofReal_mul hCloc_nn]; congr 1; ring
              · rw [ite_eq_right hloc]; unfold excessLvlSumSG
                rw [tsum_eq_sum (s := Finset.range (K_r r d')) fun k hk =>
                  ite_eq_right fun h => hk (Finset.mem_range.mpr h.1)]
                have hΔo_nn : ∀ k, 0 ≤ d'.outAt f r (k + 1) - d'.outAt f r k := fun k => by
                  linarith [(hd'.outAt_succ_sub_bounds r k).1,
                    div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
                have hout_span : d'.outAt f r (K_r r d') - d'.outAt f r 0 ≤ 2 * T n := by
                  have hδ_abs := abs_extendDelta_le_maxHostRtt hδQ.1 (m.host r)
                  have hout0_lt : d'.outAt f r 0
                      < (J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) := by
                    rw [hout_d' r 0]
                    have h1 := houtMax_ge r
                    linarith [le_abs_self (d.outAt f r 0),
                      le_abs_self (extendDelta m δ (m.host r)),
                      f.roundTrip_pos m.sender (m.host r)]
                  have hKr_lt := (outSampleFromM_bounds hd' r hout0_lt).2.2.2
                  have hJM : (J n : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M) hℓ.le
                  have hRtt_le := le_maxHostRtt m f (m.host r)
                  have h0_lo : -(outMax + Rtt_max) ≤ d'.outAt f r 0 := by
                    rw [hout_d' r 0]
                    have h1 := houtMax_ge r
                    linarith [neg_le_abs (d.outAt f r 0), neg_le_abs (extendDelta m δ (m.host r))]
                  rw [hT_eq n] at hTn_out ⊢
                  linarith
                have hRCsync_le_Cloc : 2 * (R : ℝ) * C_sync ≤ C_loc := by
                  dsimp only [C_loc, localExcessCap]
                  have hexp1 : 1 ≤ Real.exp (2 * m.clockTolerance) :=
                    Real.one_le_exp (by linarith [m.clockTolerance_nonneg])
                  have hinv1 : 1 ≤ 1 / (1 - u) := (one_le_div h1u).mpr (by linarith)
                  have h2R : 0 ≤ 2 * (R : ℝ) * C_sync := by positivity
                  calc 2 * (R : ℝ) * C_sync = (2 * (R : ℝ) * C_sync) * 1 * 1 := by ring
                    _ ≤ (2 * (R : ℝ) * C_sync) * Real.exp (2 * m.clockTolerance)
                          * (1 / (1 - u)) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hexp1 h2R) hinv1 zero_le_one
                          (by positivity)
                    _ = 2 * (R : ℝ) * C_sync * Real.exp (2 * m.clockTolerance) / (1 - u) := by
                        ring
                calc _ ≤ ∑ k ∈ Finset.range (K_r r d'),
                        ENNReal.ofReal ((d'.outAt f r (k + 1) - d'.outAt f r k) * C_loc) := by
                      refine Finset.sum_le_sum fun k _ => ?_
                      split_ifs
                      · rw [Draw.outAtM_eq hd', Draw.outAtM_eq hd']
                        refine ENNReal.ofReal_le_ofReal
                          (mul_le_mul_of_nonneg_left ?_ (hΔo_nn k))
                        have hsub : C_tot - C_lvl = 2 * (R : ℝ) * C_sync := by
                          dsimp only [C_tot, e2eLevelCap]; ring
                        exact max_le (by linarith [min_le_right (levelPenalty c m.targetLatency
                          (d'.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                          (bufAtM m f d' r k (G r k d'))) C_tot]) hCloc_nn
                      · exact zero_le
                  _ = ENNReal.ofReal ((d'.outAt f r (K_r r d') - d'.outAt f r 0) * C_loc) := by
                      rw [← ENNReal.ofReal_sum_of_nonneg
                          (fun k _ => mul_nonneg (hΔo_nn k) hCloc_nn),
                        ← Finset.sum_mul, Finset.sum_range_sub (d'.outAt f r)]
                  _ ≤ ENNReal.ofReal (2 * C_loc * T n) :=
                      ENNReal.ofReal_le_ofReal (by nlinarith [hCloc_nn])
            have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
            have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
            calc B_obs δ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (2 * C_loc * T n) :=
                  mul_le_mul_right (Finset.sum_le_sum fun r _ => hper_r r) _
              _ = ENNReal.ofReal (2 * C_loc * T n) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
          have hsum_le_cap : frameCapSyncSG m f c S G (T n) d' + B_obs δ + M_tot
              ≤ ENNReal.ofReal (asymObsRateCap m f c u * T n) := by
            calc _ ≤ ENNReal.ofReal (20 * C_sync * T n) + ENNReal.ofReal (2 * C_loc * T n)
                    + ENNReal.ofReal (24 * C_sync * T n) :=
                  add_le_add (add_le_add hA_le hB_le) hM_lt
              _ = ENNReal.ofReal ((20 * C_sync * T n + 2 * C_loc * T n) + 24 * C_sync * T n) := by
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                    ← ENNReal.ofReal_add (by positivity) (by positivity)]
              _ ≤ ENNReal.ofReal (asymObsRateCap m f c u * T n) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  unfold asymObsRateCap; dsimp only [C_sync]; nlinarith [hTn0]
          unfold asymHorizonObs
          exact le_min (add_le_add le_rfl hmiss_ge) hsum_le_cap
        let fTerm : ℕ → (NonSender m → ℝ) → ℝ≥0∞ := fun i δ =>
          if ∀ r, PlaysFrame (p r) i then
            min (ENNReal.ofReal (10 * C_sync))
              (ENNReal.ofReal (frameCost (syncWeights c)
                (fun r => ((w.playTime p r i).getD 0 - d.captureAt f i)
                  + extendDelta m δ (m.host r))
                m.targetLatency))
              * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i)
          else 0
        have hfTerm_meas : ∀ i, Measurable (fTerm i) := fun i => by
          dsimp only [fTerm]
          by_cases hall : ∀ r, PlaysFrame (p r) i
          · simp only [ite_eq_left hall]
            have hfc_m : Measurable fun δ : NonSender m → ℝ =>
                frameCost (syncWeights c)
                  (fun r => ((w.playTime p r i).getD 0 - d.captureAt f i)
                    + extendDelta m δ (m.host r))
                  m.targetLatency := by
              unfold frameCost varFin meanFin
              refine (measurable_const.mul ((Finset.measurable_sum Finset.univ fun r _ =>
                (((measurable_const.add (measurable_extendDelta m _)).sub
                  ((Finset.measurable_sum Finset.univ fun r' _ =>
                    measurable_const.add (measurable_extendDelta m _)).div_const _)).pow_const
                  2)).div_const _)).add
                (measurable_const.mul ((((Finset.measurable_sum Finset.univ fun r _ =>
                  measurable_const.add (measurable_extendDelta m _)).div_const _).sub
                  measurable_const).pow_const 2))
            exact (measurable_const.min (ENNReal.measurable_ofReal.comp hfc_m)).mul measurable_const
          · simp only [ite_eq_right hall]; exact measurable_const
        have hA_ge_sum : ∀ᵐ δ ∂(μ.restrict Q),
            ∑ i ∈ Finset.range F_cap, fTerm i δ
              ≤ frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ)) := by
          refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
          set d' := d.gaugeShift m f (extendDelta m δ)
          have hd' := hhr_δ δ hδU
          have hp_d' := hplays_eq δ hδQ hδU hδN
          have hcap_d' : ∀ i, d'.captureAt f i = d.captureAt f i := fun i => by
            change (drawWorld m f hex d' hd').source.capture i = _
            rw [hworld_eq δ hδU]; rfl
          unfold frameCapSyncSG
          refine (Finset.sum_le_sum fun i hi => ?_).trans (sum_le_tsum (Finset.range F_cap))
          have hi_lt : d.captureAt f i < T n :=
            not_le.mp (Nat.find_min (hr.capture_unbounded (T n)) (Finset.mem_range.mp hi))
          dsimp only [fTerm]
          by_cases hall : ∀ r, PlaysFrame (p r) i
          · rw [ite_eq_left hall]
            have hpt_eq : ∀ r, Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i
                = some ((w.playTime p r i).getD 0 + extendDelta m δ (m.host r)) := by
              intro r
              have houtM : d'.outAtM f r = ((drawWorld m f hex d' hd').speaker r).out :=
                funext fun k => Draw.outAtM_eq hd' r k
              rw [houtM, hp_d']
              change (drawWorld m f hex d' hd').playTime p r i = _
              rw [hworld_eq δ hδU, World.playTime_shiftHosts]
              have his : (w.playTime p r i).isSome :=
                (playTime_isSome_iff (w.speaker r).out (p r) i).mpr (hall r)
              obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp his
              rw [ht₀]; rfl
            have his_all : ∀ r, (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).isSome :=
              fun r => by rw [hpt_eq r]; rfl
            have hcap_lt' : d'.captureAtM f i < T n := by
              rw [Draw.captureAtM_eq hd', hcap_d']; exact hi_lt
            rw [ite_eq_left ⟨hcap_lt', his_all⟩, Draw.captureAtM_eq hd', Draw.captureAtM_eq hd',
              hcap_d', hcap_d']
            refine le_of_eq ?_
            congr 4; funext r; rw [hpt_eq r, Option.getD_some]; ring
          · rw [ite_eq_right hall]; exact zero_le
        have hA_int_ge : ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
              * (T n - d.captureAt f 0))
            ≤ (∫⁻ δ in Q, frameCapSyncSG m f c S G (T n)
                (d.gaugeShift m f (extendDelta m δ)) ∂μ)
              + ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                  (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)) := by
          have hper_i : ∀ i : ℕ,
              ENNReal.ofReal (((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                  - C_sync * ∑ r : Fin R, (unplayedAt (p r) i : ℝ))
                  * (d.captureAt f (i + 1) - d.captureAt f i))
                ≤ ∫⁻ δ in Q, fTerm i δ ∂μ := by
            intro i
            dsimp only [fTerm]
            by_cases hall : ∀ r, PlaysFrame (p r) i
            · simp only [ite_eq_left hall]
              have hu0_sum : ∑ r : Fin R, (unplayedAt (p r) i : ℝ) = 0 :=
                Finset.sum_eq_zero fun r _ => by rw [unplayedAt_of (hall r), Nat.cast_zero]
              rw [hu0_sum, mul_zero, sub_zero, ENNReal.ofReal_mul' (hΔcap_nn i),
                lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
              have hdiff_eq : shiftBox m f \ Q = H_stall := by ext δ; simp [Q, H_stall]
              have hfg := fiber_frame_capped_integral_ge hs_ioo hZpos hZfin (syncWeights c)
                hR hQm Set.sdiff_subset (by rw [hdiff_eq]; exact hα_lt)
                (fun r => (w.playTime p r i).getD 0 - d.captureAt f i) m.targetLatency
              rw [hdiff_eq] at hfg
              exact mul_le_mul_left hfg _
            · push Not at hall
              obtain ⟨r₀, hr₀⟩ := hall
              have hge1 : (1 : ℝ) ≤ ∑ r : Fin R, (unplayedAt (p r) i : ℝ) := by
                have h1 : (1 : ℝ) = (unplayedAt (p r₀) i : ℝ) := by
                  rw [unplayedAt_of_not hr₀, Nat.cast_one]
                rw [h1]
                exact Finset.single_le_sum (f := fun r => (unplayedAt (p r) i : ℝ))
                  (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ r₀)
              have hle0 : ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                  - C_sync * ∑ r : Fin R, (unplayedAt (p r) i : ℝ))
                  * (d.captureAt f (i + 1) - d.captureAt f i) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (hΔcap_nn i)
              rw [ENNReal.ofReal_of_nonpos hle0]; exact zero_le
          have hreal_i : (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                * (T n - d.captureAt f 0)
              ≤ (∑ i ∈ Finset.range F_cap,
                  ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                    - C_sync * ∑ r : Fin R, (unplayedAt (p r) i : ℝ))
                    * (d.captureAt f (i + 1) - d.captureAt f i))
                + ∑ r : Fin R, C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i) := by
            have hcap_ge : T n - d.captureAt f 0 ≤ d.captureAt f F_cap - d.captureAt f 0 := by
              linarith [Nat.find_spec (hr.capture_unbounded (T n))]
            have hrew : ∀ i, ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                  - C_sync * ∑ r : Fin R, (unplayedAt (p r) i : ℝ))
                  * (d.captureAt f (i + 1) - d.captureAt f i)
                = (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                    * (d.captureAt f (i + 1) - d.captureAt f i)
                  - C_sync * ∑ r : Fin R,
                      (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i) :=
              fun i => by rw [sub_mul]; congr 1; rw [mul_assoc, Finset.sum_mul]
            simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_range_sub (d.captureAt f)]
            rw [Finset.sum_comm]
            have := mul_le_mul_of_nonneg_left hcap_ge (sub_nonneg.mpr hbar_gt.le)
            linarith
          have hsum_int : ∑ i ∈ Finset.range F_cap, ∫⁻ δ in Q, fTerm i δ ∂μ
              ≤ ∫⁻ δ in Q, frameCapSyncSG m f c S G (T n)
                  (d.gaugeShift m f (extendDelta m δ)) ∂μ := by
            rw [← lintegral_finsetSum _ fun i _ => hfTerm_meas i]
            exact lintegral_mono_ae hA_ge_sum
          calc ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                  * (T n - d.captureAt f 0))
              ≤ ENNReal.ofReal (∑ i ∈ Finset.range F_cap,
                  ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                    - C_sync * ∑ r : Fin R, (unplayedAt (p r) i : ℝ))
                    * (d.captureAt f (i + 1) - d.captureAt f i))
                + ENNReal.ofReal (∑ r : Fin R, C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)) :=
                (ENNReal.ofReal_le_ofReal hreal_i).trans ENNReal.ofReal_add_le
            _ ≤ (∑ i ∈ Finset.range F_cap, ∫⁻ δ in Q, fTerm i δ ∂μ)
                + ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)) :=
                add_le_add ((ofReal_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hper_i i))
                  (ofReal_sum_le _ _)
            _ ≤ _ := add_le_add hsum_int le_rfl
        have hBM_int_ge : ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
              (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))
            ≤ (∫⁻ δ in Q, (B_obs δ + M_tot) ∂μ) + ENNReal.ofReal Const_d := by
          have hpt_BM : ∀ᵐ δ ∂(μ.restrict Q),
              2 * ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                  (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))
                ≤ B_obs δ + M_tot + ENNReal.ofReal Const_d := by
            refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
            have hp_d' := hplays_eq δ hδQ hδU hδN
            have hper_r : ∀ r : Fin R,
                2 * ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))
                  ≤ (R : ℝ≥0∞)⁻¹ * (if m.host r = m.sender then
                        localFrameLvlSG m f c C_loc S G r (T n)
                          (d.gaugeShift m f (extendDelta m δ))
                      else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r)
                        (d.gaugeShift m f (extendDelta m δ)))
                    + ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ))
                        * (missedBefore (p r) (K_min r) : ℝ≥0∞)
                    + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames (p r) : ℝ) + L_thr
                        + 4 * Rtt_max + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀
                        + |d.outAt f r 0| + |d.captureAt f 0|)) := by
              intro r
              have hsp := speaker_unplayed_duration_le hex hR hr σ lookahead c (C_lvl := C_lvl)
                hu0 hu1 hpos hC_sync hframes (S := S) (G := G) (δ₀ := δ₀) (δ := δ) hδQ.1
                (hsplit_all δ₀ hδ₀U) (hsplit_all δ hδU) hint htxint hrxint (r := r) (J := J n)
                (M := M) (hT_eq n) hℓ
                (lt_of_le_of_lt (add_le_add (houtMax_ge r) le_rfl) hJn_lo) hTn_cap
                (hplays_δ₀ r) hstep_δ₀ (congrFun hp_d' r)
              dsimp only at hsp
              refine le_trans ?_ hsp
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul zero_le_two]
              exact le_of_eq (by congr 1; ring)
            calc 2 * ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))
                = ∑ r : Fin R, 2 * ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)) :=
                  Finset.mul_sum _ _ _
              _ ≤ ∑ r : Fin R, _ := Finset.sum_le_sum fun r _ => hper_r r
              _ = B_obs δ + M_tot + ENNReal.ofReal Const_d := by
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
                  congr 1
                  dsimp only [Const_d]
                  rw [ENNReal.ofReal_sum_of_nonneg]
                  intro r _
                  have hL_nn : 0 ≤ L_thr :=
                    (levelThreshold_nonneg c m.targetLatency C_tot).trans (le_max_left _ _)
                  have hM_nn : 0 ≤ (M : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg M) hℓ.le
                  have hff_nn : 0 ≤ Δ₀ * (firstFrames (p r) : ℝ) :=
                    mul_nonneg hΔ₀.le (Nat.cast_nonneg _)
                  have h3u_nn : 0 ≤ (3 / (1 - u)) * Δ₀ := by positivity
                  have hinner : 0 ≤ Δ₀ * (firstFrames (p r) : ℝ) + L_thr + 4 * Rtt_max
                      + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀
                      + |d.outAt f r 0| + |d.captureAt f 0| := by
                    linarith [abs_nonneg (d.outAt f r 0), abs_nonneg (d.captureAt f 0)]
                  exact mul_nonneg (by linarith) hinner
          have h2Q_ge1 : (1 : ℝ≥0∞) ≤ 2 * μ Q := by
            have hQ_ge : ENNReal.ofReal (1 / 2) ≤ μ Q := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top μ Q), hμQ_real]
              exact ENNReal.ofReal_le_ofReal (by linarith)
            calc (1 : ℝ≥0∞) = ENNReal.ofReal (2 * (1 / 2)) := by norm_num
              _ = 2 * ENNReal.ofReal (1 / 2) := by
                  rw [ENNReal.ofReal_mul zero_le_two]; norm_num
              _ ≤ 2 * μ Q := mul_le_mul_right hQ_ge 2
          have hQ_le1 : μ Q ≤ 1 := prob_le_one
          calc ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                  (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))
              = 1 * _ := (one_mul _).symm
            _ ≤ (2 * μ Q) * _ := mul_le_mul_left h2Q_ge1 _
            _ = (2 * ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                  (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))) * μ Q := by
                ring
            _ = ∫⁻ _ in Q, (2 * ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                  (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))) ∂μ :=
                (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ δ in Q, (B_obs δ + M_tot + ENNReal.ofReal Const_d) ∂μ :=
                lintegral_mono_ae hpt_BM
            _ = (∫⁻ δ in Q, (B_obs δ + M_tot) ∂μ) + ENNReal.ofReal Const_d * μ Q := by
                rw [lintegral_add_right _ measurable_const, setLIntegral_const]
            _ ≤ (∫⁻ δ in Q, (B_obs δ + M_tot) ∂μ) + ENNReal.ofReal Const_d :=
                add_le_add le_rfl (by
                  simpa only [mul_one] using mul_le_mul_right hQ_le1 (ENNReal.ofReal Const_d))
        have htot_Q : ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
              * (T n - d.captureAt f 0))
            ≤ (∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) ∂μ) + ENNReal.ofReal Const_d := by
          calc _ ≤ (∫⁻ δ in Q, frameCapSyncSG m f c S G (T n)
                    (d.gaugeShift m f (extendDelta m δ)) ∂μ)
                  + ((∫⁻ δ in Q, (B_obs δ + M_tot) ∂μ) + ENNReal.ofReal Const_d) :=
                hA_int_ge.trans (add_le_add le_rfl hBM_int_ge)
            _ = (∫⁻ δ in Q, (frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ))
                    + B_obs δ + M_tot) ∂μ) + ENNReal.ofReal Const_d := by
                rw [← add_assoc, ← lintegral_add_left hA_meas]
                congr 1; exact lintegral_congr fun δ => by ring
            _ ≤ _ := add_le_add (lintegral_mono_ae hunclip) le_rfl
        have hdiv := ENNReal.div_le_div_right htot_Q (ENNReal.ofReal (T n))
        rw [ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hTn0,
          ← ENNReal.ofReal_div_of_pos hTn0] at hdiv
        have hlint_div : (∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) ∂μ) / ENNReal.ofReal (T n)
            = ∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ := by
          simp_rw [div_eq_mul_inv]
          rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hTn0).ne')]
        rw [hlint_div] at hdiv
        refine le_trans ?_ hdiv
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hne : T n ≠ 0 := hTn0.ne'
        field_simp [hne]
    have hQ_liminf : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
        ≤ liminf (fun n => ∫⁻ δ in Q,
            asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (d.gaugeShift m f (extendDelta m δ))
              / ENNReal.ofReal (T n) ∂μ) atTop := by
      have hlhs_lim : Tendsto (fun n => ENNReal.ofReal
            ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
              * (1 - d.captureAt f 0 / T n))) atTop
          (𝓝 (ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync))) := by
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have h1 : Tendsto (fun n => d.captureAt f 0 / T n) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hT_tendsto
        have h2 : Tendsto (fun n => (1 : ℝ) - d.captureAt f 0 / T n) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub h1
        have h3 := tendsto_const_nhds (x := bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
          |>.mul h2
        simpa only [sub_zero, mul_one] using h3
      have hconst_lim : Tendsto (fun n => ENNReal.ofReal (Const_d / T n)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop hT_tendsto)
      calc ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
          = liminf (fun n => ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s
              - 2 * α * C_sync) * (1 - d.captureAt f 0 / T n))) atTop := hlhs_lim.liminf_eq.symm
        _ ≤ liminf (fun n => (∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ)
              + ENNReal.ofReal (Const_d / T n)) atTop :=
            Filter.liminf_le_liminf hQ_per_n (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
              (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
        _ ≤ _ := coded_liminf_add_zero_le hconst_lim
    have h2α : ENNReal.ofReal (2 * α * C_sync) ≤ ENNReal.ofReal (24 * α * C_sync) :=
      ENNReal.ofReal_le_ofReal (by nlinarith)
    calc ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s)
        = ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
            + 2 * α * C_sync) := by congr 1; ring
      _ ≤ ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
            + ENNReal.ofReal (2 * α * C_sync) := ENNReal.ofReal_add_le
      _ ≤ liminf (fun n => ∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
              (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ) atTop
          + liminf (fun n => ∫⁻ δ in H_stall, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
              (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ) atTop :=
          add_le_add hQ_liminf (h2α.trans hH_liminf)
      _ ≤ liminf (fun n => (∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
              (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ)
            + (∫⁻ δ in H_stall, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
              (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ)) atTop :=
          coded_add_liminf_le _ _
      _ ≤ _ := Filter.liminf_le_liminf (Eventually.of_forall fun n => by
          rw [← lintegral_union hHm hQH_disj]
          exact setLIntegral_le_lintegral (Q ∪ H_stall) _)
          (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
          (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))

/-- Global Stage-1 deterministic-horizon `liminf` lower bound requiring only
`hframes : σ.CarriesFramesOn ...` (no `WithinBudget`). -/
private theorem coded_asym_horizon_liminf_ge [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u C_lvl ℓ : ℝ} {M : ℕ} {Msg : Type}
    {σ : Solution H R Msg}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hℓ : 0 < ℓ)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hC_sync : 0 < maxSyncFrameCost m f c)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ d : Draw H R, (hd : d.Regular f) → d.Shaped f → d ∉ N →
      (∀ r k, σ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
      ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    {J : ℕ → ℕ} {T : ℕ → ℝ}
    (hT_eq : ∀ n, T n = ((J n + M : ℕ) : ℝ) * ℓ + maxHostRtt m f
        + Real.exp m.clockTolerance / m.rate + 1)
    (hT_pos : ∀ n, 0 < T n) (hT_tendsto : Tendsto T atTop atTop)
    (hJ_tendsto : Tendsto (fun n => (J n : ℝ)) atTop atTop)
    (hJ_ratio : Tendsto (fun n => (J n : ℝ) * ℓ / T n) atTop (𝓝 1)) :
    interiorProb m f * bayesAsymRisk m f (syncWeights c)
      ≤ liminf (fun n => ∫⁻ ω, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (D ω)
          / ENNReal.ofReal (T n) ∂P) atTop := by
  classical
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let Φ (g : Draw H R → ℝ≥0∞) (d : Draw H R) : ℝ≥0∞ :=
    (interiorOffsets m f).indicator
      (fun d => (fiberZ m f d.edgeSplits)⁻¹ * ∫⁻ δ,
        fiberWeight m f d.edgeSplits δ * g (d.gaugeShiftM m f (extendDelta m δ)) ∂volume)
      d
  have hΦ_meas : ∀ {g : Draw H R → ℝ≥0∞}, Measurable g → Measurable (Φ g) := fun hg => by
    have harg_w : Measurable fun p : Draw H R × (NonSender m → ℝ) => (p.1.edgeSplits, p.2) :=
      (measurable_edgeSplits.comp measurable_fst).prodMk measurable_snd
    have hbody_m := ((measurable_fiberWeight m f).comp harg_w).mul
      (hg.comp (coded_measurable_gaugeShiftM_ext m f))
    have hZinv_m : Measurable fun d : Draw H R => (fiberZ m f d.edgeSplits)⁻¹ :=
      ((measurable_fiberZ m f).comp measurable_edgeSplits).inv
    exact (hZinv_m.mul hbody_m.lintegral_prod_right').indicator (measurableSet_interiorOffsets m f)
  have hΦ_eq : ∀ {g : Draw H R → ℝ≥0∞}, Measurable g → ∀ ω,
      Φ g (D ω) = (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, g (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits))
        (D ω) := fun {g} hg ω => by
    by_cases hmem : D ω ∈ interiorOffsets m f
    · simp only [Φ, Set.indicator_of_mem hmem, fiberMeasure, lintegral_smul_measure, smul_eq_mul]
      congr 1
      have harg_w : Measurable fun δ : NonSender m → ℝ => ((D ω).edgeSplits, δ) :=
        (measurable_const (a := (D ω).edgeSplits)).prodMk measurable_id
      have hfw_m := (measurable_fiberWeight m f).comp harg_w
      have hsh_m := hg.comp (coded_measurable_gaugeShiftM_ext_at m f (D ω))
      have hrew : (fun δ => g ((D ω).gaugeShift m f (extendDelta m δ)))
          = fun δ => g ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
        funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
      rw [hrew]
      exact (lintegral_withDensity_eq_lintegral_mul volume hfw_m hsh_m).symm
    · simp only [Φ, Set.indicator_of_notMem hmem]
  have hind_m : Measurable (N.indicator (fun _ : Draw H R => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hNm
  have hN_fiber_zero : ∫⁻ ω, Φ (N.indicator (fun _ => (1 : ℝ≥0∞))) (D ω) ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    simp_rw [hΦ_eq hind_m]
    calc _ ≤ ∫⁻ ω, N.indicator (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P :=
          lintegral_gaugeFiber_le hD hind_m
      _ = P (D ⁻¹' N) := by
          rw [← lintegral_map' hind_m.aemeasurable hm]
          change ∫⁻ d, N.indicator (1 : Draw H R → ℝ≥0∞) d ∂(P.map D) = _
          rw [lintegral_indicator_one hNm, Measure.map_apply_of_aemeasurable hm hNm]
      _ = 0 := hN0
  have hae_N_fiber : ∀ᵐ ω ∂P, D ω ∈ interiorOffsets m f →
      ∀ᵐ δ ∂(fiberMeasure m f (D ω).edgeSplits),
        (D ω).gaugeShift m f (extendDelta m δ) ∉ N := by
    have hzero := (lintegral_eq_zero_iff' ((hΦ_meas hind_m).comp_aemeasurable hm)).mp hN_fiber_zero
    filter_upwards [hzero] with ω hω hmem
    simp only [Function.comp_apply, Pi.zero_apply] at hω
    rw [hΦ_eq hind_m, Set.indicator_of_mem hmem] at hω
    have hmeas_ind : Measurable fun δ : NonSender m → ℝ =>
        N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).gaugeShift m f (extendDelta m δ)) := by
      have heq : (fun δ => N.indicator (fun _ => (1 : ℝ≥0∞))
            ((D ω).gaugeShift m f (extendDelta m δ)))
          = fun δ => N.indicator (fun _ => (1 : ℝ≥0∞))
            ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
        funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
      rw [heq]; exact hind_m.comp (coded_measurable_gaugeShiftM_ext_at m f (D ω))
    filter_upwards [(lintegral_eq_zero_iff hmeas_ind).mp hω] with δ hδ hmemN
    rw [Set.indicator_of_mem hmemN] at hδ; exact one_ne_zero hδ
  let o := refOrientation H
  have hlaw_s : P.map (fun ω => (D ω).edgeSplits) = splitPrior m := by
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    have hind_s : iIndepFun (fun (z : Edge H) ω => (D ω).part o (.split z)) P :=
      (hD.independent o).precomp fun _ _ h => by injection h
    have hmap := hind_s.map_fun_eq_infinitePi_map₀ hXsm
    have _ : ∀ z : Edge H, IsProbabilityMeasure (P.map fun ω => (D ω).edgeSplits z) :=
      fun z => (Measure.isProbabilityMeasure_map_iff (hXsm.eval z)).mpr hprob
    rw [hmap, Measure.infinitePi_eq_pi]
    congr 1; funext z
    have hne : (o z).1.1 ≠ (o z).1.2 := fun he =>
      z.2 (by rw [← (o z).2, he]; exact Sym2.mk_isDiag_iff.mpr rfl)
    rw [m.edgeShape_orient o z]
    exact (hD.split_law _ _ hne).map_eq
  have hae_Z : ∀ᵐ ω ∂P,
      0 < fiberZ m f (D ω).edgeSplits ∧ fiberZ m f (D ω).edgeSplits < ⊤ := by
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    exact (QuasiMeasurePreserving.ae ⟨hXsm, by rw [hlaw_s]⟩
      (ae_fiberZ_pos_lt_top m f)).mono fun _ h => h.2
  let gn : ℕ → Draw H R → ℝ≥0∞ := fun n d =>
    asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) d / ENNReal.ofReal (T n)
  have hgn_m : ∀ n, Measurable (gn n) := fun n =>
    (measurable_asymHorizonObs m f c u C_lvl ℓ hSm hGm (J n) (T n)).div_const _
  have hpoint : ∀ᵐ ω ∂P,
      (interiorOffsets m f).indicator
          (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)) (D ω)
        ≤ liminf (fun n => Φ (gn n) (D ω)) atTop := by
    filter_upwards [hD.ae_regular, hD.ae_jitterCount_int_all, hD.ae_txJitterCount_int_all,
        hD.ae_rxJitterCount_int_all, hae_Z, hae_N_fiber]
      with ω hr hint htxint hrxint ⟨hZpos, hZfin⟩ hNfib
    by_cases hmem : D ω ∈ interiorOffsets m f
    · rw [Set.indicator_of_mem hmem]
      have hrew : (fun n => Φ (gn n) (D ω))
          = fun n => ∫⁻ δ, gn n ((D ω).gaugeShift m f (extendDelta m δ))
              ∂(fiberMeasure m f (D ω).edgeSplits) :=
        funext fun n => by rw [hΦ_eq (hgn_m n) ω, Set.indicator_of_mem hmem]
      rw [hrew]
      exact coded_fiber_asym_horizon_liminf_ge hex hR hu0 hu1 hℓ hpos hC_sync hframes
        hSm hGm hNok hT_eq hT_pos hT_tendsto hJ_tendsto hJ_ratio hr (hD.shaped ω)
        hint htxint hrxint hZpos hZfin (hNfib hmem)
    · rw [Set.indicator_of_notMem hmem]; exact zero_le
  have hlhs : ∫⁻ ω, (interiorOffsets m f).indicator
        (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)) (D ω) ∂P
      = interiorProb m f * bayesAsymRisk m f (syncWeights c) := by
    let S₀ : Set (Part H R) := {p | match p with | .split _ => true | _ => false}
    let S₁ : Set (Part H R) := {p | match p with | .offset _ => true | _ => false}
    have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun p h0 h1 => by
      cases p <;> simp_all [S₀, S₁]
    have hind : IndepFun (fun ω => (D ω).edgeSplits) (fun ω => (D ω).offset) P := by
      have h1 := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
        fun p => (measurable_part o p).comp_aemeasurable hm
      have hφ : Measurable fun (v : (p : S₀) → p.1.Val) (z : Edge H) =>
          (v ⟨.split z, rfl⟩ : ℝ) :=
        measurable_pi_iff.mpr fun z => measurable_pi_apply (⟨.split z, rfl⟩ : S₀)
      have hψ : Measurable fun (v : (p : S₁) → p.1.Val) (h : H) =>
          (v ⟨.offset h, rfl⟩ : ℝ) :=
        measurable_pi_iff.mpr fun h => measurable_pi_apply (⟨.offset h, rfl⟩ : S₁)
      exact h1.comp hφ hψ
    let Iθ : Set (H → ℝ) := {θ | ∀ h : NonSender m,
      |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
    have hIθ : MeasurableSet Iθ := by
      have : Iθ = ⋂ h : NonSender m, {θ : H → ℝ | |θ h.1|
          ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
        ext θ; simp [Iθ]
      rw [this]
      exact MeasurableSet.iInter fun h =>
        measurableSet_le (measurable_pi_apply h.1).abs measurable_const
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    have hXθm : AEMeasurable (fun ω => (D ω).offset) P :=
      measurable_draw_offset.comp_aemeasurable hm
    have hprod : P.map (fun ω => ((D ω).edgeSplits, (D ω).offset))
        = (splitPrior m).prod (P.map fun ω => (D ω).offset) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hXsm hXθm).mp hind, hlaw_s]
    have hrew : ∀ ω, (interiorOffsets m f).indicator
          (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)) (D ω)
        = (fun q : (Edge H → ℝ) × (H → ℝ) =>
            ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) q.1)
              * Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞) q.2)
          ((D ω).edgeSplits, (D ω).offset) := fun ω => by
      by_cases hmem : D ω ∈ interiorOffsets m f
      · have hmem' : (D ω).offset ∈ Iθ := hmem
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      · have hmem' : (D ω).offset ∉ Iθ := hmem
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    have haem1 := aemeasurable_bayesAsymRiskAt m f (syncWeights c) hR
    have haem2 : AEMeasurable (Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞))
        (P.map fun ω => (D ω).offset) := (measurable_const.indicator hIθ).aemeasurable
    have _ : IsProbabilityMeasure (P.map fun ω => (D ω).offset) :=
      (Measure.isProbabilityMeasure_map_iff hXθm).mpr hprob
    have hpair_aem : AEMeasurable
        (fun q : (Edge H → ℝ) × (H → ℝ) =>
          ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) q.1)
            * Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞) q.2)
        (P.map fun ω => ((D ω).edgeSplits, (D ω).offset)) := by
      rw [hprod]
      exact (haem1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (haem2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    simp_rw [hrew]
    rw [← lintegral_map' hpair_aem (hXsm.prodMk hXθm), hprod,
      lintegral_prod_mul haem1 haem2, lintegral_indicator_one hIθ,
      Measure.map_apply_of_aemeasurable hXθm hIθ]
    have hpre_eq : (fun ω => (D ω).offset) ⁻¹' Iθ = D ⁻¹' interiorOffsets m f := rfl
    rw [hpre_eq, hD.measure_interiorOffsets, mul_comm]; rfl
  have hfatou : ∫⁻ ω, liminf (fun n => Φ (gn n) (D ω)) atTop ∂P
      ≤ liminf (fun n => ∫⁻ ω, Φ (gn n) (D ω) ∂P) atTop := by
    have hlim_m : Measurable fun d : Draw H R => liminf (fun n => Φ (gn n) d) atTop :=
      Measurable.liminf fun n => hΦ_meas (hgn_m n)
    rw [← lintegral_map' hlim_m.aemeasurable hm]
    refine (lintegral_liminf_le fun n => hΦ_meas (hgn_m n)).trans_eq ?_
    congr 1; funext n
    exact lintegral_map' (hΦ_meas (hgn_m n)).aemeasurable hm
  have hfib_le : ∀ n, ∫⁻ ω, Φ (gn n) (D ω) ∂P ≤ ∫⁻ ω, gn n (D ω) ∂P := fun n => by
    simp_rw [hΦ_eq (hgn_m n)]
    exact lintegral_gaugeFiber_le hD (hgn_m n)
  calc interiorProb m f * bayesAsymRisk m f (syncWeights c)
      = ∫⁻ ω, (interiorOffsets m f).indicator
          (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)) (D ω) ∂P :=
        hlhs.symm
    _ ≤ ∫⁻ ω, liminf (fun n => Φ (gn n) (D ω)) atTop ∂P := lintegral_mono_ae hpoint
    _ ≤ liminf (fun n => ∫⁻ ω, Φ (gn n) (D ω) ∂P) atTop := hfatou
    _ ≤ liminf (fun n => ∫⁻ ω, gn n (D ω) ∂P) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hfib_le)
          (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
          (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))

private theorem coded_end_to_end_lower_fixed_grid [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    {wM C_cap C_lvl ℓ : ℝ} {M : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM)
    (hC : 0 ≤ C_lvl) (hCcap : 0 ≤ C_cap) (hℓ : 0 < ℓ) (hM : 1 ≤ M)
    (hℓ_rtt : ∀ r : Fin R, m.host r ≠ m.sender → ℓ ≤ f.roundTrip m.sender (m.host r))
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hC_sync : 0 < maxSyncFrameCost m f c)
    (hwM_loc0 : 0 ≤ localMissedWeightE2E m f c u)
    (hwM_budget : wM + ℓ * e2eLevelCap m f c C_lvl ≤ effMissedWeightE2E m f c C_lvl u) :
    interiorProb m f * bayesAsymRisk m f (syncWeights c)
      + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then
              ENNReal.ofReal (localMissedWeightE2E m f c u) * rxXrunRateLower m f r
           else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
        + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
  classical
  set σ := τ.toUncoded lookahead
  have hframes := τ.toUncoded_carriesFramesOn lookahead hτ.carriesFrames
  have hm := hD.aemeasurable
  obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_of_coded hτ hex
  have hN0P : P (D ⁻¹' N) = 0 := hN0 Ω P D hD
  have hN_ae : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]
    have hset : {ω | ¬ D ω ∉ N} = D ⁻¹' N := by ext ω; simp
    rw [hset]; exact hN0P
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set ρ_lo := m.rate * Real.exp (-m.clockTolerance)
  set Rtt_max := maxHostRtt m f
  set C_tot := e2eLevelCap m f c C_lvl
  set wM_loc := localMissedWeightE2E m f c u
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have hBposR : ∀ r : Fin R, (0 : ℝ) < (m.devBlockSize (some (m.device r)) : ℝ) := fun r => by
    exact_mod_cast m.devBlockSize_pos (some (m.device r))
  set J₀ : ℕ := ⌊(t0 + Δ₀) / ℓ⌋₊ + 2
  set padJ : ℕ := ⌊(Rtt_max + Δ₀) / ℓ⌋₊ + 2
  let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
  let J : ℕ → ℕ := fun n => J₁ n + padJ
  let T : ℕ → ℝ := fun n => ((J n + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
  let nBlk : Fin R → ℕ → ℕ := fun r n =>
    ⌊(T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ)⌋₊
  let K_ub : ℕ → ℝ := fun n =>
    1 + m.rate * Real.exp m.clockTolerance * ((J n : ℝ) * ℓ + Rtt_max + t0)
  have hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ := by
    have h1 : (t0 + Δ₀) / ℓ < (J₀ : ℝ) := by
      dsimp only [J₀]; push_cast; linarith [Nat.lt_floor_add_one ((t0 + Δ₀) / ℓ)]
    exact (div_lt_iff₀ hℓ).mp h1
  obtain ⟨hT_tendsto, hJ_tendsto, hJ_ratio, hlim_ratio, _, hlim_K⟩ :=
    coded_grid_schedule_limits (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR ⟨0, hR⟩) J₀ padJ M hJ₀_lo ht0_nn hRtt_pos hΔ₀
  have hlim_blk : ∀ r : Fin R, Tendsto (fun n : ℕ => (nBlk r n : ℝ) / T n) atTop
      (𝓝 (ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ))) := fun r =>
    (coded_grid_schedule_limits (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR r) J₀ padJ M hJ₀_lo ht0_nn hRtt_pos hΔ₀).2.2.2.2.1
  have hJ₁_J : ∀ n r, (J₁ n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + Δ₀ < (J n : ℝ) * ℓ := by
    intro n r
    have h1 : (Rtt_max + Δ₀) / ℓ < (padJ : ℝ) := by
      dsimp only [padJ]; push_cast; linarith [Nat.lt_floor_add_one ((Rtt_max + Δ₀) / ℓ)]
    have h2 : Rtt_max + Δ₀ < (padJ : ℝ) * ℓ := (div_lt_iff₀ hℓ).mp h1
    have h3 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    dsimp only [J]; push_cast; nlinarith
  have hJT : ∀ n r, ((J n + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + Δ₀ < T n := by
    intro n r
    have h3 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    dsimp only [T]; linarith
  have hT_gt_t0 : ∀ n, t0 + 1 < T n := fun n => by
    have hJ0_le : (J₀ : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show J₀ ≤ J n + M by dsimp only [J, J₁]; omega)) hℓ.le
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by linarith [hT_gt_t0 n]
  have hnBlk_le : ∀ n r, t0 + ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ)
      / ρ_lo ≤ T n := fun n r => by
    have hfl : (nBlk r n : ℝ) ≤ (T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ) :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith [hT_gt_t0 n]) hρlo.le) (hBposR r).le)
    have hmul : (nBlk r n : ℝ) * (m.devBlockSize (some (m.device r)) : ℝ) ≤ (T n - t0) * ρ_lo :=
      (le_div_iff₀ (hBposR r)).mp hfl
    have hdiv : ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo ≤ T n - t0 := by
      rw [Nat.cast_mul]; exact (div_le_iff₀ hρlo).mpr hmul
    linarith
  let capR : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (C_lvl * (T n + t0) + (J n : ℝ) * C_cap + ((J₁ n - J₀ : ℕ) : ℝ) * ℓ * C_lvl)
  let asymObs : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (D ω) / ENNReal.ofReal (T n)
  let stage23Obs : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r n) (D ω)
      else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
        J₀ (J₁ n) (J n) (capR n) (D ω)) / ENNReal.ofReal (T n)
  let obs : ℕ → Ω → ℝ≥0∞ := fun n ω => asymObs n ω + stage23Obs n ω
  set M_23 : ℝ := C_lvl * (2 + t0) + C_cap / ℓ + wM_loc * ρ_lo + 1
  set M_bd : ℝ := asymObsRateCap m f c u + M_23
  have hM_bound : ∀ n ω, obs n ω ≤ ENNReal.ofReal M_bd := fun n ω => by
    have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
    have hasym_le : asymObs n ω ≤ ENNReal.ofReal (asymObsRateCap m f c u) := by
      dsimp only [asymObs]
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hTn0).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (asymObsRateCap_nonneg m f c hu1)]
      exact min_le_right _ _
    have hJ_le_T : (J n : ℝ) * ℓ ≤ T n := by
      have h1 : (J n : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M) hℓ.le
      dsimp only [T]; linarith
    have hs23_le : stage23Obs n ω ≤ ENNReal.ofReal M_23 :=
      coded_stage23_uniform_bound hR hwM_loc0 hC hCcap hℓ
        (show J₁ n ≤ J n by dsimp only [J]; omega) hJ_le_T (hT_pos n) (hnBlk_le n) (D ω)
    calc obs n ω ≤ ENNReal.ofReal (asymObsRateCap m f c u) + ENNReal.ofReal M_23 :=
          add_le_add hasym_le hs23_le
      _ = ENNReal.ofReal M_bd :=
          (ENNReal.ofReal_add (asymObsRateCap_nonneg m f c hu1)
            (by dsimp only [M_23]; positivity)).symm
  have hcost_ae : ∀ᵐ ω ∂P, ∀ n, obs n ω
      ≤ (world ω).accruedCost (σ.plays (world ω) lookahead) c (T n) / ENNReal.ofReal (T n)
        + ENNReal.ofReal ((bridgeRateErr m c C_tot u * (T n + t0) + bridgeConst m c C_tot u) / T n) := by
    filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
    have hs := hD.shaped ω
    have hw_eq : world ω = drawWorld m f hex (D ω) hd := (hB ω).eq_drawWorld hex hd
    have hok := hNok (D ω) hd hs hNotN
    let costNum : ℝ → ℝ≥0∞ := fun t =>
      (c.sync : ℝ≥0∞)
          * (world ω).accruedFrames ((world ω).syncCost (σ.plays (world ω) lookahead)) t
        + (c.latency : ℝ≥0∞)
          * (world ω).accruedFrames ((world ω).latencyCost (σ.plays (world ω) lookahead)) t
        + (c.tracking : ℝ≥0∞)
          * (world ω).accruedFrames ((world ω).trackingCost (σ.plays (world ω) lookahead)) t
        + (c.missed : ℝ≥0∞)
          * (world ω).accruedOutputs
              (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
        + (c.discontinuities : ℝ≥0∞)
          * (world ω).accruedOutputs
              (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
    have hpt : ∀ n, obs n ω ≤ costNum (T n) / ENNReal.ofReal (T n)
        + ENNReal.ofReal ((bridgeRateErr m c C_tot u * (T n + t0)
            + bridgeConst m c C_tot u) / T n) := by
      intro n
      have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
      have hacc := asym_add_stage23_le_accrued (C_cap := C_cap) hex hR hd hs σ lookahead c
        hu0 hu1 hC hℓ hM hpos hframes hok.1 hok.2.1 hok.2.2.1 hok.2.2.2
        (show J₀ ≤ J₁ n by dsimp only [J₁]; omega) (show J₁ n ≤ J n by dsimp only [J]; omega)
        hJ₀_lo (hJT n) (hnBlk_le n) hwM hwM_loc0 hwM_budget (capR n)
      dsimp only [obs, asymObs, stage23Obs, costNum]
      rw [← ENNReal.add_div, hw_eq]
      have hdiv := ENNReal.div_le_div_right hacc (ENNReal.ofReal (T n))
      rw [ENNReal.add_div, ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hTn0] at hdiv
      rw [ENNReal.add_div]
      exact hdiv
    have hpart : ∀ t, costNum t
        ≤ (world ω).accruedCost (σ.plays (world ω) lookahead) c t := fun t => by
      dsimp only [costNum]
      unfold World.accruedCost
      exact add_le_add (add_le_add le_self_add le_rfl) le_rfl
    exact fun n => (hpt n).trans (add_le_add (ENNReal.div_le_div_right (hpart _) _) le_rfl)
  have herr_lim : Tendsto (fun n => ENNReal.ofReal ((bridgeRateErr m c C_tot u * (T n + t0)
        + bridgeConst m c C_tot u) / T n)) atTop
      (𝓝 (ENNReal.ofReal (bridgeRateErr m c C_tot u))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hrew : ∀ n, (bridgeRateErr m c C_tot u * (T n + t0) + bridgeConst m c C_tot u) / T n
        = bridgeRateErr m c C_tot u
          + (bridgeRateErr m c C_tot u * t0 + bridgeConst m c C_tot u) / T n := fun n => by
      have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      field_simp [hne]; ring
    simp_rw [hrew]
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hT_tendsto)
  have hasym_liminf : interiorProb m f * bayesAsymRisk m f (syncWeights c)
      ≤ liminf (fun n => ∫⁻ ω, asymObs n ω ∂P) atTop :=
    coded_asym_horizon_liminf_ge hD hex hR hu0 hu1 hℓ hpos hC_sync hframes hSm hGm hNm hN0P
      (fun d hd hs hnot => ⟨(hNok d hd hs hnot).1, (hNok d hd hs hnot).2.1⟩)
      (fun _ => rfl) (fun n => zero_lt_one.trans (hT_pos n)) hT_tendsto hJ_tendsto hJ_ratio
  obtain ⟨hs23_int_ge, hlhs23_lim⟩ := coded_stage23_lower_bound (wM_loc := wM_loc)
    hD hex hR σ hu0 hu1 hwM hC hCcap hℓ hM hℓ_rtt hframes hSm hGm hNm hN0P hNok
    (fun n => by dsimp only [J₁]; omega) (fun n => by dsimp only [J]; omega)
    hJ₀_lo hJ₁_J hJT hT_pos hlim_ratio hlim_blk
  have hasym_am : ∀ n, AEMeasurable (asymObs n) P := fun n =>
    ((measurable_asymHorizonObs m f c u C_lvl ℓ hSm hGm (J n) (T n)).div_const _).comp_aemeasurable
      hm
  have hobs_int_eq : ∀ n,
      ∫⁻ ω, obs n ω ∂P = (∫⁻ ω, asymObs n ω ∂P) + (∫⁻ ω, stage23Obs n ω ∂P) := fun n =>
    lintegral_add_left' (hasym_am n) (stage23Obs n)
  have _ := hD.prob
  have hrf := σ.limsup_lintegral_le_leastExpectedCost (c := c) hT_tendsto
    (M := ENNReal.ofReal M_bd) ENNReal.ofReal_ne_top hM_bound hcost_ae
  rw [herr_lim.limsup_eq, τ.toUncoded_leastExpectedCost_eq] at hrf
  calc interiorProb m f * bayesAsymRisk m f (syncWeights c)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
               else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
      = interiorProb m f * bayesAsymRisk m f (syncWeights c) + liminf _ atTop := by
        rw [hlhs23_lim.liminf_eq]
    _ ≤ liminf (fun n => ∫⁻ ω, asymObs n ω ∂P) atTop
          + liminf (fun n => (∫⁻ ω, stage23Obs n ω ∂P)
              + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        add_le_add hasym_liminf (Filter.liminf_le_liminf (Eventually.of_forall hs23_int_ge)
          (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
          (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top)))
    _ ≤ liminf (fun n => (∫⁻ ω, asymObs n ω ∂P)
          + ((∫⁻ ω, stage23Obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n))) atTop :=
        coded_add_liminf_le _ _
    _ = liminf (fun n => (∫⁻ ω, obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n))
          atTop := by
        congr 1; funext n; rw [← add_assoc, ← hobs_int_eq n]
    _ ≤ limsup (fun n => (∫⁻ ω, obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n))
          atTop :=
        Filter.liminf_le_limsup (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
          (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
    _ ≤ limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
          + limsup (fun n => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        coded_limsup_add_le _ _
    _ = limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
          + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
        have h5 : 5 * (m.rate * Real.exp m.clockTolerance) * ℓ * C_lvl
            = 5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl := by ring
        rw [hlim_K.limsup_eq, h5]
    _ ≤ _ := add_le_add hrf le_rfl

/-- **Main True Additive End-to-End Lower Bound for `CodedCompared`:**
lifts `Compared.end_to_end_lower_bound` from uncoded `Solution` to every
erasure-coded `CodedCompared` solution `τ`, with zero double-counting of any
cost term in `World.cost`. -/
theorem CodedCompared.end_to_end_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u) :
    endToEndLowerFloor m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  classical
  rcases eq_or_lt_of_le (maxSyncFrameCost_nonneg m f c) with hCs0 | hCs_pos
  · have hCs0' : maxSyncFrameCost m f c = 0 := hCs0.symm
    have hsyncW0 : syncMissWeight m f c u = 0 := by unfold syncMissWeight; rw [hCs0']; simp
    have he2eC : e2eLevelCap m f c C_lvl = C_lvl := by unfold e2eLevelCap; rw [hCs0']; ring
    have heff_eq : effMissedWeightE2E m f c C_lvl u = effMissedWeight m c C_lvl u := by
      unfold effMissedWeightE2E; rw [he2eC, hsyncW0, sub_zero]
    have hloc_eq : localMissedWeightE2E m f c u = (c.missed : ℝ) := by
      unfold localMissedWeightE2E; rw [hsyncW0, sub_zero]
    have hbar0 : bayesAsymRisk m f (syncWeights c) = 0 := by
      unfold bayesAsymRisk
      refine (lintegral_congr_ae (g := 0) ?_).trans lintegral_zero
      filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨hs, hp, hf⟩
      have hle := bayesAsymRiskAt_le_maxAsymFrameCost hs hp hf (syncWeights c) hR
      have hge := bayesAsymRiskAt_nonneg m f (syncWeights c) s
      change bayesAsymRiskAt m f (syncWeights c) s ≤ maxSyncFrameCost m f c at hle
      rw [hCs0'] at hle
      rw [le_antisymm hle hge, ENNReal.ofReal_zero]; rfl
    unfold endToEndLowerFloor
    rw [hbar0, mul_zero, zero_add, heff_eq, hloc_eq, he2eC]
    exact hτ.joint_level_lower_bound hW hex hR hu0 hu1 hC hpos (by rwa [← heff_eq])
  obtain ⟨D, hD, hB⟩ := hW
  set wM₀ := effMissedWeightE2E m f c C_lvl u
  set wM_loc := localMissedWeightE2E m f c u
  set C_tot := e2eLevelCap m f c C_lvl
  have hwM_loc0 : 0 ≤ wM_loc := hwM_pos.le.trans (effMissedWeightE2E_le_local m f c hC hu1)
  have hCtot_nn : 0 ≤ C_tot := hC.trans (e2eLevelCap_ge m f c C_lvl)
  have hα_bound : ∀ α : ℝ, 0 < α → α < 1 →
      interiorProb m f * bayesAsymRisk m f (syncWeights c)
        + ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl
        ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u) := by
    intro α hα0 hα1
    set minRtt : ℝ :=
      Finset.univ.inf' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (fun r => f.roundTrip m.sender (m.host r))
    have hminRtt_pos : 0 < minRtt := by
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf'
        (⟨⟨0, hR⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin R)).Nonempty)
        (fun r => f.roundTrip m.sender (m.host r))
      change minRtt = f.roundTrip m.sender (m.host r) at hr
      rw [hr]; exact f.roundTrip_pos _ _
    have hminRtt_le : ∀ r : Fin R, minRtt ≤ f.roundTrip m.sender (m.host r) := fun r =>
      Finset.inf'_le (fun r' => f.roundTrip m.sender (m.host r')) (Finset.mem_univ r)
    set gap : ℝ := (1 - α) * wM₀
    have hgap_pos : 0 < gap := mul_pos (sub_pos.mpr hα1) hwM_pos
    set ℓ₀ : ℝ := min minRtt (gap / (C_tot + 1))
    have hℓ₀_pos : 0 < ℓ₀ := lt_min hminRtt_pos (div_pos hgap_pos (by linarith))
    let ℓ : ℕ → ℝ := fun n => ℓ₀ / ((n : ℝ) + 1)
    let M : ℕ → ℕ := fun n => (n + 1) * (n + 1) + 1
    let C : ℕ → ℝ := fun n => (n : ℝ)
    have hℓ_pos : ∀ n, 0 < ℓ n := fun n => div_pos hℓ₀_pos (by positivity)
    have hℓ_le_ℓ₀ : ∀ n, ℓ n ≤ ℓ₀ := fun n =>
      div_le_self hℓ₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hℓ_lim : Tendsto ℓ atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat ℓ₀ |>.comp (tendsto_add_atTop_nat 1)).congr
        fun n => by simp only [Function.comp_apply, ℓ, Nat.cast_add, Nat.cast_one]
    have hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop := by
      have hrew : ∀ n : ℕ, ((M n - 1 : ℕ) : ℝ) * ℓ n = ((n : ℝ) + 1) * ℓ₀ := fun n => by
        have h1 : M n - 1 = (n + 1) * (n + 1) := by dsimp only [M]; omega
        rw [h1]; dsimp only [ℓ]; push_cast
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      simp_rw [hrew]
      exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hℓ₀_pos
    have hC_lim : Tendsto C atTop atTop := tendsto_natCast_atTop_atTop
    have hgrid : ∀ n : ℕ,
        interiorProb m f * bayesAsymRisk m f (syncWeights c)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
               else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl
                 (ℓ n) (M n) r)
          ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl) := by
      intro n
      have hℓ_rtt : ∀ r : Fin R, m.host r ≠ m.sender → ℓ n ≤ f.roundTrip m.sender (m.host r) :=
        fun r _ => (hℓ_le_ℓ₀ n).trans ((min_le_left _ _).trans (hminRtt_le r))
      have hℓC : ℓ n * C_tot ≤ gap := by
        have h1 : ℓ n ≤ gap / (C_tot + 1) := (hℓ_le_ℓ₀ n).trans (min_le_right _ _)
        have h2 : ℓ n * (C_tot + 1) ≤ gap := (le_div_iff₀ (by linarith)).mp h1
        nlinarith [hℓ_pos n]
      have hbud : α * wM₀ + ℓ n * C_tot ≤ wM₀ := by dsimp only [gap] at hℓC; linarith
      exact coded_end_to_end_lower_fixed_grid hD hB hex hR hτ hu0 hu1
        (mul_nonneg hα0.le hwM_pos.le) hC (Nat.cast_nonneg n) (hℓ_pos n)
        (by dsimp only [M]; omega) hℓ_rtt hpos hCs_pos hwM_loc0 hbud
    have hlim_err : Tendsto (fun n : ℕ =>
          τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl))
        atTop (𝓝 (τ.leastExpectedCost P world lookahead c
          + ENNReal.ofReal (bridgeRateErr m c C_tot u))) := by
      have h0 : Tendsto (fun n : ℕ =>
            ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl))
          atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have hrew : ∀ n, 5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl
            = (5 * m.rate * Real.exp m.clockTolerance * C_lvl) * ℓ n := fun _ => by ring
        simp_rw [hrew]
        simpa using tendsto_const_nhds.mul hℓ_lim
      simpa only [add_zero] using tendsto_const_nhds.add h0
    have hliminf_lhs : jointLevelAndRxFloor m f c (α * wM₀) wM_loc u C_lvl
        ≤ liminf (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
             else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl
               (ℓ n) (M n) r)) atTop := by
      unfold jointLevelAndRxFloor
      refine le_trans ?_ (coded_const_mul_liminf_le _ _)
      refine mul_le_mul_right ?_ _
      have hsum_liminf : ∀ (s : Finset (Fin R)) (g : Fin R → ℕ → ℝ≥0∞),
          ∑ r ∈ s, liminf (fun n => g r n) atTop ≤ liminf (fun n => ∑ r ∈ s, g r n) atTop := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons]; simp_rw [Finset.sum_cons]
          exact (add_le_add le_rfl ih).trans (coded_add_liminf_le _ _)
      refine le_trans ?_ (hsum_liminf Finset.univ _)
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr]; simp_rw [ite_eq_left hr]; rw [Filter.liminf_const]
      · rw [ite_eq_right hr]; simp_rw [ite_eq_right hr]
        exact liminf_remoteLevelFloorDisc_ge m f c (mul_nonneg hα0.le hwM_pos.le)
          c.discontinuities.coe_nonneg hu0 hu1 hC hpos (fun n => (hℓ_pos n).le)
          hℓ_lim hRM_lim hC_lim r
    have hscale : ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl
        ≤ jointLevelAndRxFloor m f c (α * wM₀) wM_loc u C_lvl := by
      unfold jointLevelAndRxFloor
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr, ite_eq_left hr]
        have hαle1 : ENNReal.ofReal α ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα1.le
        exact (mul_le_mul_left hαle1 _).trans_eq (one_mul _)
      · rw [ite_eq_right hr, ite_eq_right hr]
        exact mul_remoteLevelFloor_le m f c hα0.le hα1.le c.discontinuities.coe_nonneg hu1 r
    calc interiorProb m f * bayesAsymRisk m f (syncWeights c)
            + ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl
        ≤ liminf (fun _ : ℕ => interiorProb m f * bayesAsymRisk m f (syncWeights c)) atTop
            + liminf (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
                 else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl
                   (ℓ n) (M n) r)) atTop := by
          rw [Filter.liminf_const]; exact add_le_add le_rfl (hscale.trans hliminf_lhs)
      _ ≤ liminf (fun n => interiorProb m f * bayesAsymRisk m f (syncWeights c)
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
                 else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl
                   (ℓ n) (M n) r)) atTop := coded_add_liminf_le _ _
      _ ≤ liminf (fun n => τ.leastExpectedCost P world lookahead c
            + ENNReal.ofReal (bridgeRateErr m c C_tot u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl)) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hgrid)
            (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
            (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
      _ = τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u) :=
          hlim_err.liminf_eq
  unfold endToEndLowerFloor
  let αseq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hα_lim : Tendsto (fun k => ENNReal.ofReal (αseq k)) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  rcases eq_or_ne (jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl) ⊤ with htop | hfin
  · have hhalf := hα_bound (1 / 2) (by norm_num) (by norm_num)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne', add_top] at hhalf
    rw [htop, add_top]; exact hhalf
  · have hlim_lhs : Tendsto (fun k => interiorProb m f * bayesAsymRisk m f (syncWeights c)
          + ENNReal.ofReal (αseq k) * jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl)
        atTop (𝓝 (interiorProb m f * bayesAsymRisk m f (syncWeights c)
          + jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl)) := by
      have hmul : Tendsto (fun k => ENNReal.ofReal (αseq k)
            * jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl)
          atTop (𝓝 (jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl)) := by
        simpa only [one_mul] using ENNReal.Tendsto.mul_const hα_lim (Or.inr hfin)
      exact tendsto_const_nhds.add hmul
    refine le_of_tendsto hlim_lhs (Eventually.of_forall fun k => ?_)
    have hk0 : 0 < αseq k := by
      dsimp only [αseq]
      have h1 : 1 / ((k : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hk1 : αseq k < 1 := by
      dsimp only [αseq]
      have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    exact hα_bound (αseq k) hk0 hk1

/-- **Uncapped true additive end-to-end lower bound for `CodedCompared`.** -/
theorem CodedCompared.end_to_end_lower_bound_uncapped [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u)
    (hcap : ∀ r : Fin R, m.host r ≠ m.sender →
      ∀ δ ∈ Set.Ioo (0 : ℝ) (f.roundTrip m.sender (m.host r)),
        v3Uncapped m f c (effMissedWeightE2E m f c C_lvl u) c.discontinuities u r δ
          ≤ ENNReal.ofReal C_lvl) :
    endToEndLowerFloorUncapped m f c u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  have heq : endToEndLowerFloor m f c u C_lvl = endToEndLowerFloorUncapped m f c u C_lvl := by
    unfold endToEndLowerFloor endToEndLowerFloorUncapped
      jointLevelAndRxFloor jointLevelAndRxFloorUncapped
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]
      exact remoteLevelFloor_eq_uncapped_of_le m f c (hcap r hr)
  rw [← heq]
  exact hτ.end_to_end_lower_bound hW hex hR hu0 hu1 hC hpos hwM_pos

/-- **Combined end-to-end lower bound for `CodedCompared`:** simultaneously
dominates the true additive end-to-end floor (sync asymmetry + remote
level/disturbance + local receiver xruns), the standalone full-weight
peer-graph Bayes asymmetry floor (including `c.tracking`), and the all-speaker
receiver-xrun floor. -/
theorem CodedCompared.end_to_end_combined_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u)
    (hmissed_asym : 12 * (R : ℝ) * maxAsymFrameCost m f c
        ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    max (endToEndLowerFloor m f c u C_lvl)
        (max (interiorProb m f * bayesAsymRisk m f c) (rxXrunFloor m f c))
      ≤ τ.expectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  refine max_le ((hτ.end_to_end_lower_bound hW hex hR hu0 hu1 hC hpos hwM_pos).trans
    (add_le_add τ.leastExpectedCost_le_expectedCost le_rfl)) (max_le ?_ ?_)
  · exact (hτ.asymmetry_lower_bound hW hex hR hu0 hu1 hmissed_asym).trans le_self_add
  · exact ((hτ.rxXrunFloor_le_leastExpectedCost hW).trans
      τ.leastExpectedCost_le_expectedCost).trans le_self_add

end Unisono.Spec.StreamingWorld
