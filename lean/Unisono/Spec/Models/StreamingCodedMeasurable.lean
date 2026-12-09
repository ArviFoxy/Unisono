/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingRunMeasurable
public import Unisono.Spec.CodedTransport

/-!
# Automatic measurability of coded-transport solution runs in `StreamingWorld`

Extends the Borel measurability machinery of `StreamingRunMeasurable` to
erasure-coded solutions (`CodedSolution` from `Unisono.Spec.CodedTransport`).
Because `FecGroup` and `CodedSend` are countable discrete types, every function
out of `CodedSend` is measurable, and every measurable coded solution
`τ : CodedSolution H R Msg` lifts to a measurable uncoded simulator on
`Msg × CodedSend` whose run reconstructs the full `CodedState` (including views,
received FEC symbols, held frames, in-flight messages, sent ledger, and playback
decisions) step for step.

Main results:
* `RunMeasurable.instCountableFecGroup`, `RunMeasurable.instCountableCodedSend`,
  and scoped discrete / product Borel `MeasurableSpace` instances for `FecGroup`,
  `CodedSend`, `CodedAction`, and `CodedState`.
* `CodedMeasurableSolution`: per-host measurability criterion for
  `CodedSolution H R Msg`, plus `MeasurableSolution.toCoded`.
* `codedStatesM`, `codedStatesM_eq_states`, and
  `CodedMeasurableSolution.states_measurable`: stepwise measurability of
  `CodedSolution.states` on `Draw H R`.
* `CodedMeasurableSolution.plays_measurable`: automatic playback measurability
  producing measurable `(S, G)` matching `codedMeasurablePlays`.
* `CodedMeasurableSolution.cost_measurable`: automatic long-run cost
  measurability producing a measurable `F : Draw H R → ℝ≥0∞` matching
  `codedMeasurableCost`.
* `accruedCostFromPlaysM`, `CodedMeasurableSolution.accruedCost_measurable`,
  `CodedMeasurableSolution.accruedCost_measurable_joint`, and
  `CodedMeasurableSolution.aemeasurable_accruedCost`: finite-horizon accrued
  cost measurability (for fixed and jointly varying horizons `t : Time`).
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory Filter Topology CodedTransport
open scoped ENNReal NNReal
open GenerativeWorld (Tame)

namespace RunMeasurable

/-! ## 1. Countable discrete and Borel measurable spaces for coded types -/

scoped instance instCountableFecGroup : Countable FecGroup := by
  refine Function.Injective.countable
    (β := ℕ × Σ n : ℕ, (Fin n → Finset ℕ))
    (f := fun g => (g.groupId, ⟨g.k, g.blockFrames⟩)) ?_
  intro a b h
  rcases a with ⟨id1, k1, bf1⟩
  rcases b with ⟨id2, k2, bf2⟩
  simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, hk, hbf⟩
  have hk' : k1 = k2 := Subtype.ext hk
  subst hk'
  simp only [heq_eq_eq] at hbf
  subst hbf
  rfl

scoped instance instMeasurableSpaceFecGroup : MeasurableSpace FecGroup := ⊤

scoped instance instDiscreteMeasurableSpaceFecGroup :
    DiscreteMeasurableSpace FecGroup :=
  ⟨fun _ => trivial⟩

scoped instance instCountableCodedSend : Countable CodedSend := by
  refine Function.Injective.countable (β := Finset ℕ ⊕ (FecGroup × ℕ))
    (f := fun s => match s with
      | .raw F => Sum.inl F
      | .fec g i => Sum.inr (g, i)) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

scoped instance instMeasurableSpaceCodedSend : MeasurableSpace CodedSend := ⊤

scoped instance instDiscreteMeasurableSpaceCodedSend :
    DiscreteMeasurableSpace CodedSend :=
  ⟨fun _ => trivial⟩

scoped instance instMeasurableSpaceCodedAction {H Msg : Type}
    [MeasurableSpace H] [MeasurableSpace Msg] :
    MeasurableSpace (CodedAction H Msg) :=
  MeasurableSpace.comap (fun a : CodedAction H Msg => (a.sends, a.timers, a.plays)) inferInstance

scoped instance instMeasurableSpaceCodedState {H : Type} {R : ℕ} {Msg : Type}
    [MeasurableSpace H] [MeasurableSpace Msg] :
    MeasurableSpace (CodedState H R Msg) :=
  MeasurableSpace.comap (fun st : CodedState H R Msg => (st.toState, st.symbols)) inferInstance

section CodedCombinators

variable {H : Type} {R : ℕ} {Msg : Type} {β : Type*}
  [MeasurableSpace H] [MeasurableSpace Msg] [MeasurableSpace β]

theorem measurable_codedAction_sends :
    Measurable (CodedAction.sends (H := H) (Msg := Msg)) :=
  (comap_measurable _).fst

theorem measurable_codedAction_timers :
    Measurable (CodedAction.timers (H := H) (Msg := Msg)) :=
  (comap_measurable _).snd.fst

theorem measurable_codedAction_plays :
    Measurable (CodedAction.plays (H := H) (Msg := Msg)) :=
  (comap_measurable _).snd.snd

theorem measurable_codedAction_mk
    {sends : β → List (H × Msg × CodedSend)} {timers : β → List ℝ}
    {plays : β → ℕ → Option ℝ}
    (hs : Measurable sends) (ht : Measurable timers) (hp : Measurable plays) :
    Measurable fun x => CodedAction.mk (sends x) (timers x) (plays x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceCodedAction, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (hs.prodMk (ht.prodMk hp))

theorem measurable_codedAction_iff {f : β → CodedAction H Msg} :
    Measurable f ↔
      Measurable (fun x => (f x).sends) ∧ Measurable (fun x => (f x).timers)
        ∧ Measurable (fun x => (f x).plays) :=
  ⟨fun hf => ⟨measurable_codedAction_sends.comp hf, measurable_codedAction_timers.comp hf,
      measurable_codedAction_plays.comp hf⟩,
    fun ⟨hs, ht, hp⟩ => measurable_codedAction_mk hs ht hp⟩

theorem measurable_codedState_toState :
    Measurable (CodedState.toState (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).fst

theorem measurable_codedState_symbols :
    Measurable (CodedState.symbols (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).snd

theorem measurable_codedState_mk
    {toState : β → State H R (Msg × CodedSend)} {symbols : β → H → FecGroup → Finset ℕ}
    (hs : Measurable toState) (hsy : Measurable symbols) :
    Measurable fun x => CodedState.mk (toState x) (symbols x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpaceCodedState, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (hs.prodMk hsy)

theorem measurable_codedState_iff {f : β → CodedState H R Msg} :
    Measurable f ↔
      Measurable (fun x => (f x).toState) ∧ Measurable (fun x => (f x).symbols) :=
  ⟨fun hf => ⟨measurable_codedState_toState.comp hf, measurable_codedState_symbols.comp hf⟩,
    fun ⟨hs, hsy⟩ => measurable_codedState_mk hs hsy⟩

end CodedCombinators

end RunMeasurable

open scoped RunMeasurable

section CodedMeasurableDef

variable {H : Type} {R : ℕ} {Msg : Type}

/-! ## 2. Measurable coded solutions -/

/-- A coded solution is measurable if each host's action map is measurable from
its view `List (Event H R (Msg × CodedSend))` to `CodedAction H Msg`. -/
def CodedMeasurableSolution [MeasurableSpace H] [MeasurableSpace Msg]
    (τ : CodedSolution H R Msg) : Prop :=
  ∀ h : H, Measurable (τ h)

private theorem measurable_obs_handed_local {β : Type*} [MeasurableSpace β]
    [MeasurableSpace H] [MeasurableSpace Msg]
    {fs : β → List (ℕ × ℝ)} {rep : β → ℝ} (hfs : Measurable fs) (hrep : Measurable rep) :
    Measurable fun x => (Observation.handed (fs x) (rep x) : Observation H R Msg) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceObservation, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_inl.comp (hfs.prodMk hrep))

private theorem measurable_obs_asked_local {β : Type*} [MeasurableSpace β]
    [MeasurableSpace H] [MeasurableSpace Msg]
    {r : β → Fin R} {outs : β → List ℕ} {rep : β → ℝ}
    (hr : Measurable r) (houts : Measurable outs) (hrep : Measurable rep) :
    Measurable fun x => (Observation.asked (r x) (outs x) (rep x) : Observation H R Msg) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceObservation, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (measurable_inr.comp (measurable_inl.comp (hr.prodMk (houts.prodMk hrep))))

private theorem measurable_obs_received_local {β : Type*} [MeasurableSpace β]
    [MeasurableSpace H] [MeasurableSpace Msg]
    {i : β → H} {c : β → Msg} {fs : β → Finset ℕ} {st : β → ℝ}
    (hi : Measurable i) (hc : Measurable c) (hfs : Measurable fs) (hst : Measurable st) :
    Measurable fun x => (Observation.received (i x) (c x) (fs x) (st x) : Observation H R Msg) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceObservation, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_inr.comp (measurable_inr.comp
    (measurable_inl.comp (hi.prodMk (hc.prodMk (hfs.prodMk hst))))))

private theorem measurable_event_mk_local {β : Type*} [MeasurableSpace β]
    [MeasurableSpace H] [MeasurableSpace Msg]
    {r : β → ℝ} {obs : β → Observation H R Msg} (hr : Measurable r) (hobs : Measurable obs) :
    Measurable fun x => Event.mk (r x) (obs x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceEvent, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (hr.prodMk hobs)

private theorem measurable_event_reading_local [MeasurableSpace H] [MeasurableSpace Msg] :
    Measurable (Event.reading (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).fst

private theorem measurable_event_observation_local [MeasurableSpace H] [MeasurableSpace Msg] :
    Measurable (Event.observation (H := H) (R := R) (Msg := Msg)) :=
  (comap_measurable _).snd

private theorem measurable_forgetObservation [MeasurableSpace H] [MeasurableSpace Msg] :
    Measurable (forgetObservation (H := H) (R := R) (Msg := Msg)) := by
  have heq : forgetObservation (H := H) (R := R) (Msg := Msg)
      = (Sum.elim (fun p : List (ℕ × ℝ) × ℝ => Observation.handed p.1 p.2)
          (Sum.elim (fun p : Fin R × List ℕ × ℝ => Observation.asked p.1 p.2.1 p.2.2)
            (Sum.elim (fun p : H × (Msg × CodedSend) × Finset ℕ × ℝ =>
                Observation.received p.1 p.2.1.1 p.2.2.1 p.2.2.2)
              (fun _ : Unit => Observation.timer)))) ∘ RunMeasurable.obsEmbed := by
    funext o; cases o <;> rfl
  rw [heq]
  refine (Measurable.sumElim
    (measurable_obs_handed_local measurable_fst measurable_snd)
    (Measurable.sumElim
      (measurable_obs_asked_local measurable_fst (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd))
      (Measurable.sumElim
        (measurable_obs_received_local measurable_fst
          (measurable_fst.comp (measurable_fst.comp measurable_snd))
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        measurable_const))).comp (comap_measurable _)

private theorem measurable_forgetEvent [MeasurableSpace H] [MeasurableSpace Msg] :
    Measurable (forgetEvent (H := H) (R := R) (Msg := Msg)) :=
  measurable_event_mk_local measurable_event_reading_local
    (measurable_forgetObservation.comp measurable_event_observation_local)

/-- Lifting a measurable uncoded solution via `Solution.toCoded` produces a
`CodedMeasurableSolution`. -/
theorem MeasurableSolution.toCoded [MeasurableSpace H] [MeasurableSpace Msg]
    {σ : Solution H R Msg} (hσ : MeasurableSolution σ) :
    CodedMeasurableSolution σ.toCoded := by
  intro h
  have hact : Measurable fun v : List (Event H R (Msg × CodedSend)) =>
      σ h (v.map forgetEvent) :=
    (hσ h).comp (RunMeasurable.measurable_list_map
      (measurable_forgetEvent.comp measurable_snd) measurable_id)
  have hsends_act : Measurable fun v : List (Event H R (Msg × CodedSend)) =>
      (σ h (v.map forgetEvent)).sends :=
    ((comap_measurable _).fst).comp hact
  have htimers_act : Measurable fun v : List (Event H R (Msg × CodedSend)) =>
      (σ h (v.map forgetEvent)).timers :=
    ((comap_measurable _).snd.fst).comp hact
  have hplays_act : Measurable fun v : List (Event H R (Msg × CodedSend)) =>
      (σ h (v.map forgetEvent)).plays :=
    ((comap_measurable _).snd.snd).comp hact
  refine RunMeasurable.measurable_codedAction_mk ?_ htimers_act hplays_act
  refine RunMeasurable.measurable_list_map ?_ hsends_act
  exact (measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((Measurable.of_discrete (f := CodedSend.raw)).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))

end CodedMeasurableDef

/-! ## 3. Exact uncoded simulator and full `CodedState` reconstruction -/

section CodedSimulation

variable {H : Type} {R : ℕ} {Msg : Type}

/-- Single-event step reconstructing a host's coded view, received FEC symbols,
and coded held-frame set from an event of the uncoded simulator run. -/
def codedSimStep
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
from its event history in the uncoded simulator run. -/
def codedSimView (v : List (Event H R (Msg × CodedSend))) :
    List (Event H R (Msg × CodedSend)) × (FecGroup → Finset ℕ) × Finset ℕ :=
  v.foldl codedSimStep ([], fun _ => ∅, ∅)

private theorem codedSimView_append_singleton
    (v : List (Event H R (Msg × CodedSend))) (e : Event H R (Msg × CodedSend)) :
    codedSimView (v ++ [e]) = codedSimStep (codedSimView v) e := by
  simp [codedSimView, List.foldl_append]

/-- Uncoded simulator on `Msg × CodedSend` matching a coded solution `τ` step
for step. -/
def codedSimUncoded (τ : CodedSolution H R Msg) (lookahead : ℕ+) :
    Solution H R (Msg × CodedSend) :=
  fun h v =>
    let r := codedSimView v
    let act := τ h r.1
    { sends := act.sends.map fun x =>
        let s' := x.2.2.authorize r.2.2
        (x.1, (x.2.1, s'), s'.needs)
      timers := act.timers
      plays := fun k => playable lookahead r.2.2 (act.plays k) }

/-- Sequence of coded frame-cost charges produced by host `h` along its
simulator event history. -/
def codedHostSendCosts (τ : CodedSolution H R Msg) (h : H)
    (v : List (Event H R (Msg × CodedSend))) : List ℕ :=
  (v.foldl
    (fun acc e =>
      let r' := codedSimStep acc.1 e
      (r', acc.2 ++ (τ h r'.1).sends.map fun x => (x.2.2.authorize r'.2.2).cost))
    (([], fun _ => ∅, ∅), [])).2

private theorem codedHostSendCosts_fst (τ : CodedSolution H R Msg) (h : H)
    (v : List (Event H R (Msg × CodedSend)))
    (r0 : List (Event H R (Msg × CodedSend)) × (FecGroup → Finset ℕ) × Finset ℕ)
    (c0 : List ℕ) :
    (v.foldl
      (fun acc e =>
        let r' := codedSimStep acc.1 e
        (r', acc.2 ++ (τ h r'.1).sends.map fun x => (x.2.2.authorize r'.2.2).cost))
      (r0, c0)).1 = v.foldl codedSimStep r0 := by
  induction v generalizing r0 c0 with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    exact ih _ _

private theorem codedHostSendCosts_append_singleton (τ : CodedSolution H R Msg) (h : H)
    (v : List (Event H R (Msg × CodedSend))) (e : Event H R (Msg × CodedSend)) :
    codedHostSendCosts τ h (v ++ [e]) =
      codedHostSendCosts τ h v ++
        let r' := codedSimStep (codedSimView v) e
        (τ h r'.1).sends.map fun x => (x.2.2.authorize r'.2.2).cost := by
  simp only [codedHostSendCosts, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [codedHostSendCosts_fst]
  rfl

/-- Single-entry step replacing each simulator `Sent` ledger entry's frame count
by the corresponding coded send cost. -/
def codedReconstructSentStep [DecidableEq H] (costs : H → List ℕ)
    (acc : List (Sent H) × (H → ℕ)) (s : Sent H) : List (Sent H) × (H → ℕ) :=
  (acc.1 ++ [⟨s.time, s.origin, s.destination, (costs s.origin)[acc.2 s.origin]?.getD 0⟩],
    Function.update acc.2 s.origin (acc.2 s.origin + 1))

/-- Reconstruct the coded `Sent` ledger from per-host coded send costs and the
simulator's `Sent` ledger. -/
def codedReconstructSent [DecidableEq H] (costs : H → List ℕ) (l : List (Sent H)) :
    List (Sent H) :=
  (l.foldl (codedReconstructSentStep costs) ([], fun _ => 0)).1

private theorem codedReconstructSentStep_idx [DecidableEq H] (costs : H → List ℕ)
    (l : List (Sent H)) (acc : List (Sent H)) (idx : H → ℕ) (h' : H) :
    (l.foldl (codedReconstructSentStep costs) (acc, idx)).2 h'
      = idx h' + l.countP (fun s => decide (s.origin = h')) := by
  induction l generalizing acc idx with
  | nil => simp
  | cons s ls ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    by_cases h : s.origin = h'
    · subst h
      simp only [codedReconstructSentStep, Function.update_self, decide_true, ↓reduceIte]
      omega
    · simp only [codedReconstructSentStep, Function.update_of_ne (Ne.symm h),
        decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem codedReconstructSentStep_congr [DecidableEq H]
    (costs₁ costs₂ : H → List ℕ) (l : List (Sent H)) (acc : List (Sent H)) (idx : H → ℕ)
    (hcongr : ∀ h' k, k < idx h' + l.countP (fun s => decide (s.origin = h')) →
      (costs₁ h')[k]? = (costs₂ h')[k]?) :
    l.foldl (codedReconstructSentStep costs₁) (acc, idx)
      = l.foldl (codedReconstructSentStep costs₂) (acc, idx) := by
  induction l generalizing acc idx with
  | nil => rfl
  | cons s ls ih =>
    rw [List.foldl_cons, List.foldl_cons]
    have hcur : (costs₁ s.origin)[idx s.origin]? = (costs₂ s.origin)[idx s.origin]? := by
      refine hcongr s.origin (idx s.origin) ?_
      rw [List.countP_cons]
      simp only [decide_true, ↓reduceIte]
      omega
    have hstep : codedReconstructSentStep costs₁ (acc, idx) s
        = codedReconstructSentStep costs₂ (acc, idx) s := by
      simp only [codedReconstructSentStep, hcur]
    rw [hstep]
    refine ih _ _ fun h' k hk => hcongr h' k ?_
    rw [List.countP_cons]
    by_cases h : s.origin = h'
    · subst h
      simp only [Function.update_self, decide_true, ↓reduceIte] at hk ⊢
      omega
    · simp only [Function.update_of_ne (Ne.symm h), decide_eq_false h, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero] at hk ⊢
      exact hk

private theorem codedReconstructSentStep_append_origin [DecidableEq H]
    (costs : H → List ℕ) (h : H) (t : Time) (cheld : Finset ℕ)
    (sends : List (H × Msg × CodedSend))
    (uframes : H × Msg × CodedSend → ℕ)
    (acc : List (Sent H)) (idx : H → ℕ) (pref : List ℕ)
    (hidx : idx h = pref.length)
    (hcosts : costs h = pref ++ sends.map fun x => (x.2.2.authorize cheld).cost) :
    ((sends.map fun x => (⟨t, h, x.1, uframes x⟩ : Sent H)).foldl
        (codedReconstructSentStep costs) (acc, idx)).1
      = acc ++ sends.map fun x => ⟨t, h, x.1, (x.2.2.authorize cheld).cost⟩ := by
  induction sends generalizing acc idx pref with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hget : (costs h)[idx h]? = some ((x.2.2.authorize cheld).cost) := by
      rw [hcosts, hidx, List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    have hstep : codedReconstructSentStep costs (acc, idx) ⟨t, h, x.1, uframes x⟩
        = (acc ++ [⟨t, h, x.1, (x.2.2.authorize cheld).cost⟩],
            Function.update idx h (idx h + 1)) := by
      simp only [codedReconstructSentStep, hget, Option.getD_some]
    rw [hstep]
    have hih := ih (acc ++ [⟨t, h, x.1, (x.2.2.authorize cheld).cost⟩])
      (Function.update idx h (idx h + 1))
      (pref ++ [(x.2.2.authorize cheld).cost])
      (by simp [hidx])
      (by rw [hcosts, List.map_cons, List.append_assoc, List.singleton_append])
    rw [hih, List.append_assoc, List.singleton_append]

/-- Reconstruct the full `CodedState` of `τ` from a state of `codedSimUncoded τ`. -/
def codedReconstructState [DecidableEq H] (τ : CodedSolution H R Msg)
    (ust : State H R (Msg × CodedSend)) : CodedState H R Msg :=
  { views := fun h => (codedSimView (ust.views h)).1
    handedNext := ust.handedNext
    askedNext := ust.askedNext
    inFlight := ust.inFlight.map fun m =>
      ⟨m.arrival, m.reached, m.origin, m.destination, m.contents, m.contents.2.rawFrames⟩
    timers := ust.timers
    sentCount := ust.sentCount
    held := fun h => (codedSimView (ust.views h)).2.2
    plays := ust.plays
    sent := codedReconstructSent (fun h => codedHostSendCosts τ h (ust.views h)) ust.sent
    symbols := fun h => (codedSimView (ust.views h)).2.1 }

private def simMapInFlight (m : InFlight H (Msg × CodedSend)) :
    InFlight H (Msg × CodedSend) :=
  ⟨m.arrival, m.reached, m.origin, m.destination, m.contents, m.contents.2.needs⟩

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

private structure SimStateCore (cst : CodedState H R Msg)
    (ust : State H R (Msg × CodedSend)) : Prop where
  views : ∀ h, codedSimView (ust.views h) = (cst.views h, cst.symbols h, cst.held h)
  held_sub : ∀ h, cst.held h ⊆ ust.held h
  syms_sub : ∀ h g, ∀ i ∈ cst.symbols h g, g.needs i ⊆ ust.held h
  handedNext : ust.handedNext = cst.handedNext
  askedNext : ust.askedNext = cst.askedNext
  timers : ust.timers = cst.timers
  sentCount : ust.sentCount = cst.sentCount
  plays : ust.plays = cst.plays
  inFlight : ust.inFlight = cst.inFlight.map simMapInFlight
  inFlight_raw : ∀ m ∈ cst.inFlight, m.frames = m.contents.2.rawFrames

private structure SimState [DecidableEq H] (τ : CodedSolution H R Msg)
    (cst : CodedState H R Msg) (ust : State H R (Msg × CodedSend)) : Prop
    extends SimStateCore cst ust where
  sent_len : ∀ h, ust.sent.countP (fun s => decide (s.origin = h))
    = (codedHostSendCosts τ h (ust.views h)).length
  sent_rec : codedReconstructSent (fun h => codedHostSendCosts τ h (ust.views h)) ust.sent
    = cst.sent

private theorem simStateCore_due {cst : CodedState H R Msg}
    {ust : State H R (Msg × CodedSend)} (hsim : SimStateCore cst ust) :
    ust.due = cst.toState.due := by
  simp [State.due, hsim.handedNext, hsim.askedNext, hsim.inFlight, hsim.timers]

private theorem simStateCore_key [DecidableEq H] (w : World H R)
    {cst : CodedState H R Msg} {ust : State H R (Msg × CodedSend)}
    (hsim : SimStateCore cst ust) :
    ust.key w = cst.toState.key w := by
  funext e
  cases e <;>
    simp [State.key, hsim.inFlight, hsim.timers, simMapInFlight, Option.map_map, Function.comp_def]

private theorem simStateCore_send [DecidableEq H] (w : World H R)
    (h : H) (t : Time) (j : H) (msg : Msg) (s : CodedSend) (uheld : Finset ℕ)
    (hs : s.needs ⊆ uheld) {cst : CodedState H R Msg} {ust : State H R (Msg × CodedSend)}
    (hsim : SimStateCore cst ust) :
    SimStateCore (cst.send w h t j msg s)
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
      inFlight := ?_
      inFlight_raw := ?_ }
  · simp only [CodedState.send, State.send, hsim.sentCount, hsim.inFlight, hfilt]
    cases w.network.deliver h j t (cst.sentCount h j) with
    | none => rfl
    | some a => simp [simMapInFlight]
  · intro m hm
    simp only [CodedState.send] at hm
    cases hdel : w.network.deliver h j t (cst.sentCount h j) with
    | none =>
      simp only [hdel] at hm
      exact hsim.inFlight_raw m hm
    | some a =>
      simp only [hdel, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hsim.inFlight_raw m hm
      · rfl

private theorem simStateCore_sendAll [DecidableEq H] (w : World H R)
    (h : H) (t : Time) (cheld uheld : Finset ℕ) (hsub : cheld ⊆ uheld) :
    ∀ (sends : List (H × Msg × CodedSend)) (cst : CodedState H R Msg)
      (ust : State H R (Msg × CodedSend)),
      SimStateCore cst ust →
      SimStateCore (cst.sendAll w h t cheld sends)
        (ust.sendAll w h t uheld (sends.map fun x =>
          let s' := x.2.2.authorize cheld; (x.1, (x.2.1, s'), s'.needs)))
  | [], _, _, hsim => hsim
  | x :: l, cst, ust, hsim => by
    have hs' : (x.2.2.authorize cheld).needs ⊆ uheld :=
      (CodedSend.needs_authorize cheld x.2.2).trans hsub
    exact simStateCore_sendAll w h t cheld uheld hsub l _ _
      (simStateCore_send w h t x.1 x.2.1 (x.2.2.authorize cheld) uheld hs' hsim)

private theorem state_sendAll_views [DecidableEq H] (w : World H R)
    (h : H) (t : Time) (held : Finset ℕ) :
    ∀ (sends : List (H × (Msg × CodedSend) × Finset ℕ)) (ust : State H R (Msg × CodedSend)),
      (ust.sendAll w h t held sends).views = ust.views
  | [], _ => rfl
  | x :: l, ust => by
    change ((ust.send w h t x.1 x.2.1 (x.2.2.filter (· ∈ held))).sendAll w h t held l).views = _
    rw [state_sendAll_views w h t held l]
    rfl

private theorem state_sendAll_sent [DecidableEq H] (w : World H R)
    (h : H) (t : Time) (held : Finset ℕ) :
    ∀ (sends : List (H × (Msg × CodedSend) × Finset ℕ)) (ust : State H R (Msg × CodedSend)),
      (ust.sendAll w h t held sends).sent
        = ust.sent ++ sends.map fun x => ⟨t, h, x.1, (x.2.2.filter (· ∈ held)).card⟩
  | [], ust => by simp [State.sendAll]
  | x :: l, ust => by
    change ((ust.send w h t x.1 x.2.1 (x.2.2.filter (· ∈ held))).sendAll w h t held l).sent = _
    rw [state_sendAll_sent w h t held l]
    simp [State.send, List.append_assoc]

private theorem codedState_sendAll_sent [DecidableEq H] (w : World H R)
    (h : H) (t : Time) (cheld : Finset ℕ) :
    ∀ (sends : List (H × Msg × CodedSend)) (cst : CodedState H R Msg),
      (cst.sendAll w h t cheld sends).sent
        = cst.sent ++ sends.map fun x => ⟨t, h, x.1, (x.2.2.authorize cheld).cost⟩
  | [], cst => by simp [CodedState.sendAll]
  | x :: l, cst => by
    change ((cst.send w h t x.1 x.2.1 (x.2.2.authorize cheld)).sendAll w h t cheld l).sent = _
    rw [codedState_sendAll_sent w h t cheld l]
    simp [CodedState.send, List.append_assoc]

private theorem simState_handle [DecidableEq H] (τ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) {cst : CodedState H R Msg}
    {ust : State H R (Msg × CodedSend)} (hsim : SimState τ cst ust)
    (h : H) (t : Time) (cobs uobs : Observation H R (Msg × CodedSend))
    (hstep : codedSimStep (cst.views h, cst.symbols h, cst.held h)
        ⟨(w.clock h).read t, uobs⟩
      = (cst.views h ++ [⟨(w.clock h).read t, cobs⟩],
          cst.symbolsAfter h cobs, cst.held h ∪ cobs.frames))
    (hsub : cst.held h ∪ cobs.frames ⊆ ust.held h ∪ uobs.frames)
    (hsyms : ∀ g, ∀ i ∈ cst.symbolsAfter h cobs g, g.needs i ⊆ ust.held h ∪ uobs.frames)
    (hasked : (∃ r out rep, cobs = .asked r out rep ∧ uobs = .asked r out rep) ∨
      ((∀ r out rep, cobs ≠ .asked r out rep) ∧ (∀ r out rep, uobs ≠ .asked r out rep))) :
    SimState τ (cst.handle τ w lookahead h t cobs)
      (ust.handle (codedSimUncoded τ lookahead) w lookahead h t uobs) := by
  have hrec : codedSimView (ust.views h ++ [⟨(w.clock h).read t, uobs⟩])
      = (cst.views h ++ [⟨(w.clock h).read t, cobs⟩],
          cst.symbolsAfter h cobs, cst.held h ∪ cobs.frames) := by
    rw [codedSimView_append_singleton, hsim.views h, hstep]
  have hobs : SimStateCore (cst.observe w h t cobs)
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
        inFlight := hsim.inFlight
        inFlight_raw := hsim.inFlight_raw }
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
  set csends := (τ h (cst.views h ++ [⟨(w.clock h).read t, cobs⟩])).sends
  set cheld := cst.held h ∪ cobs.frames
  set uheld := ust.held h ∪ uobs.frames
  have hsend := simStateCore_sendAll w h t cheld uheld hsub csends _ _ hobs
  have hact_sends : ((codedSimUncoded τ lookahead) h
        (ust.views h ++ [⟨(w.clock h).read t, uobs⟩])).sends
      = csends.map fun x =>
          let s' := x.2.2.authorize cheld
          (x.1, (x.2.1, s'), s'.needs) := by
    simp [codedSimUncoded, hrec, csends, cheld]
  have hact_timers : ((codedSimUncoded τ lookahead) h
        (ust.views h ++ [⟨(w.clock h).read t, uobs⟩])).timers
      = (τ h (cst.views h ++ [⟨(w.clock h).read t, cobs⟩])).timers := by
    simp [codedSimUncoded, hrec]
  have hact_plays : ∀ k, ((codedSimUncoded τ lookahead) h
        (ust.views h ++ [⟨(w.clock h).read t, uobs⟩])).plays k
      = playable lookahead cheld
          ((τ h (cst.views h ++ [⟨(w.clock h).read t, cobs⟩])).plays k) := fun k => by
    simp [codedSimUncoded, hrec, cheld]
  have hviews_after :
      (ust.handle (codedSimUncoded τ lookahead) w lookahead h t uobs).views
        = Function.update ust.views h (ust.views h ++ [⟨(w.clock h).read t, uobs⟩]) := by
    simp only [State.handle, state_sendAll_views]
  have hcosts_after : ∀ h',
      codedHostSendCosts τ h'
          ((ust.handle (codedSimUncoded τ lookahead) w lookahead h t uobs).views h')
        = if h' = h then
            codedHostSendCosts τ h (ust.views h)
              ++ csends.map fun x => (x.2.2.authorize cheld).cost
          else codedHostSendCosts τ h' (ust.views h') := by
    intro h'
    rw [hviews_after]
    by_cases hh : h' = h
    · subst hh
      simp only [Function.update_self, ↓reduceIte, codedHostSendCosts_append_singleton,
        hsim.views h', hstep, csends, cheld]
    · simp only [Function.update_of_ne hh, ite_eq_right hh]
  let uframes : H × Msg × CodedSend → ℕ :=
    fun x => ((x.2.2.authorize cheld).needs.filter (· ∈ uheld)).card
  have husent_after :
      (ust.handle (codedSimUncoded τ lookahead) w lookahead h t uobs).sent
        = ust.sent ++ csends.map fun x => (⟨t, h, x.1, uframes x⟩ : Sent H) := by
    simp only [State.handle, hact_sends, state_sendAll_sent, List.map_map, Function.comp_def,
      uframes, uheld]
  have hcsent_after :
      (cst.handle τ w lookahead h t cobs).sent
        = cst.sent ++ csends.map fun x => ⟨t, h, x.1, (x.2.2.authorize cheld).cost⟩ := by
    simp only [CodedState.handle, codedState_sendAll_sent, CodedState.observe, csends, cheld]
  refine
    { toSimStateCore :=
        { views := fun h' => by
            simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.views h'
          held_sub := fun h' => by
            simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.held_sub h'
          syms_sub := fun h' g i hi => by
            simp only [CodedState.handle, State.handle, hact_sends] at hi ⊢
            exact hsend.syms_sub h' g i hi
          handedNext := by
            simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.handedNext
          askedNext := by
            simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.askedNext
          timers := by
            simp only [CodedState.handle, State.handle, hact_sends, hact_timers]
            exact congrArg (· ++ _) hsend.timers
          sentCount := by
            simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.sentCount
          plays := ?_
          inFlight := by
            simp only [CodedState.handle, State.handle, hact_sends]; exact hsend.inFlight
          inFlight_raw := by
            simp only [CodedState.handle]; exact hsend.inFlight_raw }
      sent_len := ?_
      sent_rec := ?_ }
  · simp only [CodedState.handle, State.handle, hact_sends]
    rcases hasked with ⟨r, out, rep, rfl, rfl⟩ | ⟨hc, hu⟩
    · funext r' k
      have hp := congrFun (congrFun hsend.plays r') k
      dsimp only
      split_ifs
      · rw [hact_plays]
        exact playable_playable_of_subset lookahead hsub _
      · rfl
      · exact hp
    · cases cobs <;> cases uobs
      all_goals try exact absurd rfl (hc _ _ _)
      all_goals try exact absurd rfl (hu _ _ _)
      all_goals exact hsend.plays
  · intro h'
    rw [husent_after, hcosts_after h', List.countP_append, hsim.sent_len h']
    by_cases hh : h' = h
    · subst hh
      have hcp : (csends.map fun x => (⟨t, h', x.1, uframes x⟩ : Sent H)).countP
          (fun s => decide (s.origin = h')) = csends.length := by
        rw [List.countP_map]
        simp [Function.comp_def]
      simp [hcp]
    · have hcp : (csends.map fun x => (⟨t, h, x.1, uframes x⟩ : Sent H)).countP
          (fun s => decide (s.origin = h')) = 0 := by
        rw [List.countP_map]
        have hne : h ≠ h' := Ne.symm hh
        simp [Function.comp_def, hne]
      simp [hh, hcp]
  · rw [husent_after, hcsent_after]
    unfold codedReconstructSent
    rw [List.foldl_append]
    set c1 : H → List ℕ := fun h' =>
      codedHostSendCosts τ h'
        ((ust.handle (codedSimUncoded τ lookahead) w lookahead h t uobs).views h')
    set c0 : H → List ℕ := fun h' => codedHostSendCosts τ h' (ust.views h')
    have hcongr : ust.sent.foldl (codedReconstructSentStep c1) ([], fun _ => 0)
        = ust.sent.foldl (codedReconstructSentStep c0) ([], fun _ => 0) := by
      refine codedReconstructSentStep_congr c1 c0 ust.sent [] (fun _ => 0) fun h' k hk => ?_
      rw [Nat.zero_add, hsim.sent_len h'] at hk
      have hc1 : c1 h' = if h' = h then
          c0 h ++ csends.map fun x => (x.2.2.authorize cheld).cost else c0 h' :=
        hcosts_after h'
      rw [hc1]
      by_cases hh : h' = h
      · subst hh
        simp only [↓reduceIte]
        exact List.getElem?_append_left hk
      · simp only [ite_eq_right hh]
    rw [hcongr]
    set prefFold := ust.sent.foldl (codedReconstructSentStep c0) ([], fun _ => 0)
    have hfst : prefFold.1 = cst.sent := hsim.sent_rec
    have hsnd : prefFold.2 h = (c0 h).length := by
      simpa [prefFold, c0] using (codedReconstructSentStep_idx c0 ust.sent [] (fun _ => 0) h).trans
        (by rw [Nat.zero_add, hsim.sent_len h])
    have hc1h : c1 h = c0 h ++ csends.map fun x => (x.2.2.authorize cheld).cost := by
      simpa [c1, c0] using hcosts_after h
    have hpair : prefFold = (prefFold.1, prefFold.2) := Prod.eta prefFold |>.symm
    rw [hpair, hfst]
    exact codedReconstructSentStep_append_origin c1 h t cheld csends uframes cst.sent prefFold.2
      (c0 h) hsnd hc1h

private theorem simState_step [DecidableEq H] (τ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) {cst : CodedState H R Msg}
    {ust : State H R (Msg × CodedSend)} (hsim : SimState τ cst ust) :
    SimState τ (cst.step τ w lookahead) (ust.step (codedSimUncoded τ lookahead) w lookahead) := by
  unfold CodedState.step State.step
  rw [simStateCore_key w hsim.toSimStateCore, simStateCore_due hsim.toSimStateCore]
  rcases earliest (cst.toState.key w) cst.toState.due with _ | (b | ⟨r, b⟩ | p | p)
  · exact hsim
  · have hh := simState_handle τ w lookahead hsim w.sender (w.source.handed b)
      (.handed ((w.source.brings b).map fun n => (n, w.target n)) (w.source.reported b))
      (.handed ((w.source.brings b).map fun n => (n, w.target n)) (w.source.reported b))
      (by simp [codedSimStep, CodedState.symbolsAfter])
      (Finset.union_subset_union_left (hsim.held_sub w.sender))
      (fun g i hi => (hsim.syms_sub w.sender g i hi).trans Finset.subset_union_left)
      (Or.inr ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
    exact
      { toSimStateCore :=
          { views := hh.views
            held_sub := hh.held_sub
            syms_sub := hh.syms_sub
            handedNext := rfl
            askedNext := hh.askedNext
            timers := hh.timers
            sentCount := hh.sentCount
            plays := hh.plays
            inFlight := hh.inFlight
            inFlight_raw := hh.inFlight_raw }
        sent_len := hh.sent_len
        sent_rec := hh.sent_rec }
  · have hh := simState_handle τ w lookahead hsim (w.host r) ((w.speaker r).asked b)
      (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))
      (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))
      (by simp [codedSimStep, CodedState.symbolsAfter, Observation.frames])
      (by simpa [Observation.frames] using hsim.held_sub (w.host r))
      (fun g i hi => by
        simpa [CodedState.symbolsAfter, Observation.frames] using hsim.syms_sub (w.host r) g i hi)
      (Or.inl ⟨r, (w.speaker r).block b, (w.speaker r).reported b, rfl, rfl⟩)
    exact
      { toSimStateCore :=
          { views := hh.views
            held_sub := hh.held_sub
            syms_sub := hh.syms_sub
            handedNext := hh.handedNext
            askedNext := by simp [hsim.askedNext]
            timers := hh.timers
            sentCount := hh.sentCount
            plays := hh.plays
            inFlight := hh.inFlight
            inFlight_raw := hh.inFlight_raw }
        sent_len := hh.sent_len
        sent_rec := hh.sent_rec }
  · dsimp only
    have hget : ust.inFlight[p]? = cst.inFlight[p]?.map simMapInFlight := by
      simp [hsim.inFlight]
    rw [hget]
    rcases hm : cst.inFlight[p]? with _ | m
    · exact hsim
    · dsimp only
      have herase : SimState τ
          ({ cst with inFlight := cst.inFlight.eraseIdx p } : CodedState H R Msg)
          ({ ust with inFlight := ust.inFlight.eraseIdx p } : State H R (Msg × CodedSend)) :=
        { toSimStateCore :=
            { views := hsim.views
              held_sub := hsim.held_sub
              syms_sub := hsim.syms_sub
              handedNext := hsim.handedNext
              askedNext := hsim.askedNext
              timers := hsim.timers
              sentCount := hsim.sentCount
              plays := hsim.plays
              inFlight := by simp [hsim.inFlight, List.eraseIdx_map]
              inFlight_raw := fun x hx =>
                hsim.inFlight_raw x (List.mem_of_mem_eraseIdx hx) }
          sent_len := hsim.sent_len
          sent_rec := hsim.sent_rec }
      obtain ⟨arr, rch, orig, dst, ⟨msg, sd⟩, rawF⟩ := m
      cases sd with
      | raw F =>
        exact simState_handle τ w lookahead herase dst arr
          (.received orig (msg, .raw F) F ((w.clock dst).read rch))
          (.received orig (msg, .raw F) F ((w.clock dst).read rch))
          (by simp [codedSimStep, CodedState.symbolsAfter, Observation.frames])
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
        · simp only [codedSimStep, CodedState.symbolsAfter, Observation.frames]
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
      have herase : SimState τ
          ({ cst with timers := cst.timers.eraseIdx p } : CodedState H R Msg)
          ({ ust with timers := ust.timers.eraseIdx p } : State H R (Msg × CodedSend)) :=
        { toSimStateCore :=
            { views := hsim.views
              held_sub := hsim.held_sub
              syms_sub := hsim.syms_sub
              handedNext := hsim.handedNext
              askedNext := hsim.askedNext
              timers := by simp [hsim.timers]
              sentCount := hsim.sentCount
              plays := hsim.plays
              inFlight := hsim.inFlight
              inFlight_raw := hsim.inFlight_raw }
          sent_len := hsim.sent_len
          sent_rec := hsim.sent_rec }
      exact simState_handle τ w lookahead herase u.host u.time .timer .timer
        (by simp [codedSimStep, CodedState.symbolsAfter, Observation.frames])
        (by simpa [Observation.frames] using hsim.held_sub u.host)
        (fun g i hi => by
          simpa [CodedState.symbolsAfter, Observation.frames] using hsim.syms_sub u.host g i hi)
        (Or.inr ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)

private theorem toSimUncoded_simState [DecidableEq H] (τ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) :
    ∀ n, SimState τ (τ.states w lookahead n) ((codedSimUncoded τ lookahead).states w lookahead n)
  | 0 =>
    { toSimStateCore :=
        { views := fun _ => rfl
          held_sub := fun _ => Finset.Subset.refl _
          syms_sub := fun _ _ _ hi => by simp [CodedSolution.states, CodedState.start] at hi
          handedNext := rfl
          askedNext := rfl
          timers := rfl
          sentCount := rfl
          plays := rfl
          inFlight := rfl
          inFlight_raw := fun _ hm => by
            simp [CodedSolution.states, CodedState.start, State.start] at hm }
      sent_len := fun _ => rfl
      sent_rec := rfl }
  | n + 1 => simState_step τ w lookahead (toSimUncoded_simState τ w lookahead n)

private theorem simState_reconstruct_eq [DecidableEq H] {τ : CodedSolution H R Msg}
    {cst : CodedState H R Msg} {ust : State H R (Msg × CodedSend)}
    (hsim : SimState τ cst ust) :
    codedReconstructState τ ust = cst := by
  cases cst with
  | mk toSt syms =>
    cases toSt with
    | mk views handedNext askedNext inFlight timers sentCount held plays sent =>
      unfold codedReconstructState
      have hviews : (fun h => (codedSimView (ust.views h)).1) = views :=
        funext fun h => by rw [hsim.views h]
      have hsyms : (fun h => (codedSimView (ust.views h)).2.1) = syms :=
        funext fun h => by rw [hsim.views h]
      have hheld : (fun h => (codedSimView (ust.views h)).2.2) = held :=
        funext fun h => by rw [hsim.views h]
      have hinF : (ust.inFlight.map fun m =>
          (⟨m.arrival, m.reached, m.origin, m.destination, m.contents,
            m.contents.2.rawFrames⟩ : InFlight H (Msg × CodedSend))) = inFlight := by
        rw [hsim.inFlight, List.map_map]
        have hcongr : List.map
            ((fun m : InFlight H (Msg × CodedSend) =>
              (⟨m.arrival, m.reached, m.origin, m.destination, m.contents,
                m.contents.2.rawFrames⟩ : InFlight H (Msg × CodedSend))) ∘ simMapInFlight)
            inFlight = List.map id inFlight := by
          refine List.map_congr_left fun m hm => ?_
          have hraw := hsim.inFlight_raw m hm
          cases m
          simp only [Function.comp_def, simMapInFlight, id_eq, InFlight.mk.injEq,
            true_and] at hraw ⊢
          exact hraw.symm
        rw [hcongr, List.map_id]
      have hhn : ust.handedNext = handedNext := hsim.handedNext
      have han : ust.askedNext = askedNext := hsim.askedNext
      have htm : ust.timers = timers := hsim.timers
      have hsc : ust.sentCount = sentCount := hsim.sentCount
      have hpl : ust.plays = plays := hsim.plays
      have hsn : codedReconstructSent (fun h => codedHostSendCosts τ h (ust.views h)) ust.sent
          = sent := hsim.sent_rec
      simp only [hviews, hsyms, hheld, hinF, hhn, han, htm, hsc, hpl, hsn]

private theorem simUncoded_reconstruct_eq [DecidableEq H] (τ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) (n : ℕ) :
    codedReconstructState τ ((codedSimUncoded τ lookahead).states w lookahead n)
      = τ.states w lookahead n :=
  simState_reconstruct_eq (toSimUncoded_simState τ w lookahead n)

private theorem simUncoded_plays_eq [DecidableEq H] (τ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) :
    (codedSimUncoded τ lookahead).plays w lookahead = τ.plays w lookahead := by
  funext r k
  unfold Solution.plays CodedSolution.plays
  have hasked : ∀ n, ((codedSimUncoded τ lookahead).states w lookahead n).askedNext r
      = (τ.states w lookahead n).askedNext r := fun n =>
    congrFun (toSimUncoded_simState τ w lookahead n).askedNext r
  have hiff : (∃ n, k < (w.speaker r).first
        (((codedSimUncoded τ lookahead).states w lookahead n).askedNext r))
      ↔ (∃ n, k < (w.speaker r).first ((τ.states w lookahead n).askedNext r)) := by
    simp only [hasked]
  by_cases h : ∃ n, k < (w.speaker r).first ((τ.states w lookahead n).askedNext r)
  · have h' : ∃ n, k < (w.speaker r).first
        (((codedSimUncoded τ lookahead).states w lookahead n).askedNext r) := hiff.mpr h
    rw [dite_eq_left h', dite_eq_left h]
    have hfind : Nat.find h' = Nat.find h := by
      congr 1; funext n; rw [hasked n]
    rw [hfind]
    exact congrFun (congrFun (toSimUncoded_simState τ w lookahead (Nat.find h)).plays r) k
  · have h' : ¬ ∃ n, k < (w.speaker r).first
        (((codedSimUncoded τ lookahead).states w lookahead n).askedNext r) := mt hiff.mp h
    rw [dite_eq_right h', dite_eq_right h]

private theorem simUncoded_cost_eq [DecidableEq H] (τ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) (c : Weights) :
    (codedSimUncoded τ lookahead).cost w lookahead c = τ.cost w lookahead c := by
  unfold Solution.cost CodedSolution.cost
  rw [simUncoded_plays_eq]

end CodedSimulation

/-! ## 4. Measurability of the simulator and `CodedState` reconstruction -/

section SimulatorMeasurable

variable {H : Type} {R : ℕ} {Msg : Type}

private theorem measurable_prod_sumElim {α β₁ β₂ γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace γ]
    {f₁ : α × β₁ → γ} {f₂ : α × β₂ → γ} (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    Measurable fun p : α × (β₁ ⊕ β₂) =>
      Sum.elim (fun b₁ => f₁ (p.1, b₁)) (fun b₂ => f₂ (p.1, b₂)) p.2 := by
  have heq : (fun p : α × (β₁ ⊕ β₂) =>
        Sum.elim (fun b₁ => f₁ (p.1, b₁)) (fun b₂ => f₂ (p.1, b₂)) p.2)
      = (Sum.elim f₁ f₂) ∘ (MeasurableEquiv.prodSumDistrib α β₁ β₂) := by
    funext ⟨a, s⟩; cases s <;> rfl
  rw [heq]
  exact (Measurable.sumElim h₁ h₂).comp (MeasurableEquiv.prodSumDistrib α β₁ β₂).measurable

private theorem measurable_list_nat_toFinset :
    Measurable (fun l : List ℕ => l.toFinset) := by
  intro s _
  have heq_pre : (fun l : List ℕ => l.toFinset) ⁻¹' s
      = ⋃ l ∈ {l : List ℕ | l.toFinset ∈ s}, ({l} : Set (List ℕ)) := by
    ext l; simp
  rw [heq_pre]
  refine MeasurableSet.biUnion (Set.to_countable _) fun l _ => ?_
  have hsing : ({l} : Set (List ℕ))
      = {x : List ℕ | x.length = l.length} ∩ ⋂ k : ℕ, {x : List ℕ | x[k]? = l[k]?} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => h ▸ ⟨rfl, fun _ => rfl⟩, fun ⟨_, hget⟩ => List.ext_getElem? hget⟩
  rw [hsing]
  refine ((measurableSet_singleton l.length).preimage
    (RunMeasurable.measurable_list_length measurable_id)).inter
    (MeasurableSet.iInter fun k => ?_)
  have hopt : MeasurableSet ({l[k]?} : Set (Option ℕ)) := by
    cases hlk : l[k]? with
    | none =>
      exact (RunMeasurable.measurableSet_option_isSome measurable_id).compl.congr
        (by ext o; cases o <;> simp)
    | some n =>
      have hpre : ({some n} : Set (Option ℕ))
          = {o : Option ℕ | o.isSome} ∩ (fun o : Option ℕ => o.getD 0) ⁻¹' {n} := by
        ext o; cases o <;> simp
      rw [hpre]
      exact (RunMeasurable.measurableSet_option_isSome measurable_id).inter
        ((measurableSet_singleton n).preimage
          (RunMeasurable.measurable_option_getD measurable_const measurable_id))
  exact hopt.preimage (RunMeasurable.measurable_list_getElem?_const measurable_id k)

private theorem measurable_finset_union :
    Measurable fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2 :=
  measurable_from_prod_countable_left fun _ => Measurable.of_discrete

private theorem measurable_authorize :
    Measurable fun p : Finset ℕ × CodedSend => p.2.authorize p.1 :=
  measurable_from_prod_countable_left fun _ => Measurable.of_discrete

section SimViewMeas

variable [MeasurableSpace H] [MeasurableSpace Msg]

private theorem measurable_codedSimStep :
    Measurable fun p :
        (List (Event H R (Msg × CodedSend)) × (FecGroup → Finset ℕ) × Finset ℕ)
          × Event H R (Msg × CodedSend) =>
      codedSimStep (H := H) (R := R) (Msg := Msg) p.1 p.2 := by
  classical
  let Acc := List (Event H R (Msg × CodedSend)) × (FecGroup → Finset ℕ) × Finset ℕ
  let Ev := Event H R (Msg × CodedSend)
  let Base := Acc × Ev
  let bHand : Base × (List (ℕ × ℝ) × ℝ) → Acc := fun q =>
    (q.1.1.1 ++ [q.1.2], q.1.1.2.1, q.1.1.2.2 ∪ (q.2.1.map Prod.fst).toFinset)
  let bAsk : Base × (Fin R × List ℕ × ℝ) → Acc := fun q =>
    (q.1.1.1 ++ [q.1.2], q.1.1.2.1, q.1.1.2.2)
  let bRec : Base × (H × (Msg × CodedSend) × Finset ℕ × ℝ) → Acc := fun q =>
    match q.2.2.1.2 with
    | .raw F =>
        let e' : Ev := ⟨q.1.2.reading, .received q.2.1 q.2.2.1 F q.2.2.2.2⟩
        (q.1.1.1 ++ [e'], q.1.1.2.1, q.1.1.2.2 ∪ F)
    | .fec g i =>
        let syms' := Function.update q.1.1.2.1 g (insert i (q.1.1.2.1 g))
        let br := g.recovered (insert i (q.1.1.2.1 g))
        let e' : Ev := ⟨q.1.2.reading, .received q.2.1 q.2.2.1 br q.2.2.2.2⟩
        (q.1.1.1 ++ [e'], syms', q.1.1.2.2 ∪ br)
  let bTim : Base × Unit → Acc := fun q =>
    (q.1.1.1 ++ [q.1.2], q.1.1.2.1, q.1.1.2.2)
  have heq : (fun p : Base => codedSimStep (H := H) (R := R) (Msg := Msg) p.1 p.2)
      = fun p =>
          Sum.elim (fun x => bHand (p, x))
            (Sum.elim (fun x => bAsk (p, x))
              (Sum.elim (fun x => bRec (p, x))
                (fun x => bTim (p, x)))) (RunMeasurable.obsEmbed p.2.observation) := by
    funext ⟨acc, ⟨rd, obs⟩⟩
    cases obs with
    | handed fs rep => rfl
    | asked r outs rep => rfl
    | received orig contents fs st =>
      cases hsd : contents.2 with
      | raw F => simp [codedSimStep, RunMeasurable.obsEmbed, bRec, hsd]
      | fec g i => simp [codedSimStep, RunMeasurable.obsEmbed, bRec, hsd]
    | timer => rfl
  rw [heq]
  have hbHand : Measurable bHand := by
    have h1 : Measurable fun q : Base × (List (ℕ × ℝ) × ℝ) => q.1.1.1 ++ [q.1.2] :=
      RunMeasurable.measurable_list_append
        (measurable_fst.comp (measurable_fst.comp measurable_fst))
        (RunMeasurable.measurable_list_cons (measurable_snd.comp measurable_fst) measurable_const)
    have h2 : Measurable fun q : Base × (List (ℕ × ℝ) × ℝ) => q.1.1.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
    have hfs : Measurable fun q : Base × (List (ℕ × ℝ) × ℝ) => (q.2.1.map Prod.fst).toFinset :=
      measurable_list_nat_toFinset.comp
        (RunMeasurable.measurable_list_map (measurable_fst.comp measurable_snd)
          (measurable_fst.comp measurable_snd))
    have h3 : Measurable fun q : Base × (List (ℕ × ℝ) × ℝ) =>
        q.1.1.2.2 ∪ (q.2.1.map Prod.fst).toFinset :=
      measurable_finset_union.comp
        ((measurable_snd.comp
          (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk hfs)
    exact h1.prodMk (h2.prodMk h3)
  have hbAsk : Measurable bAsk :=
    (RunMeasurable.measurable_list_append
      (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (RunMeasurable.measurable_list_cons (measurable_snd.comp measurable_fst)
        measurable_const)).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))))
  have hbTim : Measurable bTim :=
    (RunMeasurable.measurable_list_append
      (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (RunMeasurable.measurable_list_cons (measurable_snd.comp measurable_fst)
        measurable_const)).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))))
  have hbRec : Measurable bRec := by
    let Q := Base × (H × (Msg × CodedSend) × Finset ℕ × ℝ)
    let bySd : Q × CodedSend → Acc := fun r =>
      match r.2 with
      | .raw F =>
          let e' : Ev := ⟨r.1.1.2.reading, .received r.1.2.1 r.1.2.2.1 F r.1.2.2.2.2⟩
          (r.1.1.1.1 ++ [e'], r.1.1.1.2.1, r.1.1.1.2.2 ∪ F)
      | .fec g i =>
          let syms' := Function.update r.1.1.1.2.1 g (insert i (r.1.1.1.2.1 g))
          let br := g.recovered (insert i (r.1.1.1.2.1 g))
          let e' : Ev := ⟨r.1.1.2.reading, .received r.1.2.1 r.1.2.2.1 br r.1.2.2.2.2⟩
          (r.1.1.1.1 ++ [e'], syms', r.1.1.1.2.2 ∪ br)
    have hbySd : Measurable bySd := by
      refine measurable_from_prod_countable_left fun sd => ?_
      have hv : Measurable fun q : Q => q.1.1.1 :=
        measurable_fst.comp (measurable_fst.comp measurable_fst)
      have hsy : Measurable fun q : Q => q.1.1.2.1 :=
        measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
      have hhe : Measurable fun q : Q => q.1.1.2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
      have hrd : Measurable fun q : Q => q.1.2.reading :=
        measurable_event_reading_local.comp (measurable_snd.comp measurable_fst)
      have horig : Measurable fun q : Q => q.2.1 :=
        measurable_fst.comp measurable_snd
      have hcont : Measurable fun q : Q => q.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have hst : Measurable fun q : Q => q.2.2.2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      cases sd with
      | raw F =>
        have he' : Measurable fun q : Q =>
            (⟨q.1.2.reading, .received q.2.1 q.2.2.1 F q.2.2.2.2⟩ : Ev) :=
          measurable_event_mk_local hrd
            (measurable_obs_received_local horig hcont measurable_const hst)
        exact (RunMeasurable.measurable_list_append hv
          (RunMeasurable.measurable_list_cons he' measurable_const)).prodMk
          (hsy.prodMk (measurable_finset_union.comp (hhe.prodMk measurable_const)))
      | fec g i =>
        have hsg : Measurable fun q : Q => q.1.1.2.1 g :=
          (measurable_pi_apply g).comp hsy
        have hins : Measurable fun q : Q => insert i (q.1.1.2.1 g) :=
          (Measurable.of_discrete (f := insert i)).comp hsg
        have hsy' : Measurable fun q : Q =>
            Function.update q.1.1.2.1 g (insert i (q.1.1.2.1 g)) :=
          RunMeasurable.measurable_function_update hsy measurable_const hins
        have hbr : Measurable fun q : Q => g.recovered (insert i (q.1.1.2.1 g)) :=
          (Measurable.of_discrete (f := g.recovered)).comp hins
        have he' : Measurable fun q : Q =>
            (⟨q.1.2.reading, .received q.2.1 q.2.2.1
              (g.recovered (insert i (q.1.1.2.1 g))) q.2.2.2.2⟩ : Ev) :=
          measurable_event_mk_local hrd
            (measurable_obs_received_local horig hcont hbr hst)
        exact (RunMeasurable.measurable_list_append hv
          (RunMeasurable.measurable_list_cons he' measurable_const)).prodMk
          (hsy'.prodMk (measurable_finset_union.comp (hhe.prodMk hbr)))
    have hcomp : bRec = bySd ∘ fun q : Q => (q, q.2.2.1.2) := by
      funext q; rfl
    rw [hcomp]
    exact hbySd.comp (measurable_id.prodMk
      (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hsum := measurable_prod_sumElim hbHand
    (measurable_prod_sumElim hbAsk (measurable_prod_sumElim hbRec hbTim))
  exact hsum.comp (measurable_id.prodMk
    ((comap_measurable _).comp (measurable_event_observation_local.comp measurable_snd)))

private theorem measurable_codedSimView :
    Measurable (codedSimView (H := H) (R := R) (Msg := Msg)) :=
  RunMeasurable.measurable_list_foldl
    (measurable_codedSimStep.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    measurable_const measurable_id

private theorem CodedMeasurableSolution.toSimUncoded {τ : CodedSolution H R Msg}
    (hτ : CodedMeasurableSolution τ) (lookahead : ℕ+) :
    MeasurableSolution (codedSimUncoded τ lookahead) := by
  intro h
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceAction, MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.mp ?_
  have hrec : Measurable (codedSimView (H := H) (R := R) (Msg := Msg)) :=
    measurable_codedSimView
  have hact : Measurable fun v : List (Event H R (Msg × CodedSend)) =>
      τ h (codedSimView v).1 :=
    (hτ h).comp (measurable_fst.comp hrec)
  have hheld : Measurable fun v : List (Event H R (Msg × CodedSend)) =>
      (codedSimView v).2.2 :=
    measurable_snd.comp (measurable_snd.comp hrec)
  have hsends : Measurable fun v : List (Event H R (Msg × CodedSend)) =>
      ((codedSimUncoded τ lookahead) h v).sends := by
    refine RunMeasurable.measurable_list_map ?_
      (RunMeasurable.measurable_codedAction_sends.comp hact)
    have hauth : Measurable fun p :
        List (Event H R (Msg × CodedSend)) × (H × Msg × CodedSend) =>
        p.2.2.2.authorize (codedSimView p.1).2.2 :=
      measurable_authorize.comp ((hheld.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact (measurable_fst.comp measurable_snd).prodMk
      (((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk hauth).prodMk
        ((Measurable.of_discrete (f := CodedSend.needs)).comp hauth))
  have htimers : Measurable fun v : List (Event H R (Msg × CodedSend)) =>
      ((codedSimUncoded τ lookahead) h v).timers :=
    RunMeasurable.measurable_codedAction_timers.comp hact
  have hplays : Measurable fun v : List (Event H R (Msg × CodedSend)) =>
      ((codedSimUncoded τ lookahead) h v).plays :=
    measurable_pi_iff.mpr fun k =>
      RunMeasurable.measurable_playable lookahead hheld
        ((measurable_pi_apply k).comp (RunMeasurable.measurable_codedAction_plays.comp hact))
  exact hsends.prodMk (htimers.prodMk hplays)

private theorem measurable_codedHostSendCosts {τ : CodedSolution H R Msg}
    (hτ : CodedMeasurableSolution τ) (h : H) :
    Measurable (codedHostSendCosts τ h) := by
  unfold codedHostSendCosts
  refine measurable_snd.comp (RunMeasurable.measurable_list_foldl ?_ measurable_const measurable_id)
  let Acc := List (Event H R (Msg × CodedSend)) × (FecGroup → Finset ℕ) × Finset ℕ
  let Ev := Event H R (Msg × CodedSend)
  have hr' : Measurable fun p : (List Ev × (Acc × List ℕ)) × Ev =>
      codedSimStep p.1.2.1 p.2 :=
    measurable_codedSimStep.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hsends : Measurable fun p : (List Ev × (Acc × List ℕ)) × Ev =>
      (τ h (codedSimStep p.1.2.1 p.2).1).sends :=
    RunMeasurable.measurable_codedAction_sends.comp ((hτ h).comp (measurable_fst.comp hr'))
  have hheld' : Measurable fun p : (List Ev × (Acc × List ℕ)) × Ev =>
      (codedSimStep p.1.2.1 p.2).2.2 :=
    measurable_snd.comp (measurable_snd.comp hr')
  have hcosts : Measurable fun p : (List Ev × (Acc × List ℕ)) × Ev =>
      (τ h (codedSimStep p.1.2.1 p.2).1).sends.map fun x =>
        (x.2.2.authorize (codedSimStep p.1.2.1 p.2).2.2).cost := by
    refine RunMeasurable.measurable_list_map ?_ hsends
    have hauth : Measurable fun p :
        ((List Ev × (Acc × List ℕ)) × Ev) × (H × Msg × CodedSend) =>
        p.2.2.2.authorize (codedSimStep p.1.1.2.1 p.1.2).2.2 :=
      measurable_authorize.comp ((hheld'.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact (Measurable.of_discrete (f := CodedSend.cost)).comp hauth
  exact hr'.prodMk (RunMeasurable.measurable_list_append
    (measurable_snd.comp (measurable_snd.comp measurable_fst)) hcosts)

private theorem measurable_sent_time_local : Measurable (Sent.time (H := H)) :=
  (comap_measurable _).fst

private theorem measurable_sent_origin_local : Measurable (Sent.origin (H := H)) :=
  (comap_measurable _).snd.fst

private theorem measurable_sent_destination_local : Measurable (Sent.destination (H := H)) :=
  (comap_measurable _).snd.snd.fst

private theorem measurable_sent_mk_local {β : Type*} [MeasurableSpace β]
    {t : β → Time} {o d : β → H} {fs : β → ℕ}
    (ht : Measurable t) (ho : Measurable o) (hd : Measurable d) (hfs : Measurable fs) :
    Measurable fun x => Sent.mk (t x) (o x) (d x) (fs x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceSent, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (ht.prodMk (ho.prodMk (hd.prodMk hfs)))

private theorem measurable_state_mk_local {β : Type*} [MeasurableSpace β]
    {views : β → H → List (Event H R (Msg × CodedSend))} {handedNext : β → ℕ}
    {askedNext : β → Fin R → ℕ} {inFlight : β → List (InFlight H (Msg × CodedSend))}
    {timers : β → List (Timer H)} {sentCount : β → H → H → ℕ}
    {held : β → H → Finset ℕ} {plays : β → Fin R → ℕ → Option ℝ}
    {sent : β → List (Sent H)}
    (h1 : Measurable views) (h2 : Measurable handedNext) (h3 : Measurable askedNext)
    (h4 : Measurable inFlight) (h5 : Measurable timers) (h6 : Measurable sentCount)
    (h7 : Measurable held) (h8 : Measurable plays) (h9 : Measurable sent) :
    Measurable fun x => State.mk (views x) (handedNext x) (askedNext x) (inFlight x)
      (timers x) (sentCount x) (held x) (plays x) (sent x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceState, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk
      (h5.prodMk (h6.prodMk (h7.prodMk (h8.prodMk h9))))))))

private theorem measurable_inFlight_mk_local {β : Type*} [MeasurableSpace β]
    {a r : β → Time} {o d : β → H} {c : β → Msg × CodedSend} {fs : β → Finset ℕ}
    (ha : Measurable a) (hr : Measurable r) (ho : Measurable o) (hd : Measurable d)
    (hc : Measurable c) (hfs : Measurable fs) :
    Measurable fun x => InFlight.mk (a x) (r x) (o x) (d x) (c x) (fs x) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [RunMeasurable.instMeasurableSpaceInFlight, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (ha.prodMk (hr.prodMk (ho.prodMk (hd.prodMk (hc.prodMk hfs)))))

end SimViewMeas

section ReconstructStateMeas

variable [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
  [MeasurableSpace Msg]

private theorem measurable_codedReconstructSent :
    Measurable fun p : (H → List ℕ) × List (Sent H) => codedReconstructSent p.1 p.2 := by
  unfold codedReconstructSent
  refine measurable_fst.comp
    (RunMeasurable.measurable_list_foldl ?_ measurable_const measurable_snd)
  let P := (((H → List ℕ) × List (Sent H)) × (List (Sent H) × (H → ℕ))) × Sent H
  have hcosts : Measurable fun p : P => p.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hacc : Measurable fun p : P => p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hidx : Measurable fun p : P => p.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have horig : Measurable fun p : P => p.2.origin :=
    measurable_sent_origin_local.comp measurable_snd
  have hidxAt : Measurable fun p : P => p.1.2.2 p.2.origin := by
    have heval : Measurable fun q : P × H => q.1.1.2.2 q.2 :=
      measurable_from_prod_countable_left fun h₀ => (measurable_pi_apply h₀).comp hidx
    exact heval.comp (measurable_id.prodMk horig)
  have hcostAt : Measurable fun p : P => (p.1.1.1 p.2.origin)[p.1.2.2 p.2.origin]?.getD 0 := by
    have heval : Measurable fun q : P × H => (q.1.1.1.1 q.2)[q.1.1.2.2 q.2]?.getD 0 :=
      measurable_from_prod_countable_left fun h₀ =>
        RunMeasurable.measurable_option_getD measurable_const
          (RunMeasurable.measurable_list_getElem?
            ((measurable_pi_apply h₀).comp hcosts) ((measurable_pi_apply h₀).comp hidx))
    exact heval.comp (measurable_id.prodMk horig)
  have hsent : Measurable fun p : P =>
      Sent.mk p.2.time p.2.origin p.2.destination
        ((p.1.1.1 p.2.origin)[p.1.2.2 p.2.origin]?.getD 0) :=
    measurable_sent_mk_local
      (measurable_sent_time_local.comp measurable_snd) horig
      (measurable_sent_destination_local.comp measurable_snd) hcostAt
  have hacc' : Measurable fun p : P =>
      p.1.2.1 ++ [Sent.mk p.2.time p.2.origin p.2.destination
        ((p.1.1.1 p.2.origin)[p.1.2.2 p.2.origin]?.getD 0)] :=
    RunMeasurable.measurable_list_append hacc
      (RunMeasurable.measurable_list_cons hsent measurable_const)
  have hidx' : Measurable fun p : P =>
      Function.update p.1.2.2 p.2.origin (p.1.2.2 p.2.origin + 1) :=
    RunMeasurable.measurable_function_update hidx horig (hidxAt.add measurable_const)
  exact hacc'.prodMk hidx'

private theorem measurable_codedReconstructState {τ : CodedSolution H R Msg}
    (hτ : CodedMeasurableSolution τ) :
    Measurable (codedReconstructState (H := H) (R := R) τ) := by
  have hst_views : Measurable (State.views (H := H) (R := R) (Msg := Msg × CodedSend)) :=
    (comap_measurable _).fst
  have hst_hn : Measurable (State.handedNext (H := H) (R := R) (Msg := Msg × CodedSend)) :=
    (comap_measurable _).snd.fst
  have hst_an : Measurable (State.askedNext (H := H) (R := R) (Msg := Msg × CodedSend)) :=
    (comap_measurable _).snd.snd.fst
  have hst_inF : Measurable (State.inFlight (H := H) (R := R) (Msg := Msg × CodedSend)) :=
    (comap_measurable _).snd.snd.snd.fst
  have hst_tm : Measurable (State.timers (H := H) (R := R) (Msg := Msg × CodedSend)) :=
    (comap_measurable _).snd.snd.snd.snd.fst
  have hst_sc : Measurable (State.sentCount (H := H) (R := R) (Msg := Msg × CodedSend)) :=
    (comap_measurable _).snd.snd.snd.snd.snd.fst
  have hst_pl : Measurable (State.plays (H := H) (R := R) (Msg := Msg × CodedSend)) :=
    (comap_measurable _).snd.snd.snd.snd.snd.snd.snd.fst
  have hst_sent : Measurable (State.sent (H := H) (R := R) (Msg := Msg × CodedSend)) :=
    (comap_measurable _).snd.snd.snd.snd.snd.snd.snd.snd
  have hrec : ∀ h, Measurable fun ust : State H R (Msg × CodedSend) =>
      codedSimView (ust.views h) := fun h =>
    measurable_codedSimView.comp ((measurable_pi_apply h).comp hst_views)
  have hviews : Measurable fun ust : State H R (Msg × CodedSend) =>
      fun h => (codedSimView (ust.views h)).1 :=
    measurable_pi_iff.mpr fun h => measurable_fst.comp (hrec h)
  have hsyms : Measurable fun ust : State H R (Msg × CodedSend) =>
      fun h => (codedSimView (ust.views h)).2.1 :=
    measurable_pi_iff.mpr fun h => measurable_fst.comp (measurable_snd.comp (hrec h))
  have hheld : Measurable fun ust : State H R (Msg × CodedSend) =>
      fun h => (codedSimView (ust.views h)).2.2 :=
    measurable_pi_iff.mpr fun h => measurable_snd.comp (measurable_snd.comp (hrec h))
  have hinF : Measurable fun ust : State H R (Msg × CodedSend) =>
      ust.inFlight.map fun m =>
        (⟨m.arrival, m.reached, m.origin, m.destination, m.contents,
          m.contents.2.rawFrames⟩ : InFlight H (Msg × CodedSend)) := by
    refine RunMeasurable.measurable_list_map ?_ hst_inF
    have ha : Measurable (InFlight.arrival (H := H) (Msg := Msg × CodedSend)) :=
      (comap_measurable _).fst
    have hr : Measurable (InFlight.reached (H := H) (Msg := Msg × CodedSend)) :=
      (comap_measurable _).snd.fst
    have ho : Measurable (InFlight.origin (H := H) (Msg := Msg × CodedSend)) :=
      (comap_measurable _).snd.snd.fst
    have hd : Measurable (InFlight.destination (H := H) (Msg := Msg × CodedSend)) :=
      (comap_measurable _).snd.snd.snd.fst
    have hc : Measurable (InFlight.contents (H := H) (Msg := Msg × CodedSend)) :=
      (comap_measurable _).snd.snd.snd.snd.fst
    exact measurable_inFlight_mk_local (ha.comp measurable_snd) (hr.comp measurable_snd)
      (ho.comp measurable_snd) (hd.comp measurable_snd) (hc.comp measurable_snd)
      ((Measurable.of_discrete (f := CodedSend.rawFrames)).comp
        (measurable_snd.comp (hc.comp measurable_snd)))
  have hcosts : Measurable fun ust : State H R (Msg × CodedSend) =>
      fun h => codedHostSendCosts τ h (ust.views h) :=
    measurable_pi_iff.mpr fun h =>
      (measurable_codedHostSendCosts hτ h).comp ((measurable_pi_apply h).comp hst_views)
  have hsent : Measurable fun ust : State H R (Msg × CodedSend) =>
      codedReconstructSent (fun h => codedHostSendCosts τ h (ust.views h)) ust.sent :=
    measurable_codedReconstructSent.comp (hcosts.prodMk hst_sent)
  exact RunMeasurable.measurable_codedState_mk
    (measurable_state_mk_local hviews hst_hn hst_an hinF hst_tm hst_sc hheld hst_pl hsent)
    hsyms

end ReconstructStateMeas

end SimulatorMeasurable

/-! ## 5. Main measurability theorems for `CodedMeasurableSolution` -/

section CodedMainTheorems

variable {H : Type} {R : ℕ} {Msg : Type}

/-- Measurable `n`-th `CodedState` of the run of `τ` on `Draw H R`. -/
def codedStatesM [DecidableEq H] (τ : CodedSolution H R Msg) (m : Told H R) (f : Member m)
    (lookahead : ℕ+) (n : ℕ) (d : Draw H R) : CodedState H R Msg :=
  codedReconstructState τ (statesM (codedSimUncoded τ lookahead) m f lookahead n d)

/-- `codedStatesM` agrees identically with `CodedSolution.states` on every
regular, shaped, tame-outage draw. -/
theorem codedStatesM_eq_states [DecidableEq H] {τ : CodedSolution H R Msg}
    {m : Told H R} {f : Member m} {lookahead : ℕ+} {d : Draw H R}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hd : d.Regular f) (hs : d.Shaped f) (ho : ∀ i j, Tame (d.outage i j)) (n : ℕ) :
    codedStatesM τ m f lookahead n d = τ.states (drawWorld m f hex d hd) lookahead n := by
  unfold codedStatesM
  rw [statesM_eq_states hex hd hs ho n, simUncoded_reconstruct_eq]

/-- Almost-sure equality between `τ.states (world ω) lookahead n` and
`codedStatesM τ m f lookahead n (D ω)`. -/
theorem CodedSolution.ae_states_eq [DecidableEq H] [Countable H] {τ : CodedSolution H R Msg}
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (n : ℕ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {Ω' : Type} [MeasurableSpace Ω'] {P : Measure Ω'} {D : Ω' → Draw H R}
    {world : Ω' → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω)) :
    ∀ᵐ ω ∂P, τ.states (world ω) lookahead n = codedStatesM τ m f lookahead n (D ω) := by
  have hae_out : ∀ᵐ ω ∂P, ∀ i j : H, Tame ((D ω).outage i j) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact hD.ae_outage_tame i j
  filter_upwards [hD.ae_regular, hae_out] with ω hd ho
  rw [(hB ω).eq_drawWorld hex hd, codedStatesM_eq_states hex hd (hD.shaped ω) ho n]

variable [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
  [MeasurableSpace Msg]

/-- **Stepwise state measurability:** for every `CodedMeasurableSolution τ`, the
`n`-th coded run state `codedStatesM τ m f lookahead n` is measurable on
`Draw H R`. -/
theorem CodedMeasurableSolution.states_measurable {τ : CodedSolution H R Msg}
    (hτ : CodedMeasurableSolution τ) (m : Told H R) (f : Member m) (lookahead : ℕ+) (n : ℕ) :
    Measurable (codedStatesM τ m f lookahead n) :=
  (measurable_codedReconstructState hτ).comp
    (measurable_statesM (hτ.toSimUncoded lookahead) m f lookahead n)

/-- **Stepwise a.e.-measurability of `CodedSolution.states`** in any random
world satisfying `Holds m f P world`. -/
theorem CodedMeasurableSolution.aemeasurable_states {τ : CodedSolution H R Msg}
    (hτ : CodedMeasurableSolution τ) (m : Told H R) (f : Member m) (lookahead : ℕ+) (n : ℕ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {world : Ω → World H R}
    (hW : Holds m f P world) :
    AEMeasurable (fun ω => τ.states (world ω) lookahead n) P := by
  obtain ⟨D, hD, hB⟩ := hW
  exact ((hτ.states_measurable m f lookahead n).comp_aemeasurable hD.aemeasurable).congr
    ((CodedSolution.ae_states_eq m f lookahead n hex hD hB).mono fun _ h => h.symm)

/-- **Automatic playback measurability for coded solutions:** every
`CodedMeasurableSolution τ` has measurable `(S, G)` on `Draw H R` matching
`τ.plays` almost surely in every realization of member `f` (exact predicate of
`codedMeasurablePlays`). -/
theorem CodedMeasurableSolution.plays_measurable {τ : CodedSolution H R Msg}
    (hτ : CodedMeasurableSolution τ) (m : Told H R) (f : Member m) (lookahead : ℕ+)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ),
      (∀ r k, MeasurableSet (S r k)) ∧ (∀ r k, Measurable (G r k)) ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
        (world : Ω' → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ r k, ∀ᵐ ω ∂P, ∀ x : ℝ,
            τ.plays (world ω) lookahead r k = some x ↔ D ω ∈ S r k ∧ G r k (D ω) = x := by
  obtain ⟨S, G, hS, hG, hSG⟩ := (hτ.toSimUncoded lookahead).measurablePlays m f lookahead hex
  refine ⟨S, G, hS, hG, fun Ω' _ P D world hD hB r k => ?_⟩
  filter_upwards [hSG Ω' P D world hD hB r k] with ω hω x
  rw [← simUncoded_plays_eq τ (world ω) lookahead]
  exact hω x

/-- **Automatic long-run cost measurability for coded solutions:** every
`CodedMeasurableSolution τ` has a measurable `F : Draw H R → ℝ≥0∞` matching
`τ.cost` almost surely in every realization of member `f` (exact predicate of
`codedMeasurableCost`). -/
theorem CodedMeasurableSolution.cost_measurable {τ : CodedSolution H R Msg}
    (hτ : CodedMeasurableSolution τ) (m : Told H R) (f : Member m) (lookahead : ℕ+)
    (c : Weights) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ F : Draw H R → ℝ≥0∞, Measurable F ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
        (world : Ω' → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ᵐ ω ∂P, τ.cost (world ω) lookahead c = F (D ω) := by
  obtain ⟨F, hFm, hFeq⟩ := (hτ.toSimUncoded lookahead).measurableCost m f lookahead c hex
  refine ⟨F, hFm, fun Ω' _ P D world hD hB => ?_⟩
  filter_upwards [hFeq Ω' P D world hD hB] with ω hω
  rw [← simUncoded_cost_eq τ (world ω) lookahead c]
  exact hω

/-- **A.e.-measurability of `τ.cost`** in any random world satisfying
`Holds m f P world`. -/
theorem CodedMeasurableSolution.aemeasurable_cost {τ : CodedSolution H R Msg}
    (hτ : CodedMeasurableSolution τ) (m : Told H R) (f : Member m) (lookahead : ℕ+)
    (c : Weights) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {world : Ω → World H R}
    (hW : Holds m f P world) :
    AEMeasurable (fun ω => τ.cost (world ω) lookahead c) P := by
  obtain ⟨D, hD, hB⟩ := hW
  obtain ⟨F, hFm, hFeq⟩ := hτ.cost_measurable m f lookahead c hex
  exact (hFm.comp_aemeasurable hD.aemeasurable).congr
    ((hFeq Ω P D world hD hB).mono fun _ h => h.symm)

end CodedMainTheorems

/-! ## 6. Finite-horizon accrued cost measurability -/

section AccruedCostMeasurable

variable {H : Type} {R : ℕ}

private theorem measurable_tsum_ennreal_local {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable fun ω => ∑' n, f n ω := by
  have heq : (fun ω => ∑' n, f n ω) = fun ω => ⨆ s : Finset ℕ, ∑ n ∈ s, f n ω :=
    funext fun ω => tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun n _ => hf n

section AccruedSGHelpers

variable {α : Type*} [MeasurableSpace α]
  {cap : α → ℕ → Time}
  {out : α → Fin R → ℕ → Time}
  {S : Fin R → ℕ → Set α}
  {G : Fin R → ℕ → α → ℝ}

private theorem measurableSet_playsContinuously_local
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    MeasurableSet {ω : α | PlaysContinuously (playsSG S G ω r) k} := by
  have heq : {ω : α | PlaysContinuously (playsSG S G ω r) k}
      = S r k ∩ S r (k + 1)
        ∩ {ω | G r k ω < G r (k + 1) ω}
        ∩ {ω | G r (k + 1) ω < G r k ω + 2} := by
    ext ω
    simp only [PlaysContinuously, playsSG, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, hx, hy, h1, h2⟩
      by_cases hSk : ω ∈ S r k <;> by_cases hSk1 : ω ∈ S r (k + 1) <;> simp_all
    · rintro ⟨⟨⟨hSk, hSk1⟩, h1⟩, h2⟩
      exact ⟨G r k ω, G r (k + 1) ω, by simp [hSk], by simp [hSk1], h1, h2⟩
  rw [heq]
  exact (((hS r k).inter (hS r (k + 1))).inter (measurableSet_lt (hG r k) (hG r (k + 1)))).inter
    (measurableSet_lt (hG r (k + 1)) ((hG r k).add measurable_const))

private theorem measurableSet_covers_local
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k))
    (r : Fin R) (k n : ℕ) :
    MeasurableSet {ω : α | Covers (playsSG S G ω r) k n} := by
  have heq : {ω : α | Covers (playsSG S G ω r) k n}
      = {ω | PlaysContinuously (playsSG S G ω r) k}
        ∩ {ω | G r k ω ≤ (n : ℝ)}
        ∩ {ω | (n : ℝ) ≤ G r (k + 1) ω} := by
    ext ω
    simp only [Covers, PlaysContinuously, playsSG, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, hx, hy, h1, h2, h3, h4⟩
      by_cases hSk : ω ∈ S r k <;> by_cases hSk1 : ω ∈ S r (k + 1) <;> simp_all
    · rintro ⟨⟨⟨x, y, hx, hy, h1, h2⟩, h3⟩, h4⟩
      by_cases hSk : ω ∈ S r k <;> by_cases hSk1 : ω ∈ S r (k + 1) <;> simp_all
  rw [heq]
  exact ((measurableSet_playsContinuously_local hS hG r k).inter
    (measurableSet_le (hG r k) measurable_const)).inter
    (measurableSet_le measurable_const (hG r (k + 1)))

private theorem measurable_playTime_indicator_local
    (hout : ∀ r k, Measurable fun ω => out ω r k)
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (n : ℕ) :
    MeasurableSet {ω : α | (Spec.playTime (out ω r) (playsSG S G ω r) n).isSome}
    ∧ Measurable fun ω : α => (Spec.playTime (out ω r) (playsSG S G ω r) n).getD 0 := by
  classical
  let cov : ℕ → Set α := fun k => {ω | Covers (playsSG S G ω r) k n}
  have hcov : ∀ k, MeasurableSet (cov k) := fun k => measurableSet_covers_local hS hG r k n
  let firstSet : ℕ → Set α := fun k => cov k ∩ ⋂ j < k, (cov j)ᶜ
  have hfirst : ∀ k, MeasurableSet (firstSet k) := fun k =>
    (hcov k).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hcov j).compl)
  let valAt : ℕ → α → ℝ := fun k ω =>
    out ω r k + ((n : ℝ) - G r k ω) / (G r (k + 1) ω - G r k ω) * (out ω r (k + 1) - out ω r k)
  have hval : ∀ k, Measurable (valAt k) := fun k =>
    (hout r k).add (((measurable_const.sub (hG r k)).div ((hG r (k + 1)).sub (hG r k))).mul
      ((hout r (k + 1)).sub (hout r k)))
  have hpt_eq : ∀ ω,
      ((Spec.playTime (out ω r) (playsSG S G ω r) n).isSome ↔ ∃ k, ω ∈ firstSet k)
      ∧ (Spec.playTime (out ω r) (playsSG S G ω r) n).getD 0
          = limsup (fun N : ℕ =>
              ∑ k ∈ Finset.range N, if ω ∈ firstSet k then valAt k ω else 0) atTop := by
    intro ω
    by_cases hex : ∃ k, Covers (playsSG S G ω r) k n
    · set k₀ := Nat.find hex
      have hk₀ : Covers (playsSG S G ω r) k₀ n := Nat.find_spec hex
      have hmin : ∀ j < k₀, ¬ Covers (playsSG S G ω r) j n := fun j hj => Nat.find_min hex hj
      obtain ⟨x, y, hx, hy, h1, h2, h3, h4⟩ := hk₀
      have hk₀' : Covers (playsSG S G ω r) k₀ n := ⟨x, y, hx, hy, h1, h2, h3, h4⟩
      have hmem₀ : ω ∈ firstSet k₀ := ⟨hk₀', by simpa [cov] using hmin⟩
      have huniq : ∀ k, ω ∈ firstSet k ↔ k = k₀ := fun k => by
        constructor
        · rintro ⟨hk, hkmin⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hmin k hlt hk
          · exact (Set.mem_iInter₂.mp hkmin k₀ hgt) hk₀'
        · rintro rfl; exact hmem₀
      have hSk₀ : ω ∈ S r k₀ := by by_contra h; simp [playsSG, h] at hx
      have hSk₁ : ω ∈ S r (k₀ + 1) := by by_contra h; simp [playsSG, h] at hy
      have hxG : G r k₀ ω = x := by simpa [playsSG, hSk₀] using hx
      have hyG : G r (k₀ + 1) ω = y := by simpa [playsSG, hSk₁] using hy
      have hpt : Spec.playTime (out ω r) (playsSG S G ω r) n = some (valAt k₀ ω) := by
        unfold Spec.playTime
        rw [dite_eq_left hex]
        change (match playsSG S G ω r k₀, playsSG S G ω r (k₀ + 1) with
          | some x, some y =>
              some (out ω r k₀ + (n - x) / (y - x) * (out ω r (k₀ + 1) - out ω r k₀))
          | _, _ => none) = some (valAt k₀ ω)
        rw [hx, hy, ← hxG, ← hyG]
      refine ⟨by simp [hpt]; exact ⟨k₀, hmem₀⟩, ?_⟩
      rw [hpt, Option.getD_some]
      have hev : ∀ᶠ N : ℕ in atTop,
          (∑ k ∈ Finset.range N, if ω ∈ firstSet k then valAt k ω else 0) = valAt k₀ ω := by
        filter_upwards [eventually_ge_atTop (k₀ + 1)] with N hN
        rw [Finset.sum_eq_single k₀]
        · rw [ite_eq_left hmem₀]
        · intro k _ hne; rw [ite_eq_right (mt (huniq k).mp hne)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limsup_eq.symm
    · have hpt : Spec.playTime (out ω r) (playsSG S G ω r) n = none := by
        unfold Spec.playTime; rw [dite_eq_right hex]
      have hno : ∀ k, ω ∉ firstSet k := fun k ⟨hk, _⟩ => hex ⟨k, hk⟩
      refine ⟨by simp [hpt]; exact hno, ?_⟩
      rw [hpt, Option.getD_none]
      have hzero : (fun N : ℕ =>
            ∑ k ∈ Finset.range N, if ω ∈ firstSet k then valAt k ω else 0) = fun _ => 0 :=
        funext fun N => Finset.sum_eq_zero fun k _ => ite_eq_right (hno k)
      rw [hzero]
      exact tendsto_const_nhds.limsup_eq.symm
  refine ⟨?_, ?_⟩
  · have hset : {ω : α | (Spec.playTime (out ω r) (playsSG S G ω r) n).isSome}
        = ⋃ k, firstSet k := by
      ext ω; exact (hpt_eq ω).1.trans Set.mem_iUnion.symm
    rw [hset]
    exact MeasurableSet.iUnion hfirst
  · have hfun : (fun ω => (Spec.playTime (out ω r) (playsSG S G ω r) n).getD 0)
        = fun ω => limsup (fun N : ℕ =>
            ∑ k ∈ Finset.range N, if ω ∈ firstSet k then valAt k ω else 0) atTop :=
      funext fun ω => (hpt_eq ω).2
    rw [hfun]
    exact Measurable.limsup fun N => Finset.measurable_sum _ fun k _ =>
      Measurable.ite (hfirst k) (hval k) measurable_const

private theorem measurable_missedAt_SG_local
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    Measurable fun ω : α => (missedAt (playsSG S G ω r) k : ℝ≥0∞) := by
  classical
  let lastSet : ℕ → Set α := fun j => S r j ∩ ⋂ i ∈ Finset.Ioo j k, (S r i)ᶜ
  have hlast : ∀ j, MeasurableSet (lastSet j) := fun j =>
    (hS r j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hS r i).compl)
  let missWith : ℕ → α → ℝ≥0∞ := fun j ω =>
    ((((⌊G r k ω - G r j ω - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat
      + ⌊1 - (G r k ω - G r j ω)⌋.toNat : ℕ) : ℝ≥0∞))
  have hmissWith : ∀ j, Measurable (missWith j) := fun j => by
    have hdiff : Measurable fun ω => G r k ω - G r j ω := (hG r k).sub (hG r j)
    have h1 : Measurable fun ω => (⌊G r k ω - G r j ω - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        ((Int.measurable_floor.comp (hdiff.sub measurable_const)).sub measurable_const)
    have h2 : Measurable fun ω => ⌊1 - (G r k ω - G r j ω)⌋.toNat :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        (Int.measurable_floor.comp (measurable_const.sub hdiff))
    exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp (h1.add h2)
  have heq : (fun ω : α => (missedAt (playsSG S G ω r) k : ℝ≥0∞))
      = fun ω => if ω ∈ S r k then
          ∑ j ∈ Finset.range k, if ω ∈ lastSet j then missWith j ω else 0
        else 1 := by
    funext ω
    unfold missedAt
    by_cases hSk : ω ∈ S r k
    · rw [ite_eq_left hSk]
      have hpk : playsSG S G ω r k = some (G r k ω) := by simp [playsSG, hSk]
      rw [hpk]
      dsimp only
      by_cases hex : ∃ j < k, (playsSG S G ω r j).isSome
      · rw [ite_eq_left hex]
        set j₀ := Nat.findGreatest (fun j => (playsSG S G ω r j).isSome) (k - 1)
        obtain ⟨j₁, hj₁lt, hj₁s⟩ := hex
        have hj₀_le : j₀ ≤ k - 1 := Nat.findGreatest_le (k - 1)
        have hj₀_lt : j₀ < k := by omega
        have hj₀_some : (playsSG S G ω r j₀).isSome :=
          Nat.findGreatest_spec (P := fun j => (playsSG S G ω r j).isSome)
            (m := j₁) (by omega) hj₁s
        have hSj₀ : ω ∈ S r j₀ := by by_contra h; simp [playsSG, h] at hj₀_some
        have hpj₀ : playsSG S G ω r j₀ = some (G r j₀ ω) := by simp [playsSG, hSj₀]
        have hmem₀ : ω ∈ lastSet j₀ := by
          refine ⟨hSj₀, Set.mem_iInter₂.mpr fun i hi => ?_⟩
          rw [Finset.mem_Ioo] at hi
          intro hSi
          have his : (playsSG S G ω r i).isSome := by simp [playsSG, hSi]
          have hle := Nat.le_findGreatest (P := fun j => (playsSG S G ω r j).isSome)
            (n := k - 1) (by omega) his
          omega
        have huniq : ∀ j ∈ Finset.range k, ω ∈ lastSet j → j = j₀ := by
          intro j hj hlj
          rw [Finset.mem_range] at hj
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (Set.mem_iInter₂.mp hlj.2 j₀ (Finset.mem_Ioo.mpr ⟨hlt, hj₀_lt⟩)) hSj₀
          · have hjs : (playsSG S G ω r j).isSome := by simp [playsSG, hlj.1]
            have hle := Nat.le_findGreatest (P := fun i => (playsSG S G ω r i).isSome)
              (n := k - 1) (by omega) hjs
            omega
        rw [hpj₀, Finset.sum_eq_single j₀]
        · rw [ite_eq_left hmem₀]
        · intro j hj hne; rw [ite_eq_right (fun h => hne (huniq j hj h))]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj₀_lt) hnot
      · rw [ite_eq_right hex, Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun j hj => ite_eq_right fun hlj => ?_
        exact hex ⟨j, Finset.mem_range.mp hj, by simp [playsSG, hlj.1]⟩
    · rw [ite_eq_right hSk]
      have hpk : playsSG S G ω r k = none := by simp [playsSG, hSk]
      rw [hpk]; simp
  rw [heq]
  exact Measurable.ite (hS r k)
    (Finset.measurable_sum _ fun j _ => Measurable.ite (hlast j) (hmissWith j) measurable_const)
    measurable_const

private theorem measurable_discontinuityAt_SG_local
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    Measurable fun ω : α => (discontinuityAt (playsSG S G ω r) k : ℝ≥0∞) := by
  classical
  have hset : MeasurableSet (S r k ∩ {ω | PlaysContinuously (playsSG S G ω r) k}ᶜ) :=
    (hS r k).inter (measurableSet_playsContinuously_local hS hG r k).compl
  have heq : (fun ω : α => (discontinuityAt (playsSG S G ω r) k : ℝ≥0∞))
      = fun ω => if ω ∈ S r k ∩ {ω | PlaysContinuously (playsSG S G ω r) k}ᶜ then 1 else 0 := by
    funext ω
    unfold discontinuityAt
    by_cases h1 : ω ∈ S r k
    · by_cases h2 : PlaysContinuously (playsSG S G ω r) k <;> simp [playsSG, h1, h2]
    · simp [playsSG, h1]
  rw [heq]
  exact Measurable.ite hset measurable_const measurable_const

private theorem measurable_captured_SG_local
    (hcap : ∀ n, Measurable fun ω => cap ω n) (hG : ∀ r k, Measurable (G r k))
    (r : Fin R) (k : ℕ) :
    Measurable fun ω : α =>
      cap ω ⌊G r k ω⌋₊
        + (G r k ω - ⌊G r k ω⌋₊) * (cap ω (⌊G r k ω⌋₊ + 1) - cap ω ⌊G r k ω⌋₊) := by
  have hfl : Measurable fun ω => ⌊G r k ω⌋₊ := Nat.measurable_floor.comp (hG r k)
  have hcap_at : ∀ s : ℕ, Measurable fun ω => cap ω (⌊G r k ω⌋₊ + s) := fun s =>
    (measurable_from_prod_countable_left (f := fun p : α × ℕ => cap p.1 (p.2 + s))
      fun n => hcap (n + s)).comp (measurable_id.prodMk hfl)
  have hc0 : Measurable fun ω => cap ω ⌊G r k ω⌋₊ := by simpa using hcap_at 0
  have hc1 : Measurable fun ω => cap ω (⌊G r k ω⌋₊ + 1) := hcap_at 1
  exact hc0.add (((hG r k).sub (Measurable.of_discrete.comp hfl)).mul (hc1.sub hc0))

end AccruedSGHelpers

/-- Measurable sync-cost integrand for frame `n` built from `(S, G)`. -/
def accruedSyncM (m : Told H R) (f : Member m)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (d : Draw H R) (n : ℕ) : ℝ≥0∞ :=
  ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
    match Spec.playTime (d.outAtM f p.1) (playsSG S G d p.1) n,
          Spec.playTime (d.outAtM f p.2) (playsSG S G d p.2) n with
    | some t₁, some t₂ => ENNReal.ofReal ((t₁ - t₂) ^ 2)
    | _, _ => 0

/-- Measurable latency-cost integrand for frame `n` built from `(S, G)`. -/
def accruedLatM (m : Told H R) (f : Member m)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (d : Draw H R) (n : ℕ) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r,
    match Spec.playTime (d.outAtM f r) (playsSG S G d r) n with
    | some tp => ENNReal.ofReal (tp - d.captureAtM f n)
    | none => 0

/-- Measurable tracking-cost integrand for frame `n` built from `(S, G)`. -/
def accruedTrkM (m : Told H R) (f : Member m)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (d : Draw H R) (n : ℕ) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r,
    match Spec.playTime (d.outAtM f r) (playsSG S G d r) n with
    | some tp => ENNReal.ofReal ((tp - d.captureAtM f n - m.targetLatency) ^ 2)
    | none => 0

/-- Measurable roughness-cost term for speaker `r`, output `k`, built from `(S, G)`. -/
def accruedRoughM (m : Told H R) (f : Member m)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (d : Draw H R) (r : Fin R) (k : ℕ) : ℝ≥0∞ := by
  classical
  let cap := d.captureAtM f
  let out := d.outAtM f
  let plays := playsSG S G d
  let spd (j : ℕ) : ℝ :=
    ((cap ⌊G r (j + 1) d⌋₊
        + (G r (j + 1) d - ⌊G r (j + 1) d⌋₊)
            * (cap (⌊G r (j + 1) d⌋₊ + 1) - cap ⌊G r (j + 1) d⌋₊))
      - (cap ⌊G r j d⌋₊
        + (G r j d - ⌊G r j d⌋₊) * (cap (⌊G r j d⌋₊ + 1) - cap ⌊G r j d⌋₊)))
    / (out r (j + 1) - out r j)
  exact if PlaysContinuously (plays r) k then
    ∑' j : ℕ,
      if k < j ∧ PlaysContinuously (plays r) j
          ∧ ∀ i, k < i → i < j → ¬ PlaysContinuously (plays r) i then
        ENNReal.ofReal ((spd j - spd k) ^ 2
          / ((out r j + out r (j + 1) - out r k - out r (k + 1)) / 2))
      else 0
  else 0

/-- Measurable finite-horizon frame-indexed accrual on `Draw H R`. -/
def accruedFramesM (m : Told H R) (f : Member m) (cost : Draw H R → ℕ → ℝ≥0∞)
    (t : Time) (d : Draw H R) : ℝ≥0∞ :=
  ∑' n, if d.captureAtM f n < t then
    cost d n * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0

/-- Measurable finite-horizon output-indexed accrual on `Draw H R`. -/
def accruedOutputsM (m : Told H R) (f : Member m) (cost : Draw H R → Fin R → ℕ → ℝ≥0∞)
    (t : Time) (d : Draw H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if d.outAtM f r k < t then cost d r k else 0

/-- Explicit measurable finite-horizon accrued cost on `Draw H R` up to true
time `t`, built from measurable playback `(S, G)`. Matches `World.accruedCost`
definitionally on every regular draw. -/
def accruedCostFromPlaysM (m : Told H R) (f : Member m) (c : Weights)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (t : Time) (d : Draw H R) : ℝ≥0∞ :=
  c.sync * accruedFramesM m f (accruedSyncM m f S G) t d
    + c.latency * accruedFramesM m f (accruedLatM m f S G) t d
    + c.tracking * accruedFramesM m f (accruedTrkM m f S G) t d
    + c.roughness * accruedOutputsM m f (accruedRoughM m f S G) t d
    + c.missed * accruedOutputsM m f (fun d r k => (missedAt (playsSG S G d r) k : ℝ≥0∞)) t d
    + c.discontinuities * accruedOutputsM m f
        (fun d r k => (discontinuityAt (playsSG S G d r) k : ℝ≥0∞)) t d

private theorem measurable_accruedFramesM_prod (m : Told H R) (f : Member m)
    {cost : Draw H R → ℕ → ℝ≥0∞} (hcost : ∀ n, Measurable fun d => cost d n) :
    Measurable fun p : Time × Draw H R => accruedFramesM m f cost p.1 p.2 := by
  have hcap : ∀ n, Measurable fun d : Draw H R => d.captureAtM f n := measurable_captureAtM f
  unfold accruedFramesM
  exact measurable_tsum_ennreal_local fun n =>
    Measurable.ite (measurableSet_lt ((hcap n).comp measurable_snd) measurable_fst)
      (((hcost n).comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp
          (((hcap (n + 1)).sub (hcap n)).comp measurable_snd)))
      measurable_const

private theorem measurable_accruedOutputsM_prod (m : Told H R) (f : Member m)
    {cost : Draw H R → Fin R → ℕ → ℝ≥0∞} (hcost : ∀ r k, Measurable fun d => cost d r k) :
    Measurable fun p : Time × Draw H R => accruedOutputsM m f cost p.1 p.2 := by
  have hout : ∀ r k, Measurable fun d : Draw H R => d.outAtM f r k := measurable_outAtM f
  unfold accruedOutputsM
  exact measurable_const.mul (Finset.measurable_sum _ fun r _ =>
    measurable_tsum_ennreal_local fun k =>
      Measurable.ite (measurableSet_lt ((hout r k).comp measurable_snd) measurable_fst)
        ((hcost r k).comp measurable_snd) measurable_const)

private theorem measurable_accruedSyncM (m : Told H R) (f : Member m)
    {S : Fin R → ℕ → Set (Draw H R)} (hS : ∀ r k, MeasurableSet (S r k))
    {G : Fin R → ℕ → Draw H R → ℝ} (hG : ∀ r k, Measurable (G r k)) (n : ℕ) :
    Measurable fun d : Draw H R => accruedSyncM m f S G d n := by
  have hpt := fun r => measurable_playTime_indicator_local (measurable_outAtM f) hS hG r n
  unfold accruedSyncM
  refine measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_)
  have hmeas : Measurable fun d : Draw H R =>
      if d ∈ {d | (Spec.playTime (d.outAtM f p.1) (playsSG S G d p.1) n).isSome}
          ∩ {d | (Spec.playTime (d.outAtM f p.2) (playsSG S G d p.2) n).isSome} then
        ENNReal.ofReal (((Spec.playTime (d.outAtM f p.1) (playsSG S G d p.1) n).getD 0
          - (Spec.playTime (d.outAtM f p.2) (playsSG S G d p.2) n).getD 0) ^ 2)
      else 0 :=
    Measurable.ite ((hpt p.1).1.inter (hpt p.2).1)
      (ENNReal.measurable_ofReal.comp (((hpt p.1).2.sub (hpt p.2).2).pow_const 2))
      measurable_const
  convert hmeas using 1
  funext d
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hopt : ∀ o₁ o₂ : Option Time,
      (match o₁, o₂ with | some t₁, some t₂ => ENNReal.ofReal ((t₁ - t₂) ^ 2) | _, _ => 0)
        = if o₁.isSome ∧ o₂.isSome then ENNReal.ofReal ((o₁.getD 0 - o₂.getD 0) ^ 2) else 0 :=
    fun o₁ o₂ => by cases o₁ <;> cases o₂ <;> simp
  exact hopt _ _

private theorem measurable_accruedLatM (m : Told H R) (f : Member m)
    {S : Fin R → ℕ → Set (Draw H R)} (hS : ∀ r k, MeasurableSet (S r k))
    {G : Fin R → ℕ → Draw H R → ℝ} (hG : ∀ r k, Measurable (G r k)) (n : ℕ) :
    Measurable fun d : Draw H R => accruedLatM m f S G d n := by
  have hcap : Measurable fun d : Draw H R => d.captureAtM f n := measurable_captureAtM f n
  have hpt := fun r => measurable_playTime_indicator_local (measurable_outAtM f) hS hG r n
  unfold accruedLatM
  refine measurable_const.mul (Finset.measurable_sum _ fun r _ => ?_)
  have hmeas : Measurable fun d : Draw H R =>
      if d ∈ {d | (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome} then
        ENNReal.ofReal
          ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)
      else 0 :=
    Measurable.ite (hpt r).1
      (ENNReal.measurable_ofReal.comp ((hpt r).2.sub hcap)) measurable_const
  convert hmeas using 1
  funext d
  simp only [Set.mem_ofPred_eq]
  have hopt : ∀ o : Option Time,
      (match o with | some tp => ENNReal.ofReal (tp - d.captureAtM f n) | none => 0)
        = if o.isSome then ENNReal.ofReal (o.getD 0 - d.captureAtM f n) else 0 :=
    fun o => by cases o <;> simp
  exact hopt _

private theorem measurable_accruedTrkM (m : Told H R) (f : Member m)
    {S : Fin R → ℕ → Set (Draw H R)} (hS : ∀ r k, MeasurableSet (S r k))
    {G : Fin R → ℕ → Draw H R → ℝ} (hG : ∀ r k, Measurable (G r k)) (n : ℕ) :
    Measurable fun d : Draw H R => accruedTrkM m f S G d n := by
  have hcap : Measurable fun d : Draw H R => d.captureAtM f n := measurable_captureAtM f n
  have hpt := fun r => measurable_playTime_indicator_local (measurable_outAtM f) hS hG r n
  unfold accruedTrkM
  refine measurable_const.mul (Finset.measurable_sum _ fun r _ => ?_)
  have hmeas : Measurable fun d : Draw H R =>
      if d ∈ {d | (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome} then
        ENNReal.ofReal (((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0
          - d.captureAtM f n - m.targetLatency) ^ 2)
      else 0 :=
    Measurable.ite (hpt r).1
      (ENNReal.measurable_ofReal.comp
        ((((hpt r).2.sub hcap).sub measurable_const).pow_const 2))
      measurable_const
  convert hmeas using 1
  funext d
  simp only [Set.mem_ofPred_eq]
  have hopt : ∀ o : Option Time,
      (match o with
        | some tp => ENNReal.ofReal ((tp - d.captureAtM f n - m.targetLatency) ^ 2)
        | none => 0)
        = if o.isSome then ENNReal.ofReal ((o.getD 0 - d.captureAtM f n - m.targetLatency) ^ 2)
          else 0 :=
    fun o => by cases o <;> simp
  exact hopt _

private theorem measurable_accruedRoughM (m : Told H R) (f : Member m)
    {S : Fin R → ℕ → Set (Draw H R)} (hS : ∀ r k, MeasurableSet (S r k))
    {G : Fin R → ℕ → Draw H R → ℝ} (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    Measurable fun d : Draw H R => accruedRoughM m f S G d r k := by
  classical
  have hcap : ∀ n, Measurable fun d : Draw H R => d.captureAtM f n := measurable_captureAtM f
  have hout : ∀ r' k', Measurable fun d : Draw H R => d.outAtM f r' k' := measurable_outAtM f
  have hcont : ∀ j, MeasurableSet {d : Draw H R | PlaysContinuously (playsSG S G d r) j} :=
    fun j => measurableSet_playsContinuously_local hS hG r j
  have hspd : ∀ j, Measurable fun d : Draw H R =>
      ((d.captureAtM f ⌊G r (j + 1) d⌋₊
          + (G r (j + 1) d - ⌊G r (j + 1) d⌋₊)
              * (d.captureAtM f (⌊G r (j + 1) d⌋₊ + 1) - d.captureAtM f ⌊G r (j + 1) d⌋₊))
        - (d.captureAtM f ⌊G r j d⌋₊
          + (G r j d - ⌊G r j d⌋₊)
              * (d.captureAtM f (⌊G r j d⌋₊ + 1) - d.captureAtM f ⌊G r j d⌋₊)))
      / (d.outAtM f r (j + 1) - d.outAtM f r j) := fun j =>
    ((measurable_captured_SG_local hcap hG r (j + 1)).sub
      (measurable_captured_SG_local hcap hG r j)).div ((hout r (j + 1)).sub (hout r j))
  unfold accruedRoughM
  dsimp only
  refine Measurable.ite (hcont k) (measurable_tsum_ennreal_local fun j => ?_) measurable_const
  have hcond_meas : MeasurableSet
      {d : Draw H R | k < j ∧ PlaysContinuously (playsSG S G d r) j
        ∧ ∀ i, k < i → i < j → ¬ PlaysContinuously (playsSG S G d r) i} := by
    by_cases hkj : k < j
    · have hset : {d : Draw H R | k < j ∧ PlaysContinuously (playsSG S G d r) j
            ∧ ∀ i, k < i → i < j → ¬ PlaysContinuously (playsSG S G d r) i}
          = {d : Draw H R | PlaysContinuously (playsSG S G d r) j}
            ∩ ⋂ i ∈ Finset.Ioo k j, {d : Draw H R | PlaysContinuously (playsSG S G d r) i}ᶜ := by
        ext d
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_Ioo,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, fun i ⟨a, b⟩ => h2 i a b⟩
        · rintro ⟨h1, h2⟩; exact ⟨hkj, h1, fun i a b => h2 i ⟨a, b⟩⟩
      rw [hset]
      exact (hcont j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hcont i).compl)
    · have hset : {d : Draw H R | k < j ∧ PlaysContinuously (playsSG S G d r) j
            ∧ ∀ i, k < i → i < j → ¬ PlaysContinuously (playsSG S G d r) i} = ∅ := by
        ext d; simp [hkj]
      rw [hset]; exact MeasurableSet.empty
  refine Measurable.ite hcond_meas ?_ measurable_const
  exact ENNReal.measurable_ofReal.comp
    ((((hspd j).sub (hspd k)).pow_const 2).div
      (((((hout r j).add (hout r (j + 1))).sub (hout r k)).sub (hout r (k + 1))).div_const 2))

/-- Joint measurability of `accruedCostFromPlaysM` on `Time × Draw H R`. -/
theorem measurable_accruedCostFromPlaysM_prod (m : Told H R) (f : Member m) (c : Weights)
    {S : Fin R → ℕ → Set (Draw H R)} (hS : ∀ r k, MeasurableSet (S r k))
    {G : Fin R → ℕ → Draw H R → ℝ} (hG : ∀ r k, Measurable (G r k)) :
    Measurable fun p : Time × Draw H R => accruedCostFromPlaysM m f c S G p.1 p.2 := by
  unfold accruedCostFromPlaysM
  have h1 : Measurable fun p : Time × Draw H R =>
      c.sync * accruedFramesM m f (accruedSyncM m f S G) p.1 p.2 :=
    measurable_const.mul (measurable_accruedFramesM_prod m f (measurable_accruedSyncM m f hS hG))
  have h2 : Measurable fun p : Time × Draw H R =>
      c.latency * accruedFramesM m f (accruedLatM m f S G) p.1 p.2 :=
    measurable_const.mul (measurable_accruedFramesM_prod m f (measurable_accruedLatM m f hS hG))
  have h3 : Measurable fun p : Time × Draw H R =>
      c.tracking * accruedFramesM m f (accruedTrkM m f S G) p.1 p.2 :=
    measurable_const.mul (measurable_accruedFramesM_prod m f (measurable_accruedTrkM m f hS hG))
  have h4 : Measurable fun p : Time × Draw H R =>
      c.roughness * accruedOutputsM m f (accruedRoughM m f S G) p.1 p.2 :=
    measurable_const.mul (measurable_accruedOutputsM_prod m f (measurable_accruedRoughM m f hS hG))
  have h5 : Measurable fun p : Time × Draw H R =>
      c.missed * accruedOutputsM m f (fun d r k => (missedAt (playsSG S G d r) k : ℝ≥0∞))
        p.1 p.2 :=
    measurable_const.mul (measurable_accruedOutputsM_prod m f
      (fun r k => measurable_missedAt_SG_local hS hG r k))
  have h6 : Measurable fun p : Time × Draw H R =>
      c.discontinuities * accruedOutputsM m f
        (fun d r k => (discontinuityAt (playsSG S G d r) k : ℝ≥0∞)) p.1 p.2 :=
    measurable_const.mul (measurable_accruedOutputsM_prod m f
      (fun r k => measurable_discontinuityAt_SG_local hS hG r k))
  exact ((((h1.add h2).add h3).add h4).add h5).add h6

/-- Measurability of `accruedCostFromPlaysM` on `Draw H R` for every fixed
horizon `t : Time`. -/
theorem measurable_accruedCostFromPlaysM (m : Told H R) (f : Member m) (c : Weights)
    {S : Fin R → ℕ → Set (Draw H R)} (hS : ∀ r k, MeasurableSet (S r k))
    {G : Fin R → ℕ → Draw H R → ℝ} (hG : ∀ r k, Measurable (G r k)) (t : Time) :
    Measurable (accruedCostFromPlaysM m f c S G t) := by
  have heq : accruedCostFromPlaysM m f c S G t
      = (fun p : Time × Draw H R => accruedCostFromPlaysM m f c S G p.1 p.2)
        ∘ (fun d : Draw H R => (t, d)) :=
    funext fun _ => rfl
  rw [heq]
  exact (measurable_accruedCostFromPlaysM_prod m f c hS hG).comp
    (measurable_const.prodMk measurable_id)

/-- Pointwise agreement between the six-term accrued cost up to any horizon
`t : Time` and `accruedCostFromPlaysM m f c S G t d`. -/
theorem accruedCost_eq_accruedCostFromPlaysM {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hB : Builds m f d w) (hd : d.Regular f)
    (c : Weights) (t : Time)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    {plays : Fin R → ℕ → Option ℝ}
    (hplays : ∀ r k x, plays r k = some x ↔ d ∈ S r k ∧ G r k d = x) :
    c.sync * w.accruedFrames (w.syncCost plays) t
      + c.latency * w.accruedFrames (w.latencyCost plays) t
      + c.tracking * w.accruedFrames (w.trackingCost plays) t
      + c.roughness * w.accruedOutputs (w.roughnessCost plays) t
      + c.missed * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) t
      + c.discontinuities * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) t
      = accruedCostFromPlaysM m f c S G t d := by
  classical
  have hpeq : plays = playsSG S G d := by
    funext r k
    unfold playsSG
    by_cases hmem : d ∈ S r k
    · rw [ite_eq_left hmem]
      exact (hplays r k (G r k d)).mpr ⟨hmem, rfl⟩
    · rw [ite_eq_right hmem]
      cases hp : plays r k with
      | none => rfl
      | some x => exact absurd ((hplays r k x).mp hp).1 hmem
  have hcap_eq : ∀ n, w.source.capture n = d.captureAtM f n := fun n => by
    rw [Draw.captureAtM_eq hd n]
    have hclock_inj : Function.Injective (d.reading f m.sender) :=
      StrictMono.injective fun a b hab => by
        have := clockAdvance_strictMono (hd.clock_continuous m.sender) hab
        rw [Draw.reading_eq, Draw.reading_eq]; linarith
    have hdev_inj : Function.Injective (d.deviceReading f none) :=
      (clockAdvance_strictMono (hd.device_continuous none)).injective
    have hcap0 : w.source.capture 0 = d.timeOf f m.sender f.captureStart := by
      apply hclock_inj
      have h1 := hB.capture_start
      rw [hB.sender_eq, hB.clock] at h1
      rw [h1, Draw.reading_eq, Draw.timeOf,
        clockAdvance_clockAdvanceTime
          (clockAdvance_surjective (hd.clock_continuous m.sender)
            (hd.clock_top m.sender) (hd.clock_bot m.sender))]
      ring
    apply hdev_inj
    have h1 := hB.capture n
    rw [hcap0] at h1
    change clockAdvance (d.deviceLogRateAt f none) (w.source.capture n)
      = clockAdvance (d.deviceLogRateAt f none) (d.captureAt f n)
    rw [Draw.captureAt, Draw.deviceTime,
      clockAdvance_clockAdvanceTime
        (clockAdvance_surjective (hd.device_continuous none)
          (hd.device_top none) (hd.device_bot none))]
    change clockAdvance (d.deviceLogRateAt f none) (w.source.capture n)
      - clockAdvance (d.deviceLogRateAt f none) (d.timeOf f m.sender f.captureStart)
      = (n : ℝ) / m.rate at h1
    linarith
  have hout_eq : ∀ r k, (w.speaker r).out k = d.outAtM f r k := fun r k => by
    rw [Draw.outAtM_eq hd r k]
    have hclock_inj : Function.Injective (d.reading f (m.host r)) :=
      StrictMono.injective fun a b hab => by
        have := clockAdvance_strictMono (hd.clock_continuous (m.host r)) hab
        rw [Draw.reading_eq, Draw.reading_eq]; linarith
    have hdev_inj : Function.Injective (d.deviceReading f (some (m.device r))) :=
      (clockAdvance_strictMono (hd.device_continuous (some (m.device r)))).injective
    have hout0 : (w.speaker r).out 0 = d.timeOf f (m.host r) (f.speakerStart (m.device r)) := by
      apply hclock_inj
      have h1 := hB.speaker_start r
      rw [hB.host_eq, hB.clock] at h1
      rw [h1, Draw.reading_eq, Draw.timeOf,
        clockAdvance_clockAdvanceTime
          (clockAdvance_surjective (hd.clock_continuous (m.host r))
            (hd.clock_top (m.host r)) (hd.clock_bot (m.host r)))]
      ring
    apply hdev_inj
    have h1 := hB.speaker_out r k
    rw [hout0] at h1
    change clockAdvance (d.deviceLogRateAt f (some (m.device r))) ((w.speaker r).out k)
      = clockAdvance (d.deviceLogRateAt f (some (m.device r))) (d.outAt f r k)
    rw [Draw.outAt, Draw.deviceTime,
      clockAdvance_clockAdvanceTime
        (clockAdvance_surjective (hd.device_continuous (some (m.device r)))
          (hd.device_top (some (m.device r))) (hd.device_bot (some (m.device r))))]
    change clockAdvance (d.deviceLogRateAt f (some (m.device r))) ((w.speaker r).out k)
      - clockAdvance (d.deviceLogRateAt f (some (m.device r)))
          (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
      = (k : ℝ) / m.rate at h1
    linarith
  have hpt_eq : ∀ r n,
      w.playTime plays r n = Spec.playTime (d.outAtM f r) (playsSG S G d r) n := fun r n => by
    unfold World.playTime
    rw [hpeq]
    have ho : (w.speaker r).out = d.outAtM f r := funext (hout_eq r)
    rw [ho]
  have hsync_eq : ∀ n, w.syncCost plays n = accruedSyncM m f S G d n := fun n => by
    unfold World.syncCost World.pairCost accruedSyncM
    congr 1
    refine Finset.sum_congr (by ext p; simp) fun p _ => ?_
    rw [hpt_eq p.1 n, hpt_eq p.2 n]
    cases Spec.playTime (d.outAtM f p.1) (playsSG S G d p.1) n <;>
      cases Spec.playTime (d.outAtM f p.2) (playsSG S G d p.2) n <;> rfl
  have hlat_eq : ∀ n, w.latencyCost plays n = accruedLatM m f S G d n := fun n => by
    unfold World.latencyCost World.latencyAt World.latency accruedLatM
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hpt_eq, hcap_eq]
    cases Spec.playTime (d.outAtM f r) (playsSG S G d r) n <;> rfl
  have htrk_eq : ∀ n, w.trackingCost plays n = accruedTrkM m f S G d n := fun n => by
    unfold World.trackingCost World.trackingAt World.latency accruedTrkM
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hpt_eq, hcap_eq, hB.target_eq]
    cases Spec.playTime (d.outAtM f r) (playsSG S G d r) n <;> rfl
  have hspd_eq : ∀ r j, PlaysContinuously (playsSG S G d r) j →
      w.speed plays r j = some
        (((d.captureAtM f ⌊G r (j + 1) d⌋₊
            + (G r (j + 1) d - ⌊G r (j + 1) d⌋₊)
                * (d.captureAtM f (⌊G r (j + 1) d⌋₊ + 1) - d.captureAtM f ⌊G r (j + 1) d⌋₊))
          - (d.captureAtM f ⌊G r j d⌋₊
            + (G r j d - ⌊G r j d⌋₊)
                * (d.captureAtM f (⌊G r j d⌋₊ + 1) - d.captureAtM f ⌊G r j d⌋₊)))
        / (d.outAtM f r (j + 1) - d.outAtM f r j)) := by
    intro r j ⟨x, y, hx, hy, h1, h2⟩
    have hSj : d ∈ S r j := by by_contra h; simp [playsSG, h] at hx
    have hSj1 : d ∈ S r (j + 1) := by by_contra h; simp [playsSG, h] at hy
    have hxG : G r j d = x := by simpa [playsSG, hSj] using hx
    have hyG : G r (j + 1) d = y := by simpa [playsSG, hSj1] using hy
    unfold World.speed World.captured
    rw [hpeq, hx, hy]
    dsimp only
    rw [ite_eq_left ⟨h1, h2⟩, ← hxG, ← hyG, hcap_eq, hcap_eq, hcap_eq, hcap_eq,
      hout_eq, hout_eq]
  have hrough_eq : ∀ r k, w.roughnessCost plays r k = accruedRoughM m f S G d r k := fun r k => by
    unfold World.roughnessCost accruedRoughM
    dsimp only
    by_cases hck : PlaysContinuously (playsSG S G d r) k
    · rw [ite_eq_left hck, hspd_eq r k hck]
      unfold nextContinuous
      rw [hpeq]
      by_cases hex : ∃ j, k < j ∧ PlaysContinuously (playsSG S G d r) j
      · rw [dite_eq_left hex]
        set j₀ := Nat.find hex
        have hj₀ := Nat.find_spec hex
        have hmin : ∀ i, k < i → i < j₀ → ¬ PlaysContinuously (playsSG S G d r) i :=
          fun i h1 h2 hc => Nat.find_min hex h2 ⟨h1, hc⟩
        dsimp only
        have hsj := hspd_eq r j₀ hj₀.2
        rw [hpeq] at hsj
        rw [hsj]
        dsimp only
        rw [tsum_eq_single j₀]
        · rw [ite_eq_left ⟨hj₀.1, hj₀.2, hmin⟩, hout_eq, hout_eq, hout_eq, hout_eq]
        · intro j hne
          refine ite_eq_right fun ⟨h1, h2, h3⟩ => ?_
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Nat.find_min hex hlt ⟨h1, h2⟩
          · exact h3 j₀ hj₀.1 hgt hj₀.2
      · rw [dite_eq_right hex]
        dsimp only
        symm
        refine tsum_eq_zero_iff.mpr fun j => ite_eq_right fun ⟨h1, h2, _⟩ => hex ⟨j, h1, h2⟩
    · rw [ite_eq_right hck]
      have hnone : w.speed plays r k = none := by
        unfold World.speed
        rw [hpeq]
        cases h1 : playsSG S G d r k with
        | none => rfl
        | some x =>
          cases h2 : playsSG S G d r (k + 1) with
          | none => rfl
          | some y =>
            dsimp only
            have hnot : ¬ (x < y ∧ y < x + 2) := fun ⟨a, b⟩ => hck ⟨x, y, h1, h2, a, b⟩
            rw [ite_eq_right hnot]
      rw [hnone]
  unfold accruedCostFromPlaysM accruedFramesM accruedOutputsM
  simp only [World.accruedFrames, World.accruedOutputs]
  have hFcongr : ∀ (a b : ℕ → ℝ≥0∞), (∀ n, a n = b n) →
      (∑' n, if w.source.capture n < t then
          a n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
      = ∑' n, if d.captureAtM f n < t then
          b n * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0 :=
    fun a b hab => tsum_congr fun n => by rw [hcap_eq n, hcap_eq (n + 1), hab n]
  have hOcongr : ∀ (a b : Fin R → ℕ → ℝ≥0∞), (∀ r k, a r k = b r k) →
      ((R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if (w.speaker r).out k < t then a r k else 0)
      = (R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if d.outAtM f r k < t then b r k else 0 :=
    fun a b hab => congrArg ((R : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun r _ =>
      tsum_congr fun k => by rw [hout_eq r k, hab r k])
  rw [hFcongr _ _ hsync_eq, hFcongr _ _ hlat_eq, hFcongr _ _ htrk_eq,
    hOcongr _ _ hrough_eq, hOcongr _ _ (fun r k => by rw [hpeq]),
    hOcongr _ _ (fun r k => by rw [hpeq])]

variable {Msg : Type}
  [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
  [MeasurableSpace Msg]

/-- **Joint finite-horizon accrued cost measurability:** every
`CodedMeasurableSolution τ` has a jointly measurable
`A : Time × Draw H R → ℝ≥0∞` that agrees almost surely with the six-term
accrued cost of `τ.plays (world ω) lookahead` simultaneously for all horizons
`t : Time` (definitionally matching `World.accruedCost` from `Restarts`). -/
theorem CodedMeasurableSolution.accruedCost_measurable_joint
    {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ)
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ A : Time × Draw H R → ℝ≥0∞, Measurable A ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
        (world : Ω' → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ᵐ ω ∂P, ∀ t : Time,
            c.sync * (world ω).accruedFrames ((world ω).syncCost (τ.plays (world ω) lookahead)) t
            + c.latency *
                (world ω).accruedFrames ((world ω).latencyCost (τ.plays (world ω) lookahead)) t
            + c.tracking *
                (world ω).accruedFrames ((world ω).trackingCost (τ.plays (world ω) lookahead)) t
            + c.roughness *
                (world ω).accruedOutputs ((world ω).roughnessCost (τ.plays (world ω) lookahead)) t
            + c.missed * (world ω).accruedOutputs
                (fun r k => (missedAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
            + c.discontinuities * (world ω).accruedOutputs
                (fun r k => (discontinuityAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
              = A (t, D ω) := by
  obtain ⟨S, G, hS, hG, hSG⟩ := hτ.plays_measurable m f lookahead hex
  refine ⟨fun p => accruedCostFromPlaysM m f c S G p.1 p.2,
    measurable_accruedCostFromPlaysM_prod m f c hS hG,
    fun Ω' _ P D world hD hB => ?_⟩
  have hae_plays : ∀ᵐ ω ∂P, ∀ r k x,
      τ.plays (world ω) lookahead r k = some x ↔ D ω ∈ S r k ∧ G r k (D ω) = x := by
    rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro k
    exact hSG Ω' P D world hD hB r k
  filter_upwards [hD.ae_regular, hae_plays] with ω hd hpl t
  exact accruedCost_eq_accruedCostFromPlaysM (hB ω) hd c t hpl

/-- **Finite-horizon accrued cost measurability:** for every horizon `t : Time`
and every `CodedMeasurableSolution τ`, there is a measurable
`A : Draw H R → ℝ≥0∞` agreeing almost surely with the six-term accrued cost of
`τ.plays (world ω) lookahead` up to `t` (definitionally matching
`World.accruedCost` from `Restarts`). -/
theorem CodedMeasurableSolution.accruedCost_measurable
    {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ)
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights) (t : Time)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ A : Draw H R → ℝ≥0∞, Measurable A ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') (D : Ω' → Draw H R)
        (world : Ω' → World H R),
        Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
          ∀ᵐ ω ∂P,
            c.sync * (world ω).accruedFrames ((world ω).syncCost (τ.plays (world ω) lookahead)) t
            + c.latency *
                (world ω).accruedFrames ((world ω).latencyCost (τ.plays (world ω) lookahead)) t
            + c.tracking *
                (world ω).accruedFrames ((world ω).trackingCost (τ.plays (world ω) lookahead)) t
            + c.roughness *
                (world ω).accruedOutputs ((world ω).roughnessCost (τ.plays (world ω) lookahead)) t
            + c.missed * (world ω).accruedOutputs
                (fun r k => (missedAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
            + c.discontinuities * (world ω).accruedOutputs
                (fun r k => (discontinuityAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
              = A (D ω) := by
  obtain ⟨A, hAm, hAeq⟩ := hτ.accruedCost_measurable_joint m f lookahead c hex
  refine ⟨fun d => A (t, d), hAm.comp (measurable_const.prodMk measurable_id),
    fun Ω' _ P D world hD hB => ?_⟩
  filter_upwards [hAeq Ω' P D world hD hB] with ω hω
  exact hω t

/-- **A.e.-measurability of the finite-horizon accrued cost** in any random
world satisfying `Holds m f P world`. -/
theorem CodedMeasurableSolution.aemeasurable_accruedCost
    {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ)
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights) (t : Time)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {world : Ω → World H R}
    (hW : Holds m f P world) :
    AEMeasurable (fun ω =>
      c.sync * (world ω).accruedFrames ((world ω).syncCost (τ.plays (world ω) lookahead)) t
      + c.latency *
          (world ω).accruedFrames ((world ω).latencyCost (τ.plays (world ω) lookahead)) t
      + c.tracking *
          (world ω).accruedFrames ((world ω).trackingCost (τ.plays (world ω) lookahead)) t
      + c.roughness *
          (world ω).accruedOutputs ((world ω).roughnessCost (τ.plays (world ω) lookahead)) t
      + c.missed * (world ω).accruedOutputs
          (fun r k => (missedAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
      + c.discontinuities * (world ω).accruedOutputs
          (fun r k => (discontinuityAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t) P := by
  obtain ⟨D, hD, hB⟩ := hW
  obtain ⟨A, hAm, hAeq⟩ := hτ.accruedCost_measurable m f lookahead c t hex
  exact (hAm.comp_aemeasurable hD.aemeasurable).congr
    ((hAeq Ω P D world hD hB).mono fun _ h => h.symm)

end AccruedCostMeasurable

end Unisono.Spec.StreamingWorld
