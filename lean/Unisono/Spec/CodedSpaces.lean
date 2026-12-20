/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.CodedTransport
public import Unisono.Spec.EventSpaces

@[expose] public noncomputable section

namespace Unisono.Spec.Streaming

open MeasureTheory Filter Topology CodedTransport
open scoped ENNReal NNReal

namespace RunMeasurable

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

end CodedCombinators

end RunMeasurable

open scoped RunMeasurable

section CodedMeasurableDef

variable {H : Type} {R : ℕ} {Msg : Type}

/-- A coded solution is measurable if each host's action map is measurable from
its view `List (Event H R (Msg × CodedSend))` to `CodedAction H Msg`. -/
def CodedMeasurableSolution [MeasurableSpace H] [MeasurableSpace Msg]
    (τ : CodedSolution H R Msg) : Prop :=
  ∀ h : H, Measurable (τ h)

end CodedMeasurableDef

end Unisono.Spec.Streaming
