/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.CodedTransport

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

section PlaysNonnegAndRoughness

private theorem codedState_sendAll_plays_eq' [DecidableEq H] {Msg : Type} (w : World H R)
    (src : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
    (st : CodedState H R Msg) :
    (st.sendAll w src t held sends).plays = st.plays := by
  induction sends generalizing st with
  | nil => rfl
  | cons x xs ih =>
      simp only [CodedState.sendAll, List.foldl_cons]
      exact ih _

/-- Every played position `some x` of ANY `CodedSolution` is nonnegative (`0 ≤ x`). -/
theorem codedSolution_plays_nonneg [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) (r : Fin R) (k : ℕ) {x : ℝ}
    (hx : τ.plays w lookahead r k = some x) : 0 ≤ x := by
  have hstep : ∀ step : ℕ, (τ.states w lookahead step).plays r k = some x → 0 ≤ x := by
    intro step
    induction step with
    | zero => intro h0; cases h0
    | succ step ih =>
        intro h1
        dsimp only [CodedSolution.states] at h1
        set st := τ.states w lookahead step
        unfold CodedState.step at h1
        cases he : earliest (st.toState.key w) st.toState.due with
        | none => rw [he] at h1; exact ih h1
        | some due =>
            rw [he] at h1
            cases due with
            | handed b' =>
                dsimp only [CodedState.handle] at h1
                rw [codedState_sendAll_plays_eq'] at h1
                exact ih h1
            | arrival idx =>
                dsimp only at h1
                cases hget : st.inFlight[idx]? with
                | none => rw [hget] at h1; exact ih h1
                | some m =>
                    rw [hget] at h1
                    dsimp only [CodedState.handle] at h1
                    rw [codedState_sendAll_plays_eq'] at h1
                    exact ih h1
            | timer idx =>
                dsimp only at h1
                cases hget : st.timers[idx]? with
                | none => rw [hget] at h1; exact ih h1
                | some u =>
                    rw [hget] at h1
                    dsimp only [CodedState.handle] at h1
                    rw [codedState_sendAll_plays_eq'] at h1
                    exact ih h1
            | asked r' b' =>
                dsimp only [CodedState.handle] at h1
                rw [codedState_sendAll_plays_eq'] at h1
                split_ifs at h1 with hrk hlt
                · obtain ⟨rfl, _⟩ := hrk
                  cases hact : (τ (w.host r) _).plays k with
                  | none => rw [hact] at h1; simp [playable] at h1
                  | some y =>
                      rw [hact] at h1
                      dsimp only [playable] at h1
                      split_ifs at h1 with hcond
                      · simp only [Option.some.injEq] at h1
                        subst h1
                        exact hcond.1
                · exact ih h1
  unfold CodedSolution.plays at hx
  split_ifs at hx with hex
  · exact hstep (Nat.find hex) hx

end PlaysNonnegAndRoughness

end Unisono.Solutions.Adaptive.Unified
