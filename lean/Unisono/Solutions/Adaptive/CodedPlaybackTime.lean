/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorld

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld

variable {H : Type} {R : ℕ}

section CoverageVsMissed

private theorem codedState_sendAll_plays_eq'' [DecidableEq H] {Msg : Type} (w : World H R)
    (src : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
    (st : CodedState H R Msg) :
    (st.sendAll w src t held sends).plays = st.plays := by
  induction sends generalizing st with
  | nil => rfl
  | cons _ _ ih => simp only [CodedState.sendAll, List.foldl_cons]; exact ih _

/-- **Universal causal playout inequality (`codedSolution_plays_capture_lt_out`):**
for EVERY `CodedSolution τ`, EVERY `w : World H R`, and EVERY played sample
`τ.plays w lookahead r k = some x`, we have `0 ≤ x` and
`w.source.capture ⌊x⌋.toNat < (w.speaker r).out k`. -/
theorem codedSolution_plays_capture_lt_out [DecidableEq H] {Msg : Type}
    (τ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+) (r : Fin R) (k : ℕ) {x : ℝ}
    (hx : τ.plays w lookahead r k = some x) :
    0 ≤ x ∧ w.source.capture ⌊x⌋.toNat < (w.speaker r).out k := by
  have hstep : ∀ step : ℕ, (τ.states w lookahead step).plays r k = some x →
      0 ≤ x ∧ w.source.capture ⌊x⌋.toNat < (w.speaker r).out k := by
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
                rw [codedState_sendAll_plays_eq''] at h1
                exact ih h1
            | arrival idx =>
                dsimp only at h1
                cases hget : st.inFlight[idx]? with
                | none => rw [hget] at h1; exact ih h1
                | some m =>
                    rw [hget] at h1
                    dsimp only [CodedState.handle] at h1
                    rw [codedState_sendAll_plays_eq''] at h1
                    exact ih h1
            | timer idx =>
                dsimp only at h1
                cases hget : st.timers[idx]? with
                | none => rw [hget] at h1; exact ih h1
                | some u =>
                    rw [hget] at h1
                    dsimp only [CodedState.handle] at h1
                    rw [codedState_sendAll_plays_eq''] at h1
                    exact ih h1
            | asked r' b' =>
                dsimp only [CodedState.handle] at h1
                rw [codedState_sendAll_plays_eq''] at h1
                split_ifs at h1 with hrk hlt
                · obtain ⟨rfl, _⟩ := hrk
                  cases hact : (τ (w.host r) _).plays k with
                  | none => rw [hact] at h1; simp [playable] at h1
                  | some y =>
                      rw [hact] at h1
                      dsimp only [playable] at h1
                      split_ifs at h1 with hcond
                      · simp only [Option.some.injEq] at h1
                        subst y
                        have hx0 : 0 ≤ x := hcond.1
                        have hfl_nn : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
                        have hcast : ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
                          exact_mod_cast Int.toNat_of_nonneg hfl_nn
                        have hdist : |((⌊x⌋.toNat : ℕ) : ℝ) - x| < ((lookahead : ℕ) : ℝ) := by
                          rw [hcast, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
                          have h1la : (1 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := by
                            exact_mod_cast lookahead.pos
                          linarith [Int.lt_floor_add_one x]
                        have hmem : ⌊x⌋.toNat ∈ st.held (w.host r) := by
                          have hm := hcond.2 ⌊x⌋.toNat hdist
                          simpa [Observation.frames] using hm
                        obtain ⟨bc, hbc, j, hj, hchain⟩ :=
                          coded_held_implies_causal_arrival τ w lookahead hmem
                        have hcap_le_hand : w.source.capture ⌊x⌋.toNat ≤ w.source.handed bc := by
                          have hmem_blk : ⌊x⌋.toNat ≤ w.source.first (bc + 1) - 1 := by
                            simp only [CaptureDevice.block, List.mem_range'] at hbc
                            obtain ⟨m, hm, hmeq⟩ := hbc
                            have hlt_f : w.source.first bc < w.source.first (bc + 1) :=
                              w.source.first_strictMono (Nat.lt_succ_self bc)
                            omega
                          exact (w.source.capture_strictMono.monotone hmem_blk).trans
                            (w.source.handed_after bc)
                        have hhand_le_ev : w.source.handed bc ≤ τ.eventTime w lookahead j :=
                          Chain.le hchain
                        have hev_le_step : τ.eventTime w lookahead j
                            ≤ τ.eventTime w lookahead step :=
                          τ.eventTime_mono w lookahead hj.le
                        have hstep_eq : τ.eventTime w lookahead step = (w.speaker r).asked b' := by
                          unfold CodedSolution.eventTime
                          change (match earliest (st.toState.key w) st.toState.due with
                            | some e => (st.toState.key w e).1 | none => 0) = _
                          rw [he]; rfl
                        exact ⟨hx0, lt_of_le_of_lt
                          (hcap_le_hand.trans (hhand_le_ev.trans (hev_le_step.trans hstep_eq.le)))
                          hlt⟩
                · exact ih h1
  unfold CodedSolution.plays at hx
  split_ifs at hx with hex
  · exact hstep (Nat.find hex) hx

end CoverageVsMissed

end Unisono.Solutions.Adaptive.Unified
