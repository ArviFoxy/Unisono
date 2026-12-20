/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.CodedActions

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω]

section AlgorithmDecodingBridge

variable {H : Type} {R : ℕ}

/-- Block `b`'s frame interval `[b * bs, (b + 1) * bs)` is identically slot `b % k` of
`fecGroup k bs (b / k)`. -/
theorem fecGroup_blockFrames_eq (k : ℕ+) (bs b : ℕ) :
    (fecGroup k bs (b / k)).blockFrames ⟨b % k, Nat.mod_lt b k.pos⟩
      = Finset.Ico (b * bs) ((b + 1) * bs) := by
  unfold fecGroup; dsimp only
  have hdiv : b / (k : ℕ) * (k : ℕ) + b % (k : ℕ) = b := by rw [mul_comm]; exact Nat.div_add_mod b k
  rw [hdiv]

/-- **Direct delivery or ARQ retransmission recovery:** whenever systematic symbol `b % k` belongs
to the received symbol set `S` of `fecGroup k bs (b / k)`, every frame of block `b` is recovered. -/
theorem blockFrames_subset_recovered_of_mem_sys (k : ℕ+) (bs b : ℕ) {S : Finset ℕ}
    (hmem : b % (k : ℕ) ∈ S) :
    Finset.Ico (b * bs) ((b + 1) * bs) ⊆ (fecGroup k bs (b / k)).recovered S := by
  rw [← fecGroup_blockFrames_eq k bs b]
  unfold FecGroup.recovered
  split_ifs with hcard
  · exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ _)
  · intro n hn
    refine Finset.mem_biUnion.mpr
      ⟨b % (k : ℕ), Finset.mem_filter.mpr ⟨hmem, Nat.mod_lt b k.pos⟩, ?_⟩
    simp only [FecGroup.needs, fecGroup, Nat.mod_lt b k.pos, ↓reduceDIte]
    exact hn

/-- **MDS-FEC group recovery:** whenever at least `k` distinct symbols of `fecGroup k bs (b / k)`
have arrived (`k ≤ S.card`), every frame of block `b` is recovered. -/
theorem blockFrames_subset_recovered_of_card_ge (k : ℕ+) (bs b : ℕ) {S : Finset ℕ}
    (hcard : (k : ℕ) ≤ S.card) :
    Finset.Ico (b * bs) ((b + 1) * bs) ⊆ (fecGroup k bs (b / k)).recovered S := by
  rw [← fecGroup_blockFrames_eq k bs b, FecGroup.recovered_of_le hcard]
  exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ _)

theorem codedState_held_subset_handle [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) (st : CodedState H R Msg) (h h' : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    st.held h' ⊆ (st.handle σ w lookahead h t obs).held h' := by
  unfold CodedState.handle; dsimp only
  rw [(CodedState.sendAll_fields w h t _ _ _).1]
  unfold CodedState.observe; dsimp only
  by_cases hh : h' = h
  · subst hh; simp only [Function.update_self]; exact Finset.subset_union_left
  · simp [Function.update_of_ne hh]

theorem codedState_held_subset_step [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) (st : CodedState H R Msg) (h : H) :
    st.held h ⊆ (st.step σ w lookahead).held h := by
  unfold CodedState.step
  cases earliest (st.toState.key w) st.toState.due with
  | none => exact Finset.Subset.refl _
  | some e =>
    cases e with
    | handed b => exact codedState_held_subset_handle σ w lookahead st _ h _ _
    | asked r b => exact codedState_held_subset_handle σ w lookahead st _ h _ _
    | arrival p =>
      dsimp only
      cases st.inFlight[p]? with
      | none => exact Finset.Subset.refl _
      | some m =>
        dsimp only
        exact codedState_held_subset_handle σ w lookahead
          { st with inFlight := st.inFlight.eraseIdx p } m.destination h m.arrival _
    | timer p =>
      dsimp only
      cases st.timers[p]? with
      | none => exact Finset.Subset.refl _
      | some u =>
        dsimp only
        exact codedState_held_subset_handle σ w lookahead
          { st with timers := st.timers.eraseIdx p } u.host h u.time _

theorem codedSolution_held_mono [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) (h : H) {n N : ℕ} (hnN : n ≤ N) :
    (σ.states w lookahead n).held h ⊆ (σ.states w lookahead N).held h := by
  induction hnN with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (codedState_held_subset_step σ w lookahead _ h)

/-- **Spec-level arrival decoding theorem (`codedState_blockFrames_subset_held_of_arrival`):**
if step `n` delivers a message `m` to `m.destination` carrying symbol `i` of `fecGroup k bs (b / k)`
such that either `i = b % k` (direct / ARQ) or `k` distinct symbols of the group are now present,
then every frame of block `b` is in `(σ.states w lookahead N).held m.destination` for `N > n`. -/
theorem codedState_blockFrames_subset_held_of_arrival [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+) (k : ℕ+) (bs b n p : ℕ)
    (m : InFlight H (Msg × CodedSend)) (i : ℕ)
    (he : earliest ((σ.states w lookahead n).toState.key w)
      ((σ.states w lookahead n).toState.due) = some (.arrival p))
    (hp : (σ.states w lookahead n).inFlight[p]? = some m)
    (hsym : m.contents.2 = .fec (fecGroup k bs (b / k)) i)
    (hrec : i = b % (k : ℕ)
      ∨ (k : ℕ) ≤ (insert i ((σ.states w lookahead n).symbols m.destination
          (fecGroup k bs (b / k)))).card)
    {N : ℕ} (hN : n + 1 ≤ N) :
    Finset.Ico (b * bs) ((b + 1) * bs) ⊆ (σ.states w lookahead N).held m.destination := by
  refine Finset.Subset.trans ?_ (codedSolution_held_mono σ w lookahead m.destination hN)
  set st := σ.states w lookahead n
  have hstep : (σ.states w lookahead (n + 1)).held m.destination
      = st.held m.destination ∪ st.brought m := by
    change (st.step σ w lookahead).held m.destination = _
    unfold CodedState.step; rw [he]; dsimp only; rw [hp]; dsimp only [CodedState.handle]
    rw [(CodedState.sendAll_fields w m.destination m.arrival _ _ _).1]
    simp [CodedState.observe, Observation.frames]
  rw [hstep]
  refine Finset.Subset.trans ?_ Finset.subset_union_right
  unfold CodedState.brought; rw [hsym]
  rcases hrec with rfl | hcard
  · exact blockFrames_subset_recovered_of_mem_sys k bs b (Finset.mem_insert_self _ _)
  · exact blockFrames_subset_recovered_of_card_ge k bs b hcard

end AlgorithmDecodingBridge

end Unisono.Solutions.Adaptive
