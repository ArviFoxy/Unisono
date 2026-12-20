/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.CodedRunMessages

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **The sender holds the frames of the kept blocks handed over** (`handed_frames_held`), for a
capture device with blocks of `bs` frames. -/
theorem handed_frames_held {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    {bs : ℕ} (hfirst : ∀ b, w.source.first b = b * bs) (n : ℕ) :
    ∀ b < (σ.states w la n).handedNext, w.source.kept b = true →
      Finset.Ico (b * bs) ((b + 1) * bs) ⊆ (σ.states w la n).held w.sender := by
  induction n with
  | zero =>
    exact fun b hb => absurd hb (by simp [CodedSolution.states, CodedState.start, State.start])
  | succ n ih =>
    obtain ⟨h, obs, st', hv, -, hheld, -, -, -, -, hheld', -, -, hhand, hnext, -⟩ :=
      coded_step σ w la n
    have hmono : (σ.states w la n).held w.sender ⊆ (σ.states w la (n + 1)).held w.sender :=
      codedSolution_held_mono σ w la w.sender (Nat.le_succ n)
    intro b' hb' hk
    rcases hnext with ⟨b, hb, hb1, hb0⟩ | ⟨hb, -⟩
    · by_cases hlt : b' < b
      · exact (ih b' (by rw [hb0]; exact hlt) hk).trans hmono
      · have hbb : b = b' := by rw [hb1] at hb'; omega
        subst hbb
        obtain ⟨rfl, rfl, -⟩ := hhand b hb
        intro x hx
        rw [hheld', CodedState.handle_held, ite_eq_left rfl]
        refine Finset.mem_union_right _ ?_
        simp only [Observation.frames, List.map_map, List.mem_toFinset, List.mem_map,
          Function.comp_apply]
        refine ⟨x, ?_, rfl⟩
        rw [CaptureDevice.brings_of_kept hk, CaptureDevice.block, hfirst, hfirst,
          List.mem_range'_1]
        have := Finset.mem_Ico.1 hx
        omega
    · exact (ih b' (hb ▸ hb') hk).trans hmono

end Unisono.Solutions.Adaptive
