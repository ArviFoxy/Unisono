/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Solution

@[expose] public noncomputable section

namespace Unisono.Spec

variable {H : Type} {R : ℕ} {Msg : Type}

/-- Every output sample belongs to a block of its playback device. -/
theorem PlaybackDevice.exists_block (d : PlaybackDevice) (k : ℕ) : ∃ b, k ∈ d.block b := by
  classical
  have hm := d.first_strictMono
  have hex : ∃ b, k < d.first (b + 1) := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hm.id_le (k + 1))⟩
  refine ⟨Nat.find hex, ?_⟩
  have hspec := Nat.find_spec hex
  have hlow : d.first (Nat.find hex) ≤ k := by
    cases hb : Nat.find hex with
    | zero =>
      rw [d.first_zero]
      exact Nat.zero_le k
    | succ b =>
      have hmin := Nat.find_min hex (show b < Nat.find hex by omega)
      exact not_lt.mp hmin
  unfold PlaybackDevice.block
  rw [List.mem_range'_1]
  have h2 : d.first (Nat.find hex) ≤ d.first (Nat.find hex + 1) := (hm (Nat.lt_succ_self _)).le
  omega

open Classical in
/-- The block of an output sample of a playback device. -/
def PlaybackDevice.blockOf (d : PlaybackDevice) (k : ℕ) : ℕ := Nat.find (d.exists_block k)

/-- An output sample belongs to its block. -/
theorem PlaybackDevice.mem_blockOf (d : PlaybackDevice) (k : ℕ) : k ∈ d.block (d.blockOf k) := by
  classical
  exact Nat.find_spec (d.exists_block k)

end Unisono.Spec
