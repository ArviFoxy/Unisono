/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunRounds

/-!
# The requests and the reference positions of a run

The bounds on the playback of a run of the adaptive algorithm are stated for the steps that handle
the requests of the output samples of a speaker (`RunRequests`) and for reference positions `X k`
whose latency at output sample `k` is a given sequence `z k`. This file shows that both exist in
every run that passes every true time, in every world with devices.

* `exists_mem_block`: every output sample of a playback device lies in one of its blocks.
* `exists_runRequests`: in a run that passes every true time, every output sample of a speaker
  has a block and a step of the run that handles the request of that block.
* `exists_positions`: for every sequence of latencies `z` there are positions `X` with
  `captured (X k) = out k - z k`.

What this file does not show: what the playback costs.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-- Every output sample of a playback device lies in one of its blocks. -/
theorem exists_mem_block (dev : PlaybackDevice) (k : ℕ) : ∃ b, k ∈ dev.block b := by
  classical
  have hm := dev.first_strictMono
  have hex : ∃ b, k < dev.first (b + 1) :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hm.id_le (k + 1))⟩
  refine ⟨Nat.find hex, ?_⟩
  have hspec := Nat.find_spec hex
  unfold PlaybackDevice.block
  rw [List.mem_range'_1]
  constructor
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, dev.first_zero]
      exact Nat.zero_le k
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel hpos] at hmin
      exact not_lt.mp hmin
  · have := (hm (Nat.lt_succ_self (Nat.find hex))).le
    omega

/-- **The requests of the samples of a speaker exist** (`exists_runRequests`). In a run of the
adaptive algorithm that passes every true time, every output sample `k` of speaker `r` lies in a
block `B k`, and a step `n k` of the run handles the request of that block. -/
theorem exists_runRequests (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ)
    (hnz : ∀ T : Time,
      ∃ n, T ≤ (adaptiveCodedSolutionOfTold m la c u adaptTime).eventTime w la n) (r : Fin R) :
    ∃ B n : ℕ → ℕ, RunRequests m w la c u adaptTime r B n := by
  choose B hB using exists_mem_block (w.speaker r)
  choose n hn using fun k =>
    exists_asked_step_of_nonZeno (adaptiveCodedSolutionOfTold m la c u adaptTime) w la hnz r (B k)
  exact ⟨B, n, fun k => ⟨hB k, (hn k).1, (hn k).2⟩⟩

omit [DecidableEq H] in
/-- **Positions with given latencies exist** (`exists_positions`): for every sequence `z` there
are positions `X` of the source with `captured (X k) = out k - z k` at the output samples of
speaker `r`. -/
theorem exists_positions (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R) (z : ℕ → ℝ) :
    ∃ X : ℕ → ℝ, ∀ k, w.captured (X k) = (w.speaker r).out k - z k := by
  choose X hX using fun k => exists_captured_eq hw hd ((w.speaker r).out k - z k)
  exact ⟨X, hX⟩

end Unisono.Solutions.Adaptive
