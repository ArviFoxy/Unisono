/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunBad

/-!
# The levels that a speaker plays at, sample by sample

The host of a speaker holds a level for it, which changes only when the host learns of a new round
of the sender. This file follows that level along the output samples of the speaker.

* `RunRequests.block_mono`, `RunRequests.step_mono`: later output samples lie in later blocks, and
  their requests are handled at later steps of the run.
* `runLevel`, `runRound`: the level that the host holds for the speaker, and the round that the
  host holds, when it handles the request of output sample `k`.
* `runRound_mono`, `runLevel_eq_roundLevels`: the round does not go back, and the level is that of
  the sender's round with that number.
* `card_runLevel_change_le`: among the first `N` samples, the level changes at most as often as
  the round of the host grows between the first and the last.

What this file does not show: when the host learns of a round.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {w : World H R} {la : ℕ+}
  {c : Weights} {u adaptTime : ℝ} {r : Fin R} {B n : ℕ → ℕ}

/-- Later output samples lie in later blocks. -/
theorem RunRequests.block_mono (hreq : RunRequests m w la c u adaptTime r B n) {k k' : ℕ}
    (h : k ≤ k') : B k ≤ B k' := by
  by_contra hlt
  have h1 := (hreq k).1
  have h2 := (hreq k').1
  unfold PlaybackDevice.block at h1 h2
  rw [List.mem_range'_1] at h1 h2
  have h3 : (w.speaker r).first (B k' + 1) ≤ (w.speaker r).first (B k) :=
    (w.speaker r).first_strictMono.monotone (by omega)
  have h4 : (w.speaker r).first (B k') ≤ (w.speaker r).first (B k' + 1) :=
    (w.speaker r).first_strictMono.monotone (Nat.le_succ _)
  omega

/-- The requests of later output samples are handled at later steps. -/
theorem RunRequests.step_mono (hreq : RunRequests m w la c u adaptTime r B n) {k k' : ℕ}
    (h : k ≤ k') : n k ≤ n k' := by
  rcases (hreq.block_mono h).lt_or_eq with hlt | heq
  · exact (asked_step_lt _ w la (hreq k).2.1 (hreq k').2.1 hlt).le
  · by_contra hgt
    have h1 := askedNext_succ_of_asked (adaptiveCodedSolutionOfTold m la c u adaptTime) w la
      (hreq k').2.2
    have h2 := askedNext_monotone (adaptiveCodedSolutionOfTold m la c u adaptTime) w la r
      (show n k' + 1 ≤ n k by omega)
    have h3 := (hreq k).2.1
    simp only at h2
    omega

/-- **The level that the host of speaker `r` holds for it at the request of output sample `k`**
(`runLevel`). -/
def runLevel (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (n : ℕ → ℕ) (k : ℕ) : ℝ :=
  (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (n k) (w.host r)).levels r

/-- **The round that the host of speaker `r` holds at the request of output sample `k`**
(`runRound`). -/
def runRound (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (n k) (w.host r)).epochId

/-- The round of the host does not go back from one output sample to a later one. -/
theorem runRound_mono (hreq : RunRequests m w la c u adaptTime r B n) :
    Monotone (runRound m w la c u adaptTime r n) := fun _ _ h =>
  host_epochId_mono (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (w.host r)
    (hreq.step_mono h)

/-- The level at an output sample is that of the sender's round that the host holds. -/
theorem runLevel_eq_roundLevels (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (r : Fin R) (n : ℕ → ℕ) (k : ℕ) :
    runLevel m w la c u adaptTime r n k
      = roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (runRound m w la c u adaptTime r n k) r :=
  congrFun (host_levels_eq_roundLevels (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w
    la (n k) (w.host r)) r

open Classical in
/-- **The changes of the level, counted** (`card_runLevel_change_le`): among the first `N` output
samples of a speaker, the level that its host holds for it changes from one sample to the next at
most as often as the round of the host grows from the first sample to sample `N`. -/
theorem card_runLevel_change_le (hreq : RunRequests m w la c u adaptTime r B n) (N : ℕ) :
    ((Finset.range N).filter fun k =>
        runLevel m w la c u adaptTime r n (k + 1) ≠ runLevel m w la c u adaptTime r n k).card
      + runRound m w la c u adaptTime r n 0 ≤ runRound m w la c u adaptTime r n N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmono : runRound m w la c u adaptTime r n N ≤ runRound m w la c u adaptTime r n (N + 1) :=
      runRound_mono hreq (Nat.le_succ N)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hch
    · have hne : runRound m w la c u adaptTime r n N ≠ runRound m w la c u adaptTime r n (N + 1) :=
        fun he => hch (by
          rw [runLevel_eq_roundLevels, runLevel_eq_roundLevels, he])
      rw [Finset.card_insert_of_notMem (fun hmem =>
        absurd (Finset.mem_range.1 (Finset.mem_filter.1 hmem).1) (lt_irrefl N))]
      omega
    · omega

end Unisono.Solutions.Adaptive
