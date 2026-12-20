/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Processes.Backlog

@[expose] public noncomputable section

namespace Unisono.Spec.Streaming

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

theorem backlog_shift_sub (X : Time → ℝ) (c t : Time) :
    Processes.backlog (fun u => X (u + -c) - X (-c)) (t + c)
      = Processes.backlog X t := by
  unfold Processes.backlog
  congr 1
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s - c, by linarith, ?_⟩
    dsimp only
    have h1 : t + c + -c = t := by ring
    have h2 : s + -c = s - c := by ring
    rw [h1, h2]; ring
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s + c, by linarith, ?_⟩
    dsimp only
    have h1 : t + c + -c = t := by ring
    have h2 : s + c + -c = s := by ring
    rw [h1, h2]; ring

end Unisono.Spec.Streaming
