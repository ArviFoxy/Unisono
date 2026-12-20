/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Objectives
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public noncomputable section

namespace Unisono.Spec

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

namespace World

/-- The weighted sum of the six approved objectives accrued by `plays` in world
`w` up to true time `T`. -/
def accruedCost (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights) (T : Time) :
    ℝ≥0∞ :=
  c.sync * w.accruedFrames (w.syncCost plays) T
    + c.latency * w.accruedFrames (w.latencyCost plays) T
    + c.tracking * w.accruedFrames (w.trackingCost plays) T
    + c.roughness * w.accruedOutputs (w.roughnessCost plays) T
    + c.missed * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
    + c.discontinuities * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T

/-- The long-run cost of a playback is the `longRun` average of `accruedCost`. -/
theorem cost_eq_longRun_accruedCost (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) :
    w.cost plays c = longRun (w.accruedCost plays c) := rfl

theorem accruedFrames_monotone (w : World H R) (cost : ℕ → ℝ≥0∞) :
    Monotone (w.accruedFrames cost) := by
  intro T₁ T₂ hT
  unfold accruedFrames
  refine tsum_le_tsum fun n => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hT) h2
  · exact zero_le
  · exact le_rfl

theorem accruedOutputs_monotone (w : World H R) (cost : Fin R → ℕ → ℝ≥0∞) :
    Monotone (w.accruedOutputs cost) := by
  intro T₁ T₂ hT
  unfold accruedOutputs
  refine mul_le_mul_right (Finset.sum_le_sum fun r _ => tsum_le_tsum fun k => ?_) _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hT) h2
  · exact zero_le
  · exact le_rfl

/-- Accrued cost is monotone in the horizon `T`. -/
theorem accruedCost_monotone (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights) :
    Monotone (w.accruedCost plays c) := by
  intro T₁ T₂ hT
  unfold accruedCost
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact mul_le_mul_right (w.accruedFrames_monotone _ hT) _
  · exact mul_le_mul_right (w.accruedFrames_monotone _ hT) _
  · exact mul_le_mul_right (w.accruedFrames_monotone _ hT) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ hT) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ hT) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ hT) _

end World

end Unisono.Spec
