/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunHorizon

/-!
# The cost accrued by a finite time is finite

`run_cost_le_of_time_rates` of `Unisono.Solutions.Adaptive.RunHorizon` asks that the cost accrued
before true time `0` is finite. This file shows it for every playback in every world whose
devices follow a regular draw of the streaming model: finitely many frames are captured and
finitely many samples leave before any time, and each of them costs a finite amount.

* `devices_exists_capture_ge`: all frames from some index on are captured at or after a time.
* `accruedFrames_ne_top`, `accruedOutputs_ne_top`: a finite cost per frame or per output sample
  accrues to a finite amount by any time.
* `accruedCost_ne_top`: the weighted cost of the six objectives accrued by any time is finite.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld
open scoped ENNReal

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- All frames from some index on are captured at or after time `T`. -/
theorem devices_exists_capture_ge (hw : Devices m f d w) (hd : d.Regular f) (T : Time) :
    ∃ N : ℕ, ∀ n, N ≤ n → T ≤ w.source.capture n := by
  have hdt : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
  obtain ⟨N, hN⟩ := exists_nat_ge
    ((T - w.source.capture 0) / (Real.exp (-m.clockTolerance) / m.rate))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := (devices_capture_sub_zero_bounds hw hd N).1
  have h2 := (div_le_iff₀ hdt).1 hN
  linarith [w.source.capture_strictMono.monotone hn]

/-- **A finite cost per frame accrues to a finite amount** (`accruedFrames_ne_top`). -/
theorem accruedFrames_ne_top (hw : Devices m f d w) (hd : d.Regular f) {cost : ℕ → ℝ≥0∞}
    (hc : ∀ n, cost n ≠ ⊤) (T : Time) : w.accruedFrames cost T ≠ ⊤ := by
  obtain ⟨N, hN⟩ := devices_exists_capture_ge hw hd T
  have hsupp : ∀ n ∉ Finset.range N, (if w.source.capture n < T then
      cost n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) = 0 :=
    fun n hn => ite_eq_right (not_lt.2 (hN n (not_lt.1 (Finset.mem_range.not.1 hn))))
  unfold World.accruedFrames
  rw [tsum_eq_sum hsupp]
  refine ENNReal.sum_ne_top.2 fun n _ => ?_
  split_ifs
  · exact ENNReal.mul_ne_top (hc n) ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

/-- **A finite cost per output sample accrues to a finite amount** (`accruedOutputs_ne_top`). -/
theorem accruedOutputs_ne_top (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
    {cost : Fin R → ℕ → ℝ≥0∞} (hc : ∀ r k, cost r k ≠ ⊤) (T : Time) :
    w.accruedOutputs cost T ≠ ⊤ := by
  unfold World.accruedOutputs
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hR.ne'))
    (ENNReal.sum_ne_top.2 fun r _ => ?_)
  have hsupp : ∀ k ∉ Finset.range (outIndexBefore hw hd r T),
      (if (w.speaker r).out k < T then cost r k else 0) = 0 := fun k hk =>
    ite_eq_right fun hlt =>
      hk (Finset.mem_range.2 ((out_lt_iff_lt_outIndexBefore hw hd r T k).1 hlt))
  rw [tsum_eq_sum hsupp]
  refine ENNReal.sum_ne_top.2 fun k _ => ?_
  split_ifs
  · exact hc r k
  · exact ENNReal.zero_ne_top

/-- The synchronization cost of a frame is finite. -/
theorem syncCost_ne_top (hR : 0 < R) (w : World H R) (plays : Fin R → ℕ → Option ℝ) (n : ℕ) :
    w.syncCost plays n ≠ ⊤ := by
  unfold World.syncCost
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 hR.ne')))
    (ENNReal.sum_ne_top.2 fun p _ => ?_)
  unfold World.pairCost
  split
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

/-- The latency cost of a frame is finite. -/
theorem latencyCost_ne_top (hR : 0 < R) (w : World H R) (plays : Fin R → ℕ → Option ℝ) (n : ℕ) :
    w.latencyCost plays n ≠ ⊤ := by
  unfold World.latencyCost
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hR.ne'))
    (ENNReal.sum_ne_top.2 fun r _ => ?_)
  unfold World.latencyAt
  split
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

/-- The tracking cost of a frame is finite. -/
theorem trackingCost_ne_top (hR : 0 < R) (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (n : ℕ) : w.trackingCost plays n ≠ ⊤ := by
  unfold World.trackingCost
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hR.ne'))
    (ENNReal.sum_ne_top.2 fun r _ => ?_)
  unfold World.trackingAt
  split
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

/-- The roughness cost of an output sample is finite. -/
theorem roughnessCost_ne_top (w : World H R) (plays : Fin R → ℕ → Option ℝ) (r : Fin R)
    (k : ℕ) : w.roughnessCost plays r k ≠ ⊤ := by
  unfold World.roughnessCost
  split
  · split
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  · exact ENNReal.zero_ne_top

/-- **The cost accrued by any time is finite** (`accruedCost_ne_top`): in a world whose devices
follow a regular draw, with at least one speaker, the weighted cost of the six objectives that
any playback `plays` accrues by true time `T` is finite. -/
theorem accruedCost_ne_top (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) (c : Weights) (T : Time) :
    w.accruedCost plays c T ≠ ⊤ := by
  unfold World.accruedCost
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (accruedFrames_ne_top hw hd (syncCost_ne_top hR w plays) T)
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (accruedFrames_ne_top hw hd (latencyCost_ne_top hR w plays) T)
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (accruedFrames_ne_top hw hd (trackingCost_ne_top hR w plays) T)
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (accruedOutputs_ne_top hR hw hd (roughnessCost_ne_top w plays) T)
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (accruedOutputs_ne_top hR hw hd (fun _ _ => ENNReal.natCast_ne_top _) T)
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (accruedOutputs_ne_top hR hw hd (fun _ _ => ENNReal.natCast_ne_top _) T)

end Unisono.Solutions.Adaptive
