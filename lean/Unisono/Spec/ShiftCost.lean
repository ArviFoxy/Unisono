/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Topologies

@[expose] public noncomputable section

namespace Unisono.Spec

open scoped ENNReal NNReal
open Filter Topology

variable {H : Type} {R : ℕ}

/-- What a shift `x` of the speakers' play times costs at one frame, for
weights `c`: `c.sync` times the variance of the shifts across the speakers,
plus `c.tracking` times the mean of their squares. -/
def shiftCost (c : Weights) (x : Fin R → ℝ) : ℝ :=
  (c.sync : ℝ) * varFin x + (c.tracking : ℝ) * ((∑ r : Fin R, x r ^ 2) / R)

theorem shiftCost_nonneg (c : Weights) (x : Fin R → ℝ) : 0 ≤ shiftCost c x := by
  unfold shiftCost varFin
  have h1 : 0 ≤ (∑ r : Fin R, (x r - meanFin x) ^ 2) / (R : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R)
  have h2 : 0 ≤ (∑ r : Fin R, x r ^ 2) / (R : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R)
  have hs : (0 : ℝ) ≤ c.sync := c.sync.coe_nonneg
  have ht : (0 : ℝ) ≤ c.tracking := c.tracking.coe_nonneg
  positivity

/-- The weighted synchronization and tracking cost of a frame that the
speakers play with latencies `ℓ`, when its target latency is `t`
(`World.weighted_frame_modal_split`). -/
def frameCost (c : Weights) (ℓ : Fin R → ℝ) (t : ℝ) : ℝ :=
  ((c.sync : ℝ) + (c.tracking : ℝ)) * varFin ℓ + (c.tracking : ℝ) * (meanFin ℓ - t) ^ 2

theorem frameCost_nonneg (c : Weights) (ℓ : Fin R → ℝ) (t : ℝ) : 0 ≤ frameCost c ℓ t := by
  unfold frameCost
  have hvar : 0 ≤ varFin ℓ :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R)
  have hs : (0 : ℝ) ≤ c.sync := c.sync.coe_nonneg
  have ht : (0 : ℝ) ≤ c.tracking := c.tracking.coe_nonneg
  positivity

theorem meanFin_add (a b : Fin R → ℝ) :
    meanFin (fun r => a r + b r) = meanFin a + meanFin b := by
  unfold meanFin
  rw [Finset.sum_add_distrib, add_div]

theorem meanFin_sub (a b : Fin R → ℝ) :
    meanFin (fun r => a r - b r) = meanFin a - meanFin b := by
  unfold meanFin
  rw [Finset.sum_sub_distrib, sub_div]

/-- The variances of a sum and of a difference add up to twice the two
variances. -/
theorem varFin_add_add_varFin_sub (a b : Fin R → ℝ) :
    varFin (fun r => a r + b r) + varFin (fun r => a r - b r)
      = 2 * varFin a + 2 * varFin b := by
  unfold varFin
  rw [meanFin_add, meanFin_sub, ← add_div, ← Finset.sum_add_distrib]
  have hpt : ∀ r : Fin R,
      (a r + b r - (meanFin a + meanFin b)) ^ 2 + (a r - b r - (meanFin a - meanFin b)) ^ 2
        = 2 * (a r - meanFin a) ^ 2 + 2 * (b r - meanFin b) ^ 2 := fun r => by ring
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **A shift and its opposite cost at least twice the shift's own cost.**
Whatever latencies `ℓ` the speakers have and whatever the target `t` is, the
frame costs with the latencies shifted by `x` and by `-x` add up to at least
`2 * shiftCost c x`. -/
theorem two_mul_shiftCost_le (c : Weights) (hR : 0 < R) (ℓ x : Fin R → ℝ) (t : ℝ) :
    2 * shiftCost c x
      ≤ frameCost c (fun r => ℓ r + x r) t + frameCost c (fun r => ℓ r - x r) t := by
  have hs : (0 : ℝ) ≤ c.sync := c.sync.coe_nonneg
  have ht : (0 : ℝ) ≤ c.tracking := c.tracking.coe_nonneg
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hvarℓ : 0 ≤ varFin ℓ :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hRpos.le
  have hvar := varFin_add_add_varFin_sub ℓ x
  have hsplit := modal_sq_split hR x
  unfold shiftCost frameCost
  rw [meanFin_add, meanFin_sub, hsplit]
  have hsq : (meanFin ℓ + meanFin x - t) ^ 2 + (meanFin ℓ - meanFin x - t) ^ 2
      = 2 * (meanFin ℓ - t) ^ 2 + 2 * meanFin x ^ 2 := by ring
  nlinarith [mul_nonneg (add_nonneg hs ht) hvarℓ, mul_nonneg ht (sq_nonneg (meanFin ℓ - t))]

theorem World.accruedFrames_mono (w : World H R) {f g : ℕ → ℝ≥0∞} (h : ∀ n, f n ≤ g n)
    (T : Time) : w.accruedFrames f T ≤ w.accruedFrames g T := by
  unfold World.accruedFrames
  refine tsum_le_tsum fun n => ?_
  split_ifs
  · exact mul_le_mul_left (h n) _
  · exact le_rfl

theorem World.accruedFrames_weighted (w : World H R) (a b : ℝ≥0∞) (f g : ℕ → ℝ≥0∞) (T : Time) :
    a * w.accruedFrames f T + b * w.accruedFrames g T
      = w.accruedFrames (fun n => a * f n + b * g n) T := by
  unfold World.accruedFrames
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun n => ?_
  split_ifs
  · ring
  · simp

end Unisono.Spec
