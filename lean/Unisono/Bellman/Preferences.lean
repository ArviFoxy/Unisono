-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Objectives

/-!
# Listening preferences

The target is provisional. It describes relative prices independently
of the region where a particular proof gives a useful guarantee.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman
open Unisono.Spec
open scoped NNReal

/-- Initial reference amounts for the target in the README. All times
are in seconds. The speed derivative has units of inverse seconds. -/
structure ListeningReferences where
  delay : ℝ
  targetError : ℝ
  spread : ℝ
  speedDerivative : ℝ
  /-- Total missing seconds in the reference interval, however the silent slots are grouped. -/
  gap : ℝ
  shortInterval : ℝ
  longInterval : ℝ
  delay_pos : 0 < delay
  error_pos : 0 < targetError
  spread_pos : 0 < spread
  derivative_pos : 0 < speedDerivative
  gap_pos : 0 < gap
  below_silence : gap < shortInterval
  room : 3 * shortInterval ≤ longInterval

namespace ListeningReferences

variable (t : ListeningReferences) {rate : ℝ}

/-- A provisional projective polytope. Each inequality prices a
physical reference amount. No hyperprior or controller knob occurs. -/
def target (rate : ℝ) : Set Weights := {c |
  let M := rate * (c.missed : ℝ)
  let L := (c.latency : ℝ) * t.delay / M
  let T := (c.tracking : ℝ) * t.targetError^2 / M
  let S := (c.sync : ℝ) * t.spread^2 / M
  let W := (c.roughness : ℝ) * t.speedDerivative^2 / M
  let low := t.gap / t.longInterval
  0 < (c.missed : ℝ) ∧
    low ≤ L+T ∧ max low L ≤ S ∧ max low L ≤ W ∧
    L+T+S+W ≤ t.gap / t.shortInterval}

/-- Every split between delay and tracking is possible, including
both endpoints where a single timing objective is active. -/
theorem realize (hf : 0 < rate) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c ∈ t.target rate,
      (c.latency : ℝ) * t.delay = x * ((c.latency : ℝ) * t.delay +
        (c.tracking : ℝ) * t.targetError^2) := by
  have hg := t.gap_pos
  have hs := hg.trans t.below_silence
  have hl : 0 < t.longInterval := (by positivity : 0 < 3 * t.shortInterval).trans_le t.room
  let p := t.gap / t.longInterval
  have h₀ : 0 ≤ p := (div_pos hg hl).le
  have budget : p + p + p ≤ t.gap / t.shortInterval := by
    rw [show p+p+p = 3*t.gap/t.longInterval by unfold p; ring,
      div_le_div_iff₀ hl hs]
    linarith only [mul_le_mul_of_nonneg_left t.room hg.le]
  let price (z scale : ℝ) := (z / scale).toNNReal
  have unit (z s : ℝ) (hz : 0 ≤ z) (hs : 0 < s) : (price z s : ℝ)*s = z := by
    rw [show (price z s : ℝ) = z/s from Real.coe_toNNReal _ (div_nonneg hz hs.le),
      div_mul_cancel₀ _ hs.ne']
  let c : Weights :=
    { missed := price 1 rate
      latency := price (x*p) t.delay, tracking := price ((1-x)*p) (t.targetError^2)
      sync := price p (t.spread^2), roughness := price p (t.speedDerivative^2) }
  have hm : rate * (c.missed : ℝ) = 1 := (mul_comm ..).trans (unit _ _ zero_le_one hf)
  have hl' := unit _ _ (mul_nonneg hx.1 h₀) t.delay_pos
  have ht := unit _ _ (mul_nonneg (sub_nonneg.mpr hx.2) h₀) (sq_pos_of_pos t.error_pos)
  have hsum : x*p+(1-x)*p = p := by ring
  refine ⟨c,?_,?_⟩
  · change 0 < (c.missed : ℝ) ∧ _
    refine ⟨pos_of_mul_pos_right (hm.symm ▸ zero_lt_one) hf.le,?_⟩
    simp only [hm,div_one]
    change p ≤ _ ∧ _ ∧ _ ∧ _
    dsimp only [c]
    rw [hl',ht,hsum,unit _ _ h₀ (sq_pos_of_pos t.spread_pos),
      unit _ _ h₀ (sq_pos_of_pos t.derivative_pos)]
    have hu := max_le le_rfl (mul_le_of_le_one_left h₀ hx.2)
    exact ⟨le_rfl,hu,hu,budget⟩
  · dsimp only [c]
    rw [hl',ht,hsum]

end ListeningReferences
end Unisono.Solutions.Tight.Bellman
