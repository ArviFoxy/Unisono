/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Processes.ClockAdvance
public import Unisono.Spec.World

@[expose] public noncomputable section

namespace Unisono.Spec.Streaming

open MeasureTheory Filter Topology

/-- If a continuous log-rate `g` stays within `[-η, η]`, then `clockAdvance g`
grows at rate at least `exp (-η)` and at most `exp η` on every interval. -/
theorem clockAdvance_sub_bounds {g : Time → ℝ} {η : ℝ} (hg : Continuous g)
    (hb : ∀ t, |g t| ≤ η) {a b : Time} (hab : a ≤ b) :
    Real.exp (-η) * (b - a) ≤ clockAdvance g b - clockAdvance g a
      ∧ clockAdvance g b - clockAdvance g a ≤ Real.exp η * (b - a) := by
  have hint : ∀ x y, IntervalIntegrable (fun u => Real.exp (g u)) volume x y := fun x y =>
    (Real.continuous_exp.comp hg).intervalIntegrable x y
  have hsub : clockAdvance g b - clockAdvance g a = ∫ u in a..b, Real.exp (g u) := by
    unfold clockAdvance
    have h := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)
    linarith
  rw [hsub]
  constructor
  · have hlo : ∫ _ in a..b, Real.exp (-η) ≤ ∫ u in a..b, Real.exp (g u) :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint a b) fun u _ =>
        Real.exp_le_exp.mpr (abs_le.mp (hb u)).1
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hlo
  · have hhi : ∫ u in a..b, Real.exp (g u) ≤ ∫ _ in a..b, Real.exp η :=
      intervalIntegral.integral_mono_on hab (hint a b) intervalIntegrable_const fun u _ =>
        Real.exp_le_exp.mpr (abs_le.mp (hb u)).2
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hhi

/-- A bounded continuous log-rate deterministically drives `clockAdvance` to `+∞`. -/
theorem clockAdvance_tendsto_atTop_of_bdd {g : Time → ℝ} {η : ℝ} (hg : Continuous g)
    (hb : ∀ t, |g t| ≤ η) : Tendsto (clockAdvance g) atTop atTop := by
  have hpos : 0 < Real.exp (-η) := Real.exp_pos (-η)
  have hlin : Tendsto (fun t : ℝ => Real.exp (-η) * t) atTop atTop :=
    Tendsto.const_mul_atTop hpos tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h1 := (clockAdvance_sub_bounds hg hb ht).1
  have h0 : clockAdvance g 0 = 0 := by simp [clockAdvance]
  linarith

/-- A bounded continuous log-rate deterministically drives `clockAdvance` to `-∞`. -/
theorem clockAdvance_tendsto_atBot_of_bdd {g : Time → ℝ} {η : ℝ} (hg : Continuous g)
    (hb : ∀ t, |g t| ≤ η) : Tendsto (clockAdvance g) atBot atBot := by
  have hpos : 0 < Real.exp (-η) := Real.exp_pos (-η)
  have hlin : Tendsto (fun t : ℝ => Real.exp (-η) * t) atBot atBot :=
    Tendsto.const_mul_atBot hpos tendsto_id
  refine tendsto_atBot_mono' atBot ?_ hlin
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  have h1 := (clockAdvance_sub_bounds hg hb ht).1
  have h0 : clockAdvance g 0 = 0 := by simp [clockAdvance]
  linarith

end Unisono.Spec.Streaming
