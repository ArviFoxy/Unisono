/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Objectives
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory Filter Topology
open scoped ENNReal NNReal MeasureTheory
open Unisono.Spec

variable {H : Type} {R : ℕ}

/-- Helper: `longRun` is subadditive under pointwise addition of non-negative accrued costs. -/
theorem longRun_add_le (f g : Time → ℝ≥0∞) :
    longRun (fun T => f T + g T) ≤ longRun f + longRun g := by
  unfold longRun
  rcases eq_or_ne (limsup (fun T => f T / ENNReal.ofReal T) atTop) ⊤ with hf | hf
  · rw [hf, top_add]; exact le_top
  rcases eq_or_ne (limsup (fun T => g T / ENNReal.ofReal T) atTop) ⊤ with hg | hg
  · rw [hg, add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') (by norm_num)
  have h1 : ∀ᶠ T in atTop, f T / ENNReal.ofReal T <
      limsup (fun T => f T / ENNReal.ofReal T) atTop + (ε : ℝ≥0∞) / 2 :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hf hε2.ne')
  have h2 : ∀ᶠ T in atTop, g T / ENNReal.ofReal T <
      limsup (fun T => g T / ENNReal.ofReal T) atTop + (ε : ℝ≥0∞) / 2 :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hg hε2.ne')
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h1, h2] with T h1T h2T
  rw [ENNReal.add_div]
  calc f T / ENNReal.ofReal T + g T / ENNReal.ofReal T
      ≤ (limsup (fun T => f T / ENNReal.ofReal T) atTop + (ε : ℝ≥0∞) / 2)
        + (limsup (fun T => g T / ENNReal.ofReal T) atTop + (ε : ℝ≥0∞) / 2) :=
          add_le_add h1T.le h2T.le
    _ = limsup (fun T => f T / ENNReal.ofReal T) atTop
        + limsup (fun T => g T / ENNReal.ofReal T) atTop
        + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
    _ = limsup (fun T => f T / ENNReal.ofReal T) atTop
        + limsup (fun T => g T / ENNReal.ofReal T) atTop + (ε : ℝ≥0∞) := by
          rw [ENNReal.add_halves]

/-- Helper: `longRun` scales monotonically by any finite constant `a ≠ ⊤`. -/
theorem longRun_const_mul_le {a : ℝ≥0∞} (ha : a ≠ ⊤) (f : Time → ℝ≥0∞) :
    longRun (fun T => a * f T) ≤ a * longRun f := by
  by_cases ha0 : a = 0
  · subst ha0; simp [longRun]
  · unfold longRun
    have hdiv : (fun T : Time => (a * f T) / ENNReal.ofReal T)
        = (fun _ : Time => a) * (fun T : Time => f T / ENNReal.ofReal T) :=
      funext fun T => by simp only [Pi.mul_apply, div_eq_mul_inv, mul_assoc]
    rw [hdiv]
    have h := ENNReal.limsup_mul_le' (u := fun _ : Time => a)
      (v := fun T : Time => f T / ENNReal.ofReal T) (f := atTop)
      (Or.inl (by simp [ha0])) (Or.inl (by simp [ha]))
    simpa only [limsup_const] using h

/-- Helper: `longRun` of a monotone function bounded by `B * N + C` on `N + 1` is `≤ B`. -/
theorem longRun_le_of_nat_bound {f : Time → ℝ≥0∞} (hf : Monotone f) {B C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ N : ℕ, f ((N : ℝ) + 1) ≤ B * (N : ℝ≥0∞) + C) :
    longRun f ≤ B := by
  unfold longRun
  by_cases hB : B = ⊤
  · rw [hB]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  set M : ℝ := max 1 (C.toReal / (ε : ℝ))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop M] with T hT
  have hT_ge1 : (1 : ℝ) ≤ T := (le_max_left _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  set N : ℕ := ⌊T⌋₊
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT_pos.le
  have hT_lt : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hN_le_T : (N : ℝ≥0∞) ≤ ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hNT
  have hT_ne0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT_pos).ne'
  have hC_div : C / ENNReal.ofReal T ≤ (ε : ℝ≥0∞) := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl hT_ne0) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg ε)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hCT : C.toReal / (ε : ℝ) ≤ T := (le_max_right _ _).trans hT
    exact (div_le_iff₀' hε_pos).mp hCT
  calc f T / ENNReal.ofReal T
      ≤ f ((N : ℝ) + 1) / ENNReal.ofReal T := ENNReal.div_le_div_right (hf hT_lt.le) _
    _ ≤ (B * (N : ℝ≥0∞) + C) / ENNReal.ofReal T := ENNReal.div_le_div_right (hb N) _
    _ = B * ((N : ℝ≥0∞) / ENNReal.ofReal T) + C / ENNReal.ofReal T := by
          rw [ENNReal.add_div, mul_div_assoc]
    _ ≤ B * 1 + (ε : ℝ≥0∞) := by
          gcongr
          exact ENNReal.div_le_of_le_mul (by simpa using hN_le_T)
    _ = B + (ε : ℝ≥0∞) := by rw [mul_one]

end Unisono.Solutions.Adaptive.Unified
