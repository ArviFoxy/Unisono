/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.PolynomialBufferOpt

/-!
# Three-Segment Piecewise Monotone Latency Grid

Pure-algebraic single source of truth for the `121`-point (`piecewiseGridSteps = 120`) three-segment
monotone latency grid:

- Segment 1 (`j ∈ [0, 40]`): `0` to `t1 = min (maxLat / 2) (1 / 5)` (`5 ms` steps when
  `maxLat ≥ 2/5`, hitting `50 ms = 1/20` exactly at `j = 10`).
- Segment 2 (`j ∈ [40, 80]`): `t1` to `t2 = min (3 * maxLat / 4) (6 / 5)` (`25 ms` steps on
  `[200 ms, 1.2 s]` for `maxLat ≥ 8/5`).
- Segment 3 (`j ∈ [80, 120]`): `t2` to `maxLat` (`95 ms` steps on `[1.2 s, 5.0 s]` at `maxLat = 5`).

Imports **only** `Unisono.Solutions.Optimal.PolynomialBufferOpt` so `Algorithm.lean` stays fast and
lightweight.
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec (Weights)
open Unisono.Solutions.Optimal.V2

/-! ## Section 1: Definition, Exact Formulas, Monotonicity, and `ℚ → ℝ` Cast -/

/-- Number of intervals (`120`, giving `121` grid points) in the 3-segment latency grid. -/
def piecewiseGridSteps : ℕ := 120

/-- Three-segment piecewise linear latency grid on `[0, maxLat]`. -/
def piecewiseGrid {K : Type} [Field K] [LinearOrder K] (maxLat : K)
    (j : Fin (piecewiseGridSteps + 1)) : K :=
  let t1 := min (maxLat / 2) (1 / 5)
  let t2 := min (3 * maxLat / 4) (6 / 5)
  if j.val ≤ 40 then t1 * (j.val : K) / 40
  else if j.val ≤ 80 then t1 + (t2 - t1) * ((j.val - 40 : ℕ) : K) / 40
  else t2 + (maxLat - t2) * ((j.val - 80 : ℕ) : K) / 40

/-- Segment-aware adjacent step size of `piecewiseGrid maxLat` at level `L`. -/
def piecewiseStepBound {K : Type} [Field K] [LinearOrder K] (maxLat L : K) : K :=
  let t1 := min (maxLat / 2) (1 / 5)
  let t2 := min (3 * maxLat / 4) (6 / 5)
  if L ≤ t1 then t1 / 40 else if L ≤ t2 then (t2 - t1) / 40 else (maxLat - t2) / 40

section BasicEval
variable {K : Type} [Field K] [LinearOrder K]

theorem piecewiseGrid_zero (maxLat : K) : piecewiseGrid maxLat 0 = 0 := by simp [piecewiseGrid]

theorem piecewiseGrid_seg1 (maxLat : K) {j : Fin (piecewiseGridSteps + 1)} (hj : j.val ≤ 40) :
    piecewiseGrid maxLat j = min (maxLat / 2) (1 / 5) * (j.val : K) / 40 := by
  unfold piecewiseGrid; simp only [hj, ↓reduceIte]
end BasicEval

section OrderedFieldProps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem breakpoints_nonneg {maxLat : K} (h : 0 ≤ maxLat) :
    0 ≤ min (maxLat / 2) (1 / 5) ∧ min (maxLat / 2) (1 / 5) ≤ min (3 * maxLat / 4) (6 / 5)
      ∧ min (3 * maxLat / 4) (6 / 5) ≤ maxLat :=
  ⟨le_min (by linarith) (by norm_num), min_le_min (by linarith) (by norm_num),
    (min_le_left _ _).trans (by linarith)⟩

private theorem breakpoints_pos {maxLat : K} (h : 0 < maxLat) :
    0 < min (maxLat / 2) (1 / 5) ∧ min (maxLat / 2) (1 / 5) < min (3 * maxLat / 4) (6 / 5)
      ∧ min (3 * maxLat / 4) (6 / 5) < maxLat :=
  ⟨lt_min (by linarith) (by norm_num),
    lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num)),
    lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩

theorem piecewiseGrid_40 (maxLat : K) :
    piecewiseGrid maxLat ⟨40, by decide⟩ = min (maxLat / 2) (1 / 5) := by
  rw [piecewiseGrid_seg1 maxLat (by decide)]; push_cast; ring

theorem piecewiseGrid_80 (maxLat : K) :
    piecewiseGrid maxLat ⟨80, by decide⟩ = min (3 * maxLat / 4) (6 / 5) := by
  unfold piecewiseGrid
  simp only [show ¬(80 : ℕ) ≤ 40 by decide, show (80 : ℕ) ≤ 80 by decide, ↓reduceIte]; norm_num

theorem piecewiseGrid_last (maxLat : K) :
    piecewiseGrid maxLat (Fin.last piecewiseGridSteps) = maxLat := by
  unfold piecewiseGrid
  simp only [Fin.val_last, piecewiseGridSteps, show ¬(120 : ℕ) ≤ 40 by decide,
    show ¬(120 : ℕ) ≤ 80 by decide, ↓reduceIte]; norm_num

theorem piecewiseGrid_seg2 (maxLat : K) {j : Fin (piecewiseGridSteps + 1)}
    (hlo : 40 ≤ j.val) (hhi : j.val ≤ 80) :
    piecewiseGrid maxLat j = min (maxLat / 2) (1 / 5)
      + (min (3 * maxLat / 4) (6 / 5) - min (maxLat / 2) (1 / 5))
        * ((j.val - 40 : ℕ) : K) / 40 := by
  by_cases h40 : j.val = 40
  · rw [show j = ⟨40, by decide⟩ from Fin.ext h40, piecewiseGrid_40]; simp
  · unfold piecewiseGrid; simp only [show ¬j.val ≤ 40 by omega, hhi, ↓reduceIte]

theorem piecewiseGrid_seg3 (maxLat : K) {j : Fin (piecewiseGridSteps + 1)} (hlo : 80 ≤ j.val) :
    piecewiseGrid maxLat j = min (3 * maxLat / 4) (6 / 5)
      + (maxLat - min (3 * maxLat / 4) (6 / 5)) * ((j.val - 80 : ℕ) : K) / 40 := by
  by_cases h80 : j.val = 80
  · rw [show j = ⟨80, by decide⟩ from Fin.ext h80, piecewiseGrid_80]; simp
  · unfold piecewiseGrid
    simp only [show ¬j.val ≤ 40 by omega, show ¬j.val ≤ 80 by omega, ↓reduceIte]

/-- Exact adjacent differences on the three segments. -/
theorem piecewiseGrid_succ_sub_seg1 (maxLat : K) {i : Fin piecewiseGridSteps} (hi : i.val < 40) :
    piecewiseGrid maxLat i.succ - piecewiseGrid maxLat i.castSucc
      = min (maxLat / 2) (1 / 5) / 40 := by
  rw [piecewiseGrid_seg1 maxLat (show i.succ.val ≤ 40 by simp; omega),
    piecewiseGrid_seg1 maxLat (show i.castSucc.val ≤ 40 by simp; omega)]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

theorem piecewiseGrid_succ_sub_seg2 (maxLat : K) {i : Fin piecewiseGridSteps}
    (hlo : 40 ≤ i.val) (hhi : i.val < 80) :
    piecewiseGrid maxLat i.succ - piecewiseGrid maxLat i.castSucc
      = (min (3 * maxLat / 4) (6 / 5) - min (maxLat / 2) (1 / 5)) / 40 := by
  rw [piecewiseGrid_seg2 maxLat (show 40 ≤ i.succ.val by simp; omega)
      (show i.succ.val ≤ 80 by simp; omega),
    piecewiseGrid_seg2 maxLat (show 40 ≤ i.castSucc.val by simp; omega)
      (show i.castSucc.val ≤ 80 by simp; omega)]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [show i.val + 1 - 40 = (i.val - 40) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring

theorem piecewiseGrid_succ_sub_seg3 (maxLat : K) {i : Fin piecewiseGridSteps} (hlo : 80 ≤ i.val) :
    piecewiseGrid maxLat i.succ - piecewiseGrid maxLat i.castSucc
      = (maxLat - min (3 * maxLat / 4) (6 / 5)) / 40 := by
  rw [piecewiseGrid_seg3 maxLat (show 80 ≤ i.succ.val by simp; omega),
    piecewiseGrid_seg3 maxLat (show 80 ≤ i.castSucc.val by simp; omega)]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [show i.val + 1 - 80 = (i.val - 80) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring

theorem piecewiseGrid_mono {maxLat : K} (h : 0 ≤ maxLat) : Monotone (piecewiseGrid maxLat) := by
  obtain ⟨h01, h12, h2m⟩ := breakpoints_nonneg h
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  by_cases h1 : i.val < 40
  · linarith [piecewiseGrid_succ_sub_seg1 maxLat h1]
  · by_cases h2 : i.val < 80
    · linarith [piecewiseGrid_succ_sub_seg2 maxLat (i := i) (by omega) h2]
    · linarith [piecewiseGrid_succ_sub_seg3 maxLat (i := i) (by omega)]

theorem piecewiseGrid_strictMono {maxLat : K} (h : 0 < maxLat) :
    StrictMono (piecewiseGrid maxLat) := by
  obtain ⟨h01, h12, h2m⟩ := breakpoints_pos h
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  by_cases h1 : i.val < 40
  · linarith [piecewiseGrid_succ_sub_seg1 maxLat h1]
  · by_cases h2 : i.val < 80
    · linarith [piecewiseGrid_succ_sub_seg2 maxLat (i := i) (by omega) h2]
    · linarith [piecewiseGrid_succ_sub_seg3 maxLat (i := i) (by omega)]

theorem piecewiseGrid_nonneg {maxLat : K} (h : 0 ≤ maxLat) (j : Fin (piecewiseGridSteps + 1)) :
    0 ≤ piecewiseGrid maxLat j := by
  simpa only [piecewiseGrid_zero] using piecewiseGrid_mono h (Fin.zero_le j)

theorem piecewiseGrid_le_maxLat {maxLat : K} (h : 0 ≤ maxLat) (j : Fin (piecewiseGridSteps + 1)) :
    piecewiseGrid maxLat j ≤ maxLat := by
  simpa only [piecewiseGrid_last] using piecewiseGrid_mono h (Fin.le_last j)

/-- Exact segment formulas for `maxLat ≥ 2/5`, `maxLat ≥ 8/5`, and `maxLat = 5`. -/
theorem piecewiseGrid_eq_seg1_of_le {maxLat : K} (h : (2 : K) / 5 ≤ maxLat)
    {j : Fin (piecewiseGridSteps + 1)} (hj : j.val ≤ 40) :
    piecewiseGrid maxLat j = (j.val : K) / 200 := by
  rw [piecewiseGrid_seg1 maxLat hj, min_eq_right (by linarith)]; ring

theorem piecewiseGrid_ten_eq {maxLat : K} (h : (2 : K) / 5 ≤ maxLat) :
    piecewiseGrid maxLat ⟨10, by decide⟩ = 1 / 20 := by
  rw [piecewiseGrid_eq_seg1_of_le h (by decide)]; norm_num

theorem piecewiseGrid_eq_seg2_of_le {maxLat : K} (h : (8 : K) / 5 ≤ maxLat)
    {j : Fin (piecewiseGridSteps + 1)} (hlo : 40 ≤ j.val) (hhi : j.val ≤ 80) :
    piecewiseGrid maxLat j = 1 / 5 + ((j.val - 40 : ℕ) : K) / 40 := by
  rw [piecewiseGrid_seg2 maxLat hlo hhi, min_eq_right (by linarith),
    min_eq_right (by linarith)]; ring

theorem piecewiseGrid_eq_seg3_of_le {maxLat : K} (h : (8 : K) / 5 ≤ maxLat)
    {j : Fin (piecewiseGridSteps + 1)} (hlo : 80 ≤ j.val) :
    piecewiseGrid maxLat j = 6 / 5 + (maxLat - 6 / 5) * ((j.val - 80 : ℕ) : K) / 40 := by
  rw [piecewiseGrid_seg3 maxLat hlo, min_eq_right (by linarith)]

theorem piecewiseGrid_five_seg3 {j : Fin (piecewiseGridSteps + 1)} (hlo : 80 ≤ j.val) :
    piecewiseGrid (5 : K) j = 6 / 5 + 19 * ((j.val - 80 : ℕ) : K) / 200 := by
  rw [piecewiseGrid_eq_seg3_of_le (by norm_num) hlo]; ring
end OrderedFieldProps

/-- Casting `piecewiseGrid` and `piecewiseStepBound` from `ℚ` to `ℝ` preserves values. -/
theorem piecewiseGrid_rat_cast (maxLat : ℚ) (j : Fin (piecewiseGridSteps + 1)) :
    ((piecewiseGrid maxLat j : ℚ) : ℝ) = piecewiseGrid (maxLat : ℝ) j := by
  unfold piecewiseGrid
  split_ifs <;> simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_min,
    Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]

theorem piecewiseStepBound_rat_cast (maxLat L : ℚ) :
    ((piecewiseStepBound maxLat L : ℚ) : ℝ) = piecewiseStepBound (maxLat : ℝ) (L : ℝ) := by
  dsimp only [piecewiseStepBound]
  have h1 : (L ≤ min (maxLat / 2) (1 / 5)) ↔ ((L : ℝ) ≤ min ((maxLat : ℝ) / 2) (1 / 5)) := by
    rw [← Rat.cast_le (K := ℝ)]
    simp only [Rat.cast_min, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have h2 : (L ≤ min (3 * maxLat / 4) (6 / 5))
      ↔ ((L : ℝ) ≤ min (3 * (maxLat : ℝ) / 4) (6 / 5)) := by
    rw [← Rat.cast_le (K := ℝ)]
    simp only [Rat.cast_min, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
  by_cases c1 : L ≤ min (maxLat / 2) (1 / 5)
  · simp only [c1, h1.mp c1, ↓reduceIte, Rat.cast_div, Rat.cast_min, Rat.cast_one, Rat.cast_ofNat]
  · by_cases c2 : L ≤ min (3 * maxLat / 4) (6 / 5)
    · simp only [c1, c2, h1.not.mp c1, h2.mp c2, ↓reduceIte, Rat.cast_div, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_min, Rat.cast_one, Rat.cast_ofNat]
    · simp only [c1, c2, h1.not.mp c1, h2.not.mp c2, ↓reduceIte, Rat.cast_div, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_min, Rat.cast_ofNat]

/-! ### Kernel-checkable `ℚ` smoke checks (`maxLat = 5`) -/

example : piecewiseGrid (5 : ℚ) ⟨0, by decide⟩ = 0 := by decide +kernel
example : piecewiseGrid (5 : ℚ) ⟨10, by decide⟩ = 1 / 20 := by decide +kernel
example : piecewiseGrid (5 : ℚ) ⟨40, by decide⟩ = 1 / 5 := by decide +kernel
example : piecewiseGrid (5 : ℚ) ⟨80, by decide⟩ = 6 / 5 := by decide +kernel
example : piecewiseGrid (5 : ℚ) ⟨105, by decide⟩ = 143 / 40 := by decide +kernel
example : piecewiseGrid (5 : ℚ) ⟨120, by decide⟩ = 5 := by decide +kernel

/-! ## Section 2: Step Bounds, Covering, and `coupledObj` Approximation -/

section StepAndCover
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Adjacent step-size bounds on each of the three segments and globally. -/
theorem piecewiseGrid_succ_sub_le_seg1 (maxLat : K) {i : Fin piecewiseGridSteps} (hi : i.val < 40) :
    piecewiseGrid maxLat i.succ - piecewiseGrid maxLat i.castSucc ≤ 1 / 200 := by
  rw [piecewiseGrid_succ_sub_seg1 maxLat hi]
  linarith [min_le_right (maxLat / 2) ((1 : K) / 5)]

theorem piecewiseGrid_succ_sub_le_seg2 (maxLat : K) {i : Fin piecewiseGridSteps}
    (hlo : 40 ≤ i.val) (hhi : i.val < 80) :
    piecewiseGrid maxLat i.succ - piecewiseGrid maxLat i.castSucc ≤ 1 / 40 := by
  rw [piecewiseGrid_succ_sub_seg2 maxLat hlo hhi]
  have hdiff : min (3 * maxLat / 4) (6 / 5) - min (maxLat / 2) (1 / 5) ≤ 1 := by
    by_cases hc : maxLat / 2 ≤ 1 / 5
    · rw [min_eq_left hc]; linarith [min_le_left (3 * maxLat / 4) ((6 : K) / 5)]
    · rw [min_eq_right (le_of_not_ge hc)]; linarith [min_le_right (3 * maxLat / 4) ((6 : K) / 5)]
  linarith

theorem piecewiseGrid_succ_sub_le_seg3 {maxLat : K} (h : (8 : K) / 5 ≤ maxLat)
    {i : Fin piecewiseGridSteps} (hlo : 80 ≤ i.val) :
    piecewiseGrid maxLat i.succ - piecewiseGrid maxLat i.castSucc ≤ (maxLat - 6 / 5) / 40 := by
  rw [piecewiseGrid_succ_sub_seg3 maxLat hlo, min_eq_right (by linarith)]

theorem piecewiseGrid_succ_sub_le {maxLat : K} (h : (8 : K) / 5 ≤ maxLat)
    (i : Fin piecewiseGridSteps) :
    piecewiseGrid maxLat i.succ - piecewiseGrid maxLat i.castSucc
      ≤ if i.val < 40 then 1 / 200 else if i.val < 80 then 1 / 40 else (maxLat - 6 / 5) / 40 := by
  split_ifs with h1 h2
  · exact piecewiseGrid_succ_sub_le_seg1 maxLat h1
  · exact piecewiseGrid_succ_sub_le_seg2 maxLat (by omega) h2
  · exact piecewiseGrid_succ_sub_le_seg3 h (by omega)

theorem piecewiseGrid_succ_sub_le_global {maxLat : K} (h : (8 : K) / 5 ≤ maxLat)
    (i : Fin piecewiseGridSteps) :
    piecewiseGrid maxLat i.succ - piecewiseGrid maxLat i.castSucc
      ≤ max (1 / 40) ((maxLat - 6 / 5) / 40) := by
  by_cases h1 : i.val < 40
  · exact (piecewiseGrid_succ_sub_le_seg1 maxLat h1).trans
      ((by norm_num : (1 : K) / 200 ≤ 1 / 40).trans (le_max_left _ _))
  · by_cases h2 : i.val < 80
    · exact (piecewiseGrid_succ_sub_le_seg2 maxLat (by omega) h2).trans (le_max_left _ _)
    · exact (piecewiseGrid_succ_sub_le_seg3 h (by omega)).trans (le_max_right _ _)

theorem piecewiseStepBound_nonneg {maxLat : K} (h : 0 ≤ maxLat) (L : K) :
    0 ≤ piecewiseStepBound maxLat L := by
  obtain ⟨h01, h12, h2m⟩ := breakpoints_nonneg h
  dsimp only [piecewiseStepBound]; split_ifs <;> linarith

theorem piecewiseStepBound_le_seg1 (maxLat : K) {L : K} (hL : L ≤ 1 / 5) :
    piecewiseStepBound maxLat L ≤ 1 / 200 := by
  have hlt : ¬L ≤ min (maxLat / 2) (1 / 5) → maxLat / 2 < 1 / 5 := fun c1 => by
    by_contra h; exact c1 (hL.trans (le_min (not_lt.mp h) le_rfl))
  dsimp only [piecewiseStepBound]; split_ifs with c1 c2
  · linarith [min_le_right (maxLat / 2) ((1 : K) / 5)]
  · rw [min_eq_left (hlt c1).le, min_eq_left (by linarith [hlt c1] : 3 * maxLat / 4 ≤ 6 / 5)]
    linarith [hlt c1]
  · rw [min_eq_left (by linarith [hlt c1] : 3 * maxLat / 4 ≤ 6 / 5)]; linarith [hlt c1]

theorem piecewiseStepBound_le_seg2 (maxLat : K) {L : K} (hL : L ≤ 6 / 5) :
    piecewiseStepBound maxLat L ≤ 1 / 40 := by
  dsimp only [piecewiseStepBound]; split_ifs with c1 c2
  · linarith [min_le_right (maxLat / 2) ((1 : K) / 5)]
  · by_cases hc : maxLat / 2 ≤ 1 / 5
    · rw [min_eq_left hc]; linarith [min_le_left (3 * maxLat / 4) ((6 : K) / 5)]
    · rw [min_eq_right (le_of_not_ge hc)]; linarith [min_le_right (3 * maxLat / 4) ((6 : K) / 5)]
  · have hm : 3 * maxLat / 4 < 6 / 5 := by
      by_contra h; exact c2 (hL.trans (le_min (not_lt.mp h) le_rfl))
    rw [min_eq_left hm.le]; linarith

theorem piecewiseStepBound_eq_seg3 {maxLat L : K} (h : (8 : K) / 5 ≤ maxLat) (hL : 6 / 5 < L) :
    piecewiseStepBound maxLat L = (maxLat - 6 / 5) / 40 := by
  dsimp only [piecewiseStepBound]
  rw [min_eq_right (by linarith : (1 : K) / 5 ≤ maxLat / 2),
    min_eq_right (by linarith : (6 : K) / 5 ≤ 3 * maxLat / 4)]
  simp only [show ¬L ≤ 1 / 5 by linarith, show ¬L ≤ 6 / 5 by linarith, ↓reduceIte]

/-- **Segment-aware covering lemma (`exists_piecewiseGrid_cover`):** every `L ∈ [0, maxLat]` is
covered from above by a grid point within `piecewiseStepBound maxLat L`. -/
theorem exists_piecewiseGrid_cover {maxLat L : K} (h : 0 ≤ maxLat) (hL0 : 0 ≤ L)
    (hLm : L ≤ maxLat) :
    ∃ j : Fin (piecewiseGridSteps + 1),
      L ≤ piecewiseGrid maxLat j
        ∧ piecewiseGrid maxLat j - L ≤ piecewiseStepBound maxLat L := by
  classical
  set S := Finset.univ.filter (fun j : Fin (piecewiseGridSteps + 1) => L ≤ piecewiseGrid maxLat j)
  have hlast_mem : Fin.last piecewiseGridSteps ∈ S := by simp [S, piecewiseGrid_last, hLm]
  set j := S.min' ⟨Fin.last piecewiseGridSteps, hlast_mem⟩
  have hLj : L ≤ piecewiseGrid maxLat j := (Finset.mem_filter.mp (Finset.min'_mem S _)).2
  refine ⟨j, hLj, ?_⟩
  by_cases hj0 : j.val = 0
  · rw [show j = 0 from Fin.ext hj0, piecewiseGrid_zero]; linarith [piecewiseStepBound_nonneg h L]
  · let i : Fin piecewiseGridSteps := ⟨j.val - 1, by omega⟩
    have hi_succ : i.succ = j := Fin.ext (by simp [i]; omega)
    have hi_lt : piecewiseGrid maxLat i.castSucc < L := by
      by_contra hge
      have hval : j.val ≤ i.val := Finset.min'_le S i.castSucc (by simp [S, not_lt.mp hge])
      dsimp only [i] at hval; omega
    have hj_le_of : ∀ k : Fin (piecewiseGridSteps + 1), L ≤ piecewiseGrid maxLat k → j ≤ k :=
      fun k hk => Finset.min'_le S k (by simp [S, hk])
    have hj_gt_of : ∀ k : Fin (piecewiseGridSteps + 1), piecewiseGrid maxLat k < L → k < j :=
      fun k hk => by by_contra hge; linarith [piecewiseGrid_mono h (not_lt.mp hge)]
    dsimp only [piecewiseStepBound]; split_ifs with c1 c2
    · have hj40 : j.val ≤ 40 := hj_le_of ⟨40, by decide⟩ (by rw [piecewiseGrid_40]; exact c1)
      have hstep := piecewiseGrid_succ_sub_seg1 maxLat (i := i) (by dsimp [i]; omega)
      rw [hi_succ] at hstep; linarith
    · have hj40 : 40 < j.val :=
        hj_gt_of ⟨40, by decide⟩ (by rw [piecewiseGrid_40]; exact not_le.mp c1)
      have hj80 : j.val ≤ 80 := hj_le_of ⟨80, by decide⟩ (by rw [piecewiseGrid_80]; exact c2)
      have hstep := piecewiseGrid_succ_sub_seg2 maxLat (i := i)
        (by dsimp [i]; omega) (by dsimp [i]; omega)
      rw [hi_succ] at hstep; linarith
    · have hj80 : 80 < j.val :=
        hj_gt_of ⟨80, by decide⟩ (by rw [piecewiseGrid_80]; exact not_le.mp c2)
      have hstep := piecewiseGrid_succ_sub_seg3 maxLat (i := i) (by dsimp [i]; omega)
      rw [hi_succ] at hstep; linarith

/-- Explicit per-segment covering corollaries (`5 ms`, `25 ms`, `(maxLat - 6/5)/40`). -/
theorem exists_piecewiseGrid_cover_seg1 {maxLat L : K} (h : 0 ≤ maxLat) (hL0 : 0 ≤ L)
    (hL1 : L ≤ 1 / 5) (hLm : L ≤ maxLat) :
    ∃ j : Fin (piecewiseGridSteps + 1),
      L ≤ piecewiseGrid maxLat j ∧ piecewiseGrid maxLat j - L ≤ 1 / 200 :=
  let ⟨j, h1, h2⟩ := exists_piecewiseGrid_cover h hL0 hLm
  ⟨j, h1, h2.trans (piecewiseStepBound_le_seg1 maxLat hL1)⟩
theorem exists_piecewiseGrid_cover_seg2 {maxLat L : K} (h : 0 ≤ maxLat) (hL0 : 0 ≤ L)
    (hL2 : L ≤ 6 / 5) (hLm : L ≤ maxLat) :
    ∃ j : Fin (piecewiseGridSteps + 1),
      L ≤ piecewiseGrid maxLat j ∧ piecewiseGrid maxLat j - L ≤ 1 / 40 :=
  let ⟨j, h1, h2⟩ := exists_piecewiseGrid_cover h hL0 hLm
  ⟨j, h1, h2.trans (piecewiseStepBound_le_seg2 maxLat hL2)⟩
theorem exists_piecewiseGrid_cover_seg3 {maxLat L : K} (h : (8 : K) / 5 ≤ maxLat)
    (hLlo : 6 / 5 ≤ L) (hLm : L ≤ maxLat) :
    ∃ j : Fin (piecewiseGridSteps + 1),
      L ≤ piecewiseGrid maxLat j ∧ piecewiseGrid maxLat j - L ≤ (maxLat - 6 / 5) / 40 := by
  rcases eq_or_lt_of_le hLlo with rfl | hlt
  · refine ⟨⟨80, by decide⟩, by rw [piecewiseGrid_80, min_eq_right (by linarith)], ?_⟩
    rw [piecewiseGrid_80, min_eq_right (by linarith)]; linarith
  · obtain ⟨j, h1, h2⟩ := exists_piecewiseGrid_cover (by linarith) (by linarith) hLm
    rw [piecewiseStepBound_eq_seg3 h hlt] at h2; exact ⟨j, h1, h2⟩
end StepAndCover

section CoupledObjApprox

private theorem varFin_const_eq_zero {R : ℕ} (x : ℝ) : varFin (fun _ : Fin R => x) = 0 :=
  le_antisymm ((varFin_le_meanSq _ x).trans (by simp)) (varFin_nonneg _)

private theorem coupledObj_const_le_of_pen {R : ℕ} (c : Weights) (L_tgt : ℝ) (D : Fin R → ℝ → ℝ)
    {L g err : ℝ} (herr : 0 ≤ err) (hpen : levelPenalty c L_tgt g ≤ levelPenalty c L_tgt L + err)
    (hD : ∀ r, D r g ≤ D r L) :
    coupledObj R c L_tgt D (fun _ => g) ≤ coupledObj R c L_tgt D (fun _ => L) + err := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [coupledObj, varFin_const_eq_zero, herr]
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  unfold coupledObj
  rw [varFin_const_eq_zero, varFin_const_eq_zero, mul_zero, zero_add, zero_add]
  have hsum : ∑ r : Fin R, (levelPenalty c L_tgt g + D r g)
      ≤ (∑ r : Fin R, (levelPenalty c L_tgt L + D r L)) + (R : ℝ) * err := by
    calc ∑ r : Fin R, (levelPenalty c L_tgt g + D r g)
        ≤ ∑ r : Fin R, ((levelPenalty c L_tgt L + D r L) + err) :=
          Finset.sum_le_sum fun r _ => by linarith [hD r]
      _ = (∑ r : Fin R, (levelPenalty c L_tgt L + D r L)) + (R : ℝ) * err := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hRpos.le)
  rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul] at hmul

/-- Exact constant-level `coupledObj` perturbation bound for raising `L` to `g ∈ [L, L + Δ]`
when `D r g ≤ D r L` for every speaker `r`. -/
theorem coupledObj_const_le_of_cover {R : ℕ} (c : Weights) (L_tgt : ℝ) (D : Fin R → ℝ → ℝ)
    {L g Δ : ℝ} (hLg : L ≤ g) (hΔ : g - L ≤ Δ) (hD : ∀ r, D r g ≤ D r L) :
    coupledObj R c L_tgt D (fun _ => g)
      ≤ coupledObj R c L_tgt D (fun _ => L)
        + ((c.latency : ℝ) * Δ + (c.tracking : ℝ) * (2 * max (L - L_tgt) 0 * Δ + Δ ^ 2)) := by
  have hΔ0 : 0 ≤ Δ := by linarith
  have hlat : (0 : ℝ) ≤ c.latency := c.latency.2
  have htr : (0 : ℝ) ≤ c.tracking := c.tracking.2
  have hm0 : 0 ≤ max (L - L_tgt) 0 := le_max_right _ _
  have hm : L - L_tgt ≤ max (L - L_tgt) 0 := le_max_left _ _
  refine coupledObj_const_le_of_pen c L_tgt D (by positivity) ?_ hD
  have hsq : (g - L_tgt) ^ 2 - (L - L_tgt) ^ 2 ≤ 2 * max (L - L_tgt) 0 * Δ + Δ ^ 2 := by
    rw [show (g - L_tgt) ^ 2 - (L - L_tgt) ^ 2 = (g - L) * (2 * (L - L_tgt) + (g - L)) by ring]
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * (L - L_tgt) + (g - L)
      ≤ 2 * max (L - L_tgt) 0 + Δ by linarith) (show 0 ≤ g - L by linarith)]
  unfold levelPenalty
  nlinarith [mul_le_mul_of_nonneg_left hΔ hlat, mul_le_mul_of_nonneg_left hsq htr]

/-- **Continuous-to-grid `coupledObj` approximation bound on `piecewiseGrid`:**
for any constant level `L ∈ [0, maxLat]` and nonincreasing `D r` on `[0, maxLat]`, the covering
index `j` incurs at most the local quadratic penalty of `Δ = piecewiseStepBound maxLat L`. -/
theorem exists_piecewiseGrid_coupledObj_le {R : ℕ} (c : Weights) (L_tgt : ℝ)
    {maxLat L : ℝ} (hmax : 0 ≤ maxLat) (hL0 : 0 ≤ L) (hLm : L ≤ maxLat)
    {D : Fin R → ℝ → ℝ} (hD : ∀ r, AntitoneOn (D r) (Set.Icc 0 maxLat)) :
    ∃ j : Fin (piecewiseGridSteps + 1),
      L ≤ piecewiseGrid maxLat j
        ∧ piecewiseGrid maxLat j - L ≤ piecewiseStepBound maxLat L
        ∧ coupledObj R c L_tgt D (fun _ => piecewiseGrid maxLat j)
          ≤ coupledObj R c L_tgt D (fun _ => L)
            + ((c.latency : ℝ) * piecewiseStepBound maxLat L
              + (c.tracking : ℝ) * (2 * max (L - L_tgt) 0 * piecewiseStepBound maxLat L
                + piecewiseStepBound maxLat L ^ 2)) := by
  obtain ⟨j, hLj, hgap⟩ := exists_piecewiseGrid_cover hmax hL0 hLm
  refine ⟨j, hLj, hgap, coupledObj_const_le_of_cover c L_tgt D hLj hgap fun r =>
    hD r ⟨hL0, hLm⟩ ⟨piecewiseGrid_nonneg hmax j, piecewiseGrid_le_maxLat hmax j⟩ hLj⟩

/-- Slope-bound form matching `PolynomialBufferOpt.levelSlopeBound c L_tgt maxLat`. -/
theorem exists_piecewiseGrid_coupledObj_le_slope {R : ℕ} (c : Weights) (L_tgt : ℝ)
    {maxLat L : ℝ} (hmax : 0 ≤ maxLat) (hL0 : 0 ≤ L) (hLm : L ≤ maxLat)
    {D : Fin R → ℝ → ℝ} (hD : ∀ r, AntitoneOn (D r) (Set.Icc 0 maxLat)) :
    ∃ j : Fin (piecewiseGridSteps + 1),
      L ≤ piecewiseGrid maxLat j
        ∧ coupledObj R c L_tgt D (fun _ => piecewiseGrid maxLat j)
          ≤ coupledObj R c L_tgt D (fun _ => L)
            + levelSlopeBound c L_tgt maxLat * piecewiseStepBound maxLat L := by
  obtain ⟨j, hLj, hgap⟩ := exists_piecewiseGrid_cover hmax hL0 hLm
  have hsl := levelSlopeBound_nonneg c L_tgt maxLat
  refine ⟨j, hLj, coupledObj_const_le_of_pen c L_tgt D
    (mul_nonneg hsl (piecewiseStepBound_nonneg hmax L))
    (by linarith [levelPenalty_le_add c L_tgt hLj (piecewiseGrid_le_maxLat hmax j),
      mul_le_mul_of_nonneg_left hgap hsl])
    fun r => hD r ⟨hL0, hLm⟩ ⟨piecewiseGrid_nonneg hmax j, piecewiseGrid_le_maxLat hmax j⟩ hLj⟩

/-- Per-segment (`5 ms`, `25 ms`, `(maxLat - 6/5)/40`) `coupledObj` covering bounds. -/
theorem exists_piecewiseGrid_coupledObj_le_seg1 {R : ℕ} (c : Weights) (L_tgt : ℝ)
    {maxLat L : ℝ} (hmax : 0 ≤ maxLat) (hL0 : 0 ≤ L) (hL1 : L ≤ 1 / 5) (hLm : L ≤ maxLat)
    {D : Fin R → ℝ → ℝ} (hD : ∀ r, AntitoneOn (D r) (Set.Icc 0 maxLat)) :
    ∃ j : Fin (piecewiseGridSteps + 1), L ≤ piecewiseGrid maxLat j
      ∧ coupledObj R c L_tgt D (fun _ => piecewiseGrid maxLat j)
        ≤ coupledObj R c L_tgt D (fun _ => L) + ((c.latency : ℝ) * (1 / 200)
          + (c.tracking : ℝ) * (2 * max (L - L_tgt) 0 * (1 / 200) + (1 / 200) ^ 2)) :=
  let ⟨j, hLj, hgap⟩ := exists_piecewiseGrid_cover_seg1 hmax hL0 hL1 hLm
  ⟨j, hLj, coupledObj_const_le_of_cover c L_tgt D hLj hgap fun r =>
    hD r ⟨hL0, hLm⟩ ⟨piecewiseGrid_nonneg hmax j, piecewiseGrid_le_maxLat hmax j⟩ hLj⟩

theorem exists_piecewiseGrid_coupledObj_le_seg2 {R : ℕ} (c : Weights) (L_tgt : ℝ)
    {maxLat L : ℝ} (hmax : 0 ≤ maxLat) (hL0 : 0 ≤ L) (hL2 : L ≤ 6 / 5) (hLm : L ≤ maxLat)
    {D : Fin R → ℝ → ℝ} (hD : ∀ r, AntitoneOn (D r) (Set.Icc 0 maxLat)) :
    ∃ j : Fin (piecewiseGridSteps + 1), L ≤ piecewiseGrid maxLat j
      ∧ coupledObj R c L_tgt D (fun _ => piecewiseGrid maxLat j)
        ≤ coupledObj R c L_tgt D (fun _ => L) + ((c.latency : ℝ) * (1 / 40)
          + (c.tracking : ℝ) * (2 * max (L - L_tgt) 0 * (1 / 40) + (1 / 40) ^ 2)) :=
  let ⟨j, hLj, hgap⟩ := exists_piecewiseGrid_cover_seg2 hmax hL0 hL2 hLm
  ⟨j, hLj, coupledObj_const_le_of_cover c L_tgt D hLj hgap fun r =>
    hD r ⟨hL0, hLm⟩ ⟨piecewiseGrid_nonneg hmax j, piecewiseGrid_le_maxLat hmax j⟩ hLj⟩

theorem exists_piecewiseGrid_coupledObj_le_seg3 {R : ℕ} (c : Weights) (L_tgt : ℝ)
    {maxLat L : ℝ} (hmax : (8 : ℝ) / 5 ≤ maxLat) (hLlo : 6 / 5 ≤ L) (hLm : L ≤ maxLat)
    {D : Fin R → ℝ → ℝ} (hD : ∀ r, AntitoneOn (D r) (Set.Icc 0 maxLat)) :
    ∃ j : Fin (piecewiseGridSteps + 1), L ≤ piecewiseGrid maxLat j
      ∧ coupledObj R c L_tgt D (fun _ => piecewiseGrid maxLat j)
        ≤ coupledObj R c L_tgt D (fun _ => L) + ((c.latency : ℝ) * ((maxLat - 6 / 5) / 40)
          + (c.tracking : ℝ) * (2 * max (L - L_tgt) 0 * ((maxLat - 6 / 5) / 40)
            + ((maxLat - 6 / 5) / 40) ^ 2)) :=
  let ⟨j, hLj, hgap⟩ := exists_piecewiseGrid_cover_seg3 hmax hLlo hLm
  ⟨j, hLj, coupledObj_const_le_of_cover c L_tgt D hLj hgap fun r =>
    hD r ⟨by linarith, hLm⟩
      ⟨piecewiseGrid_nonneg (by linarith) j, piecewiseGrid_le_maxLat (by linarith) j⟩ hLj⟩

/-- Direct multi-speaker `coupledGridOpt` plug-in on `piecewiseGrid` for `maxLat ≥ 8/5`. -/
theorem coupledObj_coupledGridOpt_piecewiseGrid_le {R : ℕ} (c : Weights) (L_tgt : ℝ)
    {maxLat : ℝ} (hmax : (8 : ℝ) / 5 ≤ maxLat) {D : Fin R → ℝ → ℝ}
    (hD : ∀ r, AntitoneOn (D r) (Set.Icc 0 maxLat)) (L : Fin R → ℝ)
    (hL : ∀ r, 0 ≤ L r ∧ L r ≤ maxLat) :
    coupledObj R c L_tgt D (coupledGridOpt c L_tgt (piecewiseGrid maxLat) D)
      ≤ coupledObj R c L_tgt D L
        + gridDiscErr c L_tgt maxLat (max (1 / 40) ((maxLat - 6 / 5) / 40)) := by
  simpa only [piecewiseGrid_zero, piecewiseGrid_last] using
    coupledObj_coupledGridOpt_le c L_tgt (piecewiseGrid_mono (by linarith))
      (le_trans (by norm_num) (le_max_left (1 / 40) _))
      (piecewiseGrid_succ_sub_le_global hmax)
      (by simpa only [piecewiseGrid_zero, piecewiseGrid_last] using hD) L
      (by simpa only [piecewiseGrid_zero, piecewiseGrid_last] using hL)
end CoupledObjApprox
end Unisono.Solutions.Adaptive
