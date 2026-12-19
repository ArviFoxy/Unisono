/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.World
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Robust filtering of device timestamps

A device reports a timestamp for each block on its host's clock (`CaptureDevice.reported`,
`PlaybackDevice.reported`), and counts its frames exactly. The reported timestamps carry coarse
quantisation (for example `1 ms` on USB), timing noise that may be correlated from block to
block, and rare gross outliers of any size (for example `±2 s`). The filters here work on the
residuals of a window of blocks, anchored on the frame counter (`counterResidual`,
`captureResidual`, `playbackResidual`), and are computable: sorting and a few field operations,
generic over the ordered field.

* `medianResidualEst`, `medianResidualEst_error_le`: if fewer than half of the window's residuals
  are gross outliers, of whatever size, and the others lie within `δ` of the anchor `c`, the
  median lies within `δ` of `c`.
* `measure_median_outlier_fail_le`: if any `q = M - M / 2` of the outlier events of a window of
  `M` residuals occur together with probability at most `p ^ q`, the median fails with
  probability at most `C(M, q) p ^ q ≤ (2 √p) ^ M` (`choose_mul_pow_le`); for `M = 25` and
  independent outliers at rate `1/50` this is below `10⁻¹⁰`
  (`measure_median_outlier_fail_window25`).
* `trimmedMeanEst`, `trimmedMean_error_le`: dropping the `t` smallest and the `t` largest
  residuals rejects up to `t` gross outliers of any size.
* `trimmedMean_mse_le`, `trimmedMean_mse_le_of_uncorrelated`: on windows with at most `t` gross
  outliers, the trimmed mean's mean squared error is at most
  `(2 E[(∑ n)²] + 32 t² ∑ E[n²]) / (M - 2 t)²`; for uncorrelated noise of second moment at most
  `σ2` this is `(2 + 32 t²) M σ2 / (M - 2 t)²`, of order `σ2 / (M - 2 t)` for a fixed `t`. A noise
  component common to the whole window is not averaged away by any filter of the window; it
  enters through `E[(∑ n)²]`.
-/

@[expose] public section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec MeasureTheory ProbabilityTheory

/-! ## Residuals anchored on the sample counter -/

section Defs

variable {K : Type*}

/-- **The residual of block `b`, anchored on the sample counter.** The device reports the
timestamp `reported b` of block `b` on its host's clock and counts its frames exactly: block `b`
starts at frame `first b`. Carrying the reported timestamp back to the anchor block `b₀` with the
estimated frame rate `rateHat` (frames per second of the host's clock) leaves
`reported b - (first b - first b₀) / rateHat`. With exact timestamps and the exact rate this is
the same for every block: the host's clock reading at the capture of the first frame of block
`b₀`. -/
def counterResidual [Field K] (reported : ℕ → K) (first : ℕ → ℕ) (b₀ : ℕ) (rateHat : K)
    (b : ℕ) : K :=
  reported b - ((first b : K) - (first b₀ : K)) / rateHat

/-- The residuals of the `M` blocks `start`, …, `start + M - 1`. -/
def residualWindow [Field K] (reported : ℕ → K) (first : ℕ → ℕ) (b₀ : ℕ) (rateHat : K)
    (start M : ℕ) : List K :=
  (List.range M).map fun j => counterResidual reported first b₀ rateHat (start + j)

/-- **The median filter** (`medianResidualEst`): sort the window and take the entry at position
`length / 2`, the middle one of an odd window. -/
def medianResidualEst [LinearOrder K] [Zero K] (residuals : List K) : K :=
  (residuals.insertionSort (· ≤ ·)).getD (residuals.length / 2) 0

/-- **The trimmed mean** (`trimmedMeanEst`): sort the window, drop its `t` smallest and its `t`
largest entries and average the rest. -/
def trimmedMeanEst [Field K] [LinearOrder K] (t : ℕ) (residuals : List K) : K :=
  (((residuals.insertionSort (· ≤ ·)).drop t).take (residuals.length - 2 * t)).sum
    / ((residuals.length - 2 * t : ℕ) : K)

/-- `x` clipped to the band `[c - N, c + N]`. -/
def clipBand [LinearOrder K] [Add K] [Sub K] (c N x : K) : K := max (c - N) (min (c + N) x)

end Defs

/-- The residuals of the capture device of a world, anchored at block `b₀`. -/
noncomputable def captureResidual {H : Type} {R : ℕ} (w : World H R) (b₀ : ℕ) (rateHat : ℝ)
    (b : ℕ) : ℝ :=
  counterResidual w.source.reported w.source.first b₀ rateHat b

/-- The residuals of the playback device of speaker `r` of a world, anchored at block `b₀`. -/
noncomputable def playbackResidual {H : Type} {R : ℕ} (w : World H R) (r : Fin R) (b₀ : ℕ)
    (rateHat : ℝ) (b : ℕ) : ℝ :=
  counterResidual (w.speaker r).reported (w.speaker r).first b₀ rateHat b

/-! ## Order statistics and the band of inliers -/

section Deterministic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Field K] [IsStrictOrderedRing K] in
/-- In a sorted list, if `v < l[i]` then at least `length - i` entries exceed `v`. -/
theorem length_sub_le_countP_of_lt_getElem {l : List K} (hs : l.Pairwise (· ≤ ·)) {i : ℕ}
    (hi : i < l.length) {v : K} (hv : v < l[i]) :
    l.length - i ≤ l.countP (fun x => decide (v < x)) := by
  have hle := List.sortedLE_iff_getElem_le_getElem_of_le.1 hs.sortedLE
  have hdrop : (l.drop i).countP (fun x => decide (v < x)) = (l.drop i).length := by
    rw [List.countP_eq_length]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hij : i + j < l.length := by rw [List.length_drop] at hj; omega
    rw [List.getElem_drop]
    simpa using lt_of_lt_of_le hv (hle (hi := hi) (hj := hij) (Nat.le_add_right i j))
  calc l.length - i = (l.drop i).length := List.length_drop.symm
    _ = (l.drop i).countP (fun x => decide (v < x)) := hdrop.symm
    _ ≤ l.countP (fun x => decide (v < x)) := (List.drop_sublist i l).countP_le

omit [Field K] [IsStrictOrderedRing K] in
/-- In a sorted list, if `l[i] < v` then at least `i + 1` entries are below `v`. -/
theorem succ_le_countP_of_getElem_lt {l : List K} (hs : l.Pairwise (· ≤ ·)) {i : ℕ}
    (hi : i < l.length) {v : K} (hv : l[i] < v) :
    i + 1 ≤ l.countP (fun x => decide (x < v)) := by
  have hle := List.sortedLE_iff_getElem_le_getElem_of_le.1 hs.sortedLE
  have hlen : (l.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  have htake : (l.take (i + 1)).countP (fun x => decide (x < v)) = (l.take (i + 1)).length := by
    rw [List.countP_eq_length]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hji : j ≤ i := by rw [hlen] at hj; omega
    have hjl : j < l.length := by omega
    rw [List.getElem_take]
    simpa using lt_of_le_of_lt (hle (hi := hjl) (hj := hi) hji) hv
  calc i + 1 = (l.take (i + 1)).length := hlen.symm
    _ = (l.take (i + 1)).countP (fun x => decide (x < v)) := htake.symm
    _ ≤ l.countP (fun x => decide (x < v)) := (List.take_sublist (i + 1) l).countP_le

/-- **The middle of the sorted window lies in the band.** If at most `t` entries of `l` lie
farther than `δ` from `c`, then every entry of the sorted list at a position `i` with `t ≤ i` and
`i + t < length` lies within `δ` of `c`, however far the other entries are. -/
theorem abs_sorted_getElem_sub_le {l : List K} {c δ : K} {t : ℕ}
    (hout : l.countP (fun x => decide (δ < |x - c|)) ≤ t) {i : ℕ}
    (hi : i < (l.insertionSort (· ≤ ·)).length) (hti : t ≤ i) (hit : i + t < l.length) :
    |(l.insertionSort (· ≤ ·))[i] - c| ≤ δ := by
  have hs : (l.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ l
  have hp : (l.insertionSort (· ≤ ·)).Perm l := List.perm_insertionSort _ l
  have hlen : (l.insertionSort (· ≤ ·)).length = l.length := hp.length_eq
  rw [abs_le]
  by_contra hcon
  rw [not_and_or, not_le, not_le] at hcon
  rcases hcon with hlo | hhi
  · have h1 := succ_le_countP_of_getElem_lt hs hi (v := c - δ) (by linarith)
    have h2 : (l.insertionSort (· ≤ ·)).countP (fun x => decide (x < c - δ))
        ≤ l.countP (fun x => decide (δ < |x - c|)) := by
      rw [List.Perm.countP_eq _ hp]
      apply List.countP_mono_left
      intro x _ hx
      simp only [decide_eq_true_eq] at hx ⊢
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    omega
  · have h1 := length_sub_le_countP_of_lt_getElem hs hi (v := c + δ) (by linarith)
    have h2 : (l.insertionSort (· ≤ ·)).countP (fun x => decide (c + δ < x))
        ≤ l.countP (fun x => decide (δ < |x - c|)) := by
      rw [List.Perm.countP_eq _ hp]
      apply List.countP_mono_left
      intro x _ hx
      simp only [decide_eq_true_eq] at hx ⊢
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    omega

/-- **Outlier immunity of the median** (`medianResidualEst_error_le`). If fewer than half of the
residuals lie farther than `δ` from `c`, the median lies within `δ` of `c`. In particular, if
fewer than half of the residuals are gross outliers, of any size whatever, and every other
residual lies within `δ` of `c`, the median lies within `δ` of `c`. -/
theorem medianResidualEst_error_le {l : List K} {c δ : K}
    (hout : 2 * l.countP (fun x => decide (δ < |x - c|)) < l.length) :
    |medianResidualEst l - c| ≤ δ := by
  have hlen : (l.insertionSort (· ≤ ·)).length = l.length := List.length_insertionSort _ l
  have hi : l.length / 2 < (l.insertionSort (· ≤ ·)).length := by rw [hlen]; omega
  unfold medianResidualEst
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact abs_sorted_getElem_sub_le le_rfl hi (by omega) (by omega)

/-- **Outlier immunity of the median, labelled form.** If the set `out` of gross outliers holds
fewer than half of the `M` entries of the window and every other entry lies within `δ` of `c`,
the median lies within `δ` of `c`. -/
theorem medianResidualEst_ofFn_error_le {M : ℕ} {x : Fin M → K} {c δ : K} (out : Finset (Fin M))
    (hin : ∀ j, j ∉ out → |x j - c| ≤ δ) (hfew : 2 * out.card < M) :
    |medianResidualEst (List.ofFn x) - c| ≤ δ := by
  apply medianResidualEst_error_le
  rw [List.countP_ofFn, List.length_ofFn]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_)) hfew
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj
  by_contra hnot
  exact absurd (hin j hnot) (not_le.2 hj)

/-- A list whose entries all lie within `δ` of `c` sums to within `length * δ` of
`length * c`. -/
theorem abs_sum_sub_length_mul_le {L : List K} {c δ : K} (h : ∀ x ∈ L, |x - c| ≤ δ) :
    |L.sum - L.length * c| ≤ L.length * δ := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := h x (by simp)
    have hL := ih fun y hy => h y (by simp [hy])
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ]
    calc |x + L.sum - (L.length + 1) * c| = |(x - c) + (L.sum - L.length * c)| := by
          congr 1; ring
      _ ≤ |x - c| + |L.sum - L.length * c| := abs_add_le _ _
      _ ≤ δ + L.length * δ := add_le_add hx hL
      _ = (L.length + 1) * δ := by ring

/-- Every entry that the trimmed mean keeps lies within `δ` of `c` when at most `t` entries of the
window lie farther than `δ` from `c`. -/
theorem abs_sub_le_of_mem_trimmed {l : List K} {c δ : K} {t : ℕ}
    (hout : l.countP (fun x => decide (δ < |x - c|)) ≤ t) {x : K}
    (hx : x ∈ ((l.insertionSort (· ≤ ·)).drop t).take (l.length - 2 * t)) :
    |x - c| ≤ δ := by
  have hlen : (l.insertionSort (· ≤ ·)).length = l.length := List.length_insertionSort _ l
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_take, List.getElem_drop]
  have hj' : j < l.length - 2 * t := by
    rw [List.length_take] at hj; omega
  exact abs_sorted_getElem_sub_le hout (by rw [hlen]; omega) (by omega) (by omega)

/-- **Outlier rejection of the trimmed mean** (`trimmedMean_error_le`). If `2 t` is less than the
window's length and at most `t` residuals lie farther than `δ` from `c` (at most `t` gross
outliers of any size, every other residual within `δ` of `c`), the trimmed mean lies within `δ`
of `c`. -/
theorem trimmedMean_error_le {l : List K} {c δ : K} {t : ℕ} (ht : 2 * t < l.length)
    (hout : l.countP (fun x => decide (δ < |x - c|)) ≤ t) :
    |trimmedMeanEst t l - c| ≤ δ := by
  unfold trimmedMeanEst
  set kept := ((l.insertionSort (· ≤ ·)).drop t).take (l.length - 2 * t) with hkept
  have hklen : kept.length = l.length - 2 * t := by
    rw [hkept, List.length_take, List.length_drop, List.length_insertionSort]; omega
  have hm : (0 : K) < ((l.length - 2 * t : ℕ) : K) := by
    exact_mod_cast (by omega : 0 < l.length - 2 * t)
  have hsum := abs_sum_sub_length_mul_le (c := c) (δ := δ)
    fun x (hx : x ∈ kept) => abs_sub_le_of_mem_trimmed hout hx
  rw [hklen] at hsum
  rw [show kept.sum / ((l.length - 2 * t : ℕ) : K) - c
      = (kept.sum - ((l.length - 2 * t : ℕ) : K) * c) / ((l.length - 2 * t : ℕ) : K) by
    field_simp]
  rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
  linarith

end Deterministic

/-! ## Clipping and the trimmed sum -/

section Clip

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- Clipping to a band is monotone. -/
theorem clipBand_mono (c N : K) : Monotone (clipBand c N) :=
  fun _ _ hab => max_le_max le_rfl (min_le_min le_rfl hab)

/-- Clipping leaves an entry of the band unchanged. -/
theorem clipBand_of_abs_le {c N x : K} (h : |x - c| ≤ N) : clipBand c N x = x := by
  unfold clipBand
  rw [abs_le] at h
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- A clipped value lies in the band. -/
theorem abs_clipBand_sub_le {c N : K} (hN : 0 ≤ N) (x : K) : |clipBand c N x - c| ≤ N := by
  unfold clipBand
  rw [abs_le]
  have h1 : c - N ≤ max (c - N) (min (c + N) x) := le_max_left _ _
  have h2 : max (c - N) (min (c + N) x) ≤ c + N := max_le (by linarith) (min_le_left _ _)
  constructor <;> linarith

omit [IsStrictOrderedRing K] in
/-- Sorting commutes with clipping. -/
theorem insertionSort_map_clipBand (c N : K) (l : List K) :
    (l.map (clipBand c N)).insertionSort (· ≤ ·) = (l.insertionSort (· ≤ ·)).map (clipBand c N) :=
  List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _)
    ((List.pairwise_insertionSort _ l).map _ fun _ _ hab => clipBand_mono c N hab)
    ((List.perm_insertionSort _ _).trans ((List.perm_insertionSort _ l).symm.map _))

end Clip

/-- **Deviation of the trimmed sum.** Let every noise value `n j` of a window of `M > 2 t` entries
lie within `N` of zero, and let `x j = c + n j` for all entries but at most `t`, which may take
any values. Then `(M - 2 t)` times the trimmed mean's error differs from the noise sum `∑ n` by at
most `4 t N`. -/
theorem abs_trimmed_sub_sum_le {M t : ℕ} (ht : 2 * t < M) {x n : Fin M → ℝ} {c N : ℝ}
    (hN : ∀ j, |n j| ≤ N) (hout : (Finset.univ.filter fun j => x j ≠ c + n j).card ≤ t) :
    |((M - 2 * t : ℕ) : ℝ) * (trimmedMeanEst t (List.ofFn x) - c) - ∑ j, n j| ≤ 4 * t * N := by
  have hM : 0 < M := by omega
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN ⟨0, hM⟩)
  have hlen : (List.ofFn x).length = M := List.length_ofFn
  -- All but at most `t` entries lie in the band `[c - N, c + N]`.
  have hband : (List.ofFn x).countP (fun y => decide (N < |y - c|)) ≤ t := by
    rw [List.countP_ofFn]
    refine le_trans (Finset.card_le_card fun j hj => ?_) hout
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
    intro hxj
    rw [hxj, add_sub_cancel_left] at hj
    exact absurd (hN j) (not_le.2 hj)
  set l' := (List.ofFn x).insertionSort (· ≤ ·) with hl'
  have hl'len : l'.length = M := by rw [hl', List.length_insertionSort, hlen]
  set m := M - 2 * t with hm
  set kept := (l'.drop t).take m with hkept
  have hin : ∀ a ∈ kept, |a - c| ≤ N := fun a ha =>
    abs_sub_le_of_mem_trimmed hband (by rw [hlen]; exact ha)
  -- The clipped sorted window.
  set L := l'.map (clipBand c N) with hL
  have hLlen : L.length = M := by rw [hL, List.length_map, hl'len]
  have hLband : ∀ y ∈ L, |y - c| ≤ N := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact abs_clipBand_sub_le hN0 z
  have hkeptL : (L.drop t).take m = kept := by
    rw [hL, ← List.map_drop, ← List.map_take, List.map_congr_left fun a ha =>
      clipBand_of_abs_le (hin a ha), List.map_id']
  have hLsum : L.sum = ∑ j, clipBand c N (x j) := by
    rw [hL, ((List.perm_insertionSort _ (List.ofFn x)).map _).sum_eq, List.map_ofFn,
      List.sum_ofFn]
    rfl
  -- The two trimmed ends of the clipped window.
  have hsplit : L.sum = (L.take t).sum + kept.sum + ((L.drop t).drop m).sum := by
    rw [← hkeptL, add_assoc, List.sum_take_add_sum_drop, List.sum_take_add_sum_drop]
  have hlen₁ : (L.take t).length = t := by rw [List.length_take, hLlen]; omega
  have hlen₂ : ((L.drop t).drop m).length = t := by
    rw [List.length_drop, List.length_drop, hLlen]; omega
  have he₁ := abs_sum_sub_length_mul_le fun y (hy : y ∈ L.take t) =>
    hLband y (List.mem_of_mem_take hy)
  have he₂ := abs_sum_sub_length_mul_le fun y (hy : y ∈ (L.drop t).drop m) =>
    hLband y (List.mem_of_mem_drop (List.mem_of_mem_drop hy))
  rw [hlen₁] at he₁
  rw [hlen₂] at he₂
  -- The outliers move the clipped sum by at most `2 t N`.
  have hclip : |∑ j, clipBand c N (x j) - M * c - ∑ j, n j| ≤ 2 * t * N := by
    have hterm : ∀ j, |clipBand c N (x j) - c - n j| ≤ if x j ≠ c + n j then 2 * N else 0 := by
      intro j
      split_ifs with hj
      · calc |clipBand c N (x j) - c - n j| ≤ |clipBand c N (x j) - c| + |n j| := abs_sub _ _
          _ ≤ N + N := add_le_add (abs_clipBand_sub_le hN0 _) (hN j)
          _ = 2 * N := by ring
      · have hj : x j = c + n j := not_not.1 hj
        rw [hj, clipBand_of_abs_le (by rw [add_sub_cancel_left]; exact hN j)]
        simp
    calc |∑ j, clipBand c N (x j) - M * c - ∑ j, n j|
        = |∑ j, (clipBand c N (x j) - c - n j)| := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; simp
      _ ≤ ∑ j, |clipBand c N (x j) - c - n j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (if x j ≠ c + n j then 2 * N else 0) := Finset.sum_le_sum fun j _ => hterm j
      _ = (Finset.univ.filter fun j => x j ≠ c + n j).card * (2 * N) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ t * (2 * N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hout) (by positivity)
      _ = 2 * t * N := by ring
  -- The trimmed mean times `m` is the kept sum.
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hT : (m : ℝ) * (trimmedMeanEst t (List.ofFn x) - c) = kept.sum - m * c := by
    have h : trimmedMeanEst t (List.ofFn x) = kept.sum / (m : ℝ) := by
      unfold trimmedMeanEst
      rw [hlen]
    rw [h]
    field_simp
  have hMm : (M : ℝ) = m + 2 * t := by
    have : M = m + 2 * t := by omega
    exact_mod_cast this
  rw [hT]
  calc |kept.sum - m * c - ∑ j, n j|
      = |-((L.take t).sum - t * c) - (((L.drop t).drop m).sum - t * c)
          + (∑ j, clipBand c N (x j) - M * c - ∑ j, n j)| := by
        congr 1; rw [← hLsum, hsplit, hMm]; ring
    _ ≤ |(L.take t).sum - t * c| + |((L.drop t).drop m).sum - t * c|
          + |∑ j, clipBand c N (x j) - M * c - ∑ j, n j| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_neg]
    _ ≤ t * N + t * N + 2 * t * N := by gcongr
    _ = 4 * t * N := by ring

/-! ## Mean squared error of the trimmed mean -/

section MeanSquare

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Variance reduction of the trimmed mean** (`trimmedMean_mse_le`). The window holds `M > 2 t`
residuals `x j = c + n j`, except that gross outliers may replace any of them by arbitrary values;
the noise `n j` (quantisation, Gaussian timing error, or both, correlated or not) has finite
second moments. On the windows with at most `t` gross outliers, the trimmed mean's mean squared
error is at most `(2 E[(∑ n)²] + 32 t² ∑ E[n²]) / (M - 2 t)²`. -/
theorem trimmedMean_mse_le {M t : ℕ} (ht : 2 * t < M) {x n : Fin M → Ω → ℝ} (c : ℝ)
    (hn : ∀ j, MemLp (n j) 2 P) :
    ∫ ω, (if (Finset.univ.filter fun j => x j ω ≠ c + n j ω).card ≤ t
        then (trimmedMeanEst t (List.ofFn fun j => x j ω) - c) ^ 2 else 0) ∂P
      ≤ (2 * ∫ ω, (∑ j, n j ω) ^ 2 ∂P + 32 * t ^ 2 * ∑ j, ∫ ω, n j ω ^ 2 ∂P)
        / ((M - 2 * t : ℕ) : ℝ) ^ 2 := by
  set m : ℝ := ((M - 2 * t : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast (by omega : 0 < M - 2 * t)
  have hS : Integrable (fun ω => (∑ j, n j ω) ^ 2) P :=
    (memLp_finsetSum _ fun j _ => hn j).integrable_sq
  have hQ : Integrable (fun ω => ∑ j, n j ω ^ 2) P :=
    integrable_finsetSum _ fun j _ => (hn j).integrable_sq
  have hg : Integrable
      (fun ω => (2 * (∑ j, n j ω) ^ 2 + 32 * t ^ 2 * ∑ j, n j ω ^ 2) / m ^ 2) P :=
    ((hS.const_mul 2).add (hQ.const_mul _)).div_const _
  have hpt : ∀ ω, (if (Finset.univ.filter fun j => x j ω ≠ c + n j ω).card ≤ t
        then (trimmedMeanEst t (List.ofFn fun j => x j ω) - c) ^ 2 else 0)
      ≤ (2 * (∑ j, n j ω) ^ 2 + 32 * t ^ 2 * ∑ j, n j ω ^ 2) / m ^ 2 := by
    intro ω
    split_ifs with hout
    · set N := Real.sqrt (∑ j, n j ω ^ 2) with hN_def
      have hN : ∀ j, |n j ω| ≤ N := fun j =>
        Real.abs_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg (n k ω)) (Finset.mem_univ j))
      have hN2 : N ^ 2 = ∑ j, n j ω ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
      have hdev := abs_trimmed_sub_sum_le ht (x := fun j => x j ω) (n := fun j => n j ω) hN hout
      set T := trimmedMeanEst t (List.ofFn fun j => x j ω)
      set S := ∑ j, n j ω
      have hd2 : (m * (T - c) - S) ^ 2 ≤ (4 * t * N) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hdev 2
      have h1 : (m * (T - c)) ^ 2 ≤ 2 * S ^ 2 + 2 * (m * (T - c) - S) ^ 2 := by
        nlinarith [sq_nonneg (m * (T - c) - 2 * S)]
      rw [le_div_iff₀ (pow_pos hm0 2)]
      nlinarith
    · exact div_nonneg (add_nonneg (by positivity)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _))) (sq_nonneg _)
  calc ∫ ω, (if (Finset.univ.filter fun j => x j ω ≠ c + n j ω).card ≤ t
        then (trimmedMeanEst t (List.ofFn fun j => x j ω) - c) ^ 2 else 0) ∂P
      ≤ ∫ ω, (2 * (∑ j, n j ω) ^ 2 + 32 * t ^ 2 * ∑ j, n j ω ^ 2) / m ^ 2 ∂P := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) hg
          (Filter.Eventually.of_forall hpt)
        dsimp only
        split_ifs <;> positivity
    _ = (2 * ∫ ω, (∑ j, n j ω) ^ 2 ∂P + 32 * t ^ 2 * ∑ j, ∫ ω, n j ω ^ 2 ∂P) / m ^ 2 := by
        rw [integral_div, integral_add (hS.const_mul _) (hQ.const_mul _), integral_const_mul,
          integral_const_mul, integral_finsetSum _ fun j _ => (hn j).integrable_sq]

/-- **Variance reduction of the trimmed mean, uncorrelated noise.** If the noise values are
pairwise uncorrelated (`E[n j n k] = 0` for `j ≠ k`) with second moments at most `σ2`, the trimmed
mean's mean squared error on the windows with at most `t` gross outliers is at most
`(2 + 32 t²) M σ2 / (M - 2 t)²`, of order `σ2 / (M - 2 t)` for a fixed `t`. -/
theorem trimmedMean_mse_le_of_uncorrelated {M t : ℕ} (ht : 2 * t < M) {x n : Fin M → Ω → ℝ}
    (c : ℝ) (hn : ∀ j, MemLp (n j) 2 P) (hunc : ∀ j k, j ≠ k → ∫ ω, n j ω * n k ω ∂P = 0)
    {σ2 : ℝ} (hσ : ∀ j, ∫ ω, n j ω ^ 2 ∂P ≤ σ2) :
    ∫ ω, (if (Finset.univ.filter fun j => x j ω ≠ c + n j ω).card ≤ t
        then (trimmedMeanEst t (List.ofFn fun j => x j ω) - c) ^ 2 else 0) ∂P
      ≤ (2 + 32 * t ^ 2) * M * σ2 / ((M - 2 * t : ℕ) : ℝ) ^ 2 := by
  refine (trimmedMean_mse_le ht c hn).trans ?_
  have hsq : ∫ ω, (∑ j, n j ω) ^ 2 ∂P = ∑ j, ∫ ω, n j ω ^ 2 ∂P := by
    have hfun : (fun ω => (∑ j, n j ω) ^ 2) = fun ω => ∑ j, ∑ k, n j ω * n k ω := by
      funext ω; rw [sq, Finset.sum_mul_sum]
    have hint : ∀ j k, Integrable (fun ω => n j ω * n k ω) P := fun j k =>
      (hn j).integrable_mul (hn k)
    rw [hfun, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint j k,
      Finset.sum_eq_single j (fun k _ hkj => hunc j k (Ne.symm hkj))
        (fun h => absurd (Finset.mem_univ j) h)]
    congr 1
    funext ω
    ring
  have hsum : ∑ j, ∫ ω, n j ω ^ 2 ∂P ≤ M * σ2 := by
    calc ∑ j, ∫ ω, n j ω ^ 2 ∂P ≤ ∑ _j : Fin M, σ2 := Finset.sum_le_sum fun j _ => hσ j
      _ = M * σ2 := by simp
  rw [hsq]
  have hm0 : (0 : ℝ) < ((M - 2 * t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 2 * t)
  gcongr
  nlinarith [sq_nonneg (t : ℝ)]

end MeanSquare

/-! ## Breakdown probability of the median -/

/-- **Breakdown probability of the median** (`measure_median_outlier_fail_le`). Let the window hold
`M` residuals `x j`, and let `out j` be the event that residual `j` is a gross outlier; outside
`out j` the residual lies within `δ` of `c`. Let any `q = M - M / 2` of the outlier events occur
together with probability at most `p ^ q`; the outlier events need not be independent
(`measure_median_outlier_fail_le_of_indep` covers independent outliers of rate at most `p`). Then
the median misses `c` by more than `δ` with probability at most `C(M, q) p ^ q`. -/
theorem measure_median_outlier_fail_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M : ℕ}
    (x : Fin M → Ω → ℝ) (out : Fin M → Set Ω) {c δ p : ℝ}
    (hin : ∀ j ω, ω ∉ out j → |x j ω - c| ≤ δ)
    (hrate : ∀ T : Finset (Fin M), T.card = M - M / 2 →
      P (⋂ j ∈ T, out j) ≤ ENNReal.ofReal (p ^ (M - M / 2))) :
    P {ω | δ < |medianResidualEst (List.ofFn fun j => x j ω) - c|}
      ≤ ENNReal.ofReal (M.choose (M - M / 2) * p ^ (M - M / 2)) := by
  classical
  have hsub : {ω | δ < |medianResidualEst (List.ofFn fun j => x j ω) - c|}
      ⊆ ⋃ T ∈ Finset.powersetCard (M - M / 2) (Finset.univ : Finset (Fin M)), ⋂ j ∈ T, out j := by
    intro ω hω
    have hω' : δ < |medianResidualEst (List.ofFn fun j => x j ω) - c| := hω
    have hcard : M - M / 2 ≤ (Finset.univ.filter fun j => ω ∈ out j).card := by
      by_contra hlt
      have hlt' := not_le.1 hlt
      have h2 : 2 * (Finset.univ.filter fun j => ω ∈ out j).card < M := by omega
      have := medianResidualEst_ofFn_error_le (x := fun j => x j ω)
        (Finset.univ.filter fun j => ω ∈ out j)
        (fun j hj => hin j ω (by simpa using hj)) h2
      exact absurd this (not_le.2 hω')
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
    simp only [Set.mem_iUnion, Set.mem_iInter]
    refine ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTcard⟩, fun j hj => ?_⟩
    simpa using hTS hj
  calc P {ω | δ < |medianResidualEst (List.ofFn fun j => x j ω) - c|}
      ≤ P (⋃ T ∈ Finset.powersetCard (M - M / 2) (Finset.univ : Finset (Fin M)),
          ⋂ j ∈ T, out j) := measure_mono hsub
    _ ≤ ∑ T ∈ Finset.powersetCard (M - M / 2) (Finset.univ : Finset (Fin M)),
          P (⋂ j ∈ T, out j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ Finset.powersetCard (M - M / 2) (Finset.univ : Finset (Fin M)),
          ENNReal.ofReal (p ^ (M - M / 2)) :=
        Finset.sum_le_sum fun T hT => hrate T (Finset.mem_powersetCard.1 hT).2
    _ = ENNReal.ofReal (M.choose (M - M / 2) * p ^ (M - M / 2)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-- **Breakdown probability of the median, independent outliers.** If the outlier events are
independent with probabilities at most `p`, the median misses `c` by more than `δ` with
probability at most `C(M, q) p ^ q`, `q = M - M / 2`. -/
theorem measure_median_outlier_fail_le_of_indep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (x : Fin M → Ω → ℝ) (out : Fin M → Set Ω) {c δ p : ℝ} (hp : 0 ≤ p)
    (hin : ∀ j ω, ω ∉ out j → |x j ω - c| ≤ δ) (hind : iIndepSet out P)
    (hpj : ∀ j, P (out j) ≤ ENNReal.ofReal p) :
    P {ω | δ < |medianResidualEst (List.ofFn fun j => x j ω) - c|}
      ≤ ENNReal.ofReal (M.choose (M - M / 2) * p ^ (M - M / 2)) := by
  refine measure_median_outlier_fail_le P x out hin fun T hT => ?_
  rw [hind.meas_biInter T, ← hT, ENNReal.ofReal_pow hp]
  exact Finset.prod_le_pow_card _ _ _ fun j _ => hpj j

/-- The binomial bound in closed form: `C(M, q) p ^ q ≤ (2 √p) ^ M` for `q = M - M / 2` and
`0 ≤ p ≤ 1`. -/
theorem choose_mul_pow_le {M : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (M.choose (M - M / 2) : ℝ) * p ^ (M - M / 2) ≤ (2 * Real.sqrt p) ^ M := by
  have h1 : (M.choose (M - M / 2) : ℝ) ≤ 2 ^ M := by exact_mod_cast Nat.choose_le_two_pow M _
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hs1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.2 hp1
  have h2 : p ^ (M - M / 2) ≤ Real.sqrt p ^ M := by
    conv_lhs => rw [← Real.sq_sqrt hp, ← pow_mul]
    exact pow_le_pow_of_le_one hs0 hs1 (by omega)
  rw [mul_pow]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- For a window of `25` residuals and gross outliers at rate `1/50`, the binomial bound is below
`10⁻¹⁰`. -/
theorem choose_mul_pow_window25_lt :
    ((25 : ℕ).choose (25 - 25 / 2) : ℝ) * (1 / 50 : ℝ) ^ (25 - 25 / 2) < 1 / 10 ^ 10 := by
  have h1 : ((25 : ℕ).choose (25 - 25 / 2) : ℝ) ≤ 2 ^ 25 := by
    exact_mod_cast Nat.choose_le_two_pow 25 _
  calc ((25 : ℕ).choose (25 - 25 / 2) : ℝ) * (1 / 50 : ℝ) ^ (25 - 25 / 2)
      ≤ (2 : ℝ) ^ 25 * (1 / 50 : ℝ) ^ (25 - 25 / 2) := by gcongr
    _ < 1 / 10 ^ 10 := by norm_num

/-- **A 25-residual median window with independent outliers at rate at most `1/50` fails with
probability below `10⁻¹⁰`.** -/
theorem measure_median_outlier_fail_window25 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : Fin 25 → Ω → ℝ) (out : Fin 25 → Set Ω) {c δ : ℝ}
    (hin : ∀ j ω, ω ∉ out j → |x j ω - c| ≤ δ) (hind : iIndepSet out P)
    (hpj : ∀ j, P (out j) ≤ ENNReal.ofReal (1 / 50)) :
    P {ω | δ < |medianResidualEst (List.ofFn fun j => x j ω) - c|}
      ≤ ENNReal.ofReal (1 / 10 ^ 10) :=
  (measure_median_outlier_fail_le_of_indep P x out (by norm_num) hin hind hpj).trans
    (ENNReal.ofReal_le_ofReal choose_mul_pow_window25_lt.le)

end Unisono.Solutions.Optimal.V2
