/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedPlayoutBound
public import Unisono.Solutions.Adaptive.Algorithm

/-!
# Exact Sliding-Window Forgetting ERM Regret & Regime-Switch Adaptation on `UnifiedWorld`

Establishes exact `1.000×`-holding-cost ERM optimality, ratchet-invariance, and finite-memory
regime-switch forgetting for `UnifiedAlgorithm`'s `chooseWindowExcess` and `roundHist`:

1. **Exact pooling of sliding-window histograms (`Section 1`):**
   `sumSpeakerStats latGrid` preserves `counts.length = latGrid + 1`, adds `total`, `unrecovered`,
   and `recoveredAboveN latGrid j` additively across the active `ermWindow` rounds.
2. **Parametric quadratic `unifiedLatencyGrid`, coupled minimization & ratchet-invariance
   (`Section 2`):**
   - `exists_unifiedLatencyGrid_cover`: every `x ∈ [0, maxLat]` is covered from above by a
     `unifiedLatencyGrid latGrid maxLat` point within BOTH the exact global step
     `unifiedStepBound latGrid maxLat = 2 * maxLat / latGrid` AND the sharp local step
     `2 * √(maxLat * x) / latGrid + maxLat / latGrid²`.
   - `chooseWindowExcess_eq_coupledIdx` and `chooseWindowExcess_unrecovered_invariant`.
3. **Exact `1.000×` ERM generalization bound & regime-switch forgetting (`Section 3`):**
   - `chooseWindowExcess_regret_le`: explicit symbolic regret in `(c, maxLat, latGrid)` (exact
     `1.000×` holding cost, zero hardcoded grid sizes or breakpoints).
   - `pushBounded_forgets_after_window`: after `ermWindow` rounds following any regime switch,
     **zero** stale pre-switch rounds remain in `roundHist`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive Unisono.Solutions.Optimal.V2
open scoped NNReal

variable {R : ℕ}

/-! ## Section 1: Exact pooling of sliding-window `SpeakerStats` -/

section PooledStats

/-- Count of recovered blocks in `s` strictly above grid index `j` for a parametric grid of
`latGrid` intervals (`latGrid + 1` buckets). -/
def _root_.Unisono.Solutions.Adaptive.SpeakerStats.recoveredAboveN (latGrid : ℕ+)
    (s : SpeakerStats) (j : Fin ((latGrid : ℕ) + 1)) : ℕ :=
  ∑ i : Fin ((latGrid : ℕ) + 1), if j < i then s.counts.getD i.val 0 else 0

/-- Empirical miss count `unrecovered + recoveredAboveN` at parametric grid index `j`. -/
def _root_.Unisono.Solutions.Adaptive.SpeakerStats.lateCountN (latGrid : ℕ+) (s : SpeakerStats)
    (j : Fin ((latGrid : ℕ) + 1)) : ℕ :=
  s.unrecovered + s.recoveredAboveN latGrid j

/-- Non-censoring empirical miss rate at parametric grid index `j`. -/
def _root_.Unisono.Solutions.Adaptive.SpeakerStats.empMissRateN {K : Type} [Field K] (latGrid : ℕ+)
    (s : SpeakerStats) (j : Fin ((latGrid : ℕ) + 1)) : K :=
  if s.total = 0 then 0 else (s.lateCountN latGrid j : K) / (s.total : K)

private theorem suffixStrictSums_auxN (l : List ℕ) :
    let res := l.foldr (fun c (acc : ℕ × List ℕ) => (acc.1 + c, acc.1 :: acc.2)) (0, [])
    res.1 = l.sum ∧ res.2.length = l.length
      ∧ ∀ k : ℕ, k < l.length → res.2.getD k 0 = (l.drop (k + 1)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rcases ih with ⟨hsum, hlen, hget⟩
    simp only [List.foldr_cons, List.sum_cons, List.length_cons]
    refine ⟨by omega, by omega, fun k hk => ?_⟩
    cases k with
    | zero => simpa [List.getD_cons_zero] using hsum
    | succ k' =>
      simpa [List.getD_cons_succ, List.drop_succ_cons] using hget k' (by omega)

theorem suffixStrictSums_getD_eqN (latGrid : ℕ+) (s : SpeakerStats)
    (hlen : s.counts.length = (latGrid : ℕ) + 1) (j : Fin ((latGrid : ℕ) + 1)) :
    (suffixStrictSums s.counts).getD j.val 0 = s.recoveredAboveN latGrid j := by
  have h1 : (suffixStrictSums s.counts).getD j.val 0 = (s.counts.drop (j.val + 1)).sum :=
    (suffixStrictSums_auxN s.counts).2.2 j.val (by omega)
  rw [h1]
  unfold SpeakerStats.recoveredAboveN
  have hsum_list : ∀ (n : ℕ) (l : List ℕ), l.length = n → ∀ m : ℕ,
      (l.drop (m + 1)).sum = ∑ k : Fin n, if m < k.val then l.getD k.val 0 else 0 := by
    intro n l
    induction l generalizing n with
    | nil => intro hn m; subst hn; simp
    | cons a tl ih =>
      intro hn m
      cases n with
      | zero => simp at hn
      | succ n' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
        rw [Fin.sum_univ_succ]
        cases m with
        | zero =>
          simp only [List.drop_succ_cons, List.drop_zero, Fin.val_zero, lt_self_iff_false,
            ↓reduceIte, zero_add, Fin.val_succ, Nat.zero_lt_succ, List.getD_cons_succ]
          have htl : tl.sum = ∑ k : Fin n', tl.getD k.val 0 := by
            clear ih
            induction tl generalizing n' with
            | nil => subst hn; simp
            | cons b bs ihb =>
              cases n' with
              | zero => simp at hn
              | succ n'' =>
                simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
                rw [List.sum_cons, Fin.sum_univ_succ]
                simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
                rw [ihb n'' hn]
          exact htl
        | succ m' =>
          simp only [List.drop_succ_cons, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, zero_add,
            Fin.val_succ, Nat.add_lt_add_iff_right, List.getD_cons_succ]
          exact ih n' hn m'
  rw [hsum_list ((latGrid : ℕ) + 1) s.counts hlen j.val]
  refine Finset.sum_congr rfl fun k _ => ?_
  rfl

theorem speakerStats_addN_counts_length (latGrid : ℕ+) (a b : SpeakerStats) :
    (SpeakerStats.addN latGrid a b).counts.length = (latGrid : ℕ) + 1 := by
  simp [SpeakerStats.addN]

theorem speakerStats_addN_counts_getD (latGrid : ℕ+) (a b : SpeakerStats) {i : ℕ}
    (hi : i < (latGrid : ℕ) + 1) :
    (SpeakerStats.addN latGrid a b).counts.getD i 0 = a.counts.getD i 0 + b.counts.getD i 0 := by
  unfold SpeakerStats.addN
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

theorem speakerStats_addN_recoveredAboveN (latGrid : ℕ+) (a b : SpeakerStats)
    (j : Fin ((latGrid : ℕ) + 1)) :
    (SpeakerStats.addN latGrid a b).recoveredAboveN latGrid j
      = a.recoveredAboveN latGrid j + b.recoveredAboveN latGrid j := by
  unfold SpeakerStats.recoveredAboveN
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt : i.val < (latGrid : ℕ) + 1 := i.isLt
  split_ifs
  · exact speakerStats_addN_counts_getD latGrid a b hlt
  · rfl

private theorem sumSpeakerStats_foldl_spec (latGrid : ℕ+) (init : SpeakerStats)
    (hlen0 : init.counts.length = (latGrid : ℕ) + 1) (xs : List SpeakerStats) :
    let res := xs.foldl (SpeakerStats.addN latGrid) init
    res.counts.length = (latGrid : ℕ) + 1
      ∧ res.total = init.total + (xs.map SpeakerStats.total).sum
      ∧ res.unrecovered = init.unrecovered + (xs.map SpeakerStats.unrecovered).sum
      ∧ ∀ j, res.recoveredAboveN latGrid j
          = init.recoveredAboveN latGrid j + (xs.map fun s => s.recoveredAboveN latGrid j).sum := by
  induction xs generalizing init with
  | nil => simp [hlen0]
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      obtain ⟨h1, h2, h3, h4⟩ :=
        ih (SpeakerStats.addN latGrid init x) (speakerStats_addN_counts_length latGrid init x)
      refine ⟨h1, ?_, ?_, fun j => ?_⟩
      · rw [h2]; dsimp only [SpeakerStats.addN]; omega
      · rw [h3]; dsimp only [SpeakerStats.addN]; omega
      · rw [h4 j, speakerStats_addN_recoveredAboveN latGrid init x j]; omega

/-- `sumSpeakerStats latGrid` preserves `counts.length = latGrid + 1` and sums `total`,
`unrecovered`, and `recoveredAboveN latGrid j` exactly across all rounds in the sliding window. -/
theorem sumSpeakerStats_spec (latGrid : ℕ+) (xs : List SpeakerStats) :
    (sumSpeakerStats latGrid xs).counts.length = (latGrid : ℕ) + 1
      ∧ (sumSpeakerStats latGrid xs).total = (xs.map SpeakerStats.total).sum
      ∧ (sumSpeakerStats latGrid xs).unrecovered = (xs.map SpeakerStats.unrecovered).sum
      ∧ ∀ j, (sumSpeakerStats latGrid xs).recoveredAboveN latGrid j
          = (xs.map fun s => s.recoveredAboveN latGrid j).sum := by
  have h0 : (SpeakerStats.emptyN latGrid).counts.length = (latGrid : ℕ) + 1 := by
    simp [SpeakerStats.emptyN]
  have hrec0 : ∀ j, (SpeakerStats.emptyN latGrid).recoveredAboveN latGrid j = 0 := fun j => by
    unfold SpeakerStats.recoveredAboveN SpeakerStats.emptyN
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    · rfl
  obtain ⟨h1, h2, h3, h4⟩ := sumSpeakerStats_foldl_spec latGrid (SpeakerStats.emptyN latGrid) h0 xs
  refine ⟨h1, ?_, ?_, fun j => ?_⟩
  · simpa [sumSpeakerStats, SpeakerStats.emptyN] using h2
  · simpa [sumSpeakerStats, SpeakerStats.emptyN] using h3
  · simpa [sumSpeakerStats, hrec0 j] using h4 j

end PooledStats

/-! ## Section 2: Parametric quadratic `unifiedLatencyGrid`, coupled minimization, and
ratchet-invariance -/

section UnifiedGrid

theorem unifiedLatencyGrid_zero {K : Type} [Field K] (latGrid : ℕ+) (maxLat : K) :
    unifiedLatencyGrid latGrid maxLat 0 = 0 := by
  simp [unifiedLatencyGrid]

theorem unifiedLatencyGrid_last {K : Type} [Field K] [CharZero K] (latGrid : ℕ+) (maxLat : K) :
    unifiedLatencyGrid latGrid maxLat (Fin.last (latGrid : ℕ)) = maxLat := by
  unfold unifiedLatencyGrid
  have hne : ((latGrid : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr latGrid.pos.ne'
  simp [hne]

theorem unifiedLatencyGrid_mono {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (latGrid : ℕ+) {maxLat : K} (h : 0 ≤ maxLat) :
    Monotone (unifiedLatencyGrid latGrid maxLat) := by
  intro a b hab
  unfold unifiedLatencyGrid
  have hNpos : (0 : K) < ((latGrid : ℕ) : K) := Nat.cast_pos.mpr latGrid.pos
  have ha0 : (0 : K) ≤ (a.val : K) / ((latGrid : ℕ) : K) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hle : (a.val : K) / ((latGrid : ℕ) : K) ≤ (b.val : K) / ((latGrid : ℕ) : K) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hNpos.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 hle 2) h

theorem unifiedLatencyGrid_nonneg {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (latGrid : ℕ+) {maxLat : K} (h : 0 ≤ maxLat) (j : Fin ((latGrid : ℕ) + 1)) :
    0 ≤ unifiedLatencyGrid latGrid maxLat j := by
  simpa only [unifiedLatencyGrid_zero] using unifiedLatencyGrid_mono latGrid h (Fin.zero_le j)

theorem unifiedLatencyGrid_le_maxLat {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (latGrid : ℕ+) {maxLat : K} (h : 0 ≤ maxLat) (j : Fin ((latGrid : ℕ) + 1)) :
    unifiedLatencyGrid latGrid maxLat j ≤ maxLat := by
  simpa only [unifiedLatencyGrid_last] using unifiedLatencyGrid_mono latGrid h (Fin.le_last j)

/-- **Exact quadratic covering theorem (`exists_unifiedLatencyGrid_cover`):** for EVERY
`latGrid : ℕ+`, `0 ≤ maxLat`, and `x ∈ [0, maxLat]`, there exists a grid point `j` with
`x ≤ G j` satisfying BOTH:
1. the global step bound `G j - x ≤ unifiedStepBound latGrid maxLat = 2 * maxLat / latGrid`, AND
2. the sharp local quadratic step bound
   `G j - x ≤ 2 * √(maxLat * x) / latGrid + maxLat / latGrid²`. -/
theorem exists_unifiedLatencyGrid_cover (latGrid : ℕ+) {maxLat x : ℝ} (hmax : 0 ≤ maxLat)
    (hx0 : 0 ≤ x) (hx1 : x ≤ maxLat) :
    ∃ j : Fin ((latGrid : ℕ) + 1),
      x ≤ unifiedLatencyGrid latGrid maxLat j
        ∧ unifiedLatencyGrid latGrid maxLat j - x ≤ unifiedStepBound latGrid maxLat
        ∧ unifiedLatencyGrid latGrid maxLat j - x
            ≤ 2 * Real.sqrt (maxLat * x) / ((latGrid : ℕ) : ℝ)
              + maxLat / (((latGrid : ℕ) : ℝ) ^ 2) := by
  set N : ℕ := (latGrid : ℕ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr latGrid.pos
  rcases eq_or_lt_of_le hmax with rfl | hmax_pos
  · refine ⟨0, by simp [unifiedLatencyGrid]; linarith, ?_, ?_⟩
    · simp [unifiedLatencyGrid, unifiedStepBound]; linarith
    · simp [unifiedLatencyGrid]; linarith
  · set r : ℝ := Real.sqrt (x / maxLat)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr1 : r ≤ 1 := by
      have hdiv : x / maxLat ≤ 1 := (div_le_one hmax_pos).mpr hx1
      calc r ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdiv
        _ = 1 := Real.sqrt_one
    set k : ℕ := ⌈(N : ℝ) * r⌉₊
    have hk_le : k ≤ N := Nat.ceil_le.mpr (by nlinarith)
    refine ⟨⟨k, by omega⟩, ?_, ?_, ?_⟩
    · unfold unifiedLatencyGrid
      have hceil : (N : ℝ) * r ≤ (k : ℝ) := Nat.le_ceil _
      have hr_le : r ≤ (k : ℝ) / (N : ℝ) := (le_div_iff₀ hNpos).mpr (by linarith)
      have hsq : x / maxLat ≤ ((k : ℝ) / (N : ℝ)) ^ 2 := by
        calc x / maxLat = r ^ 2 := (Real.sq_sqrt (div_nonneg hx0 hmax_pos.le)).symm
          _ ≤ ((k : ℝ) / (N : ℝ)) ^ 2 := pow_le_pow_left₀ hr0 hr_le 2
      have hmul := mul_le_mul_of_nonneg_left hsq hmax_pos.le
      rwa [mul_div_cancel₀ _ hmax_pos.ne'] at hmul
    · unfold unifiedLatencyGrid unifiedStepBound
      by_cases hk0 : k = 0
      · have hr_zero : r = 0 := by
          have hceil0 : (N : ℝ) * r ≤ (k : ℝ) := Nat.le_ceil _
          rw [hk0, Nat.cast_zero] at hceil0
          nlinarith
        have hx_zero : x = 0 := by
          have hsq0 : x / maxLat = 0 := by
            rw [← Real.sq_sqrt (div_nonneg hx0 hmax_pos.le)]
            change r ^ 2 = 0
            rw [hr_zero]; norm_num
          exact (div_eq_zero_iff.mp hsq0).resolve_right hmax_pos.ne'
        simp only [hk0, Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, hx_zero, sub_self]
        positivity
      · have hlt : ((k - 1 : ℕ) : ℝ) < (N : ℝ) * r := Nat.lt_ceil.mp (by omega)
        have hkm1_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
        have hlt_r : ((k - 1 : ℕ) : ℝ) / (N : ℝ) ≤ r := ((div_le_iff₀ hNpos).mpr (by linarith))
        have hprev_le : maxLat * (((k - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 ≤ x := by
          have hsq : (((k - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 ≤ x / maxLat := by
            calc (((k - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hkm1_nn hlt_r 2
              _ = x / maxLat := Real.sq_sqrt (div_nonneg hx0 hmax_pos.le)
          have hmul := mul_le_mul_of_nonneg_left hsq hmax_pos.le
          rwa [mul_div_cancel₀ _ hmax_pos.ne'] at hmul
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0), Nat.cast_one]
        have hdiff_eq : maxLat * ((k : ℝ) / (N : ℝ)) ^ 2
            - maxLat * (((k - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2
            = maxLat * (2 * (k : ℝ) - 1) / ((N : ℝ) ^ 2) := by
          rw [hcast]; field_simp [hNpos.ne']; ring
        have hkR : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk_le
        have hstep_le : maxLat * (2 * (k : ℝ) - 1) / ((N : ℝ) ^ 2) ≤ 2 * maxLat / (N : ℝ) := by
          rw [div_le_div_iff₀ (pow_pos hNpos 2) hNpos]
          have hMN : 0 < maxLat * (N : ℝ) := mul_pos hmax_pos hNpos
          nlinarith
        linarith
    · unfold unifiedLatencyGrid
      by_cases hk0 : k = 0
      · have hr_zero : r = 0 := by
          have hceil0 : (N : ℝ) * r ≤ (k : ℝ) := Nat.le_ceil _
          rw [hk0, Nat.cast_zero] at hceil0
          nlinarith
        have hx_zero : x = 0 := by
          have hsq0 : x / maxLat = 0 := by
            rw [← Real.sq_sqrt (div_nonneg hx0 hmax_pos.le)]
            change r ^ 2 = 0
            rw [hr_zero]; norm_num
          exact (div_eq_zero_iff.mp hsq0).resolve_right hmax_pos.ne'
        simp only [hk0, Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, hx_zero, sub_self]
        positivity
      · have hlt : ((k - 1 : ℕ) : ℝ) < (N : ℝ) * r := Nat.lt_ceil.mp (by omega)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0), Nat.cast_one]
        have hk_lt : (k : ℝ) ≤ (N : ℝ) * r + 1 := by linarith
        have hk_div : (k : ℝ) / (N : ℝ) ≤ r + 1 / (N : ℝ) := by
          rw [div_le_iff₀ hNpos]; field_simp [hNpos.ne']; linarith
        have hsq_le : ((k : ℝ) / (N : ℝ)) ^ 2 ≤ (r + 1 / (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hk_div 2
        have hmul := mul_le_mul_of_nonneg_left hsq_le hmax_pos.le
        have hsqrt_id : maxLat * r = Real.sqrt (maxLat * x) := by
          dsimp only [r]
          rw [Real.sqrt_div hx0, Real.sqrt_mul hmax_pos.le]
          have hsqM : Real.sqrt maxLat * Real.sqrt maxLat = maxLat :=
            Real.mul_self_sqrt hmax_pos.le
          have hsne : Real.sqrt maxLat ≠ 0 := (Real.sqrt_pos.mpr hmax_pos).ne'
          field_simp [hsne]
          rw [Real.sq_sqrt hmax_pos.le]; ring
        have hr2 : maxLat * r ^ 2 = x := by
          rw [Real.sq_sqrt (div_nonneg hx0 hmax_pos.le), mul_div_cancel₀ _ hmax_pos.ne']
        have hexp : maxLat * (r + 1 / (N : ℝ)) ^ 2
            = x + 2 * Real.sqrt (maxLat * x) / (N : ℝ) + maxLat / ((N : ℝ) ^ 2) := by
          have : maxLat * (r + 1 / (N : ℝ)) ^ 2
              = maxLat * r ^ 2 + 2 * (maxLat * r) / (N : ℝ) + maxLat / ((N : ℝ) ^ 2) := by ring
          rw [this, hr2, hsqrt_id]
        linarith

theorem unifiedStepBound_nonneg (latGrid : ℕ+) {maxLat : ℝ} (hmax : 0 ≤ maxLat) :
    0 ≤ unifiedStepBound latGrid maxLat := by
  unfold unifiedStepBound; positivity

end UnifiedGrid

section CoupledMinimizer

/-- Exact per-speaker centre-decoupled excess level cost (matching `excessLevelCostFromTab`
without the suffix-sum table, using parametric `unifiedLatencyGrid latGrid p.maxLat`). -/
def excessLevelCost {K : Type} [Field K] [LinearOrder K] (latGrid : ℕ+) (p : ProtocolParams K)
    (tgtLat : K) (stats : Fin R → SpeakerStats) (r : Fin R)
    (m j : Fin ((latGrid : ℕ) + 1)) : K :=
  let G := unifiedLatencyGrid latGrid p.maxLat
  p.weights.sync * (G j - G m) ^ 2
    + (unifiedExcessLinearWeight p tgtLat * G j + p.weights.tracking * (G j) ^ 2)
    + (p.weights.missed + p.weights.discontinuities) * (stats r).empMissRateN latGrid j

theorem chooseWindowExcess_eq_coupledIdx {K : Type} [Field K] [LinearOrder K] (latGrid : ℕ+)
    (p : ProtocolParams K) (tgtLat : K) (stats : Fin R → SpeakerStats)
    (hlen : ∀ r, (stats r).counts.length = (latGrid : ℕ) + 1) :
    chooseWindowExcess latGrid p tgtLat stats
      = fun r => unifiedLatencyGrid latGrid p.maxLat
          (coupledIdx (excessLevelCost latGrid p tgtLat stats) r) := by
  unfold chooseWindowExcess
  dsimp only
  have htab : excessLevelCostFromTab latGrid p tgtLat stats
        (fun r => suffixStrictSums (stats r).counts)
      = excessLevelCost latGrid p tgtLat stats := by
    funext r m j
    simp only [excessLevelCostFromTab, excessLevelCost, SpeakerStats.empMissRateN,
      SpeakerStats.lateCountN, suffixStrictSums_getD_eqN latGrid (stats r) (hlen r) j]
  rw [htab]
  split_ifs with hs
  · funext r
    have hconst : ∀ m, excessLevelCost latGrid p tgtLat stats r m
        = excessLevelCost latGrid p tgtLat stats r 0 :=
      fun m => by funext j; simp only [excessLevelCost, hs, zero_mul]
    unfold coupledIdx bestLevelIdx
    rw [hconst]
  · rfl

/-- **Ratchet-invariance of `chooseWindowExcess`:** zeroing `unrecovered` counts leaves the chosen
excess levels identically unchanged (unrecovered outages never ratchet `excess` to `maxLat`). -/
theorem chooseWindowExcess_unrecovered_invariant {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (latGrid : ℕ+) (p : ProtocolParams K) (tgtLat : K)
    (stats : Fin R → SpeakerStats) (hlen : ∀ r, (stats r).counts.length = (latGrid : ℕ) + 1) :
    chooseWindowExcess latGrid p tgtLat stats
      = chooseWindowExcess latGrid p tgtLat (fun r => { stats r with unrecovered := 0 }) := by
  rw [chooseWindowExcess_eq_coupledIdx latGrid p tgtLat stats hlen,
    chooseWindowExcess_eq_coupledIdx latGrid p tgtLat
      (fun r => { stats r with unrecovered := 0 }) hlen]
  have hdecomp : ∀ (s : SpeakerStats) (j : Fin ((latGrid : ℕ) + 1)),
      s.empMissRateN (K := K) latGrid j
        = (if s.total = 0 then 0 else (s.unrecovered : K) / (s.total : K))
          + (if s.total = 0 then 0 else (s.recoveredAboveN latGrid j : K) / (s.total : K)) := by
    intro s j
    unfold SpeakerStats.empMissRateN SpeakerStats.lateCountN
    split_ifs
    · simp
    · push_cast; rw [add_div]
  let shift : Fin R → K := fun r =>
    (p.weights.missed + p.weights.discontinuities)
      * (if (stats r).total = 0 then 0 else ((stats r).unrecovered : K) / ((stats r).total : K))
  have hcost : excessLevelCost latGrid p tgtLat stats
      = fun r m j => excessLevelCost latGrid p tgtLat
          (fun r => { stats r with unrecovered := 0 }) r m j + shift r := by
    funext r m j
    have h0 : ({ stats r with unrecovered := 0 } : SpeakerStats).empMissRateN (K := K) latGrid j =
        if (stats r).total = 0 then 0
        else ((stats r).recoveredAboveN latGrid j : K) / ((stats r).total : K) := by
      unfold SpeakerStats.empMissRateN SpeakerStats.lateCountN
      simp only [Nat.zero_add]; rfl
    simp only [excessLevelCost, hdecomp (stats r) j, h0, shift]
    ring
  rw [hcost, coupledIdx_add_const _ shift]

/-- Exact variance identity linking `excSyncVar R L` to squared deviation from any centre `m`:
`(1 / R) * ∑ r, (L r - m)² = excSyncVar R L + (mean L - m)²`. -/
theorem mean_sq_sub_eq_excSyncVar_add (hR : 0 < R) (L : Fin R → ℝ) (m : ℝ) :
    (R : ℝ)⁻¹ * ∑ r : Fin R, (L r - m) ^ 2
      = excSyncVar R L + ((R : ℝ)⁻¹ * ∑ r : Fin R, L r - m) ^ 2 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  -- Express `excSyncVar R L` via `∑ r, L r ^ 2` and `(∑ r, L r) ^ 2`.
  have hvar : excSyncVar R L
      = (R : ℝ)⁻¹ * ∑ r : Fin R, (L r) ^ 2 - ((R : ℝ)⁻¹ * ∑ r : Fin R, L r) ^ 2 := by
    unfold excSyncVar
    set Slt := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)
    set Sgt := Finset.univ.filter (fun p : Fin R × Fin R => p.2 < p.1)
    have hswap : ∑ p ∈ Sgt, (L p.1 - L p.2) ^ 2 = ∑ p ∈ Slt, (L p.1 - L p.2) ^ 2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      · intro p _; ring
    have hfull : ∑ p : Fin R × Fin R, (L p.1 - L p.2) ^ 2 = 2 * ∑ p ∈ Slt, (L p.1 - L p.2) ^ 2 := by
      have hpart : ∀ p : Fin R × Fin R, (L p.1 - L p.2) ^ 2
          = (if p.1 < p.2 then (L p.1 - L p.2) ^ 2 else 0)
            + (if p.2 < p.1 then (L p.1 - L p.2) ^ 2 else 0) := fun p => by
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · simp [h, not_lt.mpr h.le]
        · simp [h]
        · simp [h, not_lt.mpr h.le]
      calc ∑ p : Fin R × Fin R, (L p.1 - L p.2) ^ 2
          = ∑ p : Fin R × Fin R, ((if p.1 < p.2 then (L p.1 - L p.2) ^ 2 else 0)
              + (if p.2 < p.1 then (L p.1 - L p.2) ^ 2 else 0)) :=
              Finset.sum_congr rfl fun p _ => hpart p
        _ = (∑ p ∈ Slt, (L p.1 - L p.2) ^ 2) + (∑ p ∈ Sgt, (L p.1 - L p.2) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        _ = 2 * ∑ p ∈ Slt, (L p.1 - L p.2) ^ 2 := by rw [hswap]; ring
    have hexp : ∑ p : Fin R × Fin R, (L p.1 - L p.2) ^ 2
        = 2 * (R : ℝ) * (∑ r : Fin R, (L r) ^ 2) - 2 * (∑ r : Fin R, L r) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a : Fin R, ∑ b : Fin R, (L a - L b) ^ 2
          = (R : ℝ) * (L a) ^ 2 - 2 * L a * (∑ b : Fin R, L b)
            + ∑ b : Fin R, (L b) ^ 2 := fun a => by
        have : ∀ b : Fin R, (L a - L b) ^ 2 = (L a) ^ 2 - 2 * L a * L b + (L b) ^ 2 := fun b => by
          ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : ∑ a : Fin R, 2 * L a = 2 * ∑ a : Fin R, L a := (Finset.mul_sum _ _ _).symm
      rw [h2]; ring
    have hSlt : ∑ p ∈ Slt, (L p.1 - L p.2) ^ 2
        = (R : ℝ) * (∑ r : Fin R, (L r) ^ 2) - (∑ r : Fin R, L r) ^ 2 := by linarith
    change ((R : ℝ) ^ 2)⁻¹ * ∑ p ∈ Slt, (L p.1 - L p.2) ^ 2 = _
    rw [hSlt]
    field_simp [hRne]
  have hsum : ∑ r : Fin R, (L r - m) ^ 2
      = (∑ r : Fin R, (L r) ^ 2) - 2 * m * (∑ r : Fin R, L r) + (R : ℝ) * m ^ 2 := by
    have : ∀ r : Fin R, (L r - m) ^ 2 = (L r) ^ 2 - 2 * m * L r + m ^ 2 := fun r => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hvar, hsum]
  field_simp [hRne]
  ring

/-- Every `x ∈ [0, maxLat]` is covered from above by a `latencyGrid` point within
`piecewiseStepBound maxLat x`. -/
theorem exists_latencyGrid_cover {maxLat x : ℝ} (hmax : 0 ≤ maxLat)
    (hx0 : 0 ≤ x) (hx1 : x ≤ maxLat) :
    ∃ j : Fin (gridSteps + 1),
      x ≤ latencyGrid maxLat j ∧ latencyGrid maxLat j - x ≤ piecewiseStepBound maxLat x :=
  exists_piecewiseGrid_cover hmax hx0 hx1

/-- Global upper bound on `piecewiseStepBound maxLat x`: at most `max (1 / 40) (maxLat / 40)` for
every `0 ≤ maxLat` and every `x : ℝ`. -/
theorem piecewiseStepBound_le_global {maxLat : ℝ} (hmax : 0 ≤ maxLat) (x : ℝ) :
    piecewiseStepBound maxLat x ≤ max (1 / 40) (maxLat / 40) := by
  by_cases h1 : x ≤ 1 / 5
  · exact (piecewiseStepBound_le_seg1 maxLat h1).trans
      ((by norm_num : (1 : ℝ) / 200 ≤ 1 / 40).trans (le_max_left _ _))
  · by_cases h2 : x ≤ 6 / 5
    · exact (piecewiseStepBound_le_seg2 maxLat h2).trans (le_max_left _ _)
    · unfold piecewiseStepBound
      have h3 : 0 ≤ min (3 * maxLat / 4) (6 / 5) :=
        le_min (by linarith) (by norm_num)
      have h4 : 0 ≤ min (maxLat / 2) (1 / 5) :=
        le_min (by linarith) (by norm_num)
      have h5 : min (3 * maxLat / 4) (6 / 5) ≤ maxLat := (min_le_left _ _).trans (by linarith)
      dsimp only
      split_ifs
      · exact (div_le_div_of_nonneg_right ((min_le_right _ _).trans (by norm_num))
          (by norm_num)).trans (le_max_left _ _)
      · exact (div_le_div_of_nonneg_right (by linarith) (by norm_num)).trans (le_max_right _ _)
      · exact (div_le_div_of_nonneg_right (by linarith) (by norm_num)).trans (le_max_right _ _)

end CoupledMinimizer

/-! ## Section 3: Exact `1.000×` ERM Regret & Regime-Switch Forgetting -/

section ErmRegretAndForgetting

/-- Explicit segment-aware grid quantization + centre-grid error for `chooseWindowExcess` with
local grid step `h` (`5 ms` on `[0, 200 ms]`, `25 ms` on `[200 ms, 1.2 s]`). -/
def ermGridQuantErr (c : Weights) (maxLat h : ℝ) : ℝ :=
  (c.sync : ℝ) * (2 * h * maxLat + 2 * h ^ 2)
    + (c.latency : ℝ) * h
    + (c.tracking : ℝ) * (2 * h * maxLat + h ^ 2)

theorem ermGridQuantErr_nonneg (c : Weights) {maxLat h : ℝ} (hmax : 0 ≤ maxLat) (hh : 0 ≤ h) :
    0 ≤ ermGridQuantErr c maxLat h := by
  unfold ermGridQuantErr
  have h1 : 0 ≤ (c.sync : ℝ) * (2 * h * maxLat + 2 * h ^ 2) :=
    mul_nonneg c.sync.coe_nonneg (by positivity)
  have h2 : 0 ≤ (c.latency : ℝ) * h := mul_nonneg c.latency.coe_nonneg hh
  have h3 : 0 ≤ (c.tracking : ℝ) * (2 * h * maxLat + h ^ 2) :=
    mul_nonneg c.tracking.coe_nonneg (by positivity)
  linarith

/-- Linear excess weight around `unifiedBaseTarget` for `c : Weights` and live `tgtLat : ℝ`,
matching `unifiedExcessLinearWeight` identically when `p.weights = ObjectiveWeights.ofWeights c`. -/
def shiftedLinearWeight (c : Weights) (tgtLat : ℝ) : ℝ :=
  if (c.tracking : ℝ) = 0 then (c.latency : ℝ)
  else max 0 ((c.latency : ℝ) - 2 * (c.tracking : ℝ) * tgtLat)

theorem shiftedLinearWeight_nonneg (c : Weights) (tgtLat : ℝ) :
    0 ≤ shiftedLinearWeight c tgtLat := by
  unfold shiftedLinearWeight
  split_ifs
  · exact c.latency.coe_nonneg
  · exact le_max_left _ _

theorem shiftedLinearWeight_le_latency (c : Weights) {tgtLat : ℝ} (htgt : 0 ≤ tgtLat) :
    shiftedLinearWeight c tgtLat ≤ (c.latency : ℝ) := by
  unfold shiftedLinearWeight
  split_ifs
  · exact le_rfl
  · exact max_le c.latency.coe_nonneg (by nlinarith [c.tracking.coe_nonneg])

/-- Exact target-shifted holding cost around `base = unifiedBaseTarget p tgtLat` (with zero
`w.latency` double-counting across all four weight quadrants). -/
def shiftedExcessHoldObj (R : ℕ) (c : Weights) (tgtLat : ℝ) (L : Fin R → ℝ) : ℝ :=
  (c.sync : ℝ) * excSyncVar R L
    + shiftedLinearWeight c tgtLat * ((R : ℝ)⁻¹ * ∑ r : Fin R, L r)
    + (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, (L r) ^ 2)

/-- True coupled target-relative excess cost around `unifiedBaseTarget p tgtLat` (exact up to
the additive constant `H(base)` independent of `L`). -/
def trueExcessObj (R : ℕ) (c : Weights) (tgtLat : ℝ) (q : Fin R → ℝ → ℝ) (L : Fin R → ℝ) : ℝ :=
  shiftedExcessHoldObj R c tgtLat L
    + ((c.missed : ℝ) + (c.discontinuities : ℝ)) * ((R : ℝ)⁻¹ * ∑ r : Fin R, q r (L r))

/-- **Parametric `1.000×` sliding-window ERM regret theorem (`chooseWindowExcess_regret_le`):**
for ANY `latGrid : ℕ+`, `p.weights = ObjectiveWeights.ofWeights c`, `0 ≤ p.maxLat`, `0 ≤ tgtLat`,
whenever `stats r` has `counts.length = latGrid + 1` and empirical window miss rates lie within
`η_conc` of antitone true miss-rate curves `q r`, the excess levels chosen by
`chooseWindowExcess latGrid p tgtLat stats` achieve exact shifted objective `trueExcessObj` within
`ermGridQuantErr c p.maxLat (unifiedStepBound latGrid p.maxLat) + 2 * dw * η_conc` of EVERY
competing excess vector `L* ∈ [0, p.maxLat]^R` — explicitly `O(maxLat² / latGrid)` in
`(c, maxLat, latGrid)` with **exact `1.000×`** holding cost! -/
theorem chooseWindowExcess_regret_le (hR : 0 < R) (latGrid : ℕ+) (c : Weights)
    (p : ProtocolParams ℝ) (hw : p.weights = ObjectiveWeights.ofWeights c) (hmax : 0 ≤ p.maxLat)
    {tgtLat : ℝ} (htgt : 0 ≤ tgtLat)
    (stats : Fin R → SpeakerStats) (hlen : ∀ r, (stats r).counts.length = (latGrid : ℕ) + 1)
    (q : Fin R → ℝ → ℝ) (hq_anti : ∀ r, Antitone (q r))
    {η_conc : ℝ}
    (hconc : ∀ r (j : Fin ((latGrid : ℕ) + 1)),
      |(stats r).empMissRateN (K := ℝ) latGrid j
        - q r (unifiedLatencyGrid latGrid p.maxLat j)| ≤ η_conc)
    (Lstar : Fin R → ℝ) (hLstar : ∀ r, 0 ≤ Lstar r ∧ Lstar r ≤ p.maxLat) :
    trueExcessObj R c tgtLat q (chooseWindowExcess latGrid p tgtLat stats)
      ≤ trueExcessObj R c tgtLat q Lstar
        + ermGridQuantErr c p.maxLat (unifiedStepBound latGrid p.maxLat)
        + 2 * ((c.missed : ℝ) + (c.discontinuities : ℝ)) * η_conc := by
  set h : ℝ := unifiedStepBound latGrid p.maxLat
  have hh0 : 0 ≤ h := unifiedStepBound_nonneg latGrid hmax
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  set G := unifiedLatencyGrid latGrid p.maxLat
  set dw : ℝ := (c.missed : ℝ) + (c.discontinuities : ℝ)
  have hdw0 : 0 ≤ dw := add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg
  have hlin_eq : unifiedExcessLinearWeight p tgtLat = shiftedLinearWeight c tgtLat := by
    unfold unifiedExcessLinearWeight shiftedLinearWeight
    rw [hw]; rfl
  -- Step 1: Round `Lstar` UP to `idxStar : Fin R → Fin (latGrid + 1)` on the quadratic grid.
  have hceil : ∀ r : Fin R, ∃ j : Fin ((latGrid : ℕ) + 1), Lstar r ≤ G j ∧ G j ≤ Lstar r + h :=
    fun r => by
      obtain ⟨j, hlo, hdiff, -⟩ :=
        exists_unifiedLatencyGrid_cover latGrid hmax (hLstar r).1 (hLstar r).2
      exact ⟨j, hlo, by linarith⟩
  choose idxStar hStar_lo hStar_hi using hceil
  set Lgrid : Fin R → ℝ := fun r => G (idxStar r)
  have hLgrid_mem : ∀ r, 0 ≤ Lgrid r ∧ Lgrid r ≤ p.maxLat := fun r =>
    ⟨unifiedLatencyGrid_nonneg latGrid hmax (idxStar r),
     unifiedLatencyGrid_le_maxLat latGrid hmax (idxStar r)⟩
  -- Step 2: Covering grid centre `mStar` within `h` of `mean(Lgrid)`.
  set meanG : ℝ := (R : ℝ)⁻¹ * ∑ r : Fin R, Lgrid r
  have hmean0 : 0 ≤ meanG :=
    mul_nonneg (inv_nonneg.mpr hRpos.le) (Finset.sum_nonneg fun r _ => (hLgrid_mem r).1)
  have hmean1 : meanG ≤ p.maxLat := by
    calc meanG ≤ (R : ℝ)⁻¹ * ∑ _r : Fin R, p.maxLat :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => (hLgrid_mem r).2)
              (inv_nonneg.mpr hRpos.le)
      _ = p.maxLat := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hRne]
  obtain ⟨mStar, hmStar_lo, hmStar_diff, -⟩ :=
    exists_unifiedLatencyGrid_cover latGrid hmax hmean0 hmean1
  have hmStar : |G mStar - meanG| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hmStar_lo)]
    exact hmStar_diff
  -- Step 3: Exact coupled ERM inequality at `idxHat = coupledIdx (excessLevelCost ...)`.
  set idxHat := coupledIdx (excessLevelCost latGrid p tgtLat stats)
  set mHat := bestCentreIdx (excessLevelCost latGrid p tgtLat stats)
  have hchoose : chooseWindowExcess latGrid p tgtLat stats = fun r => G (idxHat r) :=
    chooseWindowExcess_eq_coupledIdx latGrid p tgtLat stats hlen
  have herm : ∑ r : Fin R, excessLevelCost latGrid p tgtLat stats r mHat (idxHat r)
      ≤ ∑ r : Fin R, excessLevelCost latGrid p tgtLat stats r mStar (idxStar r) :=
    coupledIdx_le (excessLevelCost latGrid p tgtLat stats) mStar idxStar
  have havg_eq : ∀ (m : Fin ((latGrid : ℕ) + 1)) (idx : Fin R → Fin ((latGrid : ℕ) + 1)),
      (R : ℝ)⁻¹ * ∑ r : Fin R, excessLevelCost latGrid p tgtLat stats r m (idx r)
        = shiftedExcessHoldObj R c tgtLat (fun r => G (idx r))
          + (c.sync : ℝ) * (((R : ℝ)⁻¹ * ∑ r : Fin R, G (idx r)) - G m) ^ 2
          + dw * ((R : ℝ)⁻¹ * ∑ r : Fin R, (stats r).empMissRateN (K := ℝ) latGrid (idx r)) := by
    intro m idx
    have hpt : ∀ r : Fin R, excessLevelCost latGrid p tgtLat stats r m (idx r)
        = (c.sync : ℝ) * (G (idx r) - G m) ^ 2
          + shiftedLinearWeight c tgtLat * G (idx r)
          + (c.tracking : ℝ) * (G (idx r)) ^ 2
          + dw * (stats r).empMissRateN (K := ℝ) latGrid (idx r) := fun r => by
      unfold excessLevelCost
      rw [hlin_eq, hw]
      dsimp only [ObjectiveWeights.ofWeights, G, dw]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsync_id := mean_sq_sub_eq_excSyncVar_add hR (fun r => G (idx r)) (G m)
    unfold shiftedExcessHoldObj
    rw [mul_add, mul_add, mul_add]
    have h1 : (R : ℝ)⁻¹ * ((c.sync : ℝ) * ∑ r : Fin R, (G (idx r) - G m) ^ 2)
        = (c.sync : ℝ) * excSyncVar R (fun r => G (idx r))
          + (c.sync : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, G (idx r) - G m) ^ 2 := by
      rw [← mul_left_comm, hsync_id, mul_add]
    linarith [h1]
  have herm_avg := mul_le_mul_of_nonneg_left herm (inv_nonneg.mpr hRpos.le)
  rw [havg_eq mHat idxHat, havg_eq mStar idxStar] at herm_avg
  -- Step 4: Replace empirical miss rates by true miss rates using `hconc`.
  have hhat_conc : (R : ℝ)⁻¹ * ∑ r : Fin R, q r (G (idxHat r))
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, (stats r).empMissRateN (K := ℝ) latGrid (idxHat r) + η_conc := by
    have hsum : ∑ r : Fin R, q r (G (idxHat r))
        ≤ ∑ r : Fin R, ((stats r).empMissRateN (K := ℝ) latGrid (idxHat r) + η_conc) :=
      Finset.sum_le_sum fun r _ => by linarith [(abs_le.mp (hconc r (idxHat r))).1]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hRpos.le)
    rw [mul_add] at this
    have hsimp : (R : ℝ)⁻¹ * ((R : ℝ) * η_conc) = η_conc := by field_simp [hRne]
    linarith
  have hstar_conc : (R : ℝ)⁻¹ * ∑ r : Fin R, (stats r).empMissRateN (K := ℝ) latGrid (idxStar r)
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, q r (Lgrid r) + η_conc := by
    have hsum : ∑ r : Fin R, (stats r).empMissRateN (K := ℝ) latGrid (idxStar r)
        ≤ ∑ r : Fin R, (q r (Lgrid r) + η_conc) :=
      Finset.sum_le_sum fun r _ => by linarith [(abs_le.mp (hconc r (idxStar r))).2]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hRpos.le)
    rw [mul_add] at this
    have hsimp : (R : ℝ)⁻¹ * ((R : ℝ) * η_conc) = η_conc := by field_simp [hRne]
    linarith
  have hstar_anti : (R : ℝ)⁻¹ * ∑ r : Fin R, q r (Lgrid r)
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, q r (Lstar r) :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun r _ => hq_anti r (hStar_lo r)) (inv_nonneg.mpr hRpos.le)
  -- Step 5: Bound `shiftedExcessHoldObj R c tgtLat Lgrid - shiftedExcessHoldObj R c tgtLat Lstar`.
  have hcentre_sq : (meanG - G mStar) ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs (meanG - G mStar), abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) hmStar 2
  have hhold_grid : shiftedExcessHoldObj R c tgtLat Lgrid
      ≤ shiftedExcessHoldObj R c tgtLat Lstar
        + (c.sync : ℝ) * (2 * h * p.maxLat + h ^ 2)
        + (c.latency : ℝ) * h
        + (c.tracking : ℝ) * (2 * h * p.maxLat + h ^ 2) := by
    unfold shiftedExcessHoldObj
    have hlat_d : (R : ℝ)⁻¹ * ∑ r : Fin R, Lgrid r ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, Lstar r + h := by
      have h1 : ∑ r : Fin R, Lgrid r ≤ ∑ r : Fin R, (Lstar r + h) :=
        Finset.sum_le_sum fun r _ => hStar_hi r
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hRpos.le)
      rw [mul_add] at h2
      have hsimp : (R : ℝ)⁻¹ * ((R : ℝ) * h) = h := by field_simp [hRne]
      linarith
    have htrk_d : (R : ℝ)⁻¹ * ∑ r : Fin R, (Lgrid r) ^ 2
        ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, (Lstar r) ^ 2 + (2 * h * p.maxLat + h ^ 2) := by
      have hpt : ∀ r : Fin R, (Lgrid r) ^ 2 ≤ (Lstar r) ^ 2 + (2 * h * p.maxLat + h ^ 2) := by
        intro r
        have hlo := hStar_lo r
        have hhi := hStar_hi r
        have h0 := (hLstar r).1
        have h1 := (hLstar r).2
        nlinarith
      have h1 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hRpos.le)
      rw [mul_add] at h2
      have hsimp : (R : ℝ)⁻¹ * ((R : ℝ) * (2 * h * p.maxLat + h ^ 2))
          = 2 * h * p.maxLat + h ^ 2 := by field_simp [hRne]
      linarith
    have hsync_d : excSyncVar R Lgrid ≤ excSyncVar R Lstar + (2 * h * p.maxLat + h ^ 2) := by
      unfold excSyncVar
      set Slt := Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2)
      have hpt : ∀ q ∈ Slt, (Lgrid q.1 - Lgrid q.2) ^ 2
          ≤ (Lstar q.1 - Lstar q.2) ^ 2 + (2 * h * p.maxLat + h ^ 2) := by
        intro q _
        have hdiff : |(Lgrid q.1 - Lgrid q.2) - (Lstar q.1 - Lstar q.2)| ≤ h := by
          rw [abs_le]
          constructor <;> linarith [hStar_lo q.1, hStar_hi q.1, hStar_lo q.2, hStar_hi q.2]
        have hst : |Lstar q.1 - Lstar q.2| ≤ p.maxLat := by
          rw [abs_le]
          constructor <;> linarith [(hLstar q.1).1, (hLstar q.1).2, (hLstar q.2).1, (hLstar q.2).2]
        set a := Lstar q.1 - Lstar q.2
        set b := (Lgrid q.1 - Lgrid q.2) - (Lstar q.1 - Lstar q.2)
        have hrew : Lgrid q.1 - Lgrid q.2 = a + b := by dsimp only [a, b]; ring
        rw [hrew]
        have hab : a * b ≤ p.maxLat * h := by
          calc a * b ≤ |a * b| := le_abs_self _
            _ = |a| * |b| := abs_mul a b
            _ ≤ p.maxLat * h := mul_le_mul hst hdiff (abs_nonneg _) hmax
        have hb2 : b ^ 2 ≤ h ^ 2 := by
          rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        nlinarith
      have hcard : (Slt.card : ℝ) ≤ (R : ℝ) ^ 2 := by
        have hle : Slt.card ≤ (Finset.univ : Finset (Fin R × Fin R)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hle
        rw [sq]; exact_mod_cast hle
      have h1 := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg (R : ℝ)))
      rw [mul_add] at h2
      have h3 : ((R : ℝ) ^ 2)⁻¹ * ((Slt.card : ℝ) * (2 * h * p.maxLat + h ^ 2))
          ≤ 2 * h * p.maxLat + h ^ 2 := by
        have hnn : 0 ≤ 2 * h * p.maxLat + h ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hcard hnn
        have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (sq_nonneg (R : ℝ)))
        have hsimp : ((R : ℝ) ^ 2)⁻¹ * ((R : ℝ) ^ 2 * (2 * h * p.maxLat + h ^ 2))
            = 2 * h * p.maxLat + h ^ 2 := by field_simp [hRne]
        linarith
      linarith
    have hs := mul_le_mul_of_nonneg_left hsync_d c.sync.coe_nonneg
    have hl1 := mul_le_mul_of_nonneg_left hlat_d (shiftedLinearWeight_nonneg c tgtLat)
    have hl2 : shiftedLinearWeight c tgtLat * h ≤ (c.latency : ℝ) * h :=
      mul_le_mul_of_nonneg_right (shiftedLinearWeight_le_latency c htgt) hh0
    have ht := mul_le_mul_of_nonneg_left htrk_d c.tracking.coe_nonneg
    linarith
  -- Step 6: Combine Steps 3, 4, 5!
  rw [hchoose]
  unfold trueExcessObj ermGridQuantErr
  have hnonneg_mHat : 0 ≤ (c.sync : ℝ) * (((R : ℝ)⁻¹ * ∑ r : Fin R, G (idxHat r)) - G mHat) ^ 2 :=
    mul_nonneg c.sync.coe_nonneg (sq_nonneg _)
  have hc_mul := mul_le_mul_of_nonneg_left hcentre_sq c.sync.coe_nonneg
  have hdw1 := mul_le_mul_of_nonneg_left hhat_conc hdw0
  have hdw2 := mul_le_mul_of_nonneg_left hstar_conc hdw0
  have hdw3 := mul_le_mul_of_nonneg_left hstar_anti hdw0
  dsimp only [dw] at hdw1 hdw2 hdw3 hhold_grid hc_mul herm_avg ⊢
  linarith

/-- Parametric global ERM regret bound using `unifiedStepBound latGrid p.maxLat = 2 * maxLat /
latGrid` (explicitly `O(maxLat² / latGrid)` in `(c, maxLat, latGrid)`). -/
theorem chooseWindowExcess_regret_le_global (hR : 0 < R) (latGrid : ℕ+) (c : Weights)
    (p : ProtocolParams ℝ) (hw : p.weights = ObjectiveWeights.ofWeights c) (hmax : 0 ≤ p.maxLat)
    {tgtLat : ℝ} (htgt : 0 ≤ tgtLat)
    (stats : Fin R → SpeakerStats) (hlen : ∀ r, (stats r).counts.length = (latGrid : ℕ) + 1)
    (q : Fin R → ℝ → ℝ) (hq_anti : ∀ r, Antitone (q r))
    {η_conc : ℝ}
    (hconc : ∀ r (j : Fin ((latGrid : ℕ) + 1)),
      |(stats r).empMissRateN (K := ℝ) latGrid j
        - q r (unifiedLatencyGrid latGrid p.maxLat j)| ≤ η_conc)
    (Lstar : Fin R → ℝ) (hLstar : ∀ r, 0 ≤ Lstar r ∧ Lstar r ≤ p.maxLat) :
    trueExcessObj R c tgtLat q (chooseWindowExcess latGrid p tgtLat stats)
      ≤ trueExcessObj R c tgtLat q Lstar
        + ermGridQuantErr c p.maxLat (2 * p.maxLat / ((latGrid : ℕ) : ℝ))
        + 2 * ((c.missed : ℝ) + (c.discontinuities : ℝ)) * η_conc :=
  chooseWindowExcess_regret_le hR latGrid c p hw hmax htgt stats hlen q hq_anti hconc Lstar hLstar

/-- **Exact finite-memory forgetting of `pushBounded` (`pushBounded_forgets_after_window`):**
after `k ≥ W` fresh rounds (`0 < W`) are pushed onto ANY arbitrary stale history `oldHist` via
`pushBounded W`, the resulting FIFO window equals `fresh.drop (fresh.length - W)` — **zero**
stale pre-switch rounds survive! -/
theorem pushBounded_forgets_after_window {α : Type} {W : ℕ} (hW : 0 < W)
    (oldHist fresh : List α) (hfresh : W ≤ fresh.length) :
    fresh.foldl (fun acc x => pushBounded W x acc) oldHist = fresh.drop (fresh.length - W) := by
  have hfold : ∀ (l acc : List α), l ≠ [] →
      l.foldl (fun a x => pushBounded W x a) acc = (acc ++ l).drop ((acc ++ l).length - W) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _ h; exact absurd rfl h
    | append_singleton xs x ih =>
        intro acc _
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases xs with
        | nil => simp [pushBounded]
        | cons y ys =>
            rw [ih acc (List.cons_ne_nil y ys)]
            unfold pushBounded
            set u := acc ++ (y :: ys)
            have hrew : acc ++ ((y :: ys) ++ [x]) = u ++ [x] := by simp [u]
            rw [hrew]
            by_cases hu : u.length < W
            · have hsub0 : u.length - W = 0 := Nat.sub_eq_zero_of_le hu.le
              have hsub1 : u.length + 1 - W = 0 := by omega
              have hsub2 : (u ++ [x]).length - W = 0 := by simp; omega
              rw [hsub0, List.drop_zero, hsub1, hsub2, List.drop_zero]
            · have hle : W ≤ u.length := not_lt.mp hu
              have hlen_d : (u.drop (u.length - W)).length = W := by
                rw [List.length_drop]; omega
              have hsub_d : (u.drop (u.length - W)).length + 1 - W = 1 := by
                rw [hlen_d]; omega
              have hsub_u : (u ++ [x]).length - W = u.length - W + 1 := by
                rw [List.length_append, List.length_singleton]; omega
              rw [hsub_d, hsub_u]
              have h1 : (u.drop (u.length - W) ++ [x]).drop 1
                  = (u.drop (u.length - W)).drop 1 ++ [x] :=
                List.drop_append_of_le_length (by omega)
              have h2 : (u ++ [x]).drop (u.length - W + 1)
                  = u.drop (u.length - W + 1) ++ [x] :=
                List.drop_append_of_le_length (by omega)
              rw [h1, h2, List.drop_drop]
  have hne : fresh ≠ [] := by intro h; rw [h] at hfresh; simp at hfresh; omega
  rw [hfold fresh oldHist hne]
  have hsub : (oldHist ++ fresh).length - W = oldHist.length + (fresh.length - W) := by
    rw [List.length_append]; omega
  rw [hsub, List.drop_append]
  have h1 : oldHist.length + (fresh.length - W) - oldHist.length = fresh.length - W := by omega
  have h2 : oldHist.drop (oldHist.length + (fresh.length - W)) = [] :=
    List.drop_eq_nil_of_le (by omega)
  rw [h1, h2, List.nil_append]

end ErmRegretAndForgetting

end Unisono.Solutions.Adaptive.Unified
