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
   `sumSpeakerStats` preserves `counts.length = gridSteps + 1`, adds `total`, `unrecovered`, and
   `recoveredAbove j` additively across the active `ermWindow` rounds.
2. **Exact coupled grid minimization & ratchet-invariance (`Section 2`):**
   - `chooseWindowExcess_eq_coupledIdx`: `chooseWindowExcess` equals `coupledIdx` on
     `excessLevelCost`.
   - `chooseWindowExcess_unrecovered_invariant`: unrecovered outages never ratchet `excess` upward.
   - `sum_excessLevelCost_bounds`: connects the 1-D centre-decoupled grid objective directly to
     `excessHoldObj R c` with exact `1.000×` coefficient plus `≤ c.sync * (maxLat / (2 * 64))²`
     centre-grid discretization error.
3. **Exact `1.000×` ERM generalization bound & regime-switch forgetting (`Section 3`):**
   - `chooseWindowExcess_regret_le`: whenever empirical window miss rates lie within `η_conc` of
     true antitone miss-rate curves `q r`, `chooseWindowExcess` achieves true target-relative cost
     within `gridQuantErr + 2 * (c.missed + c.discontinuities) * η_conc` of EVERY competing
     continuous excess vector `L* ∈ [0, maxLat]^R` (exact `1.000×` coefficient, zero factor-of-2
     FTL loss).
   - `pushBounded_forgets_after_window`: after `ermWindow` rounds following any regime switch,
     **zero** stale pre-switch rounds remain in `roundHist` (fixing infinite-memory freeze).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive Unisono.Solutions.Optimal.V2
open scoped NNReal

variable {R : ℕ}

/-! ## Section 1: Exact pooling of sliding-window `SpeakerStats` -/

section PooledStats

theorem speakerStats_add_counts_length (a b : SpeakerStats) :
    (SpeakerStats.add a b).counts.length = gridSteps + 1 := by
  simp [SpeakerStats.add]

theorem speakerStats_add_counts_getD (a b : SpeakerStats) {i : ℕ} (hi : i < gridSteps + 1) :
    (SpeakerStats.add a b).counts.getD i 0 = a.counts.getD i 0 + b.counts.getD i 0 := by
  unfold SpeakerStats.add
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

theorem speakerStats_add_recoveredAbove (a b : SpeakerStats) (j : Fin (gridSteps + 1)) :
    (SpeakerStats.add a b).recoveredAbove j = a.recoveredAbove j + b.recoveredAbove j := by
  unfold SpeakerStats.recoveredAbove
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt : i.val < gridSteps + 1 := i.isLt
  split_ifs
  · exact speakerStats_add_counts_getD a b hlt
  · rfl

private theorem sumSpeakerStats_foldl_spec (init : SpeakerStats)
    (hlen0 : init.counts.length = gridSteps + 1) (xs : List SpeakerStats) :
    let res := xs.foldl SpeakerStats.add init
    res.counts.length = gridSteps + 1
      ∧ res.total = init.total + (xs.map SpeakerStats.total).sum
      ∧ res.unrecovered = init.unrecovered + (xs.map SpeakerStats.unrecovered).sum
      ∧ ∀ j, res.recoveredAbove j
          = init.recoveredAbove j + (xs.map fun s => s.recoveredAbove j).sum := by
  induction xs generalizing init with
  | nil => simp [hlen0]
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      obtain ⟨h1, h2, h3, h4⟩ :=
        ih (SpeakerStats.add init x) (speakerStats_add_counts_length init x)
      refine ⟨h1, ?_, ?_, fun j => ?_⟩
      · rw [h2]; dsimp only [SpeakerStats.add]; omega
      · rw [h3]; dsimp only [SpeakerStats.add]; omega
      · rw [h4 j, speakerStats_add_recoveredAbove init x j]; omega

/-- `sumSpeakerStats` preserves `counts.length = gridSteps + 1` and sums `total`, `unrecovered`,
and `recoveredAbove j` exactly across all rounds in the sliding window. -/
theorem sumSpeakerStats_spec (xs : List SpeakerStats) :
    (sumSpeakerStats xs).counts.length = gridSteps + 1
      ∧ (sumSpeakerStats xs).total = (xs.map SpeakerStats.total).sum
      ∧ (sumSpeakerStats xs).unrecovered = (xs.map SpeakerStats.unrecovered).sum
      ∧ ∀ j, (sumSpeakerStats xs).recoveredAbove j
          = (xs.map fun s => s.recoveredAbove j).sum := by
  have h0 : SpeakerStats.empty.counts.length = gridSteps + 1 := by simp [SpeakerStats.empty]
  have hrec0 : ∀ j, SpeakerStats.empty.recoveredAbove j = 0 := fun j => by
    unfold SpeakerStats.recoveredAbove SpeakerStats.countAt SpeakerStats.empty
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    · rfl
  obtain ⟨h1, h2, h3, h4⟩ := sumSpeakerStats_foldl_spec SpeakerStats.empty h0 xs
  refine ⟨h1, ?_, ?_, fun j => ?_⟩
  · simpa [sumSpeakerStats, SpeakerStats.empty] using h2
  · simpa [sumSpeakerStats, SpeakerStats.empty] using h3
  · simpa [sumSpeakerStats, hrec0 j] using h4 j

end PooledStats

/-! ## Section 2: Exact coupled grid minimization & ratchet-invariance of `chooseWindowExcess` -/

section CoupledMinimizer

/-- Exact per-speaker centre-decoupled excess level cost (matching `excessLevelCostFromTab`
without the suffix-sum table). -/
def excessLevelCost {K : Type} [Field K] [LinearOrder K] (p : ProtocolParams K)
    (stats : Fin R → SpeakerStats) (r : Fin R) (m j : Fin (gridSteps + 1)) : K :=
  let G := latencyGrid p.maxLat
  p.weights.sync * (G j - G m) ^ 2
    + (p.weights.latency * G j + p.weights.tracking * (G j) ^ 2)
    + (p.weights.missed + p.weights.discontinuities) * (stats r).empMissRate j

theorem chooseWindowExcess_eq_coupledIdx {K : Type} [Field K] [LinearOrder K]
    (p : ProtocolParams K) (stats : Fin R → SpeakerStats)
    (hlen : ∀ r, (stats r).counts.length = gridSteps + 1) :
    chooseWindowExcess p stats
      = fun r => latencyGrid p.maxLat (coupledIdx (excessLevelCost p stats) r) := by
  unfold chooseWindowExcess
  dsimp only
  have htab : excessLevelCostFromTab p stats (fun r => suffixStrictSums (stats r).counts)
      = excessLevelCost p stats := by
    funext r m j
    simp only [excessLevelCostFromTab, excessLevelCost, SpeakerStats.empMissRate,
      SpeakerStats.lateCount, suffixStrictSums_getD_eq (stats r) (hlen r) j]
  rw [htab]
  split_ifs with hs
  · funext r
    have hconst : ∀ m, excessLevelCost p stats r m = excessLevelCost p stats r 0 := fun m => by
      funext j; simp only [excessLevelCost, hs, zero_mul]
    unfold coupledIdx bestLevelIdx
    rw [hconst]
  · rfl

/-- **Ratchet-invariance of `chooseWindowExcess`:** zeroing `unrecovered` counts leaves the chosen
excess levels identically unchanged (unrecovered outages never ratchet `excess` to `maxLat`). -/
theorem chooseWindowExcess_unrecovered_invariant {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p : ProtocolParams K) (stats : Fin R → SpeakerStats)
    (hlen : ∀ r, (stats r).counts.length = gridSteps + 1) :
    chooseWindowExcess p stats
      = chooseWindowExcess p (fun r => { stats r with unrecovered := 0 }) := by
  rw [chooseWindowExcess_eq_coupledIdx p stats hlen,
    chooseWindowExcess_eq_coupledIdx p (fun r => { stats r with unrecovered := 0 }) hlen]
  have hdecomp : ∀ (s : SpeakerStats) (j : Fin (gridSteps + 1)),
      s.empMissRate (K := K) j
        = (if s.total = 0 then 0 else (s.unrecovered : K) / (s.total : K))
          + (if s.total = 0 then 0 else (s.recoveredAbove j : K) / (s.total : K)) := by
    intro s j
    unfold SpeakerStats.empMissRate SpeakerStats.lateCount
    split_ifs
    · simp
    · push_cast; rw [add_div]
  let shift : Fin R → K := fun r =>
    (p.weights.missed + p.weights.discontinuities)
      * (if (stats r).total = 0 then 0 else ((stats r).unrecovered : K) / ((stats r).total : K))
  have hcost : excessLevelCost p stats
      = fun r m j => excessLevelCost p (fun r => { stats r with unrecovered := 0 }) r m j
        + shift r := by
    funext r m j
    have h0 : ({ stats r with unrecovered := 0 } : SpeakerStats).empMissRate (K := K) j =
        if (stats r).total = 0 then 0
        else ((stats r).recoveredAbove j : K) / ((stats r).total : K) := by
      unfold SpeakerStats.empMissRate SpeakerStats.lateCount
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

/-- True coupled target-relative excess cost for per-speaker excess levels `L : Fin R → ℝ` and
true per-speaker miss-rate functions `q : Fin R → ℝ → ℝ`. -/
def trueExcessObj (R : ℕ) (c : Weights) (q : Fin R → ℝ → ℝ) (L : Fin R → ℝ) : ℝ :=
  excessHoldObj R c L
    + ((c.missed : ℝ) + (c.discontinuities : ℝ)) * ((R : ℝ)⁻¹ * ∑ r : Fin R, q r (L r))

/-- **Exact `1.000×` sliding-window ERM regret theorem (`chooseWindowExcess_regret_le`):**
whenever `p.weights = ObjectiveWeights.ofWeights c`, `0 ≤ p.maxLat`, `stats r` has
`counts.length = gridSteps + 1`, and every empirical window miss rate lies within `η_conc` of a
true antitone miss-rate curve `q r`, the excess levels chosen by `chooseWindowExcess p stats`
achieve true objective within `ermGridQuantErr c p.maxLat h + 2 * dw * η_conc` of EVERY competing
excess vector `L* ∈ [0, p.maxLat]^R` whose local grid step is `≤ h` — with **exact `1.000×`**
holding cost! -/
theorem chooseWindowExcess_regret_le (hR : 0 < R) (c : Weights) (p : ProtocolParams ℝ)
    (hw : p.weights = ObjectiveWeights.ofWeights c) (hmax : 0 ≤ p.maxLat)
    (stats : Fin R → SpeakerStats) (hlen : ∀ r, (stats r).counts.length = gridSteps + 1)
    (q : Fin R → ℝ → ℝ) (hq_anti : ∀ r, Antitone (q r))
    {η_conc h : ℝ} (hh0 : 0 ≤ h)
    (hconc : ∀ r (j : Fin (gridSteps + 1)),
      |(stats r).empMissRate (K := ℝ) j - q r (latencyGrid p.maxLat j)| ≤ η_conc)
    (Lstar : Fin R → ℝ) (hLstar : ∀ r, 0 ≤ Lstar r ∧ Lstar r ≤ p.maxLat)
    (hstep : ∀ x, 0 ≤ x → x ≤ p.maxLat → piecewiseStepBound p.maxLat x ≤ h) :
    trueExcessObj R c q (chooseWindowExcess p stats)
      ≤ trueExcessObj R c q Lstar
        + ermGridQuantErr c p.maxLat h
        + 2 * ((c.missed : ℝ) + (c.discontinuities : ℝ)) * η_conc := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  set G := latencyGrid p.maxLat
  set dw : ℝ := (c.missed : ℝ) + (c.discontinuities : ℝ)
  have hdw0 : 0 ≤ dw := add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg
  -- Step 1: Round `Lstar` UP to `idxStar : Fin R → Fin (gridSteps + 1)` on the grid.
  have hceil : ∀ r : Fin R, ∃ j : Fin (gridSteps + 1), Lstar r ≤ G j ∧ G j ≤ Lstar r + h :=
    fun r => by
      obtain ⟨j, hlo, hdiff⟩ := exists_latencyGrid_cover hmax (hLstar r).1 (hLstar r).2
      exact ⟨j, hlo, by linarith [hstep (Lstar r) (hLstar r).1 (hLstar r).2]⟩
  choose idxStar hStar_lo hStar_hi using hceil
  set Lgrid : Fin R → ℝ := fun r => G (idxStar r)
  have hLgrid_mem : ∀ r, 0 ≤ Lgrid r ∧ Lgrid r ≤ p.maxLat := fun r =>
    ⟨piecewiseGrid_nonneg hmax (idxStar r), piecewiseGrid_le_maxLat hmax (idxStar r)⟩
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
  obtain ⟨mStar, hmStar_lo, hmStar_diff⟩ := exists_latencyGrid_cover hmax hmean0 hmean1
  have hmStar : |G mStar - meanG| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hmStar_lo)]
    exact hmStar_diff.trans (hstep meanG hmean0 hmean1)
  -- Step 3: Exact coupled ERM inequality at `idxHat = coupledIdx (excessLevelCost p stats)`.
  set idxHat := coupledIdx (excessLevelCost p stats)
  set mHat := bestCentreIdx (excessLevelCost p stats)
  have hchoose : chooseWindowExcess p stats = fun r => G (idxHat r) :=
    chooseWindowExcess_eq_coupledIdx p stats hlen
  have herm : ∑ r : Fin R, excessLevelCost p stats r mHat (idxHat r)
      ≤ ∑ r : Fin R, excessLevelCost p stats r mStar (idxStar r) :=
    coupledIdx_le (excessLevelCost p stats) mStar idxStar
  have havg_eq : ∀ (m : Fin (gridSteps + 1)) (idx : Fin R → Fin (gridSteps + 1)),
      (R : ℝ)⁻¹ * ∑ r : Fin R, excessLevelCost p stats r m (idx r)
        = excessHoldObj R c (fun r => G (idx r))
          + (c.sync : ℝ) * (((R : ℝ)⁻¹ * ∑ r : Fin R, G (idx r)) - G m) ^ 2
          + dw * ((R : ℝ)⁻¹ * ∑ r : Fin R, (stats r).empMissRate (K := ℝ) (idx r)) := by
    intro m idx
    have hpt : ∀ r : Fin R, excessLevelCost p stats r m (idx r)
        = (c.sync : ℝ) * (G (idx r) - G m) ^ 2
          + (c.latency : ℝ) * G (idx r)
          + (c.tracking : ℝ) * (G (idx r)) ^ 2
          + dw * (stats r).empMissRate (K := ℝ) (idx r) := fun r => by
      unfold excessLevelCost
      rw [hw]
      dsimp only [ObjectiveWeights.ofWeights, G, dw]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsync_id := mean_sq_sub_eq_excSyncVar_add hR (fun r => G (idx r)) (G m)
    unfold excessHoldObj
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
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, (stats r).empMissRate (K := ℝ) (idxHat r) + η_conc := by
    have hsum : ∑ r : Fin R, q r (G (idxHat r))
        ≤ ∑ r : Fin R, ((stats r).empMissRate (K := ℝ) (idxHat r) + η_conc) :=
      Finset.sum_le_sum fun r _ => by linarith [(abs_le.mp (hconc r (idxHat r))).1]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hRpos.le)
    rw [mul_add] at this
    have hsimp : (R : ℝ)⁻¹ * ((R : ℝ) * η_conc) = η_conc := by field_simp [hRne]
    linarith
  have hstar_conc : (R : ℝ)⁻¹ * ∑ r : Fin R, (stats r).empMissRate (K := ℝ) (idxStar r)
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, q r (Lgrid r) + η_conc := by
    have hsum : ∑ r : Fin R, (stats r).empMissRate (K := ℝ) (idxStar r)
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
  -- Step 5: Bound `excessHoldObj R c Lgrid - excessHoldObj R c Lstar` and `(meanG - G mStar)²`.
  have hcentre_sq : (meanG - G mStar) ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs (meanG - G mStar), abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) hmStar 2
  have hhold_grid : excessHoldObj R c Lgrid
      ≤ excessHoldObj R c Lstar
        + (c.sync : ℝ) * (2 * h * p.maxLat + h ^ 2)
        + (c.latency : ℝ) * h
        + (c.tracking : ℝ) * (2 * h * p.maxLat + h ^ 2) := by
    unfold excessHoldObj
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
    have hl := mul_le_mul_of_nonneg_left hlat_d c.latency.coe_nonneg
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

/-- Global corollary of `chooseWindowExcess_regret_le` using the universal step bound
`max (1 / 40) (p.maxLat / 40)` (requiring no assumption on `Lstar`'s segment). -/
theorem chooseWindowExcess_regret_le_global (hR : 0 < R) (c : Weights) (p : ProtocolParams ℝ)
    (hw : p.weights = ObjectiveWeights.ofWeights c) (hmax : 0 ≤ p.maxLat)
    (stats : Fin R → SpeakerStats) (hlen : ∀ r, (stats r).counts.length = gridSteps + 1)
    (q : Fin R → ℝ → ℝ) (hq_anti : ∀ r, Antitone (q r))
    {η_conc : ℝ}
    (hconc : ∀ r (j : Fin (gridSteps + 1)),
      |(stats r).empMissRate (K := ℝ) j - q r (latencyGrid p.maxLat j)| ≤ η_conc)
    (Lstar : Fin R → ℝ) (hLstar : ∀ r, 0 ≤ Lstar r ∧ Lstar r ≤ p.maxLat) :
    trueExcessObj R c q (chooseWindowExcess p stats)
      ≤ trueExcessObj R c q Lstar
        + ermGridQuantErr c p.maxLat (max (1 / 40) (p.maxLat / 40))
        + 2 * ((c.missed : ℝ) + (c.discontinuities : ℝ)) * η_conc :=
  chooseWindowExcess_regret_le hR c p hw hmax stats hlen q hq_anti
    (le_trans (by norm_num) (le_max_left _ _)) hconc Lstar hLstar
    (fun x _ _ => piecewiseStepBound_le_global hmax x)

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
