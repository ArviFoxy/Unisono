/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.SpacedFrameRates

/-!
# Model-parametric pause-process cell-arrival `QueueDrift` witness

Connects any finite family of independent compound-Poisson pause/outage processes
`X : Fin m → Ω → ℝ → ℝ` (`EpisodeProcess`) plus an independent per-cell bad-packet indicator
`badPkt : ℕ → Ω → Bool` directly into integer-ceiling slowed-queue domination (`QueueDrift` and
`ae_limsup_avg_exp_queue_le`), supporting arbitrary `m : ℕ` so adding further independent pause
components (e.g. a medium-storm process) requires zero edits to this file:

* **Section 1 — Cell Arrival Work & Pointwise Integer-Queue Domination:** defines `cellWork`,
  `mergedCellCeil`, `mergedCellCeilStrict`, `initIntBacklog`, `intCellQueue`, and
  `lindleyCellQueue`; proves `sum_backlogM_le_mul_intQueue` and
  `zero_intQueue_and_zero_cellWork_imp_quiet`, together with the shifted (`+1`) and bumped
  (`mergedCellCeilStrict`) bridges into the standard Lindley recurrence `Z (k + 1) = Z k + A k - 1`.
* **Section 2 — Independence & Closed-Form MGF Bounds (`ρ < 1`, `ρ₂ < 1`):** proves
  `iIndepFun_mergedCell_and_badPkt`, defines `slowCellIncr`, `quietCellProb`, `mergedCellMgfProd`,
  `slowCellMgfBound`, and `slowCellMgfBoundStrict`, proves the closed-form MGF bounds
  `lintegral_exp_slowCellIncr_le` and `lintegral_exp_slowCellIncr_strict_le`, provides explicit
  `norm_num`-friendly evaluators (`slowCellIncr_mgf_lt_one_of_explicit`,
  `slowCellIncr_strict_mgf_lt_one_of_explicit`), and proves `exists_alpha_slowCellIncr_lt_one`
  under the strictly-negative-drift condition `(∑ j, rate j * mean j) + (1 - q) < 1 - δ`.
* **Section 3 — `QueueDrift` & Uniform Exponential Tail of `Z₀`:** packages Section 2 into
  `QueueDrift` (`slowCellQueueDrift`, `slowCellQueueDrift_strict`), derives
  `ae_limsup_avg_exp_slowCellQueue_le`, `ae_limsup_avg_exp_slowCellQueue_strict_le`, and
  `exists_alpha_ae_limsup_avg_exp_slowCellQueue_le`, and proves the exponential moment and tail
  bounds for the initial integer backlog `Z₀` (`lintegral_exp_initIntBacklog_le`,
  `slowCell_initBacklog_expTail`, `slowCell_initBacklog_lt_top_ae`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld MeasureTheory ProbabilityTheory Filter Finset
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

/-! ## Section 1 — Cell arrival work & pointwise integer-queue domination -/

section CellDomination

/-- Total pause/outage work arriving in cell `k`, i.e., `[t₀ + k * W, t₀ + (k + 1) * W)`, for a
cumulative path `p : ℝ → ℝ`. -/
def cellWork (W t₀ : ℝ) (k : ℕ) (p : ℝ → ℝ) : ℝ :=
  p (t₀ + ((k + 1 : ℕ) : ℝ) * W) - p (t₀ + (k : ℝ) * W)

/-- Integer-ceiling merged arrival count across `m` pause/outage paths in cell `k` of width `W`. -/
def mergedCellCeil {m : ℕ} (W t₀ : ℝ) (k : ℕ) (p : Fin m → ℝ → ℝ) : ℕ :=
  ⌈(∑ j : Fin m, cellWork W t₀ k (p j)) / W⌉₊

/-- Strictly-bumped integer-ceiling arrival count (`0` on quiet cells, `mergedCellCeil + 1` on
non-quiet cells), enabling zero-slack domination directly by `lindleyCellQueue`. -/
def mergedCellCeilStrict {m : ℕ} (W t₀ : ℝ) (k : ℕ) (p : Fin m → ℝ → ℝ) : ℕ :=
  let a := mergedCellCeil W t₀ k p
  if a = 0 then 0 else a + 1

/-- Initial integer backlog at time `t₀` in units of cell width `W`. -/
def initIntBacklog {m : ℕ} (W t₀ : ℝ) (p : Fin m → ℝ → ℝ) : ℕ :=
  ⌈(∑ j : Fin m, backlogM (p j) t₀) / W⌉₊

/-- Exact drain-before-arrival integer queue: `Z 0 = Z₀`, `Z (k + 1) = (Z k - 1) + A k`. -/
def intCellQueue (Z₀ : ℕ) (A : ℕ → ℕ) : ℕ → ℕ
  | 0 => Z₀
  | k + 1 => (intCellQueue Z₀ A k - 1) + A k

/-- Standard Lindley integer cell queue: `Z 0 = Z₀`, `Z (k + 1) = (Z k + A k) - 1`. -/
def lindleyCellQueue (Z₀ : ℕ) (A : ℕ → ℕ) : ℕ → ℕ
  | 0 => Z₀
  | k + 1 => (lindleyCellQueue Z₀ A k + A k) - 1

private theorem backlogH_le_sub {p : ℝ → ℝ} (hmono : Monotone p) (t : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    backlogH p W (t + W) ≤ p (t + W) - p t := by
  unfold backlogH
  refine csSup_le ⟨0, t + W, ⟨by linarith, le_rfl⟩, by ring⟩ ?_
  rintro x ⟨s, ⟨hlo, hhi⟩, rfl⟩
  linarith [hmono (show t ≤ s by linarith)]

/-- One-step continuous backlog upper bound from cell work:
`backlogM p (t + W) ≤ (p (t + W) - p t) + max (backlogM p t - W) 0`. -/
theorem backlogM_add_le_add_max_sub {p : ℝ → ℝ} (hmono : Monotone p)
    (hright : ∀ u, ContinuousWithinAt p (Set.Ici u) u) (t : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    backlogM p (t + W) ≤ (p (t + W) - p t) + max (backlogM p t - W) 0 := by
  refine (backlogM_add_le_max_backlogH hmono hright t hW).trans (max_le ?_ ?_)
  · linarith [le_max_left (backlogM p t - W) 0]
  · linarith [backlogH_le_sub hmono t hW, le_max_right (backlogM p t - W) 0]

private theorem sum_max_sub_zero_le {ι : Type*} (s : Finset ι) {b : ι → ℝ}
    (hb : ∀ j ∈ s, 0 ≤ b j) {W : ℝ} (hW : 0 ≤ W) :
    ∑ j ∈ s, max (b j - W) 0 ≤ max ((∑ j ∈ s, b j) - W) 0 := by
  classical
  by_cases hall : ∀ j ∈ s, b j ≤ W
  · rw [Finset.sum_eq_zero fun j hj => max_eq_right (sub_nonpos.mpr (hall j hj))]
    exact le_max_right _ _
  · push Not at hall
    obtain ⟨j₀, hj₀, hlt⟩ := hall
    rw [← Finset.add_sum_erase s _ hj₀, max_eq_left (sub_nonneg.mpr hlt.le)]
    have hrest : ∑ j ∈ s.erase j₀, max (b j - W) 0 ≤ ∑ j ∈ s.erase j₀, b j :=
      Finset.sum_le_sum fun j hj => max_le (by linarith) (hb j (Finset.mem_of_mem_erase hj))
    linarith [Finset.add_sum_erase s b hj₀, le_max_left ((∑ j ∈ s, b j) - W) 0]

/-- Sum-of-backlogs one-step inequality across any finite family of monotone right-continuous
paths `p : Fin m → ℝ → ℝ`. -/
theorem sum_backlogM_add_le {m : ℕ} {p : Fin m → ℝ → ℝ} (hmono : ∀ j, Monotone (p j))
    (hright : ∀ j u, ContinuousWithinAt (p j) (Set.Ici u) u) (t : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    ∑ j : Fin m, backlogM (p j) (t + W)
      ≤ max ((∑ j : Fin m, backlogM (p j) t) - W) 0 + ∑ j : Fin m, (p j (t + W) - p j t) := by
  calc ∑ j : Fin m, backlogM (p j) (t + W)
      ≤ ∑ j : Fin m, ((p j (t + W) - p j t) + max (backlogM (p j) t - W) 0) :=
        Finset.sum_le_sum fun j _ => backlogM_add_le_add_max_sub (hmono j) (hright j) t hW
    _ = (∑ j : Fin m, max (backlogM (p j) t - W) 0) + ∑ j : Fin m, (p j (t + W) - p j t) := by
        rw [Finset.sum_add_distrib, add_comm]
    _ ≤ max ((∑ j : Fin m, backlogM (p j) t) - W) 0 + ∑ j : Fin m, (p j (t + W) - p j t) :=
        add_le_add
          (sum_max_sub_zero_le Finset.univ (fun j _ => backlogM_nonneg (hright j) t) hW) le_rfl

private theorem cast_nat_sub_one_eq_max (n : ℕ) : ((n - 1 : ℕ) : ℝ) = max ((n : ℝ) - 1) 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_sub, Nat.cast_zero, zero_sub]; exact (max_eq_right (by norm_num)).symm
  · rw [Nat.cast_sub hn, Nat.cast_one, max_eq_left]
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- **Pointwise integer-queue domination of continuous backlogs**
(`sum_backlogM_le_mul_intQueue`): for every `k : ℕ`, the sum of continuous Lindley backlogs across
all `m` processes at `t₀ + k * W` is at most `W * intCellQueue Z₀ A k`. -/
theorem sum_backlogM_le_mul_intQueue {m : ℕ} {W : ℝ} (hW : 0 < W) (t₀ : ℝ) {p : Fin m → ℝ → ℝ}
    (hmono : ∀ j, Monotone (p j)) (hright : ∀ j u, ContinuousWithinAt (p j) (Set.Ici u) u)
    (k : ℕ) :
    ∑ j : Fin m, backlogM (p j) (t₀ + (k : ℝ) * W)
      ≤ W * (intCellQueue (initIntBacklog W t₀ p) (fun i => mergedCellCeil W t₀ i p) k : ℝ) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, intCellQueue, initIntBacklog]
    have hceil := Nat.le_ceil ((∑ j : Fin m, backlogM (p j) t₀) / W)
    rw [div_le_iff₀ hW] at hceil; linarith
  | succ k ih =>
    have ht : t₀ + ((k + 1 : ℕ) : ℝ) * W = (t₀ + (k : ℝ) * W) + W := by push_cast; ring
    rw [ht]
    have hstep := sum_backlogM_add_le hmono hright (t₀ + (k : ℝ) * W) hW.le
    have hwork : ∑ j : Fin m, (p j ((t₀ + (k : ℝ) * W) + W) - p j (t₀ + (k : ℝ) * W))
        ≤ W * (mergedCellCeil W t₀ k p : ℝ) := by
      have hceil := Nat.le_ceil ((∑ j : Fin m, cellWork W t₀ k (p j)) / W)
      rw [div_le_iff₀ hW] at hceil
      have hcw : ∑ j : Fin m, (p j ((t₀ + (k : ℝ) * W) + W) - p j (t₀ + (k : ℝ) * W))
          = ∑ j : Fin m, cellWork W t₀ k (p j) :=
        Finset.sum_congr rfl fun j _ => by simp only [cellWork, ht]
      rw [hcw]; exact hceil.trans (le_of_eq (mul_comm _ _))
    set Zk := intCellQueue (initIntBacklog W t₀ p) (fun i => mergedCellCeil W t₀ i p) k
    have hdrain : max ((∑ j : Fin m, backlogM (p j) (t₀ + (k : ℝ) * W)) - W) 0
        ≤ W * ((Zk - 1 : ℕ) : ℝ) := by
      rw [cast_nat_sub_one_eq_max, mul_max_of_nonneg _ _ hW.le, mul_zero, mul_sub, mul_one]
      exact max_le_max_right 0 (sub_le_sub_right ih W)
    calc ∑ j : Fin m, backlogM (p j) ((t₀ + (k : ℝ) * W) + W)
        ≤ W * ((Zk - 1 : ℕ) : ℝ) + W * (mergedCellCeil W t₀ k p : ℝ) :=
          hstep.trans (add_le_add hdrain hwork)
      _ = W * (((Zk - 1) + mergedCellCeil W t₀ k p : ℕ) : ℝ) := by push_cast; ring

private theorem backlogM_eq_zero_on_Icc {p : ℝ → ℝ} (hmono : Monotone p)
    (hright : ∀ u, ContinuousWithinAt p (Set.Ici u) u) {t₁ t₂ t : ℝ}
    (hb0 : backlogM p t₁ = 0) (hinc : p t₂ = p t₁) (hlo : t₁ ≤ t) (hhi : t ≤ t₂) :
    backlogM p t = 0 := by
  refine le_antisymm ?_ (backlogM_nonneg hright t)
  have hpt : p t = p t₁ := le_antisymm (hinc ▸ hmono hhi) (hmono hlo)
  have h1 := backlogM_add_le_add_max_sub hmono hright t₁ (sub_nonneg.mpr hlo)
  rw [add_sub_cancel, hpt, sub_self, hb0, zero_add, zero_sub] at h1
  exact h1.trans (max_le (by linarith) le_rfl)

private theorem cellWork_eq_zero_of_mergedCellCeil_eq_zero {m : ℕ} {W t₀ : ℝ} (hW : 0 < W)
    {p : Fin m → ℝ → ℝ} (hmono : ∀ j, Monotone (p j)) {k : ℕ}
    (hA : mergedCellCeil W t₀ k p = 0) (j : Fin m) :
    p j (t₀ + ((k + 1 : ℕ) : ℝ) * W) = p j (t₀ + (k : ℝ) * W) := by
  have hnn : ∀ i : Fin m, 0 ≤ cellWork W t₀ k (p i) := fun i =>
    sub_nonneg.mpr (hmono i (by push_cast; nlinarith))
  have hsum_le : ∑ i : Fin m, cellWork W t₀ k (p i) ≤ 0 := by
    have h0 := Nat.ceil_eq_zero.mp hA
    rw [div_nonpos_iff] at h0
    rcases h0 with ⟨_, hW'⟩ | ⟨hs, _⟩
    · linarith
    · exact hs
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp
    (le_antisymm hsum_le (Finset.sum_nonneg fun i _ => hnn i)) j (Finset.mem_univ j))

/-- **Quiet cell implies zero continuous backlog everywhere on `[t₀ + k * W, t₀ + (k + 1) * W]`**
(`zero_intQueue_and_zero_cellWork_imp_quiet`): whenever `intCellQueue = 0` and
`mergedCellCeil = 0` at cell `k`, every process `j : Fin m` has `backlogM (p j) t = 0` throughout
cell `k`. -/
theorem zero_intQueue_and_zero_cellWork_imp_quiet {m : ℕ} {W : ℝ} (hW : 0 < W) (t₀ : ℝ)
    {p : Fin m → ℝ → ℝ} (hmono : ∀ j, Monotone (p j))
    (hright : ∀ j u, ContinuousWithinAt (p j) (Set.Ici u) u) {k : ℕ}
    (hZ : intCellQueue (initIntBacklog W t₀ p) (fun i => mergedCellCeil W t₀ i p) k = 0)
    (hA : mergedCellCeil W t₀ k p = 0) (j : Fin m) {t : ℝ}
    (ht : t ∈ Set.Icc (t₀ + (k : ℝ) * W) (t₀ + ((k + 1 : ℕ) : ℝ) * W)) :
    backlogM (p j) t = 0 := by
  have hsum := sum_backlogM_le_mul_intQueue hW t₀ hmono hright k
  rw [hZ, Nat.cast_zero, mul_zero] at hsum
  have hnn : ∀ i : Fin m, 0 ≤ backlogM (p i) (t₀ + (k : ℝ) * W) := fun i =>
    backlogM_nonneg (hright i) _
  have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp
    (le_antisymm hsum (Finset.sum_nonneg fun i _ => hnn i)) j (Finset.mem_univ j)
  exact backlogM_eq_zero_on_Icc (hmono j) (hright j) hb0
    (cellWork_eq_zero_of_mergedCellCeil_eq_zero hW hmono hA j) ht.1 ht.2

/-- `intCellQueue` exceeds `lindleyCellQueue` by at most `1` at every step `k`. -/
theorem intCellQueue_le_lindleyCellQueue_add_one (Z₀ : ℕ) (A : ℕ → ℕ) (k : ℕ) :
    intCellQueue Z₀ A k ≤ lindleyCellQueue Z₀ A k + 1 := by
  induction k with
  | zero => exact Nat.le_succ Z₀
  | succ k ih => simp only [intCellQueue, lindleyCellQueue]; omega

/-- Pointwise domination by `lindleyCellQueue` with `+ 1` cell slack:
`∑ j, backlogM (p j) (t₀ + k * W) ≤ W * (lindleyCellQueue Z₀ A k + 1)`. -/
theorem sum_backlogM_le_mul_lindleyCellQueue_add_one {m : ℕ} {W : ℝ} (hW : 0 < W) (t₀ : ℝ)
    {p : Fin m → ℝ → ℝ} (hmono : ∀ j, Monotone (p j))
    (hright : ∀ j u, ContinuousWithinAt (p j) (Set.Ici u) u) (k : ℕ) :
    ∑ j : Fin m, backlogM (p j) (t₀ + (k : ℝ) * W)
      ≤ W * ((lindleyCellQueue (initIntBacklog W t₀ p)
          (fun i => mergedCellCeil W t₀ i p) k : ℝ) + 1) :=
  (sum_backlogM_le_mul_intQueue hW t₀ hmono hright k).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast intCellQueue_le_lindleyCellQueue_add_one _ _ k) hW.le)

/-- Whenever `lindleyCellQueue = 0` and `mergedCellCeil = 0` at cell `k`, every process drains
completely to `0` by the end of cell `k` (`t₀ + (k + 1) * W`). -/
theorem zero_lindleyCellQueue_and_zero_cellWork_imp_end_quiet {m : ℕ} {W : ℝ} (hW : 0 < W)
    (t₀ : ℝ) {p : Fin m → ℝ → ℝ} (hmono : ∀ j, Monotone (p j))
    (hright : ∀ j u, ContinuousWithinAt (p j) (Set.Ici u) u) {k : ℕ}
    (hZ : lindleyCellQueue (initIntBacklog W t₀ p) (fun i => mergedCellCeil W t₀ i p) k = 0)
    (hA : mergedCellCeil W t₀ k p = 0) (j : Fin m) :
    backlogM (p j) (t₀ + ((k + 1 : ℕ) : ℝ) * W) = 0 := by
  have hle := intCellQueue_le_lindleyCellQueue_add_one (initIntBacklog W t₀ p)
    (fun i => mergedCellCeil W t₀ i p) k
  rw [hZ] at hle
  have hZ1 : intCellQueue (initIntBacklog W t₀ p) (fun i => mergedCellCeil W t₀ i p) (k + 1) = 0 :=
    by simp only [intCellQueue, hA]; omega
  have hsum := sum_backlogM_le_mul_intQueue hW t₀ hmono hright (k + 1)
  rw [hZ1, Nat.cast_zero, mul_zero] at hsum
  have hnn : ∀ i : Fin m, 0 ≤ backlogM (p i) (t₀ + ((k + 1 : ℕ) : ℝ) * W) := fun i =>
    backlogM_nonneg (hright i) _
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp
    (le_antisymm hsum (Finset.sum_nonneg fun i _ => hnn i)) j (Finset.mem_univ j)

/-- Whenever `lindleyCellQueue = 0` at cell `k` and two consecutive cells `k`, `k + 1` have zero
arrivals, every process has zero backlog throughout cell `k + 1`. -/
theorem zero_lindleyCellQueue_and_two_quiet_cells_imp_quiet {m : ℕ} {W : ℝ} (hW : 0 < W) (t₀ : ℝ)
    {p : Fin m → ℝ → ℝ} (hmono : ∀ j, Monotone (p j))
    (hright : ∀ j u, ContinuousWithinAt (p j) (Set.Ici u) u) {k : ℕ}
    (hZ : lindleyCellQueue (initIntBacklog W t₀ p) (fun i => mergedCellCeil W t₀ i p) k = 0)
    (hA₀ : mergedCellCeil W t₀ k p = 0) (hA₁ : mergedCellCeil W t₀ (k + 1) p = 0) (j : Fin m)
    {t : ℝ} (ht : t ∈ Set.Icc (t₀ + ((k + 1 : ℕ) : ℝ) * W) (t₀ + ((k + 2 : ℕ) : ℝ) * W)) :
    backlogM (p j) t = 0 := by
  have hle := intCellQueue_le_lindleyCellQueue_add_one (initIntBacklog W t₀ p)
    (fun i => mergedCellCeil W t₀ i p) k
  rw [hZ] at hle
  have hZ1 : intCellQueue (initIntBacklog W t₀ p) (fun i => mergedCellCeil W t₀ i p) (k + 1) = 0 :=
    by simp only [intCellQueue, hA₀]; omega
  exact zero_intQueue_and_zero_cellWork_imp_quiet hW t₀ hmono hright hZ1 hA₁ j ht

/-- `intCellQueue` is dominated with zero slack by `lindleyCellQueue` with bumped arrivals
`if A k = 0 then 0 else A k + 1`. -/
theorem intCellQueue_le_lindleyCellQueue_strict (Z₀ : ℕ) (A : ℕ → ℕ) (k : ℕ) :
    intCellQueue Z₀ A k ≤ lindleyCellQueue Z₀ (fun i => if A i = 0 then 0 else A i + 1) k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => simp only [intCellQueue, lindleyCellQueue]; split_ifs <;> omega

/-- Zero-slack pointwise domination directly by `lindleyCellQueue` with `mergedCellCeilStrict`. -/
theorem sum_backlogM_le_mul_lindleyCellQueue_strict {m : ℕ} {W : ℝ} (hW : 0 < W) (t₀ : ℝ)
    {p : Fin m → ℝ → ℝ} (hmono : ∀ j, Monotone (p j))
    (hright : ∀ j u, ContinuousWithinAt (p j) (Set.Ici u) u) (k : ℕ) :
    ∑ j : Fin m, backlogM (p j) (t₀ + (k : ℝ) * W)
      ≤ W * (lindleyCellQueue (initIntBacklog W t₀ p)
          (fun i => mergedCellCeilStrict W t₀ i p) k : ℝ) :=
  (sum_backlogM_le_mul_intQueue hW t₀ hmono hright k).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast intCellQueue_le_lindleyCellQueue_strict _ _ k) hW.le)

/-- Whenever `lindleyCellQueue` with `mergedCellCeilStrict` is `0` and `mergedCellCeilStrict = 0`
at cell `k`, every process has zero backlog throughout `[t₀ + k * W, t₀ + (k + 1) * W]`. -/
theorem zero_lindleyCellQueue_strict_and_zero_cellWork_imp_quiet {m : ℕ} {W : ℝ} (hW : 0 < W)
    (t₀ : ℝ) {p : Fin m → ℝ → ℝ} (hmono : ∀ j, Monotone (p j))
    (hright : ∀ j u, ContinuousWithinAt (p j) (Set.Ici u) u) {k : ℕ}
    (hZ : lindleyCellQueue (initIntBacklog W t₀ p)
      (fun i => mergedCellCeilStrict W t₀ i p) k = 0)
    (hA : mergedCellCeilStrict W t₀ k p = 0) (j : Fin m) {t : ℝ}
    (ht : t ∈ Set.Icc (t₀ + (k : ℝ) * W) (t₀ + ((k + 1 : ℕ) : ℝ) * W)) :
    backlogM (p j) t = 0 := by
  have hZ0 : intCellQueue (initIntBacklog W t₀ p) (fun i => mergedCellCeil W t₀ i p) k = 0 :=
    Nat.eq_zero_of_le_zero ((intCellQueue_le_lindleyCellQueue_strict _ _ k).trans_eq hZ)
  have hA0 : mergedCellCeil W t₀ k p = 0 := by
    by_cases h : mergedCellCeil W t₀ k p = 0
    · exact h
    · simp only [mergedCellCeilStrict, h, ↓reduceIte] at hA; omega
  exact zero_intQueue_and_zero_cellWork_imp_quiet hW t₀ hmono hright hZ0 hA0 j ht

end CellDomination

/-! ## Section 2 — Independence & closed-form MGF bounds (`ρ < 1`, `ρ₂ < 1`) -/

section CellIndependenceAndMGF

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Slowed Lindley increment for integer cell arrival count `A` and bad-packet flag `bad`:
`-(1 - δ)` on a quiet cell (`A = 0 ∧ !bad`), and `max A 1 - (1 - δ)` otherwise. -/
def slowCellIncr (δ : ℝ) (A : ℕ) (bad : Bool) : ℝ :=
  if A = 0 ∧ !bad then -(1 - δ) else max (A : ℝ) 1 - (1 - δ)

/-- Lower bound `q` on the quiet-cell probability `P(A k = 0 ∧ !badPkt k)`:
`(∏ j, exp (-rate j * W)) * (1 - pBad)`. -/
def quietCellProb {m : ℕ} (rate : Fin m → ℝ) (W pBad : ℝ) : ℝ :=
  (∏ j : Fin m, Real.exp (-(rate j * W))) * (1 - pBad)

/-- Compound-Poisson cell-work product MGF bound at parameter `α / W`:
`∏ j, exp (rate j * W * (M j - 1))`. -/
def mergedCellMgfProd {m : ℕ} (rate M : Fin m → ℝ) (W : ℝ) : ℝ :=
  ∏ j : Fin m, Real.exp (rate j * W * (M j - 1))

/-- Closed-form upper bound on `∫ exp (α * slowCellIncr δ A bad)` for tight ceiling arrivals
`mergedCellCeil`: `exp (-α * (1 - δ)) * q + exp (α * δ) * (M_prod - q)`. -/
def slowCellMgfBound (α δ q M_prod : ℝ) : ℝ :=
  Real.exp (-α * (1 - δ)) * q + Real.exp (α * δ) * (M_prod - q)

/-- Closed-form upper bound on `∫ exp (α * slowCellIncr δ A_strict bad)` for bumped arrivals
`mergedCellCeilStrict`: `exp (-α * (1 - δ)) * q + exp (α * (1 + δ)) * (M_prod - q)`. -/
def slowCellMgfBoundStrict (α δ q M_prod : ℝ) : ℝ :=
  Real.exp (-α * (1 - δ)) * q + Real.exp (α * (1 + δ)) * (M_prod - q)

private def cellCeilBump (bump a : ℕ) : ℕ := if a = 0 then 0 else a + bump

private theorem measurable_nat_ceil : Measurable (Nat.ceil : ℝ → ℕ) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion s.to_countable fun n _ => ?_
  rcases n with _ | n
  · rw [show (Nat.ceil : ℝ → ℕ) ⁻¹' {0} = Set.Iic 0 by ext x; simp]
    exact measurableSet_Iic
  · rw [show (Nat.ceil : ℝ → ℕ) ⁻¹' {n + 1} = Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ) by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc,
        Nat.ceil_eq_iff (Nat.succ_ne_zero n)]; push_cast; simp]
    exact measurableSet_Ioc

private theorem exp_neg_le_pauseLaw_singleton_zero (count : ℝ≥0) (F : Measure ℝ) :
    ENNReal.ofReal (Real.exp (-(count : ℝ))) ≤ GenerativeWorld.pauseLaw count F {0} := by
  rw [GenerativeWorld.pauseLaw, Measure.sum_apply _ (measurableSet_singleton 0)]
  refine (le_of_eq ?_).trans
    (le_tsum (fun n : ℕ => (poissonMeasure count {n} • GenerativeWorld.sumLaw F n) {0}) (0 : ℕ))
  rw [smul_apply, smul_eq_mul, poissonMeasure_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, mul_one, GenerativeWorld.sumLaw,
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)), Pi.one_apply, mul_one]

private theorem lintegral_finset_prod_of_iIndepFun [IsProbabilityMeasure P] {ι : Type*}
    [DecidableEq ι] {Y : ι → Ω → ℝ≥0∞} (hYm : ∀ i, AEMeasurable (Y i) P)
    (hY : iIndepFun Y P) (s : Finset ι) :
    ∫⁻ ω, ∏ i ∈ s, Y i ω ∂P = ∏ i ∈ s, ∫⁻ ω, Y i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp [lintegral_const, measure_univ]
  | insert a s ha ih =>
    have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
    have hind : IndepFun (Y a) (fun ω => ∏ i ∈ s, Y i ω) P :=
      ((hY.indepFun_finset₀ {a} s hdisj hYm).comp
        (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ι)))
        (Finset.measurable_prod Finset.univ fun i _ => measurable_pi_apply i)).congr
        (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun ω => Finset.prod_coe_sort s fun i => Y i ω)
    calc ∫⁻ ω, ∏ i ∈ insert a s, Y i ω ∂P
        = ∫⁻ ω, Y a ω * ∏ i ∈ s, Y i ω ∂P := lintegral_congr fun ω => Finset.prod_insert ha
      _ = (∫⁻ ω, Y a ω ∂P) * ∫⁻ ω, ∏ i ∈ s, Y i ω ∂P :=
          lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' (hYm a)
            (Finset.aemeasurable_fun_prod s fun i _ => hYm i) hind
      _ = ∏ i ∈ insert a s, ∫⁻ ω, Y i ω ∂P := by rw [ih, Finset.prod_insert ha]

private theorem iIndepFun_matrix_cols [IsProbabilityMeasure P] {m : ℕ} {β : Type*}
    [MeasurableSpace β] {Y : Fin m → ℕ → Ω → β} (hYm : ∀ j k, AEMeasurable (Y j k) P)
    (hrow : ∀ j, iIndepFun (Y j) P) (hrows : iIndepFun (fun (j : Fin m) ω k => Y j k ω) P) :
    iIndepFun (fun (k : ℕ) ω (j : Fin m) => Y j k ω) P := by
  classical
  have h2d : iIndepFun (fun p : (Σ _ : ℕ, Fin m) => Y p.2 p.1) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let Sj : Fin m → Finset ℕ := fun j => (S.filter fun p => p.2 = j).image Sigma.fst
    let Ej : Fin m → Set (ℕ → β) := fun j => ⋂ k ∈ Sj j, (Function.eval k) ⁻¹' sets ⟨k, j⟩
    have hmem : ∀ {j : Fin m} {k : ℕ}, k ∈ Sj j → (⟨k, j⟩ : Σ _ : ℕ, Fin m) ∈ S := fun {j} _ hk =>
      by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      have hp2 := (Finset.mem_filter.mp hp).2
      rw [show (⟨p.1, j⟩ : Σ _ : ℕ, Fin m) = p from Sigma.ext rfl (heq_of_eq hp2.symm)]
      exact (Finset.mem_filter.mp hp).1
    have hEj_m : ∀ j : Fin m, MeasurableSet (Ej j) := fun j =>
      MeasurableSet.biInter (Sj j).countable_toSet fun k hk =>
        (measurable_pi_apply k) (hsets ⟨k, j⟩ (hmem hk))
    have hEq : (⋂ p ∈ S, Y p.2 p.1 ⁻¹' sets p)
        = ⋂ j ∈ (Finset.univ : Finset (Fin m)), (fun ω k => Y j k ω) ⁻¹' Ej j := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Ej, Function.eval, Finset.mem_univ,
        forall_const]
      exact ⟨fun h j k hk => h ⟨k, j⟩ (hmem hk),
        fun h p hp => h p.2 p.1 (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)⟩
    rw [hEq, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hrows) Finset.univ fun j _ => hEj_m j]
    have hrow_eq : ∀ j : Fin m, P ((fun ω k => Y j k ω) ⁻¹' Ej j)
        = ∏ k ∈ Sj j, P (Y j k ⁻¹' sets ⟨k, j⟩) := fun j => by
      have hpre : (fun ω k => Y j k ω) ⁻¹' Ej j = ⋂ k ∈ Sj j, Y j k ⁻¹' sets ⟨k, j⟩ := by
        ext ω; simp [Ej]
      rw [hpre]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hrow j)) (Sj j) fun k hk =>
        hsets ⟨k, j⟩ (hmem hk)
    simp_rw [hrow_eq]
    rw [(Finset.prod_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (Fin m)))
      (g := Sigma.snd) (fun _ _ => Finset.mem_univ _) (fun p => P (Y p.2 p.1 ⁻¹' sets p))).symm]
    refine Finset.prod_congr rfl fun j _ =>
      Finset.prod_nbij (fun k => (⟨k, j⟩ : Σ _ : ℕ, Fin m))
        (fun k hk => Finset.mem_filter.mpr ⟨hmem hk, rfl⟩)
        (fun _ _ _ _ hab => congrArg Sigma.fst hab)
        (fun p hp => ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
          Sigma.ext rfl (heq_of_eq (Finset.mem_filter.mp hp).2.symm)⟩)
        (fun _ _ => rfl)
  exact iIndepFun_blocks (X := fun (k : ℕ) (j : Fin m) => Y j k) (fun k j => hYm j k) h2d

private theorem iIndepFun_fin2_of_indepFun [IsProbabilityMeasure P] {α : Type*}
    [MeasurableSpace α] {f g : Ω → α} (h : IndepFun f g P) :
    iIndepFun (fun (i : Fin 2) => if i = 0 then f else g) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · have hS : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
    rw [hS, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    have hi : (⋂ i ∈ ({0, 1} : Finset (Fin 2)), (if i = 0 then f else g) ⁻¹' sets i)
        = f ⁻¹' sets 0 ∩ g ⁻¹' sets 1 := by ext ω; simp
    rw [hi]
    simpa using indepFun_iff_measure_inter_preimage_eq_mul.mp h (sets 0) (sets 1) (hsets 0 h0)
      (hsets 1 h1)
  · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
    rw [hS]; simp
  · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
    rw [hS]; simp
  · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
    rw [hS]; simp [measure_univ]

private theorem iIndepFun_pair_nat_bool [IsProbabilityMeasure P] {U : ℕ → Ω → ℕ}
    {V : ℕ → Ω → Bool} (hUm : ∀ k, AEMeasurable (U k) P) (hVm : ∀ k, AEMeasurable (V k) P)
    (hU : iIndepFun U P) (hV : iIndepFun V P)
    (hUV : IndepFun (fun ω k => U k ω) (fun ω k => V k ω) P) :
    iIndepFun (fun k ω => (U k ω, V k ω)) P := by
  let b2n : Bool → ℕ := fun b => if b then 1 else 0
  let Y : Fin 2 → ℕ → Ω → ℕ := fun i => if i = 0 then U else fun k ω => b2n (V k ω)
  have hYm : ∀ i k, AEMeasurable (Y i k) P := fun i k => by
    fin_cases i
    · exact hUm k
    · exact (measurable_of_countable b2n).comp_aemeasurable (hVm k)
  have hrow : ∀ i, iIndepFun (Y i) P := fun i => by
    fin_cases i
    · exact hU
    · exact hV.comp (fun _ => b2n) (fun _ => measurable_of_countable b2n)
  have hUV' : IndepFun (fun ω k => U k ω) (fun ω k => b2n (V k ω)) P :=
    hUV.comp measurable_id (measurable_pi_iff.mpr fun k =>
      (measurable_of_countable b2n).comp (measurable_pi_apply k))
  have hrows : iIndepFun (fun (i : Fin 2) ω k => Y i k ω) P :=
    (iIndepFun_fin2_of_indepFun hUV').congr fun i => Eventually.of_forall fun ω => by
      fin_cases i <;> rfl
  have hcols := iIndepFun_matrix_cols hYm hrow hrows
  refine (hcols.comp (fun _ v => (v 0, decide (v 1 = 1)))
    (fun _ => measurable_of_countable _)).congr fun k => Eventually.of_forall fun ω => ?_
  have h0 : Y 0 k ω = U k ω := rfl
  have h1 : Y 1 k ω = b2n (V k ω) := rfl
  simp only [Function.comp_apply, h0, h1, b2n, Prod.mk.injEq, true_and]
  cases V k ω <;> simp

private lemma measurable_cellWork_coord {m : ℕ} (W t₀ : ℝ) (k : ℕ) (j : Fin m) :
    Measurable fun f : Fin m → ℝ → ℝ => cellWork W t₀ k (f j) := by
  have h1 : Measurable fun f : Fin m → ℝ → ℝ => f j (t₀ + ((k + 1 : ℕ) : ℝ) * W) :=
    (measurable_pi_apply _).comp (measurable_pi_apply j)
  have h2 : Measurable fun f : Fin m → ℝ → ℝ => f j (t₀ + (k : ℝ) * W) :=
    (measurable_pi_apply _).comp (measurable_pi_apply j)
  exact h1.sub h2

/-- **Cell pairs `(mergedCellCeil, badPkt)` are mutually independent across cells `k : ℕ`**
(`iIndepFun_mergedCell_and_badPkt`): for any `m : ℕ` independent compound-Poisson `EpisodeProcess`es
and an independent `iIndepFun` sequence `badPkt`, the cell pairs are `iIndepFun`. -/
theorem iIndepFun_mergedCell_and_badPkt {m : ℕ} [IsProbabilityMeasure P] {W t₀ : ℝ} (hW : 0 ≤ W)
    {rate : Fin m → ℝ} {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ}
    (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, AEMeasurable (badPkt k) P)
    (hbad_ind : iIndepFun badPkt P)
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P) :
    iIndepFun (fun (k : ℕ) ω => (mergedCellCeil W t₀ k (fun j => X j ω), badPkt k ω)) P := by
  let Y : Fin m → ℕ → Ω → ℝ := fun j k ω => cellWork W t₀ k (X j ω)
  have hYm : ∀ j k, AEMeasurable (Y j k) P := fun j k =>
    ((hX j).aemeasurable_eval _).sub ((hX j).aemeasurable_eval _)
  have hrow : ∀ j, iIndepFun (Y j) P := fun j =>
    (hX j).increments.nat (t := fun k : ℕ => t₀ + (k : ℝ) * W) fun a b hab => by
      have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      nlinarith
  have hcell_m : Measurable fun (p : ℝ → ℝ) (k : ℕ) => cellWork W t₀ k p :=
    measurable_pi_iff.mpr fun k => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hcols := iIndepFun_matrix_cols hYm hrow
    (hproc_ind.comp (fun _ p k => cellWork W t₀ k p) (fun _ => hcell_m))
  have hceil_m : Measurable fun v : Fin m → ℝ => ⌈(∑ j : Fin m, v j) / W⌉₊ :=
    measurable_nat_ceil.comp
      ((Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j).div_const W)
  have hU_ind : iIndepFun (fun (k : ℕ) ω => mergedCellCeil W t₀ k (fun j => X j ω)) P :=
    hcols.comp (fun _ v => ⌈(∑ j : Fin m, v j) / W⌉₊) (fun _ => hceil_m)
  have hUm : ∀ k, AEMeasurable (fun ω => mergedCellCeil W t₀ k (fun j => X j ω)) P := fun k =>
    hceil_m.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j => hYm j k)
  have hmap_m : Measurable fun (f : Fin m → ℝ → ℝ) (k : ℕ) => mergedCellCeil W t₀ k f :=
    measurable_pi_iff.mpr fun k => hceil_m.comp (measurable_pi_iff.mpr fun j =>
      measurable_cellWork_coord W t₀ k j)
  exact iIndepFun_pair_nat_bool hUm hbad_m hU_ind hbad_ind
    (hbad_proc_ind.comp hmap_m measurable_id)

/-- Mutual independence of the slowed increments `slowCellIncr δ (mergedCellCeil ...) (badPkt k)`
across cells `k : ℕ`. -/
theorem iIndepFun_slowCellIncr {m : ℕ} [IsProbabilityMeasure P] {W t₀ δ : ℝ} (hW : 0 ≤ W)
    {rate : Fin m → ℝ} {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ}
    (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, AEMeasurable (badPkt k) P)
    (hbad_ind : iIndepFun badPkt P)
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P) :
    iIndepFun (fun (k : ℕ) ω =>
      slowCellIncr δ (mergedCellCeil W t₀ k (fun j => X j ω)) (badPkt k ω)) P :=
  (iIndepFun_mergedCell_and_badPkt hW hX hproc_ind hbad_m hbad_ind hbad_proc_ind).comp
    (fun _ p => slowCellIncr δ p.1 p.2) (fun _ => measurable_of_countable _)

/-- Mutual independence of the bumped slowed increments
`slowCellIncr δ (mergedCellCeilStrict ...) (badPkt k)` across cells `k : ℕ`. -/
theorem iIndepFun_slowCellIncr_strict {m : ℕ} [IsProbabilityMeasure P] {W t₀ δ : ℝ} (hW : 0 ≤ W)
    {rate : Fin m → ℝ} {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ}
    (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, AEMeasurable (badPkt k) P)
    (hbad_ind : iIndepFun badPkt P)
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P) :
    iIndepFun (fun (k : ℕ) ω =>
      slowCellIncr δ (mergedCellCeilStrict W t₀ k (fun j => X j ω)) (badPkt k ω)) P :=
  (iIndepFun_mergedCell_and_badPkt hW hX hproc_ind hbad_m hbad_ind hbad_proc_ind).comp
    (fun _ p => slowCellIncr δ (cellCeilBump 1 p.1) p.2) (fun _ => measurable_of_countable _)

private theorem lintegral_exp_mergedCellWork_le {m : ℕ} [IsProbabilityMeasure P] {W t₀ α : ℝ}
    (hW : 0 < W) {rate M : Fin m → ℝ} {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ}
    (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub : ∀ j, SubExpLaw (law j) (α / W) (M j)) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α * ((∑ j : Fin m, cellWork W t₀ k (X j ω)) / W))) ∂P
      ≤ ENNReal.ofReal (mergedCellMgfProd rate M W) := by
  let Δ : Fin m → Ω → ℝ := fun j ω => cellWork W t₀ k (X j ω)
  have hΔ_law : ∀ j : Fin m,
      HasLaw (Δ j) (GenerativeWorld.pauseLaw (Real.toNNReal (rate j * W)) (law j)) P :=
    fun j => by
      have hle : t₀ + (k : ℝ) * W ≤ t₀ + ((k + 1 : ℕ) : ℝ) * W := by push_cast; nlinarith
      have hdiff : t₀ + ((k + 1 : ℕ) : ℝ) * W - (t₀ + (k : ℝ) * W) = W := by push_cast; ring
      simpa only [Δ, cellWork, hdiff] using (hX j).law _ _ hle
  have hΔ_ind : iIndepFun Δ P := hproc_ind.comp (fun _ p => cellWork W t₀ k p)
    (fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
  let E : Fin m → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal (Real.exp ((α / W) * Δ j ω))
  have hφ : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp ((α / W) * x)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.const_mul (α / W)).exp
  have hE_le : ∀ j : Fin m, ∫⁻ ω, E j ω ∂P ≤ ENNReal.ofReal (Real.exp (rate j * W * (M j - 1))) :=
    fun j => by
      rw [← lintegral_map' hφ.aemeasurable (hΔ_law j).aemeasurable, (hΔ_law j).map_eq]
      have hbound := pauseLaw_lintegral_exp_le (Real.toNNReal (rate j * W)) (hSub j)
      rwa [Real.coe_toNNReal _ (mul_nonneg (hX j).rate_nonneg hW.le)] at hbound
  have hprod_eq : ∀ ω, ENNReal.ofReal (Real.exp (α * ((∑ j : Fin m, Δ j ω) / W)))
      = ∏ j : Fin m, E j ω := fun ω => by
    rw [show α * ((∑ j : Fin m, Δ j ω) / W) = ∑ j : Fin m, (α / W) * Δ j ω by
      rw [← Finset.mul_sum]; ring, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (α * ((∑ j : Fin m, Δ j ω) / W))) ∂P
      = ∫⁻ ω, ∏ j : Fin m, E j ω ∂P := lintegral_congr hprod_eq
    _ = ∏ j : Fin m, ∫⁻ ω, E j ω ∂P := lintegral_finset_prod_of_iIndepFun
        (fun j => hφ.comp_aemeasurable (hΔ_law j).aemeasurable)
        (hΔ_ind.comp (fun _ x => ENNReal.ofReal (Real.exp ((α / W) * x))) (fun _ => hφ)) Finset.univ
    _ ≤ ∏ j : Fin m, ENNReal.ofReal (Real.exp (rate j * W * (M j - 1))) :=
        Finset.prod_le_prod fun j _ => hE_le j
    _ = ENNReal.ofReal (mergedCellMgfProd rate M W) :=
        (ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le).symm

private theorem quietCell_measure_ge {m : ℕ} [IsProbabilityMeasure P] {W t₀ pBad : ℝ}
    (hW : 0 < W) {rate : Fin m → ℝ} {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ}
    (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P)
    (hpBad0 : 0 ≤ pBad)
    (hbad_prob : ∀ k, P {ω | badPkt k ω = true} ≤ ENNReal.ofReal pBad) (k : ℕ) :
    ENNReal.ofReal (quietCellProb rate W pBad)
      ≤ P {ω | mergedCellCeil W t₀ k (fun j => X j ω) = 0 ∧ badPkt k ω = false} := by
  let Δ : Fin m → Ω → ℝ := fun j ω => cellWork W t₀ k (X j ω)
  have hΔ_law : ∀ j : Fin m,
      HasLaw (Δ j) (GenerativeWorld.pauseLaw (Real.toNNReal (rate j * W)) (law j)) P :=
    fun j => by
      have hle : t₀ + (k : ℝ) * W ≤ t₀ + ((k + 1 : ℕ) : ℝ) * W := by push_cast; nlinarith
      have hdiff : t₀ + ((k + 1 : ℕ) : ℝ) * W - (t₀ + (k : ℝ) * W) = W := by push_cast; ring
      simpa only [Δ, cellWork, hdiff] using (hX j).law _ _ hle
  have hΔ_ind : iIndepFun Δ P := hproc_ind.comp (fun _ p => cellWork W t₀ k p)
    (fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
  let S1 : Set (Fin m → ℝ → ℝ) :=
    ⋂ j : Fin m, (fun f : Fin m → ℝ → ℝ => cellWork W t₀ k (f j)) ⁻¹' {0}
  let S2 : Set (ℕ → Bool) := (fun b : ℕ → Bool => b k) ⁻¹' {false}
  have hS1_m : MeasurableSet S1 := MeasurableSet.iInter fun j =>
    (measurable_cellWork_coord W t₀ k j) (measurableSet_singleton 0)
  have hS2_m : MeasurableSet S2 := (measurable_pi_apply k) (measurableSet_singleton false)
  have hQ_eq : {ω | mergedCellCeil W t₀ k (fun j => X j ω) = 0 ∧ badPkt k ω = false}
      = ((fun ω j => X j ω) ⁻¹' S1) ∩ ((fun ω n => badPkt n ω) ⁻¹' S2) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Set.mem_singleton_iff, S1, S2]
    change (mergedCellCeil W t₀ k (fun j => X j ω) = 0 ∧ badPkt k ω = false) ↔ _
    refine and_congr_left fun _ => ⟨fun hA j => sub_eq_zero.mpr
      (cellWork_eq_zero_of_mergedCellCeil_eq_zero hW (fun i => (hX i).monotone ω) hA j),
      fun hall => by
        simp only [mergedCellCeil, Finset.sum_eq_zero fun j _ => hall j, zero_div, Nat.ceil_zero]⟩
  rw [hQ_eq, indepFun_iff_measure_inter_preimage_eq_mul.mp hbad_proc_ind S1 S2 hS1_m hS2_m]
  have hP1 : ENNReal.ofReal (∏ j : Fin m, Real.exp (-(rate j * W)))
      ≤ P ((fun ω j => X j ω) ⁻¹' S1) := by
    have hpre : (fun ω j => X j ω) ⁻¹' S1 = ⋂ j ∈ (Finset.univ : Finset (Fin m)), Δ j ⁻¹' {0} := by
      ext ω; simp [S1, Δ]
    rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hΔ_ind) Finset.univ
      (fun _ _ => measurableSet_singleton 0),
      ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le]
    refine Finset.prod_le_prod fun j _ => ?_
    rw [← Measure.map_apply_of_aemeasurable (hΔ_law j).aemeasurable (measurableSet_singleton 0),
      (hΔ_law j).map_eq]
    have h0 := exp_neg_le_pauseLaw_singleton_zero (Real.toNNReal (rate j * W)) (law j)
    rwa [Real.coe_toNNReal _ (mul_nonneg (hX j).rate_nonneg hW.le)] at h0
  have hP2 : ENNReal.ofReal (1 - pBad) ≤ P ((fun ω n => badPkt n ω) ⁻¹' S2) := by
    have hcompl : (fun ω n => badPkt n ω) ⁻¹' S2 = {ω | badPkt k ω = true}ᶜ := by ext ω; simp [S2]
    have hbm : MeasurableSet {ω | badPkt k ω = true} := (hbad_m k) (measurableSet_singleton true)
    rw [hcompl, prob_compl_eq_one_sub hbm, ENNReal.ofReal_sub 1 hpBad0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left (hbad_prob k) 1
  unfold quietCellProb
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)]
  exact mul_le_mul' hP1 hP2

private theorem lintegral_exp_slowCellIncr_core [IsProbabilityMeasure P] {α δ q M_prod c : ℝ}
    (hc : -α * (1 - δ) ≤ c) (hq0 : 0 ≤ q) (hM0 : 0 ≤ M_prod) {Y : Ω → ℝ} {Q : Set Ω}
    {X_inc : Ω → ℝ} (hYm : AEMeasurable Y P) (hQm : MeasurableSet Q) (hXm : AEMeasurable X_inc P)
    (hpt : ∀ ω, Real.exp (α * X_inc ω)
      ≤ Real.exp c * Real.exp (α * Y ω) - (Real.exp c - Real.exp (-α * (1 - δ)))
          * Q.indicator (1 : Ω → ℝ) ω)
    (hY_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (α * Y ω)) ∂P ≤ ENNReal.ofReal M_prod)
    (hQ_ge : ENNReal.ofReal q ≤ P Q) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α * X_inc ω)) ∂P
      ≤ ENNReal.ofReal (Real.exp (-α * (1 - δ)) * q + Real.exp c * (M_prod - q)) := by
  have hY_exp_m : AEMeasurable (fun ω => Real.exp (α * Y ω)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable hYm
  have hY_int : Integrable (fun ω => Real.exp (α * Y ω)) P :=
    ⟨hY_exp_m.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact lt_of_le_of_lt hY_mgf ENNReal.ofReal_lt_top⟩
  have hY_le : ∫ ω, Real.exp (α * Y ω) ∂P ≤ M_prod := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      hY_exp_m.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM0 hY_mgf
  have hQ_int : Integrable (Q.indicator (1 : Ω → ℝ)) P := (integrable_const 1).indicator hQm
  have hQ_real : q ≤ P.real Q := by
    have := ENNReal.toReal_mono (measure_ne_top P Q) hQ_ge
    rwa [ENNReal.toReal_ofReal hq0] at this
  have hdiff0 : 0 ≤ Real.exp c - Real.exp (-α * (1 - δ)) := sub_nonneg.mpr (Real.exp_le_exp.mpr hc)
  have hX_exp_m : AEMeasurable (fun ω => Real.exp (α * X_inc ω)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable hXm
  have hX_int : Integrable (fun ω => Real.exp (α * X_inc ω)) P := by
    refine (hY_int.const_mul (Real.exp c)).mono' hX_exp_m.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    nlinarith [hpt ω, hdiff0, (indicator_one_mem_Icc Q ω).1]
  have hint_le : ∫ ω, Real.exp (α * X_inc ω) ∂P
      ≤ Real.exp (-α * (1 - δ)) * q + Real.exp c * (M_prod - q) := by
    calc ∫ ω, Real.exp (α * X_inc ω) ∂P
        ≤ ∫ ω, (Real.exp c * Real.exp (α * Y ω)
            - (Real.exp c - Real.exp (-α * (1 - δ))) * Q.indicator (1 : Ω → ℝ) ω) ∂P :=
          integral_mono hX_int ((hY_int.const_mul _).sub (hQ_int.const_mul _)) hpt
      _ = Real.exp c * (∫ ω, Real.exp (α * Y ω) ∂P)
            - (Real.exp c - Real.exp (-α * (1 - δ))) * P.real Q := by
          rw [integral_sub (hY_int.const_mul _) (hQ_int.const_mul _),
            integral_const_mul, integral_const_mul, integral_indicator_one hQm]
      _ ≤ Real.exp c * M_prod - (Real.exp c - Real.exp (-α * (1 - δ))) * q := by
          nlinarith [Real.exp_pos c, hY_le, hQ_real, hdiff0]
      _ = Real.exp (-α * (1 - δ)) * q + Real.exp c * (M_prod - q) := by ring
  rw [← ofReal_integral_eq_lintegral_ofReal hX_int (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hint_le

private theorem lintegral_exp_slowCellIncr_bump_le {m : ℕ} [IsProbabilityMeasure P]
    {W t₀ α δ pBad : ℝ} (hW : 0 < W) (hα : 0 < α) (bump : ℕ) {rate M : Fin m → ℝ}
    {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ}
    (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hX_meas : ∀ j t, Measurable fun ω => X j ω t)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub : ∀ j, SubExpLaw (law j) (α / W) (M j))
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P)
    (hpBad0 : 0 ≤ pBad) (hpBad1 : pBad ≤ 1)
    (hbad_prob : ∀ k, P {ω | badPkt k ω = true} ≤ ENNReal.ofReal pBad) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α * slowCellIncr δ
        (cellCeilBump bump (mergedCellCeil W t₀ k (fun j => X j ω))) (badPkt k ω))) ∂P
      ≤ ENNReal.ofReal (Real.exp (-α * (1 - δ)) * quietCellProb rate W pBad
          + Real.exp (α * ((bump : ℝ) + δ))
              * (mergedCellMgfProd rate M W - quietCellProb rate W pBad)) := by
  set Y : Ω → ℝ := fun ω => (∑ j : Fin m, cellWork W t₀ k (X j ω)) / W
  set A : Ω → ℕ := fun ω => mergedCellCeil W t₀ k (fun j => X j ω)
  set Q : Set Ω := {ω | A ω = 0 ∧ badPkt k ω = false}
  have hYm : Measurable Y :=
    (Finset.measurable_sum Finset.univ fun j _ => (hX_meas j _).sub (hX_meas j _)).div_const W
  have hAm : Measurable A := measurable_nat_ceil.comp hYm
  have hQm : MeasurableSet Q :=
    (hAm (measurableSet_singleton 0)).inter ((hbad_m k) (measurableSet_singleton false))
  have hXm : Measurable fun ω => slowCellIncr δ (cellCeilBump bump (A ω)) (badPkt k ω) :=
    (measurable_of_countable fun p : ℕ × Bool =>
      slowCellIncr δ (cellCeilBump bump p.1) p.2).comp (hAm.prodMk (hbad_m k))
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => div_nonneg (Finset.sum_nonneg fun j _ =>
    sub_nonneg.mpr ((hX j).monotone ω (by push_cast; nlinarith))) hW.le
  have hb0 : (0 : ℝ) ≤ (bump : ℝ) := Nat.cast_nonneg bump
  refine lintegral_exp_slowCellIncr_core (by nlinarith)
    (mul_nonneg (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) (by linarith))
    (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) hYm.aemeasurable hQm hXm.aemeasurable
    (fun ω => ?_) (lintegral_exp_mergedCellWork_le hW hX hproc_ind hSub k)
    (quietCell_measure_ge hW hX hproc_ind hbad_m hbad_proc_ind hpBad0 hbad_prob k)
  have hA_eq : mergedCellCeil W t₀ k (fun j => X j ω) = A ω := rfl
  rw [hA_eq]
  by_cases hQ : ω ∈ Q
  · obtain ⟨hA0, hb_f⟩ := hQ
    have hY_eq0 : Y ω = 0 := le_antisymm (Nat.ceil_eq_zero.mp hA0) (hY0 ω)
    rw [Set.indicator_of_mem (show ω ∈ Q from ⟨hA0, hb_f⟩), Pi.one_apply, mul_one, hY_eq0,
      mul_zero, Real.exp_zero, mul_one]
    simp only [cellCeilBump, hA0, ↓reduceIte, slowCellIncr, hb_f, Bool.not_false, and_self]
    rw [show α * -(1 - δ) = -α * (1 - δ) by ring]; linarith
  · rw [Set.indicator_of_notMem hQ, mul_zero, sub_zero, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rcases Nat.eq_zero_or_pos (A ω) with hA0 | hApos
    · have hb_t : badPkt k ω = true := by
        cases hb : badPkt k ω
        · exact absurd ⟨hA0, hb⟩ hQ
        · rfl
      simp only [cellCeilBump, hA0, ↓reduceIte, slowCellIncr, hb_t, Bool.not_true,
        Bool.false_eq_true, and_false, Nat.cast_zero, max_eq_right zero_le_one]
      nlinarith [hY0 ω, hb0]
    · have hceil : (A ω : ℝ) < Y ω + 1 := Nat.ceil_lt_add_one (hY0 ω)
      have hne : A ω ≠ 0 := hApos.ne'
      have hge1 : (1 : ℝ) ≤ ((A ω + bump : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ A ω + bump)
      have hne2 : A ω + bump ≠ 0 := by omega
      simp only [cellCeilBump, hne, ↓reduceIte, slowCellIncr, hne2, false_and, max_eq_left hge1]
      push_cast; nlinarith

/-- **Closed-form MGF bound for `slowCellIncr` with tight ceiling arrivals**
(`lintegral_exp_slowCellIncr_le`): bounds `∫⁻ ofReal (exp (α * slowCellIncr δ A bad))` by
`ofReal (slowCellMgfBound α δ q M_prod)`. -/
theorem lintegral_exp_slowCellIncr_le {m : ℕ} [IsProbabilityMeasure P] {W t₀ α δ pBad : ℝ}
    (hW : 0 < W) (hα : 0 < α) {rate M : Fin m → ℝ} {law : Fin m → Measure ℝ}
    {X : Fin m → Ω → ℝ → ℝ} (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hX_meas : ∀ j t, Measurable fun ω => X j ω t)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub : ∀ j, SubExpLaw (law j) (α / W) (M j))
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P)
    (hpBad0 : 0 ≤ pBad) (hpBad1 : pBad ≤ 1)
    (hbad_prob : ∀ k, P {ω | badPkt k ω = true} ≤ ENNReal.ofReal pBad) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α * slowCellIncr δ
        (mergedCellCeil W t₀ k (fun j => X j ω)) (badPkt k ω))) ∂P
      ≤ ENNReal.ofReal (slowCellMgfBound α δ (quietCellProb rate W pBad)
          (mergedCellMgfProd rate M W)) := by
  have h := lintegral_exp_slowCellIncr_bump_le (t₀ := t₀) (δ := δ) hW hα 0 hX hX_meas hproc_ind
    hSub hbad_m hbad_proc_ind hpBad0 hpBad1 hbad_prob k
  have h0 : ∀ a : ℕ, cellCeilBump 0 a = a := fun a => by
    unfold cellCeilBump; split_ifs with ha <;> [exact ha.symm; omega]
  simpa only [h0, Nat.cast_zero, zero_add, slowCellMgfBound] using h

/-- **Closed-form MGF bound for `slowCellIncr` with bumped arrivals `mergedCellCeilStrict`**
(`lintegral_exp_slowCellIncr_strict_le`): bounds `∫⁻ ofReal (exp (α * slowCellIncr δ A_strict bad))`
by `ofReal (slowCellMgfBoundStrict α δ q M_prod)`. -/
theorem lintegral_exp_slowCellIncr_strict_le {m : ℕ} [IsProbabilityMeasure P] {W t₀ α δ pBad : ℝ}
    (hW : 0 < W) (hα : 0 < α) {rate M : Fin m → ℝ} {law : Fin m → Measure ℝ}
    {X : Fin m → Ω → ℝ → ℝ} (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hX_meas : ∀ j t, Measurable fun ω => X j ω t)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub : ∀ j, SubExpLaw (law j) (α / W) (M j))
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P)
    (hpBad0 : 0 ≤ pBad) (hpBad1 : pBad ≤ 1)
    (hbad_prob : ∀ k, P {ω | badPkt k ω = true} ≤ ENNReal.ofReal pBad) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α * slowCellIncr δ
        (mergedCellCeilStrict W t₀ k (fun j => X j ω)) (badPkt k ω))) ∂P
      ≤ ENNReal.ofReal (slowCellMgfBoundStrict α δ (quietCellProb rate W pBad)
          (mergedCellMgfProd rate M W)) := by
  simpa only [cellCeilBump, mergedCellCeilStrict, Nat.cast_one, slowCellMgfBoundStrict] using
    lintegral_exp_slowCellIncr_bump_le hW hα 1 hX hX_meas hproc_ind hSub hbad_m hbad_proc_ind
      hpBad0 hpBad1 hbad_prob k

private theorem quietCellProb_le_one {m : ℕ} {rate : Fin m → ℝ} {W pBad : ℝ} (hW : 0 ≤ W)
    (hr : ∀ j, 0 ≤ rate j) (hp0 : 0 ≤ pBad) : quietCellProb rate W pBad ≤ 1 := by
  unfold quietCellProb
  have hprod : ∏ j : Fin m, Real.exp (-(rate j * W)) ≤ 1 := by
    calc ∏ j : Fin m, Real.exp (-(rate j * W))
        ≤ ∏ _j : Fin m, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          fun j _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hr j) hW))
      _ = 1 := by simp
  have hprod0 : 0 ≤ ∏ j : Fin m, Real.exp (-(rate j * W)) :=
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  nlinarith

private theorem quietCellProb_le_mergedCellMgfProd {m : ℕ} {rate M : Fin m → ℝ} {W pBad : ℝ}
    (hW : 0 ≤ W) (hr : ∀ j, 0 ≤ rate j) (hM : ∀ j, 1 ≤ M j) (hp0 : 0 ≤ pBad) :
    quietCellProb rate W pBad ≤ mergedCellMgfProd rate M W := by
  have h1 : 1 ≤ mergedCellMgfProd rate M W := by
    calc (1 : ℝ) = ∏ _j : Fin m, (1 : ℝ) := by simp
      _ ≤ ∏ j : Fin m, Real.exp (rate j * W * (M j - 1)) :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ =>
          Real.one_le_exp (mul_nonneg (mul_nonneg (hr j) hW) (sub_nonneg.mpr (hM j)))
  exact (quietCellProb_le_one hW hr hp0).trans h1

private theorem integral_slowCellIncr_neg_of_mgf_lt_one [IsProbabilityMeasure P] {α ρ δ : ℝ}
    (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {A : Ω → ℕ} {bad : Ω → Bool}
    (hAm : Measurable A) (hbm : Measurable bad)
    (hmgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (α * slowCellIncr δ (A ω) (bad ω))) ∂P
      ≤ ENNReal.ofReal ρ) :
    Integrable (fun ω => slowCellIncr δ (A ω) (bad ω)) P
      ∧ ∫ ω, slowCellIncr δ (A ω) (bad ω) ∂P < 0 := by
  let X_inc : Ω → ℝ := fun ω => slowCellIncr δ (A ω) (bad ω)
  have hXm : Measurable X_inc := (measurable_of_countable fun p : ℕ × Bool =>
    slowCellIncr δ p.1 p.2).comp (hAm.prodMk hbm)
  have hExp := integrable_and_integral_le_of_lintegral ((hXm.const_mul α).exp)
    (fun _ => (Real.exp_pos _).le) hρ0 hmgf
  have hlo : ∀ ω, -(1 - δ) ≤ X_inc ω := fun ω => by
    dsimp only [X_inc, slowCellIncr]
    split_ifs <;> [exact le_rfl; linarith [le_max_right (A ω : ℝ) 1]]
  have hInt : Integrable X_inc P := by
    refine ((integrable_const (|1 - δ|)).add ((hExp.1.add (integrable_const 1)).div_const α)).mono'
      hXm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hupper : X_inc ω ≤ (Real.exp (α * X_inc ω) + 1) / α := by
      rw [le_div_iff₀ hα]; linarith [Real.add_one_le_exp (α * X_inc ω)]
    have habs : -|1 - δ| ≤ -(1 - δ) := by linarith [neg_abs_le (1 - δ), le_abs_self (1 - δ)]
    have hpos : 0 ≤ (Real.exp (α * X_inc ω) + 1) / α := by positivity
    simp only [Pi.add_apply]
    exact ⟨by linarith [hlo ω], by linarith [abs_nonneg (1 - δ)]⟩
  refine ⟨hInt, ?_⟩
  have h1 : 1 + α * ∫ ω, X_inc ω ∂P ≤ ρ := by
    calc 1 + α * ∫ ω, X_inc ω ∂P
        = ∫ ω, (1 + α * X_inc ω) ∂P := by
          rw [integral_add (integrable_const 1) (hInt.const_mul α), integral_const,
            probReal_univ, one_smul, integral_const_mul]
      _ ≤ ∫ ω, Real.exp (α * X_inc ω) ∂P :=
          integral_mono ((integrable_const 1).add (hInt.const_mul α)) hExp.1
            (fun ω => by linarith [Real.add_one_le_exp (α * X_inc ω)])
      _ ≤ ρ := hExp.2
  nlinarith

/-- **Explicit closed-form `α` MGF evaluator (`norm_num`-friendly)**
(`slowCellIncr_mgf_lt_one_of_explicit`): given explicit `α > 0` and MGF bounds `M₁` at `α / W` and
`M₂` at `2 * α / W` such that `slowCellMgfBound α δ q M_prod₁ < 1` and
`slowCellMgfBound (2 * α) δ q M_prod₂ < 1`, concludes both `∫⁻ exp (α * X) ≤ ofReal ρ₁ < 1`,
`∫⁻ exp (2 * α * X) ≤ ofReal ρ₂ < 1`, and `∫ X < 0` with zero existential quantifiers. -/
theorem slowCellIncr_mgf_lt_one_of_explicit {m : ℕ} [IsProbabilityMeasure P] {W t₀ α δ pBad : ℝ}
    (hW : 0 < W) (hα : 0 < α) {rate M₁ M₂ : Fin m → ℝ} {law : Fin m → Measure ℝ}
    {X : Fin m → Ω → ℝ → ℝ} (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hX_meas : ∀ j t, Measurable fun ω => X j ω t)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub₁ : ∀ j, SubExpLaw (law j) (α / W) (M₁ j))
    (hSub₂ : ∀ j, SubExpLaw (law j) (2 * α / W) (M₂ j))
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P)
    (hpBad0 : 0 ≤ pBad) (hpBad1 : pBad ≤ 1)
    (hbad_prob : ∀ k, P {ω | badPkt k ω = true} ≤ ENNReal.ofReal pBad)
    (hlt₁ : slowCellMgfBound α δ (quietCellProb rate W pBad) (mergedCellMgfProd rate M₁ W) < 1)
    (hlt₂ : slowCellMgfBound (2 * α) δ (quietCellProb rate W pBad)
      (mergedCellMgfProd rate M₂ W) < 1) :
    let q := quietCellProb rate W pBad
    let ρ₁ := slowCellMgfBound α δ q (mergedCellMgfProd rate M₁ W)
    let ρ₂ := slowCellMgfBound (2 * α) δ q (mergedCellMgfProd rate M₂ W)
    0 ≤ ρ₁ ∧ ρ₁ < 1 ∧ 0 ≤ ρ₂ ∧ ρ₂ < 1
      ∧ (∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (α * slowCellIncr δ
            (mergedCellCeil W t₀ k (fun j => X j ω)) (badPkt k ω))) ∂P ≤ ENNReal.ofReal ρ₁)
      ∧ (∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * α * slowCellIncr δ
            (mergedCellCeil W t₀ k (fun j => X j ω)) (badPkt k ω))) ∂P ≤ ENNReal.ofReal ρ₂)
      ∧ (∀ k, ∫ ω, slowCellIncr δ (mergedCellCeil W t₀ k (fun j => X j ω)) (badPkt k ω) ∂P < 0) :=
  by
  have hq0 : 0 ≤ quietCellProb rate W pBad :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by linarith)
  have hρ₁0 : 0 ≤ slowCellMgfBound α δ (quietCellProb rate W pBad) (mergedCellMgfProd rate M₁ W) :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le hq0) (mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (quietCellProb_le_mergedCellMgfProd hW.le (fun j => (hX j).rate_nonneg)
        (fun j => (hSub₁ j).one_le_M) hpBad0)))
  have hρ₂0 : 0 ≤ slowCellMgfBound (2 * α) δ (quietCellProb rate W pBad)
      (mergedCellMgfProd rate M₂ W) :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le hq0) (mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (quietCellProb_le_mergedCellMgfProd hW.le (fun j => (hX j).rate_nonneg)
        (fun j => (hSub₂ j).one_le_M) hpBad0)))
  have h1 := fun k => lintegral_exp_slowCellIncr_le hW hα hX hX_meas hproc_ind hSub₁ hbad_m
    hbad_proc_ind hpBad0 hpBad1 hbad_prob (t₀ := t₀) (δ := δ) k
  have h2 := fun k => lintegral_exp_slowCellIncr_le hW (by linarith) hX hX_meas hproc_ind hSub₂
    hbad_m hbad_proc_ind hpBad0 hpBad1 hbad_prob (t₀ := t₀) (δ := δ) k
  refine ⟨hρ₁0, hlt₁, hρ₂0, hlt₂, h1, h2, fun k => ?_⟩
  have hAm : Measurable fun ω => mergedCellCeil W t₀ k (fun j => X j ω) :=
    measurable_nat_ceil.comp ((Finset.measurable_sum Finset.univ fun j _ =>
      (hX_meas j _).sub (hX_meas j _)).div_const W)
  exact (integral_slowCellIncr_neg_of_mgf_lt_one hα hρ₁0 hlt₁ hAm (hbad_m k) (h1 k)).2

/-- **Explicit closed-form `α` MGF evaluator for bumped arrivals `mergedCellCeilStrict`**
(`slowCellIncr_strict_mgf_lt_one_of_explicit`). -/
theorem slowCellIncr_strict_mgf_lt_one_of_explicit {m : ℕ} [IsProbabilityMeasure P]
    {W t₀ α δ pBad : ℝ} (hW : 0 < W) (hα : 0 < α) {rate M₁ M₂ : Fin m → ℝ}
    {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ}
    (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hX_meas : ∀ j t, Measurable fun ω => X j ω t)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub₁ : ∀ j, SubExpLaw (law j) (α / W) (M₁ j))
    (hSub₂ : ∀ j, SubExpLaw (law j) (2 * α / W) (M₂ j))
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P)
    (hpBad0 : 0 ≤ pBad) (hpBad1 : pBad ≤ 1)
    (hbad_prob : ∀ k, P {ω | badPkt k ω = true} ≤ ENNReal.ofReal pBad)
    (hlt₁ : slowCellMgfBoundStrict α δ (quietCellProb rate W pBad)
      (mergedCellMgfProd rate M₁ W) < 1)
    (hlt₂ : slowCellMgfBoundStrict (2 * α) δ (quietCellProb rate W pBad)
      (mergedCellMgfProd rate M₂ W) < 1) :
    let q := quietCellProb rate W pBad
    let ρ₁ := slowCellMgfBoundStrict α δ q (mergedCellMgfProd rate M₁ W)
    let ρ₂ := slowCellMgfBoundStrict (2 * α) δ q (mergedCellMgfProd rate M₂ W)
    0 ≤ ρ₁ ∧ ρ₁ < 1 ∧ 0 ≤ ρ₂ ∧ ρ₂ < 1
      ∧ (∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (α * slowCellIncr δ
            (mergedCellCeilStrict W t₀ k (fun j => X j ω)) (badPkt k ω))) ∂P ≤ ENNReal.ofReal ρ₁)
      ∧ (∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * α * slowCellIncr δ
            (mergedCellCeilStrict W t₀ k (fun j => X j ω)) (badPkt k ω))) ∂P ≤ ENNReal.ofReal ρ₂)
      ∧ (∀ k, ∫ ω, slowCellIncr δ
            (mergedCellCeilStrict W t₀ k (fun j => X j ω)) (badPkt k ω) ∂P < 0) := by
  have hq0 : 0 ≤ quietCellProb rate W pBad :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by linarith)
  have hρ₁0 : 0 ≤ slowCellMgfBoundStrict α δ (quietCellProb rate W pBad)
      (mergedCellMgfProd rate M₁ W) :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le hq0) (mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (quietCellProb_le_mergedCellMgfProd hW.le (fun j => (hX j).rate_nonneg)
        (fun j => (hSub₁ j).one_le_M) hpBad0)))
  have hρ₂0 : 0 ≤ slowCellMgfBoundStrict (2 * α) δ (quietCellProb rate W pBad)
      (mergedCellMgfProd rate M₂ W) :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le hq0) (mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (quietCellProb_le_mergedCellMgfProd hW.le (fun j => (hX j).rate_nonneg)
        (fun j => (hSub₂ j).one_le_M) hpBad0)))
  have h1 := fun k => lintegral_exp_slowCellIncr_strict_le hW hα hX hX_meas hproc_ind hSub₁ hbad_m
    hbad_proc_ind hpBad0 hpBad1 hbad_prob (t₀ := t₀) (δ := δ) k
  have h2 := fun k => lintegral_exp_slowCellIncr_strict_le hW (by linarith) hX hX_meas hproc_ind
    hSub₂ hbad_m hbad_proc_ind hpBad0 hpBad1 hbad_prob (t₀ := t₀) (δ := δ) k
  refine ⟨hρ₁0, hlt₁, hρ₂0, hlt₂, h1, h2, fun k => ?_⟩
  have hAm : Measurable fun ω => mergedCellCeilStrict W t₀ k (fun j => X j ω) :=
    (measurable_of_countable fun a : ℕ => cellCeilBump 1 a).comp
      (measurable_nat_ceil.comp ((Finset.measurable_sum Finset.univ fun j _ =>
        (hX_meas j _).sub (hX_meas j _)).div_const W))
  exact (integral_slowCellIncr_neg_of_mgf_lt_one hα hρ₁0 hlt₁ hAm (hbad_m k) (h1 k)).2

private theorem exp_mul_le_linear_add_sq_tail {c v : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hv : 0 ≤ v) :
    Real.exp (c * v) ≤ 1 + c * v + c ^ 2 * (Real.exp v - 1 - v) := by
  have hsum : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := fun x => by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hsplit : ∀ x : ℝ, Real.exp x = 1 + x
      + ∑' n : ℕ, x ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) := fun x => by
    have hs := hsum x
    have h1 := hs.summable.tsum_eq_zero_add
    have h2 := (hs.summable.comp_injective Nat.succ_injective).tsum_eq_zero_add
    simp only [Function.comp_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one] at h1 h2
    rw [← hs.tsum_eq, h1, h2, add_assoc]
  rw [hsplit (c * v), hsplit v, show 1 + v + (∑' n : ℕ, v ^ (n + 2)
      / (((n + 2).factorial : ℕ) : ℝ)) - 1 - v
      = ∑' n : ℕ, v ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) by ring, ← tsum_mul_left]
  refine add_le_add le_rfl (Summable.tsum_le_tsum (fun n => ?_)
    ((hsum (c * v)).summable.comp_injective fun _ _ h => by omega)
    (((hsum v).summable.comp_injective fun _ _ h => by omega).mul_left (c ^ 2)))
  rw [mul_pow, show c ^ (n + 2) * v ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ)
      = c ^ 2 * (c ^ n * (v ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ))) by ring]
  have hcn : c ^ n ≤ 1 := pow_le_one₀ hc0 hc1
  have hfac : (0 : ℝ) ≤ v ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg c)

private theorem exp_neg_le_one_sub_add_half_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hq : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by linarith [Real.quadratic_le_exp_of_nonneg hy]
  have hpos2 : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  have hmul : 1 ≤ Real.exp y * (1 - y + y ^ 2 / 2) := by
    nlinarith [sq_nonneg (y ^ 2)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos y), mul_comm]
  exact hmul

private theorem exp_le_one_add_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := exp_mul_le_linear_add_sq_tail hu0 hu1 zero_le_one
  rw [mul_one] at h
  nlinarith [Real.exp_one_lt_d9, sq_nonneg u]

private theorem subExpLaw_quad_mgf {μ : Measure ℝ} {θ₀ M₀ t : ℝ} (hμ : SubExpLaw μ θ₀ M₀)
    (ht0 : 0 < t) (ht : t ≤ θ₀) :
    SubExpLaw μ t (1 + t * (∫ x, x ∂μ) + (M₀ / θ₀ ^ 2) * t ^ 2) := by
  have : IsProbabilityMeasure μ := hμ.prob
  have hmean_int : Integrable (fun x : ℝ => x) μ := subExpLaw_integrable_id hμ
  have hsub := hμ.mono_theta ht0 ht
  refine ⟨hμ.prob, hμ.nonneg, ht0, hsub.integrable, ?_⟩
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [Set.Iio] using hμ.nonneg
  have h12 : Integrable (fun x : ℝ => 1 + t * x) μ :=
    (integrable_const 1).add (hmean_int.const_mul t)
  have hdom : Integrable (fun x : ℝ => 1 + t * x + (t / θ₀) ^ 2 * Real.exp (θ₀ * x)) μ :=
    h12.add (hμ.integrable.const_mul _)
  have hae : ∀ᵐ x ∂μ, Real.exp (t * x) ≤ 1 + t * x + (t / θ₀) ^ 2 * Real.exp (θ₀ * x) := by
    filter_upwards [hnn] with x hx
    have htx : t * x = (t / θ₀) * (θ₀ * x) := by field_simp [hμ.θ_pos.ne']
    rw [htx]
    have h1 := exp_mul_le_linear_add_sq_tail (div_nonneg ht0.le hμ.θ_pos.le)
      ((div_le_one hμ.θ_pos).mpr ht) (mul_nonneg hμ.θ_pos.le hx)
    nlinarith [sq_nonneg (t / θ₀), mul_nonneg hμ.θ_pos.le hx]
  calc ∫ x, Real.exp (t * x) ∂μ
      ≤ ∫ x, (1 + t * x + (t / θ₀) ^ 2 * Real.exp (θ₀ * x)) ∂μ :=
        integral_mono_ae hsub.integrable hdom hae
    _ = 1 + t * (∫ x, x ∂μ) + (t / θ₀) ^ 2 * (∫ x, Real.exp (θ₀ * x) ∂μ) := by
        rw [integral_add h12 (hμ.integrable.const_mul _),
          integral_add (integrable_const 1) (hmean_int.const_mul t), integral_const,
          probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    _ ≤ 1 + t * (∫ x, x ∂μ) + (M₀ / θ₀ ^ 2) * t ^ 2 := by
        rw [div_pow, show M₀ / θ₀ ^ 2 * t ^ 2 = t ^ 2 / θ₀ ^ 2 * M₀ by ring]
        gcongr; exact hμ.mgf_le

private theorem subExpLaw_integral_nonneg {μ : Measure ℝ} {θ₀ M₀ : ℝ} (hμ : SubExpLaw μ θ₀ M₀) :
    0 ≤ ∫ x, x ∂μ := by
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [Set.Iio] using hμ.nonneg
  exact integral_nonneg_of_ae hnn

private theorem fold_min_spec {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i)
    {b : ℝ} (hb : 0 < b) :
    0 < s.fold min b f ∧ s.fold min b f ≤ b ∧ ∀ i ∈ s, s.fold min b f ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hb, by simp, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.fold_insert ha]
    refine ⟨lt_min (hf a (Finset.mem_insert_self a s)) h1, (min_le_right _ _).trans h2, fun i hi =>
      ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h3 i his)

private theorem slowCellMgfBound_quad_alg {β δ q L C₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hL0 : 0 ≤ L) (hC₂0 : 0 ≤ C₂) :
    (1 - β * (1 - δ) + (β * (1 - δ)) ^ 2 / 2) * q
      + (1 + β * δ + (β * δ) ^ 2) * (1 - q + L * β + C₂ * β ^ 2)
    ≤ 1 - ((1 - δ) - (L + (1 - q))) * β + (2 + 3 * (L + C₂)) * β ^ 2 := by
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
  have hβ3 : β ^ 3 ≤ β ^ 2 := by nlinarith
  have hβ4 : β ^ 4 ≤ β ^ 2 := by nlinarith
  have hδsq : (1 - δ) ^ 2 ≤ 1 := by nlinarith
  have hδsq2 : δ ^ 2 ≤ 1 := by nlinarith
  have h1q : 0 ≤ 1 - q := by linarith
  have hq_part1 : (1 - β * (1 - δ) + (β * (1 - δ)) ^ 2 / 2) * q
      ≤ q - (1 - δ) * q * β + β ^ 2 := by
    have hmul : (β * (1 - δ)) ^ 2 / 2 * q ≤ β ^ 2 := by nlinarith
    linarith
  have ht1 : δ ^ 2 * (1 - q) * β ^ 2 ≤ 1 * β ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hβ2
  have ht2 : δ * L * β ^ 2 ≤ L * β ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) hβ2
  have ht3 : δ ^ 2 * L * β ^ 3 ≤ L * β ^ 2 :=
    mul_le_mul (by nlinarith) hβ3 (by positivity) hL0
  have ht4 : δ * C₂ * β ^ 3 ≤ C₂ * β ^ 2 :=
    mul_le_mul (by nlinarith) hβ3 (by positivity) hC₂0
  have ht5 : δ ^ 2 * C₂ * β ^ 4 ≤ C₂ * β ^ 2 :=
    mul_le_mul (by nlinarith) hβ4 (by positivity) hC₂0
  have hexp : (1 + β * δ + (β * δ) ^ 2) * (1 - q + L * β + C₂ * β ^ 2)
      = (1 - q) + (δ * (1 - q) + L) * β + C₂ * β ^ 2 + δ * L * β ^ 2
        + δ ^ 2 * (1 - q) * β ^ 2 + δ * C₂ * β ^ 3 + δ ^ 2 * L * β ^ 3
        + δ ^ 2 * C₂ * β ^ 4 := by ring
  have hLβ : 0 ≤ L * β ^ 2 := mul_nonneg hL0 hβ2
  have hq_part2 : (1 + β * δ + (β * δ) ^ 2) * (1 - q + L * β + C₂ * β ^ 2)
      ≤ (1 - q) + (δ * (1 - q) + L) * β + (1 + 3 * (L + C₂)) * β ^ 2 := by
    rw [hexp]; linarith only [ht1, ht2, ht3, ht4, ht5, hLβ]
  linarith only [hq_part1, hq_part2]

private theorem slowCellMgfBound_le_quad {m : ℕ} {W δ pBad β : ℝ} (hW : 0 < W) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hpBad0 : 0 ≤ pBad) (hpBad1 : pBad ≤ 1) {rate θ₀ M₀ : Fin m → ℝ}
    {law : Fin m → Measure ℝ} (hr : ∀ j, 0 ≤ rate j)
    (hSub : ∀ j, SubExpLaw (law j) (θ₀ j) (M₀ j)) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hβ_tilt : ∀ j, β ≤ θ₀ j * W)
    (hβ_u : β * (∑ j : Fin m, rate j * ∫ x, x ∂law j)
      + β ^ 2 * (∑ j : Fin m, rate j * M₀ j / (W * θ₀ j ^ 2)) ≤ 1) :
    let q := quietCellProb rate W pBad
    let L := ∑ j : Fin m, rate j * ∫ x, x ∂law j
    let C₁ := ∑ j : Fin m, rate j * M₀ j / (W * θ₀ j ^ 2)
    let C₂ := C₁ + (L + C₁) ^ 2
    let M_β : Fin m → ℝ := fun j =>
      1 + (β / W) * (∫ x, x ∂law j) + (M₀ j / θ₀ j ^ 2) * (β / W) ^ 2
    (∀ j, SubExpLaw (law j) (β / W) (M_β j))
      ∧ slowCellMgfBound β δ q (mergedCellMgfProd rate M_β W)
          ≤ 1 - ((1 - δ) - (L + (1 - q))) * β + (2 + 3 * (L + C₂)) * β ^ 2 := by
  intro q L C₁ C₂ M_β
  have hSubβ : ∀ j, SubExpLaw (law j) (β / W) (M_β j) := fun j =>
    subExpLaw_quad_mgf (hSub j) (div_pos hβ0 hW) ((div_le_iff₀ hW).mpr (hβ_tilt j))
  refine ⟨hSubβ, ?_⟩
  have hL0 : 0 ≤ L :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hr j) (subExpLaw_integral_nonneg (hSub j))
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (hr j) (zero_le_one.trans (hSub j).one_le_M))
      (mul_nonneg hW.le (sq_nonneg _))
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hq0 : 0 ≤ q := mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by linarith)
  have hq1 : q ≤ 1 := quietCellProb_le_one hW.le hr hpBad0
  have hu_eq : ∑ j : Fin m, rate j * W * (M_β j - 1) = β * L + β ^ 2 * C₁ := by
    have hterm : ∀ j : Fin m, rate j * W * (M_β j - 1)
        = β * (rate j * ∫ x, x ∂law j) + β ^ 2 * (rate j * M₀ j / (W * θ₀ j ^ 2)) := fun j => by
      dsimp only [M_β]; field_simp [hW.ne', (hSub j).θ_pos.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hβsq : β ^ 2 ≤ β := by nlinarith
  have hMprod : mergedCellMgfProd rate M_β W ≤ 1 + L * β + C₂ * β ^ 2 := by
    unfold mergedCellMgfProd; rw [← Real.exp_sum, hu_eq]
    have hu0 : 0 ≤ β * L + β ^ 2 * C₁ := by positivity
    have he := exp_le_one_add_add_sq hu0 hβ_u
    have hsq : (β * L + β ^ 2 * C₁) ^ 2 ≤ (L + C₁) ^ 2 * β ^ 2 := by
      have hβle : β * L + β ^ 2 * C₁ ≤ (L + C₁) * β := by nlinarith [hC₁0, hβsq]
      calc (β * L + β ^ 2 * C₁) ^ 2 ≤ ((L + C₁) * β) ^ 2 := pow_le_pow_left₀ hu0 hβle 2
        _ = (L + C₁) ^ 2 * β ^ 2 := by ring
    dsimp only [C₂]; nlinarith
  have he1 : Real.exp (-β * (1 - δ)) ≤ 1 - β * (1 - δ) + (β * (1 - δ)) ^ 2 / 2 := by
    rw [show -β * (1 - δ) = -(β * (1 - δ)) by ring]
    exact exp_neg_le_one_sub_add_half_sq (by nlinarith)
  have he2 : Real.exp (β * δ) ≤ 1 + β * δ + (β * δ) ^ 2 :=
    exp_le_one_add_add_sq (by nlinarith) (by nlinarith)
  have hMq0 : 0 ≤ mergedCellMgfProd rate M_β W - q :=
    sub_nonneg.mpr (quietCellProb_le_mergedCellMgfProd hW.le hr (fun j => (hSubβ j).one_le_M)
      hpBad0)
  have h1 : slowCellMgfBound β δ q (mergedCellMgfProd rate M_β W)
      ≤ (1 - β * (1 - δ) + (β * (1 - δ)) ^ 2 / 2) * q
        + (1 + β * δ + (β * δ) ^ 2) * (1 - q + L * β + C₂ * β ^ 2) := by
    unfold slowCellMgfBound
    exact add_le_add (mul_le_mul_of_nonneg_right he1 hq0)
      (mul_le_mul he2 (by linarith) hMq0 (by positivity))
  exact h1.trans (slowCellMgfBound_quad_alg hβ0 hβ1 hδ0 hδ1 hq0 hq1 hL0 hC₂0)

/-- **Existence of negative-drift exponential tilt `α > 0` with `ρ < 1`, `ρ₂ < 1`, and negative
mean** (`exists_alpha_slowCellIncr_lt_one`): under the strictly-negative-drift condition
`(∑ j, rate j * mean j) + (1 - quietCellProb rate W pBad) < 1 - δ` (`0 < δ < 1`), constructs an
explicit `α > 0` certifying both first and second exponential moments `< 1` and strictly negative
drift `∫ slowCellIncr < 0`. -/
theorem exists_alpha_slowCellIncr_lt_one {m : ℕ} [IsProbabilityMeasure P] {W t₀ δ pBad : ℝ}
    (hW : 0 < W) (hδ0 : 0 < δ) (hδ1 : δ < 1) {rate θ₀ M₀ : Fin m → ℝ} {law : Fin m → Measure ℝ}
    {X : Fin m → Ω → ℝ → ℝ} (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hX_meas : ∀ j t, Measurable fun ω => X j ω t)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub : ∀ j, SubExpLaw (law j) (θ₀ j) (M₀ j))
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P)
    (hpBad0 : 0 ≤ pBad) (hpBad1 : pBad ≤ 1)
    (hbad_prob : ∀ k, P {ω | badPkt k ω = true} ≤ ENNReal.ofReal pBad)
    (hdrift : (∑ j : Fin m, rate j * ∫ x, x ∂law j) + (1 - quietCellProb rate W pBad) < 1 - δ) :
    ∃ α ρ ρ₂ : ℝ, 0 < α ∧ 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ ρ₂ ∧ ρ₂ < 1
      ∧ (∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (α * slowCellIncr δ
            (mergedCellCeil W t₀ k (fun j => X j ω)) (badPkt k ω))) ∂P ≤ ENNReal.ofReal ρ)
      ∧ (∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * α * slowCellIncr δ
            (mergedCellCeil W t₀ k (fun j => X j ω)) (badPkt k ω))) ∂P ≤ ENNReal.ofReal ρ₂)
      ∧ (∀ k, ∫ ω, slowCellIncr δ (mergedCellCeil W t₀ k (fun j => X j ω)) (badPkt k ω) ∂P < 0) :=
  by
  let q := quietCellProb rate W pBad
  let L := ∑ j : Fin m, rate j * ∫ x, x ∂law j
  let C₁ := ∑ j : Fin m, rate j * M₀ j / (W * θ₀ j ^ 2)
  let C₂ := C₁ + (L + C₁) ^ 2
  let Ctot := 2 + 3 * (L + C₂)
  let ε := (1 - δ) - (L + (1 - q))
  have hε : 0 < ε := sub_pos.mpr hdrift
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hX j).rate_nonneg (subExpLaw_integral_nonneg (hSub j))
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (hX j).rate_nonneg (zero_le_one.trans (hSub j).one_le_M))
      (mul_nonneg hW.le (sq_nonneg _))
  have hCtot : 0 < Ctot := by dsimp only [Ctot, C₂]; positivity
  obtain ⟨hBtilt_pos, hBtilt1, hBtilt_le⟩ := fold_min_spec Finset.univ
    (fun j _ => mul_pos (hSub j).θ_pos hW) zero_lt_one
  let β := min (min (Finset.univ.fold min (1 : ℝ) fun j : Fin m => θ₀ j * W)
    (1 / (L + C₁ + 1))) (ε / (2 * Ctot))
  have hβ0 : 0 < β := lt_min (lt_min hBtilt_pos (by positivity)) (by positivity)
  have hβ1 : β ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans hBtilt1)
  have hβ_tilt : ∀ j, β ≤ θ₀ j * W := fun j =>
    (min_le_left _ _).trans ((min_le_left _ _).trans (hBtilt_le j (Finset.mem_univ j)))
  have hβ_u : ∀ x : ℝ, 0 < x → x ≤ β → x * L + x ^ 2 * C₁ ≤ 1 := fun x hx0 hxb => by
    have hxd : x ≤ 1 / (L + C₁ + 1) := hxb.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at hxd
    nlinarith [hC₁0, hx0, hxb.trans hβ1]
  have hβ_eps : Ctot * β ≤ ε / 2 := by
    have := (le_div_iff₀ (by positivity)).mp (min_le_right _ _ : β ≤ ε / (2 * Ctot)); linarith
  let M₁ : Fin m → ℝ := fun j =>
    1 + (β / 2 / W) * (∫ x, x ∂law j) + (M₀ j / θ₀ j ^ 2) * (β / 2 / W) ^ 2
  let M₂ : Fin m → ℝ := fun j =>
    1 + (β / W) * (∫ x, x ∂law j) + (M₀ j / θ₀ j ^ 2) * (β / W) ^ 2
  have h2α := slowCellMgfBound_le_quad hW hδ0 hδ1 hpBad0 hpBad1 (fun j => (hX j).rate_nonneg) hSub
    hβ0 hβ1 hβ_tilt (hβ_u β hβ0 le_rfl)
  have h1α := slowCellMgfBound_le_quad hW hδ0 hδ1 hpBad0 hpBad1 (fun j => (hX j).rate_nonneg) hSub
    (half_pos hβ0) (by linarith) (fun j => by linarith [hβ_tilt j])
    (hβ_u (β / 2) (half_pos hβ0) (by linarith))
  have hlt1 : slowCellMgfBound (β / 2) δ q (mergedCellMgfProd rate M₁ W) < 1 := by
    nlinarith [h1α.2, hβ_eps, hβ0, hε]
  have hlt2 : slowCellMgfBound (2 * (β / 2)) δ q (mergedCellMgfProd rate M₂ W) < 1 := by
    rw [show 2 * (β / 2) = β by ring]; nlinarith [h2α.2, hβ_eps, hβ0, hε]
  have hSub2 : ∀ j, SubExpLaw (law j) (2 * (β / 2) / W) (M₂ j) := by
    rw [show 2 * (β / 2) = β by ring]; exact h2α.1
  exact ⟨β / 2, _, _, half_pos hβ0, slowCellIncr_mgf_lt_one_of_explicit (t₀ := t₀) hW (half_pos hβ0)
    hX hX_meas hproc_ind h1α.1 hSub2 hbad_m hbad_proc_ind hpBad0 hpBad1 hbad_prob hlt1 hlt2⟩

end CellIndependenceAndMGF

/-! ## Section 3 — `QueueDrift`, ergodic exponential averages, and initial-backlog tail -/

section QueueDriftAndInitTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Zero-initialized slowed Lindley queue driven by `slowCellIncr δ (A k) (bad k)`. -/
def slowCellQueue (δ : ℝ) (A : ℕ → ℕ) (bad : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max 0 (slowCellQueue δ A bad k + slowCellIncr δ (A k) (bad k))

private theorem queueDrift_of_iIndepFun [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hXm : ∀ k, Measurable (X k)) (hXind : iIndepFun X P) {Q : ℕ → Ω → ℝ}
    (hQ0 : ∀ ω, Q 0 ω = 0) (hQstep : ∀ k ω, Q (k + 1) ω = max 0 (Q k ω + X k ω)) :
    QueueDrift P (fun n => ⨆ k ∈ Set.Iio n, MeasurableSpace.comap (X k) inferInstance) Q X := by
  let mc : ℕ → MeasurableSpace Ω := fun k => MeasurableSpace.comap (X k) inferInstance
  let 𝓕 : ℕ → MeasurableSpace Ω := fun n => ⨆ k ∈ Set.Iio n, mc k
  have hmono : Monotone 𝓕 := fun a b hab =>
    biSup_mono fun k hk => Set.mem_Iio.2 (lt_of_lt_of_le (Set.mem_Iio.1 hk) hab)
  have hmX : ∀ n, Measurable[𝓕 (n + 1)] (X n) := fun n =>
    Measurable.of_comap_le (le_iSup₂_of_le (f := fun k (_ : k ∈ Set.Iio (n + 1)) => mc k) n
      (Set.mem_Iio.2 n.lt_succ_self) le_rfl)
  have hmQ : ∀ n, Measurable[𝓕 n] (Q n) := fun n => by
    induction n with
    | zero => rw [show Q 0 = fun _ => 0 from funext hQ0]; exact measurable_const
    | succ n ih =>
      rw [show Q (n + 1) = fun ω => max 0 (Q n ω + X n ω) from funext (hQstep n)]
      exact measurable_const.max ((ih.mono (hmono n.le_succ) le_rfl).add (hmX n))
  refine ⟨hmono, fun n => iSup₂_le fun k _ => (hXm k).comap_le, hmQ, hmX, fun n => ?_, hQ0,
    fun n ω => ?_, fun n ω => (hQstep n ω).le⟩
  · have h := indep_iSup_of_disjoint (m := mc) (S := Set.Iio n) (T := {n})
      (fun k => (hXm k).comap_le)
      ((iIndepFun_iff_iIndep (fun _ => inferInstance) X P).1 hXind)
      (Set.disjoint_singleton_right.2 (lt_irrefl n))
    rwa [_root_.iSup_singleton] at h
  · cases n with
    | zero => rw [hQ0]
    | succ n => rw [hQstep n ω]; exact le_max_left _ _

/-- **`QueueDrift` package for the zero-initialized slowed queue (`slowCellQueueDrift`)** driven by
`mergedCellCeil` and `badPkt`. -/
theorem slowCellQueueDrift {m : ℕ} [IsProbabilityMeasure P] {W : ℝ} (hW : 0 ≤ W) (t₀ δ : ℝ)
    {rate : Fin m → ℝ} {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ}
    (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hX_meas : ∀ j t, Measurable fun ω => X j ω t)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_ind : iIndepFun badPkt P)
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P) :
    let X_inc : ℕ → Ω → ℝ := fun k ω =>
      slowCellIncr δ (mergedCellCeil W t₀ k (fun j => X j ω)) (badPkt k ω)
    let Q₀ : ℕ → Ω → ℝ := fun k ω =>
      slowCellQueue δ (fun i => mergedCellCeil W t₀ i (fun j => X j ω)) (fun i => badPkt i ω) k
    QueueDrift P (fun n => ⨆ k ∈ Set.Iio n, MeasurableSpace.comap (X_inc k) inferInstance)
      Q₀ X_inc := by
  have hXm : ∀ k, Measurable fun ω =>
      slowCellIncr δ (mergedCellCeil W t₀ k (fun j => X j ω)) (badPkt k ω) := fun k =>
    (measurable_of_countable fun p : ℕ × Bool => slowCellIncr δ p.1 p.2).comp
      ((measurable_nat_ceil.comp ((Finset.measurable_sum Finset.univ fun j _ =>
        (hX_meas j _).sub (hX_meas j _)).div_const W)).prodMk (hbad_m k))
  exact queueDrift_of_iIndepFun hXm
    (iIndepFun_slowCellIncr hW hX hproc_ind (fun k => (hbad_m k).aemeasurable) hbad_ind
      hbad_proc_ind)
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`QueueDrift` package for the bumped slowed queue (`slowCellQueueDrift_strict`)** driven by
`mergedCellCeilStrict` and `badPkt`. -/
theorem slowCellQueueDrift_strict {m : ℕ} [IsProbabilityMeasure P] {W : ℝ} (hW : 0 ≤ W) (t₀ δ : ℝ)
    {rate : Fin m → ℝ} {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ}
    (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hX_meas : ∀ j t, Measurable fun ω => X j ω t)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_ind : iIndepFun badPkt P)
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P) :
    let X_inc : ℕ → Ω → ℝ := fun k ω =>
      slowCellIncr δ (mergedCellCeilStrict W t₀ k (fun j => X j ω)) (badPkt k ω)
    let Q₀ : ℕ → Ω → ℝ := fun k ω =>
      slowCellQueue δ (fun i => mergedCellCeilStrict W t₀ i (fun j => X j ω))
        (fun i => badPkt i ω) k
    QueueDrift P (fun n => ⨆ k ∈ Set.Iio n, MeasurableSpace.comap (X_inc k) inferInstance)
      Q₀ X_inc := by
  have hXm : ∀ k, Measurable fun ω =>
      slowCellIncr δ (mergedCellCeilStrict W t₀ k (fun j => X j ω)) (badPkt k ω) := fun k =>
    (measurable_of_countable fun p : ℕ × Bool =>
      slowCellIncr δ (cellCeilBump 1 p.1) p.2).comp
      ((measurable_nat_ceil.comp ((Finset.measurable_sum Finset.univ fun j _ =>
        (hX_meas j _).sub (hX_meas j _)).div_const W)).prodMk (hbad_m k))
  exact queueDrift_of_iIndepFun hXm
    (iIndepFun_slowCellIncr_strict hW hX hproc_ind (fun k => (hbad_m k).aemeasurable) hbad_ind
      hbad_proc_ind)
    (fun _ => rfl) (fun _ _ => rfl)

/-- **Almost-sure long-run exponential average of `slowCellQueue` from explicit `α > 0`**
(`ae_limsup_avg_exp_slowCellQueue_le`): combines `slowCellQueueDrift` with
`slowCellIncr_mgf_lt_one_of_explicit` and `ae_limsup_avg_exp_queue_le`. -/
theorem ae_limsup_avg_exp_slowCellQueue_le {m : ℕ} [IsProbabilityMeasure P] {W t₀ α δ pBad : ℝ}
    (hW : 0 < W) (hα : 0 < α) {rate M₁ M₂ : Fin m → ℝ} {law : Fin m → Measure ℝ}
    {X : Fin m → Ω → ℝ → ℝ} (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hX_meas : ∀ j t, Measurable fun ω => X j ω t)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub₁ : ∀ j, SubExpLaw (law j) (α / W) (M₁ j))
    (hSub₂ : ∀ j, SubExpLaw (law j) (2 * α / W) (M₂ j))
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_ind : iIndepFun badPkt P)
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P)
    (hpBad0 : 0 ≤ pBad) (hpBad1 : pBad ≤ 1)
    (hbad_prob : ∀ k, P {ω | badPkt k ω = true} ≤ ENNReal.ofReal pBad)
    (hlt₁ : slowCellMgfBound α δ (quietCellProb rate W pBad) (mergedCellMgfProd rate M₁ W) < 1)
    (hlt₂ : slowCellMgfBound (2 * α) δ (quietCellProb rate W pBad)
      (mergedCellMgfProd rate M₂ W) < 1) :
    let ρ₁ := slowCellMgfBound α δ (quietCellProb rate W pBad) (mergedCellMgfProd rate M₁ W)
    ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (∑ k ∈ Finset.range N, ENNReal.ofReal (Real.exp (α * slowCellQueue δ
        (fun i => mergedCellCeil W t₀ i (fun j => X j ω)) (fun i => badPkt i ω) k)))
      / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (1 / (1 - ρ₁)) := by
  have hQ := slowCellQueueDrift hW.le t₀ δ hX hX_meas hproc_ind hbad_m hbad_ind hbad_proc_ind
  obtain ⟨hρ₁0, hρ₁, hρ₂0, hρ₂, h1, h2, _⟩ := slowCellIncr_mgf_lt_one_of_explicit hW hα hX hX_meas
    hproc_ind hSub₁ hSub₂ hbad_m hbad_proc_ind hpBad0 hpBad1 hbad_prob hlt₁ hlt₂
  exact ae_limsup_avg_exp_queue_le hQ hα hρ₁0 hρ₁ hρ₂0 hρ₂ h1 h2

/-- **Almost-sure long-run exponential average of bumped `slowCellQueue` from explicit `α > 0`**
(`ae_limsup_avg_exp_slowCellQueue_strict_le`): combines `slowCellQueueDrift_strict` with
`slowCellIncr_strict_mgf_lt_one_of_explicit` and `ae_limsup_avg_exp_queue_le`. -/
theorem ae_limsup_avg_exp_slowCellQueue_strict_le {m : ℕ} [IsProbabilityMeasure P]
    {W t₀ α δ pBad : ℝ} (hW : 0 < W) (hα : 0 < α) {rate M₁ M₂ : Fin m → ℝ}
    {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ}
    (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hX_meas : ∀ j t, Measurable fun ω => X j ω t)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub₁ : ∀ j, SubExpLaw (law j) (α / W) (M₁ j))
    (hSub₂ : ∀ j, SubExpLaw (law j) (2 * α / W) (M₂ j))
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_ind : iIndepFun badPkt P)
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P)
    (hpBad0 : 0 ≤ pBad) (hpBad1 : pBad ≤ 1)
    (hbad_prob : ∀ k, P {ω | badPkt k ω = true} ≤ ENNReal.ofReal pBad)
    (hlt₁ : slowCellMgfBoundStrict α δ (quietCellProb rate W pBad)
      (mergedCellMgfProd rate M₁ W) < 1)
    (hlt₂ : slowCellMgfBoundStrict (2 * α) δ (quietCellProb rate W pBad)
      (mergedCellMgfProd rate M₂ W) < 1) :
    let ρ₁ := slowCellMgfBoundStrict α δ (quietCellProb rate W pBad) (mergedCellMgfProd rate M₁ W)
    ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (∑ k ∈ Finset.range N, ENNReal.ofReal (Real.exp (α * slowCellQueue δ
        (fun i => mergedCellCeilStrict W t₀ i (fun j => X j ω)) (fun i => badPkt i ω) k)))
      / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (1 / (1 - ρ₁)) := by
  have hQ := slowCellQueueDrift_strict hW.le t₀ δ hX hX_meas hproc_ind hbad_m hbad_ind hbad_proc_ind
  obtain ⟨hρ₁0, hρ₁, hρ₂0, hρ₂, h1, h2, _⟩ := slowCellIncr_strict_mgf_lt_one_of_explicit hW hα hX
    hX_meas hproc_ind hSub₁ hSub₂ hbad_m hbad_proc_ind hpBad0 hpBad1 hbad_prob hlt₁ hlt₂
  exact ae_limsup_avg_exp_queue_le hQ hα hρ₁0 hρ₁ hρ₂0 hρ₂ h1 h2

/-- **Almost-sure long-run exponential average of `slowCellQueue` from strictly negative drift**
(`exists_alpha_ae_limsup_avg_exp_slowCellQueue_le`). -/
theorem exists_alpha_ae_limsup_avg_exp_slowCellQueue_le {m : ℕ} [IsProbabilityMeasure P]
    {W t₀ δ pBad : ℝ} (hW : 0 < W) (hδ0 : 0 < δ) (hδ1 : δ < 1) {rate θ₀ M₀ : Fin m → ℝ}
    {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ}
    (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hX_meas : ∀ j t, Measurable fun ω => X j ω t)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub : ∀ j, SubExpLaw (law j) (θ₀ j) (M₀ j))
    {badPkt : ℕ → Ω → Bool} (hbad_m : ∀ k, Measurable (badPkt k))
    (hbad_ind : iIndepFun badPkt P)
    (hbad_proc_ind : IndepFun (fun ω (j : Fin m) => X j ω) (fun ω k => badPkt k ω) P)
    (hpBad0 : 0 ≤ pBad) (hpBad1 : pBad ≤ 1)
    (hbad_prob : ∀ k, P {ω | badPkt k ω = true} ≤ ENNReal.ofReal pBad)
    (hdrift : (∑ j : Fin m, rate j * ∫ x, x ∂law j) + (1 - quietCellProb rate W pBad) < 1 - δ) :
    ∃ α ρ : ℝ, 0 < α ∧ 0 ≤ ρ ∧ ρ < 1
      ∧ (∀ᵐ ω ∂P, limsup (fun N : ℕ =>
          (∑ k ∈ Finset.range N, ENNReal.ofReal (Real.exp (α * slowCellQueue δ
            (fun i => mergedCellCeil W t₀ i (fun j => X j ω)) (fun i => badPkt i ω) k)))
          / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (1 / (1 - ρ))) := by
  have hQ := slowCellQueueDrift hW.le t₀ δ hX hX_meas hproc_ind hbad_m hbad_ind hbad_proc_ind
  obtain ⟨α, ρ, ρ₂, hα, hρ0, hρ, hρ₂0, hρ₂, h1, h2, _⟩ := exists_alpha_slowCellIncr_lt_one hW hδ0
    hδ1 hX hX_meas hproc_ind hSub hbad_m hbad_proc_ind hpBad0 hpBad1 hbad_prob hdrift
  exact ⟨α, ρ, hα, hρ0, hρ, ae_limsup_avg_exp_queue_le hQ hα hρ0 hρ hρ₂0 hρ₂ h1 h2⟩

private theorem aemeasurable_backlogM_episode {rate : ℝ} {law : Measure ℝ} {X : Ω → ℝ → ℝ}
    (hX : EpisodeProcess rate law X P) (t₀ : ℝ) : AEMeasurable (fun ω => backlogM (X ω) t₀) P := by
  rw [show (fun ω => backlogM (X ω) t₀) = fun ω =>
      ⨆ q : {q : ℚ // 0 ≤ q}, X ω t₀ - X ω (t₀ - (q : ℚ)) - (q : ℚ) from
    funext fun ω => backlogM_eq_iSup (hX.rightContinuous ω) t₀]
  exact AEMeasurable.iSup fun _ =>
    ((hX.aemeasurable_eval t₀).sub (hX.aemeasurable_eval _)).sub_const _

/-- **Uniform exponential moment of the initial integer backlog `Z₀`**
(`lintegral_exp_initIntBacklog_le`): for any `0 < γ` with `γ ≤ (θ j / 2) * W` and Cramér-stable
independent pause processes (`rate j * (M j - 1) ≤ θ j`),
`∫⁻ ω, ofReal (exp (γ * Z₀ ω)) ∂P ≤ ofReal (exp γ) * 2 ^ m`. -/
theorem lintegral_exp_initIntBacklog_le {m : ℕ} [IsProbabilityMeasure P] {W t₀ γ : ℝ}
    (hW : 0 < W) (hγ : 0 < γ) {rate θ M : Fin m → ℝ} {law : Fin m → Measure ℝ}
    {X : Fin m → Ω → ℝ → ℝ} (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub : ∀ j, SubExpLaw (law j) (θ j) (M j))
    (hstab : ∀ j, rate j * (M j - 1) ≤ θ j) (hγ_le : ∀ j, γ ≤ (θ j / 2) * W) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (initIntBacklog W t₀ (fun j => X j ω) : ℝ))) ∂P
      ≤ ENNReal.ofReal (Real.exp γ) * (2 : ℝ≥0∞) ^ m := by
  let B : Fin m → Ω → ℝ≥0∞ := fun j ω =>
    ENNReal.ofReal (Real.exp ((θ j / 2) * backlogM (X j ω) t₀))
  have hB_aem : ∀ j, AEMeasurable (B j) P := fun j =>
    (ENNReal.measurable_ofReal.comp (measurable_id.const_mul (θ j / 2)).exp).comp_aemeasurable
      (aemeasurable_backlogM_episode (hX j) t₀)
  have hB_ind : iIndepFun B P := hproc_ind.comp
    (fun j p => ENNReal.ofReal (Real.exp ((θ j / 2) * backlogM p t₀)))
    (fun j => ENNReal.measurable_ofReal.comp
      (((measurable_backlogM.comp (measurable_id.prodMk measurable_const)).const_mul _).exp))
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (γ * (initIntBacklog W t₀ (fun j => X j ω) : ℝ)))
      ≤ ENNReal.ofReal (Real.exp γ) * ∏ j : Fin m, B j ω := fun ω => by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsum0 : 0 ≤ (∑ j : Fin m, backlogM (X j ω) t₀) / W :=
      div_nonneg (Finset.sum_nonneg fun j _ => backlogM_nonneg ((hX j).rightContinuous ω) t₀) hW.le
    have hceil : (initIntBacklog W t₀ (fun j => X j ω) : ℝ)
        < (∑ j : Fin m, backlogM (X j ω) t₀) / W + 1 := Nat.ceil_lt_add_one hsum0
    have hγsum : γ * ((∑ j : Fin m, backlogM (X j ω) t₀) / W)
        ≤ ∑ j : Fin m, (θ j / 2) * backlogM (X j ω) t₀ := by
      rw [show γ * ((∑ j : Fin m, backlogM (X j ω) t₀) / W)
          = ∑ j : Fin m, (γ / W) * backlogM (X j ω) t₀ by rw [← Finset.mul_sum]; ring]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hW).mpr (hγ_le j)) (backlogM_nonneg ((hX j).rightContinuous ω) t₀)
    nlinarith
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (initIntBacklog W t₀ (fun j => X j ω) : ℝ))) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp γ) * ∏ j : Fin m, B j ω ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp γ) * ∏ j : Fin m, ∫⁻ ω, B j ω ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finset_prod_of_iIndepFun hB_aem hB_ind Finset.univ]
    _ ≤ ENNReal.ofReal (Real.exp γ) * ∏ _j : Fin m, (2 : ℝ≥0∞) :=
        mul_le_mul_right (Finset.prod_le_prod fun j _ =>
          lintegral_exp_half_backlogM_le_two (hX j) (hSub j) (hstab j) t₀) _
    _ = ENNReal.ofReal (Real.exp γ) * (2 : ℝ≥0∞) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Explicit exponential tail of the initial integer backlog `Z₀`**
(`slowCell_initBacklog_expTail`): for every `B : ℝ`,
`P {ω | B < Z₀ ω} ≤ ofReal (exp γ * 2 ^ m * exp (-γ * B))`. -/
theorem slowCell_initBacklog_expTail {m : ℕ} [IsProbabilityMeasure P] {W t₀ γ : ℝ}
    (hW : 0 < W) (hγ : 0 < γ) {rate θ M : Fin m → ℝ} {law : Fin m → Measure ℝ}
    {X : Fin m → Ω → ℝ → ℝ} (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub : ∀ j, SubExpLaw (law j) (θ j) (M j))
    (hstab : ∀ j, rate j * (M j - 1) ≤ θ j) (hγ_le : ∀ j, γ ≤ (θ j / 2) * W) (B : ℝ) :
    P {ω | B < (initIntBacklog W t₀ (fun j => X j ω) : ℝ)}
      ≤ ENNReal.ofReal (Real.exp γ * (2 : ℝ) ^ m * Real.exp (-γ * B)) := by
  let f : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (γ * (initIntBacklog W t₀ (fun j => X j ω) : ℝ)))
  have hsub : {ω | B < (initIntBacklog W t₀ (fun j => X j ω) : ℝ)}
      ⊆ {ω | ENNReal.ofReal (Real.exp (γ * B)) ≤ f ω} := fun ω hω => by
    change B < (initIntBacklog W t₀ (fun j => X j ω) : ℝ) at hω
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hmarkov := mul_meas_ge_le_lintegral₀ (f := f)
    ((ENNReal.measurable_ofReal.comp ((measurable_from_top.comp measurable_nat_ceil).const_mul
      γ).exp).comp_aemeasurable ((Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
        aemeasurable_backlogM_episode (hX j) t₀).div_const W))
    (ENNReal.ofReal (Real.exp (γ * B)))
  have hmul := (mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal (Real.exp (γ * B)))).trans
    (hmarkov.trans (lintegral_exp_initIntBacklog_le hW hγ hX hproc_ind hSub hstab hγ_le))
  have hinv_eq : (ENNReal.ofReal (Real.exp (γ * B)))⁻¹ = ENNReal.ofReal (Real.exp (-γ * B)) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul]
  calc P {ω | B < (initIntBacklog W t₀ (fun j => X j ω) : ℝ)}
      = (ENNReal.ofReal (Real.exp (γ * B)))⁻¹
          * (ENNReal.ofReal (Real.exp (γ * B))
            * P {ω | B < (initIntBacklog W t₀ (fun j => X j ω) : ℝ)}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-γ * B)) * (ENNReal.ofReal (Real.exp γ) * (2 : ℝ≥0∞) ^ m) := by
        rw [← hinv_eq]; exact mul_le_mul_right hmul _
    _ = ENNReal.ofReal (Real.exp γ * (2 : ℝ) ^ m * Real.exp (-γ * B)) := by
        rw [show (2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) by
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1; ring

/-- **Almost-sure finiteness and finite exponential moment of `Z₀`**
(`slowCell_initBacklog_lt_top_ae`): certifies that `ofReal (exp (γ * Z₀))` has finite expectation
and is finite almost surely, ready for transient coupling in `ForwardWaitRate`. -/
theorem slowCell_initBacklog_lt_top_ae {m : ℕ} [IsProbabilityMeasure P] {W t₀ γ : ℝ}
    (hW : 0 < W) (hγ : 0 < γ) {rate θ M : Fin m → ℝ} {law : Fin m → Measure ℝ}
    {X : Fin m → Ω → ℝ → ℝ} (hX : ∀ j, EpisodeProcess (rate j) (law j) (X j) P)
    (hproc_ind : iIndepFun (fun (j : Fin m) ω => X j ω) P)
    (hSub : ∀ j, SubExpLaw (law j) (θ j) (M j))
    (hstab : ∀ j, rate j * (M j - 1) ≤ θ j) (hγ_le : ∀ j, γ ≤ (θ j / 2) * W) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (initIntBacklog W t₀ (fun j => X j ω) : ℝ))) ∂P) < ⊤
      ∧ ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (γ * (initIntBacklog W t₀ (fun j => X j ω) : ℝ))) < ⊤
        ∧ (initIntBacklog W t₀ (fun j => X j ω) : ℝ≥0∞) < ⊤ :=
  ⟨lt_of_le_of_lt (lintegral_exp_initIntBacklog_le hW hγ hX hproc_ind hSub hstab hγ_le)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)),
    Eventually.of_forall fun _ => ⟨ENNReal.ofReal_lt_top, ENNReal.natCast_lt_top _⟩⟩

end QueueDriftAndInitTail

end Unisono.Solutions.Adaptive
