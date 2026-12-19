/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.SpacedFrameRates

/-!
# Long-run costs of the waits for quiet slots

Time is cut into cells `k = 0, 1, …`. A cell is a quiet slot (`E k`) when an integer backlog
`Z k` is empty and the cell itself is quiet. The forward wait `F k` (`forwardWait`) counts the
cells from `k` to the next quiet slot; it looks into the future, so neither a queue nor a local
function of the draw bounds it. The backward age `B k` (`backwardAge`) counts the cells since
the last quiet slot; it looks into the past.

* `sum_forwardWait_eq_sum_backwardAge`: up to any quiet slot `T`, the forward waits and the
  backward ages `B (k + 1)` take the same values, so every sum of a function of them agrees:
  within each run of cells between two quiet slots one counts down where the other counts up.
  `sum_forwardWait_le_sum_backwardAge_add_boundary` and `sum_forwardWait_le_sum_backwardAge_shift`
  extend this to every `N`.
* `mul_backwardAge_le_slowQueue_sub_backlog`: with integer cell arrivals `A k` and the integer
  backlog `Z (k + 1) = Z k + A k - 1` (truncated at `0`), the backward age is dominated by a
  slowed Lindley queue `R` (`lindleyFrom`, driven by `slowIncrement`): `δ B k ≤ R k - Z k`.
* `lindleyFrom_eq_max`, `ae_limsup_avg_exp_lindleyFrom_le`,
  `ae_eventually_lindleyFrom_eq_zeroInit`: the queue started at `r ≥ 0` is
  `max (Q₀ k) (r + ∑_{j<k} X j)` with `Q₀` the queue started at `0`; with increments
  independent of the past and `∫ exp (α X k) ≤ ρ < 1`, the second term vanishes eventually and
  the long-run average of `exp (α R k)` is at most `1 / (1 - ρ)` almost surely.
* `ae_limsup_avg_forwardWait_quad_tail_le`: the long-run average of the cost
  `quadTail a b K (F k)` (`a F + b F²` when `F ≥ K`) is at most `quadTailConst α δ a b K / (1 - ρ)`
  almost surely, a constant that decays as `exp (-(α δ / 2) K)`. No tail bound on `F` or `B` is
  assumed: the growth `exp (α R k) = O(k)` that follows from the average gives `F N / N → 0`.
* `hasHybridRate_forwardWait_quad_tail`, `streaming_hasHybridRate_badTailCost_of_forwardWait`:
  the `HasHybridRate` bounds, the second in the form of the tail-cost rate of the upper-bound
  spines, for frames grouped `M` to a cell.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter Finset
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

/-! ## Forward waits and backward ages -/

section Reversal

open Classical in
/-- **Backward age** (`backwardAge`): `B 0 = 0`, and `B (k + 1)` is `0` when `E k` holds and
`B k + 1` otherwise, so that `B (k + 1)` counts the steps since the last `E`-slot at or before
`k` (all `k + 1` steps if there is none). -/
def backwardAge (E : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if E k then 0 else backwardAge E k + 1

open Classical in
/-- **Forward wait** (`forwardWait`): the number of steps from `k` to the next `E`-slot (`0` when
`E k` holds), or `0` when there is none. -/
def forwardWait (E : ℕ → Prop) (k : ℕ) : ℕ :=
  if h : ∃ j, E (k + j) then Nat.find h else 0

variable {E : ℕ → Prop}

/-- `B 0 = 0`. -/
theorem backwardAge_zero : backwardAge E 0 = 0 := rfl

/-- After an `E`-slot the backward age is `0`. -/
theorem backwardAge_succ_of_pos {k : ℕ} (h : E k) : backwardAge E (k + 1) = 0 := by
  simp only [backwardAge, h, ↓reduceIte]

/-- After any other slot the backward age grows by one. -/
theorem backwardAge_succ_of_neg {k : ℕ} (h : ¬E k) :
    backwardAge E (k + 1) = backwardAge E k + 1 := by
  simp only [backwardAge, h, ↓reduceIte]

/-- The backward age grows by at most one per step. -/
theorem backwardAge_add_le (k i : ℕ) : backwardAge E (k + i) ≤ backwardAge E k + i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [← add_assoc]
    by_cases h : E (k + i)
    · rw [backwardAge_succ_of_pos h]; exact Nat.zero_le _
    · rw [backwardAge_succ_of_neg h]; omega

/-- Without `E`-slots in `[k, k + i)` the backward age grows by exactly one per step. -/
theorem backwardAge_add_of_forall_not (k i : ℕ) (h : ∀ m < i, ¬E (k + m)) :
    backwardAge E (k + i) = backwardAge E k + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← add_assoc, backwardAge_succ_of_neg (h i (Nat.lt_succ_self i)),
      ih fun m hm => h m (by omega)]
    rfl

/-- The forward wait reaches an `E`-slot, and there is none before it. -/
theorem forwardWait_spec {k : ℕ} (h : ∃ j, E (k + j)) :
    E (k + forwardWait E k) ∧ ∀ m < forwardWait E k, ¬E (k + m) := by
  classical
  have hfw : forwardWait E k = Nat.find h := by
    unfold forwardWait
    exact dite_eq_left h
  rw [hfw]
  exact ⟨Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

/-- The forward wait is the first `i` with `E (k + i)`. -/
theorem forwardWait_eq (k i : ℕ) (hE : E (k + i)) (h : ∀ m < i, ¬E (k + m)) :
    forwardWait E k = i := by
  obtain ⟨h1, h2⟩ := forwardWait_spec (E := E) ⟨i, hE⟩
  rcases lt_trichotomy (forwardWait E k) i with hlt | heq | hgt
  · exact absurd h1 (h _ hlt)
  · exact heq
  · exact absurd hE (h2 i hgt)

/-- `∑_{i<n} f (n - i) = ∑_{i<n} f (i + 1)`. -/
theorem sum_range_sub_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ range n, f (n - i) = ∑ i ∈ range n, f (i + 1) := by
  rw [← sum_range_reflect (fun i => f (i + 1)) n]
  exact sum_congr rfl fun i hi => by
    rw [mem_range] at hi
    congr 1
    omega

/-- **Forward waits and backward ages up to a quiet slot**
(`sum_forwardWait_eq_sum_backwardAge`): if `E T` holds, then
`∑_{k<T} f (F k) = ∑_{k<T} f (B (k + 1))`. Between two consecutive `E`-slots `s < t`, the
forward waits of `s + 1, …, t - 1` are `t - s - 1, …, 1` and the backward ages `B (k + 1)` are
`1, …, t - s - 1`; before the first `E`-slot `t` they are `t, …, 1` and `1, …, t`. -/
theorem sum_forwardWait_eq_sum_backwardAge {M : Type*} [AddCommMonoid M] (f : ℕ → M) (T : ℕ)
    (hT : E T) :
    ∑ k ∈ range T, f (forwardWait E k) = ∑ k ∈ range T, f (backwardAge E (k + 1)) := by
  induction T using Nat.strong_induction_on with
  | _ T ih =>
  classical
  by_cases hs : ((range T).filter E).Nonempty
  · obtain ⟨s, hsmem, hsmax⟩ := ((range T).filter E).exists_max_image id hs
    rw [mem_filter, mem_range] at hsmem
    have hlast : ∀ j, s < j → j < T → ¬E j := fun j hsj hjT hEj =>
      (hsmax j (mem_filter.2 ⟨mem_range.2 hjT, hEj⟩)).not_gt hsj
    obtain ⟨n, rfl⟩ : ∃ n, T = s + 1 + n := ⟨T - (s + 1), by omega⟩
    have hL : ∑ k ∈ range (s + 1 + n), f (forwardWait E k)
        = (∑ k ∈ range s, f (forwardWait E k) + f (forwardWait E s))
          + ∑ i ∈ range n, f (forwardWait E (s + 1 + i)) := by
      rw [sum_range_add, sum_range_succ]
    have hR : ∑ k ∈ range (s + 1 + n), f (backwardAge E (k + 1))
        = (∑ k ∈ range s, f (backwardAge E (k + 1)) + f (backwardAge E (s + 1)))
          + ∑ i ∈ range n, f (backwardAge E (s + 1 + i + 1)) := by
      rw [sum_range_add, sum_range_succ]
    rw [hL, hR, ih s (by omega) hsmem.2,
      forwardWait_eq s 0 (by simpa only [add_zero] using hsmem.2)
        (fun m hm => absurd hm (Nat.not_lt_zero m)),
      backwardAge_succ_of_pos hsmem.2]
    congr 1
    have hF : ∀ i < n, forwardWait E (s + 1 + i) = n - i := fun i hi =>
      forwardWait_eq _ _ (by rw [show s + 1 + i + (n - i) = s + 1 + n by omega]; exact hT)
        (fun m hm => hlast _ (by omega) (by omega))
    have hB : ∀ i < n, backwardAge E (s + 1 + i + 1) = i + 1 := fun i hi => by
      rw [show s + 1 + i + 1 = s + 1 + (i + 1) by omega,
        backwardAge_add_of_forall_not (s + 1) (i + 1)
          (fun m hm => hlast _ (by omega) (by omega)), backwardAge_succ_of_pos hsmem.2]
      omega
    have hL' : ∑ i ∈ range n, f (forwardWait E (s + 1 + i)) = ∑ i ∈ range n, f (n - i) :=
      sum_congr rfl fun i hi => by rw [hF i (mem_range.1 hi)]
    have hR' : ∑ i ∈ range n, f (backwardAge E (s + 1 + i + 1)) = ∑ i ∈ range n, f (i + 1) :=
      sum_congr rfl fun i hi => by rw [hB i (mem_range.1 hi)]
    rw [hL', hR']
    exact sum_range_sub_eq_sum_range_succ f n
  · have hnone : ∀ j < T, ¬E j := fun j hj hEj =>
      hs ⟨j, mem_filter.2 ⟨mem_range.2 hj, hEj⟩⟩
    have hF : ∀ k < T, forwardWait E k = T - k := fun k hk =>
      forwardWait_eq _ _ (by rw [show k + (T - k) = T by omega]; exact hT)
        (fun m hm => hnone _ (by omega))
    have hB : ∀ k < T, backwardAge E (k + 1) = k + 1 := fun k hk => by
      have h := backwardAge_add_of_forall_not (E := E) 0 (k + 1)
        (fun m hm => hnone _ (by omega))
      rw [zero_add, backwardAge_zero, zero_add] at h
      exact h
    have hL : ∑ k ∈ range T, f (forwardWait E k) = ∑ k ∈ range T, f (T - k) :=
      sum_congr rfl fun k hk => by rw [hF k (mem_range.1 hk)]
    have hR : ∑ k ∈ range T, f (backwardAge E (k + 1)) = ∑ k ∈ range T, f (k + 1) :=
      sum_congr rfl fun k hk => by rw [hB k (mem_range.1 hk)]
    rw [hL, hR]
    exact sum_range_sub_eq_sum_range_succ f T

/-- **Forward waits up to any `N`, with a boundary term**
(`sum_forwardWait_le_sum_backwardAge_add_boundary`): for monotone `f : ℕ → ℝ≥0∞` and an
`E`-slot at or after `N`, `∑_{k<N} f (F k) ≤ ∑_{k<N} f (B (k + 1)) + F N · f (B N + F N)`. -/
theorem sum_forwardWait_le_sum_backwardAge_add_boundary {f : ℕ → ℝ≥0∞} (hf : Monotone f)
    (N : ℕ) (hN : ∃ j, E (N + j)) :
    ∑ k ∈ range N, f (forwardWait E k)
      ≤ ∑ k ∈ range N, f (backwardAge E (k + 1))
        + (forwardWait E N : ℝ≥0∞) * f (backwardAge E N + forwardWait E N) := by
  obtain ⟨hE, -⟩ := forwardWait_spec hN
  calc ∑ k ∈ range N, f (forwardWait E k)
      ≤ ∑ k ∈ range (N + forwardWait E N), f (forwardWait E k) :=
        sum_le_sum_of_subset (range_subset_range.2 (Nat.le_add_right _ _))
    _ = ∑ k ∈ range (N + forwardWait E N), f (backwardAge E (k + 1)) :=
        sum_forwardWait_eq_sum_backwardAge f _ hE
    _ = ∑ k ∈ range N, f (backwardAge E (k + 1))
          + ∑ i ∈ range (forwardWait E N), f (backwardAge E (N + i + 1)) := sum_range_add _ _ _
    _ ≤ _ := by
        gcongr
        calc ∑ i ∈ range (forwardWait E N), f (backwardAge E (N + i + 1))
            ≤ ∑ _i ∈ range (forwardWait E N), f (backwardAge E N + forwardWait E N) :=
              sum_le_sum fun i hi => hf (by
                have h := backwardAge_add_le (E := E) N (i + 1)
                rw [← add_assoc] at h
                rw [mem_range] at hi
                omega)
          _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **Forward waits up to any `N`, shifted** (`sum_forwardWait_le_sum_backwardAge_shift`): with an
`E`-slot at or after `N`, `∑_{k<N} f (F k) ≤ ∑_{k < N + F N + 1} f (B k)` for `f : ℕ → ℝ≥0∞`. -/
theorem sum_forwardWait_le_sum_backwardAge_shift (f : ℕ → ℝ≥0∞) (N : ℕ) (hN : ∃ j, E (N + j)) :
    ∑ k ∈ range N, f (forwardWait E k)
      ≤ ∑ k ∈ range (N + forwardWait E N + 1), f (backwardAge E k) := by
  obtain ⟨hE, -⟩ := forwardWait_spec hN
  calc ∑ k ∈ range N, f (forwardWait E k)
      ≤ ∑ k ∈ range (N + forwardWait E N), f (forwardWait E k) :=
        sum_le_sum_of_subset (range_subset_range.2 (Nat.le_add_right _ _))
    _ = ∑ k ∈ range (N + forwardWait E N), f (backwardAge E (k + 1)) :=
        sum_forwardWait_eq_sum_backwardAge f _ hE
    _ ≤ _ := by
        rw [sum_range_succ' (fun k => f (backwardAge E k))]
        exact le_self_add

end Reversal

/-! ## The slowed queue -/

section SlowQueue

/-- **Integer cell backlog** (`cellBacklog`): `Z 0 = Z₀` and `Z (k + 1) = Z k + A k - 1`,
truncated at `0`, for integer arrivals `A k` per cell. -/
def cellBacklog (Z₀ : ℕ) (A : ℕ → ℕ) : ℕ → ℕ
  | 0 => Z₀
  | k + 1 => cellBacklog Z₀ A k + A k - 1

open Classical in
/-- **Slowed increment** (`slowIncrement`): `-(1 - δ)` on a quiet cell and
`max (A k) 1 - (1 - δ)` on any other cell. -/
def slowIncrement (Quiet : ℕ → Prop) (A : ℕ → ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  if Quiet k then -(1 - δ) else max (A k : ℝ) 1 - (1 - δ)

/-- **Lindley queue from `r`** (`lindleyFrom`): `Q 0 = r`, `Q (k + 1) = max 0 (Q k + X k)`. -/
def lindleyFrom (r : ℝ) (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => r
  | k + 1 => max 0 (lindleyFrom r X k + X k)

/-- **Quiet slots** (`quietSlot`): the cell backlog is empty and the cell is quiet. -/
def quietSlot (Z₀ : ℕ) (A : ℕ → ℕ) (Quiet : ℕ → Prop) (k : ℕ) : Prop :=
  cellBacklog Z₀ A k = 0 ∧ Quiet k

/-- `lindleyFrom r X` is nonnegative for `r ≥ 0`. -/
theorem lindleyFrom_nonneg {r : ℝ} (hr : 0 ≤ r) (X : ℕ → ℝ) (k : ℕ) : 0 ≤ lindleyFrom r X k := by
  cases k with
  | zero => exact hr
  | succ k => exact le_max_left _ _

/-- The cast of a truncated `n - 1` is `max (n - 1) 0`. -/
theorem cast_sub_one_eq_max (n : ℕ) : ((n - 1 : ℕ) : ℝ) = max ((n : ℝ) - 1) 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_sub, Nat.cast_zero, zero_sub]
    exact (max_eq_right (by norm_num)).symm
  · rw [Nat.cast_sub hn, Nat.cast_one, max_eq_left]
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h]

/-- **The slowed queue dominates the backward age**
(`mul_backwardAge_le_slowQueue_sub_backlog`): if quiet cells have no arrivals, then for the
backward age `B` of the quiet slots, the backlog `Z = cellBacklog Z₀ A` and the slowed queue
`R = lindleyFrom Z₀ (slowIncrement Quiet A δ)`, `δ B k ≤ R k - Z k` for every `k`. Away from a
quiet slot, `R - Z` grows by at least `δ`: a quiet cell lowers `Z` by one and `R` by `1 - δ`;
another cell raises `Z` by at most `max (A k) 1 - 1` and `R` by `max (A k) 1 - (1 - δ)`. -/
theorem mul_backwardAge_le_slowQueue_sub_backlog {Z₀ : ℕ} {A : ℕ → ℕ} {Quiet : ℕ → Prop}
    (hquiet : ∀ k, Quiet k → A k = 0) (δ : ℝ) (k : ℕ) :
    δ * backwardAge (quietSlot Z₀ A Quiet) k
      ≤ lindleyFrom Z₀ (slowIncrement Quiet A δ) k - cellBacklog Z₀ A k := by
  induction k with
  | zero => simp only [backwardAge_zero, Nat.cast_zero, mul_zero, lindleyFrom, cellBacklog,
      sub_self, le_refl]
  | succ k ih =>
    set R := lindleyFrom Z₀ (slowIncrement Quiet A δ) with hR_def
    have hR1 : R k + slowIncrement Quiet A δ k ≤ R (k + 1) := le_max_right _ _
    have hR0 : 0 ≤ R (k + 1) := le_max_left _ _
    have hZ : ((cellBacklog Z₀ A (k + 1) : ℕ) : ℝ)
        = max ((cellBacklog Z₀ A k : ℝ) + A k - 1) 0 := by
      rw [show cellBacklog Z₀ A (k + 1) = cellBacklog Z₀ A k + A k - 1 from rfl,
        cast_sub_one_eq_max, Nat.cast_add]
    by_cases hE : quietSlot Z₀ A Quiet k
    · have hZk : (cellBacklog Z₀ A k : ℝ) = 0 := by exact_mod_cast hE.1
      have hAk : (A k : ℝ) = 0 := by exact_mod_cast hquiet k hE.2
      rw [backwardAge_succ_of_pos hE, Nat.cast_zero, mul_zero, hZ, hZk, hAk,
        max_eq_right (by norm_num)]
      linarith only [hR0]
    · rw [backwardAge_succ_of_neg hE, Nat.cast_succ, hZ, mul_add, mul_one]
      have hZ0 : (0 : ℝ) ≤ cellBacklog Z₀ A k := Nat.cast_nonneg _
      have key : R k - cellBacklog Z₀ A k + δ
          ≤ R (k + 1) - max ((cellBacklog Z₀ A k : ℝ) + A k - 1) 0 := by
        by_cases hQ : Quiet k
        · have hAk : (A k : ℝ) = 0 := by exact_mod_cast hquiet k hQ
          have hZpos : cellBacklog Z₀ A k ≠ 0 := fun h => hE ⟨h, hQ⟩
          have hZ1 : (1 : ℝ) ≤ cellBacklog Z₀ A k := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 hZpos
          have hX : slowIncrement Quiet A δ k = -(1 - δ) := by
            simp only [slowIncrement, hQ, ↓reduceIte]
          rw [hAk, add_zero, max_eq_left (by linarith only [hZ1])]
          rw [hX] at hR1
          linarith only [hR1]
        · have hX : slowIncrement Quiet A δ k = max (A k : ℝ) 1 - (1 - δ) := by
            simp only [slowIncrement, hQ, ↓reduceIte]
          have h1 : (A k : ℝ) ≤ max (A k : ℝ) 1 := le_max_left _ _
          have h2 : (1 : ℝ) ≤ max (A k : ℝ) 1 := le_max_right _ _
          have hmax : max ((cellBacklog Z₀ A k : ℝ) + A k - 1) 0
              ≤ cellBacklog Z₀ A k + max (A k : ℝ) 1 - 1 :=
            max_le (by linarith only [h1]) (by linarith only [h2, hZ0])
          rw [hX] at hR1
          linarith only [hR1, hmax]
      linarith only [ih, key]

/-- **The queue started at `r ≥ 0`** (`lindleyFrom_eq_max`):
`lindleyFrom r X k = max (lindleyFrom 0 X k) (r + ∑_{j<k} X j)`. -/
theorem lindleyFrom_eq_max {r : ℝ} (hr : 0 ≤ r) (X : ℕ → ℝ) (k : ℕ) :
    lindleyFrom r X k = max (lindleyFrom 0 X k) (r + ∑ j ∈ range k, X j) := by
  induction k with
  | zero =>
    simp only [lindleyFrom, range_zero, sum_empty, add_zero]
    exact (max_eq_right hr).symm
  | succ k ih =>
    simp only [lindleyFrom]
    rw [ih, sum_range_succ, ← max_add_add_right, ← add_assoc, max_assoc]

/-- **The transient of the initial backlog** (`slowQueue_le_zeroInit_add_posPart`):
`lindleyFrom r X k ≤ lindleyFrom 0 X k + max 0 (r + ∑_{j<k} X j)` for `r ≥ 0`. -/
theorem slowQueue_le_zeroInit_add_posPart {r : ℝ} (hr : 0 ≤ r) (X : ℕ → ℝ) (k : ℕ) :
    lindleyFrom r X k ≤ lindleyFrom 0 X k + max 0 (r + ∑ j ∈ range k, X j) := by
  rw [lindleyFrom_eq_max hr]
  have h0 := lindleyFrom_nonneg le_rfl X k
  exact max_le (le_add_of_nonneg_right (le_max_left _ _))
    (le_add_of_nonneg_of_le h0 (le_max_right _ _))

end SlowQueue

/-! ## The transient, almost surely -/

section Transient

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The queue started empty, `lindleyFrom 0 X`, is a `QueueDrift` queue when `X k` is known at
step `k + 1` and independent of `𝓕 k`. -/
theorem queueDrift_lindleyFrom (h𝓕 : Monotone 𝓕) (h𝓕le : ∀ n, 𝓕 n ≤ mΩ)
    (hXm : ∀ k, Measurable[𝓕 (k + 1)] (X k))
    (hind : ∀ k, Indep (𝓕 k) (MeasurableSpace.comap (X k) inferInstance) μ) :
    QueueDrift μ 𝓕 (fun k ω => lindleyFrom 0 (fun j => X j ω) k) X := by
  refine ⟨h𝓕, h𝓕le, fun n => ?_, hXm, hind, fun ω => rfl,
    fun n ω => lindleyFrom_nonneg le_rfl _ _, fun n ω => le_rfl⟩
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max ((ih.mono (h𝓕 n.le_succ) le_rfl).add (hXm n))

/-- The partial sums `∑_{j<k} X j` are known at step `k`. -/
theorem measurable_partialSum (h𝓕 : Monotone 𝓕) (hXm : ∀ k, Measurable[𝓕 (k + 1)] (X k))
    (k : ℕ) : Measurable[𝓕 k] fun ω => ∑ j ∈ range k, X j ω := by
  induction k with
  | zero => simp only [range_zero, sum_empty]; exact measurable_const
  | succ k ih =>
    simp only [sum_range_succ]
    exact (ih.mono (h𝓕 k.le_succ) le_rfl).add (hXm k)

/-- **Exponential moments of the partial sums** (`lintegral_exp_partialSum_le`): with increments
independent of the past and `∫ exp (α X k) ≤ ρ`, `∫ exp (α ∑_{j<k} X j) ≤ ρ ^ k`. -/
theorem lintegral_exp_partialSum_le (h𝓕 : Monotone 𝓕) (h𝓕le : ∀ n, 𝓕 n ≤ mΩ)
    (hXm : ∀ k, Measurable[𝓕 (k + 1)] (X k))
    (hind : ∀ k, Indep (𝓕 k) (MeasurableSpace.comap (X k) inferInstance) μ) {α ρ : ℝ}
    (hX1 : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (α * X k ω)) ∂μ ≤ ENNReal.ofReal ρ) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α * ∑ j ∈ range k, X j ω)) ∂μ ≤ ENNReal.ofReal ρ ^ k := by
  induction k with
  | zero => simp only [range_zero, sum_empty, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
      lintegral_const, measure_univ, mul_one, pow_zero, le_refl]
  | succ k ih =>
    have hS := measurable_partialSum h𝓕 hXm k
    have hφ : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (α * x)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.const_mul α).exp
    have hind' : IndepFun (fun ω => ENNReal.ofReal (Real.exp (α * ∑ j ∈ range k, X j ω)))
        (fun ω => ENNReal.ofReal (Real.exp (α * X k ω))) μ :=
      ((IndepFun_iff_Indep _ (X k) μ).2
        (indep_of_indep_of_le_left (hind k) hS.comap_le)).comp hφ hφ
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (α * ∑ j ∈ range (k + 1), X j ω)) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (α * ∑ j ∈ range k, X j ω))
            * ENNReal.ofReal (Real.exp (α * X k ω)) ∂μ := by
          refine lintegral_congr fun ω => ?_
          rw [sum_range_succ, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (α * ∑ j ∈ range k, X j ω)) ∂μ)
            * ∫⁻ ω, ENNReal.ofReal (Real.exp (α * X k ω)) ∂μ :=
          lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
            (hφ.comp (hS.mono (h𝓕le k) le_rfl)) (hφ.comp ((hXm k).mono (h𝓕le (k + 1)) le_rfl))
            hind'
      _ ≤ ENNReal.ofReal ρ ^ k * ENNReal.ofReal ρ := mul_le_mul' ih (hX1 k)
      _ = ENNReal.ofReal ρ ^ (k + 1) := (pow_succ _ _).symm

/-- **The partial sums drift to `-∞` summably** (`ae_tsum_exp_partialSum_lt_top`): under the
hypotheses of `lintegral_exp_partialSum_le` with `ρ < 1`, almost surely
`∑_k exp (α ∑_{j<k} X j) < ∞`. -/
theorem ae_tsum_exp_partialSum_lt_top (h𝓕 : Monotone 𝓕) (h𝓕le : ∀ n, 𝓕 n ≤ mΩ)
    (hXm : ∀ k, Measurable[𝓕 (k + 1)] (X k))
    (hind : ∀ k, Indep (𝓕 k) (MeasurableSpace.comap (X k) inferInstance) μ) {α ρ : ℝ}
    (hρ : ρ < 1)
    (hX1 : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (α * X k ω)) ∂μ ≤ ENNReal.ofReal ρ) :
    ∀ᵐ ω ∂μ, ∑' k, ENNReal.ofReal (Real.exp (α * ∑ j ∈ range k, X j ω)) < ⊤ := by
  have hm : ∀ k, AEMeasurable
      (fun ω => ENNReal.ofReal (Real.exp (α * ∑ j ∈ range k, X j ω))) μ := fun k =>
    (ENNReal.measurable_ofReal.comp (((measurable_partialSum h𝓕 hXm k).mono (h𝓕le k)
      le_rfl).const_mul α).exp).aemeasurable
  refine ae_lt_top' (AEMeasurable.tsum hm) ?_
  rw [lintegral_tsum hm]
  refine ne_top_of_le_ne_top ?_
    (tsum_le_tsum fun k => lintegral_exp_partialSum_le h𝓕 h𝓕le hXm hind hX1 k)
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 hρ)).ne'

/-- **Long-run exponential moment of a queue started at `r ≥ 0`**
(`ae_limsup_avg_exp_lindleyFrom_le`): under the hypotheses of `ae_limsup_avg_exp_queue_le`,
almost surely the long-run average of `exp (α lindleyFrom (r ω) X k)` is at most
`1 / (1 - ρ)`: the queue is `max (Q₀ k) (r + ∑_{j<k} X j)`, and the second term contributes
`exp (α r) ∑_k exp (α ∑_{j<k} X j) < ∞` in all, which vanishes in the average. -/
theorem ae_limsup_avg_exp_lindleyFrom_le (h𝓕 : Monotone 𝓕) (h𝓕le : ∀ n, 𝓕 n ≤ mΩ)
    (hXm : ∀ k, Measurable[𝓕 (k + 1)] (X k))
    (hind : ∀ k, Indep (𝓕 k) (MeasurableSpace.comap (X k) inferInstance) μ)
    {r : Ω → ℝ} (hr : ∀ ω, 0 ≤ r ω) {α ρ ρ₂ : ℝ} (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hρ₂0 : 0 ≤ ρ₂) (hρ₂ : ρ₂ < 1)
    (hX1 : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (α * X k ω)) ∂μ ≤ ENNReal.ofReal ρ)
    (hX2 : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * α * X k ω)) ∂μ ≤ ENNReal.ofReal ρ₂) :
    ∀ᵐ ω ∂μ, limsup (fun N : ℕ =>
      (∑ k ∈ range N, ENNReal.ofReal (Real.exp (α * lindleyFrom (r ω) (fun j => X j ω) k)))
        / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (1 / (1 - ρ)) := by
  filter_upwards [ae_limsup_avg_exp_queue_le (queueDrift_lindleyFrom h𝓕 h𝓕le hXm hind) hα hρ0
    hρ hρ₂0 hρ₂ hX1 hX2, ae_tsum_exp_partialSum_lt_top h𝓕 h𝓕le hXm hind hρ hX1] with ω h1 h2
  set c := ENNReal.ofReal (Real.exp (α * r ω))
    * ∑' k, ENNReal.ofReal (Real.exp (α * ∑ j ∈ range k, X j ω)) with hc_def
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2.ne
  have hpt : ∀ k, ENNReal.ofReal (Real.exp (α * lindleyFrom (r ω) (fun j => X j ω) k))
      ≤ ENNReal.ofReal (Real.exp (α * lindleyFrom 0 (fun j => X j ω) k))
        + ENNReal.ofReal (Real.exp (α * r ω))
          * ENNReal.ofReal (Real.exp (α * ∑ j ∈ range k, X j ω)) := fun k => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, lindleyFrom_eq_max (hr ω)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (lindleyFrom 0 (fun j => X j ω) k) (r ω + ∑ j ∈ range k, X j ω) with h | h
    · rw [max_eq_right h, ← mul_add]
      linarith only [Real.exp_pos (α * lindleyFrom 0 (fun j => X j ω) k)]
    · rw [max_eq_left h]; linarith only [Real.exp_pos (α * r ω + α * ∑ j ∈ range k, X j ω)]
  have hsum : ∀ N : ℕ, (∑ k ∈ range N,
      ENNReal.ofReal (Real.exp (α * lindleyFrom (r ω) (fun j => X j ω) k))) / (N : ℝ≥0∞)
      ≤ (∑ k ∈ range N, ENNReal.ofReal (Real.exp (α * lindleyFrom 0 (fun j => X j ω) k)))
          / (N : ℝ≥0∞) + c / (N : ℝ≥0∞) := fun N => by
    rw [← ENNReal.add_div]
    refine ENNReal.div_le_div_right ((sum_le_sum fun k _ => hpt k).trans ?_) _
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add le_rfl (mul_le_mul' le_rfl (sum_le_tsum _))
  have hzero : Tendsto (fun N : ℕ => c / (N : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hc)
  calc limsup (fun N : ℕ => (∑ k ∈ range N,
        ENNReal.ofReal (Real.exp (α * lindleyFrom (r ω) (fun j => X j ω) k))) / (N : ℝ≥0∞))
        atTop
      ≤ limsup ((fun N : ℕ => (∑ k ∈ range N,
          ENNReal.ofReal (Real.exp (α * lindleyFrom 0 (fun j => X j ω) k))) / (N : ℝ≥0∞))
          + fun N : ℕ => c / (N : ℝ≥0∞)) atTop :=
        limsup_le_limsup (Eventually.of_forall hsum)
    _ = _ := ENNReal.limsup_add_of_right_tendsto_zero hzero _
    _ ≤ _ := h1

/-- **The initial backlog is forgotten** (`ae_eventually_lindleyFrom_eq_zeroInit`): under the
hypotheses of `ae_tsum_exp_partialSum_lt_top` with `α > 0`, almost surely the queue started at
`r ω ≥ 0` equals the queue started at `0` from some step on. -/
theorem ae_eventually_lindleyFrom_eq_zeroInit (h𝓕 : Monotone 𝓕) (h𝓕le : ∀ n, 𝓕 n ≤ mΩ)
    (hXm : ∀ k, Measurable[𝓕 (k + 1)] (X k))
    (hind : ∀ k, Indep (𝓕 k) (MeasurableSpace.comap (X k) inferInstance) μ)
    {r : Ω → ℝ} (hr : ∀ ω, 0 ≤ r ω) {α ρ : ℝ} (hα : 0 < α) (hρ : ρ < 1)
    (hX1 : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (α * X k ω)) ∂μ ≤ ENNReal.ofReal ρ) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
      lindleyFrom (r ω) (fun j => X j ω) k = lindleyFrom 0 (fun j => X j ω) k := by
  filter_upwards [ae_tsum_exp_partialSum_lt_top h𝓕 h𝓕le hXm hind hρ hX1] with ω h
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-(α * r ω))) :=
    ENNReal.ofReal_pos.2 (Real.exp_pos _)
  filter_upwards [(tendsto_order.1 h0).2 _ hpos] with k hk
  rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp] at hk
  rw [lindleyFrom_eq_max (hr ω), max_eq_left]
  have hneg : r ω + ∑ j ∈ range k, X j ω < 0 := by
    by_contra hge
    push Not at hge
    nlinarith only [hk, hge, hα]
  exact hneg.le.trans (lindleyFrom_nonneg le_rfl _ k)

end Transient

/-! ## Long-run costs of the forward waits -/

section ForwardCost

variable {E : ℕ → Prop}

/-- **The quadratic tail cost** (`quadTail`): `a j + b j²` when `j ≥ K`, and `0` otherwise. -/
def quadTail (a b K : ℝ) (j : ℕ) : ℝ := if K ≤ (j : ℝ) then a * j + b * (j : ℝ) ^ 2 else 0

/-- **The constant of the quadratic tail cost** (`quadTailConst`): with `β = α δ / 2`,
`(a / (e β) + 4 b / (e² β²)) exp (-β K)`. -/
def quadTailConst (α δ a b K : ℝ) : ℝ :=
  (a / (Real.exp 1 * (α * δ / 2)) + 4 * b / (Real.exp 1 ^ 2 * (α * δ / 2) ^ 2))
    * Real.exp (-(α * δ / 2) * K)

/-- `quadTail a b K j ≤ quadTailConst α δ a b K · exp (α R)` when `δ j ≤ R`. -/
theorem quadTail_le_of_mul_le {α δ a b K R : ℝ} (hα : 0 < α) (hδ : 0 < δ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {j : ℕ} (hj : δ * j ≤ R) :
    quadTail a b K j ≤ quadTailConst α δ a b K * Real.exp (α * R) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hq : (j : ℝ) ≤ R / δ := by rw [le_div_iff₀ hδ]; linarith only [hj]
  have hC : 0 ≤ quadTailConst α δ a b K := by unfold quadTailConst; positivity
  unfold quadTail
  split_ifs with hK
  · calc a * j + b * (j : ℝ) ^ 2 ≤ a * (R / δ) + b * (R / δ) ^ 2 := by
          have hsq : (j : ℝ) ^ 2 ≤ (R / δ) ^ 2 := pow_le_pow_left₀ hj0 hq 2
          nlinarith only [hsq, hq, ha, hb]
      _ ≤ quadTailConst α δ a b K * Real.exp (α * δ * (R / δ)) :=
          quad_le_exp_tail (mul_pos hα hδ) ha hb (hj0.trans hq) (hK.trans hq)
      _ = _ := by rw [show α * δ * (R / δ) = α * R by field_simp]
  · exact mul_nonneg hC (Real.exp_pos _).le

/-- **Growth from a long-run average** (`exists_exp_le_of_limsup_avg`): if the long-run average of
`exp (v k)` is at most `C₀ < ∞`, then `exp (v k) ≤ (C₀ + 1) (k + 1)` from some `k` on. -/
theorem exists_exp_le_of_limsup_avg {v : ℕ → ℝ} {C₀ : ℝ≥0∞} (hC₀ : C₀ ≠ ⊤)
    (h : limsup (fun N : ℕ => (∑ k ∈ range N, ENNReal.ofReal (Real.exp (v k))) / (N : ℝ≥0∞))
      atTop ≤ C₀) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, Real.exp (v k) ≤ (C₀.toReal + 1) * (k + 1) := by
  have hlt := lt_of_le_of_lt h (ENNReal.lt_add_right hC₀ one_ne_zero)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlt)
  refine ⟨k₀, fun k hk => ?_⟩
  have h1 := hk₀ (k + 1) (by omega)
  rw [ENNReal.div_lt_iff (Or.inl (by exact_mod_cast (Nat.succ_ne_zero k)))
    (Or.inl (ENNReal.natCast_ne_top _))] at h1
  have h2 : ENNReal.ofReal (Real.exp (v k))
      ≤ ∑ j ∈ range (k + 1), ENNReal.ofReal (Real.exp (v j)) :=
    single_le_sum (f := fun j => ENNReal.ofReal (Real.exp (v j))) (fun j _ => zero_le)
      (mem_range.2 (Nat.lt_succ_self k))
  have h3 : (C₀ + 1) * ((k + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((C₀.toReal + 1) * (k + 1)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
      ENNReal.ofReal_toReal hC₀, ENNReal.ofReal_one]
    norm_cast
  rw [h3] at h1
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 (h2.trans_lt h1)).le

/-- `(c x)² / 2 ≤ exp (c y)` for `0 ≤ c`, `0 ≤ x ≤ y`. -/
theorem sq_div_two_le_exp {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (c * x) ^ 2 / 2 ≤ Real.exp (c * y) := by
  have h1 : 0 ≤ c * x := mul_nonneg hc hx
  have h2 : c * x ≤ c * y := mul_le_mul_of_nonneg_left hxy hc
  have h3 := Real.quadratic_le_exp_of_nonneg (h1.trans h2)
  have h4 : (c * x) ^ 2 ≤ (c * y) ^ 2 := pow_le_pow_left₀ h1 h2 2
  nlinarith only [h3, h4, h1, h2]

/-- **Quiet slots recur** (`exists_forall_of_exp_backwardAge_le`): if
`exp (c B k) ≤ C' (k + 1)` from some `k` on, with `c > 0`, then after every `k` there is an
`E`-slot: otherwise `B` would grow linearly. -/
theorem exists_forall_of_exp_backwardAge_le {c C' : ℝ} (hc : 0 < c) {k₀ : ℕ}
    (h : ∀ k ≥ k₀, Real.exp (c * backwardAge E k) ≤ C' * (k + 1)) (k : ℕ) :
    ∃ j, E (k + j) := by
  by_contra hne
  push Not at hne
  set i : ℕ := k₀ + ⌈(|C'| * (k + 2) + 1) / (c ^ 2 / 2)⌉₊ + 1 with hi_def
  have hi1 : (1 : ℝ) ≤ i := by
    rw [hi_def]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k₀,
      Nat.cast_nonneg (α := ℝ) ⌈(|C'| * (k + 2) + 1) / (c ^ 2 / 2)⌉₊]
  have hic : (|C'| * (k + 2) + 1) ≤ c ^ 2 / 2 * i := by
    have hceil := Nat.le_ceil ((|C'| * (k + 2) + 1) / (c ^ 2 / 2))
    rw [div_le_iff₀ (by positivity)] at hceil
    have : (⌈(|C'| * (k + 2) + 1) / (c ^ 2 / 2)⌉₊ : ℝ) ≤ i := by
      rw [hi_def]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) k₀]
    nlinarith only [hceil, this, hc]
  have hB : (i : ℝ) ≤ backwardAge E (k + i) := by
    rw [backwardAge_add_of_forall_not k i (fun m _ => hne m)]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (backwardAge E k)]
  have h1 := h (k + i) (by omega)
  have h2 := sq_div_two_le_exp hc.le (Nat.cast_nonneg i) hB
  push_cast at h1
  have hC' : C' * ((k : ℝ) + i + 1) ≤ |C'| * ((k : ℝ) + i + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity)
  have hkey : |C'| * ((k : ℝ) + i + 1) + i ≤ (|C'| * (k + 2) + 1) * i := by
    have h3 : 0 ≤ |C'| * (((k : ℝ) + 1) * ((i : ℝ) - 1)) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (by linarith only [hi1]))
    linarith only [h3]
  nlinarith only [h1, h2, hC', hkey, hic, hi1]

/-- **Forward waits are small** (`eventually_forwardWait_le`): if quiet slots recur and
`exp (c B k) ≤ C' (k + 1)` from some `k` on, with `c > 0`, then for every `ε > 0`, eventually
`F N ≤ ε N`: the backward age reached at the next quiet slot is at least `F N`. -/
theorem eventually_forwardWait_le (hinf : ∀ k, ∃ j, E (k + j)) {c C' : ℝ} (hc : 0 < c)
    (hC' : 0 ≤ C') {k₀ : ℕ} (h : ∀ k ≥ k₀, Real.exp (c * backwardAge E k) ≤ C' * (k + 1))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N in atTop, (forwardWait E N : ℝ) ≤ ε * N := by
  set Mε : ℝ := C' * (1 / ε + 2) / (c ^ 2 / 2) with hMε
  refine eventually_atTop.2 ⟨k₀ + ⌈Mε / ε⌉₊ + 1, fun N hN => ?_⟩
  by_contra hlt
  push Not at hlt
  set w := forwardWait E N with hw
  obtain ⟨-, hmin⟩ := forwardWait_spec (hinf N)
  have hBw : (w : ℝ) ≤ backwardAge E (N + w) := by
    rw [backwardAge_add_of_forall_not N w hmin]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (backwardAge E N)]
  have h1 := h (N + w) (by omega)
  have h2 := sq_div_two_le_exp hc.le (Nat.cast_nonneg w) hBw
  push_cast at h1
  have hNε : Mε / ε + 1 ≤ (N : ℝ) := by
    have hceil := Nat.le_ceil (Mε / ε)
    have : (k₀ + ⌈Mε / ε⌉₊ + 1 : ℕ) ≤ N := hN
    have h' : ((k₀ + ⌈Mε / ε⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at h'
    linarith only [hceil, h', Nat.cast_nonneg (α := ℝ) k₀]
  have hεN : Mε + ε ≤ ε * N := by
    have := mul_le_mul_of_nonneg_left hNε hε.le
    rw [mul_add, mul_one, mul_div_cancel₀ _ hε.ne'] at this
    linarith only [this]
  have hw1 : (1 : ℝ) ≤ w := by
    have hpos : (0 : ℝ) < w := by
      have hM0 : 0 ≤ Mε := by rw [hMε]; positivity
      linarith only [hlt, hεN, hM0, hε]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hpos.ne')
  have hNw : (N : ℝ) * ε < w := by linarith only [hlt]
  have hbound : C' * ((N : ℝ) + w + 1) ≤ C' * (1 / ε + 2) * w := by
    have hN' : (N : ℝ) ≤ w / ε := by rw [le_div_iff₀ hε]; linarith only [hNw]
    have : (N : ℝ) + w + 1 ≤ (1 / ε + 2) * w := by
      have : w / ε = 1 / ε * w := by ring
      nlinarith only [hN', this, hw1]
    nlinarith only [this, hC']
  have hMeq : c ^ 2 / 2 * Mε = C' * (1 / ε + 2) := by
    rw [hMε]; field_simp
  have hwM : (w : ℝ) ≤ Mε := by
    have h3 : c ^ 2 / 2 * (w : ℝ) ^ 2 ≤ c ^ 2 / 2 * Mε * w := by
      rw [hMeq]; nlinarith only [h1, h2, hbound]
    have hc2 : 0 < c ^ 2 / 2 := by positivity
    have h4 : c ^ 2 / 2 * w * (w - Mε) ≤ 0 := by nlinarith only [h3]
    have h5 : 0 < c ^ 2 / 2 * w := by positivity
    nlinarith only [h4, h5]
  linarith only [hwM, hlt, hεN, hε]

/-- **Long-run cost of forward waits, deterministically**
(`limsup_avg_forwardWait_quad_tail_le_of`): if `δ B k ≤ R k` with `R ≥ 0`, and the long-run
average of `exp (α R k)` is at most `C₀ < ∞`, then the long-run average of `quadTail a b K (F k)`
is at most `quadTailConst α δ a b K · C₀`. -/
theorem limsup_avg_forwardWait_quad_tail_le_of {R : ℕ → ℝ} {α δ a b K : ℝ} (hα : 0 < α)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hBR : ∀ k, δ * backwardAge E k ≤ R k)
    {C₀ : ℝ≥0∞} (hC₀ : C₀ ≠ ⊤)
    (hRlim : limsup (fun N : ℕ => (∑ k ∈ range N, ENNReal.ofReal (Real.exp (α * R k)))
      / (N : ℝ≥0∞)) atTop ≤ C₀) :
    limsup (fun N : ℕ => (∑ k ∈ range N, ENNReal.ofReal (quadTail a b K (forwardWait E k)))
      / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (quadTailConst α δ a b K) * C₀ := by
  obtain ⟨k₀, hk₀⟩ := exists_exp_le_of_limsup_avg hC₀ hRlim
  set C' := C₀.toReal + 1 with hC'_def
  have hC' : 0 ≤ C' := by positivity
  have hexpB : ∀ k ≥ k₀, Real.exp (α * δ * backwardAge E k) ≤ C' * (k + 1) := fun k hk =>
    (Real.exp_le_exp.2 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hBR k) hα.le)).trans
      (hk₀ k hk)
  have hinf := exists_forall_of_exp_backwardAge_le (mul_pos hα hδ) hexpB
  set Y : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (α * R k)) with hY_def
  have hpath : ∀ N : ℕ, (∑ k ∈ range N, ENNReal.ofReal (quadTail a b K (forwardWait E k)))
      / (N : ℝ≥0∞) ≤ ENNReal.ofReal (quadTailConst α δ a b K)
        * ((∑ k ∈ range (N + forwardWait E N + 1), Y k) / (N : ℝ≥0∞)) := fun N => by
    rw [← mul_div_assoc, mul_sum]
    refine ENNReal.div_le_div_right ((sum_forwardWait_le_sum_backwardAge_shift
      (fun j => ENNReal.ofReal (quadTail a b K j)) N (hinf N)).trans
      (sum_le_sum fun k _ => ?_)) _
    show ENNReal.ofReal (quadTail a b K (backwardAge E k))
      ≤ ENNReal.ofReal (quadTailConst α δ a b K) * ENNReal.ofReal (Real.exp (α * R k))
    rw [← ENNReal.ofReal_mul (by unfold quadTailConst; positivity)]
    exact ENNReal.ofReal_le_ofReal (quadTail_le_of_mul_le hα hδ ha hb (hBR k))
  have hε : ∀ j : ℕ, limsup (fun N : ℕ => (∑ k ∈ range (N + forwardWait E N + 1), Y k)
      / (N : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (1 + 1 / ((j : ℝ) + 1)) * C₀ := fun j => by
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_forwardWait_le hinf (mul_pos hα hδ) hC'
      hexpB hpos)
    refine limsup_sum_index_le
      (tendsto_atTop_mono (fun N => by show N ≤ N + forwardWait E N + 1; omega) tendsto_id)
      (a := 1 + 1 / ((j : ℝ) + 1)) (b := (((range N₀).sup (forwardWait E) : ℕ) : ℝ) + 1)
      (fun N => ?_) hC₀ hRlim
    push_cast
    rw [add_mul, one_mul]
    by_cases h : N₀ ≤ N
    · have := hN₀ N h
      have h0 : (0 : ℝ) ≤ ((range N₀).sup (forwardWait E) : ℕ) := Nat.cast_nonneg _
      linarith only [this, h0]
    · have hle : forwardWait E N ≤ (range N₀).sup (forwardWait E) :=
        le_sup (f := forwardWait E) (mem_range.2 (not_le.1 h))
      have : (forwardWait E N : ℝ) ≤ ((range N₀).sup (forwardWait E) : ℕ) := by
        exact_mod_cast hle
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hj : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := hpos.le
      nlinarith only [this, hN0, hj]
  have hlim : limsup (fun N : ℕ => (∑ k ∈ range (N + forwardWait E N + 1), Y k)
      / (N : ℝ≥0∞)) atTop ≤ C₀ := by
    have hT : Tendsto (fun j : ℕ => ENNReal.ofReal (1 + 1 / ((j : ℝ) + 1)) * C₀) atTop
        (𝓝 (ENNReal.ofReal (1 + 0) * C₀)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)) (Or.inr hC₀)
    rw [add_zero, ENNReal.ofReal_one, one_mul] at hT
    exact ge_of_tendsto' hT hε
  calc limsup (fun N : ℕ => (∑ k ∈ range N, ENNReal.ofReal (quadTail a b K (forwardWait E k)))
        / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun N : ℕ => ENNReal.ofReal (quadTailConst α δ a b K)
          * ((∑ k ∈ range (N + forwardWait E N + 1), Y k) / (N : ℝ≥0∞))) atTop :=
        limsup_le_limsup (Eventually.of_forall hpath)
    _ = ENNReal.ofReal (quadTailConst α δ a b K)
          * limsup (fun N : ℕ => (∑ k ∈ range (N + forwardWait E N + 1), Y k)
            / (N : ℝ≥0∞)) atTop :=
        ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl hlim

end ForwardCost

/-! ## Random cells -/

section Cells

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Slowed cells** (`SlowCells`): integer arrivals `A k` and quiet cells `Quiet k`, with no
arrivals in a quiet cell, whose slowed increments `X k = slowIncrement (Quiet · ω) (A · ω) δ k`
are known at step `k + 1` of the filtration `𝓕` and independent of `𝓕 k`, with
`∫ exp (α X k) ≤ ρ < 1` and `∫ exp (2 α X k) ≤ ρ₂ < 1`. -/
structure SlowCells (μ : Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (A : ℕ → Ω → ℕ)
    (Quiet : ℕ → Ω → Prop) (δ α ρ ρ₂ : ℝ) : Prop where
  /-- What is known grows with `k`. -/
  mono : Monotone 𝓕
  /-- Every `𝓕 k` is coarser than the σ-algebra of `Ω`. -/
  le : ∀ k, 𝓕 k ≤ mΩ
  /-- Quiet cells have no arrivals. -/
  quiet : ∀ k ω, Quiet k ω → A k ω = 0
  /-- The slowing is positive. -/
  delta_pos : 0 < δ
  /-- The tilt is positive. -/
  alpha_pos : 0 < α
  /-- `0 ≤ ρ`. -/
  rho_nonneg : 0 ≤ ρ
  /-- `ρ < 1`. -/
  rho_lt_one : ρ < 1
  /-- `0 ≤ ρ₂`. -/
  rho2_nonneg : 0 ≤ ρ₂
  /-- `ρ₂ < 1`. -/
  rho2_lt_one : ρ₂ < 1
  /-- The slowed increment of cell `k` is known at step `k + 1`. -/
  measurable : ∀ k, Measurable[𝓕 (k + 1)] fun ω => slowIncrement (Quiet · ω) (A · ω) δ k
  /-- The slowed increment of cell `k` is independent of `𝓕 k`. -/
  indep : ∀ k, Indep (𝓕 k)
    (MeasurableSpace.comap (fun ω => slowIncrement (Quiet · ω) (A · ω) δ k) inferInstance) μ
  /-- `∫ exp (α X k) ≤ ρ`. -/
  mgf : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (α * slowIncrement (Quiet · ω) (A · ω) δ k)) ∂μ
    ≤ ENNReal.ofReal ρ
  /-- `∫ exp (2 α X k) ≤ ρ₂`. -/
  mgf_two : ∀ k, ∫⁻ ω,
    ENNReal.ofReal (Real.exp (2 * α * slowIncrement (Quiet · ω) (A · ω) δ k)) ∂μ
      ≤ ENNReal.ofReal ρ₂

/-- **Long-run cost of the forward waits to quiet slots**
(`ae_limsup_avg_forwardWait_quad_tail_le`): for slowed cells and any initial backlog `Z₀`,
almost surely the long-run average of `quadTail a b K (F k)`, with `F` the forward wait to the
quiet slots `quietSlot (Z₀ ω) (A · ω) (Quiet · ω)`, is at most
`quadTailConst α δ a b K / (1 - ρ)`. -/
theorem ae_limsup_avg_forwardWait_quad_tail_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝓕 : ℕ → MeasurableSpace Ω} {A : ℕ → Ω → ℕ} {Quiet : ℕ → Ω → Prop} {δ α ρ ρ₂ : ℝ}
    (hS : SlowCells μ 𝓕 A Quiet δ α ρ ρ₂) (Z₀ : Ω → ℕ) {a b K : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ∀ᵐ ω ∂μ, limsup (fun N : ℕ => (∑ k ∈ range N, ENNReal.ofReal
      (quadTail a b K (forwardWait (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) k))) / (N : ℝ≥0∞))
        atTop ≤ ENNReal.ofReal (quadTailConst α δ a b K) * ENNReal.ofReal (1 / (1 - ρ)) := by
  filter_upwards [ae_limsup_avg_exp_lindleyFrom_le
    (X := fun k ω => slowIncrement (Quiet · ω) (A · ω) δ k) hS.mono hS.le hS.measurable hS.indep
    (r := fun ω => (Z₀ ω : ℝ)) (fun ω => Nat.cast_nonneg _) hS.alpha_pos hS.rho_nonneg
    hS.rho_lt_one hS.rho2_nonneg hS.rho2_lt_one hS.mgf hS.mgf_two] with ω hω
  refine limsup_avg_forwardWait_quad_tail_le_of hS.alpha_pos hS.delta_pos ha hb (fun k => ?_)
    ENNReal.ofReal_ne_top hω
  have h := mul_backwardAge_le_slowQueue_sub_backlog (Z₀ := Z₀ ω) (A := (A · ω))
    (Quiet := (Quiet · ω)) (fun k => hS.quiet k ω) δ k
  have hZ : (0 : ℝ) ≤ cellBacklog (Z₀ ω) (A · ω) k := Nat.cast_nonneg _
  exact h.trans (sub_le_self _ hZ)

/-- The cell backlog is measurable. -/
theorem measurable_cellBacklog {Z₀ : Ω → ℕ} {A : ℕ → Ω → ℕ} (hZ : Measurable Z₀)
    (hA : ∀ k, Measurable (A k)) (k : ℕ) : Measurable fun ω => cellBacklog (Z₀ ω) (A · ω) k := by
  induction k with
  | zero => exact hZ
  | succ k ih =>
    exact (measurable_of_countable fun p : ℕ × ℕ => p.1 + p.2 - 1).comp (ih.prodMk (hA k))

/-- The quiet slots are measurable events. -/
theorem measurableSet_quietSlot {Z₀ : Ω → ℕ} {A : ℕ → Ω → ℕ} {Quiet : ℕ → Ω → Prop}
    (hZ : Measurable Z₀) (hA : ∀ k, Measurable (A k)) (hQ : ∀ k, MeasurableSet {ω | Quiet k ω})
    (k : ℕ) : MeasurableSet {ω | quietSlot (Z₀ ω) (A · ω) (Quiet · ω) k} :=
  ((measurable_cellBacklog hZ hA k) (measurableSet_singleton 0)).inter (hQ k)

/-- The forward wait to measurable events is measurable. -/
theorem measurable_forwardWait {E : Ω → ℕ → Prop} (hE : ∀ j, MeasurableSet {ω | E ω j})
    (k : ℕ) : Measurable fun ω => forwardWait (E ω) k := by
  refine measurable_to_countable' fun n => ?_
  have hex : MeasurableSet {ω | ∃ j, E ω (k + j)} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j => hE (k + j)
  have hfirst : MeasurableSet {ω | E ω (k + n) ∧ ∀ i < n, ¬E ω (k + i)} := by
    rw [Set.ofPred_and]
    refine (hE _).inter ?_
    have h : {ω | ∀ i < n, ¬E ω (k + i)} = ⋂ i ∈ {i : ℕ | i < n}, {ω | E ω (k + i)}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    rw [h]
    exact MeasurableSet.biInter (Set.finite_lt_nat n).countable fun i _ => (hE _).compl
  have heq : (fun ω => forwardWait (E ω) k) ⁻¹' {n}
      = ({ω | ∃ j, E ω (k + j)} ∩ {ω | E ω (k + n) ∧ ∀ i < n, ¬E ω (k + i)})
        ∪ ({ω | ∃ j, E ω (k + j)}ᶜ ∩ {_ω | n = 0}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_compl_iff]
    by_cases h : ∃ j, E ω (k + j)
    · simp only [h, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro rfl
        exact forwardWait_spec h
      · rintro ⟨h1, h2⟩
        exact forwardWait_eq k n h1 h2
    · have h0 : forwardWait (E ω) k = 0 := by
        unfold forwardWait
        exact dite_eq_right h
      simp only [h, false_and, not_false_eq_true, true_and, false_or, h0]
      exact eq_comm
  rw [heq]
  exact (hex.inter hfirst).union (hex.compl.inter (MeasurableSet.const _))

/-- The cost `ofReal (quadTail a b K (F k))` of the forward wait to the quiet slots is
measurable. -/
theorem measurable_quadTail_forwardWait {Z₀ : Ω → ℕ} {A : ℕ → Ω → ℕ} {Quiet : ℕ → Ω → Prop}
    (hZ : Measurable Z₀) (hA : ∀ k, Measurable (A k)) (hQ : ∀ k, MeasurableSet {ω | Quiet k ω})
    (a b K : ℝ) (k : ℕ) : Measurable fun ω => ENNReal.ofReal
      (quadTail a b K (forwardWait (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) k)) :=
  (measurable_of_countable fun j : ℕ => ENNReal.ofReal (quadTail a b K j)).comp
    (measurable_forwardWait (measurableSet_quietSlot hZ hA hQ) k)

end Cells

/-! ## Frames grouped into cells -/

section Grouping

/-- **Grouping into cells** (`sum_range_mul_div_eq`): `∑_{n < c q} y (n / c) = c ∑_{k<q} y k`. -/
theorem sum_range_mul_div_eq {M : Type*} [AddCommMonoid M] (y : ℕ → M) {c : ℕ} (hc : 0 < c)
    (q : ℕ) : ∑ n ∈ range (c * q), y (n / c) = c • ∑ k ∈ range q, y k := by
  induction q with
  | zero => simp only [mul_zero, range_zero, sum_empty, smul_zero]
  | succ q ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ, smul_add]
    congr 1
    rw [sum_congr rfl fun x hx => by
      rw [Nat.mul_add_div hc, Nat.div_eq_of_lt (mem_range.1 hx), add_zero], sum_const,
      card_range]

/-- **Long-run averages over frames grouped `c` to a cell** (`limsup_avg_comp_div_le`): the
long-run average over frames `n` of `y (n / c)` is at most the long-run average of `y` over
cells. -/
theorem limsup_avg_comp_div_le (y : ℕ → ℝ≥0∞) {c : ℕ} (hc : 0 < c) :
    limsup (fun N : ℕ => (∑ n ∈ range N, y (n / c)) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun N : ℕ => (∑ k ∈ range N, y k) / (N : ℝ≥0∞)) atTop := by
  have hS : Monotone fun n => ∑ k ∈ range n, y k := fun _ _ h =>
    sum_le_sum_of_subset (range_subset_range.2 h)
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hct : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top c
  have hpt : ∀ N : ℕ, (∑ n ∈ range N, y (n / c)) / (N : ℝ≥0∞)
      ≤ (c : ℝ≥0∞) * ((∑ k ∈ range (N / c + 1), y k) / (N : ℝ≥0∞)) := fun N => by
    rw [← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    calc ∑ n ∈ range N, y (n / c) ≤ ∑ n ∈ range (c * (N / c + 1)), y (n / c) :=
          sum_le_sum_of_subset (range_subset_range.2 (Nat.lt_mul_div_succ N hc).le)
      _ = c • ∑ k ∈ range (N / c + 1), y k := sum_range_mul_div_eq y hc _
      _ = (c : ℝ≥0∞) * ∑ k ∈ range (N / c + 1), y k := nsmul_eq_mul _ _
  have hK : ∀ N : ℕ, ((N / c + 1 : ℕ) : ℝ≥0∞) ≤ (c : ℝ≥0∞)⁻¹ * N + 1 := fun N => by
    push_cast
    gcongr
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)]
    exact_mod_cast Nat.div_mul_le_self N c
  calc limsup (fun N : ℕ => (∑ n ∈ range N, y (n / c)) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun N : ℕ => (c : ℝ≥0∞)
          * ((∑ k ∈ range (N / c + 1), y k) / (N : ℝ≥0∞))) atTop :=
        limsup_le_limsup (Eventually.of_forall hpt)
    _ = (c : ℝ≥0∞) * limsup (fun N : ℕ => (∑ k ∈ range (N / c + 1), y k) / (N : ℝ≥0∞))
          atTop := ENNReal.limsup_const_mul_of_ne_top hct
    _ ≤ (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹
          * limsup (fun n : ℕ => (∑ k ∈ range n, y k) / (n : ℝ≥0∞)) atTop) :=
        mul_le_mul' le_rfl (limsup_comp_div_nat_le hS (ENNReal.inv_ne_zero.2 hct)
          (ENNReal.inv_ne_top.2 hc0) ENNReal.one_ne_top hK)
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]

end Grouping

/-! ## Long-run rates -/

section Rates

variable {H : Type} {R : ℕ}

/-- **Rate of the forward-wait cost** (`hasHybridRate_forwardWait_quad_tail`): if the accrued
process up to second `N` is at most the cost `quadTail a b K (F k)` of the first `Kc N` forward
waits, with `Kc N → ∞` and `Kc N ≤ a₀ N + b₀`, then it has long-run rate at most
`a₀ quadTailConst α δ a b K / (1 - ρ)`. -/
theorem hasHybridRate_forwardWait_quad_tail [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → Draw H R}
    {𝓕 : ℕ → MeasurableSpace Ω} {A : ℕ → Ω → ℕ} {Quiet : ℕ → Ω → Prop} {δ α ρ ρ₂ : ℝ}
    (hS : SlowCells P 𝓕 A Quiet δ α ρ ρ₂) {Z₀ : Ω → ℕ} (hZ : Measurable Z₀)
    (hA : ∀ k, Measurable (A k)) (hQ : ∀ k, MeasurableSet {ω | Quiet k ω}) {a b K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {X : Ω → ℕ → ℝ≥0∞} {Kc : ℕ → ℕ} (hKt : Tendsto Kc atTop atTop)
    {a₀ b₀ : ℝ} (hK : ∀ N, (Kc N : ℝ) ≤ a₀ * N + b₀)
    (hX : ∀ᵐ ω ∂P, ∀ N, X ω N ≤ ∑ k ∈ range (Kc N),
      ENNReal.ofReal (quadTail a b K (forwardWait (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) k))) :
    HasHybridRate m P D X (ENNReal.ofReal a₀
      * (ENNReal.ofReal (quadTailConst α δ a b K) * ENNReal.ofReal (1 / (1 - ρ)))) :=
  hasHybridRate_of_ae_limsup_le
    (fun k => (measurable_quadTail_forwardWait hZ hA hQ a b K k).aemeasurable) hKt hK hX
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ae_limsup_avg_forwardWait_quad_tail_le hS Z₀ ha hb)

/-- **Rate of the tail cost of bad frames from forward waits**
(`streaming_hasHybridRate_badTailCost_of_forwardWait`): with frames grouped `M` to a cell
(frame `n` in cell `n / M`), if almost surely the tail cost `badTailCost` of every frame `n`
that is not `Good` is at most `quadTail a b K (F (n / M))`, then the accrued tail cost has
long-run rate at most `e^{2κ} quadTailConst α δ a b K / (1 - ρ)`, with `κ` the clock
tolerance. This is the form of the tail-cost rate of the upper-bound spines. -/
theorem streaming_hasHybridRate_badTailCost_of_forwardWait [DecidableEq H] {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {𝓕 : ℕ → MeasurableSpace Ω} {A : ℕ → Ω → ℕ} {Quiet : ℕ → Ω → Prop} {δ α ρ ρ₂ : ℝ}
    (hS : SlowCells P 𝓕 A Quiet δ α ρ ρ₂) {Z₀ : Ω → ℕ} (hZ : Measurable Z₀)
    (hA : ∀ k, Measurable (A k)) (hQ : ∀ k, MeasurableSet {ω | Quiet k ω}) {a b K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {M : ℕ} (hM : 0 < M) (c : Weights) (L_cap : ℝ)
    (Good : Ω → ℕ → Prop) [∀ ω, DecidablePred (Good ω)] (Tail : Ω → Fin R → ℕ → ℝ)
    (hdom : ∀ᵐ ω ∂P, ∀ n, ¬ Good ω n →
      badTailCost c m.targetLatency L_cap (fun r => Tail ω r n)
        ≤ ENNReal.ofReal (quadTail a b K
          (forwardWait (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) (n / M)))) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => if Good ω n then 0
        else badTailCost c m.targetLatency L_cap (fun r => Tail ω r n)) N)
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance))
        * (ENNReal.ofReal (quadTailConst α δ a b K) * ENNReal.ofReal (1 / (1 - ρ)))) := by
  have _ := hD.prob
  have hrate := hasHybridRate_frames_of_limsup_avg hD hB
    (cost := fun ω n => ENNReal.ofReal (quadTail a b K
      (forwardWait (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) (n / M))))
    (fun n => (measurable_quadTail_forwardWait hZ hA hQ a b K (n / M)).aemeasurable)
    (lintegral_limsup_le_of_ae ((ae_limsup_avg_forwardWait_quad_tail_le hS Z₀ ha hb).mono
      fun ω hω => (limsup_avg_comp_div_le (fun k => ENNReal.ofReal (quadTail a b K
        (forwardWait (quietSlot (Z₀ ω) (A · ω) (Quiet · ω)) k))) hM).trans hω))
  refine hrate.of_ae_le ?_
  filter_upwards [hdom] with ω hω
  refine ⟨0, ENNReal.zero_ne_top, fun N => ?_⟩
  rw [add_zero]
  refine accruedFrames_mono _ (fun n => ?_) _
  by_cases hg : Good ω n
  · simp only [hg, ↓reduceIte]
    exact zero_le
  · simp only [hg, ↓reduceIte]
    exact hω n hg

end Rates

end Unisono.Solutions.Adaptive
