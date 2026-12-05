/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Find
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Following the leader pays at most twice the best fixed decision

A decision gives one level, out of `K + 1` ordered levels, to each coordinate of a finite set
`ι`. Rounds may have different lengths: `el e` is the length of all rounds before round `e`
together, in any unit, so round `e` has length `el (e + 1) - el e`, and holding decision `x`
for a round of length `d` costs `d * cost x`. A record `r` belongs to one coordinate `coord r`
and has a threshold `bucket r` and a weight `weight r ≥ 0`; it is late at a decision whose
level at that coordinate is below the threshold, and a late record costs its weight. A record
is used in round `use r`, where it is charged at the decision held in that round, and it
becomes known before round `stat r + 1`.

`cum n x` is the cost of holding `x` for the rounds before round `n` plus the weight of the
records known before round `n` that are late at `x`. A sequence of decisions follows the
leader when the decision of every round `e` minimises `cum e`. `paid x n` is what such a
sequence pays in its first `n` rounds: the cost of each decision held, plus the weight of each
record used that is late at the decision of its round.

The results hold for every sequence of records, with no assumption on how they arise, and for
every cost of holding that is submodular: `cost (x ⊔ y) + cost (x ⊓ y) ≤ cost x + cost y`.

* `Records.late_le`: the records used in the first `n` rounds that are late at the decision of
  their round weigh at most `cum n y - el n * amin` for every fixed decision `y`, where `amin`
  is a lower bound of the cost of holding, plus `card ι * K + 1` times a bound `F` on the
  weight of the records that are used but not yet known (`inFlight`).
* `Records.sum_cost_succ_le`: the decisions of rounds `1` to `n`, each held for the length of
  the round before it, cost at most `cum n y`.
* `Records.paid_le_two_mul_cum`: together, `paid x n` is at most `2 * cum n y - el n * amin`
  plus the cost of the first round, the term with `F`, and the largest cost of holding times
  the total growth of the lengths of the rounds. When the rounds grow in length by a fixed
  amount, the last three terms grow more slowly than `el n`.

The proof of `Records.late_le` has two parts.

* `Records.seen_mass_le`: the records below the last decision that were known in some round
  whose decision they were late at weigh at most `el n` times the cost of the last decision.
  This is where submodularity is used, by induction over the rounds backwards.
* The remaining records used are late at the last decision, or were not yet known in the last
  round whose decision was below their threshold; the latter were in flight in that round.

What this file does not show: it is about sequences of records and decisions only. Which
records a run of a solution produces, and what its playback costs, are for the caller to state.
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive.FollowLeader

open Finset

/-- A cost of holding each decision, and records that are late at some decisions. -/
structure Records (ι ρ : Type*) (K : ℕ) where
  /-- The cost of holding a decision for a round of length one. -/
  cost : (ι → Fin (K + 1)) → ℝ
  /-- The length of all rounds before a round, together. -/
  el : ℕ → ℝ
  /-- The records. -/
  recs : Finset ρ
  /-- The round in which a record is used. -/
  use : ρ → ℕ
  /-- The last round before which a record is not known. -/
  stat : ρ → ℕ
  /-- The coordinate of a record. -/
  coord : ρ → ι
  /-- The threshold of a record: it is late at levels below this. -/
  bucket : ρ → ℕ
  /-- The cost of a record where it is late. -/
  weight : ρ → ℝ

namespace Records

variable {ι ρ : Type*} {K : ℕ} (S : Records ι ρ K)

/-- Record `r` is late at decision `x`: the level of its coordinate is below its threshold. -/
def Late (x : ι → Fin (K + 1)) (r : ρ) : Prop := (x (S.coord r) : ℕ) < S.bucket r

instance (x : ι → Fin (K + 1)) (r : ρ) : Decidable (S.Late x r) :=
  inferInstanceAs (Decidable ((x (S.coord r) : ℕ) < S.bucket r))

/-- The weight of the records known before round `n` that are late at `x`. -/
def known (n : ℕ) (x : ι → Fin (K + 1)) : ℝ :=
  ∑ r ∈ S.recs, if S.stat r < n ∧ S.Late x r then S.weight r else 0

/-- The cost of holding `x` for the rounds before round `n`, with the records known before
round `n`. -/
def cum (n : ℕ) (x : ι → Fin (K + 1)) : ℝ := S.el n * S.cost x + S.known n x

/-- What the decisions `x` pay in their first `n` rounds. -/
def paid (x : ℕ → ι → Fin (K + 1)) (n : ℕ) : ℝ :=
  ∑ e ∈ range n, (S.el (e + 1) - S.el e) * S.cost (x e)
    + ∑ r ∈ S.recs, if S.use r < n ∧ S.Late (x (S.use r)) r then S.weight r else 0

/-- The weight of the records used by round `t` and not known before it. -/
def inFlight (t : ℕ) : ℝ :=
  ∑ r ∈ S.recs, if S.use r ≤ t ∧ t ≤ S.stat r then S.weight r else 0

variable {S}

/-- A record late at a decision is late at every lower decision. -/
theorem Late.anti {x y : ι → Fin (K + 1)} {r : ρ} (hy : S.Late y r) (h : x ≤ y) : S.Late x r :=
  lt_of_le_of_lt (Fin.le_def.1 (h (S.coord r))) hy

variable (S)

/-- The records known before round `n + 1` are those known before round `n` and those that
become known in round `n`. -/
theorem known_succ (n : ℕ) (x : ι → Fin (K + 1)) :
    S.known (n + 1) x = S.known n x
      + ∑ r ∈ S.recs, if S.stat r = n ∧ S.Late x r then S.weight r else 0 := by
  unfold known
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h3 : S.stat r < n + 1 ↔ S.stat r < n ∨ S.stat r = n := by omega
  by_cases h2 : S.stat r = n
  · simp [h2]
  · simp [h3, h2]

/-- **Being the leader.** The decisions of rounds `1` to `m`, each held for the length of the
round before it and charged with the records that it is the first to know, cost at most the
least cumulative cost of round `m`. -/
theorem sum_cost_succ_le (x : ℕ → ι → Fin (K + 1)) {n : ℕ}
    (hlead : ∀ e ≤ n, ∀ y, S.cum e (x e) ≤ S.cum e y) :
    ∀ m ≤ n, S.el 0 * S.cost (x 0) + ∑ e ∈ range m, (S.el (e + 1) - S.el e) * S.cost (x (e + 1))
        + ∑ r ∈ S.recs,
            (if S.stat r < m ∧ S.Late (x (S.stat r + 1)) r then S.weight r else 0)
      ≤ S.cum m (x m) := by
  intro m
  induction m with
  | zero => intro _; simp [cum, known]
  | succ m ih =>
    intro hm
    have ih' := ih (Nat.le_of_succ_le hm)
    have hl := hlead m (Nat.le_of_succ_le hm) (x (m + 1))
    have hrec : ∑ r ∈ S.recs,
          (if S.stat r < m + 1 ∧ S.Late (x (S.stat r + 1)) r then S.weight r else 0)
        = ∑ r ∈ S.recs,
            (if S.stat r < m ∧ S.Late (x (S.stat r + 1)) r then S.weight r else 0)
          + ∑ r ∈ S.recs, (if S.stat r = m ∧ S.Late (x (m + 1)) r then S.weight r else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h3 : S.stat r < m + 1 ↔ S.stat r < m ∨ S.stat r = m := by omega
      by_cases h2 : S.stat r = m
      · simp [h2]
      · simp [h3, h2]
    have hcum : S.cum (m + 1) (x (m + 1))
        = S.cum m (x (m + 1)) + (S.el (m + 1) - S.el m) * S.cost (x (m + 1))
        + ∑ r ∈ S.recs, (if S.stat r = m ∧ S.Late (x (m + 1)) r then S.weight r else 0) := by
      unfold cum; rw [S.known_succ]; ring
    rw [Finset.sum_range_succ, hrec, hcum]
    linarith

/-- **Records seen while the decision was below them.** Let every decision from round `T` on
be at least `z`. The records with a threshold at most the level of `z`, known in some round
whose decision they were late at, weigh at most `el T * (cost z - amin)`. -/
theorem seen_mass_le (hw : ∀ r, 0 ≤ S.weight r)
    (hsub : ∀ x y, S.cost (x ⊔ y) + S.cost (x ⊓ y) ≤ S.cost x + S.cost y)
    {amin : ℝ} (hamin : ∀ x, amin ≤ S.cost x) (hel0 : 0 ≤ S.el 0)
    (x : ℕ → ι → Fin (K + 1)) {n : ℕ} (hel : ∀ e < n, S.el e ≤ S.el (e + 1))
    (hlead : ∀ e ≤ n, ∀ y, S.cum e (x e) ≤ S.cum e y) :
    ∀ T ≤ n, ∀ z : ι → Fin (K + 1), (∀ e, T ≤ e → e < n → z ≤ x e) →
      ∑ r ∈ S.recs, (if (∃ e < n, S.stat r < e ∧ S.Late (x e) r)
          ∧ S.bucket r ≤ (z (S.coord r) : ℕ) then S.weight r else 0)
        ≤ S.el T * (S.cost z - amin) := by
  classical
  have hnn : ∀ T ≤ n, 0 ≤ S.el T := by
    intro T
    induction T with
    | zero => exact fun _ => hel0
    | succ T ihT => exact fun hT => (ihT (by omega)).trans (hel T (by omega))
  intro T
  induction T with
  | zero =>
    intro _ z hz
    have h0 : ∀ r ∈ S.recs, (if (∃ e < n, S.stat r < e ∧ S.Late (x e) r)
          ∧ S.bucket r ≤ (z (S.coord r) : ℕ) then S.weight r else 0) = 0 := by
      intro r _
      rw [ite_eq_right]
      rintro ⟨⟨e, hen, -, hlate⟩, hb⟩
      have := Fin.le_def.1 (hz e (Nat.zero_le e) hen (S.coord r))
      unfold Late at hlate
      omega
    rw [Finset.sum_eq_zero h0]
    exact mul_nonneg hel0 (sub_nonneg.2 (hamin z))
  | succ T ih =>
    intro hT z hz
    have hTn : T ≤ n := Nat.le_of_succ_le hT
    have hpos : 0 ≤ S.cost z - amin := sub_nonneg.2 (hamin z)
    have hstep : S.el T * (S.cost z - amin) ≤ S.el (T + 1) * (S.cost z - amin) :=
      mul_le_mul_of_nonneg_right (hel T (by omega)) hpos
    have helT : 0 ≤ S.el T := hnn T hTn
    by_cases hzT : z ≤ x T
    · have h := ih hTn z fun e he hen => by
        rcases Nat.eq_or_lt_of_le he with rfl | h
        · exact hzT
        · exact hz e h hen
      linarith
    · have hih := ih hTn (z ⊓ x T) fun e he hen => by
        rcases Nat.eq_or_lt_of_le he with rfl | h
        · exact inf_le_right
        · exact inf_le_left.trans (hz e h hen)
      have hpt : ∀ r ∈ S.recs,
          (if (∃ e < n, S.stat r < e ∧ S.Late (x e) r) ∧ S.bucket r ≤ (z (S.coord r) : ℕ)
            then S.weight r else 0)
          ≤ (if (∃ e < n, S.stat r < e ∧ S.Late (x e) r)
                ∧ S.bucket r ≤ ((z ⊓ x T) (S.coord r) : ℕ) then S.weight r else 0)
            + ((if S.stat r < T ∧ S.Late (x T) r then S.weight r else 0)
              - (if S.stat r < T ∧ S.Late (x T ⊔ z) r then S.weight r else 0)) := by
        intro r _
        have hwr := hw r
        have hdiff : 0 ≤ (if S.stat r < T ∧ S.Late (x T) r then S.weight r else 0)
              - (if S.stat r < T ∧ S.Late (x T ⊔ z) r then S.weight r else 0) := by
          by_cases h : S.stat r < T ∧ S.Late (x T ⊔ z) r
          · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.anti le_sup_left⟩]; simp
          · rw [ite_eq_right h]; split_ifs <;> simp [hwr]
        have hz' : 0 ≤ (if (∃ e < n, S.stat r < e ∧ S.Late (x e) r)
            ∧ S.bucket r ≤ ((z ⊓ x T) (S.coord r) : ℕ) then S.weight r else 0) := by
          split_ifs <;> simp [hwr]
        by_cases h1 : (∃ e < n, S.stat r < e ∧ S.Late (x e) r)
            ∧ S.bucket r ≤ (z (S.coord r) : ℕ)
        · rw [ite_eq_left h1]
          by_cases h2 : S.bucket r ≤ ((z ⊓ x T) (S.coord r) : ℕ)
          · rw [ite_eq_left ⟨h1.1, h2⟩]; linarith
          · obtain ⟨⟨e, hen, hse, hlate⟩, hb⟩ := h1
            have heT : e ≤ T := by
              by_contra hcon
              have := Fin.le_def.1 (hz e (by omega) hen (S.coord r))
              unfold Late at hlate; omega
            have hxT : S.Late (x T) r := by
              unfold Late
              have hinf : (z ⊓ x T) (S.coord r) = z (S.coord r) ⊓ x T (S.coord r) := rfl
              rcases le_total (z (S.coord r)) (x T (S.coord r)) with hle | hle
              · rw [hinf, inf_eq_left.2 hle] at h2; omega
              · rw [hinf, inf_eq_right.2 hle] at h2; omega
            have hnot : ¬ S.Late (x T ⊔ z) r := by
              unfold Late
              have := Fin.le_def.1 ((le_sup_right : z ≤ x T ⊔ z) (S.coord r))
              omega
            have e1 : (if (∃ e < n, S.stat r < e ∧ S.Late (x e) r)
                ∧ S.bucket r ≤ ((z ⊓ x T) (S.coord r) : ℕ) then S.weight r else 0) = 0 :=
              ite_eq_right fun h => h2 h.2
            have e2 : (if S.stat r < T ∧ S.Late (x T) r then S.weight r else 0) = S.weight r :=
              ite_eq_left ⟨by omega, hxT⟩
            have e3 : (if S.stat r < T ∧ S.Late (x T ⊔ z) r then S.weight r else 0) = 0 :=
              ite_eq_right fun h => hnot h.2
            rw [e1, e2, e3]
            linarith
        · rw [ite_eq_right h1]; linarith
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
      have hl := hlead T hTn (x T ⊔ z)
      have hs := hsub (x T) z
      have hk : S.known T (x T) - S.known T (x T ⊔ z)
          ≤ S.el T * (S.cost (x T ⊔ z) - S.cost (x T)) := by
        unfold cum at hl; linarith
      have hmul : S.el T * (S.cost (x T ⊔ z) - S.cost (x T))
          ≤ S.el T * (S.cost z - S.cost (z ⊓ x T)) := by
        refine mul_le_mul_of_nonneg_left ?_ helT
        rw [inf_comm z (x T)]; linarith
      unfold known at hk
      linarith

/-- **The late records of a sequence that follows the leader.** If the decision of every round
up to `n` minimises the cumulative cost of that round, and the weight in flight is at most `F`
in every round up to `n`, then for every fixed decision `y` the records used in the first `n`
rounds that are late at the decision of their round weigh at most
`cum n y - el n * amin + (card ι * K + 1) * F`. -/
theorem late_le [Fintype ι] (hw : ∀ r, 0 ≤ S.weight r)
    (hsub : ∀ x y, S.cost (x ⊔ y) + S.cost (x ⊓ y) ≤ S.cost x + S.cost y)
    {amin : ℝ} (hamin : ∀ x, amin ≤ S.cost x) (hel0 : 0 ≤ S.el 0)
    (x : ℕ → ι → Fin (K + 1)) {n : ℕ} (hel : ∀ e < n, S.el e ≤ S.el (e + 1))
    (hlead : ∀ e ≤ n, ∀ y, S.cum e (x e) ≤ S.cum e y)
    {F : ℝ} (hF : ∀ t ≤ n, S.inFlight t ≤ F) (y : ι → Fin (K + 1)) :
    (∑ r ∈ S.recs, if S.use r < n ∧ S.Late (x (S.use r)) r then S.weight r else 0)
        + S.el n * amin
      ≤ S.cum n y + ((Fintype.card ι * K : ℕ) + 1) * F := by
  classical
  have hite : ∀ (p : Prop) [Decidable p] (r : ρ), 0 ≤ (if p then S.weight r else 0) :=
    fun p _ r => by split_ifs <;> simp [hw r]
  have hF0 : 0 ≤ F :=
    le_trans (Finset.sum_nonneg fun r _ => hite _ r) (hF 0 (Nat.zero_le n))
  have hseen := S.seen_mass_le hw hsub hamin hel0 x hel hlead n le_rfl (x n)
    fun e he hen => absurd hen (by omega)
  set Ψ : ρ → ℝ := fun r => if S.use r < n ∧ S.Late (x (S.use r)) r ∧ ¬ S.Late (x n) r
      ∧ (¬ ∃ e < n, S.stat r < e ∧ S.Late (x e) r) ∧ S.stat r < n then S.weight r else 0
    with hΨdef
  have hΨ0 : ∀ r, 0 ≤ Ψ r := fun r => hite _ r
  have hpt : ∀ r ∈ S.recs,
      (if S.use r < n ∧ S.Late (x (S.use r)) r then S.weight r else 0)
      ≤ (if S.stat r < n ∧ S.Late (x n) r then S.weight r else 0)
        + (if (∃ e < n, S.stat r < e ∧ S.Late (x e) r)
            ∧ S.bucket r ≤ (x n (S.coord r) : ℕ) then S.weight r else 0)
        + (if S.use r ≤ n ∧ n ≤ S.stat r then S.weight r else 0) + Ψ r := by
    intro r _
    have n1 := hite (S.stat r < n ∧ S.Late (x n) r) r
    have n2 := hite ((∃ e < n, S.stat r < e ∧ S.Late (x e) r)
      ∧ S.bucket r ≤ (x n (S.coord r) : ℕ)) r
    have n3 := hite (S.use r ≤ n ∧ n ≤ S.stat r) r
    have n4 := hΨ0 r
    by_cases h : S.use r < n ∧ S.Late (x (S.use r)) r
    · rw [ite_eq_left h]
      by_cases hs : S.stat r < n
      · by_cases hl : S.Late (x n) r
        · rw [ite_eq_left ⟨hs, hl⟩]; linarith
        · by_cases hsn : ∃ e < n, S.stat r < e ∧ S.Late (x e) r
          · have hb : S.bucket r ≤ (x n (S.coord r) : ℕ) := by unfold Late at hl; omega
            have e2 : (if (∃ e < n, S.stat r < e ∧ S.Late (x e) r)
                ∧ S.bucket r ≤ (x n (S.coord r) : ℕ) then S.weight r else 0) = S.weight r :=
              ite_eq_left ⟨hsn, hb⟩
            rw [e2] at n2 ⊢; linarith
          · have hΨr : Ψ r = S.weight r := ite_eq_left ⟨h.1, h.2, hl, hsn, hs⟩
            linarith
      · rw [ite_eq_left (show S.use r ≤ n ∧ n ≤ S.stat r from ⟨by omega, by omega⟩)]; linarith
    · rw [ite_eq_right h]; linarith
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib] at hsum
  have hbucket : ∀ b : ι × ℕ,
      ∑ r ∈ S.recs, (if S.coord r = b.1 ∧ S.bucket r = b.2 then Ψ r else 0) ≤ F := by
    rintro ⟨s, k⟩
    by_cases hex : ∃ e < n, (x e s : ℕ) < k
    · obtain ⟨e0, he0n, he0⟩ := hex
      have ht_spec : (x (Nat.findGreatest (fun e => (x e s : ℕ) < k) (n - 1)) s : ℕ) < k :=
        Nat.findGreatest_spec (P := fun e => (x e s : ℕ) < k) (show e0 ≤ n - 1 by omega) he0
      have ht_le : Nat.findGreatest (fun e => (x e s : ℕ) < k) (n - 1) ≤ n - 1 :=
        Nat.findGreatest_le _
      have ht_max : ∀ e, e ≤ n - 1 → (x e s : ℕ) < k
          → e ≤ Nat.findGreatest (fun e => (x e s : ℕ) < k) (n - 1) :=
        fun e hen he => Nat.le_findGreatest hen he
      set t := Nat.findGreatest (fun e => (x e s : ℕ) < k) (n - 1) with ht
      have hFt : ∑ r ∈ S.recs, (if S.use r ≤ t ∧ t ≤ S.stat r then S.weight r else 0) ≤ F :=
        hF t (by omega)
      refine le_trans (Finset.sum_le_sum fun r _ => ?_) hFt
      by_cases hc : S.coord r = s ∧ S.bucket r = k
      · rw [ite_eq_left hc]
        by_cases hcond : S.use r < n ∧ S.Late (x (S.use r)) r ∧ ¬ S.Late (x n) r
            ∧ (¬ ∃ e < n, S.stat r < e ∧ S.Late (x e) r) ∧ S.stat r < n
        · obtain ⟨hu, hlu, hln, hns, hsn⟩ := hcond
          have h1 : S.use r ≤ t := ht_max _ (by omega) (by
            unfold Late at hlu; rw [hc.1, hc.2] at hlu; exact hlu)
          have h2 : t ≤ S.stat r := by
            by_contra hcon
            exact hns ⟨t, by omega, by omega, by unfold Late; rw [hc.1, hc.2]; exact ht_spec⟩
          rw [ite_eq_left ⟨h1, h2⟩]
          exact le_of_eq (ite_eq_left ⟨hu, hlu, hln, hns, hsn⟩)
        · have hΨr : Ψ r = 0 := ite_eq_right hcond
          rw [hΨr]; exact hite _ r
      · rw [ite_eq_right hc]; exact hite _ r
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun r _ => ?_)) hF0
      by_cases hc : S.coord r = s ∧ S.bucket r = k
      · rw [ite_eq_left hc]
        refine ite_eq_right ?_
        rintro ⟨hu, hlu, -⟩
        exact hex ⟨S.use r, hu, by unfold Late at hlu; rw [hc.1, hc.2] at hlu; exact hlu⟩
      · rw [ite_eq_right hc]
  have hΨ : ∑ r ∈ S.recs, Ψ r ≤ ((Fintype.card ι * K : ℕ) : ℝ) * F := by
    have h1 : ∀ r ∈ S.recs, Ψ r ≤ ∑ b ∈ (Finset.univ : Finset ι) ×ˢ Finset.Icc 1 K,
        if S.coord r = b.1 ∧ S.bucket r = b.2 then Ψ r else 0 := by
      intro r _
      by_cases hcond : S.use r < n ∧ S.Late (x (S.use r)) r ∧ ¬ S.Late (x n) r
          ∧ (¬ ∃ e < n, S.stat r < e ∧ S.Late (x e) r) ∧ S.stat r < n
      · have hmem : (S.coord r, S.bucket r) ∈ (Finset.univ : Finset ι) ×ˢ Finset.Icc 1 K := by
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
          have h2 := hcond.2.1
          have h3 := hcond.2.2.1
          unfold Late at h2 h3
          have := (x n (S.coord r)).isLt
          constructor <;> omega
        have h := Finset.single_le_sum (s := (Finset.univ : Finset ι) ×ˢ Finset.Icc 1 K)
          (f := fun b : ι × ℕ => if S.coord r = b.1 ∧ S.bucket r = b.2 then Ψ r else 0)
          (fun b _ => by split_ifs <;> simp [hΨ0 r]) hmem
        simpa using h
      · have hΨr : Ψ r = 0 := ite_eq_right hcond
        rw [hΨr]; exact Finset.sum_nonneg fun b _ => by split_ifs <;> simp
    calc ∑ r ∈ S.recs, Ψ r
        ≤ ∑ r ∈ S.recs, ∑ b ∈ (Finset.univ : Finset ι) ×ˢ Finset.Icc 1 K,
            (if S.coord r = b.1 ∧ S.bucket r = b.2 then Ψ r else 0) := Finset.sum_le_sum h1
      _ = ∑ b ∈ (Finset.univ : Finset ι) ×ˢ Finset.Icc 1 K, ∑ r ∈ S.recs,
            (if S.coord r = b.1 ∧ S.bucket r = b.2 then Ψ r else 0) := Finset.sum_comm
      _ ≤ ∑ _b ∈ (Finset.univ : Finset ι) ×ˢ Finset.Icc 1 K, F :=
          Finset.sum_le_sum fun b _ => hbucket b
      _ = ((Fintype.card ι * K : ℕ) : ℝ) * F := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Nat.card_Icc,
            nsmul_eq_mul]
          simp
  have hFn : ∑ r ∈ S.recs, (if S.use r ≤ n ∧ n ≤ S.stat r then S.weight r else 0) ≤ F :=
    hF n le_rfl
  have hy := hlead n le_rfl y
  unfold cum at hy ⊢
  unfold known at hy ⊢
  linarith

/-- **Following the leader pays at most twice the best fixed decision.** If the decision of
every round up to `n` minimises the cumulative cost of that round, the cost of holding is not
negative, and the weight in flight is at most `F` in every round up to `n`, then for every fixed
decision `y` the first `n` rounds cost at most `2 * cum n y - el n * amin`, plus the cost of the
first round, the cost of holding the decision of each later round for as long as its round is
longer than the round before, and `(card ι * K + 1) * F`. -/
theorem paid_le_two_mul_cum [Fintype ι] (hw : ∀ r, 0 ≤ S.weight r)
    (hsub : ∀ x y, S.cost (x ⊔ y) + S.cost (x ⊓ y) ≤ S.cost x + S.cost y)
    {amin : ℝ} (hamin : ∀ x, amin ≤ S.cost x) (hcost0 : ∀ x, 0 ≤ S.cost x)
    (hel0 : 0 ≤ S.el 0)
    (x : ℕ → ι → Fin (K + 1)) {n : ℕ} (hel : ∀ e ≤ n, S.el e ≤ S.el (e + 1))
    (hlead : ∀ e ≤ n, ∀ y, S.cum e (x e) ≤ S.cum e y)
    {F : ℝ} (hF : ∀ t ≤ n, S.inFlight t ≤ F) (y : ι → Fin (K + 1)) :
    S.paid x n + S.el n * amin
      ≤ 2 * S.cum n y + (S.el 1 - S.el 0) * S.cost (x 0)
        + ∑ e ∈ range n, S.cost (x (e + 1))
            * max 0 ((S.el (e + 2) - S.el (e + 1)) - (S.el (e + 1) - S.el e))
        + ((Fintype.card ι * K : ℕ) + 1) * F := by
  classical
  have hlate := S.late_le hw hsub hamin hel0 x (fun e he => hel e he.le) hlead hF y
  have hbtl := S.sum_cost_succ_le x hlead n le_rfl
  have hrec0 : 0 ≤ ∑ r ∈ S.recs,
      (if S.stat r < n ∧ S.Late (x (S.stat r + 1)) r then S.weight r else 0) :=
    Finset.sum_nonneg fun r _ => by split_ifs <;> simp [hw r]
  have hy := hlead n le_rfl y
  have h0 : 0 ≤ S.el 0 * S.cost (x 0) := mul_nonneg hel0 (hcost0 _)
  -- the decision of each round, held for the length of the round before it
  have hstep : ∀ e ∈ range n, (S.el (e + 1 + 1) - S.el (e + 1)) * S.cost (x (e + 1))
      ≤ (S.el (e + 1) - S.el e) * S.cost (x (e + 1))
        + S.cost (x (e + 1))
          * max 0 ((S.el (e + 2) - S.el (e + 1)) - (S.el (e + 1) - S.el e)) := by
    intro e _
    have h1 := le_max_right 0 ((S.el (e + 2) - S.el (e + 1)) - (S.el (e + 1) - S.el e))
    have h3 := mul_le_mul_of_nonneg_left h1 (hcost0 (x (e + 1)))
    nlinarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib] at hsum
  have hshift : ∑ e ∈ range n, (S.el (e + 1) - S.el e) * S.cost (x e)
      ≤ (S.el 1 - S.el 0) * S.cost (x 0)
        + ∑ e ∈ range n, (S.el (e + 1 + 1) - S.el (e + 1)) * S.cost (x (e + 1)) := by
    have h1 := Finset.sum_range_succ (fun e => (S.el (e + 1) - S.el e) * S.cost (x e)) n
    have h2 := Finset.sum_range_succ' (fun e => (S.el (e + 1) - S.el e) * S.cost (x e)) n
    have h3 : 0 ≤ (S.el (n + 1) - S.el n) * S.cost (x n) :=
      mul_nonneg (sub_nonneg.2 (hel n le_rfl)) (hcost0 _)
    simp only [zero_add] at h2
    linarith
  unfold paid
  linarith

end Records

end Unisono.Solutions.Adaptive.FollowLeader
