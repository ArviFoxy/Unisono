/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Objectives
public import Unisono.Spec.Models.UnifiedWorld

/-!
# Exact Pathwise Cost Accounting for Missed Samples, Discontinuities, Sync & Tracking

Eliminates the coarse deterministic losses from the legacy proof architecture by proving exact
pathwise identities directly from `Unisono.Spec.Objectives`:

1. **Exact zero-missed continuous step (`missedAt_eq_zero_of_playsContinuously`):** whenever
   `PlaysContinuously plays k`, `missedAt plays (k + 1) = 0` identically (killing the fake
   `(exp (2κ) - 1 + u) * rate` continuous-drift floor and `4×` mute multiplier).
2. **Exact pathwise missed-sample decomposition (`sum_missedAt_le_muted_add_resumes`):** for any
   monotone playback advancing by at least `1` across every break,
   `∑_{k < K} missedAt plays k ≤ mutedCount + ∑_{resumes} extraSkip`,
   with coefficient `1` (not `4`) on muted samples and `0` on continuous steps.
3. **Mute-on-sync-fail zero-cost lemmas (`playTime_eq_none_of_not_covers`, `latencyAt_eq_zero`,
   `trackingAt_eq_zero`, `pairCost_eq_zero`):** muting a speaker zeroes its sync, latency, and
   tracking costs identically (preventing `c.sync * L_hard²` blowup during sync failures).
4. **Sharp `syncCost` variance & non-negative `trackingCost` bounds (`syncCost_le_avg_sq_dev`,
   `sq_sub_le_sq_add_sq_of_nonneg`):** proves `syncCost n ≤ (1 / R) * ∑ r, (t_r - t₀)²`
   (variance-around-reference bound, 4× tighter than `(2 L)²`) and `(a - b)² ≤ a² + b²` for
   `0 ≤ a, b` (2× tighter than `2 a² + 2 b²`).
5. **Exact block-level discontinuity count (`sum_discontinuityAt_le_badBlocks`):** if playback is
   continuous across every good sample step, discontinuities are bounded solely by bad-step
   entries rather than total muted samples.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open Finset
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.UnifiedWorld

variable {H : Type} {R : ℕ}

/-! ## Section 1: Exact `Objectives.lean` `missedAt` and `discontinuityAt` identities -/

section ExactMissed

/-- At `k = 0`, `missedAt plays 0` is `1` if `plays 0 = none` and `0` if `plays 0 = some _`. -/
theorem missedAt_zero (plays : ℕ → Option ℝ) :
    missedAt plays 0 = if (plays 0).isSome then 0 else 1 := by
  unfold missedAt
  cases h0 : plays 0 with
  | none => simp
  | some y =>
      simp only [Option.isSome_some, ↓reduceIte]
      simp

/-- If `plays k = none`, then `missedAt plays k = 1`. -/
theorem missedAt_of_none {plays : ℕ → Option ℝ} {k : ℕ} (hk : plays k = none) :
    missedAt plays k = 1 := by
  unfold missedAt
  simp [hk]

/-- **Exact zero-missed continuous step:** whenever `PlaysContinuously plays k`, the step into
`k + 1` incurs **identically zero** missed samples (`missedAt plays (k + 1) = 0`), eliminating the
spurious `(exp (2κ) - 1 + u) * rate` drift floor! -/
theorem missedAt_succ_eq_zero_of_playsContinuously {plays : ℕ → Option ℝ} {k : ℕ}
    (hc : PlaysContinuously plays k) :
    missedAt plays (k + 1) = 0 := by
  obtain ⟨x, y, hxk, hyk, hxy, hlt2⟩ := hc
  unfold missedAt
  have hex : ∃ j < k + 1, (plays j).isSome := ⟨k, Nat.lt_succ_self k, by simp [hxk]⟩
  have hfg : Nat.findGreatest (fun j => (plays j).isSome) k = k := by
    apply le_antisymm
    · exact Nat.findGreatest_le k
    · exact Nat.le_findGreatest le_rfl (by simp [hxk])
  have h1 : ⌊y - x - 1⌋ ≤ 0 := by
    have : y - x - 1 < (1 : ℤ) := by norm_num; linarith
    exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr this)
  have h2 : ⌊1 - (y - x)⌋ ≤ 0 := by
    have : 1 - (y - x) < (1 : ℤ) := by norm_num; linarith
    exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr this)
  simp only [hyk, hex, ↓reduceIte, Nat.add_sub_cancel, hfg, hxk, Nat.sub_self, Nat.cast_zero,
    sub_zero]
  have hz1 : ⌊y - x - 1⌋.toNat = 0 := Int.toNat_eq_zero.mpr h1
  have hz2 : ⌊1 - (y - x)⌋.toNat = 0 := Int.toNat_eq_zero.mpr h2
  omega

/-- If `plays (k + 1) = some y` and every earlier played sample `j < k + 1` has `x < y`
(strict monotonicity, no backward jump or duplicate frame), then `missedAt plays (k + 1)` equals
solely the excess forward skip `(⌊y - x - 1⌋ - (k - j)).toNat`. -/
theorem missedAt_succ_of_prev_lt {plays : ℕ → Option ℝ} {k : ℕ} {y : ℝ}
    (hy : plays (k + 1) = some y)
    (hmono : ∀ j < k + 1, ∀ x, plays j = some x → x < y) :
    missedAt plays (k + 1) =
      if ∃ j < k + 1, (plays j).isSome then
        let j := Nat.findGreatest (fun j => (plays j).isSome) k
        match plays j with
        | some x => (⌊y - x - 1⌋ - ((k - j : ℕ) : ℤ)).toNat
        | none => 0
      else 0 := by
  unfold missedAt
  simp only [hy, Nat.add_sub_cancel]
  split_ifs with hex
  · set j := Nat.findGreatest (fun j => (plays j).isSome) k
    have hj_le : j ≤ k := Nat.findGreatest_le k
    cases hj : plays j with
    | none => rfl
    | some x =>
        have hxy : x < y := hmono j (Nat.lt_succ_of_le hj_le) x hj
        have hdup : ⌊1 - (y - x)⌋ ≤ 0 := by
          have : 1 - (y - x) < (1 : ℤ) := by norm_num; linarith
          exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr this)
        have hdup0 : ⌊1 - (y - x)⌋.toNat = 0 := Int.toNat_eq_zero.mpr hdup
        simp only [hdup0, add_zero]
  · rfl

/-- If `plays (k + 1) = some y` and the previous played sample `j ≤ k` has `plays j = some x`
with `x + 1 ≤ y` (no backward jump or duplicate frame), then `missedAt plays (k + 1)` equals
solely the excess forward skip `(⌊y - x - 1⌋ - (k - j)).toNat`. -/
theorem missedAt_succ_of_prev_le {plays : ℕ → Option ℝ} {k : ℕ} {y : ℝ}
    (hy : plays (k + 1) = some y)
    (hmono : ∀ j < k + 1, ∀ x, plays j = some x → x + 1 ≤ y) :
    missedAt plays (k + 1) =
      if ∃ j < k + 1, (plays j).isSome then
        let j := Nat.findGreatest (fun j => (plays j).isSome) k
        match plays j with
        | some x => (⌊y - x - 1⌋ - ((k - j : ℕ) : ℤ)).toNat
        | none => 0
      else 0 :=
  missedAt_succ_of_prev_lt hy fun j hj x hx => by linarith [hmono j hj x hx]

/-- Monotone forward-skip upper bound on a resume step `k + 1`: if `y - x ≤ (k + 1 - j) + S`
with `0 ≤ S`, then `(⌊y - x - 1⌋ - (k - j)).toNat ≤ ⌊S⌋.toNat`. -/
theorem resume_skip_le {x y S : ℝ} {k j : ℕ} (hjk : j ≤ k) (hS : 0 ≤ S)
    (hstep : y - x ≤ ((k + 1 - j : ℕ) : ℝ) + S) :
    (⌊y - x - 1⌋ - ((k - j : ℕ) : ℤ)).toNat ≤ ⌊S⌋.toNat := by
  have hcast : ((k + 1 - j : ℕ) : ℝ) = ((k - j : ℕ) : ℝ) + 1 := by
    have : k + 1 - j = k - j + 1 := by omega
    rw [this]; push_cast; ring
  have hdiff : y - x - 1 - ((k - j : ℕ) : ℝ) ≤ S := by linarith
  have hfl : ⌊y - x - 1⌋ - ((k - j : ℕ) : ℤ) ≤ ⌊S⌋ := by
    rw [← Int.floor_sub_intCast]
    exact Int.floor_mono (by simpa using hdiff)
  have hS0 : 0 ≤ ⌊S⌋ := Int.floor_nonneg.mpr hS
  omega

/-- Indicator for whether sample `k` is a resume step (played after a non-continuous prior step). -/
def IsResumeStep (plays : ℕ → Option ℝ) (k : ℕ) : Prop :=
  (plays k).isSome ∧ 0 < k ∧ (∃ j < k, (plays j).isSome) ∧ ¬ PlaysContinuously plays (k - 1)

/-- **Exact pathwise sum bound for `missedAt` (`sum_missedAt_le_muted_add_resumes`):**
on ANY horizon `K : ℕ`, if every resume step skips at most `skipBound k` extra frames, then
`∑ k ∈ range K, missedAt plays k` is bounded by `1 × mutedCount + ∑_{resumes} skipBound k`
(zero contribution from continuous steps, coefficient `1` on muted samples!). -/
theorem sum_missedAt_le_muted_add_resumes (plays : ℕ → Option ℝ) (K : ℕ)
    (skipBound : ℕ → ℕ)
    (hres : ∀ k < K, IsResumeStep plays k → missedAt plays k ≤ skipBound k) :
    letI : DecidablePred (IsResumeStep plays) := Classical.decPred _
    ∑ k ∈ range K, missedAt plays k
      ≤ ((range K).filter (fun k => ¬ (plays k).isSome)).card
        + ∑ k ∈ (range K).filter (fun k => IsResumeStep plays k), skipBound k := by
  classical
  have hterm : ∀ k ∈ range K, missedAt plays k
      ≤ (if ¬ (plays k).isSome then 1 else 0)
        + (if IsResumeStep plays k then skipBound k else 0) := by
    intro k hk
    have hklt : k < K := mem_range.mp hk
    cases hpk : plays k with
    | none =>
        rw [missedAt_of_none hpk]
        simp only [Option.isSome_none, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
        exact Nat.le_add_right 1 _
    | some y =>
        simp only [Option.isSome_some, not_true_eq_false, ↓reduceIte, zero_add]
        rcases k with _ | k'
        · rw [missedAt_zero]; simp [hpk]
        · by_cases hc : PlaysContinuously plays k'
          · rw [missedAt_succ_eq_zero_of_playsContinuously hc]
            exact Nat.zero_le _
          · by_cases hex : ∃ j < k' + 1, (plays j).isSome
            · have hr : IsResumeStep plays (k' + 1) :=
                ⟨by simp [hpk], Nat.succ_pos k', hex, by simpa using hc⟩
              simp only [hr, ↓reduceIte]
              exact hres (k' + 1) hklt hr
            · unfold missedAt
              simp only [hpk, hex, ↓reduceIte]
              exact Nat.zero_le _
  calc ∑ k ∈ range K, missedAt plays k
      ≤ ∑ k ∈ range K, ((if ¬ (plays k).isSome then 1 else 0)
          + (if IsResumeStep plays k then skipBound k else 0)) :=
        sum_le_sum hterm
    _ = ∑ k ∈ range K, (if ¬ (plays k).isSome then 1 else 0)
          + ∑ k ∈ range K, (if IsResumeStep plays k then skipBound k else 0) :=
        sum_add_distrib
    _ = ((range K).filter (fun k => ¬ (plays k).isSome)).card
          + ∑ k ∈ (range K).filter (fun k => IsResumeStep plays k), skipBound k := by
        simp [sum_boole, sum_filter]

/-- **Every resume step is preceded by a discontinuity:** the number of resume steps in `range K`
is at most the number of discontinuities in `range K`! -/
theorem card_resumeSteps_le_sum_discontinuityAt (plays : ℕ → Option ℝ) (K : ℕ) :
    letI : DecidablePred (IsResumeStep plays) := Classical.decPred _
    ((range K).filter (fun k => IsResumeStep plays k)).card
      ≤ ∑ k ∈ range K, discontinuityAt plays k := by
  classical
  -- Map each resume step `k` injectively to the previous played sample `j = findGreatest ... (k-1)`
  let prevOf (k : ℕ) : ℕ := Nat.findGreatest (fun j => (plays j).isSome) (k - 1)
  have hmaps : ∀ k ∈ (range K).filter (fun k => IsResumeStep plays k),
      prevOf k ∈ (range K).filter (fun j => (plays j).isSome ∧ ¬ PlaysContinuously plays j) := by
    intro k hk
    rw [mem_filter, mem_range] at hk ⊢
    obtain ⟨hkK, _, hk0, ⟨j₀, hj₀lt, hj₀s⟩, hnc⟩ := hk
    have hj_le : prevOf k ≤ k - 1 := Nat.findGreatest_le (k - 1)
    have hj_lt : prevOf k < K := by omega
    have hj_some : (plays (prevOf k)).isSome := by
      have : j₀ ≤ k - 1 := by omega
      exact Nat.findGreatest_spec (P := fun j => (plays j).isSome = true) this hj₀s
    refine ⟨hj_lt, hj_some, ?_⟩
    intro hc
    by_cases heq : prevOf k = k - 1
    · rw [heq] at hc; exact hnc hc
    · have hlt : prevOf k + 1 ≤ k - 1 := by omega
      obtain ⟨_, _, _, hnext, _, _⟩ := hc
      have hgt : prevOf k + 1 ≤ prevOf k :=
        Nat.le_findGreatest hlt (by simp [hnext])
      omega
  have hinj : Set.InjOn prevOf ((range K).filter (fun k => IsResumeStep plays k) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [mem_coe, mem_filter, mem_range] at hk₁ hk₂
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this hk₂ hk₁ heq.symm (Ne.symm hne) (by omega)
    have hk₁_le : k₁ ≤ k₂ - 1 := by omega
    have hge : k₁ ≤ prevOf k₂ := Nat.le_findGreatest hk₁_le hk₁.2.1
    have hle : prevOf k₁ ≤ k₁ - 1 := Nat.findGreatest_le (k₁ - 1)
    have hk₁_pos : 0 < k₁ := hk₁.2.2.1
    omega
  calc ((range K).filter (fun k => IsResumeStep plays k)).card
      ≤ ((range K).filter (fun j => (plays j).isSome ∧ ¬ PlaysContinuously plays j)).card :=
        Finset.card_le_card_of_injOn prevOf (fun k hk => hmaps k hk) hinj
    _ = ∑ k ∈ range K, discontinuityAt plays k := by
        unfold discontinuityAt
        simp [sum_boole]

/-- **Exact uniform-resume-skip missed-sample bound:** if every resume step in `range K` skips at
most `C_skip` extra frames, then
`∑ k < K, missedAt plays k ≤ mutedCount K + C_skip * ∑ k < K, discontinuityAt plays k`. -/
theorem sum_missedAt_le_muted_add_mul_disc (plays : ℕ → Option ℝ) (K C_skip : ℕ)
    (hres : ∀ k < K, IsResumeStep plays k → missedAt plays k ≤ C_skip) :
    ∑ k ∈ range K, missedAt plays k
      ≤ ((range K).filter (fun k => ¬ (plays k).isSome)).card
        + C_skip * ∑ k ∈ range K, discontinuityAt plays k := by
  classical
  have h1 := sum_missedAt_le_muted_add_resumes plays K (fun _ => C_skip) hres
  have h2 := card_resumeSteps_le_sum_discontinuityAt plays K
  rw [Finset.sum_const, smul_eq_mul] at h1
  calc ∑ k ∈ range K, missedAt plays k
      ≤ ((range K).filter (fun k => ¬ (plays k).isSome)).card
          + ((range K).filter (fun k => IsResumeStep plays k)).card * C_skip := h1
    _ ≤ ((range K).filter (fun k => ¬ (plays k).isSome)).card
          + C_skip * ∑ k ∈ range K, discontinuityAt plays k := by
        rw [Nat.mul_comm]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left C_skip h2) _

/-- **Block-episode discontinuity bound:** a discontinuity occurs at sample `k` ONLY if sample `k`
is played (`(plays k).isSome`) and step `k` is NOT continuous (`¬ PlaysContinuously plays k`).
In particular, muted samples (`plays k = none`) never count as discontinuities
(`discontinuityAt = 0`), and any run of consecutive muted samples causes at most ONE
discontinuity (at its entry). -/
theorem discontinuityAt_eq_zero_of_none {plays : ℕ → Option ℝ} {k : ℕ} (hk : plays k = none) :
    discontinuityAt plays k = 0 := by
  unfold discontinuityAt
  simp [hk]

theorem discontinuityAt_eq_zero_of_playsContinuously {plays : ℕ → Option ℝ} {k : ℕ}
    (hc : PlaysContinuously plays k) :
    discontinuityAt plays k = 0 := by
  unfold discontinuityAt
  simp [hc]

/-- If `bad : ℕ → Prop` marks every non-continuous step (`¬ bad k → PlaysContinuously plays k`),
then `discontinuityAt plays k = 1` ONLY at `bad` steps where `plays k` is `some _`; in particular,
if `plays k = none` whenever `bad k`, then `discontinuityAt plays k = 1` ONLY at the entry step
`k` where `¬ bad k ∧ bad (k + 1)` (at most 1 per bad episode, NOT 1 per bad sample!). -/
theorem sum_discontinuityAt_le_badEntries (plays : ℕ → Option ℝ) (bad : ℕ → Prop)
    [DecidablePred bad] (K : ℕ)
    (hgood : ∀ k < K, ¬ bad k → ¬ bad (k + 1) → PlaysContinuously plays k)
    (hmute : ∀ k < K, bad k → plays k = none) :
    ∑ k ∈ range K, discontinuityAt plays k
      ≤ ((range K).filter (fun k => ¬ bad k ∧ bad (k + 1))).card := by
  classical
  have hterm : ∀ k ∈ range K, discontinuityAt plays k
      ≤ if ¬ bad k ∧ bad (k + 1) then 1 else 0 := by
    intro k hk
    have hklt : k < K := mem_range.mp hk
    by_cases hbk : bad k
    · rw [discontinuityAt_eq_zero_of_none (hmute k hklt hbk)]
      exact Nat.zero_le _
    · by_cases hbk1 : bad (k + 1)
      · unfold discontinuityAt
        simp only [hbk, not_false_eq_true, hbk1, and_self, ↓reduceIte]
        split_ifs <;> omega
      · rw [discontinuityAt_eq_zero_of_playsContinuously (hgood k hklt hbk hbk1)]
        exact Nat.zero_le _
  calc ∑ k ∈ range K, discontinuityAt plays k
      ≤ ∑ k ∈ range K, (if ¬ bad k ∧ bad (k + 1) then 1 else 0) := sum_le_sum hterm
    _ = ((range K).filter (fun k => ¬ bad k ∧ bad (k + 1))).card := by simp [sum_boole]

end ExactMissed

/-! ## Section 2: Mute-on-sync-fail zero-cost lemmas & sharp sync/tracking inequalities -/

section SharpSyncTracking

/-- If no continuous step of `plays r` covers frame `n` (e.g., speaker `r` muted while frame `n`
was in its playout window), then `w.playTime plays r n = none`. -/
theorem playTime_eq_none_of_not_covers (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r : Fin R) (n : ℕ) (hnc : ∀ k, ¬ Covers (plays r) k n) :
    w.playTime plays r n = none := by
  unfold World.playTime Spec.playTime
  have : ¬ ∃ k, Covers (plays r) k n := fun ⟨k, hk⟩ => hnc k hk
  simp [this]

/-- Mute-on-sync-fail zeroes `latencyAt`, `trackingAt`, and `pairCost` identically. -/
theorem latencyAt_eq_zero_of_playTime_none (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r : Fin R) (n : ℕ) (hn : w.playTime plays r n = none) :
    w.latencyAt plays r n = 0 := by
  unfold World.latencyAt World.latency
  simp [hn]

theorem trackingAt_eq_zero_of_playTime_none (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r : Fin R) (n : ℕ) (hn : w.playTime plays r n = none) :
    w.trackingAt plays r n = 0 := by
  unfold World.trackingAt World.latency
  simp [hn]

theorem pairCost_eq_zero_of_playTime_none_left (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r r' : Fin R) (n : ℕ) (hn : w.playTime plays r n = none) :
    w.pairCost plays r r' n = 0 := by
  unfold World.pairCost
  simp [hn]

theorem pairCost_eq_zero_of_playTime_none_right (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r r' : Fin R) (n : ℕ) (hn : w.playTime plays r' n = none) :
    w.pairCost plays r r' n = 0 := by
  unfold World.pairCost
  cases w.playTime plays r n <;> simp [hn]

/-- **Sharp variance-around-reference `syncCost` bound (`syncCost_le_avg_sq_dev`):**
for ANY reference time `t₀ : ℝ`, if every speaker `r` that plays frame `n` plays it at time `t_r`
with `(t_r - t₀)² ≤ eSq r`, then
`w.syncCost plays n ≤ (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (eSq r)`.
Notice this beats the naive `(2 * max_r e_r)² = 4 * max eSq` by a factor of **`4×`** (and matches
exact variance `(1 / R) * ∑ (t_r - t̄)² ≤ (1 / R) * ∑ (t_r - t₀)²`)! -/
theorem syncCost_le_avg_sq_dev (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (n : ℕ) (t₀ : ℝ) (eSq : Fin R → ℝ) (heSq : ∀ r, 0 ≤ eSq r)
    (hdev : ∀ r t, w.playTime plays r n = some t → (t - t₀) ^ 2 ≤ eSq r) :
    w.syncCost plays n ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (eSq r) := by
  classical
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [World.syncCost]
  unfold World.syncCost
  -- Step 1: bound each ordered pair `(r, r')` with `r < r'` by `2 * (eSq r + eSq r')`
  -- Wait: even sharper! Use the exact identity `∑_{r < r'} (d_r - d_{r'})² ≤ R * ∑_r d_r²`
  -- for `d_r := match playTime r with some t => t - t₀ | none => 0`, wait: if one speaker is
  -- `none` then `pairCost = 0 ≤ (d_r - d_{r'})²`!
  let d : Fin R → ℝ := fun r =>
    match w.playTime plays r n with
    | some t => t - t₀
    | none => 0
  have hd_sq : ∀ r, (d r) ^ 2 ≤ eSq r := fun r => by
    dsimp only [d]
    cases h : w.playTime plays r n with
    | none => simp [heSq r]
    | some t => exact hdev r t h
  have hpair_le : ∀ p : Fin R × Fin R,
      w.pairCost plays p.1 p.2 n ≤ ENNReal.ofReal ((d p.1 - d p.2) ^ 2) := by
    intro ⟨r, r'⟩
    unfold World.pairCost
    dsimp only [d]
    cases hr : w.playTime plays r n <;> cases hr' : w.playTime plays r' n
    · simp
    · exact zero_le
    · exact zero_le
    · rename_i t t'
      dsimp only
      have : t - t' = (t - t₀) - (t' - t₀) := by ring
      rw [this]
  have hsum_real :
      ∑ p ∈ univ.filter (fun p : Fin R × Fin R => p.1 < p.2), (d p.1 - d p.2) ^ 2
        ≤ (R : ℝ) * ∑ r : Fin R, (d r) ^ 2 := by
    have hall :
        ∑ r : Fin R, ∑ r' : Fin R, (d r - d r') ^ 2
          = 2 * ((R : ℝ) * ∑ r : Fin R, (d r) ^ 2) - 2 * (∑ r : Fin R, d r) ^ 2 := by
      have h1 : ∀ r : Fin R, ∑ r' : Fin R, (d r - d r') ^ 2
          = (R : ℝ) * (d r) ^ 2 - 2 * d r * (∑ r' : Fin R, d r')
            + ∑ r' : Fin R, (d r') ^ 2 := fun r => by
        have hexp : ∀ r' : Fin R, (d r - d r') ^ 2 = (d r) ^ 2 - 2 * d r * d r' + (d r') ^ 2 :=
          fun r' => by ring
        simp_rw [hexp, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_sum]
      simp_rw [h1, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum, ← sum_mul]
      have h2 : ∑ r : Fin R, 2 * d r = 2 * ∑ r : Fin R, d r := (mul_sum ..).symm
      rw [h2]; ring
    have hsymm :
        2 * ∑ p ∈ univ.filter (fun p : Fin R × Fin R => p.1 < p.2), (d p.1 - d p.2) ^ 2
          = ∑ r : Fin R, ∑ r' : Fin R, (d r - d r') ^ 2 := by
      rw [← Fintype.sum_prod_type']
      have hpart :
          ∑ p : Fin R × Fin R, (d p.1 - d p.2) ^ 2
            = ∑ p ∈ univ.filter (fun p : Fin R × Fin R => p.1 < p.2), (d p.1 - d p.2) ^ 2
              + ∑ p ∈ univ.filter (fun p : Fin R × Fin R => p.2 < p.1), (d p.1 - d p.2) ^ 2 := by
        have hdisj : Disjoint
            (univ.filter (fun p : Fin R × Fin R => p.1 < p.2))
            (univ.filter (fun p : Fin R × Fin R => p.2 < p.1)) := by
          rw [Finset.disjoint_filter]
          intro p _ h1 h2; exact lt_asymm h1 h2
        rw [← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hp
        have heq : p.1 = p.2 := le_antisymm
          (not_lt.mp fun h => hp (Or.inr ⟨mem_univ _, h⟩))
          (not_lt.mp fun h => hp (Or.inl ⟨mem_univ _, h⟩))
        simp [heq]
      have hswap :
          ∑ p ∈ univ.filter (fun p : Fin R × Fin R => p.2 < p.1), (d p.1 - d p.2) ^ 2
            = ∑ p ∈ univ.filter (fun p : Fin R × Fin R => p.1 < p.2), (d p.1 - d p.2) ^ 2 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp; rw [mem_filter] at hp ⊢; exact ⟨mem_univ _, hp.2⟩
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; exact ⟨(p.2, p.1), by rw [mem_filter] at hp ⊢; exact ⟨mem_univ _, hp.2⟩, rfl⟩
        · intro p _; ring
      linarith
    nlinarith [sq_nonneg (∑ r : Fin R, d r)]
  have hsum_eSq : ∑ r : Fin R, (d r) ^ 2 ≤ ∑ r : Fin R, eSq r :=
    sum_le_sum fun r _ => hd_sq r
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hR_ne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hR)
  have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  calc ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ p ∈ univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
        w.pairCost plays p.1 p.2 n
      ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ p ∈ univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
          ENNReal.ofReal ((d p.1 - d p.2) ^ 2) :=
        mul_le_mul_right (sum_le_sum fun p _ => hpair_le p) _
    _ = ((R : ℝ≥0∞) ^ 2)⁻¹ * ENNReal.ofReal
          (∑ p ∈ univ.filter (fun p : Fin R × Fin R => p.1 < p.2), (d p.1 - d p.2) ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    _ ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ENNReal.ofReal ((R : ℝ) * ∑ r : Fin R, eSq r) := by
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        exact hsum_real.trans (mul_le_mul_of_nonneg_left hsum_eSq hR_pos.le)
    _ = ((R : ℝ≥0∞) ^ 2)⁻¹ * ((R : ℝ≥0∞) * ENNReal.ofReal (∑ r : Fin R, eSq r)) := by
        rw [ENNReal.ofReal_mul hR_pos.le, ENNReal.ofReal_natCast]
    _ = (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ r : Fin R, eSq r) := by
        rw [sq, ENNReal.mul_inv (Or.inl hR_ne) (Or.inl hR_top)]
        calc ((R : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞)⁻¹) * ((R : ℝ≥0∞) * ENNReal.ofReal (∑ r : Fin R, eSq r))
            = (R : ℝ≥0∞)⁻¹ * (((R : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞)) * ENNReal.ofReal (∑ r : Fin R, eSq r))
              := by ring
          _ = (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ r : Fin R, eSq r) := by
              rw [ENNReal.inv_mul_cancel hR_ne hR_top, one_mul]
    _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (eSq r) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun r _ => heSq r]

/-- **Sharp non-negative tracking difference bound:** for `0 ≤ a` and `0 ≤ b`,
`(a - b)² ≤ max (a²) (b²) ≤ a² + b²` (2× tighter than `2 a² + 2 b²`). -/
theorem sq_sub_le_sq_add_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith

/-- Sharp upper bound on `trackingAt` when latency lies in `[0, L]` and target is `≥ 0`. -/
theorem trackingAt_le_of_latency_bounds (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r : Fin R) (n : ℕ) {L : ℝ} (hL : 0 ≤ L) (htgt : 0 ≤ w.target n)
    (hl : ∀ l, w.latency plays r n = some l → 0 ≤ l ∧ l ≤ L) :
    w.trackingAt plays r n ≤ ENNReal.ofReal (L ^ 2 + (w.target n) ^ 2) := by
  unfold World.trackingAt
  cases h : w.latency plays r n with
  | none => exact zero_le
  | some l =>
      obtain ⟨hl0, hlL⟩ := hl l h
      apply ENNReal.ofReal_le_ofReal
      have h1 := sq_sub_le_sq_add_sq_of_nonneg hl0 htgt
      have h2 : l ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) hlL
      linarith

end SharpSyncTracking

end Unisono.Solutions.Tight
