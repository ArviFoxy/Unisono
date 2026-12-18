/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.NewGround
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel
public import Unisono.Spec.Models.UnifiedWorldKernelBridge

/-!
# First crossings paid for by missed outputs

Keep the fractional part of progress across successive steps, including
a negative balance when replaying old positions. At a mute, reserve one
fractional frame plus the minimum step for the eventual restart. That
reserve is independent of the length of the gap.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Arrival
open Unisono.Spec Unisono.Solutions.Adaptive.UnifiedBoundKernel

variable (f : ℕ → Option ℝ)

private def balance (k : ℕ) : ℝ :=
  (lastPlayed f (k+1)).getD 0 - ⌊maxPlayed f (k+1)⌋₊

private def progress (k : ℕ) : ℝ :=
  (newFrames f 0 k).card + balance f k

private def reserve (s : ℝ) (k : ℕ) : ℝ :=
  if (f k).isSome then 0 else 1 + s

private theorem balance_le (k : ℕ) : balance f k ≤ 1 := by
  have h : (lastPlayed f (k+1)).getD 0 ≤ maxPlayed f (k+1) := by
    cases hl : lastPlayed f (k+1) with
    | none => exact maxPlayed_nonneg _ _
    | some x =>
      obtain ⟨ht,hx⟩ := lastPlayed_some hl
      exact le_maxPlayed hx (by omega)
  unfold balance
  linarith only [h, Nat.lt_floor_add_one (maxPlayed f (k+1))]

private theorem continuous_progress {k : ℕ} {x y : ℝ} (hx : f k = some x)
    (hy : f (k+1) = some y) (hxy : x < y) (h₂ : y < x+2) :
    progress f (k+1) = progress f k + (y-x) := by
  unfold progress balance
  rw [lastPlayed_succ_some hy, lastPlayed_succ_some hx, Option.getD_some, Option.getD_some]
  by_cases h : maxPlayed f (k+1) < y
  · have hg : NewGround f k := ⟨x,y,hx,hy,hxy,h₂,h⟩
    rw [card_newFrames_succ_of ⟨Nat.zero_le _,hg⟩, Nat.cast_add,
      Nat.cast_sub (Nat.floor_mono (maxPlayed_mono f (Nat.le_succ (k+1))))]
    ring
  · have hn : ¬ NewGround f k := fun hg => h (by
      obtain ⟨_,y',_,hy',_,_,hle⟩ := hg
      rw [hy, Option.some.injEq] at hy'
      exact hy'.symm ▸ hle)
    rw [newFrames_succ_of_not (fun ha => hn ha.2),
      maxPlayed_succ_some hy, max_eq_right (not_lt.mp h)]
    ring

private theorem replay_paid {k : ℕ} {y : ℝ} (hy : f (k+1) = some y) (hy0 : 0 ≤ y) :
    (lastPlayed f (k+1)).getD 0 - y ≤ (missedAt f (k+1) : ℝ) := by
  cases hl : lastPlayed f (k+1) with
  | none => exact le_trans (sub_nonpos.mpr hy0) (Nat.cast_nonneg _)
  | some x =>
    rw [missedAt_of_lastPlayed hy hl, Nat.cast_add, Option.getD_some]
    refine le_add_of_nonneg_of_le (Nat.cast_nonneg _) ?_
    have h : ((⌊1 - (y-x)⌋ : ℤ) : ℝ) ≤ (⌊1 - (y-x)⌋.toNat : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    linarith only [h, Int.lt_floor_add_one (1 - (y-x))]

/-- A jump to a new maximum discards at most one fractional frame.
Moving backwards instead incurs the replay debit in missedAt. -/
private theorem restart_progress {k : ℕ} {y : ℝ} (hy : f (k+1) = some y)
    (hy0 : 0 ≤ y) (hc : ¬ PlaysContinuously f k) :
    progress f k ≤ progress f (k+1) + max 1 (missedAt f (k+1) : ℝ) := by
  have hn : ¬ (0 ≤ k ∧ NewGround f k) := fun h => hc h.2.playsContinuously
  unfold progress
  rw [newFrames_succ_of_not hn, add_assoc]
  apply add_le_add_right
  by_cases h : maxPlayed f (k+1) ≤ y
  · have hb : 0 ≤ balance f (k+1) := by
      rw [balance, lastPlayed_succ_some hy, maxPlayed_succ_some hy, max_eq_left h]
      exact sub_nonneg.mpr (Nat.floor_le hy0)
    exact (balance_le f k).trans (le_add_of_nonneg_of_le hb (le_max_left ..))
  · unfold balance
    rw [maxPlayed_succ_some hy, max_eq_right (not_le.mp h).le,
      lastPlayed_succ_some hy, Option.getD_some]
    linarith only [(replay_paid f hy hy0).trans (le_max_right (1 : ℝ) _)]

private theorem jump_paid {k : ℕ} {x y : ℝ} (hx : f k = some x) (hy : f (k+1) = some y)
    (hc : ¬ PlaysContinuously f k) : 1 ≤ missedAt f (k+1) := by
  rw [missedAt_of_lastPlayed hy (lastPlayed_succ_some hx), trailing_succ_some hx]
  rcases le_or_gt y x with h | h
  · have h₁ : (1 : ℤ) ≤ ⌊1 - (y - x)⌋ := Int.le_floor.mpr (by push_cast; linarith)
    omega
  · have h₂ : x+2 ≤ y := not_lt.mp fun h' => hc ⟨x,y,hx,hy,h,h'⟩
    have h₁ : (1 : ℤ) ≤ ⌊y - x - 1⌋ := Int.le_floor.mpr (by push_cast; linarith)
    omega

variable {s : ℝ} (hs : 0 ≤ s) (hpos : ∀ k x, f k = some x → 0 ≤ x)
  (hstep : ∀ k x y, f k = some x → f (k+1) = some y → x < y → y < x+2 → x+s ≤ y)

include hs hpos hstep in
private theorem progress_step (k : ℕ) :
    progress f k + s + reserve f s (k+1) ≤
      progress f (k+1) + reserve f s k + (1+2*s) * missedAt f (k+1) := by
  have hm : 0 ≤ (missedAt f (k+1) : ℝ) := Nat.cast_nonneg _
  have hsm := mul_nonneg hs hm
  cases hy : f (k+1) with
  | none =>
    have hn : ¬ (0 ≤ k ∧ NewGround f k) := by
      rintro ⟨_,_,_,_,h,_,_,_⟩
      rw [hy] at h
      contradiction
    have hp : progress f (k+1) = progress f k := by
      unfold progress balance
      rw [newFrames_succ_of_not hn, maxPlayed_succ_none hy, lastPlayed_succ_none hy]
    rw [hp, missedAt_of_none hy, Nat.cast_one, mul_one]
    simp only [reserve, hy, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    split <;> linarith only [hs]
  | some y =>
    by_cases hc : PlaysContinuously f k
    · obtain ⟨x,z,hx,hz,h₁,h₂⟩ := hc
      rw [hy,Option.some.injEq] at hz
      subst z
      rw [continuous_progress f hx hy h₁ h₂]
      simp only [reserve, hx, hy, Option.isSome_some, ↓reduceIte]
      linarith only [hm,hsm,hstep k x y hx hy h₁ h₂]
    have h := restart_progress f hy (hpos _ _ hy) hc
    cases hx : f k with
    | none =>
      simp only [reserve, hx, hy, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ↓reduceIte]
      rcases le_total (missedAt f (k+1) : ℝ) 1 with h₁ | h₁
      · rw [max_eq_left h₁] at h
        linarith only [h,hm,hsm]
      · rw [max_eq_right h₁] at h
        linarith only [h,hsm]
    | some x =>
      have h₁ : (1 : ℝ) ≤ missedAt f (k+1) := by exact_mod_cast jump_paid f hx hy hc
      rw [max_eq_right h₁] at h
      simp only [reserve, hx, hy, Option.isSome_some, ↓reduceIte]
      linarith only [h,hs,mul_le_mul_of_nonneg_left h₁ hs]

include hs hpos hstep in
private theorem progress_bound (k : ℕ) :
    s * k + reserve f s k ≤ progress f k + (1+2*s) * missedBefore f (k+1) := by
  induction k with
  | zero =>
    rw [missedBefore_succ, show missedBefore f 0 = 0 from Finset.sum_range_zero _, zero_add]
    cases h : f 0 with
    | none =>
      rw [missedAt_of_none h]
      simp [reserve, progress, balance, h, lastPlayed, maxPlayed, newFrames]
      linarith only [hs]
    | some x =>
      have hx := hpos 0 x h
      have hm : 0 ≤ (1+2*s) * (missedAt f 0 : ℝ) := by positivity
      simp only [progress, balance, reserve, h, lastPlayed_succ_some h,
        Option.getD_some, maxPlayed, max_eq_left hx, newFrames, Finset.card_empty,
        Option.isSome_some, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add]
      exact add_nonneg (sub_nonneg.mpr (Nat.floor_le hx)) hm
  | succ k ih =>
    rw [Nat.cast_succ, missedBefore_succ f (k+1), Nat.cast_add, mul_add, mul_add]
    linarith only [ih, progress_step f hs hpos hstep k]

include hs hpos hstep in
/-- Uniform over all plays, including arbitrary initial positions, mutes,
skips and restarts. Only the lower speed during continuous steps is used. -/
theorem first_crossing_count (K : ℕ) :
    s * ((K : ℝ)-1) ≤ ((newFrames f 0 (K-1)).card : ℝ) +
      crossingLoss s * missedBefore f K + 1 := by
  have hc : crossingLoss s = 1+2*s := by
    change 1+(s+s) = _
    rw [two_mul]
  rw [hc]
  cases K with
  | zero =>
    rw [Nat.cast_zero,zero_sub,mul_neg,mul_one]
    exact le_trans (neg_nonpos.mpr hs) (by positivity)
  | succ k =>
    rw [Nat.cast_succ,add_sub_cancel_right,Nat.succ_sub_one]
    have h := progress_bound f hs hpos hstep k
    have hr : 0 ≤ reserve f s k := by unfold reserve; split <;> linarith only [hs]
    unfold progress at h
    linarith only [h,hr,balance_le f k]

end Unisono.Solutions.Tight.Arrival
