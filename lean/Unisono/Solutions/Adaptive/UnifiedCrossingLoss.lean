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
  if (f k).isSome then 0 else s + max 0 (balance f k)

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
    progress f k ≤ progress f (k+1) + max (max 0 (balance f k)) (missedAt f (k+1) : ℝ) := by
  have hn : ¬ (0 ≤ k ∧ NewGround f k) := fun h => hc h.2.playsContinuously
  unfold progress
  rw [newFrames_succ_of_not hn, add_assoc]
  apply add_le_add_right
  by_cases h : maxPlayed f (k+1) ≤ y
  · have hb : 0 ≤ balance f (k+1) := by
      rw [balance, lastPlayed_succ_some hy, maxPlayed_succ_some hy, max_eq_left h]
      exact sub_nonneg.mpr (Nat.floor_le hy0)
    exact (le_max_right ..).trans (le_add_of_nonneg_of_le hb (le_max_left ..))
  · have ht := (replay_paid f hy hy0).trans (le_max_right (max 0 (balance f k)) _)
    unfold balance at ht ⊢
    rw [maxPlayed_succ_some hy, max_eq_right (not_le.mp h).le,
      lastPlayed_succ_some hy, Option.getD_some]
    linarith only [ht]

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

/-- A break is billed at the last played sample, even if silence lasts
through the end of the prefix. -/
def breaksBefore (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, discontinuityAt f i

private theorem pays_break {k : ℕ} {x : ℝ} (hx : f k = some x) (hc : ¬ PlaysContinuously f k) :
    discontinuityAt f k = 1 :=
  ite_eq_left ⟨by rw [hx]; rfl, hc⟩

/-- Total cost that can be charged to misses and breaks, in units
of a missed sample. The price for a break may be fractional. -/
def interruptionUnits (e : ℝ) (K : ℕ) : ℝ :=
  missedBefore f K + e * breaksBefore f K

/-- The unit price covers a replay, an interior mute, and the two
interrupted steps plus the fractional frame at the start of a gap. -/
theorem crossingUnitLoss_bounds {e : ℝ} (hs : 0 ≤ s) (he : e ∈ Set.Icc (0 : ℝ) s) :
    let L := crossingUnitLoss s e
    1 ≤ L ∧ s ≤ L ∧ 1 + 2*s ≤ L * (1+e) ∧ L ≤ crossingLoss s := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one he.1
  have h : 1 + 2*s ≤ crossingUnitLoss s e * (1+e) := by
    rw [two_mul]
    exact (div_le_iff₀ hp).mp (le_max_right ..)
  have h₁ : 1 ≤ crossingUnitLoss s e := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [h, hs, he.2]
  refine ⟨h₁, le_max_left .., h, max_le ?_ ((div_le_iff₀ hp).mpr ?_)⟩
  · change s ≤ 1 + (s+s)
    linarith only [hs]
  · exact le_mul_of_one_le_right (add_nonneg zero_le_one (add_nonneg hs hs))
      (le_add_of_nonneg_right he.1)

include hs hpos hstep in
private theorem progress_step {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) s) (k : ℕ) :
    progress f k + s + reserve f s (k+1) ≤
      progress f (k+1) + reserve f s k +
        crossingUnitLoss s e * (missedAt f (k+1) + e * discontinuityAt f k) := by
  obtain ⟨h₁,hsL,hboth,_⟩ := crossingUnitLoss_bounds hs he
  have hm : 0 ≤ (missedAt f (k+1) : ℝ) := Nat.cast_nonneg _
  have hpaid : (missedAt f (k+1) : ℝ) ≤
      crossingUnitLoss s e * (missedAt f (k+1) + e * discontinuityAt f k) :=
    (le_mul_of_one_le_left hm h₁).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg he.1 (Nat.cast_nonneg _))) (zero_le_one.trans h₁))
  cases hy : f (k+1) with
  | none =>
    have hn : ¬ (0 ≤ k ∧ NewGround f k) := by
      rintro ⟨_,_,_,_,h,_,_,_⟩
      rw [hy] at h
      contradiction
    have hb : balance f (k+1) = balance f k := by
      unfold balance
      rw [maxPlayed_succ_none hy, lastPlayed_succ_none hy]
    have hp : progress f (k+1) = progress f k := by
      rw [progress, hb, newFrames_succ_of_not hn, ← progress]
    rw [hp, missedAt_of_none hy, Nat.cast_one]
    simp only [reserve, hy, hb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases hx : f k with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      linarith only [hsL,mul_nonneg (zero_le_one.trans h₁)
        (mul_nonneg he.1 (Nat.cast_nonneg (α := ℝ) (discontinuityAt f k)))]
    | some x =>
      have hd := pays_break f hx (by
        rintro ⟨_,_,_,hz,_⟩
        rw [hy] at hz
        contradiction)
      rw [hd, Nat.cast_one, mul_one]
      simp only [Option.isSome_some, ↓reduceIte]
      linarith only [hboth, max_le zero_le_one (balance_le f k)]
  | some y =>
    by_cases hc : PlaysContinuously f k
    · obtain ⟨x,z,hx,hz,h₂,h₃⟩ := hc
      rw [hy,Option.some.injEq] at hz
      subst z
      rw [continuous_progress f hx hy h₂ h₃]
      simp only [reserve, hx, hy, Option.isSome_some, ↓reduceIte]
      linarith only [hm,hpaid,hstep k x y hx hy h₂ h₃]
    have h := restart_progress f hy (hpos _ _ hy) hc
    cases hx : f k with
    | none =>
      simp only [reserve, hx, hy, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ↓reduceIte]
      have hsum := max_le (le_add_of_nonneg_right hm)
        (le_add_of_nonneg_left (le_max_left 0 (balance f k)))
      linarith only [h,hsum,hpaid]
    | some x =>
      have hj : (1 : ℝ) ≤ missedAt f (k+1) := by exact_mod_cast jump_paid f hx hy hc
      rw [max_eq_right ((max_le zero_le_one (balance_le f k)).trans hj)] at h
      rw [pays_break f hx hc, Nat.cast_one, mul_one]
      simp only [reserve, hx, hy, Option.isSome_some, ↓reduceIte]
      linarith only [h,hs,hboth,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hj)]

/-- Number of forced misses immediately following another forced miss.
An isolated miss or the first sample of a run gets no rebate. -/
def adjacentMisses (gate : ℕ → Bool) : ℕ → ℕ
  | 0 | 1 => 0
  | k+2 => adjacentMisses gate (k+1) + if gate k && gate (k+1) then 1 else 0

private theorem consecutive_step (s L : ℝ) {k : ℕ} (h₀ : f k = none) (h₁ : f (k+1) = none) :
    progress f k + s + reserve f s (k+1) + (L-s) =
      progress f (k+1) + reserve f s k + L * missedAt f (k+1) := by
  have hn : ¬ (0 ≤ k ∧ NewGround f k) := by
    rintro ⟨_,_,_,_,h,_,_,_⟩
    rw [h₁] at h
    contradiction
  unfold progress reserve balance
  rw [newFrames_succ_of_not hn, maxPlayed_succ_none h₁, lastPlayed_succ_none h₁, missedAt_of_none h₁]
  simp only [h₀,h₁,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.cast_one]
  ring

include hs hpos hstep in
private theorem progress_bound (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none)
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) s) (k : ℕ) :
    let L := crossingUnitLoss s e
    s * k + reserve f s k + (L-s) * adjacentMisses gate (k+1) ≤
      progress f k + L * (missedBefore f (k+1) + e * breaksBefore f k) := by
  intro L
  have hL : s ≤ L := (crossingUnitLoss_bounds hs he).2.1
  have hp := hs.trans hL
  induction k with
  | zero =>
    rw [adjacentMisses, Nat.cast_zero, mul_zero, mul_zero, add_zero, missedBefore_succ,
      show missedBefore f 0 = 0 from Finset.sum_range_zero _, zero_add,
      show breaksBefore f 0 = 0 from Finset.sum_range_zero _, Nat.cast_zero, mul_zero, add_zero]
    cases h : f 0 with
    | none =>
      rw [missedAt_of_none h]
      simpa [reserve, progress, balance, h, lastPlayed, maxPlayed, newFrames] using hL
    | some x =>
      have hx := hpos 0 x h
      have hm := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) (missedAt f 0))
      simp only [progress, balance, reserve, h, lastPlayed_succ_some h,
        Option.getD_some, maxPlayed, max_eq_left hx, newFrames, Finset.card_empty,
        Option.isSome_some, ↓reduceIte, Nat.cast_zero, zero_add]
      exact add_nonneg (sub_nonneg.mpr (Nat.floor_le hx)) hm
  | succ k ih =>
    rw [Nat.cast_succ, missedBefore_succ f (k+1), adjacentMisses,
      show breaksBefore f (k+1) = breaksBefore f k + discontinuityAt f k from
        Finset.sum_range_succ _ _, Nat.cast_add, Nat.cast_add, Nat.cast_add]
    split
    next h =>
      obtain ⟨h₀,h₁⟩ := Bool.and_eq_true _ _ |>.mp h
      have ha := consecutive_step f s L (hg k h₀) (hg (k+1) h₁)
      rw [Nat.cast_one]
      linarith only [ih,ha,mul_nonneg hp (mul_nonneg he.1
        (Nat.cast_nonneg (α := ℝ) (discontinuityAt f k)))]
    rw [Nat.cast_zero]
    have ha := progress_step f hs hpos hstep he k
    unfold L at *
    linarith only [ih,ha]

include hs hpos hstep in
/-- Breaks are counted at the last played output. They can finance the
fractional restart reserve only once, even in a long sequence of mutes. -/
theorem first_crossing_count_units (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none)
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) s) (K : ℕ) :
    let L := crossingUnitLoss s e
    s * ((K : ℝ)-1) + (L-s)*adjacentMisses gate K ≤ ((newFrames f 0 (K-1)).card : ℝ) +
      L * interruptionUnits f e K + 1 := by
  intro L
  have hL : 0 ≤ L := hs.trans (crossingUnitLoss_bounds hs he).2.1
  unfold interruptionUnits
  cases K with
  | zero =>
    rw [adjacentMisses,Nat.cast_zero,mul_zero,add_zero,zero_sub,mul_neg,mul_one]
    exact le_trans (neg_nonpos.mpr hs) (by have := he.1; positivity)
  | succ k =>
    rw [Nat.cast_succ,add_sub_cancel_right,Nat.succ_sub_one]
    have h := progress_bound f hs hpos hstep gate hg he k
    have hr : 0 ≤ reserve f s k := by
      unfold reserve
      split
      · exact le_rfl
      exact add_nonneg hs (le_max_left ..)
    have hb : breaksBefore f k ≤ breaksBefore f (k+1) := by
      unfold breaksBefore
      rw [Finset.sum_range_succ]
      exact Nat.le_add_right ..
    have hd := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hb) he.1) hL
    dsimp only [progress] at h
    unfold L at *
    linarith only [h,hr,hd,balance_le f k]

include hs hpos hstep in
/-- With no money reserved from the break objective, a mute may
interrupt two steps and discard one fractional frame. -/
theorem first_crossing_count_forced (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none)
    (K : ℕ) :
    s * ((K : ℝ)-1) + (1+s)*adjacentMisses gate K ≤ ((newFrames f 0 (K-1)).card : ℝ) +
      crossingLoss s * missedBefore f K + 1 := by
  have h := first_crossing_count_units f hs hpos hstep gate hg (e := 0) ⟨le_rfl,hs⟩ K
  have hL : crossingUnitLoss s 0 = crossingLoss s := by
    change max s (crossingLoss s / (1+0)) = _
    rw [add_zero, div_one, max_eq_right]
    change s ≤ 1+(s+s)
    linarith only [hs]
  have hsub : crossingLoss s - s = 1+s := by change 1+(s+s)-s = _; ring
  simpa only [hL, hsub, interruptionUnits, zero_mul, add_zero] using h

include hs hpos hstep in
theorem first_crossing_count (K : ℕ) :
    s * ((K : ℝ)-1) ≤ ((newFrames f 0 (K-1)).card : ℝ) +
      crossingLoss s * missedBefore f K + 1 :=
  (le_add_of_nonneg_right (by positivity)).trans
    (first_crossing_count_forced f hs hpos hstep (fun _ => false) (by simp) K)

section Advance
open Finset

/-- Misses after reaching n, but before reaching n + W. The maximum
position, in place of the current position, handles arbitrary replays. -/
def nearbyMisses (K W n : ℕ) : ℕ :=
  ∑ k ∈ range K, if n ≤ ⌊maxPlayed f k⌋₊ ∧ ⌊maxPlayed f k⌋₊ < n+W then missedAt f k else 0

/-- A missed output at position k can only affect earlier crossings
whose constraint intervals contain k. The shares are prices per miss,
independent of which crossings the competitor actually makes. -/
structure AdvancePlan (v : ℝ) where
  span : ℕ → ℕ
  share : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ share n
  overlap : ∀ (A : Finset ℕ) (k : ℕ),
    (∑ n ∈ A with n ≤ k ∧ k < n + span n, share n) ≤ v

private theorem overlap_card (A : Finset ℕ) (k W : ℕ) (span : ℕ → ℕ)
    (hs : ∀ n, span n ≤ W) :
    (A.filter fun n => n ≤ k ∧ k < n + span n).card ≤ W := by
  have h : (A.filter fun n => n ≤ k ∧ k < n + span n) ⊆ Ico (k+1-W) (k+1) := by
    intro n hn
    have := (mem_filter.mp hn).2
    have := hs n
    rw [mem_Ico]
    omega
  exact (card_le_card h).trans (by rw [Nat.card_Ico]; omega)

/-- A single missed output belongs to at most W such intervals,
regardless of which frames the comparator eventually crosses. -/
theorem sum_nearbyMisses (A : Finset ℕ) (K W : ℕ) :
    ∑ n ∈ A, nearbyMisses f K W n ≤ W * missedBefore f K := by
  unfold nearbyMisses missedBefore
  rw [sum_comm, Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (overlap_card A _ W (fun _ => W) (fun _ => le_rfl))

/-- The fixed horizon witness remains feasible, including references
strictly closer than the end of the window. -/
def AdvancePlan.uniform {v : ℝ} (hv : 0 ≤ v) (W : ℕ+) (ref : ℕ → Fin (W.val+1)) :
    AdvancePlan v where
  span n := (ref n).val
  share _ := v / W.val
  nonneg _ := div_nonneg hv (Nat.cast_nonneg _)
  overlap A k := by
    have hW : 0 < (W.val : ℝ) := Nat.cast_pos.mpr W.pos
    have hc := Nat.cast_le (α := ℝ) |>.mpr
      (overlap_card A k W.val (fun n => (ref n).val) fun n => Nat.le_of_lt_succ (ref n).isLt)
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (div_nonneg hv hW.le)).trans_eq
      (mul_div_cancel₀ _ hW.ne')

/-- For disjoint groups of nested intervals it suffices to verify
one total per endpoint. The bound is on the whole group, so it
continues to hold for every subset of observed crossings. -/
def AdvancePlan.grouped {v : ℝ} (hv : 0 ≤ v) (span : ℕ → ℕ) (share : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ share n)
    (hgroup : ∀ n m k : ℕ, n ≤ k → k < n + span n → m ≤ k → k < m + span m →
      n + span n = m + span m)
    (hcost : ∀ m : ℕ, (∑ n ∈ range m with n + span n = m, share n) ≤ v) :
    AdvancePlan v where
  span := span
  share := share
  nonneg := hn
  overlap A k := by
    let S := A.filter fun n => n ≤ k ∧ k < n + span n
    change ∑ n ∈ S, share n ≤ v
    rcases S.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · simpa only [he,sum_empty] using hv
    obtain ⟨_,hik,hki⟩ := mem_filter.mp hi
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hn n)) (hcost (i + span i))
    intro n hn'
    obtain ⟨_,hnk,hkn⟩ := mem_filter.mp hn'
    exact mem_filter.mpr ⟨mem_range.mpr (hnk.trans_lt hki),hgroup n i k hnk hkn hik hki⟩

/-- In a backwards scan, the cumulative load for a proposed interval
includes its own share and all shares already taken inside it. -/
def AdvancePlan.load {b : ℝ} (plan : AdvancePlan b) (n : ℕ) : ℝ :=
  ∑ i ∈ Ico n (n + plan.span n), plan.share i

/-- Reuse a single list of offers at every smaller budget. At any
position k, all accepted intervals covering k start inside the
earliest such interval. Its load pays for all of them. -/
def AdvancePlan.atBudget {b v : ℝ} (plan : AdvancePlan b) (hv : 0 ≤ v) : AdvancePlan v where
  span := plan.span
  share n := if plan.load n ≤ v then plan.share n else 0
  nonneg n := ite_nonneg (plan.nonneg n) le_rfl
  overlap A k := by
    let S := A.filter fun n => n ≤ k ∧ k < n + plan.span n
    let L := S.filter fun n => plan.load n ≤ v
    rw [← sum_filter]
    change ∑ n ∈ L, plan.share n ≤ v
    rcases L.eq_empty_or_nonempty with h | h
    · rwa [h, sum_empty]
    have hi := mem_filter.mp (min'_mem L h)
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => plan.nonneg i)) hi.2
    intro n hn
    exact mem_Ico.mpr ⟨min'_le L n hn,
      lt_of_le_of_lt (mem_filter.mp (mem_filter.mp hn).1).2.1 (mem_filter.mp hi.1).2.2⟩

/-- Credit only offers affordable at this budget. The base price is
always retained, including for intervals omitted by the scan. -/
def AdvancePlan.receipts {b : ℝ} (plan : AdvancePlan b) (B : Finset ℕ)
    (base offer : ℕ → ℝ) (z v : ℝ) : ℝ :=
  ∑ n ∈ B, min z (if plan.load n ≤ v then max (base n) (offer n) else base n)

theorem AdvancePlan.receipts_mono {b : ℝ} (plan : AdvancePlan b) (B : Finset ℕ)
    (base offer : ℕ → ℝ) (z : ℝ) : Monotone (plan.receipts B base offer z) := by
  intro u v huv
  refine sum_le_sum fun n _ => min_le_min_left _ ?_
  by_cases h : plan.load n ≤ u
  · rw [ite_eq_left h, ite_eq_left (h.trans huv)]
  rw [ite_eq_right h]
  split
  · exact le_max_left ..
  · exact le_rfl

/-- One-sided rounding retains every affordable offer. Use the
first grid point above v, including at a zero available budget. -/
theorem advanceBudget_round {b v : ℝ} (hv : 0 ≤ v) (hb : v ≤ b) (parts : ℕ) :
    ∃ i ≤ max 1 parts, v ≤ advanceBudgetAt b parts i ∧ advanceBudgetAt b parts i ≤ b ∧
      advanceBudgetAt b parts i ≤ v + advanceBudgetAt b parts 1 := by
  let g := max 1 parts
  have hg : 0 < g := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hp : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  rcases eq_or_lt_of_le (hv.trans hb) with h | h
  · subst b
    have hv0 := le_antisymm hb hv
    refine ⟨0, Nat.zero_le _, ?_⟩
    have hzero (j : ℕ) : advanceBudgetAt (0:ℝ) parts j = 0 :=
      zero_mul ((j:ℝ)/g)
    simp only [hv0, hzero, add_zero, le_refl, and_self]
  let x := v * g / b
  let i := ⌈x⌉₊
  have h0 : 0 ≤ x := by unfold x; positivity
  have hi : i ≤ g := Nat.ceil_le.mpr ((div_le_iff₀ h).mpr
    ((mul_le_mul_of_nonneg_right hb hp.le).trans_eq (mul_comm ..)))
  refine ⟨i, hi, ?_⟩
  change v ≤ b * (i / (g:ℝ)) ∧ b * (i / (g:ℝ)) ≤ b ∧ b * (i / (g:ℝ)) ≤ v + b * (↑(1:ℕ) / (g:ℝ))
  rw [Nat.cast_one, ← mul_div_assoc, ← mul_div_assoc, add_div_eq_mul_add_div _ _ hp.ne']
  have hlo := (div_le_iff₀ h).mp (show v * g / b ≤ (i : ℝ) from Nat.le_ceil x)
  have hhi : (i : ℝ) < v * g / b + 1 := Nat.ceil_lt_add_one h0
  have hhi' := (lt_div_iff₀ h).mp (sub_lt_iff_lt_add.mpr hhi)
  exact ⟨(le_div_iff₀ hp).mpr (hlo.trans_eq (mul_comm ..)),
    (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) h.le),
    (div_le_div_iff_of_pos_right hp).mpr (by linarith only [hhi'])⟩

/-- The grid error applies to the complete family of retained offers
at fixed z, uniformly in the topology, the actual deadlines and prices.
Only the forced interruptions after the first usable frame cost anything
on rounding up. -/
theorem AdvancePlan.grid_loss {b : ℝ} (plan : AdvancePlan b) (B : Finset ℕ)
    (base offer : ℕ → ℝ) (cost forced early deficit z : ℝ) (he : early ≤ forced)
    (parts : ℕ) {v : ℝ} (hv : 0 ≤ v) (hb : v ≤ b) :
    let value := fun u => cappedAdvanceValue cost forced early deficit z u
      (plan.receipts B base offer z u)
    ∃ i ≤ max 1 parts, v ≤ advanceBudgetAt b parts i ∧ advanceBudgetAt b parts i ≤ b ∧
      value v ≤ value (advanceBudgetAt b parts i) + (forced-early) * advanceBudgetAt b parts 1 := by
  intro value
  obtain ⟨i,hi,hlo,hhi,hd⟩ := advanceBudget_round hv hb parts
  refine ⟨i,hi,hlo,hhi,?_⟩
  let u := advanceBudgetAt b parts i
  have h := max_le_max (le_refl (0 : ℝ)) (sub_le_sub (plan.receipts_mono B base offer z hlo) (le_refl (z*deficit)))
  change (cost-v)*forced + v*early + max 0 (plan.receipts B base offer z v - z*deficit) ≤
    (cost-u)*forced + u*early + max 0 (plan.receipts B base offer z u - z*deficit) +
      (forced-early) * advanceBudgetAt b parts 1
  have hw := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hd) (sub_nonneg.mpr he)
  unfold u
  linarith only [hw,h]

/-- A missed output before the first usable frame cannot interrupt
an earlier crossing. Reserve its entire price outside the advance sum. -/
theorem weighted_nearbyMisses_early {v : ℝ} (plan : AdvancePlan v) (A : Finset ℕ)
    (K : ℕ) (early : ℕ → Bool)
    (he : ∀ k, early k → f k = none ∧ ∀ n ∈ A, ⌊maxPlayed f k⌋₊ < n) :
    (∑ n ∈ A, plan.share n * nearbyMisses f K (plan.span n) n) +
      v * (↑(∑ k ∈ range K, (early k).toNat) : ℝ) ≤ v * missedBefore f K := by
  simp only [nearbyMisses, missedBefore, Nat.cast_sum, Finset.mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  cases h : early k with
  | true =>
    obtain ⟨hf,ht⟩ := he k h
    rw [missedAt_of_none hf, Bool.toNat_true]
    refine le_of_eq (add_eq_right.mpr (sum_eq_zero fun n hn => ?_))
    rw [ite_eq_right (fun ha => not_le.mpr (ht n hn) ha.1), Nat.cast_zero, mul_zero]
  | false =>
    rw [Bool.toNat_false, Nat.cast_zero, mul_zero, add_zero]
    have h := mul_le_mul_of_nonneg_right (plan.overlap A ⌊maxPlayed f k⌋₊)
      (Nat.cast_nonneg (α := ℝ) (missedAt f k))
    rw [sum_mul, sum_filter] at h
    simpa only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero] using h

/-- Sum in output order, so a cluster of future deadlines can never
charge a single interruption more than v, even through replays. -/
theorem weighted_nearbyMisses {v : ℝ} (plan : AdvancePlan v) (A : Finset ℕ) (K : ℕ) :
    ∑ n ∈ A, plan.share n * nearbyMisses f K (plan.span n) n ≤ v * missedBefore f K := by
  simpa using weighted_nearbyMisses_early f plan A K (fun _ => false) (by simp)

/-- Save a minimum step when entering a gap. This pays for the restart
even if its first position is only fractionally ahead of the previous one. -/
private def cursor (s : ℝ) (k : ℕ) : ℝ :=
  (lastPlayed f (k+1)).getD 0 - if (f k).isSome then 0 else s

include hs hpos hstep in
private theorem cursor_step (hs1 : s ≤ 1) (k : ℕ) :
    cursor f s k + s ≤ cursor f s (k+1) + (1+s) * missedAt f (k+1) := by
  have hm : (0 : ℝ) ≤ missedAt f (k+1) := Nat.cast_nonneg _
  unfold cursor
  cases hy : f (k+1) with
  | none =>
    rw [lastPlayed_succ_none hy, missedAt_of_none hy]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,Nat.cast_one,mul_one]
    split <;> linarith only [hs,hs1]
  | some y =>
    rw [lastPlayed_succ_some hy, Option.getD_some]
    have hr := replay_paid f hy (hpos _ _ hy)
    cases hx : f k with
    | none =>
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
      linarith only [hr,mul_nonneg hs hm]
    | some x =>
      rw [lastPlayed_succ_some hx, Option.getD_some] at hr ⊢
      simp only [Option.isSome_some, ↓reduceIte]
      by_cases hc : PlaysContinuously f k
      · obtain ⟨a,b,ha,hb,h1,h2⟩ := hc
        rw [hx,Option.some.injEq] at ha
        rw [hy,Option.some.injEq] at hb
        subst a b
        linarith only [hstep k x y hx hy h1 h2,hm,mul_nonneg hs hm]
      have h1 : (1 : ℝ) ≤ missedAt f (k+1) := by exact_mod_cast jump_paid f hx hy hc
      linarith only [hr,mul_le_mul_of_nonneg_left h1 hs]

private theorem cursor_le (hs' : 0 ≤ s) (k : ℕ) : cursor f s k ≤ maxPlayed f (k+1) := by
  refine le_trans (sub_le_self _ (by split <;> linarith only [hs'])) ?_
  cases hl : lastPlayed f (k+1) with
  | none => exact maxPlayed_nonneg _ _
  | some x =>
    obtain ⟨hj,hx⟩ := lastPlayed_some hl
    exact le_maxPlayed hx (by omega)

include hs hpos hstep in
private theorem cursor_prefix (hs1 : s ≤ 1) (gate : ℕ → Bool)
    (hg : ∀ k, gate k → f k = none) (k : ℕ) :
    s * k + adjacentMisses gate (k+1) ≤ cursor f s k + (1+s) * missedBefore f (k+1) := by
  induction k with
  | zero =>
    rw [adjacentMisses, Nat.cast_zero, mul_zero, zero_add, missedBefore_succ,
      show missedBefore f 0 = 0 from Finset.sum_range_zero _, zero_add]
    cases h : f 0 with
    | none =>
      rw [missedAt_of_none h]
      simp [cursor,h,lastPlayed]
    | some x =>
      simp only [cursor, lastPlayed_succ_some h, Option.getD_some, h,
        Option.isSome_some, ↓reduceIte, sub_zero]
      exact add_nonneg (hpos _ _ h) (by positivity)
  | succ k ih =>
    rw [Nat.cast_succ, missedBefore_succ f (k+1), adjacentMisses, Nat.cast_add, Nat.cast_add]
    split
    next h =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
      have he : cursor f s (k+1) = cursor f s k := by
        simp only [cursor, hg k ha, hg (k+1) hb, lastPlayed_succ_none (hg (k+1) hb)]
      rw [he, missedAt_of_none (hg (k+1) hb), Nat.cast_one]
      linarith only [ih]
    rw [Nat.cast_zero]
    linarith only [ih,cursor_step f hs hpos hstep hs1 k]

include hs hpos hstep in
/-- If the first k outputs cannot reach frame n, even the slowest
continuous player must pay for any excess demand. Strictly less than
n frames are available, so equality at an integer costs another miss. -/
theorem shortageCount_le (hs1 : s ≤ 1) (gate : ℕ → Bool)
    (hg : ∀ k, gate k → f k = none) {k n : ℕ} (h : maxPlayed f k < n) :
    shortageCount s n k (adjacentMisses gate k) ≤ missedBefore f k := by
  let a := s * ((k : ℝ)-1) + adjacentMisses gate k - n
  have hx : a < (1+s) * missedBefore f k := by
    unfold a
    cases k with
    | zero =>
      rw [adjacentMisses, Nat.cast_zero, show missedBefore f 0 = 0 from Finset.sum_range_zero _,
        Nat.cast_zero, mul_zero]
      change (0 : ℝ) < n at h
      linarith only [h,hs]
    | succ k =>
      rw [Nat.cast_succ, add_sub_cancel_right]
      linarith only [h,cursor_prefix f hs hpos hstep hs1 gate hg k,cursor_le f hs k]
  change (if decide (a < 0) then 0 else ⌊a / (1+s)⌋₊ + 1) ≤ _
  simp only [decide_eq_true_eq]
  split
  · exact Nat.zero_le _
  next hn =>
    have hd : a / (1+s) < (missedBefore f k : ℝ) :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith only [hx])
    exact Nat.cast_lt.mp ((Nat.floor_le (div_nonneg (not_lt.mp hn) (by positivity))).trans_lt hd)

/-- A forced output pays at least one miss. Excess misses in an
earlier prefix are still present after subtracting all later forced outputs. -/
theorem missed_surplus_mono (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) :
    Monotone fun k => missedBefore f k - ∑ i ∈ range k, (gate i).toNat := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [missedBefore_succ, sum_range_succ]
  cases h : gate k with
  | false => rw [Bool.toNat_false]; omega
  | true => rw [missedAt_of_none (hg k h), Bool.toNat_true]; omega

include hs hpos hstep in
/-- Reserve s at the start of silence. The break pays for this reserve
once, and the first played sample spends it. Replays pay for any
backward motion separately. A forced silence costs only s here. -/
private theorem restart_step (hs1 : s ≤ 1) (gate : ℕ → Bool)
    (hg : ∀ k, gate k → f k = none) (k : ℕ) :
    cursor f s k + s + (1-s) * (gate (k+1)).toNat ≤
      cursor f s (k+1) + missedAt f (k+1) + s * discontinuityAt f k := by
  have hd := mul_nonneg hs (Nat.cast_nonneg (α := ℝ) (discontinuityAt f k))
  unfold cursor
  cases hy : f (k+1) with
  | none =>
    have hb : (1-s) * ((gate (k+1)).toNat : ℝ) ≤ 1-s := by
      cases gate (k+1) <;> simp [hs1]
    rw [lastPlayed_succ_none hy, missedAt_of_none hy]
    cases hx : f k with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.cast_one]
      linarith only [hb,hd]
    | some x =>
      have hc : ¬ PlaysContinuously f k := by
        rintro ⟨_,_,_,h,_⟩
        rw [hy] at h
        contradiction
      rw [pays_break f hx hc]
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Nat.cast_one]
      linarith only [hb]
  | some y =>
    have ng : gate (k+1) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [hg _ h] at hy; contradiction
    rw [lastPlayed_succ_some hy, Option.getD_some, ng, Bool.toNat_false, Nat.cast_zero, mul_zero]
    have hr := replay_paid f hy (hpos _ _ hy)
    cases hx : f k with
    | none =>
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
      linarith only [hr,hd]
    | some x =>
      rw [lastPlayed_succ_some hx, Option.getD_some] at hr ⊢
      simp only [Option.isSome_some, ↓reduceIte]
      by_cases hc : PlaysContinuously f k
      · obtain ⟨a,b,ha,hb,h₁,h₂⟩ := hc
        rw [hx,Option.some.injEq] at ha
        rw [hy,Option.some.injEq] at hb
        subst a b
        linarith only [hstep k x y hx hy h₁ h₂,hd,Nat.cast_nonneg (α := ℝ) (missedAt f (k+1))]
      rw [pays_break f hx hc, Nat.cast_one]
      linarith only [hr]

include hs hpos hstep in
private theorem restart_prefix (hs1 : s ≤ 1) (gate : ℕ → Bool)
    (hg : ∀ k, gate k → f k = none) (k : ℕ) :
    s * k + (1-s) * (∑ i ∈ range (k+1), (gate i).toNat : ℕ) ≤
      cursor f s k + missedBefore f (k+1) + s * breaksBefore f k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_add, sum_range_one, missedBefore_succ,
      show missedBefore f 0 = 0 from sum_range_zero _, zero_add,
      show breaksBefore f 0 = 0 from sum_range_zero _, Nat.cast_zero, mul_zero, add_zero]
    cases h : f 0 with
    | none =>
      rw [missedAt_of_none h, Nat.cast_one]
      have hb : (1-s) * ((gate 0).toNat : ℝ) ≤ 1-s := by
        cases gate 0 <;> simp [hs1]
      simp only [cursor,h,lastPlayed,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
        Option.getD_none, zero_sub]
      linarith only [hb]
    | some x =>
      have ng : gate 0 = false := Bool.eq_false_iff.mpr fun h' => by rw [hg _ h'] at h; contradiction
      simp only [cursor,lastPlayed_succ_some h,Option.getD_some,h,Option.isSome_some,↓reduceIte,
        sub_zero,ng,Bool.toNat_false,Nat.cast_zero,mul_zero]
      exact add_nonneg (hpos _ _ h) (Nat.cast_nonneg _)
  | succ k ih =>
    have he : breaksBefore f (k+1) = breaksBefore f k + discontinuityAt f k := sum_range_succ _ _
    rw [Nat.cast_succ,sum_range_succ,missedBefore_succ f (k+1),he,Nat.cast_add,Nat.cast_add,Nat.cast_add]
    linarith only [ih,restart_step f hs hpos hstep hs1 gate hg k]

include hs hpos hstep in
/-- A shortfall of available source can be paid for with missed
samples or by interrupting playback. Neither can be reused across
deadlines, so bound each deficit by the same total budget. -/
theorem restartDeficit_le (hs1 : s ≤ 1) (gate : ℕ → Bool)
    (hg : ∀ k, gate k → f k = none) {k K n : ℕ} (hk : k ≤ K) (h : maxPlayed f k < n) :
    restartDeficit s n k (∑ i ∈ range k, (gate i).toNat) ≤
      ((missedBefore f K - ∑ i ∈ range K, (gate i).toNat : ℕ) : ℝ) + s * breaksBefore f K := by
  change max 0 (s * ((k : ℝ) - 1 - (∑ i ∈ range k, (gate i).toNat : ℕ)) - n) ≤ _
  have hz := add_nonneg
    (Nat.cast_nonneg (α := ℝ) (missedBefore f K - ∑ i ∈ range K, (gate i).toNat))
    (mul_nonneg hs (Nat.cast_nonneg (α := ℝ) (breaksBefore f K)))
  refine max_le hz ?_
  cases k with
  | zero =>
    rw [Nat.cast_zero, sum_range_zero, Nat.cast_zero]
    linarith only [hz,hs,Nat.cast_nonneg (α := ℝ) n]
  | succ k =>
    have hb : breaksBefore f k ≤ breaksBefore f K :=
      sum_le_sum_of_subset (range_mono (Nat.le_of_succ_le hk))
    have hpaid : missedBefore f (k+1) ≤
        (missedBefore f K - ∑ i ∈ range K, (gate i).toNat) + ∑ i ∈ range (k+1), (gate i).toNat :=
      Nat.sub_le_iff_le_add.mp (missed_surplus_mono f gate hg hk)
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hpaid
    rw [Nat.cast_add] at hcast
    rw [Nat.cast_succ]
    linarith only [restart_prefix f hs hpos hstep hs1 gate hg k,
      (cursor_le f hs k).trans_lt h, hcast, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) hs]

/-- Normalize the price of a break by the missed-sample price and cap
its contribution at one minimum step. The zero-price case spends nothing. -/
def breakCredit (c : Weights) (s : ℝ) : ℝ :=
  s * breakFraction s c.missed c.discontinuities

theorem fraction_bounds (c : Weights) (hs : 0 < s) :
    breakFraction s c.missed c.discontinuities ∈ Set.Icc (0 : ℝ) 1 := by
  change (if decide (0 < (c.missed : ℝ)) then
    min 1 ((c.discontinuities : ℝ) / c.missed / s) else 0) ∈ Set.Icc (0 : ℝ) 1
  split
  · exact ⟨le_min zero_le_one (by positivity), min_le_left ..⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem credit_bounds (c : Weights) (hs : 0 < s) :
    breakCredit c s ∈ Set.Icc (0 : ℝ) s :=
  ⟨mul_nonneg hs.le (fraction_bounds c hs).1,
    mul_le_of_le_one_right hs.le (fraction_bounds c hs).2⟩

/-- Maximum omitted crossings per unit priced by the two objectives. -/
def holeLoss (c : Weights) (u : ℝ) : ℝ :=
  crossingUnitLoss (1-u) (breakCredit c (1-u))

theorem holeLoss_pos (c : Weights) {u : ℝ} (hu : u < 1) : 0 < holeLoss c u :=
  (sub_pos.mpr hu).trans_le (le_max_left ..)

/-- Only interruption units outside the interiors of guaranteed gaps
benefit from the break credit. This is the reduction before ranking. -/
theorem crossingUnitGap_saving (c : Weights) {u : ℝ} (hu : u < 1)
    (frames samples adjacent units : ℝ) (ha : adjacent ≤ units) :
    let s := 1-u
    let L := holeLoss c u
    let saving := (crossingLoss s - L) * (units - adjacent)
    crossingGap s frames samples adjacent + crossingLoss s * units =
      crossingUnitGap s L frames samples adjacent + L * units + saving ∧ 0 ≤ saving := by
  intro s L saving
  constructor
  · change crossingDeficit s frames samples - (1+s) * adjacent + (1+(s+s))*units =
      crossingDeficit s frames samples - (L-s)*adjacent + L*units + ((1+(s+s))-L)*(units-adjacent)
    ring
  · have hs : 0 < s := sub_pos.mpr hu
    exact mul_nonneg (sub_nonneg.mpr (crossingUnitLoss_bounds hs.le
      (credit_bounds c hs)).2.2.2) (sub_nonneg.mpr ha)

theorem credit_price_le (c : Weights) (hs : 0 < s) :
    (c.missed : ℝ) * breakCredit c s ≤ c.discontinuities := by
  by_cases h : 0 < (c.missed : ℝ)
  · have hb : breakFraction s c.missed c.discontinuities ≤ (c.discontinuities : ℝ) / c.missed / s := by
      change (if decide (0 < (c.missed : ℝ)) then
        min 1 ((c.discontinuities : ℝ) / c.missed / s) else 0) ≤ _
      rw [ite_eq_left (decide_eq_true h)]
      exact min_le_right ..
    unfold breakCredit
    rw [mul_comm s, mul_comm (c.missed : ℝ)]
    exact (le_div_iff₀ h).mp ((le_div_iff₀ hs).mp hb)
  rw [le_antisymm (le_of_not_gt h) c.missed.coe_nonneg,zero_mul]
  exact c.discontinuities.coe_nonneg

theorem units_ge_misses {e : ℝ} (he : 0 ≤ e) (K : ℕ) :
    (missedBefore f K : ℝ) ≤ interruptionUnits f e K :=
  le_add_of_nonneg_right (mul_nonneg he (Nat.cast_nonneg _))

/-- The two deadline maxima need not occur at the same block. Pay
the mandatory misses first. Only the remaining shortfall is eligible
for the break credit. -/
theorem pricedShortage_le {a m K : ℕ} {d : ℝ} (c : Weights) (hs : 0 < s)
    (hm : a + m ≤ missedBefore f K)
    (hd : d ≤ ((missedBefore f K - a : ℕ) : ℝ) + s * breaksBefore f K) :
    pricedShortage (breakFraction s c.missed c.discontinuities) a m d ≤
      interruptionUnits f (breakCredit c s) K := by
  let r := breakFraction s c.missed c.discontinuities
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := fraction_bounds c hs
  have hh : (a : ℝ) + m ≤ missedBefore f K := by exact_mod_cast hm
  rw [Nat.cast_sub (by omega)] at hd
  change (↑(a + m) : ℝ) + r * max 0 (d-m) ≤ (missedBefore f K : ℝ) + s*r*breaksBefore f K
  rw [Nat.cast_add,mul_max_of_nonneg _ _ hr.1,mul_zero,add_max,add_zero]
  refine max_le (hh.trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hs.le hr.1) (Nat.cast_nonneg _)))) ?_
  linarith only [mul_le_mul_of_nonneg_left hd hr.1,
    mul_le_of_le_one_left (sub_nonneg.mpr hh) hr.2]

/-- A break at k is charged at the frontier reached by playing k.
The accompanying miss or replay, if any, is charged at k+1. -/
def nearbyBreaks (K W n : ℕ) : ℕ :=
  ∑ k ∈ range K, if n ≤ ⌊maxPlayed f (k+1)⌋₊ ∧ ⌊maxPlayed f (k+1)⌋₊ < n+W
    then discontinuityAt f k else 0

def nearbyUnits (e : ℝ) (K W n : ℕ) : ℝ :=
  nearbyMisses f K W n + e * nearbyBreaks f K W n

theorem nearbyUnits_nonneg {e : ℝ} (he : 0 ≤ e) (K W n : ℕ) :
    0 ≤ nearbyUnits f e K W n :=
  add_nonneg (Nat.cast_nonneg _) (mul_nonneg he (Nat.cast_nonneg _))

private theorem weighted_nearbyBreaks {v : ℝ} (plan : AdvancePlan v) (A : Finset ℕ) (K : ℕ) :
    ∑ n ∈ A, plan.share n * nearbyBreaks f K (plan.span n) n ≤ v * breaksBefore f K := by
  simp only [nearbyBreaks,breaksBefore,Nat.cast_sum,Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  have h := mul_le_mul_of_nonneg_right (plan.overlap A ⌊maxPlayed f (k+1)⌋₊)
    (Nat.cast_nonneg (α := ℝ) (discontinuityAt f k))
  rw [sum_mul,sum_filter] at h
  simpa only [Nat.cast_ite,Nat.cast_zero,mul_ite,mul_zero] using h

theorem weighted_nearbyUnits {e v : ℝ} (he : 0 ≤ e) (plan : AdvancePlan v)
    (A : Finset ℕ) (K : ℕ) (early : ℕ → Bool)
    (h : ∀ k, early k → f k = none ∧ ∀ n ∈ A, ⌊maxPlayed f k⌋₊ < n) :
    (∑ n ∈ A, plan.share n * nearbyUnits f e K (plan.span n) n) +
      v * (↑(∑ k ∈ range K, (early k).toNat) : ℝ) ≤ v * interruptionUnits f e K := by
  simp only [nearbyUnits,interruptionUnits,mul_add,mul_left_comm _ e,sum_add_distrib,← Finset.mul_sum]
  rw [add_right_comm]
  exact add_le_add (weighted_nearbyMisses_early f plan A K early h)
    (mul_le_mul_of_nonneg_left (weighted_nearbyBreaks f plan A K) he)

theorem interruptionLoss_pos {e : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) :
    0 < interruptionLoss s e :=
  div_pos (add_pos_of_pos_of_nonneg zero_lt_one hs) (add_pos_of_pos_of_nonneg zero_lt_one he)

/-- Combine two valid charges for the same step. If breaks are free,
use the misses alone. At full credit a unit buys only one frame. -/
private theorem loss_le {e d m b : ℝ} (hs : 0 ≤ s) (he : e ∈ Set.Icc (0 : ℝ) s)
    (hm : d ≤ (1+s) * m) (hb : d ≤ m + s*b) :
    d ≤ interruptionLoss s e * (m + e*b) := by
  change d ≤ (1+s)/(1+e)*(m+e*b)
  rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one he.1)]
  rcases le_total m b with h | h
  · linarith only [mul_le_mul_of_nonneg_right hm (add_nonneg zero_le_one he.1),
      mul_le_mul_of_nonneg_left h (mul_nonneg (add_nonneg zero_le_one hs) he.1)]
  linarith only [mul_le_mul_of_nonneg_right hb (add_nonneg zero_le_one he.1),
    mul_nonneg (sub_nonneg.mpr he.2) (sub_nonneg.mpr h)]

include hs hpos hstep in
private theorem interruption_step (hs1 : s ≤ 1) {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) s) (k : ℕ) :
    cursor f s k + s ≤ cursor f s (k+1) +
      interruptionLoss s e * (missedAt f (k+1) + e * discontinuityAt f k) := by
  apply sub_le_iff_le_add'.mp
  refine loss_le hs he (sub_le_iff_le_add'.mpr (cursor_step f hs hpos hstep hs1 k)) ?_
  have h := restart_step f hs hpos hstep hs1 (fun _ => false) (by simp) k
  rw [Bool.toNat_false,Nat.cast_zero,mul_zero,add_zero,add_assoc] at h
  exact sub_le_iff_le_add'.mpr h

include hs hpos hstep in
/-- Charge interruptions only between the crossing and the deadline.
The known price of a break limits the lost progress per unit. -/
theorem advance_count (hs1 : s ≤ 1) {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) s)
    {i j K n m W : ℕ} {y : ℝ} (hi : f i = some y) (hn : (n : ℝ) ≤ y) (hm : m ≤ n+W)
    (hij : i ≤ j) (hj : j < K) (ht : maxPlayed f (j+1) < m) :
    s * ((j : ℝ) - i) ≤ (m : ℝ) - n + interruptionLoss s e * nearbyUnits f e K W n := by
  let loss := fun k => if n ≤ ⌊maxPlayed f k⌋₊ ∧ ⌊maxPlayed f k⌋₊ < n+W then missedAt f k else 0
  let br := fun k => if n ≤ ⌊maxPlayed f (k+1)⌋₊ ∧ ⌊maxPlayed f (k+1)⌋₊ < n+W
    then discontinuityAt f k else 0
  have hp := interruptionLoss_pos hs he.1
  have hbound : ∀ k, i ≤ k → k ≤ j →
      n + s * ((k : ℝ)-i) ≤ cursor f s k + interruptionLoss s e *
        ((∑ q ∈ range (k+1), loss q : ℕ) + e * (∑ q ∈ range k, br q : ℕ)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      simp only [cursor,hi,Option.isSome_some,↓reduceIte,lastPlayed_succ_some hi,
        Option.getD_some,sub_zero,sub_self,mul_zero,add_zero]
      have := he.1
      exact le_add_of_le_of_nonneg hn (by positivity)
    | succ k hk ih =>
      intro hkj
      have hlo := hn.trans (le_maxPlayed hi (Nat.lt_succ_of_le hk))
      have hhi := (maxPlayed_mono f (hkj.trans (Nat.le_succ j))).trans_lt ht
      have hu : ⌊maxPlayed f (k+1)⌋₊ < m :=
        Nat.cast_lt.mp ((Nat.floor_le (maxPlayed_nonneg f _)).trans_lt hhi)
      have ha : n ≤ ⌊maxPlayed f (k+1)⌋₊ ∧ ⌊maxPlayed f (k+1)⌋₊ < n+W :=
        ⟨Nat.le_floor hlo,hu.trans_le hm⟩
      rw [sum_range_succ loss,sum_range_succ br,show loss (k+1) = missedAt f (k+1) from ite_eq_left ha,
        show br k = discontinuityAt f k from ite_eq_left ha,Nat.cast_succ,Nat.cast_add,Nat.cast_add]
      linarith only [ih (by omega),interruption_step f hs hpos hstep hs1 he k]
  have hsum : (∑ q ∈ range (j+1), loss q) ≤ nearbyMisses f K W n :=
    sum_le_sum_of_subset (range_mono hj)
  have hbr : (∑ q ∈ range j, br q) ≤ nearbyBreaks f K W n :=
    sum_le_sum_of_subset (range_mono hj.le)
  have hpay := mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le (α := ℝ) |>.mpr hsum)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbr) he.1)) hp.le
  unfold nearbyUnits
  linarith only [hbound j hij le_rfl,hpay,(cursor_le f hs j).trans ht.le]

end Advance

section Recovery
open Finset

variable {speed : ℝ} (hfast : 1 ≤ speed)
  (hupper : ∀ k x y, f k = some x → f (k+1) = some y → x < y → y < x+2 → y-x ≤ speed)

/-- Count first crossings plus the fraction of the current record position.
During a continuous step the increase cannot exceed its length. A jump
adds no crossings and can increase the fraction by less than one. -/
private def coveredProgress (a k : ℕ) : ℝ :=
  (newFrames f a k).card + (maxPlayed f (k+1) - ⌊maxPlayed f (k+1)⌋₊)

include hfast hupper in
private theorem coveredProgress_step {a k : ℕ} (ha : a ≤ k) :
    coveredProgress f a (k+1) ≤ coveredProgress f a k + speed := by
  unfold coveredProgress
  by_cases h : NewGround f k
  · rw [card_newFrames_succ_of ⟨ha,h⟩, Nat.cast_add,
      Nat.cast_sub (Nat.floor_mono (maxPlayed_mono f (Nat.le_succ (k+1))))]
    obtain ⟨x,y,hx,hy,hxy,hy2,hmax⟩ := h
    rw [maxPlayed_succ_some hy, max_eq_left hmax.le]
    linarith only [hupper k x y hx hy hxy hy2, le_maxPlayed hx (Nat.lt_succ_self k)]
  · rw [newFrames_succ_of_not (fun he => h he.2)]
    linarith only [hfast, Nat.floor_le (maxPlayed_nonneg f (k+1)),
      Nat.lt_floor_add_one (maxPlayed f (k+1+1))]

include hfast hupper in
private theorem covered_count {a b : ℕ} (hab : a ≤ b) :
    ((newFrames f a b).card : ℝ) ≤ 1 + speed * ((b : ℝ) - a) := by
  have h : coveredProgress f a b ≤ 1 + speed * ((b : ℝ) - a) := by
    induction b, hab using Nat.le_induction with
    | base =>
      have he : newFrames f a a = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn => by
        obtain ⟨k,hk,hk',_⟩ := exists_of_mem_newFrames a a n hn
        exact (Nat.not_lt.mpr hk) hk'
      rw [coveredProgress, he, card_empty, Nat.cast_zero, sub_self, mul_zero, add_zero]
      linarith only [Nat.lt_floor_add_one (maxPlayed f (a+1))]
    | succ b hab ih =>
      rw [Nat.cast_succ]
      linarith only [ih, coveredProgress_step f hfast hupper hab]
  exact (le_add_of_nonneg_right (sub_nonneg.mpr (Nat.floor_le (maxPlayed_nonneg f (b+1))))).trans h

/-- Frames that need not be crossed between the earlier constraint and
the current frame. Count skips, the arbitrary initial offset and replays
through the same set difference. -/
def recoveryHoles (A : Finset ℕ) (m n : ℕ) : ℕ := (Ico m n \ A).card

include hfast hupper in
theorem recovery_count {m n j k K : ℕ} (hm : m ≤ n) (hj : j ≤ k+1)
    (hn : n ∈ newFrames f 0 K) (hmax : (n : ℝ) ≤ maxPlayed f (k+1+1))
    (hready : ∀ i y, f i = some y → (m : ℝ) ≤ y → j ≤ i) :
    (n : ℝ) - m ≤ speed * ((k : ℝ)+1 - j + 1) + recoveryHoles (newFrames f 0 K) m n := by
  let A := newFrames f 0 K
  have hsub : Icc m n ⊆ newFrames f (j-1) (k+1) ∪ (Ico m n \ A) := by
    intro d hd
    obtain ⟨hmd,hdn⟩ := mem_Icc.mp hd
    by_cases hc : d ∈ A
    · obtain ⟨i,_,_,hg,hlo,hhi⟩ := exists_of_mem_newFrames 0 K d hc
      have hik : i < k+1 := by
        by_contra! h
        exact (not_lt_of_ge ((Nat.cast_le.mpr hdn).trans (hmax.trans
          (maxPlayed_mono f (Nat.succ_le_succ h))))) hlo
      have hji : j ≤ i+1 := by
        have hg' := hg
        obtain ⟨_,y,_,hy,_⟩ := hg'
        rw [NewGround.maxPlayed_eq hg hy] at hhi
        exact hready _ _ hy ((Nat.cast_le.mpr hmd).trans hhi)
      exact mem_union_left _ (mem_newFrames_of (show j-1 ≤ i by omega) hg hlo hhi _ hik)
    · have hne : d ≠ n := fun he => hc (he.symm ▸ hn)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hmd,lt_of_le_of_ne hdn hne⟩,hc⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at hc
  have hreal : (n : ℝ)+1 - m ≤ ((newFrames f (j-1) (k+1)).card : ℝ) +
      recoveryHoles A m n := by
    have h := Nat.cast_le (α := ℝ) |>.mpr hc
    rwa [Nat.cast_sub (by omega),Nat.cast_succ,Nat.cast_add] at h
  have hb := covered_count f hfast hupper (show j-1 ≤ k+1 by omega)
  rw [Nat.cast_succ] at hb
  have hj' : (j : ℝ) ≤ (↑(j-1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show j ≤ j-1+1 by omega)
  change (n : ℝ) - m ≤ speed * ((k : ℝ)+1 - j + 1) + recoveryHoles A m n
  linarith only [hreal,hb,mul_le_mul_of_nonneg_left hj' (zero_le_one.trans hfast)]

/-- For each n, the earlier deadline to use and its price per
omitted crossing. The choice is independent of the competitor. -/
structure RecoveryPlan where
  prior : ℕ → ℕ
  le_frame : ∀ n, prior n ≤ n
  share : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ share n

def RecoveryPlan.charge (plan : RecoveryPlan) (A : Finset ℕ) (n : ℕ) : ℝ :=
  plan.share n * recoveryHoles A (plan.prior n) n

/-- The shares exposed by omitting k, before the set of frames played
by a competitor is known. Intervals are half-open at the later frame. -/
def RecoveryPlan.load (plan : RecoveryPlan) (B : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ n ∈ B, if k ∈ Ico (plan.prior n) n then plan.share n else 0

theorem RecoveryPlan.load_nonneg (plan : RecoveryPlan) (B : Finset ℕ) (k : ℕ) :
    0 ≤ plan.load B k :=
  sum_nonneg fun n _ => ite_nonneg (plan.nonneg n) le_rfl

/-- Exchange the order of charging. Any skipped frame can erase only
the shares of later frames whose intervals actually contain it. -/
theorem RecoveryPlan.sum_charge_le (plan : RecoveryPlan) {A B : Finset ℕ}
    (hab : A ⊆ B) (hprev : ∀ n ∈ A, Ico (plan.prior n) n ⊆ B) :
    (∑ n ∈ A, plan.charge A n) ≤ ∑ k ∈ B \ A, plan.load B k := by
  unfold load
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hab (fun n _ _ =>
    sum_nonneg fun _ _ => ite_nonneg (plan.nonneg n) le_rfl))
  refine sum_le_sum fun n hn => ?_
  have he : ((B \ A).filter (fun k => k ∈ Ico (plan.prior n) n)) =
      Ico (plan.prior n) n \ A := by
    ext k
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hprev n hn h.1,h.2⟩,h.1⟩⟩
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]
  exact le_rfl

/-- Price a hole together with its effect on later deadlines, then
subtract the total load. This pays the extra cost only at missing frames.
A single cap on the combined price suffices for both uses of each hole. -/
theorem RecoveryPlan.sum_price_le (plan : RecoveryPlan) {A B : Finset ℕ}
    (hab : A ⊆ B) (hprev : ∀ n ∈ A, Ico (plan.prior n) n ⊆ B) (price : ℕ → ℝ) :
    (∑ n ∈ A, max 0 (price n + plan.load B n)) - (∑ n ∈ B, plan.load B n) ≤
      ∑ n ∈ A, max 0 (price n - plan.charge A n) := by
  have h := plan.sum_charge_le hab hprev
  have hp : (∑ n ∈ A, max 0 (price n + plan.load B n)) ≤
      ∑ n ∈ A, (max 0 (price n - plan.charge A n) + plan.charge A n + plan.load B n) := by
    refine sum_le_sum fun n _ => max_le (add_nonneg (add_nonneg (le_max_left ..)
      (mul_nonneg (plan.nonneg n) (Nat.cast_nonneg _))) (plan.load_nonneg B n)) ?_
    exact add_le_add (sub_le_iff_le_add.mp (le_max_right ..)) le_rfl
  rw [sum_add_distrib,sum_add_distrib] at hp
  linarith only [h,hp,sum_sdiff hab (f := plan.load B)]

end Recovery

end Unisono.Solutions.Tight.Arrival
