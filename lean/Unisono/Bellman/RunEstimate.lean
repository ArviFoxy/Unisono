-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.DeliveryEstimate
public import Unisono.Bellman.Review
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable

/-!
# Price a timer decision with consecutive receipts

Test the two deadlines against the same packets and eligible receiver
requests. Compare the current round, the sender's frozen continuation
and the most any later value revision could explain. Condition on the
retained sender state and charge the residual against the five actual
playback costs, with subsequent actions free to change.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer.Receipts

open MeasureTheory Filter Finset Selection
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

section Receipts
variable {m : ℝ} (a : ℕ → Bool)

private theorem scan_succ (m : ℝ) (n : ℕ) :
    receiptScan m a (n+1) =
      if a n then receiptScan m a n + m else receiptScan m a n := by
  rw [receiptScan,List.range_succ,List.foldl_append]
  rfl

theorem scan_eq (m : ℝ) (n : ℕ) :
    receiptScan m a n = Gap.optimum m a n := by
  induction n with
  | zero =>
    rw [Gap.optimum,Gap.occurrences,range_zero,sum_empty,mul_zero]
    rfl
  | succ n ih =>
    rw [scan_succ,ih,Gap.optimum,Gap.optimum,Gap.occurrences,Gap.occurrences,sum_range_succ,mul_add]
    split <;> simp only [mul_one,mul_zero,add_zero]

/-- The forward scan attains the binary play/mute floor on the
given deadlines. -/
theorem scan_least (hm : 0 ≤ m) (n : ℕ) :
    IsLeast (Gap.paid m n '' {x | Gap.feasible a n x}) (receiptScan m a n) := by
  rw [scan_eq]
  exact Gap.isLeast a n hm

/-- A block unavailable to both choices contributes nothing to the
difference from the all-unavailable calculation. Count a shared block
once, at the difference of its two prices. -/
theorem changes_eq (b : ℕ → Bool) (x y : ℝ) (n : ℕ) :
    let d := receiptChanges x y a b n
    receiptScan x a n - receiptScan y b n =
      (receiptScan x (fun _ => true) n - receiptScan y (fun _ => true) n) +
        (d.1 - d.2.1 + d.2.2) := by
  dsimp only [receiptChanges,sSub,AlgScalar.sub]
  induction n with
  | zero => simp only [scan_eq,Gap.optimum,Gap.occurrences,range_zero,sum_empty,mul_zero,sub_self,
      add_zero]
  | succ n ih =>
    simp only [scan_succ]
    cases a n <;> cases b n <;>
      simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte] <;>
      linarith only [ih]

private theorem scan_full (x : ℝ) (n : ℕ) :
    receiptScan x (fun _ => true) n = x * n := by
  rw [scan_eq,Gap.optimum,Gap.occurrences]
  simp

/-- If the proposal only lengthens the deadline, the entire possible
upside relative to both being blocked comes from newly eligible blocks.
The shared service term can only reduce that upside. -/
theorem changes_longer {b : ℕ → Bool} {x y : ℝ} (h : ∀ k, b k → a k)
    (hp : y ≤ x) (n : ℕ) :
    let d := receiptChanges x y a b n
    d.2.1 = 0 ∧ d.2.2 ≤ 0 ∧ d.1 - d.2.1 + d.2.2 ≤ d.1 := by
  intro d
  have hz : d.2.1 = 0 := by
    dsimp only [d,receiptChanges]
    rw [scan_eq,Gap.optimum,Gap.occurrences]
    have hm (k : ℕ) : (b k && !a k) = false := by
      cases hb : b k with
      | false => rfl
      | true => rw [h k hb]; rfl
    simp only [hm,Bool.false_eq_true,↓reduceIte,sum_const_zero,mul_zero]
  have ht : d.2.2 ≤ 0 := by
    dsimp only [d,receiptChanges]
    rw [scan_eq,Gap.optimum]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp)
      (sum_nonneg fun _ _ => by split <;> norm_num)
  exact ⟨hz, ht, by rw [hz,sub_zero]; exact add_le_of_nonpos_right ht⟩

/-- At two ordered deadlines, both the net miss price and the
number of unavailable blocks decrease. No independence is needed. -/
private theorem bill_range {m : ℝ} {x : ℕ → ℝ} {f : ℕ → ℕ → Bool}
    (hx : ∀ k, x k ∈ Set.Icc 0 m) (hmono : Antitone x)
    (hf : ∀ i j, i ≤ j → ∀ k, f j k → f i k) (n : ℕ) :
    let g := fun i => receiptScan (x i) (f i) n / ((max 1 n : ℕ) : ℝ)
    Antitone g ∧ ∀ i, g i ∈ Set.Icc 0 (x i) := by
  intro g
  have hd : 0 < ((max 1 n : ℕ) : ℝ) := by positivity
  constructor
  · intro i j hij
    unfold g
    apply div_le_div_of_nonneg_right _ hd.le
    rw [scan_eq,scan_eq]
    refine (Gap.optimum_mono n (hx j).1 (hf i j hij)).trans ?_
    exact mul_le_mul_of_nonneg_right (hmono hij)
      (sum_nonneg fun _ _ => by split <;> norm_num)
  intro i
  unfold g
  rw [scan_eq]
  refine ⟨div_nonneg (Gap.optimum_nonneg _ _ (hx i).1) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (le_max_right 1 n)) (hx i).1)
  rw [← scan_full, scan_eq]
  exact Gap.optimum_mono n (hx i).1 (fun _ _ => rfl)

/-- Extremes of the difference of two bills. If the proposal extends
the deadline, the maximum is the entire earlier price and the minimum
is zero. A shorter deadline reverses the signs. -/
private theorem pair_range {m : ℝ} {x g : ℕ → ℝ}
    (hm : 0 ≤ m) (hx : ∀ k, x k ≤ m) (hg : Antitone g)
    (hb : ∀ k, g k ∈ Set.Icc 0 (x k)) (i j : ℕ) :
    let endAt := fun d => (if i < d then x i else 0) - (if j < d then x j else 0)
    g i - g j ∈ Set.Icc (endAt i) (endAt j) ∧ endAt j - endAt i ≤ m := by
  intro endAt
  rcases lt_trichotomy i j with h|rfl|h
  · simp only [endAt,lt_irrefl,h,not_lt.mpr h.le,↓reduceIte,sub_zero,Set.mem_Icc]
    exact ⟨⟨sub_nonneg.mpr (hg h.le),(sub_le_self _ (hb j).1).trans (hb i).2⟩,hx i⟩
  · simp only [endAt,sub_self,Set.mem_Icc,le_refl,and_self,hm]
  simp only [endAt,lt_irrefl,h,not_lt.mpr h.le,↓reduceIte,sub_self,Set.mem_Icc]
  exact ⟨⟨sub_le_sub (hb i).1 (hb j).2,sub_nonpos.mpr (hg h.le)⟩,by linarith only [hx j]⟩

private theorem average_range {R : ℕ} {m : ℝ} {l g u : Fin R → ℝ}
    (hm : 0 ≤ m) (base : ℝ) (h : ∀ r, g r ∈ Set.Icc (l r) (u r) ∧ u r - l r ≤ m) :
    let price := fun f : Fin R → ℝ => base + (∑ r, f r) / ((max 1 R : ℕ) : ℝ)
    price g ∈ Set.Icc (price l) (price u) ∧ price u - price l ≤ m := by
  intro price
  have hd : 0 < ((max 1 R : ℕ) : ℝ) := by positivity
  refine ⟨⟨add_le_add le_rfl (div_le_div_of_nonneg_right
    (sum_le_sum fun r _ => (h r).1.1) hd.le), add_le_add le_rfl
    (div_le_div_of_nonneg_right (sum_le_sum fun r _ => (h r).1.2) hd.le)⟩,?_⟩
  unfold price
  rw [add_sub_add_left_eq_sub,← sub_div,← sum_sub_distrib,div_le_iff₀ hd]
  refine (sum_le_sum fun r _ => (h r).2).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right _ _)) hm

private theorem single_test (x : ℝ) (i j : ℕ) :
    receiptScan x (fun _ => decide (i < j)) 1 / ((max 1 1 : ℕ) : ℝ) =
      if i < j then x else 0 := by
  simp only [scan_eq,Gap.optimum,Gap.occurrences,sum_range_one,decide_eq_true_eq,
    max_self,Nat.cast_one,div_one,mul_ite,mul_one,mul_zero]

end Receipts

section Reconsideration

/-- z is the cost difference just before either side can change
commands at the next review. It may include arbitrary later evidence. -/
def reassessed (v : BufferReview ℝ) (m g z : ℝ) : ℝ :=
  receiptSignal m (g + v.survive * v.clip z)

private theorem signal_le {m : ℝ} (hm : 0 ≤ m) (x : ℝ) : receiptSignal m x ≤ m :=
  max_le ((neg_nonpos.mpr hm).trans hm) (min_le_left ..)

private theorem clip_at_price (v : BufferReview ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : v.toProposal.1 → a ≤ max 0 v.toProposal.2) : v.clip a = a := by
  have hu : (if v.toProposal.1 then min a (max 0 v.toProposal.2) else a) = a := by
    split
    · next ht => exact min_eq_left (h ht)
    rfl
  change (if v.toIssued.1 then max (if v.toProposal.1 then min a (max 0 v.toProposal.2)
    else a) (-max 0 v.toIssued.2) else _) = _
  rw [hu]
  split
  · exact max_eq_left ((neg_nonpos.mpr (le_max_left ..)).trans ha)
  exact hu

/-- Exact maximum over every possible future value difference. This
allows even a perfectly informed revision of the future forecast,
with the same survival probability, movement prices and feasible moves. -/
theorem greatest (v : BufferReview ℝ) (m g : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ v.additional) :
    IsGreatest (Set.range (reassessed v m g)) (reviewCeiling v m g) := by
  have hb := (Review.survival v ha).1
  change IsGreatest _ (if v.toProposal.1 then
    receiptSignal m (g + v.survive * max 0 v.toProposal.2)
    else if decide (0 < v.survive) then m else receiptSignal m g)
  by_cases hp : v.toProposal.1 = true
  · rw [ite_eq_left hp]
    let P := max 0 v.toProposal.2
    have hP : 0 ≤ P := le_max_left ..
    refine ⟨⟨P, ?_⟩, ?_⟩
    · rw [reassessed,clip_at_price v P hP (fun _ => le_rfl)]
    rintro _ ⟨z,rfl⟩
    have h : v.clip z ≤ P := by
      unfold BufferReview.clip
      simp only [hp,↓reduceIte]
      split
      · exact max_le (min_le_right ..) ((neg_nonpos.mpr (le_max_left ..)).trans hP)
      exact min_le_right ..
    exact max_le_max le_rfl (min_le_min le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hb)))
  simp only [ite_eq_right hp,decide_eq_true_eq]
  rcases hb.eq_or_lt with h|h
  · rw [ite_eq_right (not_lt.mpr h.ge)]
    have he (z) : reassessed v m g z = receiptSignal m g := by
      rw [reassessed,← h,zero_mul,add_zero]
    exact ⟨⟨0,he 0⟩,by rintro _ ⟨z,rfl⟩; exact (he z).le⟩
  rw [ite_eq_left h]
  let z := max 0 ((m-g)/v.survive)
  have hz : m ≤ g + v.survive * z := by
    rw [← sub_le_iff_le_add',mul_comm]
    exact (div_le_iff₀ h).mp (le_max_right ..)
  refine ⟨⟨z, ?_⟩, ?_⟩
  · rw [reassessed,clip_at_price v z (le_max_left ..) (fun ht => (hp ht).elim)]
    change max (-m) (min m (g + v.survive * z)) = m
    rw [min_eq_left hz,max_eq_right ((neg_nonpos.mpr hm).trans hm)]
  rintro _ ⟨x,rfl⟩
  exact signal_le hm _

/-- Least positive residual even if later values are chosen after
seeing the full paired gain d. Clipping to zero permits no credit for
a harmful proposal. The exposure converts round prices to horizon prices. -/
theorem least_shortfall (v : BufferReview ℝ) (m g d : ℝ) (e : ℝ≥0)
    (hm : 0 ≤ m) (ha : 0 ≤ v.additional) :
    IsLeast (Set.range fun z => max 0 (d - e * max 0 (reassessed v m g z)))
      (max 0 (d - e * max 0 (reviewCeiling v m g))) := by
  obtain ⟨⟨z,hz⟩,h⟩ := greatest v m g hm ha
  refine ⟨⟨z,by simp only [hz]⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact max_le_max le_rfl (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (h (Set.mem_range_self x))) e.coe_nonneg))

/-- Three ways of accounting for the same receipt comparison.
Keep both signs for a forecast. The ceiling bounds how much positive
credit *any* continuation forecast could explain. -/
inductive Pricing
  | immediate
  | frozen
  | ceiling

def Pricing.apply (mode : Pricing) (v : BufferReview ℝ) (m g : ℝ) : ℝ :=
  match mode with
  | .immediate => receiptSignal m g
  | .frozen => reviewSignal v m g
  | .ceiling => max 0 (reviewCeiling v m g)

/-- The forecast can assign zero to the comparison or use any
continuation value before applying the actual switch constraints. -/
def revisions (v : BufferReview ℝ) (m g : ℝ) : Set ℝ :=
  insert 0 (Set.range (reassessed v m g))

theorem ceiling_greatest (v : BufferReview ℝ) (m g : ℝ) (hm : 0 ≤ m)
    (ha : 0 ≤ v.additional) :
    IsGreatest (revisions v m g) (Pricing.ceiling.apply v m g) := by
  obtain ⟨mem,upper⟩ := greatest v m g hm ha
  constructor
  · change max 0 (reviewCeiling v m g) ∈ insert 0 _
    rcases le_total 0 (reviewCeiling v m g) with h|h
    · rw [max_eq_right h]
      exact Or.inr mem
    rw [max_eq_left h]
    exact Or.inl rfl
  rintro x (rfl|h)
  · exact le_max_left ..
  exact (upper h).trans (le_max_right ..)

theorem Pricing.mem (mode : Pricing) (v : BufferReview ℝ) (m g : ℝ)
    (hm : 0 ≤ m) (ha : 0 ≤ v.additional) :
    mode.apply v m g ∈ revisions v m g := by
  cases mode with
  | immediate =>
    refine Or.inr ⟨0, ?_⟩
    rw [reassessed,clip_at_price v 0 le_rfl (fun _ => le_max_left ..),mul_zero,add_zero]
    rfl
  | frozen => exact Or.inr ⟨(1 + v.additional) * v.flow, rfl⟩
  | ceiling => exact (ceiling_greatest v m g hm ha).1

private theorem clipped_margin {m : ℝ} (hm : 0 ≤ m) (x d : ℝ) :
    (if 0 < receiptSignal m (x+d) ↔ 0 < receiptSignal m x then (0 : ℝ)
      else |receiptSignal m (x+d)|) =
      min m (max 0 ((if 0 < x then -d else d) - |x|)) := by
  change (if 0 < max (-m) (min m (x+d)) ↔ 0 < max (-m) (min m x) then (0 : ℝ)
    else |max (-m) (min m (x+d))|) = _
  rcases hm.eq_or_lt with hz|hp
  · rw [← hz,neg_zero,max_eq_left (min_le_left ..),max_eq_left (min_le_left ..),
      ite_eq_left Iff.rfl,min_eq_left (le_max_left ..)]
  simp only [lt_max_iff,not_lt.mpr (neg_nonpos.mpr hm),false_or,lt_min_iff,hp,true_and]
  by_cases hx : 0 < x
  · rw [ite_eq_left hx,abs_of_pos hx,show -d - x = -(x+d) by abel]
    by_cases hy : 0 < x+d
    · rw [ite_eq_left (iff_of_true hy hx),max_eq_left (neg_nonpos.mpr hy.le),min_eq_right hm]
    have hn := le_of_not_gt hy
    rw [ite_eq_right (fun h => hy (h.mpr hx)),min_eq_right (hn.trans hm),
      abs_of_nonpos (max_le (neg_nonpos.mpr hm) hn),max_eq_right (neg_nonneg.mpr hn)]
    rcases le_total (-m) (x+d) with h|h
    · rw [max_eq_right h,min_eq_right (neg_le.mp h)]
    rw [max_eq_left h,neg_neg,min_eq_left (le_neg.mpr h)]
  rw [ite_eq_right hx,abs_of_nonpos (le_of_not_gt hx),sub_neg_eq_add,add_comm d x]
  by_cases hy : 0 < x+d
  · have hg := lt_min hp hy
    rw [ite_eq_right (fun h => hx (h.mp hy)),max_eq_right ((neg_nonpos.mpr hm).trans hg.le),
      abs_of_pos hg,max_eq_right hy.le]
  rw [ite_eq_left (iff_of_false hy hx),max_eq_left (le_of_not_gt hy),min_eq_right hm]

private theorem Pricing.move (mode : Pricing) (v : BufferReview ℝ) (m : ℝ)
    {x y d : ℝ} (hd : 0 ≤ d) (h : x ≤ y + d) :
    mode.apply v m x ≤ mode.apply v m y + d := by
  have clip {a b : ℝ} (hab : a ≤ b+d) : receiptSignal m a ≤ receiptSignal m b + d := by
    change max (-m) (min m a) ≤ max (-m) (min m b) + d
    rw [← max_add_add_right,← min_add_add_right]
    exact max_le_max (le_add_of_nonneg_right hd) (min_le_min (le_add_of_nonneg_right hd) hab)
  have move (z : ℝ) : x+z ≤ y+z+d :=
    (add_le_add h le_rfl).trans_eq (add_right_comm ..)
  cases mode with
  | immediate => exact clip h
  | frozen => exact clip (move _)
  | ceiling =>
    change max 0 (reviewCeiling v m x) ≤ max 0 (reviewCeiling v m y) + d
    rw [← max_add_add_right]
    refine max_le_max (le_add_of_nonneg_right hd) ?_
    unfold reviewCeiling
    split
    · exact clip (move _)
    split
    · exact le_add_of_nonneg_right hd
    exact clip h

/-- Greatest regret of keeping and switching, respectively, over
the stated interval. Its endpoints need not have positive prior mass. -/
theorem receiptRegrets_spec {l u : ℝ} (h : l ≤ u) :
    let r := receiptRegrets l u
    IsGreatest ((fun z => max 0 z) '' Set.Icc l u) r.1 ∧
    IsGreatest ((fun z => max 0 (-z)) '' Set.Icc l u) r.2 ∧
    min r.1 r.2 ≤ (u-l)/2 := by
  intro r
  refine ⟨⟨⟨u,⟨h,le_rfl⟩,rfl⟩,?_⟩,⟨⟨l,⟨le_rfl,h⟩,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact max_le_max le_rfl hz.2
  · rintro _ ⟨z,hz,rfl⟩
    exact max_le_max le_rfl (neg_le_neg hz.1)
  change min (max 0 u) (max 0 (-l)) ≤ _
  have hp := div_nonneg (sub_nonneg.mpr h) zero_le_two
  rcases le_total u (-l) with h'|h'
  · exact (min_le_left ..).trans (max_le hp (by linarith only [h']))
  exact (min_le_right ..).trans (max_le hp (by linarith only [h']))

private theorem sign_le {l u z : ℝ} (hz : z ∈ Set.Icc l u) (x : ℝ) :
    let risk := receiptRegrets l u
    (if 0 < z ↔ 0 < x then 0 else |z|) ≤
      min risk.1 risk.2 + receiptSignGap x risk := by
  intro risk
  change _ ≤ min risk.1 risk.2 +
    ((if decide (0 < x) then risk.2 else risk.1) - min risk.1 risk.2)
  rw [← add_sub_assoc,add_sub_cancel_left]
  simp only [decide_eq_true_eq]
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    by_cases h : 0 < z
    · rw [ite_eq_left (iff_of_true h hx)]
      exact le_max_left ..
    rw [ite_eq_right (fun he => h (he.mpr hx)),abs_of_nonpos (le_of_not_gt h)]
    exact (neg_le_neg hz.1).trans (le_max_right ..)
  rw [ite_eq_right hx]
  by_cases h : 0 < z
  · rw [ite_eq_right (fun he => hx (he.mp h)),abs_of_pos h]
    exact hz.2.trans (le_max_right ..)
  rw [ite_eq_left (iff_of_false h hx)]
  exact le_max_left ..

/-- Slope of a line above the positive part on the two-deadline
interval. It depends only on the sender's information. -/
private def slope (l u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 0 ≤ l then 1 else u / (u-l)

/-- Maximum extra value allowed for seeing the receipts before choosing. -/
def receiptPremium (l u : ℝ) : ℝ :=
  let r := receiptRegrets l u
  min (min r.1 r.2) ((u-l)/4)

private theorem slope_bound {l u z : ℝ} (hz : z ∈ Set.Icc l u) :
    slope l u ∈ Set.Icc (0:ℝ) 1 ∧ max 0 z ≤ slope l u * z + receiptPremium l u := by
  have hu := hz.1.trans hz.2
  have hn : 0 ≤ receiptPremium l u :=
    le_min (le_min (le_max_left ..) (le_max_left ..))
      (div_nonneg (sub_nonneg.mpr hu) (by norm_num))
  unfold slope
  split
  next h =>
    rw [zero_mul,zero_add,max_eq_left (hz.2.trans h)]
    exact ⟨⟨le_rfl,zero_le_one⟩,hn⟩
  next hp =>
    split
    next h =>
      rw [one_mul,max_eq_right (h.trans hz.1)]
      exact ⟨⟨zero_le_one,le_rfl⟩,le_add_of_nonneg_right hn⟩
    next h =>
      have hu' := lt_of_not_ge hp
      have hl := lt_of_not_ge h
      have hd : 0 < u-l := sub_pos.mpr (hl.trans hu')
      let a := u / (u-l)
      have ha : a ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg hu'.le hd.le,(div_le_one hd).mpr (by linarith only [hl])⟩
      have he : a * (u-l) = u := div_mul_cancel₀ u hd.ne'
      have cost : a * (-l) ≤ receiptPremium l u := by
        change _ ≤ min (min (max 0 u) (max 0 (-l))) ((u-l)/4)
        refine le_min (le_min (le_trans ?_ (le_max_right ..))
          ((mul_le_of_le_one_left (neg_nonneg.mpr hl.le) ha.2).trans (le_max_right ..))) ?_
        · linarith only [he,mul_nonneg ha.1 hu'.le]
        rw [show a * (-l) = u * (-l) / (u-l) from div_mul_eq_mul_div _ _ _,
          div_le_iff₀ hd]
        nlinarith only [sq_nonneg (u+l)]
      refine ⟨ha,le_trans ?_ (add_le_add le_rfl cost)⟩
      refine max_le ?_ ?_
      · linarith only [mul_le_mul_of_nonneg_left hz.1 ha.1]
      linarith only [he,mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr ha.2)]

end Reconsideration

section Prices
variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ]
  (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (old st : AlgState H R ℝ)
  (a : Fin R → ℕ → ℕ → Bool) (n : ℕ)

local notation "alt" => timerProposal cfg p old st
local notation "i" => fun r => timerBin p r st.levels
local notation "j" => fun r => timerBin p r (alt)

/-- The empty table charges the same default service fee to each
schedule. That fee cancels, leaving timing and motion costs. -/
def fixedGain : ℝ :=
  gainAtRows cfg p old st (alt) (fun _ => [])

omit [DecidableEq H] pop in
private theorem fold_change (u v : Fin R → ℕ) (f : Fin R → ℕ → ℝ) :
    (List.finRange R).foldl (fun x r => if u r == v r then x
      else sAdd x (sSub (f r (u r)) (f r (v r)))) s0 =
        ∑ r, (f r (u r) - f r (v r)) := by
  rw [← foldl_sum_finRange]
  congr 1
  funext x r
  by_cases h : u r = v r
  · simp only [h,beq_self_eq_true,↓reduceIte]
    exact (add_eq_left.mpr (sub_self _)).symm
  rw [ite_eq_right (by simpa only [beq_iff_eq] using h)]
  rfl

def blockPrice (r : Fin R) (k : ℕ) : ℝ :=
  receiptScan (receiptPrice cfg p st.lastTarget k) (a r k) n / ((max 1 n : ℕ) : ℝ)

/-- Exact cancellation of the two original service prices. At the
tested commands no empirical delivery charge or prior charge survives
in addition to the observed miss price. -/
theorem gain_eq (hs : 0 ≤ p.weights.sync) :
    receiptGain cfg p old st a n = fixedGain cfg p old st +
      (∑ r, (blockPrice cfg p st a n r ((i) r) - blockPrice cfg p st a n r ((j) r))) /
        ((max 1 R : ℕ) : ℝ) := by
  let f := fun r => speakerMissFactor cfg p st.edges st.lastTarget r (decisionStats p old st r)
  let raw := fun r k => gridPenalty cfg p * ((f r).getD k 1 - 1)
  let change := fun r k =>
    receiptAdjustment cfg p st.lastTarget k ((f r).getD k 1) (a r k) n
  let u := fun r => raw r ((i) r) - raw r ((j) r)
  let v := fun r => change r ((i) r) - change r ((j) r)
  let D := ((max 1 R : ℕ) : ℝ)
  have h : timerGain cfg p old st (alt) - gainAtRows cfg p old st (alt) (fun _ => []) =
      (∑ r, u r) / D := by
    have h₀ := timerGain_error cfg p old st (alt) (fun _ => []) hs
    simp only [List.getD_nil] at h₀
    exact h₀
  have hv (r : Fin R) : u r + v r =
      blockPrice cfg p st a n r ((i) r) - blockPrice cfg p st a n r ((j) r) := by
    let P := gridPenalty cfg p
    let T := blockPrice cfg p st a n r
    change P * ((f r).getD ((i) r) 1 - 1) - P * ((f r).getD ((j) r) 1 - 1) +
      ((T ((i) r) - P * (f r).getD ((i) r) 1) - (T ((j) r) - P * (f r).getD ((j) r) 1)) =
      T ((i) r) - T ((j) r)
    ring
  have hv' := fold_change (i) (j) change
  change _ = ∑ r, v r at hv'
  change timerGain cfg p old st (alt) +
    (List.finRange R).foldl (fun x r => if (i) r == (j) r then x
      else sAdd x (sSub (change r ((i) r)) (change r ((j) r)))) s0 / D =
    gainAtRows cfg p old st (alt) (fun _ => []) + _ / D
  simp_rw [hv',← hv]
  rw [sum_add_distrib,add_div,← h]
  abel

/-- Total added service less lost service plus the signed timing
change on shared blocks. The two denominators normalize the round
length and speaker count independently, including empty sets. -/
def serviceValue : ℝ :=
  let x := receiptPrice cfg p st.lastTarget
  (∑ r, let d := receiptChanges (x ((i) r)) (x ((j) r)) (a r ((i) r)) (a r ((j) r)) n
        (d.1 - d.2.1 + d.2.2) / ((max 1 n : ℕ) : ℝ)) / ((max 1 R : ℕ) : ℝ)

/-- Switching, synchronization, timing outside the miss credit and
rounding remain in the first term, even if no callback can help. -/
theorem gain_split (hs : 0 ≤ p.weights.sync) :
    receiptGain cfg p old st a n =
      receiptGain cfg p old st (fun _ _ _ => true) n + serviceValue cfg p old st a n := by
  rw [gain_eq cfg p old st a n hs, gain_eq cfg p old st _ n hs, serviceValue,
    add_assoc,← add_div,← sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intro r _
  dsimp only [blockPrice]
  rw [← sub_div,← sub_div,← add_div,changes_eq]

/-- The two synthetic one-block tests cover all nested eligibility
masks and all window lengths. The range costs at most one miss price,
even when some speakers extend their deadlines and others shorten them. -/
theorem gain_range (hs : 0 ≤ p.weights.sync) (hm : 0 ≤ gridPenalty cfg p)
    (hmax : 0 < p.knobs.maxLat) (ha : ∀ r s t, s ≤ t → ∀ k, a r t k → a r s k) :
    let endAt := receiptEndpoint cfg p old st
    receiptGain cfg p old st a n ∈ Set.Icc (endAt false) (endAt true) ∧
      endAt true - endAt false ≤ gridPenalty cfg p := by
  let x := receiptPrice cfg p st.lastTarget
  have hx (k : ℕ) : x k ∈ Set.Icc 0 (gridPenalty cfg p) := by
    have h := missPriceShare_bounds cfg p st.lastTarget
      (gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat k)
    exact ⟨mul_nonneg hm h.1,mul_le_of_le_one_right hm h.2⟩
  have hanti : Antitone x := fun _ _ h =>
    mul_le_mul_of_nonneg_left (gridShare_antitone cfg p _ hmax h) hm
  let endAt := fun (cut : Fin R → ℕ) r =>
    (if (i) r < cut r then x ((i) r) else 0) - (if (j) r < cut r then x ((j) r) else 0)
  let actual := fun r => blockPrice cfg p st a n r ((i) r) - blockPrice cfg p st a n r ((j) r)
  have h (r : Fin R) : actual r ∈ Set.Icc (endAt (i) r) (endAt (j) r) ∧
      endAt (j) r - endAt (i) r ≤ gridPenalty cfg p := by
    obtain ⟨hg,hb⟩ := bill_range hx hanti (ha r) n
    exact pair_range hm (fun k => (hx k).2) hg hb ((i) r) ((j) r)
  dsimp only [receiptEndpoint,Bool.false_eq_true,↓reduceIte]
  simp only [gain_eq cfg p old st _ _ hs,blockPrice,single_test]
  exact average_range hm (fixedGain cfg p old st) h

end Prices

private theorem held_set {Ω : Type} [MeasurableSpace Ω] {l : Ω → List (ℕ × ℕ)}
    (hl : Measurable l) (n : ℕ) : MeasurableSet {p | frameHeld (l p) n} := by
  let step := fun (u : Bool) (x : ℕ × ℕ) => u || decide (x.1 ≤ n ∧ n < x.2)
  have eq (xs : List (ℕ × ℕ)) (u : Bool) : xs.foldl step u = (u || frameHeld xs n) := by
    induction xs generalizing u with
    | nil => simp only [List.foldl_nil,frameHeld,List.any_nil,Bool.or_false]
    | cons x xs ih =>
      rw [List.foldl_cons, ih]
      simp only [step,frameHeld,List.any_cons,Bool.or_assoc]
  have hm : Measurable fun p => (l p).foldl step false :=
    measurable_list_foldl (step := fun _ => step)
      ((Measurable.of_discrete (f := Function.uncurry step)).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) measurable_const hl
  simp only [eq,Bool.false_or] at hm
  exact (measurableSet_singleton true).preimage hm

private theorem measurable_scan {Ω : Type} [MeasurableSpace Ω] {m : Ω → ℝ}
    {a : Ω → ℕ → Bool} (hm : Measurable m) (ha : ∀ k, MeasurableSet {p | a p k}) (n : ℕ) :
    Measurable (fun p => receiptScan (m p) (a p) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp_rw [scan_succ]
    exact Measurable.ite (ha n) (ih.add hm) ih

private theorem measurable_accumulate {Ω : Type} [MeasurableSpace Ω] {R : ℕ}
    {i j : Fin R → Ω → ℕ} {f : Fin R → Ω → ℕ → ℝ}
    (h : ∀ r, Measurable (i r) ∧ Measurable (j r) ∧ ∀ k, Measurable fun p => f r p k)
    (l : List (Fin R)) {v : Ω → ℝ} (hv : Measurable v) :
    Measurable fun p => l.foldl (fun x r => if i r p == j r p then x else
      x + (f r p (i r p) - f r p (j r p))) (v p) := by
  induction l generalizing v with
  | nil => exact hv
  | cons r l ih =>
    obtain ⟨hi,hj,hf⟩ := h r
    have ha : Measurable (Function.uncurry (f r)) := measurable_from_prod_countable_left hf
    simp only [List.foldl_cons,beq_iff_eq] at ih ⊢
    exact ih (Measurable.ite (measurableSet_eq_fun hi hj) hv (hv.add
      ((ha.comp (measurable_id.prodMk hi)).sub (ha.comp (measurable_id.prodMk hj)))))

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]
  [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "M" => (c.missed : ℝ) * dep.rate

variable (mode : Pricing)

section Replay
variable (b n : ℕ)
local notation "F" => memory dep la c hk b
local notation "kept" => retained dep la c (kn := kn) ∘ view dep la c hk b

open Unisono.Solutions.Adaptive.Unified (unifiedWorld_measurableWorld
  measurable_codedStates_of_world)

local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn

/-- The pre-request cache with the receiver's clock and reference checks.
A request that cannot serve even its final output has no eligible frames. -/
def cache (p : UnifiedSpace H R) (r : Fin R) (q : ℕ) : List (ℕ × ℕ) :=
  let w := (W) p
  let h := dep.host r
  let d := w.speaker r
  let t := d.asked q
  let st := tightHostStateAt dep la c kn w la h (requestStep dep la c hk p r q)
  requestCache (cfg) (tp) h st ((w.clock h).read t) t (d.out ((q+1)*(cfg).outBlock r-1))

private theorem cache_measurable (r : Fin R) (q : ℕ) :
    Measurable fun p => cache dep la c hk p r q := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let h := dep.host r
  have hw := unifiedWorld_measurableWorld dep
  let st := fun p n => (S).states ((W) p) la n
  have hs : Measurable (Function.uncurry st) := measurable_from_prod_countable_left fun i =>
    measurable_codedStates_of_world hw (unifiedTightSolution_codedMeasurable dep la c kn) la i
  have hv : Measurable fun p => (st p (requestStep dep la c hk p r q)).views h :=
    (measurable_pi_apply _).comp ((comap_measurable _).fst.comp (measurable_codedState_toState.comp
      (hs.comp (measurable_id.prodMk (measurable_requestStep dep la c hk r q)))))
  have ht := hw.asked r q
  have hi := measurable_requestInputs (cfg) (tp) h ((measurable_tightState (cfg) (tp) h).comp hv)
    ((hw.clock_read h).comp (measurable_id.prodMk ht))
  have ha := measurableSet_lt ht (hw.out r ((q+1)*(cfg).outBlock r-1))
  simp only [cache,requestCache,AlgScalar.lt,Bool.and_eq_true,decide_eq_true_eq]
  exact Measurable.ite (((ha.inter ((measurableSet_singleton true).preimage hi.fst)).inter
    ((measurableSet_singleton true).preimage hi.snd.fst)).inter
    ((measurableSet_singleton true).preimage hi.snd.snd.fst)) hi.snd.snd.snd measurable_const

omit [DecidableEq H] [Fintype H] pop in
private theorem aligned_first {bs q a : ℕ} {l : List (ℕ × ℕ)}
    (ha : AlignedSepHeld bs l) (hf : frameHeld l q) (hb : q / bs = a) :
    frameHeld l (a*bs) := by
  obtain ⟨iv,hi,h⟩ := List.any_eq_true.mp hf
  obtain ⟨hl,hr⟩ := of_decide_eq_true h
  refine List.any_eq_true.mpr ⟨iv,hi,decide_eq_true ?_⟩
  rw [← hb]
  refine ⟨?_,lt_of_le_of_lt (Nat.div_mul_le_self ..) hr⟩
  exact (Nat.div_mul_cancel (ha.mem_props iv hi).1).ge.trans
    (Nat.mul_le_mul_right bs (Nat.div_le_div_right hl))

/-- Actual use of any frame in a resampling window witnesses the
first frame of its whole capture block in the eligible request cache. -/
theorem cache_of_play (p : UnifiedSpace H R) (r : Fin R) (i f : ℕ) {x : ℝ}
    (hx : (S).plays ((W) p) la r i = some x)
    (hf : |(f : ℝ) - x| < (la : ℕ)) :
    frameHeld (cache dep la c hk p r ((((W) p).speaker r).blockOf i))
      (f / (cfg).capBlock * (cfg).capBlock) := by
  let w := (W) p
  let d := w.speaker r
  let q := d.blockOf i
  let h := dep.host r
  let m := requestStep dep la c hk p r q
  let st := tightHostStateAt dep la c kn w la h m
  let now := (w.clock h).read (d.asked q)
  have hi : i ∈ d.block q := d.mem_blockOf i
  simp only [commandPosition_played dep la c hk,callbackClosed,decide_eq_true_eq] at hx
  split at hx
  · contradiction
  next he =>
    have ht : d.asked q < d.out ((q+1)*(cfg).outBlock r-1) := by
      have hu := List.mem_range'_1.mp hi
      have ha := (d.first_strictMono (Nat.lt_succ_self q)).le
      refine (lt_of_not_ge he).trans_le (d.out_strictMono.monotone ?_)
      rw [outBlock_eq]
      change i ≤ d.first (q+1) - 1
      omega
    rw [commandPosition_at_request dep la c hk p r hi] at hx
    change Adaptive.playAt ((stepAsked (cfg) (tp) h st now r (d.block q) (d.reported q)).plays) i =
      some x at hx
    obtain ⟨hs,ref,read,target,hc,_,hg⟩ :=
      stepAsked_mem_plays_guard _ _ _ _ _ _ _ _ (Adaptive.playAt_mem hx)
    have heq := stepAsked_eq_foldPlayStep (cfg) (tp) h st now r (d.block q) (d.reported q)
    dsimp only at heq
    rw [hs,hc] at heq
    cases hb : stepAskedFenceOk (cfg) (tp) h st now <;> rw [hb] at heq
    · rw [heq.2] at hx
      contradiction
    have hcand : candPlayableK (max 1 (la : ℕ)) st.held x :=
      (Bool.and_eq_true_iff.mp hg).1
    rw [max_eq_right la.pos] at hcand
    have hf' := (candPlayableK_window la.pos hcand).2 f hf
    have hv := tightHeldInv_run dep la c hk p la (lt_of_le_of_lt (Nat.zero_le r.val) r.isLt) m
    change frameHeld (requestCache (cfg) (tp) h st now (d.asked q)
      (d.out ((q+1)*(cfg).outBlock r-1))) _
    rw [requestCache,ite_eq_left (by
      simp only [AlgScalar.lt,decide_eq_true ht,hs,hb,hc,Option.isSome_some,Bool.and_true])]
    exact aligned_first (hv.held_aligned h) hf' rfl

/-- Check authorization before this callback, including coded recovery.
An equal-time receipt still needs the frame in the pre-request cache. -/
def receivedBy (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) (k q : ℕ) : Prop :=
  (blockReceipt dep la c kn ((W) p) r (b+1+k)).any fun t =>
    AlgScalar.le t ((((W) p).speaker r).asked q)

/-- Searching chronological requests from the first authorization
cannot discard any request that satisfies the receiver checks. -/
theorem receivedBy_of_cache (p : UnifiedSpace H R) (r : Fin R) (k q : ℕ)
    (hc : frameHeld (cache dep la c hk p r q) ((b+1+k)*(cfg).capBlock)) :
    receivedBy dep la c b kn p r k q := by
  let i := requestStep dep la c hk p r q
  let f := (b+1+k)*(cfg).capBlock
  let held := fun n => f ∈ ((S).states ((W) p) la (n+1)).held (dep.host r)
  have ht : (S).eventTime ((W) p) la i = (((W) p).speaker r).asked q := by
    have he := (Classical.choose_spec (unifiedTightSolution_exists_asked_step dep la c hk p la r q)).2
    unfold CodedSolution.eventTime
    rw [show earliest (((S).states ((W) p) la i).toState.key ((W) p))
      ((S).states ((W) p) la i).toState.due = some (.asked r q) from he]
    rfl
  have hh : held i := by
    dsimp only [cache,requestCache] at hc
    split at hc
    · have hinv := tightHeldInv_run dep la c hk p la (lt_of_le_of_lt (Nat.zero_le r.val) r.isLt) i
      exact Adaptive.codedSolution_held_mono (S) ((W) p) la (dep.host r) (Nat.le_succ i)
        (hinv.held_sound _ _ hc)
    · contradiction
  have ex : ∃ n, held n := ⟨i,hh⟩
  dsimp only [receivedBy,blockReceipt]
  rw [dite_eq_left ex,Option.any_some]
  exact decide_eq_true (((S).eventTime_mono ((W) p) la (Nat.find_min' ex hh)).trans_eq ht)

/-- On the issued path the block must meet the packet deadline and be
in the receiver's cache at some eligible request in the remaining time.
No assumption that the current admission decision lasts a whole round. -/
def available (p : UnifiedSpace H R) (r : Fin R) (j k : ℕ) : Prop :=
  let n := (b+1+k) * (cfg).capBlock
  let w := (W) p
  let level := gridPoint (max 1 kn.latGrid) kn.maxLat j
  ready dep la c kn b r k j p ∧ ∃ q, receivedBy dep la c b kn p r k q ∧
    frameHeld (cache dep la c hk p r q) n ∧
    requestFits (cfg) (tp) r (w.source.capture n) ((w.speaker r).asked q) level

/-- Equivalent to scanning the eligible pre-request caches. The actual
simulator can start that scan at the first receipt. -/
theorem available_iff (p : UnifiedSpace H R) (r : Fin R) (j k : ℕ) :
    let n := (b+1+k) * (cfg).capBlock
    let w := (W) p
    let level := gridPoint (max 1 kn.latGrid) kn.maxLat j
    available dep la c hk b p r j k ↔
      ready dep la c kn b r k j p ∧ ∃ q, frameHeld (cache dep la c hk p r q) n ∧
        requestFits (cfg) (tp) r (w.source.capture n) ((w.speaker r).asked q) level := by
  intro n w level
  constructor
  · rintro ⟨hd,q,_,hc,hf⟩
    exact ⟨hd,q,hc,hf⟩
  rintro ⟨hd,q,hc,hf⟩
  exact ⟨hd,q,receivedBy_of_cache dep la c hk b p r k q hc,hc,hf⟩

/-- Any use of any frame of this capture block passes the new test
whenever the receipt and its actual request meet their deadlines.
Late use and a change of trajectory remain in the continuation error. -/
theorem available_of_play (p : UnifiedSpace H R) (r : Fin R) (j k i f : ℕ) {x : ℝ}
    (hx : (S).plays ((W) p) la r i = some x) (hf : |(f : ℝ) - x| < (la : ℕ))
    (ha : f / (cfg).capBlock = b+1+k) (hd : ready dep la c kn b r k j p)
    (ht : requestFits (cfg) (tp) r (((W) p).source.capture ((b+1+k)*(cfg).capBlock))
      ((((W) p).speaker r).asked ((((W) p).speaker r).blockOf i))
      (gridPoint (max 1 kn.latGrid) kn.maxLat j)) :
    available dep la c hk b p r j k := by
  have h := cache_of_play dep la c hk p r i f hx hf
  rw [ha] at h
  exact (available_iff dep la c hk b p r j k).mpr ⟨hd,_,h,ht⟩

theorem available_measurable (r : Fin R) (j k : ℕ) :
    MeasurableSet {p | available dep la c hk b p r j k} := by
  let n := (b+1+k) * (cfg).capBlock
  have hw := unifiedWorld_measurableWorld dep
  simp only [available_iff,Set.ofPred_and,Set.ofPred_exists]
  refine (ready_measurable dep la c kn b r k j).inter (MeasurableSet.iUnion fun q =>
    MeasurableSet.inter ?_ ?_)
  · exact held_set (cache_measurable dep la c hk r q) n
  · simp only [requestFits,AlgScalar.le,decide_eq_true_eq]
    exact measurableSet_le (((((hw.asked r q).sub (hw.capture n)).add_const _).add_const _).add_const _)
      measurable_const

/-- The same cached request still qualifies at a later deadline. This
monotonicity concerns the two tests on the original path. A sender
intervention can change the path and is priced separately. -/
theorem available_mono (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) {i j : ℕ} (h : i ≤ j) :
    available dep la c hk b p r i k → available dep la c hk b p r j k := by
  rintro ⟨hd,q,ht,hc,hf⟩
  have hl := drain_grid_mono (tp) hk.maxLat_pos.le h
  refine ⟨?_,q,ht,hc,?_⟩
  · exact ready_mono dep la c kn b r k p hk.maxLat_pos.le h hd
  · simp only [requestFits,AlgScalar.le,decide_eq_true_eq] at hf ⊢
    exact hf.trans (add_le_add hl le_rfl)

def closed (p : UnifiedSpace H R) (r : Fin R) (j k : ℕ) : Bool :=
  if available dep la c hk b p r j k then false else true

/-- A longer buffer earns credit only for newly eligible requests.
In particular a speaker with no usable requests contributes no service
gain even if its packet delivery improves at every single deadline. -/
theorem longer_deadline (p : UnifiedSpace H R) (r : Fin R) {i j : ℕ} (h : i ≤ j) :
    let x := receiptPrice (cfg) (tp) ((kept) p).2.lastTarget
    let f := closed dep la c hk b p r
    let d := receiptChanges (x i) (x j) (f i) (f j) n
    d.2.1 = 0 ∧ d.2.2 ≤ 0 ∧ d.1 - d.2.1 + d.2.2 ≤ d.1 := by
  apply changes_longer
  · intro k
    simp only [closed,ite_eq_right_iff,Bool.false_eq_true,imp_false]
    exact mt (available_mono dep la c hk b p r k h)
  · exact mul_le_mul_of_nonneg_left
      (gridShare_antitone (cfg) (tp) _ hk.maxLat_pos h)
      (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)

def correction (r : Fin R) (p : UnifiedSpace H R) (j : ℕ) : ℝ :=
  let u := (kept) p
  let row := speakerMissFactor (cfg) (tp) u.2.edges u.2.lastTarget r (decisionStats (tp) u.1 u.2 r)
  receiptAdjustment (cfg) (tp) u.2.lastTarget j (row.getD j s1) (closed dep la c hk b p r j) n

/-- Net value at the delivery forecast if a new probe can admit the
receiver. The estimator floors every new RTT before testing admission. -/
def recoveryValue (r : Fin R) (p : UnifiedSpace H R) (j : ℕ) : ℝ :=
  let u := (kept) p
  let st := decisionStats (tp) u.1 u.2 r
  if AlgScalar.lt (tp).syncBudget (sMul (sQ 1 2) kn.rttFloor) then 0
  else receiptPrice (cfg) (tp) u.2.lastTarget j * (1 - deliveryPredProbAt (cfg) (tp) u.2.edges r st j)

/-- Realized net value of blocks with an eligible request in the replay. -/
def eligibleValue (r : Fin R) (p : UnifiedSpace H R) (j : ℕ) : ℝ :=
  let x := receiptPrice (cfg) (tp) ((kept) p).2.lastTarget j
  receiptScan x (fun k => !(closed dep la c hk b p r j k)) n / (n : ℝ)

/-- A rejected cold probe earns half the potential credit at each
deadline. Debit every actual eligible block at its full net value. -/
theorem blocked_correction (r : Fin R) (p : UnifiedSpace H R) {j : ℕ}
    (hj : j ≤ max 1 kn.latGrid) (hn : 0 < n)
    (hb : coldSyncBlocked (cfg) (tp) ((kept) p).2.edges r
      (decisionStats (tp) ((kept) p).1 ((kept) p).2 r)) :
    correction dep la c hk b n r p j =
      recoveryValue dep la c hk b r p j / 2 - eligibleValue dep la c hk b n r p j := by
  let x := receiptPrice (cfg) (tp) ((kept) p).2.lastTarget j
  have hs (a : ℕ → Bool) :
      receiptScan x a n + receiptScan x (fun k => !a k) n = x * n := by
    rw [← scan_full,scan_eq,scan_eq,scan_eq,Gap.optimum,Gap.optimum,Gap.optimum,← mul_add,
      Gap.occurrences,Gap.occurrences,Gap.occurrences,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro k _
    cases a k <;> simp
  let a := closed dep la c hk b p r j
  let u := (kept) p
  let stats := decisionStats (tp) u.1 u.2 r
  let q := deliveryPredProbAt (cfg) (tp) u.2.edges r stats j
  have hr : (speakerMissRisk (cfg) (tp) u.2.edges r stats).getD j 1 = coldMissRisk (tp) q := by
    rw [speakerMissRisk_getD_eq (cfg) (tp) u.2.edges r stats hj]
    have h₀ : stats.total = 0 := coldSyncBlocked_empty (cfg) (tp) u.2.edges r stats hb
    have he : speakerEmpProbAt (forecastBlocks (cfg) (tp) r stats.total) stats j = 0 := by
      simp [speakerEmpProbAt,h₀]
    rw [he,zero_add,modelMissRisk]
    exact ite_eq_left hb
  have he := congrArg (fun z : ℝ => z / (n : ℝ)) (hs a)
  rw [add_div,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne'] at he
  change receiptScan x a n / ((max 1 n : ℕ) : ℝ) - (M) *
    (speakerMissFactor (cfg) (tp) u.2.edges u.2.lastTarget r stats).getD j 1 = _
  rw [speakerMissFactor_eq (cfg) (tp) u.2.edges u.2.lastTarget r stats hj,hr,max_eq_right hn,
    mul_comm (coldMissRisk (tp) q), ← mul_assoc]
  change receiptScan x a n / (n : ℝ) - x * coldMissRisk (tp) q =
    (if AlgScalar.lt (tp).syncBudget (sMul (sQ 1 2) (tp).knobs.rttFloor) then 0
      else x * (1-q)) / 2 - receiptScan x (fun k => !a k) n / (n : ℝ)
  unfold coldMissRisk
  split
  · change _ - x * 1 = _
    linarith only [he]
  change _ - x * ((1+q)/(1+1)) = _
  linarith only [he]

/-- For any pattern of future admissions, the absolute error at this
bin is at most the original full price less the new credit. -/
theorem blocked_correction_le (r : Fin R) (p : UnifiedSpace H R) {j : ℕ}
    (hj : j ≤ max 1 kn.latGrid) (hn : 0 < n)
    (hb : coldSyncBlocked (cfg) (tp) ((kept) p).2.edges r
      (decisionStats (tp) ((kept) p).1 ((kept) p).2 r)) :
    let x := receiptPrice (cfg) (tp) ((kept) p).2.lastTarget j
    let v := recoveryValue dep la c hk b r p j / 2
    0 ≤ v ∧ |correction dep la c hk b n r p j| ≤ x - v := by
  intro x v
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (missPriceShare_bounds (cfg) (tp) _ _).1
  have hv : recoveryValue dep la c hk b r p j ∈ Set.Icc 0 x := by
    let u := (kept) p
    let s := decisionStats (tp) u.1 u.2 r
    have hq := deliveryPredProbAt_le (cfg) (tp) u.2.edges r s j
    have h₀ : s.total = 0 := coldSyncBlocked_empty (cfg) (tp) u.2.edges r s hb
    have hk' : 0 < ((max 1 (forecastBlocks (cfg) (tp) r 0) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    rw [h₀,zero_add,div_self hk'.ne'] at hq
    unfold recoveryValue
    dsimp only
    split
    · exact ⟨le_rfl,hx⟩
    exact ⟨mul_nonneg hx (sub_nonneg.mpr hq),mul_le_of_le_one_right hx
      (sub_le_self _ (projectedDelivery_nonneg none (cfg) (tp) u.2.edges r s j))⟩
  let z := fun k => !(closed dep la c hk b p r j k)
  have he : eligibleValue dep la c hk b n r p j ∈ Set.Icc 0 x := by
    change receiptScan x z n / (n : ℝ) ∈ Set.Icc 0 x
    rw [scan_eq]
    refine ⟨div_nonneg (Gap.optimum_nonneg z n hx) (Nat.cast_nonneg _),
      (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_⟩
    rw [← scan_full,scan_eq]
    exact Gap.optimum_mono n hx (fun _ _ => rfl)
  refine ⟨div_nonneg hv.1 zero_le_two,?_⟩
  rw [blocked_correction dep la c hk b n r p hj hn hb]
  unfold v
  exact abs_le.mpr ⟨by linarith only [he.2], by linarith only [hv.2, he.1]⟩

omit [DecidableEq H] [Fintype H] pop in
private theorem midpoint_error (d z : ℝ) :
    (∀ a : ℝ, max |d/2| |d/2-d| ≤ max |a| |a-d|) ∧
    |d/2-z| ≤ |d|/2 + max 0 (max (min 0 d-z) (z-max 0 d)) := by
  constructor
  · intro a
    have hl := (neg_le_abs a).trans (le_max_left |a| |a-d|)
    have hr := (le_abs_self a).trans (le_max_left |a| |a-d|)
    have hs := (neg_le_abs (a-d)).trans (le_max_right |a| |a-d|)
    have ht := (le_abs_self (a-d)).trans (le_max_right |a| |a-d|)
    exact max_le (abs_le.mpr ⟨by linarith only [hl,ht],by linarith only [hr,hs]⟩)
      (abs_le.mpr ⟨by linarith only [hr,hs],by linarith only [hl,ht]⟩)
  · have hl := (le_max_left (min 0 d-z) (z-max 0 d)).trans (le_max_right 0 _)
    have hr := (le_max_right (min 0 d-z) (z-max 0 d)).trans (le_max_right 0 _)
    rcases le_total 0 d with h|h
    · simp only [min_eq_left h,max_eq_right h,abs_of_nonneg h] at hl hr ⊢
      exact abs_le.mpr ⟨by linarith only [hr],by linarith only [hl]⟩
    simp only [min_eq_right h,max_eq_left h,abs_of_nonpos h] at hl hr ⊢
    exact abs_le.mpr ⟨by linarith only [hr],by linarith only [hl]⟩

/-- For the issued and proposed deadlines, minimize the worst error
between continued rejection and delivery after recovery. The actual
revision also pays for any outcome outside that interval. No model
accuracy or recovery probability is assumed. -/
theorem blocked_revision (r : Fin R) (p : UnifiedSpace H R) (hn : 0 < n)
    (hb : coldSyncBlocked (cfg) (tp) ((kept) p).2.edges r
      (decisionStats (tp) ((kept) p).1 ((kept) p).2 r)) :
    let i := issuedBin dep la c hk b r p
    let j := proposedBin dep la c hk b r p
    let pair := fun f : ℕ → ℝ => f i - f j
    let d := pair (recoveryValue dep la c hk b r p)
    let z := pair (eligibleValue dep la c hk b n r p)
    let e := pair (correction dep la c hk b n r p)
    e = d/2-z ∧ (∀ a : ℝ, max |d/2| |d/2-d| ≤ max |a| |a-d|) ∧
      |e| ≤ |d|/2 + max 0 (max (min 0 d-z) (z-max 0 d)) := by
  intro i j pair d z e
  have hi : i ≤ max 1 kn.latGrid := gridFloorIdx_bound (tp) _
  have hj : j ≤ max 1 kn.latGrid := gridFloorIdx_bound (tp) _
  have he : e = d/2-z := by
    unfold e d z pair
    rw [blocked_correction dep la c hk b n r p hi hn hb,
      blocked_correction dep la c hk b n r p hj hn hb]
    ring
  exact ⟨he, (midpoint_error d z).1, by rw [he]; exact (midpoint_error d z).2⟩

/-- Average the changes at the two bins *actually tested*. When a
speaker keeps its bin the terms cancel before averaging. -/
def revision (p : UnifiedSpace H R) : ℝ :=
  (∑ r, let f := correction dep la c hk b n r p
        f (issuedBin dep la c hk b r p) - f (proposedBin dep la c hk b r p)) /
      ((max 1 R : ℕ) : ℝ)

theorem corrected_gain (p : UnifiedSpace H R) :
    receiptGain (cfg) (tp) ((kept) p).1 ((kept) p).2 (closed dep la c hk b p) n =
      Refill.pricedGain dep la c (kn := kn) ((kept) p) + revision dep la c hk b n p := by
  exact congrArg (fun t : ℝ => Refill.pricedGain dep la c (kn := kn) ((kept) p) +
    t / ((max 1 R : ℕ) : ℝ)) (fold_change (fun r => issuedBin dep la c hk b r p)
      (fun r => proposedBin dep la c hk b r p) (fun r => correction dep la c hk b n r p))

theorem posted_measurable :
    Measurable[(F)] fun p => Refill.pricedGain dep la c (kn := kn) ((kept) p) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm : Measurable[(F)] (kept) := comap_measurable _
  exact (measurable_timerGain (cfg) (tp)).comp hm

/-- A mask measurable at commitment yields a sender calculation.
The replay uses the same calculation on the larger world σ-algebra. -/
private theorem masked_gain {u : MeasurableSpace (UnifiedSpace H R)}
    (hu : (F) ≤ u) (mask : UnifiedSpace H R → Fin R → ℕ → ℕ → Bool)
    (ha : ∀ r j k, MeasurableSet[u] {p | mask p r j k}) :
    Measurable[u] fun p => receiptGain (cfg) (tp) ((kept) p).1 ((kept) p).2 (mask p) n := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have ho := (show Measurable[(F)] (kept) from comap_measurable _).mono hu le_rfl
  let f := fun r (p : UnifiedSpace H R) j =>
    let v := (kept) p
    let row := speakerMissFactor (cfg) (tp) v.2.edges v.2.lastTarget r (decisionStats (tp) v.1 v.2 r)
    receiptAdjustment (cfg) (tp) v.2.lastTarget j (row.getD j s1) (mask p r j) n
  have hf (r : Fin R) (j : ℕ) : Measurable[u] fun p => f r p j := by
    obtain ⟨hr,hs⟩ := measurable_timerEntry (cfg) (tp) r j
    have h := @measurable_scan _ u _ (fun p => mask p r j)
      ((measurable_const (a := forecastMissPrice (cfg) (tp))).mul (hs.comp ho)) (ha r j) n
    exact (h.div_const _).sub (measurable_const.mul (hr.comp ho))
  have ht (r : Fin R) := tests_observable dep la c hk b r
  have he := @measurable_accumulate _ u R (issuedBin dep la c hk b) (proposedBin dep la c hk b)
    f (fun r => ⟨(ht r).1.mono hu le_rfl,(ht r).2.1.mono hu le_rfl,hf r⟩)
    (List.finRange R) _ (measurable_const (a := (0 : ℝ)))
  exact ((posted_measurable dep la c hk b).mono hu le_rfl).add (he.div_const _)

theorem gain_measurable :
    Measurable fun p => receiptGain (cfg) (tp) ((kept) p).1 ((kept) p).2
      (closed dep la c hk b p) n := by
  refine masked_gain dep la c hk b n
    ((memory_le dep la c hk b).trans (history_le dep la c hk b)) _ ?_
  intro r j k
  simpa only [closed,ite_eq_right_iff,Bool.false_eq_true,imp_false,Set.compl_ofPred] using
    (available_measurable dep la c hk b r j k).compl

local notation "V" => Review.reviewAt dep la c hk b

private theorem measurable_price {u : MeasurableSpace (UnifiedSpace H R)}
    (hu : (F) ≤ u) {g : UnifiedSpace H R → ℝ} (hg : Measurable[u] g) :
    Measurable[u] fun p => mode.apply ((V) p) (M) (g p) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have state : Measurable[(F)] (kept) := comap_measurable _
  have hm := state.mono hu le_rfl
  have clip {x : UnifiedSpace H R → ℝ} (hx : Measurable[u] x) :
      Measurable[u] fun p => receiptSignal (M) (x p) :=
    measurable_const.max (measurable_const.min hx)
  cases mode with
  | immediate => exact clip hg
  | frozen =>
    have prior := (measurable_bufferReview (cfg) (tp)).comp hm
    have h : Measurable[u] fun p => ((V) p).survive * ((V) p).value := by
      let f := fun p => Refill.pricedGain dep la c (kn := kn) ((kept) p)
      have hf : Measurable[u] f := (posted_measurable dep la c hk b).mono hu le_rfl
      have he : (fun p => ((V) p).survive * ((V) p).value) =
          fun p => ((V) p).gain (f p) - f p := by
        funext p
        exact (add_sub_cancel_left (f p) _).symm
      rw [he]
      exact prior.sub hf
    exact clip (hg.add h)
  | ceiling =>
    have move : Measurable[u] (fun p => ((V) p).toProposal) :=
      (measurable_reviewMove (cfg) (tp)).comp hm
    let q := holdRounds (tp) / (1 + holdRounds (tp))
    have hq : Measurable[u] (fun _ : UnifiedSpace H R => q) := measurable_const
    have alive : Measurable[u] (fun _ : UnifiedSpace H R => AlgScalar.lt s0 q) := measurable_const
    exact measurable_const.max (Measurable.ite ((measurableSet_singleton true).preimage move.fst)
      (clip (hg.add (hq.mul (measurable_const.max move.snd))))
      (Measurable.ite ((measurableSet_singleton true).preimage alive) measurable_const (clip hg)))

/-- Only active commitments count. Keep the signs when scoring a
forecast and allow only positive credit for the ceiling. -/
def signal (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := (kept) p
    mode.apply ((V) p) (M) (receiptGain (cfg) (tp) u.1 u.2 (closed dep la c hk b p) n)
  else 0

/-- Decompose the actual signal before applying the switching rule
and clipping. This is the input to the sender-memory projection. -/
theorem signal_split (p : UnifiedSpace H R) :
    signal dep la c hk mode b n p =
      if active dep la c hk b p then
        let u := (kept) p
        mode.apply ((V) p) (M)
          (receiptGain (cfg) (tp) u.1 u.2 (fun _ _ _ => true) n +
            serviceValue (cfg) (tp) u.1 u.2 (closed dep la c hk b p) n)
      else 0 := by
  unfold signal
  split
  · dsimp only
    rw [gain_split (cfg) (tp) _ _ _ n c.sync.coe_nonneg]
  rfl

/-- Apply the same valuation to the sender's own delivery forecast. -/
def posted (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    mode.apply ((V) p) (M) (Refill.pricedGain dep la c (kn := kn) ((kept) p))
  else 0

def response : UnifiedSpace H R → ℝ := unifiedMeasure[signal dep la c hk mode b n | (F)]

omit [DecidableEq H] [Fintype H] pop in
private theorem limit_nonneg : 0 ≤ (M) := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le

omit [DecidableEq H] [Fintype H] pop in
private theorem clip_bound (g : ℝ) : |receiptSignal (M) g| ≤ (M) := by
  have h := limit_nonneg dep c
  exact abs_le.mpr ⟨le_max_left ..,max_le ((neg_nonpos.mpr h).trans h) (min_le_left ..)⟩

omit [DecidableEq H] [Fintype H] pop in
private theorem price_bound (v : BufferReview ℝ) (g : ℝ) (ha : 0 ≤ v.additional) :
    |mode.apply v (M) g| ≤ (M) := by
  rcases mode.mem v (M) g (limit_nonneg dep c) ha with h|⟨z,h⟩
  · rw [h,abs_zero]
    exact limit_nonneg dep c
  rw [← h]
  exact clip_bound ..

theorem signal_bound (p : UnifiedSpace H R) :
    |signal dep la c hk mode b n p| ≤ if active dep la c hk b p then (M) else 0 := by
  unfold signal
  split
  · exact price_bound dep c mode _ _ (Review.hold_nonneg (tp))
  exact (abs_zero : |(0 : ℝ)| = 0).le

/-- The posted credit for the frozen valuation is exactly the one
used by the original sender review. -/
theorem posted_frozen (p : UnifiedSpace H R) :
    max 0 (posted dep la c hk .frozen b p) = (Review.estimate dep la c hk).read b p := by
  simp only [posted,Review.estimate,Review.score]
  split
  · let g := ((V) p).gain (prediction dep la c (kn := kn) ((kept) p))
    change max 0 (max (-(M)) (min (M) g)) = max 0 (min (M) g)
    rw [← max_assoc, max_eq_left (neg_nonpos.mpr (limit_nonneg dep c))]
  rw [min_eq_right (limit_nonneg dep c)]

/-- In the replay bound on the sender's frozen review, only the
adverse part of the receiver correction beyond the posted margin
costs anything. A tie keeps the issued command. -/
theorem review_margin (p : UnifiedSpace H R) :
    wrongSign (signal dep la c hk .frozen b n) (posted dep la c hk .frozen b) p =
      if active dep la c hk b p then
        let x := ((V) p).gain (Refill.pricedGain dep la c (kn := kn) ((kept) p))
        let d := revision dep la c hk b n p
        min (M) (max 0 ((if 0 < x then -d else d) - |x|))
      else 0 := by
  unfold wrongSign signal posted
  split
  · dsimp only [Pricing.apply,reviewSignal]
    simp only [corrected_gain]
    have h (v : BufferReview ℝ) (f d : ℝ) : v.gain (f+d) = v.gain f + d := add_right_comm ..
    simp only [h]
    exact clipped_margin (limit_nonneg dep c) _ _
  exact ite_eq_left Iff.rfl

theorem signal_mem : MemLp (signal dep la c hk mode b n) 2 unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm : Measurable (signal dep la c hk mode b n) :=
    Measurable.ite (hu _ (active_observable dep la c hk b))
      (measurable_price dep la c hk mode b hu (gain_measurable dep la c hk b n)) measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable (M) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (signal_bound dep la c hk mode b n p).trans ?_
  split
  · exact le_rfl
  exact limit_nonneg dep c

theorem posted_observable : Measurable[(F)] (posted dep la c hk mode b) :=
  Measurable.ite (active_observable dep la c hk b)
    (measurable_price dep la c hk mode b le_rfl (posted_measurable dep la c hk b)) measurable_const

theorem posted_mem : MemLp (posted dep la c hk mode b) 2 unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm := (posted_observable dep la c hk mode b).mono hu le_rfl
  refine MemLp.of_bound hm.aestronglyMeasurable (M) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  unfold posted
  split
  · exact price_bound dep c mode _ _ (Review.hold_nonneg (tp))
  rw [abs_zero]
  exact limit_nonneg dep c

/-- The first error is irreducible at this information level. The
second is the sender's excess error for this particular window. -/
theorem prediction_mse :
    let y := signal dep la c hk mode b n
    let q := response dep la c hk mode b n
    let x := posted dep la c hk mode b
    mse y x = mse y q + mse q x :=
  projection_mse ((memory_le dep la c hk b).trans (history_le dep la c hk b))
    (signal_mem dep la c hk mode b n) (posted_observable dep la c hk mode b).stronglyMeasurable
    (posted_mem dep la c hk mode b)

/-- Exact decision regret against the best deadline switch based on the
retained information. Ties keep the issued command. -/
theorem sign_regret :
    let y := signal dep la c hk mode b n
    let q := response dep la c hk mode b n
    let x := posted dep la c hk mode b
    (∀ A, MeasurableSet[(F)] A → (∫ p in A, y p ∂unifiedMeasure) ≤ opportunity q) ∧
      opportunity q - (∫ p in prefer x, y p ∂unifiedMeasure) =
        ∫ p, wrongSign q x p ∂unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi := (signal_mem dep la c hk mode b n).integrable (by norm_num)
  exact ⟨(best_selection hu hi).2,selection_error hu hi
    (posted_observable dep la c hk mode b).stronglyMeasurable⟩

theorem response_le : response dep la c hk mode b n ≤ᵐ[unifiedMeasure]
    (fun p => if active dep la c hk b p then (M) else 0) := by
  let cap := fun p => if active dep la c hk b p then (M) else 0
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm : Measurable[(F)] cap :=
    Measurable.ite (active_observable dep la c hk b) measurable_const measurable_const
  have hi : Integrable cap unifiedMeasure :=
    (integrable_const (M)).indicator (hu _ (active_observable dep la c hk b))
  have h := condExp_mono (m := F) ((signal_mem dep la c hk mode b n).integrable (by norm_num))
    hi (Eventually.of_forall fun p => (le_abs_self _).trans (signal_bound dep la c hk mode b n p))
  rw [condExp_of_stronglyMeasurable hu hm.stronglyMeasurable hi] at h
  exact h

/-- Both endpoints can be evaluated from the retained sender state
before seeing any of the packets or requests in the next round. -/
def endpoint (high : Bool) (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := (kept) p
    mode.apply ((V) p) (M) (receiptEndpoint (cfg) (tp) u.1 u.2 high)
  else 0

local notation "endsAt" => endpoint dep la c hk mode b

theorem endpoint_observable (high : Bool) : Measurable[(F)] ((endsAt) high) := by
  let cut := fun r p => timerBin (tp) r
    (if high then timerProposal (cfg) (tp) ((kept) p).1 ((kept) p).2 else ((kept) p).2.levels)
  have hc (r : Fin R) : Measurable[(F)] (cut r) := by
    obtain ⟨hi,hj,_⟩ := tests_observable dep la c hk b r
    cases high
    · exact hi
    exact hj
  have hg := masked_gain dep la c hk b 1 le_rfl (fun p r j _ => decide (j < cut r p))
    (fun r j _ => by
      simp only [decide_eq_true_eq]
      exact measurableSet_lt measurable_const (hc r))
  exact Measurable.ite (active_observable dep la c hk b)
    (measurable_price dep la c hk mode b le_rfl hg) measurable_const

theorem endpoint_bound (high : Bool) (p : UnifiedSpace H R) :
    |(endsAt) high p| ≤ if active dep la c hk b p then (M) else 0 := by
  unfold endpoint
  split
  · exact price_bound dep c mode _ _ (Review.hold_nonneg (tp))
  exact (abs_zero : |(0:ℝ)| = 0).le

private theorem endpoint_integrable (high : Bool) : Integrable ((endsAt) high) unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm := (endpoint_observable dep la c hk mode b high).mono hu le_rfl
  refine (integrable_const (μ := unifiedMeasure) (M)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (endpoint_bound dep la c hk mode b high p).trans ?_
  split
  · exact le_rfl
  exact limit_nonneg dep c

/-- The same interval works for every length, including an empty
window. Clipping and the frozen continuation cannot widen it. -/
theorem signal_range (p : UnifiedSpace H R) :
    signal dep la c hk mode b n p ∈ Set.Icc ((endsAt) false p) ((endsAt) true p) ∧
      (endsAt) true p - (endsAt) false p ≤ if active dep la c hk b p then (M) else 0 := by
  have ha (r : Fin R) (i j : ℕ) (h : i ≤ j) (k : ℕ) :
      closed dep la c hk b p r j k → closed dep la c hk b p r i k := by
    simp only [closed,ite_eq_right_iff,Bool.false_eq_true,imp_false]
    exact mt (available_mono dep la c hk b p r k h)
  have hm := limit_nonneg dep c
  obtain ⟨⟨hl,hu⟩,hw⟩ := gain_range (cfg) (tp) ((kept) p).1 ((kept) p).2 _
    n c.sync.coe_nonneg hm hk.maxLat_pos ha
  have mono : Monotone (mode.apply ((V) p) (M)) := by
    intro x y h
    simpa only [add_zero] using mode.move ((V) p) (M) (d := 0) le_rfl (by rwa [add_zero] : x ≤ y+0)
  unfold signal endpoint
  split
  · exact ⟨⟨mono hl,mono hu⟩,sub_le_iff_le_add'.mpr
      (mode.move _ _ hm (sub_le_iff_le_add'.mp hw))⟩
  exact ⟨⟨le_rfl,le_rfl⟩,(sub_self _).le⟩

/-- The Bayes gain given the actual sender memory is in the very
same interval. This needs no assumption about future delivery rates. -/
theorem response_range :
    ∀ᵐ p ∂unifiedMeasure, response dep la c hk mode b n p ∈
      Set.Icc ((endsAt) false p) ((endsAt) true p) := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi := (signal_mem dep la c hk mode b n).integrable (by norm_num)
  have hg := endpoint_integrable dep la c hk mode b
  have he (t : Bool) := condExp_of_stronglyMeasurable hu
    (endpoint_observable dep la c hk mode b t).stronglyMeasurable (hg t)
  have lower := condExp_mono (m := F) (hg false) hi
    (Eventually.of_forall fun p => (signal_range dep la c hk mode b n p).1.1)
  have upper := condExp_mono (m := F) hi (hg true)
    (Eventually.of_forall fun p => (signal_range dep la c hk mode b n p).1.2)
  rw [he] at lower upper
  filter_upwards [lower,upper] with p hl hh
  exact ⟨hl,hh⟩

def risks (p : UnifiedSpace H R) : ℝ × ℝ :=
  receiptRegrets ((endsAt) false p) ((endsAt) true p)

local notation "rr" => risks dep la c hk mode b

/-- The native trace uses the sign before clipping. At positive
price the sign is unchanged. At zero price both risks are zero. -/
theorem frozen_gap (p : UnifiedSpace H R) :
    let r := risks dep la c hk .frozen b p
    receiptSignGap (posted dep la c hk .frozen b p) r =
      receiptSignGap (Review.score dep la c hk b p) r := by
  intro r
  rcases (limit_nonneg dep c).eq_or_lt with h|h
  · have hz (d : Bool) : endpoint dep la c hk .frozen b d p = 0 := by
      have ht := endpoint_bound dep la c hk .frozen b d p
      rw [← h,ite_self] at ht
      exact abs_nonpos_iff.mp ht
    have hr : r = (0,0) := by
      change (max 0 (endpoint dep la c hk .frozen b true p),
        max 0 (-(endpoint dep la c hk .frozen b false p))) = _
      rw [hz,hz,neg_zero,max_self]
    rw [hr]
    simp only [receiptSignGap,ite_self]
  have hs : 0 < posted dep la c hk .frozen b p ↔ 0 < Review.score dep la c hk b p := by
    unfold posted Review.score
    split
    · let x := ((V) p).gain (Refill.pricedGain dep la c (kn := kn) ((kept) p))
      change 0 < max (-(M)) (min (M) x) ↔ 0 < x
      rw [lt_max_iff,lt_min_iff,or_iff_right (not_lt.mpr (neg_nonpos.mpr h.le)),and_iff_right h]
    exact Iff.rfl
  have hz : (s0 : ℝ) = 0 := rfl
  simp only [receiptSignGap,AlgScalar.lt,decide_eq_true_eq,hz,hs]

/-- Deterministic comparison on the available information. A change of
sign can only cost the smaller worst regret plus the explicit cost
of taking the forecast side. This is the integrand in price_split. -/
theorem sign_regret_range :
    ∀ᵐ p ∂unifiedMeasure,
      let r := (rr) p
      let x := posted dep la c hk mode b
      wrongSign (response dep la c hk mode b n) x p ≤
        min r.1 r.2 + receiptSignGap (x p) r := by
  filter_upwards [response_range dep la c hk mode b n] with p hp
  exact sign_le hp _

theorem robust_bound (p : UnifiedSpace H R) :
    let r := (rr) p
    (if preferProposal r then r.2 else r.1) = min r.1 r.2 ∧
    min r.1 r.2 ≤ if active dep la c hk b p then (M)/2 else 0 := by
  intro r
  obtain ⟨⟨hl,hu⟩,hw⟩ := signal_range dep la c hk mode b 0 p
  refine ⟨(Refill.timerKeepGap_spec r).1,(receiptRegrets_spec (hl.trans hu)).2.2.trans ?_⟩
  have h := div_le_div_of_nonneg_right hw (zero_le_two : (0:ℝ) ≤ 2)
  rw [ite_div,zero_div] at h
  exact h

/-- At any horizon the more robust sign costs at most half the nominal
miss price per unit of exposure. The sender's excess is separate. -/
theorem robust_sum (p : UnifiedSpace H R) (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, (exposure dep kn B α : ℝ) *
      min (risks dep la c hk mode j p).1 (risks dep la c hk mode j p).2 ≤ α * ((M)/2) :=
  exposure_sum dep la c hk p B α (div_nonneg (limit_nonneg dep c) zero_le_two)
    (fun j => (robust_bound dep la c hk mode j p).2)

/-- The sender bounds the opportunity of changing the issued command
by the robust part and the extra worst regret of keeping it. -/
theorem keep_sum (p : UnifiedSpace H R) (B : ℕ) (α : ℝ≥0) :
    let e := (exposure dep kn B α : ℝ)
    (∑ j ∈ range B, e * max 0 (endpoint dep la c hk mode j true p)) ≤
      α * ((M)/2) + ∑ j ∈ range B, e * timerKeepGap (risks dep la c hk mode j p) := by
  intro e
  refine le_trans ?_ (add_le_add (robust_sum dep la c hk mode p B α) le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add,← (Refill.timerKeepGap_spec _).2]
  exact le_rfl

/-- Accumulate the forecast sign error in price_split on one common
set of full measure. The cost of departing from the robust choice is
kept at the actual decisions where it occurs. -/
theorem sign_regret_sum (B : ℕ) (α : ℝ≥0) :
    ∀ᵐ p ∂unifiedMeasure,
      let e := (exposure dep kn B α : ℝ)
      (∑ j ∈ range B, e * wrongSign (response dep la c hk mode j n)
        (posted dep la c hk mode j) p) ≤ α * ((M)/2) +
          ∑ j ∈ range B, e * receiptSignGap (posted dep la c hk mode j p)
            (risks dep la c hk mode j p) := by
  filter_upwards [ae_all_iff.mpr (fun j => sign_regret_range dep la c hk mode j n)] with p hp
  intro e
  refine le_trans ?_ (add_le_add (robust_sum dep la c hk mode p B α) le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hp j) (exposure dep kn B α).coe_nonneg

/-- Price the information in a replay that the sender did not have
when choosing between the two commands. -/
def hindsight (p : UnifiedSpace H R) : ℝ :=
  receiptPremium ((endsAt) false p) ((endsAt) true p)

theorem hindsight_bounds (p : UnifiedSpace H R) :
    let r := (rr) p
    hindsight dep la c hk mode b p ∈ Set.Icc 0 (min r.1 r.2) ∧
      hindsight dep la c hk mode b p ≤ if active dep la c hk b p then (M)/4 else 0 := by
  intro r
  obtain ⟨⟨hl,hu⟩,hw⟩ := signal_range dep la c hk mode b 0 p
  have h := div_le_div_of_nonneg_right hw (by norm_num : (0:ℝ) ≤ 4)
  rw [ite_div,zero_div] at h
  exact ⟨⟨le_min (le_min (le_max_left ..) (le_max_left ..)) (div_nonneg
    (sub_nonneg.mpr (hl.trans hu)) (by norm_num)),min_le_left ..⟩,(min_le_right ..).trans h⟩

private theorem hindsight_integrable : Integrable (hindsight dep la c hk mode b) unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm (d : Bool) := (endpoint_observable dep la c hk mode b d).mono hu le_rfl
  have hp : Measurable (hindsight dep la c hk mode b) :=
    ((measurable_const.max (hm true)).min (measurable_const.max (hm false).neg)).min
      (((hm true).sub (hm false)).div_const _)
  refine (integrable_const (μ := unifiedMeasure) ((M)/4)).mono'
    hp.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have h := hindsight_bounds dep la c hk mode b p
  rw [Real.norm_eq_abs,abs_of_nonneg h.1.1]
  refine h.2.trans ?_
  split
  · exact le_rfl
  exact div_nonneg (limit_nonneg dep c) (by norm_num)

/-- The extra expected opportunity from seeing the future requests
is at most a quarter of the interval width, and zero when the sign is
fixed. A line above the positive part has a sender-measurable slope,
so its expected value is unchanged by Bayesian projection. -/
theorem hindsight_le :
    opportunity (signal dep la c hk mode b n) ≤
      opportunity (response dep la c hk mode b n) +
        ∫ p, hindsight dep la c hk mode b p ∂unifiedMeasure := by
  let y := signal dep la c hk mode b n
  let q := response dep la c hk mode b n
  let f := fun p => slope ((endsAt) false p) ((endsAt) true p)
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm := endpoint_observable dep la c hk mode b
  have hf : Measurable[(F)] f := Measurable.ite (measurableSet_le (hm true) measurable_const)
    measurable_const (Measurable.ite (measurableSet_le measurable_const (hm false)) measurable_const
      ((hm true).div ((hm true).sub (hm false))))
  have h (p : UnifiedSpace H R) := slope_bound (signal_range dep la c hk mode b n p).1
  have hf₂ : MemLp f 2 unifiedMeasure := by
    refine MemLp.of_bound (hf.mono hu le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (h p).1.1]
    exact (h p).1.2
  have hy : MemLp y 2 unifiedMeasure := signal_mem dep la c hk mode b n
  have hq : MemLp q 2 unifiedMeasure := hy.condExp (by norm_num)
  have hi := hy.integrable (by norm_num)
  have he := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable
    (hf₂.integrable_mul hy) hi
  have heq : (∫ p, (f*y) p ∂unifiedMeasure) = ∫ p, (f*q) p ∂unifiedMeasure :=
    (integral_condExp hu (f := f * y) (μ := unifiedMeasure)).symm.trans (integral_congr_ae he)
  have hp := hindsight_integrable dep la c hk mode b
  have hs := integral_mono (opportunity_integrable hi) ((hf₂.integrable_mul hy).add hp)
    (fun p => (h p).2)
  simp only [Pi.add_apply] at hs
  rw [integral_add (hf₂.integrable_mul hy) hp,heq] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  refine integral_mono (hf₂.integrable_mul hq)
    (opportunity_integrable (hq.integrable (by norm_num))) fun p => ?_
  rcases le_total (q p) 0 with hn|hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (h p).1.1 hn).trans (le_max_left ..)
  exact (mul_le_of_le_one_left hn (h p).1.2).trans (le_max_right ..)

end Replay

/-- Positive part after projection. Cap pointwise to avoid relying on a
choice of version on null histories. -/
def estimate (n : ℕ) : Refill.Estimate dep la c hk where
  read b p := max 0 (min (if active dep la c hk b p then (M) else 0)
    (response dep la c hk mode b n p))
  observable b := measurable_const.max ((Measurable.ite (active_observable dep la c hk b)
    measurable_const measurable_const).min stronglyMeasurable_condExp.measurable)
  bounds b p := by
    refine ⟨le_max_left .., max_le ?_ (min_le_left ..)⟩
    split
    · exact limit_nonneg dep c
    exact le_rfl

variable (n : ℕ)
local notation "Q" => estimate dep la c hk mode n

section SelectionCost
variable (b : ℕ) (e : ℝ≥0)
local notation "F" => memory dep la c hk b
local notation "y" => signal dep la c hk mode b n

theorem read_eq : (Q).read b =ᵐ[unifiedMeasure] fun p => max 0 (response dep la c hk mode b n p) := by
  filter_upwards [response_le dep la c hk mode b n] with p hp
  exact congrArg (max 0) (min_eq_right hp)

/-- The opportunity charged in the Bellman comparison is exactly the
best expected gain on the clipped replay label for this information. -/
theorem price_eq :
    Refill.predicted dep la c hk (Q) b e =
      ENNReal.ofReal ((e : ℝ) * opportunity (response dep la c hk mode b n)) := by
  unfold Refill.predicted Refill.scaled opportunity
  rw [integral_const_mul,integral_congr_ae (read_eq dep la c hk mode n b)]

/-- Bound the regret of the posted decision by a quantity observable
from one receiver replay per world. The upper bound also pays for
hindsight about future receipts and eligible requests. -/
theorem sign_regret_le_replay :
    let observedGain := signal dep la c hk mode b n
    let q := response dep la c hk mode b n
    let x := posted dep la c hk mode b
    (∫ p, wrongSign q x p ∂unifiedMeasure) ≤ ∫ p, wrongSign observedGain x p ∂unifiedMeasure := by
  intro observedGain q x
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi := (signal_mem dep la c hk mode b n).integrable (by norm_num)
  have ha : MeasurableSet (prefer x) :=
    hu _ (prefer_measurable (posted_observable dep la c hk mode b).stronglyMeasurable)
  rw [← (sign_regret dep la c hk mode b n).2]
  simp_rw [error_eq (z := observedGain) (r := x)]
  rw [integral_sub (opportunity_integrable hi) (hi.indicator ha),integral_indicator ha]
  exact sub_le_sub (opportunity_le hu hi) le_rfl

/-- Price the optimal retained-state opportunity by the value of
following the posted sign and the cost of sign errors. A harmful
switch is a negative contribution to the first expectation. -/
theorem price_split :
    let observedGain := signal dep la c hk mode b n
    let q := response dep la c hk mode b n
    let x := posted dep la c hk mode b
    Refill.predicted dep la c hk (Q) b e =
      ENNReal.ofReal ((e : ℝ) * ((∫ p in prefer x, observedGain p ∂unifiedMeasure) +
        ∫ p, wrongSign q x p ∂unifiedMeasure)) := by
  rw [price_eq,sub_eq_iff_eq_add'.mp (sign_regret dep la c hk mode b n).2]

def replayCharge : ℝ≥0∞ := ENNReal.ofReal ((e : ℝ) * opportunity (y))

theorem price_le_replay :
    Refill.predicted dep la c hk (Q) b e ≤ replayCharge dep la c hk mode n b e := by
  rw [price_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (opportunity_le ((memory_le dep la c hk b).trans (history_le dep la c hk b))
      ((signal_mem dep la c hk mode b n).integrable (by norm_num))) e.coe_nonneg)

/-- Compare with the full five-objective continuation, allowing all
future decisions to change. Only positive residuals can defeat the
charge. No restriction is placed on those continuations' performance. -/
theorem shortfall_le_paired (L : ℝ≥0) (N : ℕ) (π τ : Policy dep la c kn) :
    Refill.shortfall dep la c hk (Q) b L N e π τ ≤
      ENNReal.ofReal (opportunity (difference dep la c L N π τ - (e : ℝ) • (y))) := by
  let d := difference dep la c L N π τ
  let r := unifiedMeasure[d | (F)]
  let s := Refill.scaled dep la c hk (Q) b e
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hd : Integrable d unifiedMeasure := (difference_memLp dep la c L N π τ).integrable (by norm_num)
  have hy : Integrable ((e : ℝ) • (y)) unifiedMeasure :=
    ((signal_mem dep la c hk mode b n).integrable (by norm_num)).const_mul _
  have hr : Integrable r unifiedMeasure := integrable_condExp
  have hs : Integrable s unifiedMeasure := Refill.scaled_integrable ..
  have hn : 0 ≤ opportunity (-r) := integral_nonneg fun _ => le_max_left ..
  refine ENNReal.ofReal_le_ofReal ((sub_le_self (opportunity (r - s)) hn).trans
    (le_trans ?_ (opportunity_le hu (hd.sub hy))))
  refine integral_mono_ae (opportunity_integrable (hr.sub hs))
    (opportunity_integrable integrable_condExp) ?_
  filter_upwards [condExp_sub hd hy (F),condExp_smul (μ := unifiedMeasure) (e : ℝ) (y) (F),
    read_eq dep la c hk mode n b] with p hsub hmul he
  apply max_le_max le_rfl
  rw [hsub,Pi.sub_apply,Pi.sub_apply,hmul]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ((le_max_right ..).trans_eq he.symm)
    e.coe_nonneg)

/-- Replace the two-command component of the actual between-handover
comparison. All decisions outside the menu, receiver settlement and
positive continuation error remain. -/
theorem between_le_receipts (L : ℝ≥0) (N : ℕ) :
    let D := fun i => receiverDebit dep la c L N i (live dep la c hk)
    betweenLoss dep la c L N hk b ≤
      parts dep la c hk b L N (Refill.posteriorTail dep la c hk (Q) b L N e) +
        replayCharge dep la c hk mode n b e + (D (b+1) - D b) := by
  exact (betweenLoss_le_receiver dep la c L N hk b).trans (add_le_add
    ((Refill.parts_bounds dep la c hk (Q) b L N e).2.trans
      (add_le_add le_rfl (price_le_replay dep la c hk mode n b e))) le_rfl)

/-- Sender-only upper price, including incomplete rounds. Equal
bins cancel even when their future requests are all unavailable. -/
def senderCharge : ℝ≥0∞ :=
  ENNReal.ofReal ((e : ℝ) * opportunity (endpoint dep la c hk mode b true))

theorem replay_le_sender :
    replayCharge dep la c hk mode n b e ≤ senderCharge dep la c hk mode b e := by
  have hy := (signal_mem dep la c hk mode b n).integrable (by norm_num)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (integral_mono (opportunity_integrable hy)
      (opportunity_integrable (endpoint_integrable dep la c hk mode b true)) fun p =>
        max_le_max le_rfl (signal_range dep la c hk mode b n p).1.2) e.coe_nonneg)

/-- Only the sender charge replaces the receipt term. The optimal
continuations and the receiver settlement are unchanged. -/
theorem between_le_sender (L : ℝ≥0) (N : ℕ) :
    let D := fun i => receiverDebit dep la c L N i (live dep la c hk)
    betweenLoss dep la c L N hk b ≤
      parts dep la c hk b L N (Refill.posteriorTail dep la c hk (Q) b L N e) +
        senderCharge dep la c hk mode b e + (D (b+1) - D b) := by
  exact (between_le_receipts dep la c hk mode n b e L N).trans
    (add_le_add (add_le_add le_rfl (replay_le_sender dep la c hk mode n b e)) le_rfl)

end SelectionCost

section LaterValues
variable (b : ℕ) (e : ℝ≥0)
local notation "F" => memory dep la c hk b
local notation "Y" => signal dep la c hk Pricing.ceiling b n
local notation "C" => estimate dep la c hk Pricing.ceiling n

/-- Leave the observed round, transition charges and available moves
unchanged. A later revision is allowed to depend on the whole draw. -/
def possible (p : UnifiedSpace H R) : Set ℝ :=
  if active dep la c hk b p then
    let u := retained dep la c (kn := kn) (view dep la c hk b p)
    revisions (Review.reviewAt dep la c hk b p) (M)
      (receiptGain (cfg) (tp) u.1 u.2 (closed dep la c hk b p) n)
  else {0}

private theorem possible_greatest (p : UnifiedSpace H R) :
    IsGreatest (possible dep la c hk n b p) ((Y) p) := by
  unfold possible signal
  split
  · exact ceiling_greatest _ _ _ (limit_nonneg dep c) (Review.hold_nonneg (tp))
  exact isGreatest_singleton

/-- Only the posterior expectation given the original sender memory
may be used to assign credit. This class includes both the immediate
and frozen forecasts repriced on actual receipts and eligible requests. -/
def fromReceipts (q : Refill.Estimate dep la c hk) : Prop :=
  ∃ f : UnifiedSpace H R → ℝ, Integrable f unifiedMeasure ∧
    (∀ᵐ p ∂unifiedMeasure, f p ∈ possible dep la c hk n b p) ∧
    q.read b =ᵐ[unifiedMeasure] fun p => max 0 (unifiedMeasure[f | (F)] p)

theorem estimate_fromReceipts : fromReceipts dep la c hk n b (Q) := by
  refine ⟨signal dep la c hk mode b n,(signal_mem dep la c hk mode b n).integrable (by norm_num),
    Eventually.of_forall fun p => ?_,read_eq dep la c hk mode n b⟩
  unfold signal possible
  split
  · exact mode.mem _ _ _ (limit_nonneg dep c) (Review.hold_nonneg (tp))
  exact Set.mem_singleton _

private theorem ceiling_nonneg (p : UnifiedSpace H R) : 0 ≤ (Y) p := by
  unfold signal
  split
  · exact le_max_left ..
  exact le_rfl

/-- No Jensen loss in this particular charge. The positive credit cap
already includes the option of assigning zero. -/
theorem ceiling_price :
    Refill.predicted dep la c hk (C) b e = replayCharge dep la c hk .ceiling n b e := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hn : 0 ≤ᵐ[unifiedMeasure] response dep la c hk .ceiling b n :=
    condExp_nonneg (Eventually.of_forall (ceiling_nonneg dep la c hk n b))
  rw [price_eq,replayCharge]
  unfold opportunity
  have he : (fun p => max 0 (response dep la c hk .ceiling b n p)) =ᵐ[unifiedMeasure]
      response dep la c hk .ceiling b n := hn.mono fun _ h => max_eq_right h
  rw [integral_congr_ae he,response,integral_condExp hu]
  simp_rw [max_eq_right (ceiling_nonneg dep la c hk n b _)]

private theorem largest_read {q : Refill.Estimate dep la c hk}
    (hq : fromReceipts dep la c hk n b q) : q.read b ≤ᵐ[unifiedMeasure] (C).read b := by
  obtain ⟨f,hf,hp,he⟩ := hq
  have h : f ≤ᵐ[unifiedMeasure] (Y) :=
    hp.mono fun p h => (possible_greatest dep la c hk n b p).2 h
  have hc := condExp_mono (m := F) hf
    ((signal_mem dep la c hk .ceiling b n).integrable (by norm_num)) h
  filter_upwards [he,hc,read_eq dep la c hk .ceiling n b] with p h₁ h₂ h₃
  rw [h₁,h₃]
  exact max_le_max le_rfl h₂

variable (L : ℝ≥0) (N : ℕ)

private theorem shortfall_le {q : Refill.Estimate dep la c hk}
    (hq : fromReceipts dep la c hk n b q) (π τ : Policy dep la c kn) :
    Refill.shortfall dep la c hk (C) b L N e π τ ≤
      Refill.shortfall dep la c hk q b L N e π τ := by
  let r := unifiedMeasure[difference dep la c L N π τ | (F)]
  have hi : Integrable r unifiedMeasure := integrable_condExp
  refine ENNReal.ofReal_le_ofReal (sub_le_sub ?_ le_rfl)
  refine integral_mono_ae (opportunity_integrable (hi.sub (Refill.scaled_integrable
    dep la c hk (C) b e))) (opportunity_integrable (hi.sub (Refill.scaled_integrable
    dep la c hk q b e))) ?_
  filter_upwards [largest_read dep la c hk n b hq] with p hp
  exact max_le_max le_rfl (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hp e.coe_nonneg))

/-- Smallest unexplained part of the actual timer menu, over all
posterior credits obtainable by revising later values. The charge for
this credit is still due. The other choices and receiver settlement
in betweenLoss remain unchanged. -/
theorem least_posteriorTail :
    IsLeast ((fun q => Refill.posteriorTail dep la c hk q b L N e) ''
      {q | fromReceipts dep la c hk n b q})
      (Refill.posteriorTail dep la c hk (C) b L N e) := by
  refine ⟨⟨(C),estimate_fromReceipts dep la c hk .ceiling n b,rfl⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact iSup_mono fun τ => iSup_mono fun _ => iInf_mono fun π => iInf_mono fun _ =>
    shortfall_le dep la c hk n b e L N hq π τ

end LaterValues

section Deferral
variable (L : ℝ≥0) (N : ℕ) (e : ℝ≥0) (b k : ℕ)
local notation "V" => fullValue dep la c (kn := kn) L N
local notation "offers" => menu dep la c hk
local notation "ctrl" => live dep la c hk
local notation "diff" => difference dep la c L N

/-- Keeping the earlier command leaves every later menu policy
available. The entire policy must share the earlier prefix on all
worlds, even when the two timers occur at different physical times. -/
theorem later_fixed (h : b < k) {π : Policy dep la c kn} (hπ : (offers) k π) :
    fixed dep la c hk b π := by
  have hp := hπ.1.1.1
  exact before_fixed dep la c hk b
    ⟨fun p j hj => hp.1 p j (hj.trans ((handover_strict dep la c hk p).monotone h)),
      fun i hi => hp.2 i (hi.trans_le h)⟩

/-- Subtract the gain still available from waiting on the *same*
draw. The first term retains both signs until after averaging.
The second term prices only the excess over the receipt allocation. -/
def deferredPair (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  let d := (diff) (ctrl) τ - (diff) (ctrl) π
  min (ENNReal.ofReal (∫ p, d p ∂unifiedMeasure))
    (ENNReal.ofReal (opportunity (d - (e : ℝ) • signal dep la c hk mode b n)))

theorem deferredPair_mem (π τ : Policy dep la c kn) :
    deferredPair dep la c hk mode n L N e b π τ ∈ Set.Icc
      (Refill.shortfall dep la c hk (Q) b L N e π τ)
      (price dep la c L N π.val - price dep la c L N τ.val) := by
  have he : (diff) (ctrl) τ - (diff) (ctrl) π = (diff) π τ := by
    funext p
    simp only [Pi.sub_apply,difference,sub_sub_sub_cancel_left]
  have hl := (Refill.shortfall_bounds dep la c hk (Q) b L N e π τ).1
  rw [price_sub] at hl
  unfold deferredPair
  rw [he,price_sub]
  exact ⟨le_min hl (shortfall_le_paired dep la c hk mode n b e L N π τ),min_le_left ..⟩

/-- Optimize the two policies only after integrating. Waiting may
also choose the live continuation with no intervention. -/
def deferred : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : (offers) b τ, ⨅ π, ⨅ _ : (offers) k π,
    deferredPair dep la c hk mode n L N e b π τ

theorem deferred_mem (h : b < k) :
    deferred dep la c hk mode n L N e b k ∈ Set.Icc
      (Refill.posteriorTail dep la c hk (Q) b L N e)
      ((V) ((offers) k) - (V) ((offers) b)) := by
  constructor
  · refine iSup_mono fun τ => iSup_mono fun _ => le_iInf fun π => le_iInf fun hπ => ?_
    exact iInf_le_of_le π (iInf_le_of_le (later_fixed dep la c hk b k h hπ)
      (deferredPair_mem dep la c hk mode n L N e b π τ).1)
  unfold fullValue
  simp only [ENNReal.sub_iInf]
  refine iSup_mono fun τ => iSup_mono fun _ => ?_
  have ht : price dep la c L N τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  simp_rw [← iInf_sub_finite _ ht]
  exact iInf_mono fun π => iInf_mono fun _ =>
    (deferredPair_mem dep la c hk mode n L N e b π τ).2

/-- Allowing a later action costs at most the same comparison
against an unchanged controller on all draws. -/
theorem deferred_le_live :
    deferred dep la c hk mode n L N e b k ≤
      ⨆ τ, ⨆ _ : (offers) b τ, deferredPair dep la c hk mode n L N e b (ctrl) τ := by
  have h := fixed_menu dep la c hk k
    (before_fixed dep la c hk k (live_before dep la c hk (k+1)))
  exact iSup_mono fun _ => iSup_mono fun _ => iInf_le_of_le (ctrl) (iInf_le_of_le h le_rfl)

/-- A sequence of deferrals pays only once for an advantage that
survives several decisions. This works for every horizon and every
strictly increasing sequence of handover indices. -/
theorem deferred_sum (j : ℕ → ℕ) (hj : StrictMono j) (B : ℕ) :
    (V) ((offers) (j 0)) +
      ∑ i ∈ range B, deferred dep la c hk mode n L N e (j i) (j (i+1)) ≤
        (V) ((offers) (j B)) := by
  induction B with
  | zero => rw [sum_range_zero,add_zero]
  | succ B ih =>
    have h := hj (Nat.lt_succ_self B)
    have ho : (V) ((offers) (j B)) ≤ (V) ((offers) (j (B+1))) :=
      le_iInf fun π => le_iInf fun hp => iInf_le_of_le π
        (iInf_le_of_le (fixed_menu dep la c hk _ (later_fixed dep la c hk _ _ h hp)) le_rfl)
    rw [sum_range_succ,← add_assoc]
    exact (add_le_add ih (deferred_mem dep la c hk mode n L N e _ _ h).2).trans_eq
      (add_tsub_cancel_of_le ho)

/-- Replace the timer component by whole-policy replays against
later moves. All other decisions still enter betweenLoss. -/
theorem between_le_deferred (h : b < k) :
    let D := fun i => receiverDebit dep la c L N i (ctrl)
    betweenLoss dep la c L N hk b ≤
      parts dep la c hk b L N (deferred dep la c hk mode n L N e b k) +
        replayCharge dep la c hk mode n b e + (D (b+1) - D b) := by
  refine (between_le_receipts dep la c hk mode n b e L N).trans ?_
  have ht := (deferred_mem dep la c hk mode n L N e b k h).1
  exact add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (tsub_le_tsub (add_le_add ht le_rfl) le_rfl)) le_rfl) le_rfl) le_rfl

end Deferral

/-- Total charge at the same exposure used by the continuation
comparison. Prefixes with no commitment contribute zero. -/
def budget (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ∑ b ∈ range B, replayCharge dep la c hk mode n b (exposure dep kn B α)

/-- All terms in this integral are available at their respective
commitments. No delivery estimate after the last commitment is needed. -/
def senderBudget (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ p, ∑ j ∈ range B, (exposure dep kn B α : ℝ) *
    max 0 (endpoint dep la c hk mode j true p) ∂unifiedMeasure)

private theorem integrate_exposure (B : ℕ) (α : ℝ≥0)
    {f : ℕ → UnifiedSpace H R → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hi : ∀ j, Integrable (f j) unifiedMeasure) (hp : ∀ j p, 0 ≤ f j p)
    (hb : ∀ j p, f j p ≤ if active dep la c hk j p then m else 0) :
    let e := (exposure dep kn B α : ℝ)
    let cost := ENNReal.ofReal (∫ p, ∑ j ∈ range B, e * f j p ∂unifiedMeasure)
    cost = (∑ j ∈ range B, ENNReal.ofReal (e * ∫ p, f j p ∂unifiedMeasure)) ∧
      cost ≤ ENNReal.ofReal ((α : ℝ) * m) := by
  intro e cost
  have hf (j : ℕ) : Integrable (fun p => e * f j p) unifiedMeasure := (hi j).const_mul _
  have hn (j : ℕ) (p : UnifiedSpace H R) : 0 ≤ e * f j p :=
    mul_nonneg (exposure dep kn B α).coe_nonneg (hp j p)
  constructor
  · unfold cost
    rw [integral_finsetSum _ (fun j _ => hf j),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg (hn j))]
    simp_rw [integral_const_mul]
  have h := integral_mono (integrable_finsetSum (range B) fun j _ => hf j)
    (integrable_const ((α : ℝ) * m)) (fun p =>
      exposure_sum dep la c hk p B α (err := fun j => f j p) hm (fun j => hb j p))
  rw [integral_const,probReal_univ,one_smul] at h
  exact ENNReal.ofReal_le_ofReal h

private theorem sender_budget_bounds (B : ℕ) (α : ℝ≥0) :
    senderBudget dep la c hk mode B α =
      (∑ j ∈ range B, senderCharge dep la c hk mode j (exposure dep kn B α)) ∧
    senderBudget dep la c hk mode B α ≤ ENNReal.ofReal ((α : ℝ) * (M)) :=
  integrate_exposure dep la c hk B α
    (f := fun j p => max 0 (endpoint dep la c hk mode j true p)) (limit_nonneg dep c)
    (fun j => opportunity_integrable (endpoint_integrable dep la c hk mode j true))
    (fun _ _ => le_max_left ..) (fun j p => (max_le (abs_nonneg _) (le_abs_self _)).trans
      (endpoint_bound dep la c hk mode j true p))

theorem budget_le_sender (B : ℕ) (α : ℝ≥0) :
    budget dep la c hk mode n B α ≤ senderBudget dep la c hk mode B α := by
  rw [(sender_budget_bounds dep la c hk mode B α).1]
  exact sum_le_sum fun j _ => replay_le_sender dep la c hk mode n j _

theorem senderBudget_le (B : ℕ) (α : ℝ≥0) :
    senderBudget dep la c hk mode B α ≤ ENNReal.ofReal ((α : ℝ) * (M)) :=
  (sender_budget_bounds dep la c hk mode B α).2

/-- The extra budget for choosing with hindsight instead of the Bayes
estimate cannot grow with the number of handovers. -/
theorem budget_le_projected (B : ℕ) (α : ℝ≥0) :
    budget dep la c hk mode n B α ≤
      (∑ j ∈ range B, Refill.predicted dep la c hk (Q) j (exposure dep kn B α)) +
        ENNReal.ofReal ((α : ℝ) * ((M)/4)) := by
  have hs := integrate_exposure dep la c hk B α (f := hindsight dep la c hk mode)
    (div_nonneg (limit_nonneg dep c) (by norm_num : (0:ℝ) ≤ 4))
    (hindsight_integrable dep la c hk mode)
    (fun j p => (hindsight_bounds dep la c hk mode j p).1.1)
    (fun j p => (hindsight_bounds dep la c hk mode j p).2)
  obtain ⟨he,hb⟩ := hs
  rw [he] at hb
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [price_eq]
  have h := mul_le_mul_of_nonneg_left (hindsight_le dep la c hk mode j n)
    (exposure dep kn B α).coe_nonneg
  rw [mul_add] at h
  exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le

theorem budget_le (B : ℕ) (α : ℝ≥0) :
    budget dep la c hk mode n B α ≤ ENNReal.ofReal ((α : ℝ) * (M)) :=
  (budget_le_sender dep la c hk mode n B α).trans (senderBudget_le dep la c hk mode B α)

/-- Every horizon uses its own receiver and continuation settlement.
The receipt budget is uniformly bounded before taking either limit. -/
theorem excess_le_receipts {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun N => Refill.remaining dep la c hk (Q) l N α +
        budget dep la c hk mode n (handoversThrough (cfg) N) α) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  refine (excess_le_receiver_decisions dep la c hk hτ).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun l => add_le_add ?_ le_rfl)
  refine limsup_le_limsup (Eventually.of_forall fun N => ?_)
  exact (Refill.residual_bounds dep la c hk (Q) l N α).2.trans
    (add_le_add le_rfl (sum_le_sum fun b _ => price_le_replay dep la c hk mode n b _))

/-- A full-prior bound using only sender information in the timer
payment. The continuation shortfall still requires the full world. -/
theorem excess_le_sender {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun N => Refill.remaining dep la c hk (Q) l N α +
        senderBudget dep la c hk mode (handoversThrough (cfg) N) α) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  refine (excess_le_receipts dep la c hk mode n hτ α).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun l => add_le_add ?_ le_rfl)
  refine limsup_le_limsup (Eventually.of_forall fun N => ?_)
  exact add_le_add le_rfl (budget_le_sender dep la c hk mode n _ α)

end Unisono.Solutions.Tight.Bellman.Timer.Receipts
