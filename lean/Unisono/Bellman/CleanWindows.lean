-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.RunEstimate

/-!
# The service value of uninterrupted windows

An interruption priced at h whole misses plus a remainder needs two
tests of consecutive availability. At most one test per disjoint stretch
of h+2 slots can see the remainder. Use this fact on the actual receiver
and again on the two deadlines compared at a sender timer.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.CleanWindows

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false

section Runs
variable {m d : ℝ}

theorem span_spec (hm : 0 ≤ m) (hd : 0 ≤ d) :
    let s := serviceSpan m d
    s.2 ∈ Set.Icc (0 : ℝ) m ∧ (m = 0 ∨ d = s.1 * m + s.2) := by
  change (let s := if decide (0 < m) then
      (⌊d / m⌋₊,min m (max 0 (d - (⌊d / m⌋₊ : ℝ) * m))) else (0,0)
    s.2 ∈ Set.Icc (0 : ℝ) m ∧ (m = 0 ∨ d = s.1 * m + s.2))
  rcases hm.eq_or_lt with rfl | hp
  · simp
  have lo := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hd hm))
  have hi := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (d/m))
  have ub : d - (⌊d/m⌋₊ : ℝ)*m ≤ m := by linarith only [hi]
  rw [ite_eq_left (decide_eq_true hp),max_eq_right (sub_nonneg.mpr lo),min_eq_right ub]
  exact ⟨⟨sub_nonneg.mpr lo,ub⟩,.inr (by dsimp only; ring)⟩

/-- None also represents the far end of the horizon. A pending run
without a closure incurs no interruption in the binary comparison. -/
private def due (m d : ℝ) (x : Option ℕ) : ℝ :=
  x.elim 0 fun j => max 0 (d - j*m)

private def advance (h : ℕ) (b : Bool) (x : Option ℕ) : Option ℕ :=
  if b then some 0 else x.bind fun j => if j ≤ h then some (j+1) else none

/-- One step of the reverse scan, including the value of arriving in play. -/
private theorem advance_eq (hm : 0 ≤ m) (hd : 0 ≤ d) (b : Bool) (x : Option ℕ) :
    let s := serviceSpan m d
    let y := advance s.1 b x
    (gapStep m d b (due m d x)).1 = m - cleanCredit m s y ∧
    (m ≠ 0 → (gapStep m d b (due m d x)).2 = due m d y) := by
  obtain ⟨⟨hr,hrm⟩,he⟩ := span_spec hm hd
  generalize serviceSpan m d = s at *
  rcases s with ⟨h,r⟩
  have he' : m = 0 ∨ d = h * m + r := he
  change 0 ≤ r at hr
  change r ≤ m at hrm
  cases b
  case true =>
    change m = m - (0 + 0) ∧ (m ≠ 0 → d = max 0 (d - ↑(0 : ℕ)*m))
    simp only [Nat.cast_zero,zero_mul,sub_zero,add_zero,max_eq_right hd,implies_true,and_self]
  cases x with
  | none =>
    change min m 0 = m - (m-r+r) ∧ (m ≠ 0 → max 0 (0-m) = 0)
    rw [min_eq_right hm,sub_add_cancel,sub_self,max_eq_left (sub_nonpos.mpr hm)]
    exact ⟨rfl,fun _ => rfl⟩
  | some j =>
    change min m (max 0 (d-j*m)) = m - cleanCredit m (h,r)
      (if j ≤ h then some (j+1) else none) ∧
      (m ≠ 0 → max 0 (max 0 (d-j*m) - m) =
        due m d (if j ≤ h then some (j+1) else none))
    have hh : 0 ≤ d - j*m ∨ h < j := by
      rcases lt_or_ge h j with H|H
      · exact .inr H
      left
      rcases he' with he'|he'
      · simpa only [he',mul_zero,sub_zero] using hd
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr H) hm).trans
        (he'.symm ▸ le_add_of_nonneg_right hr))
    rcases lt_trichotomy j h with hj|rfl|hj
    · have hpos : m ≤ d-j*m := by
        rcases he' with he'|he'
        · simpa only [he',mul_zero,sub_zero] using hd
        have hu := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
          (show j+1 ≤ h from hj)) hm
        rw [Nat.cast_add,Nat.cast_one] at hu
        linarith only [he',hr,hu]
      rw [ite_eq_left hj.le,max_eq_right (hm.trans hpos), min_eq_left hpos]
      simp only [cleanCredit,clearThrough,Option.all, decide_eq_true_eq,
        show ¬h < j+1 by omega,show ¬h+1 < j+1 by omega,↓reduceIte]
      change m = m - (0 + 0) ∧ (m ≠ 0 →
        max 0 (d-j*m-m) = max 0 (d-↑(j+1)*m))
      simp only [Nat.cast_add,Nat.cast_one,add_zero,sub_zero,add_mul,one_mul,← sub_sub]
      exact ⟨trivial,fun _ => trivial⟩
    · rw [ite_eq_left le_rfl,max_eq_right (hh.resolve_right (lt_irrefl _))]
      simp only [cleanCredit,clearThrough,Option.all,decide_eq_true_eq,Nat.lt_succ_self,
        lt_self_iff_false,↓reduceIte]
      change min m (d-j*m) = m - (m-r+0) ∧ (m ≠ 0 →
        max 0 (d-j*m-m) = max 0 (d-↑(j+1)*m))
      refine ⟨?_,fun _ => congrArg (max 0) (by push_cast; ring)⟩
      rcases he' with he'|he'
      · rw [he',le_antisymm (hrm.trans_eq he') hr,mul_zero,sub_zero,min_eq_left hd]; ring
      rw [he',add_sub_cancel_left,min_eq_right hrm]; ring
    · rw [ite_eq_right hj.not_ge]
      change min m (max 0 (d-j*m)) = m - (m-r+r) ∧
        (m ≠ 0 → max 0 (max 0 (d-j*m) - m) = 0)
      rw [sub_add_cancel,sub_self]
      rcases he' with he'|he'
      · exact ⟨he' ▸ min_eq_left (le_max_left ..),fun h => False.elim (h he')⟩
      have hu := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
        (show h+1 ≤ j from hj)) hm
      rw [Nat.cast_add,Nat.cast_one] at hu
      rw [max_eq_left (by linarith only [hu,he',hrm] : d-j*m ≤ 0),min_eq_right hm,
        max_eq_left (sub_nonpos.mpr hm)]
      exact ⟨rfl,fun _ => rfl⟩

private abbrev Counts := Option ℕ × ℝ × ℝ

private def countStep (m : ℝ) (s : ℕ × ℝ) (b : Bool) (x : Counts) : Counts :=
  let y := advance s.1 b x.1
  let u := m - cleanCredit m s y
  let v := if clearThrough (singleSpan m s) y then 0 else m
  (y,u+x.2.1,v+x.2.2)

private def tally (m : ℝ) (s : ℕ × ℝ) (a : ℕ → Bool) (k n : ℕ) : Counts :=
  (List.range' k n).foldr (fun i => countStep m s (a i)) (none,0,0)

private theorem tally_succ (m : ℝ) (s : ℕ × ℝ) (a : ℕ → Bool) (k n : ℕ) :
    tally m s a k (n+1) = countStep m s (a k) (tally m s a (k+1) n) := by
  rw [tally,List.range'_succ,List.foldr_cons]
  rfl

private theorem tally_eq (m d : ℝ) (a : ℕ → Bool) (n : ℕ) :
    windowBills m d a n = (tally m (serviceSpan m d) a 0 n).2 := by
  rw [windowBills,List.range_eq_range']
  rfl

private theorem scan_eq (hm : 0 ≤ m) (hd : 0 ≤ d) (a : ℕ → Bool) (k n : ℕ) :
    let x := tally m (serviceSpan m d) a k n
    let y := Gap.scan m d a k n
    x.2.1 = y.1 ∧ (m ≠ 0 → y.2 = due m d x.1) := by
  induction n generalizing k with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    let x := tally m (serviceSpan m d) a (k+1) n
    obtain ⟨hc,hv⟩ := ih (k+1)
    have hp := advance_eq hm hd (a k) x.1
    rw [tally_succ,Gap.scan]
    dsimp only [countStep] at *
    rw [hc]
    by_cases hm' : m = 0
    · have hn : 0 ≤ (Gap.scan m d a (k+1) n).2 := by
        have t := (Gap.premium_mem a (k+1+n) hm hd (k+1)).1
        rwa [Gap.premium,Nat.add_sub_cancel_left] at t
      have hu : 0 ≤ due m d x.1 := by
        unfold due
        cases x.1
        · exact le_rfl
        exact le_max_left ..
      refine ⟨?_, fun h => False.elim (h hm')⟩
      congr 1
      refine hp.1.symm.trans ?_
      cases a k
      · change min m _ = min m _
        rw [min_eq_left (hm'.symm ▸ hu : m ≤ due m d x.1),min_eq_left (by linarith only [hn,hm'])]
      rfl
    rw [hv hm']
    exact ⟨congrArg (· + _) hp.1.symm, hp.2⟩

/-- The two tests recover the exact Bellman optimum. No lower bound on
a run's length or on either price is needed. -/
theorem bills_exact (hm : 0 ≤ m) (hd : 0 ≤ d) (a : ℕ → Bool) (n : ℕ) :
    (windowBills m d a n).1 = Gap.optimum m d a n := by
  rw [tally_eq]
  exact (scan_eq hm hd a 0 n).1

/-- At distance h+1 the short and long tests disagree. Rounding the
remainder in one direction gives the same signed error on every hit. -/
private def offset (m r : ℝ) : ℝ := if m-r < r then m-r else -r

private def hit (h : ℕ) (x : Option ℕ) : ℕ := if x = some (h+1) then 1 else 0

private theorem rounding (m r : ℝ) (h : ℕ) (x : Option ℕ) :
    (if clearThrough (singleSpan m (h,r)) x then (0 : ℝ) else m) -
      (m - cleanCredit m (h,r) x) = offset m r * hit h x := by
  have hs : singleSpan m (h,r) = if m-r < r then h+1 else h := by
    change (if decide (m-r < r) then h+1 else h) = _
    simp only [decide_eq_true_eq]
  rw [hs]
  cases x with
  | none =>
    simp only [cleanCredit,clearThrough,Option.all,↓reduceIte,hit,reduceCtorEq,
      Nat.cast_zero,mul_zero]
    change (0 : ℝ) - (m - (m-r+r)) = 0
    ring
  | some n =>
    have he : cleanCredit m (h,r) (some n) =
        (if h < n then m-r else 0) + (if h+1 < n then r else 0) := by
      simp only [cleanCredit,clearThrough,Option.all,decide_eq_true_eq]
      rfl
    rw [he]
    simp only [clearThrough,Option.all,decide_eq_true_eq,hit,Option.some.injEq,offset]
    rcases lt_trichotomy n (h+1) with hn|rfl|hn
    · simp only [show ¬h < n by omega,show ¬h+1 < n by omega,hn.ne,
        ↓reduceIte,Nat.cast_zero,mul_zero]
      split <;> simp only [show ¬h+1 < n by omega,show ¬h < n by omega,↓reduceIte] <;> ring
    · simp only [Nat.lt_succ_self,lt_self_iff_false,↓reduceIte,Nat.cast_one,mul_one]
      split <;> simp only [Nat.lt_succ_self,lt_self_iff_false,↓reduceIte] <;> ring
    · simp only [show h < n by omega,hn,hn.ne',↓reduceIte,Nat.cast_zero,mul_zero]
      split <;> first | ring1 | (rw [ite_eq_left (show h < n by omega)]; ring)

/-- Number of slots saved up towards the next possible discrepancy.
A hit spends h+2 slots, including the closure at its far end. -/
private def reserve (h : ℕ) (x : Option ℕ) : ℕ :=
  x.elim 0 fun j => if j ≤ h then j+1 else 0

private theorem packing (h : ℕ) (b : Bool) (x : Option ℕ) :
    let y := advance h b x
    (h+2) * hit h y + reserve h y ≤ reserve h x + 1 := by
  cases b
  · cases x with
    | none => exact Nat.zero_le _
    | some n =>
      simp only [advance,Bool.false_eq_true,↓reduceIte,Option.bind]
      by_cases hn : n ≤ h
      · simp only [hn,↓reduceIte,hit,reserve,Option.elim,Option.some.injEq]
        split_ifs <;> simp only [mul_zero,mul_one] <;> omega
      simp [hn,hit,reserve]
  · simp [advance,hit,reserve]

private theorem packed (m r : ℝ) (h : ℕ) (a : ℕ → Bool) (k n : ℕ) :
    let x := tally m (h,r) a k n
    ∃ q : ℕ, (h+2)*q + reserve h x.1 ≤ n ∧ x.2.2 - x.2.1 = offset m r * q := by
  induction n generalizing k with
  | zero => exact ⟨0,by simp [tally,reserve],by simp [tally]⟩
  | succ n ih =>
    let x := tally m (h,r) a (k+1) n
    let y := advance h (a k) x.1
    obtain ⟨q,hu,he⟩ := ih (k+1)
    rw [tally_succ]
    refine ⟨q + hit h y,?_,?_⟩
    · change (h+2)*(q+hit h y) + reserve h y ≤ n+1
      have hp : (h+2)*hit h y + reserve h y ≤ reserve h x.1+1 := packing h (a k) x.1
      change (h+2)*q + reserve h x.1 ≤ n at hu
      rw [mul_add]
      omega
    · change _ + x.2.2 - (_ + x.2.1) = _
      rw [add_sub_add_comm,he,rounding,Nat.cast_add,mul_add,add_comm]

private theorem offset_abs {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) m) :
    |offset m r| = min r (m-r) := by
  unfold offset
  split
  · exact (abs_of_nonneg (sub_nonneg.mpr hr.2)).trans
      (min_eq_right (le_of_lt (by assumption))).symm
  rw [abs_neg,abs_of_nonneg hr.1,min_eq_left (le_of_not_gt (by assumption))]

theorem error_nonneg (hm : 0 ≤ m) (hd : 0 ≤ d) :
    0 ≤ windowError m (serviceSpan m d) := by
  obtain ⟨hr,_⟩ := span_spec hm hd
  exact div_nonneg (le_min hr.1 (sub_nonneg.mpr hr.2)) (Nat.cast_nonneg _)

private theorem bill_count (hm : 0 ≤ m) (hd : 0 ≤ d) (a : ℕ → Bool) (n : ℕ) :
    let s := serviceSpan m d
    ∃ q : ℕ, (s.1+2)*q ≤ n ∧
      (windowBills m d a n).2 - Gap.optimum m d a n = offset m s.2 * q := by
  intro s
  obtain ⟨q,hu,he⟩ := packed m s.2 s.1 a 0 n
  rw [← bills_exact hm hd,tally_eq]
  exact ⟨q,(Nat.le_add_right ..).trans hu,he⟩

/-- One binary test per slot. The sign of the rounding error is fixed
by the prices, so the same allowance covers a difference of two bills
without a factor of two. The masks need not be independent or nested. -/
theorem difference_bound (hm : 0 ≤ m) (hd : 0 ≤ d) (a b : ℕ → Bool) (n : ℕ) :
    |((windowBills m d a n).2 - (windowBills m d b n).2) -
      (Gap.optimum m d a n - Gap.optimum m d b n)| ≤ windowError m (serviceSpan m d) * n := by
  let s := serviceSpan m d
  obtain ⟨i,hi,he⟩ := bill_count hm hd a n
  obtain ⟨j,hj,hf⟩ := bill_count hm hd b n
  have ht : 0 < ((s.1+2 : ℕ) : ℝ) := by positivity
  have hu (k : ℕ) (h : (s.1+2)*k ≤ n) : (k : ℝ) ≤ n / ((s.1+2 : ℕ) : ℝ) := by
    rw [le_div_iff₀ ht,mul_comm,← Nat.cast_mul]
    exact Nat.cast_le.mpr h
  have hc := abs_sub_le_iff.mpr (And.intro
    ((sub_le_self _ (Nat.cast_nonneg j)).trans (hu i hi))
    ((sub_le_self _ (Nat.cast_nonneg i)).trans (hu j hj)))
  rw [sub_sub_sub_comm,he,hf,← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans_eq ?_
  rw [offset_abs (span_spec hm hd).1]
  change _ * (_ / _) = min s.2 (m-s.2) / ((s.1+2 : ℕ) : ℝ) * n
  ring

theorem bills_bound (hm : 0 ≤ m) (hd : 0 ≤ d) (a : ℕ → Bool) (n : ℕ) :
    |(windowBills m d a n).2 - Gap.optimum m d a n| ≤ windowError m (serviceSpan m d) * n := by
  let s := serviceSpan m d
  obtain ⟨q,hq,he⟩ := bill_count hm hd a n
  rw [he,abs_mul,offset_abs (span_spec hm hd).1,abs_of_nonneg (Nat.cast_nonneg _)]
  have ht : 0 < ((s.1+2 : ℕ) : ℝ) := by positivity
  have hr := (span_spec hm hd).1
  change min s.2 (m-s.2)*q ≤ min s.2 (m-s.2) / ((s.1+2 : ℕ) : ℝ) * n
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mpr
    (by rw [mul_comm,← Nat.cast_mul];exact Nat.cast_le.mpr hq))
    (le_min hr.1 (sub_nonneg.mpr hr.2))

/-- True when all slots from k through k+h are open. Testing stops
at the right boundary of the scored prefix of length n. -/
def clear (a : ℕ → Bool) (k n h : ℕ) : Bool :=
  (List.range' k (min n (h+1))).all fun j => !a j

private theorem advance_test (h j : ℕ) (hj : j ≤ h) (b : Bool) (x : Option ℕ) :
    clearThrough (j+1) (advance h b x) = (!b && clearThrough j x) := by
  cases b
  · cases x with
    | none => rfl
    | some t =>
      by_cases ht : t ≤ h
      · simp [advance,ht,clearThrough]
      simp [advance,ht,clearThrough,show j < t by omega]
  simp [advance,clearThrough]

private theorem clear_eq (m r : ℝ) (h : ℕ) (a : ℕ → Bool) (k n j : ℕ)
    (hj : j ≤ h+1) :
    clearThrough j (tally m (h,r) a k n).1 = clear a k n j := by
  induction n generalizing k j with
  | zero => simp [tally,clearThrough,clear]
  | succ n ih =>
    rw [tally_succ]
    change clearThrough j (advance h (a k) (tally m (h,r) a (k+1) n).1) = _
    rw [clear, Nat.succ_min_succ,List.range'_succ,List.all_cons]
    cases j with
    | zero =>
      generalize (tally m (h,r) a (k+1) n).1 = x
      cases x with
      | none => cases a k <;> simp [advance,clearThrough]
      | some t =>
        by_cases ht : t ≤ h <;> cases a k <;> simp [advance,ht,clearThrough]
    | succ j =>
      rw [advance_test h j (by omega),ih (k+1) j (by omega)]
      rfl

/-- Number of starts of clean windows. Count overlapping windows at
their own output slots. An empty horizon contributes zero. -/
def clean (a : ℕ → Bool) (k n h : ℕ) : ℝ :=
  ∑ i ∈ range n, if clear a (k+i) (n-i) h then 1 else 0

private theorem clean_succ (a : ℕ → Bool) (k n h : ℕ) :
    clean a k (n+1) h = (if clear a k (n+1) h then 1 else 0) + clean a (k+1) n h := by
  rw [clean,sum_range_succ',add_comm,Nat.add_zero,Nat.sub_zero,clean]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show k+(i+1) = k+1+i by omega,Nat.add_sub_add_right]

private theorem count_formula (m r : ℝ) (h : ℕ) (a : ℕ → Bool) (k n : ℕ) :
    let x := tally m (h,r) a k n
    x.2.1 = m*n - ((m-r)*clean a k n h + r*clean a k n (h+1)) ∧
    x.2.2 = m*n - m*clean a k n (singleSpan m (h,r)) := by
  induction n generalizing k with
  | zero => simp only [tally,List.range'_zero,List.foldr_nil,clean,range_zero,sum_empty,
      Nat.cast_zero,mul_zero,add_zero,sub_zero,and_self]
  | succ n ih =>
    let j := singleSpan m (h,r)
    have hj : j ≤ h+1 := by
      unfold j singleSpan
      split <;> simp
    have step (i : ℕ) (hi : i ≤ h+1) :
        clearThrough i (advance h (a k) (tally m (h,r) a (k+1) n).1) = clear a k (n+1) i := by
      rw [← clear_eq m r h _ _ _ _ hi,tally_succ]; rfl
    obtain ⟨hc,hu⟩ := ih (k+1)
    rw [tally_succ]
    dsimp only [countStep,cleanCredit]
    rw [step h (Nat.le_succ h),step (h+1) le_rfl,step j hj,hc,hu]
    simp only [clean_succ,Nat.cast_add,Nat.cast_one]
    change m - ((if clear a k (n+1) h then m-r else 0) +
        (if clear a k (n+1) (h+1) then r else 0)) + _ = _ ∧
      (if clear a k (n+1) j then 0 else m) + _ = _
    constructor
    · split_ifs <;> ring
    · unfold j
      split <;> ring

/-- The expected binary service needs just two probabilities per slot.
The marginal probability of delivery on one slot is insufficient. -/
theorem optimum_eq (hm : 0 ≤ m) (hd : 0 ≤ d) (a : ℕ → Bool) (n : ℕ) :
    let s := serviceSpan m d
    Gap.optimum m d a n = m*n - ((m-s.2)*clean a 0 n s.1 + s.2*clean a 0 n (s.1+1)) := by
  intro s
  rw [← bills_exact hm hd,tally_eq]
  exact (count_formula m s.2 s.1 a 0 n).1

theorem single_eq (m d : ℝ) (a : ℕ → Bool) (n : ℕ) :
    (windowBills m d a n).2 = m*n - m*clean a 0 n (singleSpan m (serviceSpan m d)) := by
  rw [tally_eq]
  exact (count_formula m (serviceSpan m d).2 (serviceSpan m d).1 a 0 n).2

/-- At the only ambiguous distance the full-credit decision minimizes
absolute error over all binary charges. This also covers choosing
arbitrary lengths for a one-window test at that slot. -/
theorem nearest_charge (hm : 0 ≤ m) (hd : 0 ≤ d) (x : Option ℕ) (other : Bool) :
    let s := serviceSpan m d
    let v := m - cleanCredit m s x
    |(if clearThrough (singleSpan m s) x then 0 else m) - v| ≤
      |(if other then 0 else m) - v| := by
  intro s v
  have hr := (span_spec hm hd).1
  unfold v
  rw [rounding m s.2 s.1,abs_mul,offset_abs hr]
  by_cases h : x = some (s.1+1)
  · have hu : cleanCredit m s x = m-s.2 := by
      rw [h,cleanCredit]
      simp only [clearThrough,Option.all,decide_eq_true_eq,Nat.lt_succ_self,lt_self_iff_false,
        ↓reduceIte]
      exact add_zero _
    rw [hu,hit,ite_eq_left h,Nat.cast_one,abs_one,mul_one,sub_sub_cancel]
    cases other <;> simp only [Bool.false_eq_true,↓reduceIte]
    · rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
      exact min_le_right ..
    rw [zero_sub,abs_neg,abs_of_nonneg hr.1]
    exact min_le_left ..
  rw [hit,ite_eq_right h,Nat.cast_zero,abs_zero,mul_zero]
  exact abs_nonneg _

/-- Two sequences on a common scoring prefix. Count the windows
restored by relaxing one set of closures. An unchanged window cannot
earn a share of the interruption charge. -/
def restored (a b : ℕ → Bool) (n h : ℕ) := clean b 0 n h - clean a 0 n h

theorem restored_eq (a b : ℕ → Bool) (hab : ∀ i, b i → a i) (n h : ℕ) :
    restored a b n h = ∑ i ∈ range n,
      if clear b i (n-i) h && !clear a i (n-i) h then (1 : ℝ) else 0 := by
  rw [restored,clean,clean,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have ha : clear a i (n-i) h → clear b i (n-i) h := by
    simp only [clear,List.all_eq_true,Bool.not_eq_true']
    intro hx j hj
    exact Bool.eq_false_iff.mpr (fun he => Bool.eq_false_iff.mp (hx j hj) (hab j he))
  rw [Nat.zero_add]
  cases h₁ : clear a i (n-i) h <;> cases h₂ : clear b i (n-i) h <;>
    simp [h₁,h₂] at ha ⊢

theorem restored_price (hm : 0 ≤ m) (hd : 0 ≤ d) (a b : ℕ → Bool) (n : ℕ) :
    let s := serviceSpan m d
    Gap.optimum m d a n - Gap.optimum m d b n =
      (m-s.2)*restored a b n s.1 + s.2*restored a b n (s.1+1) := by
  rw [optimum_eq hm hd, optimum_eq hm hd]
  unfold restored
  ring

theorem restored_bound (hm : 0 ≤ m) (hd : 0 ≤ d) (a b : ℕ → Bool) (n : ℕ) :
    let s := serviceSpan m d
    |m*restored a b n (singleSpan m s) - (Gap.optimum m d a n - Gap.optimum m d b n)| ≤
      windowError m s * n := by
  have H := difference_bound hm hd a b n
  rw [single_eq,single_eq,sub_sub_sub_cancel_left,← mul_sub] at H
  exact H

/-- The reverse scan and the sender's online forward scan price the
same ordered sequence, including a possible unfinished final run. -/
theorem receipt_eq (hm : 0 ≤ m) (hd : 0 ≤ d) (a : ℕ → Bool) (n : ℕ) :
    (windowBills m d a n).1 = (receiptScan m d a n).1 :=
  (bills_exact hm hd a n).trans
    ((Gap.isLeast a n hm hd).unique (Timer.Receipts.scan_least a hm hd n))

theorem receipt_error (hm : 0 ≤ m) (hd : 0 ≤ d) (a : ℕ → Bool) (n : ℕ) :
    |((windowBills m d a n).2 - (receiptScan m d a n).1) / ((max 1 n : ℕ) : ℝ)| ≤
      windowError m (serviceSpan m d) := by
  rw [← receipt_eq hm hd,bills_exact hm hd,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (max 1 n) : (0 : ℝ) ≤ ↑(max 1 n))]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < max 1 n))).mpr
    ((bills_bound hm hd a n).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (le_max_right ..)) (error_nonneg hm hd)))

/-- End with one forced closure after h+1 open slots. For this pattern
a clean test of length j+1 fits at the first h+1-j positions. -/
private theorem last_closed (h j : ℕ) :
    clean (fun k => k == h+1) 0 (h+2) j = ((h+1-j : ℕ) : ℝ) := by
  let a := fun k => k == h+1
  have hc (i : ℕ) (hi : i ∈ range (h+2)) :
      clear a (0+i) (h+2-i) j ↔ i < h+1-j := by
    simp only [mem_range] at hi
    simp only [clear,List.all_eq_true,List.mem_range'_1,a,Bool.not_eq_true',beq_eq_false_iff_ne]
    constructor
    · intro ht
      by_contra! hy
      exact ht (h+1) (by omega) rfl
    · intro hy k hk
      omega
  change clean a 0 (h+2) j = _
  rw [clean]
  have he : ∑ i ∈ range (h+2), (if clear a (0+i) (h+2-i) j then (1 : ℝ) else 0) =
      ∑ i ∈ range (h+2), if i < h+1-j then (1 : ℝ) else 0 :=
    sum_congr rfl fun i hi => if_congr (hc i hi) rfl rfl
  rw [he,← sum_filter,show {i ∈ range (h+2) | i < h+1-j} = range (h+1-j) by
    ext i; simp only [mem_filter,mem_range]; omega]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]

/-- No fixed-length test giving full or zero credit can reduce the
worst-case cost per slot. The same witness works for every length.
The lower bound applies specifically to the one-window summary. -/
theorem fixed_length_lower (hm : 0 ≤ m) (hd : 0 ≤ d) :
    ∃ (a : ℕ → Bool) (n : ℕ), 0 < n ∧ ∀ j : ℕ,
      windowError m (serviceSpan m d) * n ≤
        |m*n - m*clean a 0 n j - Gap.optimum m d a n| := by
  let s := serviceSpan m d
  refine ⟨fun k => k == s.1+1,s.1+2,by omega,fun j => ?_⟩
  have hp : 0 < ((s.1+2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr := (span_spec hm hd).1
  rw [optimum_eq hm hd,last_closed,last_closed,last_closed,Nat.sub_self,
    show s.1+1-s.1 = 1 by omega,Nat.cast_zero,Nat.cast_one,mul_one,mul_zero,add_zero]
  change min s.2 (m-s.2) / ((s.1+2 : ℕ) : ℝ) * _ ≤ _
  rw [div_mul_cancel₀ _ hp.ne',sub_sub_sub_cancel_left]
  by_cases hj : j ≤ s.1
  · have hx : m ≤ m * ((s.1+1-j : ℕ) : ℝ) :=
      le_mul_of_one_le_right hm (by exact_mod_cast (show 1 ≤ s.1+1-j by omega))
    exact (min_le_left ..).trans ((show s.2 ≤ -(m-s.2 - m*((s.1+1-j : ℕ) : ℝ)) by
      linarith only [hx]).trans (neg_le_abs _))
  rw [Nat.sub_eq_zero_of_le (show s.1+1 ≤ j by omega),Nat.cast_zero,mul_zero,sub_zero]
  exact (min_le_right ..).trans (le_abs_self _)

private theorem overlap (a b : ℕ → Bool) (n h : ℕ) :
    clean a 0 n h + clean b 0 n h ≤ n + clean (fun k => a k || b k) 0 n h := by
  have inter (i : ℕ) :
      clear (fun k => a k || b k) i (n-i) h = (clear a i (n-i) h && clear b i (n-i) h) := by
    apply Bool.eq_iff_iff.mpr
    simp only [clear,List.all_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_true]
    exact ⟨fun v => ⟨fun j hj => (v j hj).1,fun j hj => (v j hj).2⟩,
      fun v j hj => ⟨v.1 j hj,v.2 j hj⟩⟩
  have hn : (n : ℝ) = ∑ _i ∈ range n, (1 : ℝ) := by simp
  rw [clean,clean,clean,hn,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Nat.zero_add,inter]
  cases clear a i (n-i) h <;> cases clear b i (n-i) h <;> norm_num

/-- The binary service cost of a union is at most the sum. A late
request can erase several command runs. Each clean window still loses
its credit at most once. No independence between the masks is needed. -/
theorem union_le (hm : 0 ≤ m) (hd : 0 ≤ d) (a b : ℕ → Bool) (n : ℕ) :
    Gap.optimum m d (fun k => a k || b k) n ≤ Gap.optimum m d a n + Gap.optimum m d b n := by
  let s := serviceSpan m d
  have hr := (span_spec hm hd).1
  have h₁ := mul_le_mul_of_nonneg_left (overlap a b n s.1) (sub_nonneg.mpr hr.2)
  have h₂ := mul_le_mul_of_nonneg_left (overlap a b n (s.1+1)) hr.1
  simp only [optimum_eq hm hd]
  dsimp only [s] at h₁ h₂
  linarith only [h₁,h₂]

end Runs

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn
local notation "M" => (c.missed : ℝ)
local notation "D" => (c.discontinuities : ℝ)
local notation "span" => serviceSpan (M) (D)

section Receiver
variable (withSwitch : Bool) (p : UnifiedSpace H R) (r : Fin R) (K : ℕ)
local notation "actual" => receiverClosed dep la c hk p r
local notation "relaxed" => Gap.withoutDelivery (actual) (serviceWindow dep la c hk withSwitch p r)

/-- Lost clean windows at actual receiver requests. This calculation
removes delivery closures alone, or their union with refill closures.
It does not change the future actions or the playback trajectory. -/
def lost (h : ℕ) := restored (actual) (relaxed) K h

theorem lost_eq (h : ℕ) :
    lost dep la c hk withSwitch p r K h = ∑ i ∈ range K,
      if clear (relaxed) i (K-i) h && !clear (actual) i (K-i) h then (1 : ℝ) else 0 :=
  restored_eq _ _ (fun _ hx => (Bool.and_eq_true_iff.mp hx).1) K h

theorem opportunity_eq :
    opportunityLoss dep la c hk p r K =
      otherOpportunity dep la c hk withSwitch p r K +
        ((M)-(span).2)*lost dep la c hk withSwitch p r K (span).1 +
        (span).2*lost dep la c hk withSwitch p r K ((span).1+1) := by
  rw [add_assoc]
  unfold lost
  rw [← restored_price c.missed.coe_nonneg c.discontinuities.coe_nonneg]
  unfold opportunityLoss otherOpportunity
  ring

/-- Keep all non-delivery closures, all short runs and actual jumps.
Replace just the marginal service value by one clean-window test. -/
def service : ℝ :=
  let f := (S).plays (W p) la r
  otherOpportunity dep la c hk withSwitch p r K +
    (M)*lost dep la c hk withSwitch p r K (singleSpan (M) (span)) +
    Gap.shortRuns (actual) K (M) (D) (Gap.state f) + (M) * Gap.skips K f

theorem service_bound :
    |service dep la c hk withSwitch p r K - receiverLossAt dep la c hk p r K| ≤
      windowError (M) (span)*K := by
  rw [service,receiverLossAt,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  refine le_trans ?_ (restored_bound c.missed.coe_nonneg c.discontinuities.coe_nonneg
    (actual) (relaxed) K)
  unfold otherOpportunity opportunityLoss lost
  exact le_of_eq (congrArg abs (by ring))

def allowance : ℝ≥0∞ :=
  ENNReal.ofReal (windowError (M) (span) * dep.rate * Real.exp maxClockLogRate)

def serviceRate : ℝ≥0∞ := servicePriceRate dep (service dep la c hk withSwitch)

/-- Uniform under the full prior, including the random physical horizon.
No assumption on loss rates, the command history or successful repairs. -/
theorem rate_bounds :
    serviceExcessRate dep la c (kn := kn) ≤
        serviceRate dep la c hk withSwitch + allowance dep c ∧
      serviceRate dep la c hk withSwitch ≤
        serviceExcessRate dep la c (kn := kn) + allowance dep c := by
  let u : ℝ≥0 := ⟨windowError (M) (span),
    error_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg⟩
  rw [serviceExcessRate_eq dep la c hk]
  have h := service_bound dep la c hk withSwitch
  exact ⟨servicePriceRate_add_le dep la c kn.speedBound u
    (f := receiverLossAt dep la c hk) (g := service dep la c hk withSwitch)
    (fun p r n => (abs_sub_le_iff.mp (h p r n)).2),
    servicePriceRate_add_le dep la c kn.speedBound u
    (f := service dep la c hk withSwitch) (g := receiverLossAt dep la c hk)
    (fun p r n => (abs_sub_le_iff.mp (h p r n)).1)⟩

/-- The receiver component of the between-handover loss. All timing,
control effort and continuation differences stay in the comparison. -/
theorem excess_le {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (Readout.timingRate dep la c hk +
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          (serviceRate dep la c hk withSwitch + allowance dep c)))) atTop :=
  excess_of_settled_rates dep la c hk hτ (Readout.timing_bounds dep la c hk hR)
    (rate_bounds dep la c hk withSwitch).1

end Receiver

/-- Read the command before the device deadline check or the actual
playback after that check. Both come from the implemented receiver. -/
def mask (issued : Bool) (p : UnifiedSpace H R) (r : Fin R) : ℕ → Bool :=
  if issued then fun k => !commandState dep la c hk p r (k+1) else receiverClosed dep la c hk p r

theorem mask_eq (p : UnifiedSpace H R) (r : Fin R) :
    mask dep la c hk false p r =
      fun k => mask dep la c hk true p r k || callbackClosed ((W p).speaker r) k := by
  funext k
  have hx : ((S).plays (W p) la r k).isSome =
      (commandState dep la c hk p r (k+1) && !callbackClosed ((W p).speaker r) k) :=
    congrFun (commandState_played dep la c hk p r) (k+1)
  apply Bool.eq_iff_iff.mpr
  change receiverClosed dep la c hk p r k ↔
    (!commandState dep la c hk p r (k+1) || callbackClosed ((W p).speaker r) k)
  rw [receiverClosed_iff]
  revert hx
  cases commandState dep la c hk p r (k+1) <;>
    cases callbackClosed ((W p).speaker r) k <;>
    cases (S).plays (W p) la r k <;> simp

variable (issued : Bool)

section Forecast

variable (T : Time) (r : Fin R) (h k : ℕ)
local notation "U" => UnifiedSpace H R
local notation "K" => fun p => speakerSampleCount dep p r T
local notation "a" => fun p => mask dep la c hk issued p r
local notation "F" => Decision.history dep la c hk r k

/-- One future bit, clipped to the slots actually scored. Include
the event that the current slot precedes T inside the prediction. -/
def outcome (p : U) : ℝ :=
  if k < (K) p ∧ clear ((a) p) k ((K) p-k) h then 1 else 0

private theorem clear_set (n : ℕ) :
    MeasurableSet {p : U | clear ((a) p) k n h} := by
  have he (i : ℕ) : MeasurableSet {p : U | !((a) p i)} := by
    cases issued
    case true =>
      simp only [mask,↓reduceIte,Bool.not_not]
      exact measurableSet_eq_fun (commandState_measurable dep la c hk r (i+1)) measurable_const
    simp only [mask,Bool.false_eq_true,↓reduceIte]
    convert state_true dep la c (kn := kn) r (i+1) using 1
    ext p
    simp only [Set.mem_ofPred_eq,Bool.not_eq_true',Gap.state,Option.isSome_iff_ne_none]
    exact Bool.eq_false_iff.trans (not_congr (receiverClosed_iff dep la c hk p r i))
  simp only [clear,List.all_eq_true,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => he i

private theorem measurable_outcome : Measurable (outcome dep la c hk issued T r h k) := by
  let event (n : ℕ) (p : U) : ℝ := if k < n ∧ clear ((a) p) k (n-k) h then 1 else 0
  have hm (n : ℕ) : Measurable (event n) :=
    Measurable.ite ((MeasurableSet.const _).inter (clear_set dep la c hk issued r h k (n-k)))
      measurable_const measurable_const
  exact Measurable.find (f := event) (p := fun n p => T ≤ ((W p).speaker r).out n)
    hm (fun n => measurableSet_le measurable_const
      ((Adaptive.Unified.unifiedWorld_measurableWorld dep).out r n))
    (fun p => exists_out_ge dep p r T)

local notation "Y" => outcome dep la c hk issued T r h k

theorem outcome_mem : MemLp (Y) 2 unifiedMeasure := by
  refine MemLp.of_bound (measurable_outcome dep la c hk issued T r h k).aestronglyMeasurable 1
    (Eventually.of_forall fun p => ?_)
  unfold outcome
  split <;> norm_num

/-- Receiver information at the current request, with neither the
next failure nor the number of outputs before T available as inputs. -/
def posterior : U → ℝ := unifiedMeasure[(Y) | (F)]

theorem prediction_mse {f : U → ℝ}
    (ho : StronglyMeasurable[(F)] f) (hf : MemLp f 2 unifiedMeasure) :
    let q := posterior dep la c hk issued T r h k
    mse (Y) f = mse (Y) q + mse q f :=
  projection_mse (Decision.history_le dep la c hk r k)
    (outcome_mem dep la c hk issued T r h k) ho hf

private theorem slots (p : U) :
    ENNReal.ofReal (clean ((a) p) 0 ((K) p) h) =
      ∑' i, ENNReal.ofReal (outcome dep la c hk issued T r h i p) := by
  rw [tsum_eq_sum (s := range ((K) p)) (fun i hi => by
    simp only [mem_range] at hi
    simp only [outcome,hi,false_and,↓reduceIte,ENNReal.ofReal_zero]), clean,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> norm_num)]
  refine sum_congr rfl fun i hi => ?_
  simp only [outcome,mem_range.mp hi,true_and,Nat.zero_add]

/-- Expected clean slots, obtained by predicting a bit at each actual
request. The sum has a fixed index set even with random clock offsets. -/
def forecast : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (∫ p, posterior dep la c hk issued T r h k p ∂unifiedMeasure)

theorem forecast_eq :
    forecast dep la c hk issued T r h =
      ∫⁻ p, ENNReal.ofReal (clean ((a) p) 0 ((K) p) h) ∂unifiedMeasure := by
  simp_rw [slots dep la c hk issued T r h]
  rw [lintegral_tsum (f := fun i p => ENNReal.ofReal (outcome dep la c hk issued T r h i p))
    (fun i => (measurable_outcome dep la c hk issued T r h i).ennreal_ofReal.aemeasurable)]
  refine tsum_congr fun i => ?_
  rw [posterior,integral_condExp (Decision.history_le dep la c hk r i)]
  exact ofReal_integral_eq_lintegral_ofReal
    ((outcome_mem dep la c hk issued T r h i).integrable (by norm_num))
    (Eventually.of_forall fun p => by change 0 ≤ _; unfold outcome; split <;> norm_num)

end Forecast

section Savings
variable (T : Time)
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "U" => UnifiedSpace H R
local notation "playsOf" => fun (p : U) => CodedSolution.plays (S) (W p) la
local notation "K" => fun (p : U) r => speakerSampleCount dep p r T
local notation "rejected" => fun p r => mask dep la c hk issued p r

/-- Actual credit at the receiver. A window can start at any output,
including one in the middle of a long uninterrupted run. -/
def earnedAt (p : U) (r : Fin R) : ℝ :=
  let z := clean ((rejected) p r) 0 ((K) p r)
  ((M)-(span).2)*z (span).1 + (span).2*z ((span).1+1)

private theorem earnedAt_bounds (p : U) (r : Fin R) :
    earnedAt dep la c hk issued T p r ∈ Set.Icc (0 : ℝ) ((M)*((K) p r)) := by
  have hr := (span_spec c.missed.coe_nonneg c.discontinuities.coe_nonneg).1
  have hc (h) : 0 ≤ clean ((rejected) p r) 0 ((K) p r) h :=
    sum_nonneg fun _ _ => by split <;> norm_num
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) (hc _)) (mul_nonneg hr.1 (hc _)),?_⟩
  obtain ⟨x,_,hx⟩ := (Gap.isLeast ((rejected) p r) ((K) p r) c.missed.coe_nonneg
    c.discontinuities.coe_nonneg).1
  have hu : 0 ≤ Gap.paid (M) (D) ((K) p r) x :=
    sum_nonneg fun _ _ => by unfold Gap.charge; split_ifs <;> positivity
  rw [hx,optimum_eq c.missed.coe_nonneg c.discontinuities.coe_nonneg] at hu
  exact sub_nonneg.mp hu

def revenue (p : U) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (earnedAt dep la c hk issued T p r)

/-- Expected credit, calculated from the two conditional probabilities
at each receiver request. The random horizon stays inside the events. -/
def expected : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r,
    (ENNReal.ofReal ((M)-(span).2)*forecast dep la c hk issued T r (span).1 +
      ENNReal.ofReal (span).2*forecast dep la c hk issued T r ((span).1+1))

theorem expected_eq :
    expected dep la c hk issued T = ∫⁻ p, revenue dep la c hk issued T p ∂unifiedMeasure := by
  let z := fun (r : Fin R) (h : ℕ) (p : U) => ENNReal.ofReal (clean ((rejected) p r) 0 ((K) p r) h)
  have hm (r h) : Measurable (z r h) := by
    unfold z
    simp_rw [slots dep la c hk issued T r h]
    exact Measurable.tsum (fun k => (measurable_outcome dep la c hk issued T r h k).ennreal_ofReal)
  let u := ENNReal.ofReal ((M)-(span).2)
  let v := ENNReal.ofReal (span).2
  have he (r : Fin R) (p : U) : ENNReal.ofReal (earnedAt dep la c hk issued T p r) =
      u*z r (span).1 p + v*z r ((span).1+1) p := by
    have hr := (span_spec c.missed.coe_nonneg c.discontinuities.coe_nonneg).1
    have hc (h) : 0 ≤ clean ((rejected) p r) 0 ((K) p r) h :=
      sum_nonneg fun _ _ => by split <;> norm_num
    rw [earnedAt,ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hr.2) (hc _))
      (mul_nonneg hr.1 (hc _)),ENNReal.ofReal_mul (sub_nonneg.mpr hr.2),
      ENNReal.ofReal_mul hr.1]
  have hs (r) : Measurable fun p => ENNReal.ofReal (earnedAt dep la c hk issued T p r) := by
    simp_rw [he]
    exact (measurable_const.mul (hm r _)).add (measurable_const.mul (hm r _))
  unfold expected revenue
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun r _ => hs r),
    lintegral_finsetSum _ (fun r _ => hs r)]
  refine congrArg _ (sum_congr rfl fun r _ => ?_)
  simp_rw [he]
  have hl : Measurable fun p => u * z r (span).1 p := measurable_const.mul (hm r _)
  rw [lintegral_add_left hl,lintegral_const_mul u (hm r _),
    lintegral_const_mul v (hm r _),forecast_eq,forecast_eq]

/-- The binary optimum can wait out short islands of available audio.
The controller pays for actual starts, integer skips and the exit break. -/
def extra (p : U) (r : Fin R) : ℝ :=
  let N := speakerSampleCount dep p r T
  let x := (playsOf) p r
  Gap.shortRuns (receiverClosed dep la c hk p r) N (M) (D) (Gap.state x) +
    (M)*Gap.skips N x + (D)*Gap.stop (Gap.state x) N

private theorem extra_nonneg (p : U) (r : Fin R) : 0 ≤ extra dep la c hk T p r := by
  refine add_nonneg (add_nonneg (sum_nonneg fun _ _ => ?_) (mul_nonneg c.missed.coe_nonneg
    (sum_nonneg fun _ _ => ?_))) (mul_nonneg c.discontinuities.coe_nonneg ?_)
  · split
    · exact le_rfl
    exact le_max_left ..
  · split <;> positivity
  unfold Gap.stop
  split <;> norm_num

theorem balance (p : U) (r : Fin R) :
    Gap.bill ((K) p r) (M) (D) ((playsOf) p r) + earnedAt dep la c hk false T p r =
      (M)*((K) p r) + extra dep la c hk T p r := by
  rw [receiver_service_eq dep la c hk]
  unfold opportunityLoss
  rw [optimum_eq c.missed.coe_nonneg c.discontinuities.coe_nonneg (receiverClosed dep la c hk p r)]
  simp only [extra,earnedAt,mask,Bool.false_eq_true,↓reduceIte]
  ring

omit [Fintype H] in
private theorem silence_by_speaker (p : U) :
    (W p).accruedCost ((Z).plays (W p) la) c T =
      (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal ((M)*((K) p r)) := by
  rw [silence_eq,World.accruedOutputs,mul_left_comm,mul_sum]
  simp_rw [← speakerSampleCount_eq_tsum, ENNReal.ofReal_mul c.missed.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]

theorem expected_le :
    expected dep la c hk issued T ≤ silencePrefix dep la c T := by
  rw [expected_eq]
  refine lintegral_mono fun p => ?_
  rw [silence_by_speaker]
  exact mul_le_mul_right (sum_le_sum fun r _ =>
    ENNReal.ofReal_le_ofReal (earnedAt_bounds dep la c hk issued T p r).2) _

/-- The four remaining physical costs and the actual service excess.
The restart charge uses the integer skip observed on this path. -/
def debit (p : U) : ℝ≥0∞ :=
  let w := W p
  let x := (playsOf) p
  c.sync * w.accruedFrames (w.syncCost x) T +
    c.latency * w.accruedFrames (w.latencyCost x) T +
    c.tracking * w.accruedFrames (w.trackingCost x) T +
    c.roughness * w.accruedOutputs (w.roughnessCost x) T +
    (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (extra dep la c hk T p r)

theorem cost_identity (p : U) :
    (W p).accruedCost ((playsOf) p) c T + revenue dep la c hk false T p =
      (W p).accruedCost ((Z).plays (W p) la) c T + debit dep la c hk T p := by
  rw [silence_by_speaker, World.accruedCost, add_assoc _ _ ((c.discontinuities : ℝ≥0∞) * _)]
  change _ + serviceCost c (W p) ((playsOf) p) T + _ = _
  rw [add_assoc, serviceCost_eq, revenue, ← mul_add, ← sum_add_distrib]
  unfold debit
  dsimp only
  rw [add_left_comm ((R : ℝ≥0∞)⁻¹ * _), ← mul_add, ← sum_add_distrib]
  refine congrArg (_ + ·) (congrArg _ (sum_congr rfl fun r _ => ?_))
  rw [← ENNReal.ofReal_add (by unfold Gap.bill; positivity)
        (earnedAt_bounds dep la c hk false T p r).1, balance,
      ENNReal.ofReal_add (by positivity) (extra_nonneg dep la c hk T p r)]

def debitMean : ℝ≥0∞ :=
  ∫⁻ p, debit dep la c hk T p ∂unifiedMeasure

def spent : ℝ≥0∞ :=
  ∫⁻ p, (W p).accruedCost ((playsOf) p) c T ∂unifiedMeasure

theorem spent_add :
    spent dep la c (kn := kn) T + expected dep la c hk false T =
      silencePrefix dep la c T + debitMean dep la c hk T := by
  rw [expected_eq]
  unfold spent silencePrefix debitMean
  rw [← lintegral_add_left ((unifiedTightSolution_unifiedCompared dep la c
    hk.speedBound_nonneg).measurableAccrued T),
    ← lintegral_add_left ((unified_silence_unifiedCompared dep la c
      kn.speedBound).measurableAccrued T)]
  exact lintegral_congr (cost_identity dep la c hk T)

/-- No worst-case restart cap and no split into limits of six separate
objective rates. This identity alone gives no sign for net savings. -/
theorem cost_eq :
    (S).avgExpectedCost unifiedMeasure (W) la c =
      longRun fun t => silencePrefix dep la c t + debitMean dep la c hk t -
        expected dep la c hk false t := by
  have h (t) : silencePrefix dep la c t + debitMean dep la c hk t -
      expected dep la c hk false t = spent dep la c (kn := kn) t := by
    rw [← spent_add, ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top
      (silencePrefix_finite dep la c t) (expected_le dep la c hk false t))]
  simp_rw [h]
  rfl

/-- Only compare totals formed at the same horizon and under the same law.
This margin uses actual skips even if they cost less than the restart cap. -/
def margin : ℝ≥0∞ :=
  liminf (fun t => (expected dep la c hk false t - debitMean dep la c hk t) /
    ENNReal.ofReal t) atTop

private theorem net_eq :
    expected dep la c hk false T - debitMean dep la c hk T =
      silencePrefix dep la c T - spent dep la c (kn := kn) T := by
  have h := spent_add dep la c hk T
  have hs := silencePrefix_finite dep la c T
  have he := ne_top_of_le_ne_top hs (expected_le dep la c hk false T)
  by_cases ht : spent dep la c (kn := kn) T = ⊤
  · rw [ht,top_add,eq_comm,ENNReal.add_eq_top] at h
    rw [h.resolve_left hs, ht, tsub_eq_zero_of_le le_top, tsub_eq_zero_of_le le_top]
  have hd := (ENNReal.add_ne_top.mp (h ▸ ENNReal.add_ne_top.mpr ⟨ht,he⟩)).2
  calc
    _ = spent dep la c (kn := kn) T + expected dep la c hk false T -
        spent dep la c (kn := kn) T - debitMean dep la c hk T := by
      rw [ENNReal.add_sub_cancel_left ht]
    _ = _ := by rw [h,tsub_right_comm,ENNReal.add_sub_cancel_right hd]

/-- The exact sustained savings include at least the previous margin
even if the skip bound is loose or the path has no chargeable restarts. -/
theorem savingsMargin_le : savingsMargin dep la c hk ≤ margin dep la c hk := by
  refine liminf_le_liminf (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  rw [net_eq]
  suffices h : spent dep la c (kn := kn) t + earned dep la c hk t ≤
      silencePrefix dep la c t + charged dep la c kn t by
    by_cases ha : charged dep la c kn t ≤ earned dep la c hk t
    · have hd := ne_top_of_le_ne_top (silencePrefix_finite dep la c t)
        (ha.trans (earned_le dep la c hk t))
      have hv := (ENNReal.add_le_add_iff_right hd).mp
        (show (earned dep la c hk t - charged dep la c kn t) +
            spent dep la c (kn := kn) t + charged dep la c kn t ≤
            silencePrefix dep la c t + charged dep la c kn t by
          rw [add_right_comm,tsub_add_cancel_of_le ha,add_comm (earned ..)]
          exact h)
      exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top
        (silencePrefix_finite dep la c t) ((le_add_left le_rfl).trans hv)) hv
    rw [tsub_eq_zero_of_le (le_of_not_ge ha)]
    exact zero_le
  unfold spent earned silencePrefix charged
  rw [← lintegral_add_left ((unifiedTightSolution_unifiedCompared dep la c
    hk.speedBound_nonneg).measurableAccrued t),
    ← lintegral_add_left ((unified_silence_unifiedCompared dep la c
      kn.speedBound).measurableAccrued t)]
  exact lintegral_mono (cost_add_credit_le dep la c hk t)

theorem add_le_silence {q : ℝ≥0∞} (hq : q < margin dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c + q ≤
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  unfold CodedSolution.avgExpectedCost longRun
  rw [← limsup_add_const atTop _ _ (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))]
  have he : ∀ᶠ t in atTop,
      q < (expected dep la c hk false t - debitMean dep la c hk t) / ENNReal.ofReal t :=
    (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mp le_rfl q hq
  refine limsup_le_limsup ?_
  filter_upwards [he] with t ht
  rw [net_eq] at ht
  have hd : spent dep la c (kn := kn) t ≤ silencePrefix dep la c t := by
    by_contra! h
    rw [tsub_eq_zero_of_le h.le, ENNReal.zero_div] at ht
    exact (not_lt_of_ge zero_le) ht
  refine (add_le_add le_rfl ht.le).trans ?_
  rw [← ENNReal.add_div]
  exact (ENNReal.div_le_div_right (add_tsub_cancel_of_le hd).le _)

/-- This is an acceptance condition. Its strict premise is open. -/
theorem below_silence (h : 0 < margin dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  obtain ⟨q,hq,hq'⟩ := exists_between h
  have hle := add_le_silence dep la c hk hq'
  have hf := ne_top_of_le_ne_top (unified_silence_avgExpectedCost_lt_top dep la c).ne
    (((le_add_right le_rfl).trans hle).trans (min_le_right ..))
  exact lt_of_lt_of_le (ENNReal.lt_add_right hf hq.ne') hle

local notation "gate" => fun (p : U) (r : Fin R) => callbackClosed (World.speaker (W p) r)

/-- The cost of the issued commands before erasing late callbacks.
One causal forward pass over the receiver's own decisions suffices. -/
def issuedBill (p : U) (r : Fin R) (n : ℕ) : ℝ :=
  (receiptScan (M) (D) (mask dep la c hk true p r) n).1

theorem issuedBill_eq (p : U) (r : Fin R) (n : ℕ) :
    issuedBill dep la c hk p r n =
      Gap.optimum (M) (D) (mask dep la c hk true p r) n := by
  rw [issuedBill,← receipt_eq c.missed.coe_nonneg c.discontinuities.coe_nonneg,
    bills_exact c.missed.coe_nonneg c.discontinuities.coe_nonneg]

/-- Removing deadline information increases the estimated excess over
the compulsory device cost by at most that same compulsory cost.
Late device calls and command failures can be arbitrarily correlated. -/
theorem issuedBill_bounds (p : U) (r : Fin R) (n : ℕ) :
    issuedBill dep la c hk p r n - opportunityLoss dep la c hk p r n ∈
      Set.Icc (0 : ℝ) (Gap.optimum (M) (D) ((gate) p r) n) := by
  rw [issuedBill_eq,opportunityLoss]
  change _ - (Gap.optimum (M) (D) (mask dep la c hk false p r) n - _) ∈ _
  rw [mask_eq]
  have hm := c.missed.coe_nonneg
  have hd := c.discontinuities.coe_nonneg
  let x := mask dep la c hk true p r
  have ht := union_le hm hd x ((gate) p r) n
  have hu := Gap.optimum_mono n hm hd (a := x) (b := fun k => x k || (gate) p r k)
    (fun _ hx => Bool.or_eq_true_iff.mpr (.inl hx))
  exact ⟨sub_nonneg.mpr (sub_le_iff_le_add.mpr ht),sub_le_comm.mp (sub_le_sub_right hu _)⟩

theorem credit_bounds (p : U) (r : Fin R) :
    earnedAt dep la c hk true T p r - earnedAt dep la c hk false T p r ∈
      Set.Icc (0 : ℝ) (Gap.optimum (M) (D) ((gate) p r) ((K) p r)) := by
  have h := issuedBill_bounds dep la c hk p r ((K) p r)
  rw [issuedBill_eq,opportunityLoss] at h
  have he : earnedAt dep la c hk true T p r - earnedAt dep la c hk false T p r =
      Gap.optimum (M) (D) (receiverClosed dep la c hk p r) ((K) p r) -
      Gap.optimum (M) (D) (mask dep la c hk true p r) ((K) p r) := by
    rw [optimum_eq c.missed.coe_nonneg c.discontinuities.coe_nonneg,
      optimum_eq c.missed.coe_nonneg c.discontinuities.coe_nonneg,sub_sub_sub_cancel_left]
    rfl
  rw [he]
  exact ⟨sub_nonneg.mpr (by linarith only [h.2]),by linarith only [h.1]⟩

def callbackMean : ℝ≥0∞ := ∫⁻ p, callbackValue dep c T p ∂unifiedMeasure

theorem expected_bounds :
    expected dep la c hk true T ∈ Set.Icc (expected dep la c hk false T)
      (expected dep la c hk false T + callbackMean dep c T) := by
  rw [expected_eq,expected_eq,callbackMean,
    ← lintegral_add_right _ (measurable_callbackValue dep c T)]
  constructor
  · exact lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ =>
      ENNReal.ofReal_le_ofReal (sub_nonneg.mp (credit_bounds dep la c hk T p r).1)) _
  refine lintegral_mono fun p => ?_
  rw [revenue,revenue,callbackValue,← mul_add,← sum_add_distrib]
  exact mul_le_mul_right (sum_le_sum fun r _ =>
    (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (credit_bounds dep la c hk T p r).2)).trans
      ENNReal.ofReal_add_le) _

/-- A command-level estimate of net savings. The remaining debits refer
to the actual path, including the price of starts that play too briefly. -/
def issuedMargin : ℝ≥0∞ :=
  liminf (fun t => (expected dep la c hk true t - debitMean dep la c hk t) /
    ENNReal.ofReal t) atTop

variable (hR : 0 < R) {pause : Fin R → ℝ}
  (hp : ∀ i, pause i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))

include hR hp in
/-- Replace the unknown rate of credit lost on late callbacks with an
explicit prior bound. Keep the sign inside each expectation. -/
theorem margin_mem :
    margin dep la c hk ∈ Set.Icc
      (issuedMargin dep la c hk - ENNReal.ofReal (Starts.closureLimit dep c pause))
      (issuedMargin dep la c hk) := by
  refine ⟨tsub_le_iff_right.mpr ?_, liminf_le_liminf
    (Eventually.of_forall fun t => ENNReal.div_le_div_right
      (tsub_le_tsub_right (expected_bounds dep la c hk t).1 _) _)⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let δ := ENNReal.ofReal (Starts.closureLimit dep c pause)
  have he : ∀ᶠ t in atTop, callbackMean dep c t / ENNReal.ofReal t < δ + ε :=
    eventually_lt_of_limsup_lt ((Starts.callbackValue_rate dep c hR hp).trans_lt
      (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.coe_ne_zero.mpr hε.ne')))
  unfold margin issuedMargin
  rw [add_assoc,← liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf ?_
  filter_upwards [he] with t ht
  refine le_trans ?_ (add_le_add le_rfl ht.le)
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right (tsub_le_iff_right.mpr ?_) _
  rw [add_right_comm]
  exact (expected_bounds dep la c hk t).2.trans (add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl)

include hR hp in
/-- The full-prior issued margin is still unknown. The only extra
allowance here is the priced rate of late device blocks. -/
theorem below_silence_of_issued
    (hs : ENNReal.ofReal (Starts.closureLimit dep c pause) < issuedMargin dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c :=
  below_silence dep la c hk ((tsub_pos_of_lt hs).trans_le (margin_mem dep la c hk hR hp).1)

/-- The first term is computed from the commands alone. The remaining
two retain the observed penalties for short runs and skipped frames. -/
def issuedService (p : U) (r : Fin R) (n : ℕ) : ℝ :=
  let x := (playsOf) p r
  issuedBill dep la c hk p r n +
    Gap.shortRuns (receiverClosed dep la c hk p r) n (M) (D) (Gap.state x) +
    (M)*Gap.skips n x

private theorem issuedService_bounds (p : U) (r : Fin R) (n : ℕ) :
    issuedService dep la c hk p r n - receiverLossAt dep la c hk p r n ∈
      Set.Icc (0 : ℝ) (Gap.optimum (M) (D) ((gate) p r) n) := by
  unfold issuedService receiverLossAt
  dsimp only
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact issuedBill_bounds dep la c hk p r n

def issuedRate : ℝ≥0∞ := servicePriceRate dep (issuedService dep la c hk)

theorem serviceExcessRate_le_issued : serviceExcessRate dep la c (kn := kn) ≤ issuedRate dep la c hk := by
  rw [serviceExcessRate_eq dep la c hk]
  refine limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono fun p => mul_le_mul_right
      (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal ?_) _) _)
  exact sub_nonneg.mp (issuedService_bounds dep la c hk p r _).1

include hR hp in
/-- The same device price bounds the overestimate in the Bellman
service term. Overlapping failures incur a single charge. -/
theorem issuedRate_le :
    issuedRate dep la c hk ≤ serviceExcessRate dep la c (kn := kn) +
      ENNReal.ofReal (Starts.closureLimit dep c pause) := by
  rw [serviceExcessRate_eq dep la c hk]
  refine le_trans ?_ ((Adaptive.Unified.longRun_add_le _ _).trans
    (add_le_add le_rfl (Starts.callbackValue_rate dep c hR hp)))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_right _ (measurable_callbackValue dep c t)]
  refine lintegral_mono fun p => ?_
  rw [receiverLossPrefix,callbackValue,← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp
    (issuedService_bounds dep la c hk p r _).2)).trans ENNReal.ofReal_add_le

/-- In the comparison with all causal competitors the callback floor
already pays for compulsory closures. No second late-block price is
added to the command service rate. -/
theorem excess_le_issued {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (Readout.timingRate dep la c hk +
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          issuedRate dep la c hk))) atTop :=
  excess_of_settled_rates dep la c hk hτ (Readout.timing_bounds dep la c hk hR)
    (serviceExcessRate_le_issued dep la c hk)

end Savings

end Unisono.Solutions.Tight.Bellman.CleanWindows
