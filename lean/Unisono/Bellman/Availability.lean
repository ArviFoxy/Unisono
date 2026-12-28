-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Bellman.Savings
public import Unisono.Solutions.Adaptive.UnifiedTightBlockLoss
import Unisono.Solutions.Adaptive.UnifiedTightDecomp

/-!
# Opportunities to play and the cost of interrupting a run

Relax the receiver to a binary choice at each output. A closed slot forces
silence. Compare the common callback constraints with the tighter mask of
the implemented receiver. Only the former is a relaxation for every policy.
The latter is a decomposition of this particular playback, not an assumption
that opportunities would stay fixed after changing a receiver decision.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

namespace Gap
variable (m d : ℝ) (closed : ℕ → Bool) (N : ℕ)

/-- Reverse scan of a suffix. The second component is the extra cost
if we enter the suffix playing. Both terminal values are zero. -/
def scan (k : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | n+1 =>
    let w := scan (k+1) n
    let z := gapStep m d (closed k) w.2
    (z.1+w.1, z.2)

def premium (k : ℕ) : ℝ := (scan m d closed k (N-k)).2

def optimum : ℝ := (scan m d closed 0 N).1

/-- x k is the state *before* slot k. There is no charge for entering
a scoring window. The exit break belongs to the original cost. -/
def feasible (x : ℕ → Bool) : Prop :=
  x 0 = false ∧ ∀ k < N, closed k → x (k+1) = false

def charge (x y : Bool) : ℝ := if y then 0 else m + if x then d else 0

def paid (x : ℕ → Bool) : ℝ := ∑ k ∈ range N, charge m d (x k) (x (k+1))

variable {m d}

private theorem step_eq (m d : ℝ) (z : Bool) (v : ℝ) :
    gapStep m d z v = if z then (m,d) else (min m v,max 0 (v-m)) := rfl

/-- Extra cost of entering in play. Only the conditional risk after
an available block affects this continuation difference. -/
private theorem forecast_bias (hm : 0 ≤ m) (hd : 0 ≤ d) {h : ℝ}
    (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v ∈ Set.Icc (0 : ℝ) d, min m v = min m (h*d) ∧
      v = h * (gapStep m d true v).2 + (1-h) * (gapStep m d false v).2 := by
  rcases le_or_gt (h*d) m with he | he
  · refine ⟨h*d,⟨mul_nonneg hh.1 hd,mul_le_of_le_one_left hd hh.2⟩,rfl,?_⟩
    simp only [step_eq,Bool.false_eq_true,↓reduceIte,
      max_eq_left (sub_nonpos.mpr he),mul_zero,add_zero]
  have hp : 0 < h := lt_of_le_of_ne hh.1 (by
    intro hz
    rw [← hz,zero_mul] at he
    exact hm.not_gt he)
  let v := m + (h*d-m)/h
  have hv : m ≤ v := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr he.le) hp.le)
  have hx : h*v = h*m+h*d-m := by
    unfold v
    rw [mul_add,mul_div_cancel₀ _ hp.ne',add_sub_assoc]
  have hu : v ≤ d := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hx,mul_le_of_le_one_left hm hh.2]
  refine ⟨v,⟨hm.trans hv,hu⟩,(min_eq_left hv).trans (min_eq_left he.le).symm,?_⟩
  simp only [step_eq,Bool.false_eq_true,↓reduceIte,max_eq_right (sub_nonneg.mpr hv)]
  linarith only [hx]

/-- The largest conditional risk consistent with the marginal q has
entry mass min(q,1-q). Both endpoints include the degenerate forecasts. -/
theorem entry_attained {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ∃ h ∈ Set.Icc (0 : ℝ) 1, (1-q)*h = min q (1-q) := by
  rcases hq.2.eq_or_lt with he | he
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [he]⟩
  have hp := sub_pos.mpr he
  exact ⟨min q (1-q)/(1-q),⟨div_nonneg (le_min hq.1 hp.le) hp.le,
    (div_le_one hp).mpr (min_le_right ..)⟩,mul_div_cancel₀ _ hp.ne'⟩

/-- Compare the sender price to the two-state Bellman update for any
conditional miss risk h following availability. The upper charge is
attained at the maximal entry mass. No factorization of the world law
is used. The real receiver also pays the slot transfer below. -/
theorem runMissFactor_bellman (hm : 0 ≤ m) (hd : 0 ≤ d) {q h : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1) (hmass : (1-q)*h ≤ q) :
    ∃ v ∈ Set.Icc (0 : ℝ) d,
      v = h * (gapStep m d true v).2 + (1-h) * (gapStep m d false v).2 ∧
      min m v = min m (h*d) ∧
      let g := q * (gapStep m d true v).1 + (1-q) * (gapStep m d false v).1
      runMissFactor m d q - g ∈ Set.Icc 0 ((min q (1-q) - (1-q)*h)*d) := by
  obtain ⟨v,hv,hmin,he⟩ := forecast_bias hm hd hh
  refine ⟨v,hv,he,hmin,?_⟩
  have hp := sub_nonneg.mpr hq.2
  have hle := le_min hmass (mul_le_of_le_one_right hp hh.2)
  have hu := mul_le_mul_of_nonneg_right hle hd
  change q*m + runBreakShare m d q - (q*m + (1-q)*min m v) ∈ _
  rw [hmin,runBreakShare_eq _ hd hq.2,mul_min_of_nonneg _ _ hp,← mul_assoc,
    add_sub_add_left_eq_sub,sub_mul]
  refine ⟨sub_nonneg.mpr (min_le_min le_rfl hu),?_⟩
  rcases le_total ((1-q)*m) ((1-q)*h*d) with h | h
  · rw [min_eq_left h,min_eq_left (h.trans hu),sub_self]
    exact sub_nonneg.mpr hu
  · rw [min_eq_right h]
    exact sub_le_sub (min_le_right ..) le_rfl

/-- The linked forecast still corresponds to a two-state continuation,
including when availability is zero. This is a property of the price. -/
theorem linked_entry_attained {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    ∃ h ∈ Set.Icc (0 : ℝ) 1, (1-q)*h = entryMass q a := by
  rcases hq.2.eq_or_lt with he | he
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    change _ = min (max 0 (q-a)) (1-q)
    rw [he,sub_self,zero_mul,min_eq_right (le_max_left ..)]
  have hp := sub_pos.mpr he
  exact ⟨entryMass q a / (1-q),
    ⟨div_nonneg (le_min (le_max_left ..) hp.le) hp.le,
      (div_le_one hp).mpr (min_le_right ..)⟩,mul_div_cancel₀ _ hp.ne'⟩

private theorem cap_error (c x y : ℝ) :
    |min c x - min c y| ≤ |x-y| := by
  have h (u v : ℝ) : min c u - min c v ≤ |u-v| := by
    rw [sub_le_iff_le_add,add_min]
    exact min_le_min (le_add_of_nonneg_left (abs_nonneg _))
      (sub_le_iff_le_add.mp (le_abs_self _))
  exact abs_sub_le_iff.mpr ⟨h x y,(h y x).trans_eq (abs_sub_comm ..)⟩

/-- Underpricing and overpricing are both possible. The continuation
has zero pricing error at the entry mass used by the sender. -/
theorem entryShare_bellman (hm : 0 ≤ m) (hd : 0 ≤ d) {q h : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    ∃ v ∈ Set.Icc (0 : ℝ) d,
      v = h * (gapStep m d true v).2 + (1-h) * (gapStep m d false v).2 ∧
      min m v = min m (h*d) ∧
      |entryShare m d q a - (1-q)*min m v| ≤ |entryMass q a - (1-q)*h| * d := by
  obtain ⟨v,hv,hmin,he⟩ := forecast_bias hm hd hh
  refine ⟨v,hv,he,hmin,?_⟩
  rw [hmin,entryShare_eq hd hq.2,mul_min_of_nonneg _ _ (sub_nonneg.mpr hq.2),← mul_assoc]
  exact (cap_error ..).trans_eq (by rw [← sub_mul,abs_mul,abs_of_nonneg hd])

theorem premium_mem (hm : 0 ≤ m) (hd : 0 ≤ d) (k : ℕ) :
    premium m d closed N k ∈ Set.Icc 0 d := by
  unfold premium
  generalize N-k = n
  induction n generalizing k with
  | zero => exact ⟨le_rfl,hd⟩
  | succ n ih =>
    simp only [scan,step_eq]
    split
    · exact ⟨hd,le_rfl⟩
    · exact ⟨le_max_left ..,max_le hd ((sub_le_self _ hm).trans (ih (k+1)).2)⟩

/-- Loss measured in the same units as a missed sample or a stop. -/
def regret (m d : ℝ) (z x y : Bool) (v : ℝ) : ℝ :=
  let w := gapStep m d z v
  charge m d x y + (if y then v else 0) - (w.1 + if x then w.2 else 0)

theorem regret_open (m d : ℝ) (x y : Bool) (v : ℝ) :
    regret m d false x y v =
      if x then (if y then 0 else m+d-v)
      else (if y then max 0 (v-m) else max 0 (m-v)) := by
  cases x <;> cases y <;> simp only [regret,charge,step_eq,Bool.false_eq_true,
    ↓reduceIte] <;> rcases le_total m v with h | h
  all_goals first
    | rw [min_eq_left h]; simp only [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]; ring
    | rw [min_eq_right h]; simp only [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]; ring

/-- A missing frame cannot be jumped over by any feasible speed change.
The excluded open interval has width at least two source frames. -/
private theorem barrier {la edge n : ℕ} {u : ℝ} {held : List (ℕ × ℕ)} {y : ℕ → ℝ}
    (hl : 0 < la) (hu : u < 1) (hx : y 0 ≤ edge) (he : frameHeld held edge = false)
    (hw : ∀ i ≤ n, candPlayableK la held (y i))
    (hs : ∀ i < n, |y (i+1) - y i - 1| ≤ u) :
    y 0 + n * (1-u) + la ≤ (edge : ℝ) := by
  have hla : (1 : ℝ) ≤ la := by exact_mod_cast (show 1 ≤ la from hl)
  have step (i : ℕ) (hi : i ≤ n) (h : y i < (edge : ℝ) + la) :
      y i + la ≤ (edge : ℝ) := by
    by_contra! hbad
    have := (candPlayableK_window hl (hw i hi)).2 edge
      (abs_lt.mpr ⟨by linarith only [h], by linarith only [hbad]⟩)
    simp only [he, Bool.false_eq_true] at this
  have inv (i : ℕ) (hi : i ≤ n) :
      y 0 + i * (1-u) ≤ y i ∧ y i + la ≤ (edge : ℝ) := by
    induction i with
    | zero => exact ⟨by simp, step 0 hi (by linarith only [hx, hla])⟩
    | succ i ih =>
      obtain ⟨lower,upper⟩ := ih (by omega)
      obtain ⟨lo,up⟩ := abs_le.mp (hs i hi)
      refine ⟨?_,step _ hi (by linarith only [upper,up,hu,hla])⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [lower,lo]
  obtain ⟨h,h'⟩ := inv n le_rfl
  exact (add_le_add_left h _).trans h'

/-- Certificate returned by the actual entry test. Every feasible
playback from this position must stop inside this very callback. -/
theorem shortEntry_forces_stop {u x : ℝ} {la block k : ℕ} {held : List (ℕ × ℕ)}
    (hu : u < 1) (h : shortEntry u m d la block k held x) :
    let n := restartHorizon m d block k
    0 < n ∧ k % block + n < block ∧ n * m < d ∧
    ∀ y : ℕ → ℝ, y 0 = x → (∀ i < n, |y (i+1) - y i - 1| ≤ u) →
      ¬ ∀ i ≤ n, candPlayableK la held (y i) := by
  intro n
  let e := heldEdge held (AlgScalar.floorNat x)
  simp only [shortEntry, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hl,hn⟩,hp⟩,he⟩,hx⟩,hy⟩ := h
  have hleft : n ≤ block - (k % block + 1) := by
    unfold n restartHorizon
    split
    · exact min_le_left ..
    · exact le_rfl
  change 0 < n at hn
  refine ⟨hn,by omega,of_decide_eq_true hp,?_⟩
  intro y h0 hs hw
  have hxe : x ≤ (e : ℝ) := of_decide_eq_true hx
  have hlt : (e : ℝ) < x + n * (1-u) + la := of_decide_eq_true hy
  have hle := barrier hl hu (h0.le.trans hxe) he hw hs
  rw [h0] at hle
  exact hlt.not_ge hle

/-- Backward price at a slot with a forced mute j places ahead.
Earlier closures can only increase this lower bound. -/
theorem premium_of_stop (hm : 0 ≤ m) (d : ℝ) {k j : ℕ}
    (ht : k+j < N) (hc : closed (k+j)) :
    d - j * m ≤ premium m d closed N k := by
  induction j generalizing k with
  | zero =>
    have hz : N-k = (N-(k+1))+1 := by omega
    simp only [Nat.add_zero] at hc
    simp only [premium,hz,scan,step_eq,hc,↓reduceIte,Nat.cast_zero,zero_mul,sub_zero,le_refl]
  | succ j ih =>
    have hz : N-k = (N-(k+1))+1 := by omega
    have h := ih (k := k+1) (by omega) (by rwa [show k+1+j = k+j.succ by omega])
    unfold premium at h ⊢
    rw [hz,scan]
    simp only [step_eq,Nat.cast_succ,add_mul,one_mul]
    split
    · exact sub_le_self _ (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hm) hm)
    · exact le_trans (by linarith only [h]) (le_max_right _ _)

/-- Service regret for an entry from silence. Any continuation that uses
this position and the current cache has strictly positive entry regret.
The comparison covers a horizon containing the certified stop. -/
theorem rejectedEntry_regret {u x : ℝ} {la block k : ℕ} {held : List (ℕ × ℕ)}
    (hm : 0 ≤ m) (hu : u < 1) (h : shortEntry u m d la block k held x)
    (y : ℕ → ℝ) (h0 : y 0 = x)
    (ht : k + restartHorizon m d block k < N)
    (hs : ∀ i < restartHorizon m d block k, |y (i+1) - y i - 1| ≤ u)
    (hw : ∀ i ≤ restartHorizon m d block k, closed (k+i) = false → candPlayableK la held (y i))
    (ho : closed k = false) :
    let v := premium m d closed N (k+1)
    let excess := d - restartHorizon m d block k * m
    0 < excess ∧ excess ≤ regret m d false false true v ∧
      regret m d false false false v = 0 := by
  intro v excess
  obtain ⟨_,_,hp,hstop⟩ := shortEntry_forces_stop hu h
  have hmiss := hstop y h0 hs
  push Not at hmiss
  obtain ⟨i,hi,hn⟩ := hmiss
  have hc : closed (k+i) = true := by
    cases he : closed (k+i)
    · exact absurd (hw i hi he) hn
    · rfl
  cases i with
  | zero => exact (hn (hw 0 hi ho)).elim
  | succ j =>
    rw [show k+j.succ = k+1+j by omega] at hc
    have hv : d - j*m ≤ v := premium_of_stop closed N hm d (by omega) hc
    have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) hm
    rw [Nat.cast_succ,add_mul,one_mul] at hmul
    have he : excess ≤ v-m := by unfold excess; linarith only [hv,hmul]
    have hp' : 0 < excess := sub_pos.mpr hp
    simp only [regret_open,Bool.false_eq_true,↓reduceIte]
    exact ⟨hp',he.trans (le_max_right ..),max_eq_left (by linarith only [he,hp'])⟩

theorem regret_closed (m d : ℝ) (x : Bool) (v : ℝ) :
    regret m d true x false v = 0 := by simp only [regret,charge,step_eq,Bool.false_eq_true,
      ↓reduceIte,add_zero,sub_self]

theorem regret_nonneg (hm : 0 ≤ m) {v : ℝ} (hv : v ≤ d)
    {z x y : Bool} (hy : z → y = false) : 0 ≤ regret m d z x y v := by
  cases z with
  | true => rw [hy rfl,regret_closed]
  | false =>
    rw [regret_open]
    split_ifs <;> first | exact le_rfl | exact le_max_left .. | linarith only [hm,hv]

/-- One unit of absolute forecast error costs at most one unit of loss,
and only on an open slot entered muted. No independence is required. -/
theorem action_regret (m d : ℝ) (z x : Bool) (v a : ℝ) :
    regret m d z x (gapAction m z x a) v ≤ if z || x then 0 else |a-v| := by
  cases z with
  | true => exact (regret_closed m d x v).le
  | false =>
    rw [regret_open]
    cases x with
    | true => exact le_rfl
    | false =>
      change (if decide (a ≤ m) then max 0 (v-m) else max 0 (m-v)) ≤ |a-v|
      split
      · rename_i h
        exact max_le (abs_nonneg _) ((sub_le_sub_left (of_decide_eq_true h) _).trans
          (by rw [abs_sub_comm]; exact le_abs_self _))
      · rename_i h
        exact max_le (abs_nonneg _) ((sub_le_sub_right (le_of_not_ge
          (of_decide_eq_false (Bool.eq_false_iff.mpr h))) _).trans (le_abs_self _))

theorem balance (m d : ℝ) (x : ℕ → Bool) (hx : x 0 = false) :
    paid m d N x - optimum m d closed N =
      ∑ k ∈ range N, regret m d (closed k) (x k) (x (k+1)) (premium m d closed N (k+1)) := by
  let V (k : ℕ) := (scan m d closed k (N-k)).1 + if x k then premium m d closed N k else 0
  have h0 : V 0 = optimum m d closed N := by simp only [V,hx,Bool.false_eq_true,
    ↓reduceIte,add_zero,Nat.sub_zero,optimum]
  have hn : V N = 0 := by simp [V,premium,scan]
  have h : ∀ k ∈ range N,
      regret m d (closed k) (x k) (x (k+1)) (premium m d closed N (k+1)) =
        charge m d (x k) (x (k+1)) + (V (k+1) - V k) := by
    intro k hk
    have hk' : N-k = N-(k+1)+1 := by have := mem_range.mp hk; omega
    simp only [V, premium, hk', scan, regret]
    ring
  rw [sum_congr rfl h,sum_add_distrib,sum_range_sub,hn,h0,zero_sub,← sub_eq_add_neg]
  rfl

/-- Reopen only price deferrals entered from physical silence. All
other receiver constraints stay in place along the observed history.
This mask gives a comparison for this receiver, never an oracle floor. -/
def reopen (x wait : ℕ → Bool) (k : ℕ) : Bool :=
  !(x (k+1) || (!x k && wait k))

/-- If the reopened history itself has a forced mute inside the priced
window, deferring cannot cost anything in the binary Bellman problem.
Otherwise allow one missed slot for a changed continuation. -/
def waitCost (closed : ℕ → Bool) (N n k : ℕ) (m : ℝ) : ℝ :=
  if ∃ i < n, k+1+i < N ∧ closed (k+1+i) then 0 else m

theorem waitCost_bounds (closed : ℕ → Bool) (N n k : ℕ)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hp : n*m < d) :
    max 0 (m - premium m d closed N (k+1)) ≤ waitCost closed N n k m ∧
      waitCost closed N n k m ≤ m := by
  unfold waitCost
  split
  · rename_i h
    obtain ⟨i,hi,ht,hc⟩ := h
    have hv := premium_of_stop closed N hm d ht hc
    have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) hm
    rw [Nat.cast_succ,add_mul,one_mul] at hmul
    exact ⟨max_le le_rfl (by linarith only [hv,hmul,hp]), hm⟩
  · exact ⟨max_le hm (sub_le_self _ (premium_mem closed N hm hd _).1),le_rfl⟩

/-- Above the reopened value, pay only for short accepted starts
and for a possible change of continuation after a deferred start. -/
def entryCosts (m d : ℝ) (N block : ℕ) (x wait : ℕ → Bool) : ℝ :=
  ∑ k ∈ range N, if x k then 0 else
    if x (k+1) then max 0 (premium m d (reopen x wait) N (k+1) - m)
    else if wait k then waitCost (reopen x wait) N (restartHorizon m d block k) k m else 0

theorem paid_le_entries (block : ℕ) (x wait : ℕ → Bool)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : x 0 = false)
    (hp : ∀ k, wait k → (restartHorizon m d block k : ℝ) * m < d) :
    paid m d N x - optimum m d (reopen x wait) N ≤ entryCosts m d N block x wait := by
  rw [balance _ _ _ _ _ hx,entryCosts]
  refine sum_le_sum fun k _ => ?_
  cases hv : x k <;> cases hy : x (k+1) <;> cases hw : wait k <;>
    simp only [reopen,hv,hy,hw,Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,
      Bool.false_or,Bool.true_or,regret_open,regret_closed,Bool.false_eq_true,↓reduceIte,le_refl]
  exact (waitCost_bounds (reopen x wait) N _ k hm hd (hp k hw)).1

/-- The whole approximation error is confined to the charged waits.
There is no per-start or per-step allowance for a run that actually played. -/
def waitAllowance (m d : ℝ) (N block : ℕ) (x wait : ℕ → Bool) : ℝ :=
  ∑ k ∈ range N, if x k || x (k+1) || !wait k then 0 else
    waitCost (reopen x wait) N (restartHorizon m d block k) k m

theorem entries_le_paid (m d : ℝ) (block : ℕ) (x wait : ℕ → Bool) (hx : x 0 = false) :
    entryCosts m d N block x wait ≤
      paid m d N x - optimum m d (reopen x wait) N + waitAllowance m d N block x wait := by
  rw [balance _ _ _ _ _ hx,entryCosts,waitAllowance,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  cases hv : x k <;> cases hy : x (k+1) <;> cases hw : wait k <;>
    simp only [reopen,hv,hy,hw,Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,
      Bool.false_or,Bool.true_or,regret_open,regret_closed,Bool.false_eq_true,↓reduceIte,add_zero,le_refl]
  exact le_add_of_nonneg_left (le_max_left ..)

theorem optimum_le (hm : 0 ≤ m) (hd : 0 ≤ d) {x : ℕ → Bool} (hx : feasible closed N x) :
    optimum m d closed N ≤ paid m d N x := by
  rw [← sub_nonneg,balance closed N m d x hx.1]
  exact sum_nonneg fun k hk => regret_nonneg hm (premium_mem closed N hm hd _).2
    (hx.2 k (mem_range.mp hk))

/-- One bit of playback state in addition to the continuation forecast. -/
def run (m : ℝ) (a : ℕ → ℝ) : ℕ → Bool
  | 0 => false
  | k+1 => gapAction m (closed k) (run m a k) (a k)

theorem run_feasible (m : ℝ) (a : ℕ → ℝ) : feasible closed N (run closed m a) := by
  refine ⟨rfl,fun k _ h => ?_⟩
  simp only [run,gapAction,h,Bool.not_true,Bool.false_and]

theorem run_loss_le (m d : ℝ) (a : ℕ → ℝ) :
    paid m d N (run closed m a) - optimum m d closed N ≤
      ∑ k ∈ range N, if closed k || run closed m a k then 0
        else |a k - premium m d closed N (k+1)| := by
  rw [balance closed N m d _ rfl]
  exact sum_le_sum fun k _ => action_regret m d (closed k) (run closed m a k) _ (a k)

/-- The perfect-information value is attained in the binary relaxation. -/
theorem isLeast (hm : 0 ≤ m) (hd : 0 ≤ d) :
    IsLeast (paid m d N '' {x | feasible closed N x}) (optimum m d closed N) := by
  let a := fun k => premium m d closed N (k+1)
  have h := run_feasible closed N m a
  refine ⟨⟨_, h, le_antisymm ?_ (optimum_le closed N hm hd h)⟩, ?_⟩
  · apply sub_nonpos.mp
    simpa only [a,sub_self,abs_zero,ite_self,sum_const_zero] using run_loss_le closed N m d a
  · rintro _ ⟨x,hx,rfl⟩
    exact optimum_le closed N hm hd hx

theorem optimum_mono (hm : 0 ≤ m) (hd : 0 ≤ d) {a b : ℕ → Bool}
    (hab : ∀ k, a k → b k) : optimum m d a N ≤ optimum m d b N := by
  obtain ⟨x,hx,he⟩ := (isLeast b N hm hd).1
  rw [← he]
  exact optimum_le a N hm hd ⟨hx.1,fun k hk h => hx.2 k hk (hab k h)⟩

/-- If the receiver plays every available sample, the only excess
in this relaxation is starting a run that ends too soon. A lone play
before closure costs at most (d-m)⁺. Longer runs reduce that amount. -/
def shortRuns (m d : ℝ) (x : ℕ → Bool) : ℝ :=
  ∑ k ∈ range N, if closed k || x k then 0 else
    max 0 (premium m d closed N (k+1) - m)

theorem paid_eq (m d : ℝ) {x : ℕ → Bool} (hx : x 0 = false)
    (h : ∀ k, x (k+1) = !closed k) :
    paid m d N x = optimum m d closed N + shortRuns closed N m d x := by
  rw [add_comm,← sub_eq_iff_eq_add,balance closed N m d x hx]
  refine sum_congr rfl fun k _ => ?_
  rw [h]
  cases hz : closed k
  · rw [regret_open]
    cases x k <;> rfl
  · exact regret_closed ..

theorem shortRuns_zero (hm : 0 ≤ m) (hd : 0 ≤ d) (h : d ≤ m) (x : ℕ → Bool) :
    shortRuns closed N m d x = 0 := by
  refine sum_eq_zero fun k _ => ?_
  rw [max_eq_left (sub_nonpos.mpr ((premium_mem closed N hm hd (k+1)).2.trans h)),ite_self]

def state (f : ℕ → Option ℝ) : ℕ → Bool
  | 0 => false
  | k+1 => (f k).isSome

def stop (x : ℕ → Bool) (k : ℕ) : ℝ := if x k && !x (k+1) then 1 else 0

def skips (f : ℕ → Option ℝ) : ℝ :=
  ∑ k ∈ range N, if (f k).isSome then (missedAt f k : ℝ) else 0

private theorem stop_le (f : ℕ → Option ℝ) (k : ℕ) :
    stop (state f) (k+1) ≤ (discontinuityAt f k : ℝ) := by
  unfold stop
  split
  · rename_i h
    have hp := Bool.and_eq_true_iff.mp h
    have hz : f (k+1) = none := by simpa [state] using hp.2
    have hc : ¬PlaysContinuously f k := by
      rintro ⟨_,_,_,he,_⟩
      rw [hz] at he
      contradiction
    rw [discontinuityAt,ite_eq_left ⟨hp.1,hc⟩,Nat.cast_one]
  · exact Nat.cast_nonneg _

private theorem charge_eq (m d : ℝ) (f : ℕ → Option ℝ) (k : ℕ) :
    charge m d (state f k) (state f (k+1)) +
      m * (if (f k).isSome then (missedAt f k : ℝ) else 0) =
        m * missedAt f k + d * stop (state f) k := by
  cases h : f k with
  | none =>
    rw [missedAt_of_none h]
    have hz : state f (k+1) = false := by simp [state,h]
    cases he : state f k <;> simp [charge,stop,hz,he]
  | some v => simp [charge,stop,state,h]

/-- Shift the break to the slot where the gap begins. Only the last
priced break can cross the right edge of the scoring interval. -/
private theorem shift (m d : ℝ) (f : ℕ → Option ℝ) :
    paid m d N (state f) + m * skips N f + d * stop (state f) N =
      m * (∑ k ∈ range N, (missedAt f k : ℝ)) +
      d * (∑ k ∈ range N, stop (state f) (k+1)) := by
  have h := sum_congr (s₁ := range N) rfl fun k _ => charge_eq m d f k
  simp only [sum_add_distrib,← mul_sum] at h
  have hz : (∑ k ∈ range N, stop (state f) k) + stop (state f) N =
      ∑ k ∈ range N, stop (state f) (k+1) := by
    rw [← sum_range_succ,sum_range_succ']
    simp [stop,state]
  unfold paid skips
  rw [h,add_assoc,← mul_add,hz]

def bill (m d : ℝ) (f : ℕ → Option ℝ) : ℝ :=
  m * (∑ k ∈ range N, (missedAt f k : ℝ)) +
  d * (∑ k ∈ range N, (discontinuityAt f k : ℝ))

theorem optimum_le_bill (hm : 0 ≤ m) (hd : 0 ≤ d) {f : ℕ → Option ℝ}
    (hf : ∀ k, closed k → f k = none) :
    optimum m d closed N ≤ bill N m d f := by
  have hx : feasible closed N (state f) :=
    ⟨rfl,fun k _ h => by rw [state,hf k h]; rfl⟩
  have hs : 0 ≤ skips N f := sum_nonneg fun _ _ => by split <;> positivity
  have he : 0 ≤ stop (state f) N := by unfold stop; split <;> norm_num
  refine (optimum_le closed N hm hd hx).trans ?_
  refine le_trans ((le_add_of_nonneg_right (mul_nonneg hm hs)).trans
    (le_add_of_nonneg_right (mul_nonneg hd he))) ?_
  rw [shift]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => stop_le f k) hd)

end Gap

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn

/-- A compulsory mute includes equality at the device callback. -/
def callbackClosed (d : PlaybackDevice) (k : ℕ) : Bool :=
  decide (d.out k ≤ d.asked (d.blockOf k))

omit pop in
theorem callbackClosed_none {M : Type} (τ : CodedSolution H R M)
    (w : World H R) (r : Fin R) (k : ℕ) (h : callbackClosed (w.speaker r) k) :
    τ.plays w la r k = none :=
  τ.plays_eq_none_of_out_le w la ((w.speaker r).mem_blockOf k) (of_decide_eq_true h)

def callbackValue (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (Gap.optimum c.missed c.discontinuities (callbackClosed ((W p).speaker r))
      (speakerSampleCount dep p r T))

def serviceCost (w : World H R) (f : Fin R → ℕ → Option ℝ) (T : Time) : ℝ≥0∞ :=
  c.missed * w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T +
  c.discontinuities * w.accruedOutputs (fun r k => (discontinuityAt (f r) k : ℝ≥0∞)) T

theorem serviceCost_eq (T : Time) (p : UnifiedSpace H R) (f : Fin R → ℕ → Option ℝ) :
    serviceCost c (W p) f T = (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
      (Gap.bill (speakerSampleCount dep p r T) c.missed c.discontinuities (f r)) := by
  have ho := unifiedWorld_output_exists dep p T
  rw [serviceCost, World.accruedOutputs_eq_sum _ _ ho, World.accruedOutputs_eq_sum _ _ ho,
    mul_left_comm, mul_left_comm (c.discontinuities : ℝ≥0∞), ← mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  unfold Gap.bill
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_mul c.discontinuities.coe_nonneg]
  simp only [ENNReal.ofReal_coe_nnreal,← Nat.cast_sum, ENNReal.ofReal_natCast]
  rfl

/-- This part is common to all network policies. It does not require
a speed constraint or any success assumption on the live receiver. -/
theorem callbackValue_le {M : Type} (τ : CodedSolution H R M) (T : Time) (p : UnifiedSpace H R) :
    callbackValue dep c T p ≤ serviceCost c (W p) (τ.plays (W p) la) T := by
  rw [serviceCost_eq]
  exact mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal
    (Gap.optimum_le_bill _ _ c.missed.coe_nonneg c.discontinuities.coe_nonneg
      (callbackClosed_none la τ (W p) r))) _

variable [Fintype H]

/-- Waiting to the next callback loses at most the remaining miss
price in the binary service comparison. The price test requires that
even this amount fit inside the regret of playing a one-slot run. -/
def refreshCovers (m d : ℝ) (block k : ℕ) : Prop :=
  m < d ∧ ((block - k % block + 1 : ℕ) : ℝ) * m ≤ d

omit pop in
private theorem rejected_start {m d u x : ℝ} {block k la : ℕ} {held : List (ℕ × ℕ)}
    {last : Option (PlayMemory ℝ)} {raw : ℝ → Bool}
    (hb : raw x) (hno : ¬entryGuard u m d la block held raw k last x) :
    shortEntry u m d la block k held x ∨ refreshCovers m d block k := by
  by_cases hs : shortEntry u m d la block k held x
  · exact Or.inl hs
  have hd : m < d := by
    by_contra h
    have h' : AlgScalar.lt m d = false := decide_eq_false h
    exact hno (by simp only [entryGuard,hb,h',Bool.not_false,Bool.or_true,Bool.true_or,
      Bool.true_and])
  have hw : waitForRefresh m d block k last := by
    by_contra h
    exact hno (by simp only [entryGuard,hb,Bool.eq_false_iff.mpr h,Bool.eq_false_iff.mpr hs,
      Bool.not_false,Bool.or_true,Bool.true_and])
  refine Or.inr ⟨hd,?_⟩
  cases last with
  | none => cases hw
  | some a =>
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hw).2

omit pop in
/-- A deferral is a concrete candidate accepted by the original cache
and timing tests and rejected by the price test, after both retries. -/
private theorem deferred_candidate {u m d target : ℝ} {la block k : ℕ}
    {held : List (ℕ × ℕ)} {last : Option (PlayMemory ℝ)} {ctrl : Playout ℝ}
    {cache delivered raw : ℝ → Bool}
    (h : candidateFailure u ctrl target last k cache delivered
      (entryGuard u m d la block held raw k last) raw = some .deferred) :
    ∃ x, availablePosition u ctrl target last k raw = some x ∧
      raw x ∧ (shortEntry u m d la block k held x ∨ refreshCovers m d block k) := by
  let g := entryGuard u m d la block held raw k last
  have hs : ∀ x, g x → raw x := fun _ hx => (Bool.and_eq_true_iff.mp hx).1
  unfold candidateFailure at h
  split at h
  · split at h
    · cases h
    · rename_i hn
      by_cases ht : (availablePosition u ctrl target last k raw).isSome = true
      · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ht
        have hb := playSampleStep_guard_true (u := u) (ctrl := ctrl) raw target last k hx
        refine ⟨x,hx,hb,rejected_start (last := last) hb ?_⟩
        intro hg
        exact hn (Bool.or_eq_true_iff.mpr (Or.inr
          ((availablePosition_spec u ctrl target last k raw g hs).2 x hx hg)))
      · rw [ite_eq_right ht] at h
        split at h <;> cases h
  · split_ifs at h <;> cases h

/-- The cache belongs to the exact request that produced the decision.
Neither the price test nor this certificate sees any later arrival. -/
def requestCache (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : List (ℕ × ℕ) :=
  let b := ((W p).speaker r).blockOf k
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  (tightHostStateAt dep la c kn (W p) la (dep.host r) n).held

def deferred (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  decide (outputCheck dep la c hk p r k = .fresh (some .deferred))

theorem deferred_test (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (h : deferred dep la c hk p r k) :
    let held := requestCache dep la c hk p r k
    let block := (AlgConfig.ofDeployment dep).outBlock r
    ∃ x, candPlayableK (max 1 (la : ℕ)) held x ∧
      (shortEntry kn.speedBound (c.missed : ℝ) c.discontinuities (max 1 (la : ℕ)) block k held x ∨
        refreshCovers c.missed c.discontinuities block k) := by
  intro held block
  have ht := of_decide_eq_true h
  unfold outputCheck checkRequested at ht
  dsimp only at ht
  split at ht
  · unfold checkBlock at ht
    split at ht
    · simp only [InputCheck.fresh.injEq, freshMuteAt] at ht
      split at ht
      · split at ht
        · cases ht
        · unfold guardedAt at ht
          obtain ⟨x,_,hx,hs⟩ := deferred_candidate ht
          exact ⟨x,(Bool.and_eq_true_iff.mp hx).1,hs⟩
      · cases ht
    · cases ht
  · cases ht

/-- Both restart rules meet the price condition in the Bellman wait
allowance. Only the cache barrier certifies a forced stop. A wait for
refresh can miss otherwise playable samples, including the final slot. -/
theorem deferred_certificate (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (h : deferred dep la c hk p r k) :
    let held := requestCache dep la c hk p r k
    let block := (AlgConfig.ofDeployment dep).outBlock r
    let n := restartHorizon (c.missed : ℝ) c.discontinuities block k
    n * (c.missed : ℝ) < c.discontinuities ∧
      (refreshCovers c.missed c.discontinuities block k ∨
        (0 < n ∧ k % block + n < block ∧
        ∃ x, candPlayableK (max 1 (la : ℕ)) held x ∧
          ∀ y : ℕ → ℝ, y 0 = x → (∀ i < n, |y (i+1) - y i - 1| ≤ kn.speedBound) →
            ¬ ∀ i ≤ n, candPlayableK (max 1 (la : ℕ)) held (y i))) := by
  intro held block n
  obtain ⟨x,hx,hs|hw⟩ := deferred_test dep la c hk p r k h
  · obtain ⟨hn,hb,hp,hy⟩ := Gap.shortEntry_forces_stop hk.speedBound_lt_one hs
    exact ⟨hp,Or.inr ⟨hn,hb,x,hx,hy⟩⟩
  · refine ⟨?_,Or.inl hw⟩
    have hn : n ≤ block - (k % block + 1) := by
      unfold n restartHorizon
      split
      · exact min_le_left ..
      · exact le_rfl
    rcases c.missed.coe_nonneg.eq_or_lt with he|hm
    · simpa only [← he,mul_zero] using hw.1
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr
      (show n < block - k % block + 1 by omega)) hm) hw.2

def receiverClosed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  decide ((outputCheck dep la c hk p r k).minimum = 1)

theorem receiverClosed_iff (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    receiverClosed dep la c hk p r k ↔ (S).plays (W p) la r k = none := by
  simp only [receiverClosed,InputCheck.mute_eq (outputCheck_agrees dep la c hk p r k),
    decide_eq_true_eq]
  split <;> simp_all only [Nat.zero_ne_one]

/-- Value lost by imposing the implemented receiver's actual rejections
on top of compulsory callback silence. Includes unreceived audio, clock
admission, feedback and timing guards. It is not all recoverable. -/
def opportunityLoss (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  Gap.optimum c.missed c.discontinuities (receiverClosed dep la c hk p r) K -
  Gap.optimum c.missed c.discontinuities (callbackClosed ((W p).speaker r)) K

theorem opportunityLoss_nonneg (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    0 ≤ opportunityLoss dep la c hk p r K :=
  sub_nonneg.mpr (Gap.optimum_mono K c.missed.coe_nonneg c.discontinuities.coe_nonneg
    (fun k h => (receiverClosed_iff dep la c hk p r k).mpr
      (callbackClosed_none la (S) (W p) r k h)))

/-- Exact local-to-global identity at each output horizon. The last term
is bounded by one break price per speaker regardless of horizon. -/
theorem receiver_service_eq (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let f := (S).plays (W p) la r
    let x := Gap.state f
    Gap.bill K c.missed c.discontinuities f =
      Gap.optimum c.missed c.discontinuities (callbackClosed ((W p).speaker r)) K +
      opportunityLoss dep la c hk p r K +
      Gap.shortRuns (receiverClosed dep la c hk p r) K c.missed c.discontinuities x +
      c.missed * Gap.skips K f + c.discontinuities * Gap.stop x K := by
  intro f x
  have hx (k : ℕ) : x (k+1) = !receiverClosed dep la c hk p r k := by
    change (f k).isSome = _
    have he := receiverClosed_iff dep la c hk p r k
    change _ ↔ f k = none at he
    cases ht : f k <;> simp_all
  have hs (k : ℕ) : (discontinuityAt f k : ℝ) = Gap.stop x (k+1) := by
    unfold f
    rw [unifiedTightSolution_discontinuityAt_eq_some_none dep la c hk]
    simp [Gap.stop,x,Gap.state,f,Option.isSome_iff_ne_none]
  unfold Gap.bill
  simp_rw [hs]
  rw [← Gap.shift, Gap.paid_eq _ _ _ _ (x := x) rfl hx]
  unfold opportunityLoss
  ring

/-- The rate keeps the actual missed samples, including skipped
frames at restarts. Subtract only the compulsory binary cost. -/
def serviceExcess (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  serviceCost c (W p) ((S).plays (W p) la) T - callbackValue dep c T p

def serviceExcessRate : ℝ≥0∞ :=
  longRun fun T => ∫⁻ p, serviceExcess dep la c (kn := kn) T p ∂unifiedMeasure

omit [Fintype H] in
private theorem callbackClosed_set (r : Fin R) (k : ℕ) :
    MeasurableSet {p : UnifiedSpace H R | callbackClosed ((W p).speaker r) k} := by
    have hw := Adaptive.Unified.unifiedWorld_measurableWorld dep
    have ha : Measurable fun p : UnifiedSpace H R =>
        ((W p).speaker r).asked (((W p).speaker r).blockOf k) := by
      refine Measurable.find (f := fun b p => ((W p).speaker r).asked b)
        (p := fun b p => k ∈ ((W p).speaker r).block b) (hw.asked r) ?_
        (fun p => ((W p).speaker r).exists_block k)
      intro b
      let B := dep.devBlockSize (some (dep.device r))
      exact MeasurableSet.const (k ∈ List.range' (b*B) ((b+1)*B-b*B))
    simp only [callbackClosed,decide_eq_true_eq]
    exact measurableSet_le (hw.out r k) ha

omit [Fintype H] in
private theorem scan_measurable (r : Fin R) (k n : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      Gap.scan c.missed c.discontinuities (callbackClosed ((W p).speaker r)) k n := by
    induction n generalizing k with
    | zero => exact measurable_const
    | succ n ih =>
      have hf := (ih (k+1)).fst
      have hg := (ih (k+1)).snd
      simp only [Gap.scan, Gap.step_eq]
      have hstep : Measurable (fun p : UnifiedSpace H R =>
          let a := (Gap.scan c.missed c.discontinuities
            (callbackClosed ((W p).speaker r)) (k+1) n).2
          if callbackClosed ((W p).speaker r) k then ((c.missed : ℝ),(c.discontinuities : ℝ))
          else (min (c.missed : ℝ) a,max 0 (a-c.missed))) :=
        Measurable.ite (callbackClosed_set dep r k) (measurable_const.prodMk measurable_const)
          ((measurable_const.min hg).prodMk (measurable_const.max (hg.sub measurable_const)))
      exact (hstep.fst.add hf).prodMk hstep.snd

omit [Fintype H] in
private theorem measurable_callbackValue (T : Time) :
    Measurable (callbackValue dep c T) := by
  have hw := Adaptive.Unified.unifiedWorld_measurableWorld dep
  refine measurable_const.mul (Finset.measurable_sum _ fun r _ => Measurable.ennreal_ofReal ?_)
  let gate := fun p : UnifiedSpace H R => callbackClosed ((W p).speaker r)
  exact Measurable.find (f := fun n p => Gap.optimum c.missed c.discontinuities (gate p) n)
    (p := fun n p => T ≤ ((W p).speaker r).out n) (fun n => (scan_measurable dep c r 0 n).fst)
    (fun n => measurableSet_le measurable_const (hw.out r n)) (fun p => exists_out_ge dep p r T)

theorem serviceExcess_measurable (T : Time) :
    Measurable (serviceExcess dep la c (kn := kn) T) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have h := Adaptive.Unified.measurable_accruedCost_of_world
    (Adaptive.Unified.unifiedWorld_measurableWorld dep)
    (unifiedTightSolution_codedMeasurable dep la c kn) la
    { c with sync := 0, latency := 0, tracking := 0, roughness := 0 } T
  simp only [World.accruedCost,ENNReal.coe_zero,zero_mul,zero_add] at h
  exact h.sub (measurable_callbackValue dep c T)

/-- The three recurring terms above the callback value. -/
def receiverLossAt (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let f := (S).plays (W p) la r
  opportunityLoss dep la c hk p r K +
    Gap.shortRuns (receiverClosed dep la c hk p r) K c.missed c.discontinuities (Gap.state f) +
    c.missed * Gap.skips K f

def receiverLossPrefix (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (receiverLossAt dep la c hk p r (speakerSampleCount dep p r T))

omit [Fintype H] in
private theorem callback_nonneg (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    0 ≤ Gap.optimum c.missed c.discontinuities (callbackClosed ((W p).speaker r)) K := by
  obtain ⟨x,_,h⟩ := (Gap.isLeast (callbackClosed ((W p).speaker r)) K
    c.missed.coe_nonneg c.discontinuities.coe_nonneg).1
  rw [← h]
  exact sum_nonneg fun k _ => by unfold Gap.charge; split_ifs <;> positivity

private theorem receiverLossAt_nonneg (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    0 ≤ receiverLossAt dep la c hk p r K := by
  refine add_nonneg (add_nonneg (opportunityLoss_nonneg dep la c hk p r K)
    (sum_nonneg fun _ _ => ?_)) (mul_nonneg c.missed.coe_nonneg (sum_nonneg fun _ _ => ?_))
  · split
    · exact le_rfl
    · exact le_max_left ..
  · split <;> positivity

theorem serviceExcess_bounds (T : Time) (p : UnifiedSpace H R) :
    receiverLossPrefix dep la c hk T p ≤ serviceExcess dep la c (kn := kn) T p ∧
    serviceExcess dep la c (kn := kn) T p ≤ receiverLossPrefix dep la c hk T p + c.discontinuities := by
  let K r := speakerSampleCount dep p r T
  let stop r := Gap.stop (Gap.state ((S).plays (W p) la r)) (K r)
  let exit := (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal ((c.discontinuities : ℝ) * stop r)
  have he : exit ≤ c.discontinuities := by
    have h (r) : ENNReal.ofReal ((c.discontinuities : ℝ) * stop r) ≤ c.discontinuities := by
      unfold stop Gap.stop
      split <;> simp
    refine (mul_le_mul_right (sum_le_sum fun r _ => h r) _).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    exact (mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans_eq (one_mul _)
  have hf : callbackValue dep c T p ≠ ⊤ := by
    by_cases hr : R = 0
    · subst R
      simp [callbackValue]
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hr))
        (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  have hb : serviceCost c (W p) ((S).plays (W p) la) T =
      receiverLossPrefix dep la c hk T p + exit + callbackValue dep c T p := by
    rw [serviceCost_eq]
    unfold receiverLossPrefix exit callbackValue
    rw [← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun r _ => ?_)
    have hs : 0 ≤ (c.discontinuities : ℝ) * stop r :=
      mul_nonneg c.discontinuities.coe_nonneg (by unfold stop Gap.stop; split <;> norm_num)
    rw [← ENNReal.ofReal_add (receiverLossAt_nonneg dep la c hk p r _) hs,
      ← ENNReal.ofReal_add (add_nonneg (receiverLossAt_nonneg dep la c hk p r _) hs)
        (callback_nonneg dep c p r _), receiver_service_eq dep la c hk]
    congr 1
    unfold receiverLossAt stop K
    ring
  rw [serviceExcess,hb,ENNReal.add_sub_cancel_right hf]
  exact ⟨le_add_right le_rfl,add_le_add le_rfl he⟩

omit [Fintype H] [DecidableEq H] pop in
/-- A finite one-off cost is free in the full-prior long-run rate. -/
theorem rate_le_of_prefix {f g : Time → UnifiedSpace H R → ℝ≥0∞}
    {e : ℝ≥0∞} (he : e ≠ ⊤) (h : ∀ t p, f t p ≤ g t p + e) :
    (longRun fun t => ∫⁻ p, f t p ∂unifiedMeasure) ≤
    (longRun fun t => ∫⁻ p, g t p ∂unifiedMeasure) := by
  have hz : longRun (fun _ => e) = 0 := by
    unfold longRun
    simpa only [ENNReal.div_top] using (ENNReal.Tendsto.const_div
      ENNReal.tendsto_ofReal_atTop (Or.inr he)).limsup_eq
  refine le_trans ?_ ((Adaptive.Unified.longRun_add_le
    (fun t => ∫⁻ p, g t p ∂unifiedMeasure) (fun _ => e)).trans_eq (by rw [hz,add_zero]))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  exact (lintegral_mono (h t)).trans_eq (by
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one])

/-- The boundary costs at most one break price, even after averaging
over the entire prior. Its rate vanishes for every weight vector. -/
theorem serviceExcessRate_eq :
    serviceExcessRate dep la c (kn := kn) =
      longRun fun T => ∫⁻ p, receiverLossPrefix dep la c hk T p ∂unifiedMeasure := by
  apply le_antisymm
  · exact rate_le_of_prefix ENNReal.coe_ne_top fun t p =>
      (serviceExcess_bounds dep la c hk t p).2
  · exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
      (lintegral_mono fun p => (serviceExcess_bounds dep la c hk t p).1) _)

/-- Debit above the compulsory callbacks. Separate the opportunity
cost before pricing, the accepted short runs, the price of waiting
and the actual skips. The comparison follows the same history, so
we allow the future after a deferral to change. -/
def entryService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let f := (S).plays (W p) la r
  let x := Gap.state f
  let wait := deferred dep la c hk p r
  let block := (AlgConfig.ofDeployment dep).outBlock r
  let m := (c.missed : ℝ)
  let d := (c.discontinuities : ℝ)
  Gap.optimum m d (Gap.reopen x wait) K -
    Gap.optimum m d (callbackClosed ((W p).speaker r)) K +
    Gap.entryCosts m d K block x wait + m * Gap.skips K f

def waitWidth (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  Gap.waitAllowance c.missed c.discontinuities K ((AlgConfig.ofDeployment dep).outBlock r)
    (Gap.state ((S).plays (W p) la r)) (deferred dep la c hk p r)

theorem entryService_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let actual := receiverLossAt dep la c hk p r K
    entryService dep la c hk p r K ∈ Set.Icc actual (actual + waitWidth dep la c hk p r K) := by
  let f := (S).plays (W p) la r
  let x := Gap.state f
  let wait := deferred dep la c hk p r
  let block := (AlgConfig.ofDeployment dep).outBlock r
  let m := (c.missed : ℝ)
  let d := (c.discontinuities : ℝ)
  let closed := receiverClosed dep la c hk p r
  have he : Gap.paid m d K x = Gap.optimum m d closed K + Gap.shortRuns closed K m d x := by
    refine Gap.paid_eq _ _ _ _ rfl fun k => ?_
    have h := receiverClosed_iff dep la c hk p r k
    change closed k ↔ f k = none at h
    change (f k).isSome = !closed k
    cases hy : f k <;> simp_all
  have hb := Gap.paid_le_entries K block x wait c.missed.coe_nonneg
    c.discontinuities.coe_nonneg rfl (fun k h =>
      (deferred_certificate dep la c hk p r k h).1)
  have ha := Gap.entries_le_paid K m d block x wait rfl
  rw [he] at hb ha
  let floor := Gap.optimum m d (callbackClosed ((W p).speaker r)) K
  let actual := Gap.optimum m d closed K - floor + Gap.shortRuns closed K m d x + m * Gap.skips K f
  change Gap.optimum m d (Gap.reopen x wait) K - floor +
      Gap.entryCosts m d K block x wait + m * Gap.skips K f ∈
    Set.Icc actual (actual + Gap.waitAllowance m d K block x wait)
  unfold actual
  constructor
  · linarith only [hb]
  · linarith only [ha]

def entryPrefix (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (entryService dep la c hk p r (speakerSampleCount dep p r t))

def entryServiceRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, entryPrefix dep la c hk t p ∂unifiedMeasure

/-- No charge per decision or per callback is added when passing to
the long run. The single possible end break is handled by
`serviceExcessRate_eq`. -/
theorem serviceExcessRate_le_entries :
    serviceExcessRate dep la c (kn := kn) ≤ entryServiceRate dep la c hk := by
  rw [serviceExcessRate_eq dep la c hk]
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal
      (entryService_bounds dep la c hk p r (speakerSampleCount dep p r t)).1) _) _)

/-- Excess charged to output k. The future contributes only the
compulsory-callback premium, between zero and one break price. -/
def slotLoss (T : Time) (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) : ℝ :=
  let K := speakerSampleCount dep p r T
  let gate := callbackClosed ((W p).speaker r)
  let x := Gap.state ((S).plays (W p) la r)
  if k < K then Gap.regret c.missed c.discontinuities (gate k) (x k) (x (k+1))
    (Gap.premium c.missed c.discontinuities gate K (k+1))
  else 0

omit [Fintype H] in
/-- In the absence of an imminent compulsory gap, starting a gap
costs m+d and extending it costs m. Waiting for an already imminent
closure has a different price. This formula also covers d > m. -/
theorem slotLoss_eq (T : Time) (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) :
    let K := speakerSampleCount dep p r T
    let gate := callbackClosed ((W p).speaker r)
    let v := Gap.premium c.missed c.discontinuities gate K (k+1)
    let x := Gap.state ((S).plays (W p) la r)
    let m : ℝ := c.missed
    let d : ℝ := c.discontinuities
    slotLoss dep la c (kn := kn) T r k p =
      if k < K ∧ gate k = false then
        if x k then (if x (k+1) then 0 else m+d-v)
        else (if x (k+1) then max 0 (v-m) else max 0 (m-v))
      else 0 := by
  intro K gate v x m d
  change (if k < K then Gap.regret m d (gate k) (x k) (x (k+1)) v else 0) = _
  cases h : gate k with
  | false => simp only [and_true,Gap.regret_open]
  | true =>
    have hy : x (k+1) = false := by
      unfold x
      rw [Gap.state,callbackClosed_none la (S) (W p) r k h]
      rfl
    simp only [hy,Gap.regret_closed,ite_self,Bool.true_eq_false,and_false,↓reduceIte]

omit [Fintype H] in
theorem slotLoss_mem (T : Time) (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) :
    slotLoss dep la c (kn := kn) T r k p ∈
      Set.Icc 0 ((c.missed : ℝ) + c.discontinuities) := by
  have hv := Gap.premium_mem (callbackClosed ((W p).speaker r))
    (speakerSampleCount dep p r T) c.missed.coe_nonneg c.discontinuities.coe_nonneg (k+1)
  rw [slotLoss_eq]
  have hm := c.missed.coe_nonneg
  have hd := c.discontinuities.coe_nonneg
  simp only [Set.mem_Icc]
  split_ifs <;> constructor <;> first
    | exact le_max_left ..
    | apply max_le <;> linarith only [hv.1,hv.2,hm,hd]
    | linarith only [hv.1,hv.2,hm,hd]

open scoped Unisono.Spec.Streaming.RunMeasurable Unisono.Solutions.Adaptive in
theorem state_true (r : Fin R) (k : ℕ) :
    MeasurableSet {p | Gap.state ((S).plays (W p) la r) k} := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  obtain ⟨a,g,ha,_,h⟩ := Adaptive.Unified.measurable_codedPlays_of_world
    (Adaptive.Unified.unifiedWorld_measurableWorld dep)
    (unifiedTightSolution_codedMeasurable dep la c kn) la
  cases k with
  | zero => simp [Gap.state]
  | succ k =>
    convert ha r k using 1
    ext p
    simp only [Set.mem_ofPred_eq,Gap.state,h,Streaming.playsSG]
    split <;> simp_all

omit [Fintype H] in
/-- Common inputs to the service error and the signed comparison
of commands. The stop function can truncate the feedback horizon. -/
theorem slotFeedback_measurable (T : Time) (r : Fin R) (k : ℕ) (stop : ℕ → ℕ) :
    MeasurableSet {p : UnifiedSpace H R | k < speakerSampleCount dep p r T ∧
      callbackClosed ((W p).speaker r) k = false} ∧
    Measurable (fun p => Gap.premium c.missed c.discontinuities
      (callbackClosed ((W p).speaker r)) (stop (speakerSampleCount dep p r T)) (k+1)) := by
  let gate := fun p : UnifiedSpace H R => callbackClosed ((W p).speaker r)
  let val := fun (n : ℕ) p => Gap.premium c.missed c.discontinuities (gate p) n (k+1)
  have hv (n : ℕ) : Measurable (val n) := (scan_measurable dep c r (k+1) (n-(k+1))).snd
  have hw := Adaptive.Unified.unifiedWorld_measurableWorld dep
  have hnext : Measurable fun p => val (stop (speakerSampleCount dep p r T)) p :=
    Measurable.find (f := fun n => val (stop n)) (p := fun n p => T ≤ ((W p).speaker r).out n)
      (fun n => hv (stop n))
      (fun n => measurableSet_le measurable_const (hw.out r n)) (fun p => exists_out_ge dep p r T)
  have hn : Measurable fun p => speakerSampleCount dep p r T :=
    measurable_find (p := fun p n => T ≤ ((W p).speaker r).out n)
      (fun p => exists_out_ge dep p r T) (fun n => measurableSet_le measurable_const (hw.out r n))
  have hz : MeasurableSet {p : UnifiedSpace H R | gate p k = false} := by
    simpa only [gate,Set.compl_ofPred,Bool.not_eq_true] using (callbackClosed_set dep r k).compl
  exact ⟨(measurableSet_lt (measurable_const (a := k)) hn).inter hz,hnext⟩

omit [Fintype H] in
theorem slotInputs_measurable (T : Time) (r : Fin R) (k : ℕ) :
    MeasurableSet {p : UnifiedSpace H R | k < speakerSampleCount dep p r T ∧
      callbackClosed ((W p).speaker r) k = false} ∧
    Measurable (fun p => Gap.premium c.missed c.discontinuities
      (callbackClosed ((W p).speaker r)) (speakerSampleCount dep p r T) (k+1)) :=
  slotFeedback_measurable dep c T r k id

private theorem slotLoss_measurable (T : Time) (r : Fin R) (k : ℕ) :
    Measurable (slotLoss dep la c (kn := kn) T r k) := by
  simp only [show slotLoss dep la c (kn := kn) T r k = _ from
    funext (slotLoss_eq dep la c (kn := kn) T r k)]
  have hs := state_true dep la c (kn := kn) r
  obtain ⟨hgate,hnext⟩ := slotInputs_measurable dep c T r k
  exact Measurable.ite hgate
    (Measurable.ite (hs k) (Measurable.ite (hs (k+1)) measurable_const
      (measurable_const.sub hnext)) (Measurable.ite (hs (k+1))
        (measurable_const.max (hnext.sub measurable_const))
        (measurable_const.max (measurable_const.sub hnext)))) measurable_const

theorem slotLoss_memLp (T : Time) (r : Fin R) (k : ℕ) :
    MemLp (slotLoss dep la c (kn := kn) T r k) 2 unifiedMeasure := by
  have hm := slotLoss_measurable dep la c (kn := kn) T r k
  exact MemLp.of_bound hm.aestronglyMeasurable ((c.missed : ℝ)+c.discontinuities)
    (Eventually.of_forall fun p => by
      have h := slotLoss_mem dep la c (kn := kn) T r k p
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2)

theorem receiverLossAt_eq_slots (T : Time) (p : UnifiedSpace H R) (r : Fin R) :
    let K := speakerSampleCount dep p r T
    let f := (S).plays (W p) la r
    receiverLossAt dep la c hk p r K =
      (∑ k ∈ range K, slotLoss dep la c (kn := kn) T r k p) + c.missed * Gap.skips K f := by
  intro K f
  let x := Gap.state f
  let gate := callbackClosed ((W p).speaker r)
  have h := Gap.balance gate K c.missed c.discontinuities x rfl
  have hx (k : ℕ) : x (k+1) = !receiverClosed dep la c hk p r k := by
    change (f k).isSome = _
    have he := receiverClosed_iff dep la c hk p r k
    change _ ↔ f k = none at he
    cases ht : f k <;> simp_all
  rw [Gap.paid_eq _ _ _ _ (x := x) rfl hx] at h
  refine congrArg (· + (c.missed : ℝ) * Gap.skips K f) ?_
  unfold opportunityLoss
  rw [sub_add_eq_add_sub]
  refine h.trans (sum_congr rfl fun k hk' => ?_)
  exact (ite_eq_left (mem_range.mp hk')).symm

/-- Skips beyond the silent slots already paid for. -/
def skipPrefix (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal ((c.missed : ℝ) *
    Gap.skips (speakerSampleCount dep p r T) ((S).plays (W p) la r))

/-- Sum signed mean prediction errors only after converting everything
to actual output slots. No deterministic bound on device startup or
interchange of the infinite horizon and an expectation is needed. -/
theorem receiverLossPrefix_integral (T : Time) :
    (∫⁻ p, receiverLossPrefix dep la c hk T p ∂unifiedMeasure) =
      (R : ℝ≥0∞)⁻¹ * (∑ r, ∑' k, ENNReal.ofReal
        (∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure)) +
      ∫⁻ p, skipPrefix dep la c (kn := kn) T p ∂unifiedMeasure := by
  let f := slotLoss dep la c (kn := kn) T
  let q := fun r k p => ENNReal.ofReal (f r k p)
  have hq (r k) : Measurable (q r k) := (slotLoss_measurable dep la c T r k).ennreal_ofReal
  have hs : Measurable fun p => ∑ r, ∑' k, q r k p :=
    Finset.measurable_sum _ fun r _ => Measurable.tsum (L := .unconditional ℕ) (hq r)
  have he (p) : receiverLossPrefix dep la c hk T p =
      (R : ℝ≥0∞)⁻¹ * (∑ r, ∑' k, q r k p) + skipPrefix dep la c (kn := kn) T p := by
    rw [receiverLossPrefix,skipPrefix,← mul_add,← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun r _ => ?_)
    let K := speakerSampleCount dep p r T
    have h0 (k : ℕ) : 0 ≤ f r k p := (slotLoss_mem dep la c (kn := kn) T r k p).1
    have hx (k : ℕ) (h : k ∉ range K) : q r k p = 0 := by
      unfold q f slotLoss
      rw [ite_eq_right (show ¬ k < K from mt mem_range.mpr h),ENNReal.ofReal_zero]
    rw [receiverLossAt_eq_slots,tsum_eq_sum hx]
    have hn : 0 ≤ Gap.skips K ((S).plays (W p) la r) :=
      sum_nonneg fun _ _ => by split <;> positivity
    rw [ENNReal.ofReal_add (sum_nonneg fun k _ => h0 k)
      (mul_nonneg c.missed.coe_nonneg hn),ENNReal.ofReal_sum_of_nonneg (fun k _ => h0 k)]
  have hs' : Measurable fun p => (R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, q r k p := measurable_const.mul hs
  rw [lintegral_congr he,lintegral_add_left hs',
    lintegral_const_mul _ hs,lintegral_finsetSum _ (fun r _ => Measurable.tsum (L := .unconditional ℕ) (hq r))]
  refine congrArg (· + _) (congrArg _ (sum_congr rfl fun r _ => ?_))
  rw [lintegral_tsum fun k => (hq r k).aemeasurable]
  exact tsum_congr fun k => (ofReal_integral_eq_lintegral_ofReal
    ((slotLoss_memLp dep la c (kn := kn) T r k).integrable (by norm_num))
    (Eventually.of_forall fun p => (slotLoss_mem dep la c (kn := kn) T r k p).1)).symm

/-! ## Price of unavailable audio

Value the delivery failures holding the other rejections fixed. A run
can introduce one break when it starts, or remove one when it ends.
There is no per-block interruption fee inside the run. -/

namespace Gap

def previous (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k+1 => p k

def occurrences (N : ℕ) (p : ℕ → Bool) : ℝ :=
  ∑ k ∈ range N, if p k then (1 : ℝ) else 0

def withoutDelivery (closed missing : ℕ → Bool) (k : ℕ) : Bool :=
  closed k && !missing k

def deliveryUpper (m d : ℝ) (closed missing : ℕ → Bool) (N : ℕ) : ℝ :=
  deliveryPrice m d (occurrences N missing)
    (occurrences N fun k => previous (fun i => !closed i) k && missing k) 0

def deliveryLower (m d : ℝ) (missing : ℕ → Bool) (N : ℕ) : ℝ :=
  max 0 (deliveryPrice m d (occurrences N missing) 0
    (occurrences N fun k => previous missing k && !missing k))

variable {m d : ℝ} (closed missing : ℕ → Bool) (N : ℕ)

omit pop in
private theorem mask_charge (hm : 0 ≤ m) (hd : 0 ≤ d) (x y prev hole start : Bool)
    (hp : (x && !prev) → start) :
    charge m d (x && !prev) (y && !hole) - charge m d x y ≤
      m * (if hole then 1 else 0) + d * (if start && hole then 1 else 0) := by
  cases hole
  · cases y <;> cases x <;> cases prev <;> simp [charge,hd]
  · have h : 0 ≤ charge m d x y := by unfold charge; split_ifs <;> positivity
    refine (sub_le_self _ h).trans ?_
    simp only [Bool.not_true, Bool.and_false, Bool.and_true, charge,
      Bool.false_eq_true, ↓reduceIte, mul_one]
    cases he : x && !prev
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      split <;> linarith only [hd]
    · simp only [hp he, ↓reduceIte, mul_one, le_refl]

omit pop in
private theorem fill_charge (hd : 0 ≤ d) (x y prev hole : Bool) (hy : hole → y = false) :
    m * (if hole then 1 else 0) - d * (if prev && !hole then 1 else 0) ≤
      charge m d x y - charge m d (x || prev) (y || hole) := by
  cases hole
  · cases prev <;> cases x <;> cases y <;> simp [charge,hd]
  · rw [hy rfl]
    cases x <;> simp [charge,hd]

omit pop in
/-- Mask exactly the failed windows in an optimal schedule for the
other obstacles. A new break requires the preceding slot to be open
even in the fully restricted schedule. -/
theorem delivery_le (hm : 0 ≤ m) (hd : 0 ≤ d) :
    optimum m d closed N - optimum m d (withoutDelivery closed missing) N ≤
      deliveryUpper m d closed missing N := by
  obtain ⟨x,hx,he⟩ := (isLeast (withoutDelivery closed missing) N hm hd).1
  change feasible (withoutDelivery closed missing) N x at hx
  let y (k : ℕ) := x k && !previous missing k
  have hy : feasible closed N y := by
    refine ⟨by simp [y,hx.1],fun k hk h => ?_⟩
    cases ha : missing k
    · have hz := hx.2 k hk (by simp [withoutDelivery,h,ha])
      simp [y,hz]
    · simp [y,previous,ha]
  rw [← he]
  refine (sub_le_sub (optimum_le closed N hm hd hy) le_rfl).trans ?_
  change paid m d N y - paid m d N x ≤ m * occurrences N missing +
    d * (occurrences N (fun k => previous (fun i => !closed i) k && missing k) - 0)
  rw [sub_zero,paid,paid,← sum_sub_distrib,occurrences,occurrences,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k hk => mask_charge hm hd (x k) (x (k+1))
    (previous missing k) (missing k) (previous (fun i => !closed i) k) ?_
  cases k with
  | zero => simp [hx.1]
  | succ i =>
    intro h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    have hi : i < N := Nat.lt_of_succ_lt (mem_range.mp hk)
    cases hc : closed i
    · simp only [previous,hc,Bool.not_false]
    have ht := hx.2 i hi (by simp only [withoutDelivery,hc,Bool.true_and]; exact h₂)
    exact absurd h₁ (by simp [ht])

omit pop in
/-- Fill each delivery run in an optimal restricted schedule. At most
one break at the run's right edge can offset the missed-slot price. -/
theorem le_delivery (hm : 0 ≤ m) (hd : 0 ≤ d) (sub : ∀ k, missing k → closed k) :
    deliveryLower m d missing N ≤
      optimum m d closed N - optimum m d (withoutDelivery closed missing) N := by
  refine max_le (sub_nonneg.mpr (optimum_mono N hm hd (fun k h =>
    (Bool.and_eq_true_iff.mp h).1))) ?_
  obtain ⟨x,hx,he⟩ := (isLeast closed N hm hd).1
  change feasible closed N x at hx
  let y (k : ℕ) := x k || previous missing k
  have hy : feasible (withoutDelivery closed missing) N y := by
    refine ⟨by simp [y,previous,hx.1],fun k hk h => ?_⟩
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    simp only [y,previous,hx.2 k hk h₁,Bool.false_or]
    simpa only [Bool.not_eq_true'] using h₂
  rw [← he]
  refine le_trans ?_ (sub_le_sub le_rfl (optimum_le _ N hm hd hy))
  change m * occurrences N missing +
    d * (0 - occurrences N (fun k => previous missing k && !missing k)) ≤
    paid m d N x - paid m d N y
  rw [zero_sub,mul_neg,← sub_eq_add_neg,paid,paid,← sum_sub_distrib,
    occurrences,occurrences,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun k hk => fill_charge hd (x k) (x (k+1))
    (previous missing k) (missing k) fun h => hx.2 k (mem_range.mp hk) (sub k h)

end Gap

/-- For a network speaker use the receipt of the requested blocks
at the commanded grid deadline, with the actual early and slack
adjustments. Local and remote equality at the callback differ. -/
def missingWindow (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  if dep.host r = dep.sender then decide ((outputCheck dep la c hk p r k).delivery = 1)
  else
    let s := outputService dep la c hk p r k
    decide (s.gridMiss + s.early - s.slack = 1)

theorem missingWindow_iff (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    missingWindow dep la c hk p r k ↔
      outputCheck dep la c hk p r k = .fresh (some .delivery) := by
  have h (a : InputCheck) : a.delivery = 1 ↔ a = .fresh (some .delivery) := by
    cases a with
    | fresh q => simp [InputCheck.delivery]
    | _ => decide
  unfold missingWindow
  split
  · exact decide_eq_true_iff.trans (h _)
  next hr =>
    dsimp only
    rw [← outputService_remote_eq dep la c hk p r k hr]
    exact decide_eq_true_iff.trans (h _)

private theorem missingWindow_closed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (h : missingWindow dep la c hk p r k) : receiverClosed dep la c hk p r k := by
  rw [receiverClosed, (missingWindow_iff dep la c hk p r k).mp h]
  rfl

omit [Fintype H] pop in
/-- On the old side of the boundary the candidate is too late. At the
boundary and on its new side it is too early. This excludes *every*
position, including retries, regardless of cache and velocity. -/
theorem switchGuardGap_rejects (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (r : Fin R) (orig : ℝ) (k ref : ℕ) (read targetLatency : ℝ)
    (hr : 0 < cfg.rate) (hc : st.capRef = some (ref,read,targetLatency))
    (hx : switchGuardGap cfg p h st r orig k = true) (x : ℝ) :
    stepAskedGuard cfg p h st r orig ref read k x = false := by
  let old := sMax s0 (sMin (assocGet st.prevLevels r s0) p.knobs.maxLat)
  let next := sMax s0 (sMin (assocGet st.levels r s0) p.knobs.maxLat)
  let gate := p.knobs.lqrGateFrac * p.syncErrGate
  let sp := stepAskedSyncPair cfg h st orig
  let out := sp.1 + sp.2 * (k * (1 / cfg.rate))
  let age := fun y : ℝ => out - (read + (y - ref) * (1 / cfg.rate))
  let sw : ℝ := st.switchFrame
  simp only [switchGuardGap,hc,Bool.and_eq_true] at hx
  have h₁ : old + gate < age sw := of_decide_eq_true hx.1
  have h₂ : age sw < next - gate := of_decide_eq_true hx.2
  have ha : Antitone age := fun _ _ he => sub_le_sub_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub he le_rfl)
      (one_div_nonneg.mpr hr.le))) _
  apply Bool.eq_false_iff.mpr
  intro hg
  simp only [stepAskedGuard,Bool.and_eq_true] at hg
  have ht : |age x - (if AlgScalar.lt x sw then old else next)| ≤ gate :=
    of_decide_eq_true hg.2.1.1.2
  split at ht
  next hl =>
    have hle := ha (le_of_lt (show x < sw from of_decide_eq_true hl))
    linarith only [hle,h₁,(abs_le.mp ht).2]
  next hl =>
    have hle := ha (le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr hl) : ¬x < sw))
    linarith only [hle,h₂,(abs_le.mp ht).1]

omit [Fintype H] pop in
private theorem switchGuardGap_mute (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (orig : ℝ) (k : ℕ)
    (hr : 0 < cfg.rate) (hx : switchGuardGap cfg p h st r orig k = true)
    (delivered : ℝ → Bool) (last : Option (PlayMemory ℝ)) :
    (InputCheck.fresh (freshMuteAt cfg p h st now r orig delivered last k)).minimum = 1 := by
  unfold freshMuteAt
  split
  · cases hc : st.capRef with
    | none => rfl
    | some val =>
      obtain ⟨ref, read, targetLatency⟩ := val
      let guard := guardedAt cfg p h st r orig ref read k last
      let target := stepAskedTarget cfg p h st r orig ref read k
      have raw := switchGuardGap_rejects cfg p h st r orig k ref read targetLatency hr hc hx
      have hg (x : ℝ) : guard x = false := by
        simp only [guard, guardedAt, entryGuard, raw x, Bool.false_and]
      have hn : availablePosition p.knobs.speedBound p.playout target last k guard = none := by
        unfold availablePosition
        cases he : (playSampleStep p.knobs.speedBound p.playout guard target last k).2 with
        | none => rfl
        | some x =>
          have hp := playSampleStep_guard_true guard target last k he
          exact absurd hp (Bool.eq_false_iff.mp (hg x))
      change (InputCheck.fresh (candidateFailure p.knobs.speedBound p.playout target last k
        (candPlayableK p.lookahead st.held) delivered guard (stepAskedGuard cfg p h st r orig ref read k))).minimum = 1
      unfold candidateFailure
      split
      · rename_i x _
        rw [hn,show guard x = false from hg x]
        rfl
      · split_ifs <;> rfl
  · rfl

/-- Use the inputs available at the receiver's request. A late callback
or a stale clock is accounted for separately. No delivery event or actual
play is used to predict this rejection. -/
def switchWindow (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  let w := W p
  let d := w.speaker r
  let b := d.blockOf k
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  let h := dep.host r
  let cfg := AlgConfig.ofDeployment dep
  let params := tightParamsOfDeployment dep la c kn
  let st := tightHostStateAt dep la c kn w la h n
  let now := (w.clock h).read (d.asked b)
  let orig := stepAskedOrig1 cfg params st now r (d.block b) (d.reported b)
  decide (d.asked b < d.out k) && syncIsFresh cfg params.knobs h st now &&
    switchGuardGap cfg params h st r orig k

theorem switchWindow_closed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (h : switchWindow dep la c hk p r k) : receiverClosed dep la c hk p r k := by
  simp only [switchWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold receiverClosed outputCheck checkRequested
  dsimp only
  rw [ite_eq_left h.1.1, checkBlock, ite_eq_left h.1.2]
  apply decide_eq_true
  exact switchGuardGap_mute _ _ _ _ _ _ _ _ dep.rate_pos h.2 _ _

omit [Fintype H] [DecidableEq H] pop in
private theorem reachable_start {u x : ℝ} {ctrl : Playout ℝ} {k : ℕ}
    {last : Option (PlayMemory ℝ)} {raw : ℝ → Bool}
    (hn : 0 ≤ x) (hr : ∀ a, last = some a → k ≠ a.1+1 ∧ a.2.1 + (1+u) ≤ x)
    (hg : raw x) : (playSampleStep u ctrl raw x last k).2.isSome := by
  cases last with
  | none =>
    have ht : ¬AlgScalar.lt x s0 = true := fun h => (not_lt_of_ge hn) (of_decide_eq_true h)
    simp only [playSampleStep,ite_eq_right ht,ite_eq_left hg,Option.isSome_some]
  | some a =>
    obtain ⟨hgap,hlo⟩ := hr a rfl
    exact (playSampleStep_resume_iff u ctrl x raw a.1 k a.2.1 a.2.2 hgap).mpr
      (Or.inr (Or.inl (by rw [max_eq_right hn,max_eq_right hlo]; exact hg)))

omit [Fintype H] [DecidableEq H] pop in
private theorem ready_or_wait {u target : ℝ} {ctrl : Playout ℝ} {k : ℕ}
    {last : Option (PlayMemory ℝ)} {cache delivered guard raw : ℝ → Bool}
    (h : (playSampleStep u ctrl raw target last k).2.isSome) (hc : ∀ x, raw x → cache x) :
    let why := candidateFailure u ctrl target last k cache delivered guard raw
    why = none ∨ why = some .deferred := by
  have h₁ := (availablePosition_spec u ctrl target last k cache raw hc).1 h
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h₁
  change (availablePosition u ctrl target last k raw).isSome = true at h
  simp only [candidateFailure,hx,h,ite_true]
  split <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- At a reachable buffered restart, a closure in the Bellman comparison
can only occur during a rise larger than the gate. A price deferral is
already reopened and charged separately by 'entryCosts'. -/
theorem scheduledEntry_closed (p : UnifiedSpace H R) (r : Fin R) (k ref : ℕ) (read tgt : ℝ) :
    let w := W p
    let d := w.speaker r
    let b := d.blockOf k
    let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let h := dep.host r
    let st := tightHostStateAt dep la c kn w la h n
    let now := (w.clock h).read (d.asked b)
    let orig := stepAskedOrig1 cfg tp st now r (d.block b) (d.reported b)
    let last := previousProposal cfg tp h st r orig (d.first b) k
    let sp := stepAskedSyncPair cfg h st orig
    let out := sp.1 + sp.2 * (k * (1 / cfg.rate))
    let old := max 0 (min (assocGet st.prevLevels r 0) kn.maxLat)
    let new := max 0 (min (assocGet st.levels r 0) kn.maxLat)
    let x := stepAskedTarget cfg tp h st r orig ref read k
    let age := out - (read + (st.switchFrame - (ref : ℝ)) * (1 / cfg.rate))
    let gate := kn.lqrGateFrac * tp.syncErrGate
    let played := Gap.state ((S).plays w la r)
    d.asked b < d.out k → syncIsFresh cfg tp.knobs h st now → stepAskedFenceOk cfg tp h st now →
    st.capRef = some (ref, read, tgt) → played k = false →
    st.switchFrame ≤ x + (levelSwitchCooldown cfg tp.knobs : ℝ) → candPlayableK tp.lookahead st.held x →
    |(ref : ℝ) - x| ≤ (kn.maxLat + kn.lqrClampDur + cfg.capBufDur) * cfg.rate →
    (∀ a, last = some a → k ≠ a.1+1 ∧ a.2.1 + (1+kn.speedBound) ≤ x) →
    Gap.reopen played (deferred dep la c hk p r) k →
    gate < new - old ∧ age ∈ Set.Ico old new ∧
      (switchWindow dep la c hk p r k ∨ age ≤ old + gate ∨ new - gate ≤ age) := by
  intro w d b n cfg tp h st now orig last sp out old new x age gate played ht hs hf hc hm hx hw hd hr hclosed
  have hbad : ¬(age < old ∨ new ≤ age ∨ new - old ≤ gate) := by
    intro hg
    have hraw := (stepAskedGuard_target_iff cfg tp h st r orig ref read k dep.rate_pos
      hk.maxLat_pos.le hk.lqrClampDur_pos.le
      (mul_nonneg hk.lqrGateFrac_pos.le (tightParams_syncErrGate_nonneg dep la c hk))).mpr
        ⟨hw,hg,hd,hx⟩
    have hn : 0 ≤ x := by
      by_contra! hneg
      have hh : AlgScalar.lt x s0 = true := decide_eq_true hneg
      simp only [candPlayableK,hh,ite_true,Bool.false_eq_true] at hw
    have hentry := reachable_start (ctrl := tp.playout)
      hn hr hraw
    have ho : outputCheck dep la c hk p r k = .fresh none ∨ deferred dep la c hk p r k := by
      rw [deferred,decide_eq_true_eq]
      unfold outputCheck checkRequested
      dsimp only
      rw [ite_eq_left ht,checkBlock,ite_eq_left hs]
      dsimp only
      rw [freshMuteAt,ite_eq_left hf,hc]
      simp only [InputCheck.fresh.injEq]
      apply ready_or_wait hentry
      exact fun _ hguard => (Bool.and_eq_true_iff.mp hguard).1
    have hp : played (k+1) || deferred dep la c hk p r k :=
      Bool.or_eq_true_iff.mpr (ho.imp_left (outputCheck_agrees dep la c hk p r k).mp)
    simp only [Gap.reopen,hm,Bool.not_false,Bool.true_and,hp,Bool.not_true,Bool.false_eq_true] at hclosed
  obtain ⟨ho,hn,hg⟩ := not_or.mp hbad |>.imp_right not_or.mp
  refine ⟨lt_of_not_ge hg,⟨le_of_not_gt ho,lt_of_not_ge hn⟩,?_⟩
  by_cases hlo : age ≤ old + gate
  · exact Or.inr (Or.inl hlo)
  by_cases hhi : new - gate ≤ age
  · exact Or.inr (Or.inr hhi)
  left
  simp only [switchWindow,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨ht,hs⟩,?_⟩
  change switchGuardGap cfg tp h st r orig k = true
  simp only [switchGuardGap,hc,Bool.and_eq_true]
  exact ⟨decide_eq_true (lt_of_not_ge hlo),decide_eq_true (lt_of_not_ge hhi)⟩

/-- The two accounts describe the same trajectory. Including the
switch interval removes more rejections from the unpriced remainder.
The union prevents paying twice for a missing block during a refill. -/
def serviceWindow (withSwitch : Bool) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  missingWindow dep la c hk p r k || (withSwitch && switchWindow dep la c hk p r k)

theorem serviceWindow_closed (withSwitch : Bool) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (h : serviceWindow dep la c hk withSwitch p r k) : receiverClosed dep la c hk p r k :=
  (Bool.or_eq_true_iff.mp h).elim (missingWindow_closed dep la c hk p r k)
    (fun hx => switchWindow_closed dep la c hk p r k (Bool.and_eq_true_iff.mp hx).2)

section WindowService
variable (withSwitch : Bool)

/-- All other rejections, including every compulsory mute. The value
is computed on this trace only. Changing delivery would generally
change future requests and the other rejections too. -/
def otherOpportunity (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  Gap.optimum c.missed c.discontinuities
    (Gap.withoutDelivery (receiverClosed dep la c hk p r) (serviceWindow dep la c hk withSwitch p r)) K -
  Gap.optimum c.missed c.discontinuities (callbackClosed ((W p).speaker r)) K

theorem otherOpportunity_nonneg (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    0 ≤ otherOpportunity dep la c hk withSwitch p r K := by
  apply sub_nonneg.mpr
  refine Gap.optimum_mono K c.missed.coe_nonneg c.discontinuities.coe_nonneg ?_
  intro k h
  have hx : outputCheck dep la c hk p r k = .late := by
    unfold outputCheck checkRequested
    dsimp only
    exact ite_eq_right (not_lt.mpr (of_decide_eq_true h))
  have hd : missingWindow dep la c hk p r k = false := by
    rw [Bool.eq_false_iff,ne_eq,missingWindow_iff,hx]
    nofun
  have hs : switchWindow dep la c hk p r k = false := by
    have hn : ¬ ((W p).speaker r).asked (((W p).speaker r).blockOf k) < ((W p).speaker r).out k :=
      not_lt.mpr (of_decide_eq_true h)
    simp only [switchWindow, decide_eq_false hn, Bool.false_and]
  rw [Gap.withoutDelivery,serviceWindow,hd,hs,Bool.and_false,receiverClosed,hx]
  rfl

/-- The identified component of opportunity loss lies between two
run prices. Both depend on the joint pattern of rejections. -/
theorem deliveryOpportunity_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let miss := serviceWindow dep la c hk withSwitch p r
    let closed := receiverClosed dep la c hk p r
    let other := otherOpportunity dep la c hk withSwitch p r K
    opportunityLoss dep la c hk p r K ∈ Set.Icc
      (other + Gap.deliveryLower c.missed c.discontinuities miss K)
      (other + Gap.deliveryUpper c.missed c.discontinuities closed miss K) := by
  intro miss closed other
  have lo := Gap.le_delivery closed miss K c.missed.coe_nonneg c.discontinuities.coe_nonneg
    (serviceWindow_closed dep la c hk withSwitch p r)
  have hi := Gap.delivery_le closed miss K c.missed.coe_nonneg c.discontinuities.coe_nonneg
  dsimp only [other,otherOpportunity,miss,closed,opportunityLoss] at *
  exact ⟨by linarith only [lo],by linarith only [hi]⟩


/-- Substitute the identified rejections and their run boundaries. Keep the costs of short islands of playback
and skipped source frames at their implemented values. -/
def deliveryService (upper : Bool) (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let f := (S).plays (W p) la r
  let miss := serviceWindow dep la c hk withSwitch p r
  let closed := receiverClosed dep la c hk p r
  let cost := if upper then Gap.deliveryUpper c.missed c.discontinuities closed miss K
    else Gap.deliveryLower c.missed c.discontinuities miss K
  otherOpportunity dep la c hk withSwitch p r K + cost +
    Gap.shortRuns closed K c.missed c.discontinuities (Gap.state f) +
    c.missed * Gap.skips K f

theorem deliveryService_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    receiverLossAt dep la c hk p r K ∈ Set.Icc
      (deliveryService dep la c hk withSwitch false p r K) (deliveryService dep la c hk withSwitch true p r K) := by
  obtain ⟨h₁,h₂⟩ := deliveryOpportunity_bounds dep la c hk withSwitch p r K
  exact ⟨add_le_add (add_le_add h₁ le_rfl) le_rfl,add_le_add (add_le_add h₂ le_rfl) le_rfl⟩

/-- The approximation pays at most one break per entry and one per
exit, independently of the length of the missing interval. -/
theorem deliveryService_width (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let miss := serviceWindow dep la c hk withSwitch p r
    let openBefore := Gap.previous (fun i => !receiverClosed dep la c hk p r i)
    let entries := Gap.occurrences K fun k => openBefore k && miss k
    let exits := Gap.occurrences K fun k => Gap.previous miss k && !miss k
    deliveryService dep la c hk withSwitch true p r K - deliveryService dep la c hk withSwitch false p r K ≤
      (c.discontinuities : ℝ) * (entries + exits) := by
  intro miss openBefore entries exits
  simp only [deliveryService, Bool.false_eq_true, ↓reduceIte, add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub]
  let count := Gap.occurrences K miss
  change (c.missed : ℝ)*count + c.discontinuities*(entries-0) -
    max 0 ((c.missed : ℝ)*count + c.discontinuities*(0-exits)) ≤ _
  exact (sub_le_sub le_rfl (le_max_right ..)).trans_eq (by ring)

def deliveryServiceRate (upper : Bool) : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (deliveryService dep la c hk withSwitch upper p r (speakerSampleCount dep p r t)) ∂unifiedMeasure

/-- The same bounds hold for the service term in the full prior
comparison. Keep the joint charges inside the time limit. -/
theorem serviceExcessRate_delivery :
    serviceExcessRate dep la c (kn := kn) ∈ Set.Icc
      (deliveryServiceRate dep la c hk withSwitch false) (deliveryServiceRate dep la c hk withSwitch true) := by
  rw [serviceExcessRate_eq dep la c hk]
  constructor
  · exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
      (lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ =>
        ENNReal.ofReal_le_ofReal (deliveryService_bounds dep la c hk withSwitch p r _).1) _) _)
  · exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
      (lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ =>
        ENNReal.ofReal_le_ofReal (deliveryService_bounds dep la c hk withSwitch p r _).2) _) _)

end WindowService

/-- Including the gaps never increases the residual opportunity cost.
The removed part is still charged by the bounds on the union of runs. -/
theorem otherOpportunity_switch_le (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    otherOpportunity dep la c hk true p r K ≤ otherOpportunity dep la c hk false p r K := by
  refine sub_le_sub (Gap.optimum_mono K c.missed.coe_nonneg c.discontinuities.coe_nonneg ?_) le_rfl
  intro k h
  obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hc,?_⟩
  cases hd : missingWindow dep la c hk p r k
  · simp only [serviceWindow,hd,Bool.false_and,Bool.false_or,Bool.not_false]
  · simp only [serviceWindow,hd,Bool.true_or,Bool.not_true,Bool.false_eq_true] at he

/-! ## Transfer the posted deadline price to requested audio

Use the sender's most recent commitment strictly before each output
request. The receiver can still be using an older command. The difference
between predicted and actual coverage includes that information delay.
There is no restart of the accounting at a new deadline. -/

namespace Gap

omit pop in
private theorem backed_eq (m d B slots n b : ℝ) :
    backedBreaks m d B slots n b =
      min b (min (d/B * min n (slots-n)) (m*(slots-n))) := rfl

omit pop in
private theorem allowance_eq (m d B slots n e q b : ℝ) :
    deliveryAllowance m d B slots n e q b =
      m*n + max (d*e) (backedBreaks m d B slots n b) := by
  let x := backedBreaks m d B slots n b
  change m*q + b + m*(n-q) - (b-x) + max 0 (d*e-x) = m*n + max (d*e) x
  rcases le_total x (d*e) with h | h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left h]
    ring
  rw [max_eq_left (sub_nonpos.mpr h),max_eq_right h]
  ring

omit pop in
/-- Only unused, backed interruption prices survive the transfer.
In particular a correct price needs no allowance for mixing deadlines. -/
theorem deliveryAllowance_error (m d B slots n e q b : ℝ) :
    deliveryAllowance m d B slots n e q b - deliveryPrice m d n e 0 =
      max 0 (backedBreaks m d B slots n b - d*e) := by
  rw [allowance_eq]
  change m*n + max (d*e) _ - (m*n+d*(e-0)) = _
  rw [sub_zero,add_sub_add_left_eq_sub,← max_sub_sub_right,sub_self]

omit pop in
/-- Measured excess above silence is preserved exactly. Neither a bad
forecast nor its cap can create or conceal a service overrun. Skipped
source frames and timing charges still have to be added separately. -/
theorem deliveryAllowance_excess (m d B slots n e q b : ℝ) :
    max 0 (deliveryAllowance m d B slots n e q b - m*slots) =
      max 0 (deliveryPrice m d n e 0 - m*slots) := by
  have h : m*n + backedBreaks m d B slots n b ≤ m*slots := by
    rw [backed_eq]
    refine (add_le_add le_rfl ((min_le_right ..).trans (min_le_right ..))).trans_eq ?_
    ring
  rw [allowance_eq,← max_add_add_left,← max_sub_sub_right,max_left_comm,
    max_eq_left (sub_nonpos.mpr h),max_comm]
  change max 0 (m*n + d*e - m*slots) = max 0 (m*n + d*(e-0) - m*slots)
  rw [sub_zero]

omit pop in
/-- The sender pays the posted price plus just two one-sided errors
when favorable outcomes are discarded. No per-change fee is needed. -/
theorem deliveryAllowance_le {m : ℝ} (hm : 0 ≤ m) (d B slots n e q b : ℝ) :
    deliveryAllowance m d B slots n e q b ≤
      m*q + b + m*max 0 (n-q) + max 0 (d*e-b) := by
  rw [allowance_eq]
  have h₁ := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (n-q)) hm
  have h₂ : max (d*e) (backedBreaks m d B slots n b) ≤ b + max 0 (d*e-b) := by
    refine max_le (sub_le_iff_le_add'.mp (le_max_right ..)) ?_
    exact (min_le_left ..).trans (le_add_of_nonneg_right (le_max_left ..))
  linarith only [h₁,h₂]

omit pop in
private theorem cap_eq {m d B : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hB : 0 ≤ B) :
    transferCap m d B = min (d/B/2) (m * (d/B / (m+d/B))) := by
  let u := d/B
  change (if decide (0 < m+u) then min (u/(1+1)) (m*(u/(m+u))) else 0) =
    min (u/2) (m*(u/(m+u)))
  simp only [decide_eq_true_eq,one_add_one_eq_two]
  split
  · rfl
  · have hu : 0 ≤ u := div_nonneg hd hB
    have hz : u = 0 := by linarith
    simp [hz]

omit pop in
theorem transferCap_bounds {m d B : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hB : 0 ≤ B) :
    transferCap m d B ∈ Set.Icc (0 : ℝ) (d / (2*B)) := by
  rw [cap_eq hm hd hB]
  refine ⟨le_min (by positivity) (by positivity),(min_le_left ..).trans_eq ?_⟩
  ring

omit pop in
/-- Simultaneously use the budgets u*n, u*(slots-n) and m*(slots-n),
where u is the interruption price per frame in a capture block.
Eliminating n gives min(u/2, m*u/(m+u)) per slot. -/
theorem backedBreaks_le {m d B slots n : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hB : 0 ≤ B) (hn : n ∈ Set.Icc (0 : ℝ) slots) (b : ℝ) :
    backedBreaks m d B slots n b ≤ transferCap m d B * slots := by
  let u := d/B
  have hu : 0 ≤ u := div_nonneg hd hB
  let x := backedBreaks m d B slots n b
  have hx : x ≤ min (u*min n (slots-n)) (m*(slots-n)) := min_le_right ..
  have h₁ := hx.trans ((min_le_left ..).trans (mul_le_mul_of_nonneg_left (min_le_left ..) hu))
  have h₂ := hx.trans ((min_le_left ..).trans (mul_le_mul_of_nonneg_left (min_le_right ..) hu))
  have h₃ := hx.trans (min_le_right ..)
  rw [cap_eq hm hd hB,min_mul_of_nonneg _ _ (hn.1.trans hn.2)]
  change x ≤ min (u/2*slots) (m*(u/(m+u))*slots)
  refine le_min (by linarith only [h₁,h₂]) ?_
  rcases (add_nonneg hm hu).eq_or_lt with h | h
  · have hz : u = 0 := by linarith only [hm,hu,h]
    rw [hz,zero_mul] at h₁
    simpa only [hz,zero_div,mul_zero,zero_mul] using h₁
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  apply (le_div_iff₀ h).mpr
  linarith only [mul_le_mul_of_nonneg_left h₁ hm,mul_le_mul_of_nonneg_left h₃ hu]

end Gap

open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

structure IssuedRisk where
  missing : ℝ
  starts : ℝ
  breaks : ℝ
  /-- Price at these same deadlines using only the observed pairs. -/
  reported : ℝ
  /-- Price at these same deadlines without using pairs. -/
  unlinked : ℝ

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "Bsize" => (Nat.cast (AlgConfig.capBlock (AlgConfig.ofDeployment dep)) : ℝ)

/-- Evaluate both the search price and the service estimate from the
same bounded report window at the lower endpoint of the chosen grid cell. -/
def committedRisk (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) (n : ℕ) : IssuedRisk :=
  let s := senderAt dep la c kn (W p) n
  let t := senderAt dep la c kn (W p) (n+1)
  let params := tightParamsOfDeployment dep la c kn
  let stats := decisionStats params s t r
  let g := max 1 kn.latGrid
  let j := gridFloorIdx g kn.maxLat (assocGet t.levels r 0)
  let q := (speakerMissRisk cfg params t.edges r stats).getD j 1
  let L := gridPoint g kn.maxLat j
  let a := linkedPrediction cfg params t.edges r stats j
  ⟨q,entryMass q a / Bsize,issuedBreaks cfg params t.lastTarget L q a / dep.rate,
    issuedBreaks cfg params t.lastTarget L q (linkedShare cfg params r stats j) / dep.rate,
    forecastBreaks cfg params t.lastTarget L q / dep.rate⟩

/-- Zero before the first command. Any missing audio there is charged
in full by the error term. The simulation maintains this recursion
incrementally for the audit only. -/
def latestRisk (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) : ℕ → IssuedRisk
  | 0 => ⟨0,0,0,0,0⟩
  | n+1 =>
    let s := senderAt dep la c kn (W p) n
    let t := senderAt dep la c kn (W p) (n+1)
    if committed s t then committedRisk dep la c kn p r n else latestRisk kn p r n

def requestedRisk (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : IssuedRisk :=
  let b := ((W p).speaker r).blockOf k
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  latestRisk dep la c kn p r n

def issuedTotals (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : IssuedRisk :=
  let x := requestedRisk dep la c hk p r
  ⟨∑ k ∈ range K, (x k).missing, ∑ k ∈ range K, (x k).starts, ∑ k ∈ range K, (x k).breaks,
    ∑ k ∈ range K, (x k).reported, ∑ k ∈ range K, (x k).unlinked⟩

omit pop in
/-- Absolute error of the interruption price per output compared with
the Bellman continuation at risk h. The units are the interruption
weight per block times the entry-mass error. -/
theorem issuedBreaks_bellman {A : Type} {N : ℕ} (params : DerivedParams ℝ)
    (config : AlgConfig A N ℝ) (hr : 0 < config.rate)
    (hm : 0 ≤ params.weights.missed) (hd : 0 ≤ params.weights.discontinuities)
    (t L : ℝ) {q h : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (a : ℝ) :
    let M := forecastMissPrice config params
    let b := missPriceShare config params t L
    let d := breakPriceShare config params
    ∃ v ∈ Set.Icc (0 : ℝ) d,
      v = h * (gapStep b d true v).2 + (1-h) * (gapStep b d false v).2 ∧
      min b v = min b (h*d) ∧
      |issuedBreaks config params t L q a / config.rate - M * ((1-q)*min b v) / config.rate| ≤
        params.weights.discontinuities * (|entryMass q a - (1-q)*h| / (config.capBlock : ℝ)) := by
  intro M b d
  have hm' := mul_nonneg hm hr.le
  have he := mul_nonneg hd (div_nonneg hr.le (Nat.cast_nonneg (α := ℝ) config.capBlock))
  have hp : 0 ≤ M := add_nonneg hm' he
  have hb : 0 ≤ b := (missPriceShare_bounds ..).1
  obtain ⟨v,hv,heq,hmin,hgap⟩ := Gap.entryShare_bellman hb
    (breakPriceShare_bounds config params).1 hq hh a
  refine ⟨v,hv,heq,hmin,?_⟩
  change |M * entryShare b d q a / config.rate - M * ((1-q)*min b v) / config.rate| ≤ _
  rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_nonneg hp,abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  refine (mul_le_mul_of_nonneg_left hgap hp).trans_eq ?_
  rw [mul_left_comm M,show M*d = _ from breakPriceShare_scale config params hm' he]
  ring

omit [Fintype H] in
/-- Feasibility of the price at a sender transition uses the actual
observed history and the issued level even when delivery is certain
to fail. It imposes no assumption on subsequent requests. -/
private theorem committedRisk_bounds (kn : TightKnobs ℝ) (p : UnifiedSpace H R)
    (r : Fin R) (n : ℕ) :
    let x := committedRisk dep la c kn p r n
    x.reported ∈ Set.Icc x.breaks x.unlinked ∧ x.missing ∈ Set.Icc (0 : ℝ) 1 ∧ x.starts ≤ pairedBlocks Bsize 1 x.missing ∧
      x.breaks ∈ Set.Icc (0 : ℝ) (c.discontinuities * x.starts) := by
  intro x
  let s := senderAt dep la c kn (W p) n
  let t := senderAt dep la c kn (W p) (n+1)
  let params := tightParamsOfDeployment dep la c kn
  have h := speakerMissRisk_bounds cfg params t.edges r (decisionStats params s t r)
    (gridFloorIdx_bound params (assocGet t.levels r 0))
  have hq : x.missing ∈ Set.Icc (0 : ℝ) 1 := ⟨h.1,h.2.1⟩
  let g := max 1 kn.latGrid
  let j := gridFloorIdx g kn.maxLat (assocGet t.levels r 0)
  let L := gridPoint g kn.maxLat j
  let a := linkedPrediction cfg params t.edges r (decisionStats params s t r) j
  have ha : 0 ≤ a := linkedPrediction_nonneg ..
  let b := missPriceShare cfg params t.lastTarget L
  let d := breakPriceShare cfg params
  have hd : 0 ≤ d := (breakPriceShare_bounds cfg params).1
  have hm : 0 ≤ forecastMissPrice cfg params :=
    add_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))
  have he : 0 ≤ entryMass x.missing a :=
    le_min (le_max_left ..) (sub_nonneg.mpr hq.2)
  let seen := linkedShare cfg params r (decisionStats params s t r) j
  have hprice : entryShare b d x.missing a ≤ entryShare b d x.missing seen :=
    min_le_min (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (sub_le_sub le_rfl (linkedPrediction_ge ..))) hd) le_rfl
  have hdsc := entry_discount (b := b) (a := seen) hd hq.1 (linkedShare_nonneg ..)
  refine ⟨⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprice hm) dep.rate_pos.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_nonneg.mp hdsc.1) hm) dep.rate_pos.le⟩,hq,
    div_le_div_of_nonneg_right (min_le_min (max_le hq.1 (sub_le_self _ ha)) le_rfl)
      (Nat.cast_nonneg _),?_,?_⟩
  · rw [show x.breaks = forecastMissPrice cfg params * entryShare b d x.missing a / dep.rate
      from rfl,entryShare_eq hd hq.2]
    exact div_nonneg (mul_nonneg hm (le_min (mul_nonneg (sub_nonneg.mpr hq.2)
      (missPriceShare_bounds ..).1) (mul_nonneg he hd))) dep.rate_pos.le
  · obtain ⟨v,_,_,hv,hb⟩ := issuedBreaks_bellman params cfg dep.rate_pos
      c.missed.coe_nonneg c.discontinuities.coe_nonneg t.lastTarget L hq
      (h := 0) ⟨le_rfl,zero_le_one⟩ a
    rw [hv,zero_mul,min_eq_right (missPriceShare_bounds ..).1,mul_zero,mul_zero,
      zero_div,sub_zero,sub_zero,abs_of_nonneg he] at hb
    exact (le_abs_self _).trans hb

private theorem requestedRisk_bounds (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    let x := requestedRisk dep la c hk p r k
    x.reported ∈ Set.Icc x.breaks x.unlinked ∧ x.missing ∈ Set.Icc (0 : ℝ) 1 ∧ x.starts ≤ pairedBlocks Bsize 1 x.missing ∧
      x.breaks ∈ Set.Icc (0 : ℝ) (c.discontinuities * x.starts) := by
  suffices ∀ n, let x := latestRisk dep la c kn p r n;
                 x.reported ∈ Set.Icc x.breaks x.unlinked ∧ x.missing ∈ Set.Icc (0 : ℝ) 1 ∧ x.starts ≤ pairedBlocks Bsize 1 x.missing ∧
                   x.breaks ∈ Set.Icc (0 : ℝ) (c.discontinuities * x.starts) from
    this (Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r
      (((W p).speaker r).blockOf k)))
  intro n
  induction n with
  | zero =>
    change (0 : ℝ) ∈ Set.Icc (0 : ℝ) 0 ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ min (0 : ℝ) (1-0)/Bsize ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((c.discontinuities : ℝ)*0)
    simp
  | succ n ih =>
    rw [latestRisk]
    dsimp only
    split
    · exact committedRisk_bounds dep la c kn p r n
    · exact ih

/-- The cap and mixing allowances in the transfer are nonnegative.
One sum over slots pays both, with no fee per change of command. -/
theorem issuedTotals_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let x := issuedTotals dep la c hk p r K
    x.missing ∈ Set.Icc (0 : ℝ) (K : ℝ) ∧ x.starts ≤ pairedBlocks Bsize (K : ℝ) x.missing ∧
      x.breaks ∈ Set.Icc (0 : ℝ) (c.discontinuities * x.starts) := by
  let f := requestedRisk dep la c hk p r
  have h (k : ℕ) := (requestedRisk_bounds dep la c hk p r k).2
  have ho : (∑ _ ∈ range K, (1 : ℝ)) = K := by simp
  dsimp only [issuedTotals]
  refine ⟨⟨sum_nonneg (fun k _ => (h k).1.1),
    (sum_le_sum (fun k _ => (h k).1.2)).trans_eq ho⟩,?_,
      sum_nonneg (fun k _ => (h k).2.2.1),?_⟩
  · change (∑ k ∈ range K, (f k).starts) ≤
      min (∑ k ∈ range K, (f k).missing) (K - ∑ k ∈ range K, (f k).missing) / Bsize
    refine (sum_le_sum (fun k (_ : k ∈ range K) => (h k).2.1)).trans ?_
    change (∑ k ∈ range K, min (f k).missing (1-(f k).missing) / Bsize) ≤ _
    rw [← sum_div]
    refine div_le_div_of_nonneg_right (le_min (sum_le_sum fun _ _ => min_le_left ..) ?_)
      (Nat.cast_nonneg _)
    refine (sum_le_sum (fun k (_ : k ∈ range K) =>
      min_le_right (f k).missing (1-(f k).missing))).trans_eq ?_
    rw [sum_sub_distrib,ho]
  · change _ ≤ (c.discontinuities : ℝ) * ∑ k ∈ range K, (f k).starts
    rw [mul_sum]
    exact sum_le_sum fun k (_ : k ∈ range K) => (h k).2.2.2

/-- Sum over requested slots, including changes of deadline and every
restart. Isolate the model's contribution to the posted break discount
from the contribution of observed neighboring misses. -/
theorem issuedTotals_queue_credit (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let x := issuedTotals dep la c hk p r K
    x.reported ∈ Set.Icc x.breaks x.unlinked :=
  ⟨sum_le_sum fun k (_ : k ∈ range K) => (requestedRisk_bounds dep la c hk p r k).1.1,
   sum_le_sum fun k (_ : k ∈ range K) => (requestedRisk_bounds dep la c hk p r k).1.2⟩

/-- Charge the very same sequence of decisions without using the
evidence for adjacent misses. This inequality compares prices only. -/
theorem issuedTotals_discount (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let x := issuedTotals dep la c hk p r K
    x.breaks ≤ x.unlinked :=
  let h := issuedTotals_queue_credit dep la c hk p r K
  h.1.trans h.2

/-- Count the actual internal breaks. No charge for the left edge, and
the right-edge break drops out in the long-run comparison. -/
def internalBreaks (closed : ℕ → Bool) (K : ℕ) : ℝ :=
  Gap.occurrences K fun k => Gap.previous (fun i => !closed i) k && closed k

/-- The kth output starting at the first nonnegative device time.
An initial mute is not an interruption. Scoring stops strictly before T. -/
def breakEvent (T : Time) (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) : ℝ :=
  let x := Gap.state ((S).plays (W p) la r)
  let i := speakerSampleCount dep p r 0 + k
  if i < speakerSampleCount dep p r T ∧ x i ∧ ¬ x (i+1) then 1 else 0

/-- Whether the preceding output played. This bit is already known
before the receiver commits to the next output. -/
def playedBefore (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) : ℝ :=
  if Gap.state ((S).plays (W p) la r) (speakerSampleCount dep p r 0 + k) then 1 else 0

/-- Mute indicator on the scored interval, padded by zeros at the end. -/
def scoredMute (T : Time) (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) : ℝ :=
  let i := speakerSampleCount dep p r 0 + k
  if i < speakerSampleCount dep p r T ∧ ¬Gap.state ((S).plays (W p) la r) (i+1) then 1 else 0

omit [Fintype H] in
theorem breakEvent_eq (T : Time) (r : Fin R) (k : ℕ) :
    breakEvent dep la c (kn := kn) T r k =
      {p | playedBefore dep la c (kn := kn) r k p = 1}.indicator
        (scoredMute dep la c (kn := kn) T r k) := by
  funext p
  simp only [breakEvent,Set.indicator,Set.mem_ofPred,playedBefore,scoredMute]
  split_ifs <;> first | rfl | simp_all

theorem measurable_playedBefore (r : Fin R) (k : ℕ) :
    Measurable (playedBefore dep la c (kn := kn) r k) := by
  let f (j : ℕ) (p : UnifiedSpace H R) : ℝ :=
    if Gap.state ((S).plays (W p) la r) (j+k) then 1 else 0
  have hf (j : ℕ) : Measurable (f j) :=
    Measurable.ite (state_true dep la c (kn := kn) r (j+k)) measurable_const measurable_const
  exact Measurable.find (f := f) (p := fun n p => 0 ≤ ((W p).speaker r).out n) hf
    (fun n => measurableSet_le measurable_const
      ((Adaptive.Unified.unifiedWorld_measurableWorld dep).out r n))
    (fun p => exists_out_ge dep p r 0)

theorem measurable_scoredMute (T : Time) (r : Fin R) (k : ℕ) :
    Measurable (scoredMute dep la c (kn := kn) T r k) := by
  have hw := Adaptive.Unified.unifiedWorld_measurableWorld dep
  have hn : Measurable fun p => speakerSampleCount dep p r T :=
    measurable_find (p := fun p n => T ≤ ((W p).speaker r).out n)
      (fun p => exists_out_ge dep p r T) (fun n => measurableSet_le measurable_const (hw.out r n))
  let f (j : ℕ) (p : UnifiedSpace H R) : ℝ :=
    if j+k < speakerSampleCount dep p r T ∧ ¬Gap.state ((S).plays (W p) la r) (j+k+1) then 1 else 0
  have hf (j : ℕ) : Measurable (f j) :=
    Measurable.ite ((measurableSet_lt (measurable_const (a := j+k)) hn).inter
      (state_true dep la c (kn := kn) r (j+k+1)).compl) measurable_const measurable_const
  exact Measurable.find (f := f) (p := fun n p => 0 ≤ ((W p).speaker r).out n) hf
    (fun n => measurableSet_le measurable_const (hw.out r n)) (fun p => exists_out_ge dep p r 0)

theorem measurable_breakEvent (T : Time) (r : Fin R) (k : ℕ) :
    Measurable (breakEvent dep la c (kn := kn) T r k) := by
  rw [breakEvent_eq]
  exact (measurable_scoredMute dep la c (kn := kn) T r k).indicator
    (measurableSet_eq_fun (measurable_playedBefore dep la c (kn := kn) r k) measurable_const)

omit pop in
private theorem padded_sum (a : ℕ → ℝ) {J K N : ℕ} (hN : K ≤ J+N) :
    (∑ i ∈ range J, if i < K then a i else 0) +
      (∑ k ∈ range N, if J+k < K then a (J+k) else 0) = ∑ i ∈ range K, a i := by
  have hf : (range (J+N)).filter (fun i => i < K) = range K := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le hN
  rw [← sum_range_add (f := fun i => if i < K then a i else 0),← sum_filter,hf]

/-- The pre-capture outputs still cost one mute apiece. The remaining
ones fit in the deterministic budget, including for a random offset. -/
theorem scoredMute_sum (T : Time) (p : UnifiedSpace H R) (r : Fin R) {N : ℕ}
    (hN : speakerSampleCount dep p r T ≤ speakerSampleCount dep p r 0 + N) :
    (min (speakerSampleCount dep p r 0) (speakerSampleCount dep p r T) : ℕ) +
      (∑ k ∈ range N, scoredMute dep la c (kn := kn) T r k p) =
      Gap.occurrences (speakerSampleCount dep p r T) (receiverClosed dep la c hk p r) := by
  let J := speakerSampleCount dep p r 0
  let K := speakerSampleCount dep p r T
  let closed := receiverClosed dep la c hk p r
  let a (i : ℕ) : ℝ := if closed i then 1 else 0
  refine Eq.trans ?_ (padded_sum a hN)
  congr 1
  · have hf : (range J).filter (fun i => i < K) = range (min J K) := by
      ext i
      rw [mem_filter,mem_range,mem_range,lt_min_iff]
    rw [← sum_filter,hf]
    have h1 (i : ℕ) (hi : i ∈ range (min J K)) : a i = 1 := by
      have hij : i < J := (lt_min_iff.mp (mem_range.mp hi)).1
      have ht : ((W p).speaker r).out i < 0 :=
        lt_of_not_ge (Nat.find_min (exists_out_ge dep p r 0) hij)
      exact ite_eq_left ((receiverClosed_iff dep la c hk p r i).mpr
        (Arrival.plays_none_before_capture dep p la r (S)
          (unifiedTightSolution_carriesFrames dep la c kn) ht))
    rw [sum_congr rfl h1, sum_const,card_range,nsmul_eq_mul,mul_one]
  · refine sum_congr rfl fun k _ => ?_
    have he : closed (J+k) ↔ (S).plays (W p) la r (J+k) = none :=
      receiverClosed_iff dep la c hk p r (J+k)
    change (if J+k < K ∧ ¬((S).plays (W p) la r (J+k)).isSome then (1 : ℝ) else 0) =
      if J+k < K then a (J+k) else 0
    simp only [a,ite_and,Option.not_isSome_iff_eq_none,he]

/-- The clock envelope supplies a deterministic number of event indices.
Outputs earlier than capture zero cannot interrupt any playback, even if
there are arbitrarily many such outputs. -/
theorem breakEvent_sum (T : Time) (p : UnifiedSpace H R) (r : Fin R) {N : ℕ}
    (hN : speakerSampleCount dep p r T ≤ speakerSampleCount dep p r 0 + N) :
    ∑ k ∈ range N, breakEvent dep la c (kn := kn) T r k p =
      internalBreaks (receiverClosed dep la c hk p r) (speakerSampleCount dep p r T) := by
  let J := speakerSampleCount dep p r 0
  let K := speakerSampleCount dep p r T
  let x := Gap.state ((S).plays (W p) la r)
  let closed := receiverClosed dep la c hk p r
  let a (i : ℕ) : ℝ := if Gap.previous (fun j => !closed j) i && closed i then 1 else 0
  let f (i : ℕ) : ℝ := if i < K then a i else 0
  have hx (k : ℕ) : x (k+1) = !closed k := by
    let v := (S).plays (W p) la r
    change (v k).isSome = _
    have he : closed k ↔ v k = none := receiverClosed_iff dep la c hk p r k
    cases ht : v k <;> simp_all
  have he (k : ℕ) : f k = if k < K ∧ x k ∧ ¬x (k+1) then 1 else 0 := by
    have hp : Gap.previous (fun i => !closed i) k = x k := by
      cases k with
      | zero => rfl
      | succ i => exact (hx i).symm
    unfold f a
    rw [hp,hx]
    cases closed k <;> simp [ite_and]
  have h0 : ∑ k ∈ range J, f k = 0 := by
    refine sum_eq_zero fun k h => ?_
    rw [he]
    cases k with
    | zero => simp [x,Gap.state]
    | succ j =>
      have hj : j < J := Nat.lt_of_succ_lt (mem_range.mp h)
      have ht : ((W p).speaker r).out j < 0 :=
        lt_of_not_ge (Nat.find_min (exists_out_ge dep p r 0) hj)
      have ho := Arrival.plays_none_before_capture dep p la r (S)
        (unifiedTightSolution_carriesFrames dep la c kn) ht
      simp only [x,Gap.state,ho,Option.isSome_none,Bool.false_eq_true,false_and,
        and_false,↓reduceIte]
  have ha : (∑ k ∈ range J, f k) + (∑ i ∈ range N, f (J+i)) = ∑ i ∈ range K, a i :=
    padded_sum a hN
  rw [h0,zero_add] at ha
  refine Eq.trans ?_ ha
  exact sum_congr rfl fun i _ => (he (J+i)).symm

theorem receiverLossAt_price (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let f := (S).plays (W p) la r
    let closed := receiverClosed dep la c hk p r
    receiverLossAt dep la c hk p r K =
      deliveryPrice (c.missed : ℝ) c.discontinuities (Gap.occurrences K closed)
          (internalBreaks closed K) 0 -
        Gap.optimum c.missed c.discontinuities (callbackClosed ((W p).speaker r)) K +
        c.missed * Gap.skips K f := by
  intro f closed
  let x := Gap.state f
  have hx (k : ℕ) : x (k+1) = !closed k := by
    change (f k).isSome = _
    have he : closed k ↔ f k = none := receiverClosed_iff dep la c hk p r k
    cases ht : f k <;> simp_all
  have hp : Gap.paid c.missed c.discontinuities K x =
      deliveryPrice (c.missed : ℝ) c.discontinuities (Gap.occurrences K closed)
        (internalBreaks closed K) 0 := by
    change _ = (c.missed : ℝ)*Gap.occurrences K closed +
      c.discontinuities*(internalBreaks closed K - 0)
    rw [sub_zero,internalBreaks,Gap.occurrences,Gap.occurrences,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hprev : Gap.previous (fun i => !closed i) k = x k := by
      cases k with
      | zero => rfl
      | succ i => exact (hx i).symm
    rw [hprev,hx]
    cases x k <;> cases closed k <;> simp [Gap.charge]
  rw [← hp,Gap.paid_eq closed K _ _ (x := x) rfl hx]
  dsimp only [receiverLossAt,opportunityLoss,f,closed,x]
  ring

/-- Price all receiver mutes, including non-admission, as the controller
does when it predicts certain silence on a blocked link. Deduct the
compulsory callback value once and keep the actual restart skips. -/
def forecastService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let f := (S).plays (W p) la r
  let closed := receiverClosed dep la c hk p r
  let q := issuedTotals dep la c hk p r K
  let price := deliveryAllowance (c.missed : ℝ) c.discontinuities Bsize K
    (Gap.occurrences K closed) (internalBreaks closed K) q.missing q.breaks
  price - Gap.optimum c.missed c.discontinuities (callbackClosed ((W p).speaker r)) K +
    c.missed * Gap.skips K f

/-- Exact transfer error at the receiver. An overestimate of the
interruption charge is harmless to the extent that it was refunded. -/
theorem forecastService_error (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let closed := receiverClosed dep la c hk p r
    let n := Gap.occurrences K closed
    let e := internalBreaks closed K
    let q := issuedTotals dep la c hk p r K
    forecastService dep la c hk p r K - receiverLossAt dep la c hk p r K =
      max 0 (backedBreaks (c.missed : ℝ) c.discontinuities Bsize K n q.breaks -
        c.discontinuities * e) := by
  intro closed n e q
  rw [receiverLossAt_price]
  simp only [forecastService,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  exact Gap.deliveryAllowance_error ..

private theorem receiver_le_forecast (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    receiverLossAt dep la c hk p r K ≤ forecastService dep la c hk p r K := by
  rw [← sub_nonneg,forecastService_error]
  exact le_max_left ..

/-- Each speaker pays the issued prices plus any shortfalls in the two
forecasts. The compulsory callback deduction and the extra source skips
are those of the actual playback. -/
theorem receiverLossAt_le_issued (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let closed := receiverClosed dep la c hk p r
    let n := Gap.occurrences K closed
    let e := internalBreaks closed K
    let q := issuedTotals dep la c hk p r K
    let m := (c.missed : ℝ)
    let d := (c.discontinuities : ℝ)
    receiverLossAt dep la c hk p r K ≤
      (m*q.missing + q.breaks) + m*max 0 (n-q.missing) + max 0 (d*e-q.breaks) -
        Gap.optimum m d (callbackClosed ((W p).speaker r)) K +
        m * Gap.skips K ((S).plays (W p) la r) := by
  intro closed n e q m d
  refine (receiver_le_forecast dep la c hk p r K).trans ?_
  exact add_le_add (sub_le_sub (Gap.deliveryAllowance_le c.missed.coe_nonneg
    d Bsize K n e q.missing q.breaks) le_rfl) le_rfl

/-- Average over speakers and the full prior, then take the time limit.
The price may use the recorded history for the comparison only. -/
def servicePriceRate (price : UnifiedSpace H R → Fin R → ℕ → ℝ) : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (price p r (speakerSampleCount dep p r t)) ∂unifiedMeasure

def forecastServiceRate : ℝ≥0∞ := servicePriceRate dep (forecastService dep la c hk)

/-- The comparison includes all clocks, losses, switches and callback
patterns of the full prior. The forecast error remains an open term. -/
theorem serviceExcessRate_le_forecast :
    serviceExcessRate dep la c (kn := kn) ≤ forecastServiceRate dep la c hk := by
  rw [serviceExcessRate_eq dep la c hk]
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ =>
      ENNReal.ofReal_le_ofReal (receiver_le_forecast dep la c hk p r _)) _) _)

/-- Transfer a break price on the implemented commands. Both missed
slots and interruptions are counted on the actual receiver path. -/
def serviceWithBreaks (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) (price : ℝ) : ℝ :=
  let closed := receiverClosed dep la c hk p r
  receiverLossAt dep la c hk p r K +
    max 0 (backedBreaks (c.missed : ℝ) c.discontinuities Bsize K
      (Gap.occurrences K closed) price - c.discontinuities * internalBreaks closed K)

def reportedService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  serviceWithBreaks dep la c hk p r K (issuedTotals dep la c hk p r K).reported

def unlinkedService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  serviceWithBreaks dep la c hk p r K (issuedTotals dep la c hk p r K).unlinked

private theorem serviceWithBreaks_mono (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    Monotone (serviceWithBreaks dep la c hk p r K) := by
  intro x y h
  unfold serviceWithBreaks
  dsimp only
  rw [Gap.backed_eq,Gap.backed_eq]
  exact add_le_add le_rfl (max_le_max le_rfl (sub_le_sub (min_le_min h le_rfl) le_rfl))

/-- Correcting the prior affects only the unused backed charge.
A shortfall still costs the entire realized interruption. -/
theorem forecastService_queue_credit (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    reportedService dep la c hk p r K ∈ Set.Icc
      (forecastService dep la c hk p r K) (unlinkedService dep la c hk p r K) := by
  have h := issuedTotals_queue_credit dep la c hk p r K
  have hm := serviceWithBreaks_mono dep la c hk p r K
  refine ⟨le_trans (le_of_eq ?_) (hm h.1),hm h.2⟩
  exact sub_eq_iff_eq_add'.mp (forecastService_error dep la c hk p r K)

theorem forecastService_discount (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    forecastService dep la c hk p r K ≤ unlinkedService dep la c hk p r K :=
  let h := forecastService_queue_credit dep la c hk p r K
  h.1.trans h.2

/-- The reduction survives integration over the entire prior and the
infinite-horizon limit. It does not presume that any deadline predicts
the next packet correctly. -/
theorem forecastServiceRate_discount :
    forecastServiceRate dep la c hk ≤
      longRun fun t => ∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
        (unlinkedService dep la c hk p r (speakerSampleCount dep p r t)) ∂unifiedMeasure :=
  limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ =>
      ENNReal.ofReal_le_ofReal (forecastService_discount dep la c hk p r _)) _) _)

omit pop in
private theorem occurrences_bounds (K : ℕ) (f : ℕ → Bool) :
    Gap.occurrences K f ∈ Set.Icc (0 : ℝ) K := by
  refine ⟨sum_nonneg (fun _ _ => by split <;> norm_num),?_⟩
  exact le_trans (b := ∑ _ ∈ range K, (1 : ℝ))
    (sum_le_sum fun _ _ => by split <;> norm_num) (by simp)

/-- Relative to muting all K slots, the transfer loses at most the
fraction min(1,d/(m*B)) of positive play/mute savings when m > 0.
It loses nothing on service overruns. This is per receiver and prefix,
so an arbitrary mixture of deadlines or network regimes is allowed.
The full comparison still pays extra skips and the four timing costs. -/
theorem forecastService_savings (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let closed := receiverClosed dep la c hk p r
    let played := (K : ℝ) - Gap.occurrences K closed
    let m := (c.missed : ℝ)
    let d := (c.discontinuities : ℝ)
    m * (forecastService dep la c hk p r K - receiverLossAt dep la c hk p r K) ≤
      min m (d/Bsize) * max 0 (m*played - d*internalBreaks closed K) := by
  intro closed played m d
  have hm : 0 ≤ m := c.missed.coe_nonneg
  have hd : 0 ≤ d := c.discontinuities.coe_nonneg
  have hu : 0 ≤ d/Bsize := div_nonneg hd (Nat.cast_nonneg _)
  have hp : 0 ≤ played := sub_nonneg.mpr (occurrences_bounds K closed).2
  let w := min m (d/Bsize)
  let x := backedBreaks m d Bsize K (Gap.occurrences K closed)
    (issuedTotals dep la c hk p r K).breaks
  let y := d*internalBreaks closed K
  have hx : x ≤ w*played := by
    unfold w x
    rw [Gap.backed_eq,min_mul_of_nonneg _ _ hp]
    refine (min_le_right ..).trans (le_min (min_le_right ..) ?_)
    exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left (min_le_right ..) hu)
  have hy : 0 ≤ y := mul_nonneg hd (occurrences_bounds K _).1
  have hw : 0 ≤ w := le_min hm hu
  rw [forecastService_error]
  change m * max 0 (x-y) ≤ w * max 0 (m*played-y)
  rw [mul_max_of_nonneg _ _ hm,mul_zero]
  refine max_le (mul_nonneg hw (le_max_left ..)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) hw)
  have hwy := mul_le_mul_of_nonneg_right (show w ≤ m from min_le_left ..) hy
  linarith only [mul_le_mul_of_nonneg_left hx hm,hwy]

/-- Interruption charges already posted by the sender at the output
requests. The cost uses neither the eventual break count nor the
number of muted slots. -/
def issuedBreakRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (issuedTotals dep la c hk p r (speakerSampleCount dep p r t)).breaks ∂unifiedMeasure

theorem forecastService_error_le (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    forecastService dep la c hk p r K - receiverLossAt dep la c hk p r K ≤
      (issuedTotals dep la c hk p r K).breaks := by
  rw [forecastService_error]
  refine max_le (issuedTotals_bounds dep la c hk p r K).2.2.1 ?_
  exact (sub_le_self _ (mul_nonneg c.discontinuities.coe_nonneg
      (occurrences_bounds K _).1)).trans (min_le_left ..)

/-- The transfer error can consume at most the posted interruption
budget. Integrate on the same world and horizon before taking the
limit. Feedback delay and regime changes require no extra term. -/
theorem forecastServiceRate_le_issued :
    forecastServiceRate dep la c hk ≤
      serviceExcessRate dep la c (kn := kn) + issuedBreakRate dep la c hk := by
  unfold forecastServiceRate serviceExcessRate issuedBreakRate
  refine le_trans ?_ (Adaptive.Unified.longRun_add_le _ _)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_left (serviceExcess_measurable dep la c (kn := kn) t)]
  refine lintegral_mono fun p => ?_
  refine le_trans ?_ (add_le_add (serviceExcess_bounds dep la c hk t p).1 le_rfl)
  unfold receiverLossPrefix
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  have h := forecastService_error_le dep la c hk p r (speakerSampleCount dep p r t)
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp h)).trans (ENNReal.ofReal_add_le ..)

local notation "slotCap" => transferCap (c.missed : ℝ) c.discontinuities Bsize

private theorem forecastService_slack (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    forecastService dep la c hk p r K - receiverLossAt dep la c hk p r K ≤
      slotCap * (K : ℝ) := by
  rw [forecastService_error]
  have hm := c.missed.coe_nonneg
  have hd := c.discontinuities.coe_nonneg
  have hB : 0 ≤ Bsize := Nat.cast_nonneg _
  refine max_le (mul_nonneg (Gap.transferCap_bounds hm hd hB).1 (Nat.cast_nonneg _)) ?_
  exact (sub_le_self _ (mul_nonneg hd (occurrences_bounds K _).1)).trans
    (Gap.backedBreaks_le hm hd hB (occurrences_bounds K _) _)

omit [Fintype H] in
include la c in
/-- Turn a per-output error into a full-prior rate. The silence
identity supplies the slot count, including early device starts. -/
theorem servicePriceRate_add_le (u : ℝ) (unit : ℝ≥0) {f g : UnifiedSpace H R → Fin R → ℕ → ℝ}
    (diff : ∀ p r K, f p r K - g p r K ≤ (unit : ℝ) * K) :
    servicePriceRate dep f ≤ servicePriceRate dep g +
      ENNReal.ofReal ((unit : ℝ) * dep.rate * Real.exp maxClockLogRate) := by
  let weights := {c with missed := unit}
  let z : CodedSolution H R Unit := CodedSolution.silence
  let base (t : Time) (p : UnifiedSpace H R) :=
    (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (g p r (speakerSampleCount dep p r t))
  let count (t : Time) (p : UnifiedSpace H R) := (W p).accruedCost (z.plays (W p) la) weights t
  have hz : longRun (fun t => ∫⁻ p, count t p ∂unifiedMeasure) ≤
      ENNReal.ofReal ((unit : ℝ) * dep.rate * Real.exp maxClockLogRate) := by
    exact unified_silence_avgExpectedCost_le dep la weights
  refine le_trans ?_ ((Adaptive.Unified.longRun_add_le
    (fun t => ∫⁻ p, base t p ∂unifiedMeasure)
    (fun t => ∫⁻ p, count t p ∂unifiedMeasure)).trans (add_le_add le_rfl hz))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  have hmeas : Measurable (count t) :=
    (unified_silence_unifiedCompared dep la weights u).measurableAccrued t
  dsimp only
  rw [← lintegral_add_right _ hmeas]
  refine lintegral_mono fun p => ?_
  have hsil : z.plays (W p) la = fun _ _ => none :=
    funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
  unfold base count
  rw [hsil,world_accruedCost_none_eq]
  unfold World.accruedOutputs
  simp_rw [← speakerSampleCount_eq_tsum]
  rw [mul_left_comm (weights.missed : ℝ≥0∞),← mul_add,mul_sum _ _ (weights.missed : ℝ≥0∞),← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  let K := speakerSampleCount dep p r t
  have h := sub_le_iff_le_add'.mp (diff p r K)
  refine (ENNReal.ofReal_le_ofReal h).trans ((ENNReal.ofReal_add_le ..).trans ?_)
  rw [ENNReal.ofReal_mul unit.coe_nonneg,ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast]

private theorem forecastServiceRate_le_cap :
    forecastServiceRate dep la c hk ≤ serviceExcessRate dep la c (kn := kn) +
      ENNReal.ofReal (slotCap * dep.rate * Real.exp maxClockLogRate) := by
  rw [serviceExcessRate_eq dep la c hk]
  exact servicePriceRate_add_le dep la c kn.speedBound
    ⟨slotCap, (Gap.transferCap_bounds c.missed.coe_nonneg
      c.discontinuities.coe_nonneg (Nat.cast_nonneg _)).1⟩
    (f := forecastService dep la c hk) (g := receiverLossAt dep la c hk)
    (forecastService_slack dep la c hk)

/-- The smaller of the actual posted rate and the parameter-only cap
controls the extra cost in the issued-price Bellman comparison. -/
theorem forecastServiceRate_le :
    forecastServiceRate dep la c hk ≤ serviceExcessRate dep la c (kn := kn) +
      min (issuedBreakRate dep la c hk)
        (ENNReal.ofReal (slotCap * dep.rate * Real.exp maxClockLogRate)) := by
  rw [← min_add_add_left]
  exact le_min (forecastServiceRate_le_issued dep la c hk) (forecastServiceRate_le_cap dep la c hk)

/-- Use the least of four upper rates for the same receiver. The two
run accounts keep the onset and exit prices. The restart account
prices deferrals. The issued forecast gives a uniform fallback even
if the number of short runs is large. -/
def serviceUpper : ℝ≥0∞ :=
  min (forecastServiceRate dep la c hk)
    (min (entryServiceRate dep la c hk)
      (min (deliveryServiceRate dep la c hk false true) (deliveryServiceRate dep la c hk true true)))

/-- The transfer error is uniformly bounded after taking the full-prior
long-run limit. This does not bound the size of the service loss itself. -/
theorem serviceUpper_bounds :
    let actual := serviceExcessRate dep la c (kn := kn)
    serviceUpper dep la c hk ∈ Set.Icc actual
      (actual + min (issuedBreakRate dep la c hk)
        (ENNReal.ofReal (slotCap * dep.rate * Real.exp maxClockLogRate))) :=
  ⟨le_min (serviceExcessRate_le_forecast dep la c hk)
      (le_min (serviceExcessRate_le_entries dep la c hk)
        (le_min (serviceExcessRate_delivery dep la c hk false).2
          (serviceExcessRate_delivery dep la c hk true).2)),
    (min_le_left ..).trans (forecastServiceRate_le dep la c hk)⟩

end Unisono.Solutions.Tight.Bellman
