-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Service

/-!
# Service from both receiver attempts in a finite history

Replay the position, pace and jump allowance bounds up to a symbolic
number of slots after each reset. No saved funds are required at a
reset. A displacement allowance covers uncertainty about earlier offers.
If the initial error exceeds that allowance, it cannot be paid off
before the replay expires. Thus a false claim always costs one slot
of the existing reset budget, independently of the replay length.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Service.Cone
open Finset
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable (u : ℝ) (ctrl : Playout ℝ) (offers : ℕ → ServiceOffer ℝ)
  (span : ℕ) (step : ℝ) (cut : ℕ → Option ℝ)

local notation "trialOf" => trial u ctrl.gain offers step cut
local notation "fee" => debit u ctrl.gain offers step cut

/-- Replay uses the new interval at a reset, without the older funds
or the last actual command. With no reset, expire after `span` slots. -/
def replay : ℕ → RetryWindow ℝ
  | 0 => .initial span
  | k+1 => (replay k).advance u ctrl (offers k) span step (trialOf (k+1)).bounds (cut k).isSome

local notation "state" => replay u ctrl offers span step cut

def tested (k : ℕ) : Bool :=
  (state k).candidate u ctrl (offers k) (trialOf k).bounds

/-- The two windows suffice even for a retry. Only the current
window needs the replay. The preceding one supplies its anchor. -/
theorem replay_two_resets (other : ℕ → ServiceOffer ℝ) (alt : ℕ → Option ℝ)
    {i j k : ℕ} (hi : i < j) (hj : j < k) (ha : (cut i).isSome) (hb : (alt i).isSome)
    (hc : (cut j).isSome)
    (agree : ∀ m, i < m → m < k → offers m = other m ∧ cut m = alt m) :
    state k = replay u ctrl other span step alt k := by
  have he (m : ℕ) (hm : j < m) (hm' : m ≤ k) : trialOf m = trial u ctrl.gain other step alt m :=
    two_resets u ctrl.gain offers step cut other alt hi hm ha hb hc
      (fun z hl hr => agree z hl (hr.trans_le hm'))
  have same (m : ℕ) (hm : j+1 ≤ m) (hm' : m ≤ k) :
      state m = replay u ctrl other span step alt m := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [replay,replay,← (agree j hi hj).2,he (j+1) (Nat.lt_succ_self _) hm']
      simp only [RetryWindow.advance,hc,↓reduceIte]
    | succ m hjm ih =>
      obtain ⟨ho,hd⟩ := agree m (by omega) hm'
      rw [replay,replay,ho,hd,ih (by omega),he (m+1) (by omega) hm']
  exact same k hj le_rfl

/-- A bound on the forgotten endpoint error. Its only role is to pay
for false claims. The candidate test does not read the debt. -/
def debt : ℕ → ℝ
  | 0 => 0
  | k+1 => RetryWindow.remaining step (debt k) (fee k)

local notation "owed" => debt u ctrl offers step cut

private theorem debt_nonneg (k : ℕ) : 0 ≤ owed k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_left ..

private theorem displacement_le_debt (hu : 0 ≤ u) (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    displacement u ctrl.gain offers step cut k ≤ owed k := by
  induction k with
  | zero => exact (displacement_zero ..).le
  | succ k ih =>
    refine (displacement_step u ctrl.gain offers step cut hu hg k).trans ?_
    exact max_le_max le_rfl (sub_le_sub (add_le_add ih le_rfl) le_rfl)

/-- With two extra extrema of the earlier offers, the interval test
continues to certify commands even if the replay still owes frames.
No actual positions, saved jump funds or private model inputs enter. -/
def confirmed (k : ℕ) : Bool :=
  RetryWindow.confirmed (tested u ctrl offers span step cut k)
    (OfferCone.forces (history u ctrl.gain offers k) u ctrl.gain (offers k)) (owed k)

theorem history_confirmed (k : ℕ)
    (h : OfferCone.forces (history u ctrl.gain offers k) u ctrl.gain (offers k)) :
    confirmed u ctrl offers span step cut k := Bool.or_eq_true_iff.mpr (.inl h)

section Commands
variable (hu : 0 ≤ u) (hu' : u < 1) (pos : ℕ → Option ℝ)
  (mem : ℕ → Option (PlayMemory ℝ)) (hz : mem 0 = none)
  (run : ∀ i, playSampleStep u ctrl (Position.permits (offers i)) (offers i).target (mem i) i =
    (mem (i+1),pos i))

include hu hu' hz run

private theorem position_nonneg (k : ℕ) :
    ∀ i x v s, mem k = some (i,x,v,s) → 0 ≤ x := by
  induction k with
  | zero => rw [hz]; exact fun _ _ _ _ h => by contradiction
  | succ k ih =>
    have hr := run k
    have hp := playSampleStep_props (ctrl := ctrl) hu (Position.permits (offers k))
      (offers k).target (mem k) k
    rw [hr] at hp
    intro i x v s hx
    cases hy : pos k with
    | none =>
      have h := hp.1
      rw [hy] at h
      exact ih i x v s ((show mem (k+1) = mem k from h).symm.trans hx)
    | some y =>
      have h := hp.1
      rw [hy] at h
      obtain ⟨w,hw⟩ := h
      rw [hx] at hw
      obtain ⟨_,rfl,_⟩ := Prod.mk.inj (Option.some.inj hw)
      cases hm : mem k with
      | none =>
        rw [hm,hy] at hr
        simp only [playSampleStep] at hr
        split at hr
        · cases (Prod.mk.inj hr).2
        next hn =>
          split at hr
          · obtain ⟨_,e⟩ := Prod.mk.inj hr
            rw [← Option.some.inj e]
            exact le_of_not_gt fun hlt => hn (decide_eq_true hlt)
          cases (Prod.mk.inj hr).2
      | some a =>
        obtain ⟨j,z,w,b⟩ := a
        have hn := ih j z w b hm
        obtain ⟨h₁,h₂⟩ := hp.2 j z (w,b) x hm hy
        by_cases he : k = j+1
        · linarith only [hn,hu',(abs_le.mp (h₁ he)).1]
        linarith only [hn,hu,h₂ he]

/-- If the remaining replay has room for the outstanding error, it
encloses the actual receiver. A non-reset step can recover at most
one margin, so the corresponding condition also held one step earlier. -/
private theorem valid_replay (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ)
    (hl : 0 < (state k).left) (he : owed k ≤ step * (state k).left) :
    Feedback.Encloses u ctrl k (state k).reach (mem k) := by
  induction k with
  | zero => exact Feedback.encloses_run hu hu' hg offers pos mem hz run 0
  | succ k ih =>
    have hd := Feedback.encloses_run hu hu' hg offers pos mem hz run (k+1)
    rw [replay,RetryWindow.advance] at hl he ⊢
    split at hl
    next hb =>
      rw [ite_eq_left hb] at he ⊢
      exact encloses_seed u offers step cut ctrl hu hg span (k+1) hd
        (position_nonneg u ctrl offers hu hu' pos mem hz run (k+1))
        ((displacement_le_debt u ctrl offers step cut hu hg (k+1)).trans he)
    next hb =>
      rw [ite_eq_right hb] at he ⊢
      change 0 < (state k).left - 1 at hl
      change owed (k+1) ≤ step * (((state k).left - 1 : ℕ) : ℝ) at he
      have hprev : owed k + fee k - step ≤ owed (k+1) := le_max_right ..
      rw [Nat.cast_sub (by omega),Nat.cast_one,mul_sub,mul_one] at he
      have hf := debit_nonneg u ctrl.gain offers step cut k
      exact ((ih (by omega) (by linarith only [he,hprev,hf])).advance hu hu' hg (run k)).1

/-- Every candidate with no outstanding displacement is an issued
command, before the separate device deadline check. -/
theorem tested_command (hp : 0 < step) (k : ℕ) (he : owed k ≤ 0)
    (ht : tested u ctrl offers span step cut k) :
    (pos k).isSome := by
  rcases Bool.or_eq_true_iff.mp ht with h|h
  · have hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1 := by
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
      exact ⟨of_decide_eq_true hl,of_decide_eq_true hr⟩
    have hc := candidate_history u ctrl.gain offers step cut k
      ((displacement_le_debt u ctrl offers step cut hu hg k).trans he) h
    exact Feedback.forced hu hu' offers pos mem hz run k (Bool.or_eq_true_iff.mpr
      (.inl (clear_forces u offers ctrl hu ((forces_iff ..).mp hc))))
  obtain ⟨hl,hf⟩ := Bool.and_eq_true_iff.mp h
  have hg := Feedback.gain_of_forces hf
  have hv := valid_replay u ctrl offers span step cut hu hu' pos mem hz run hg k
    (of_decide_eq_true hl) (he.trans (mul_nonneg hp.le (Nat.cast_nonneg _)))
  exact (hv.advance hu hu' hg (run k)).2 hf

theorem confirmed_command (hp : 0 < step) (k : ℕ)
    (hc : confirmed u ctrl offers span step cut k) : (pos k).isSome := by
  rcases Bool.or_eq_true_iff.mp hc with h|h
  · exact Feedback.forced hu hu' offers pos mem hz run k (Bool.or_eq_true_iff.mpr
      (.inl (clear_forces u offers ctrl hu ((forces_iff ..).mp h))))
  obtain ⟨ht,hd⟩ := Bool.and_eq_true_iff.mp h
  refine tested_command u ctrl offers span step cut hu hu' pos mem hz run hp k ?_ ht
  exact le_of_not_gt fun hx => by
    have he : AlgScalar.lt s0 (owed k) := decide_eq_true hx
    simp [he] at hd

end Commands

private theorem opening_eq (x : ℝ) :
    RetryWindow.opening step x = if 0 < x then step + x else 0 := by
  unfold RetryWindow.opening
  simp only [show (AlgScalar.lt (s0 : ℝ) x = true) ↔ 0 < x from decide_eq_true_iff]
  rfl

private theorem opening_le (k : ℕ) :
    RetryWindow.opening step (owed (k+1)) ≤ owed k + fee k := by
  rw [opening_eq]
  split
  next hp =>
    have he : owed (k+1) = max 0 (owed k + fee k - step) := rfl
    rw [he] at hp ⊢
    rw [max_eq_right ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)).le]
    exact (add_comm ..).le.trans (sub_add_cancel ..).le
  exact add_nonneg (debt_nonneg ..) (debit_nonneg ..)

/-- A candidate missing from the certified set. This counts at least
every unissued candidate, without reading the actual commands. -/
def pending (k : ℕ) : ℕ :=
  (tested u ctrl offers span step cut k && !(confirmed u ctrl offers span step cut k)).toNat

local notation "lost" => pending u ctrl offers span step cut

private theorem loss_le (hp : 0 < step) (k : ℕ) :
    step * lost k + owed k ≤ RetryWindow.opening step (owed k) := by
  rw [opening_eq]
  split
  · exact add_le_add (mul_le_of_le_one_right hp.le (Nat.cast_le_one.mpr
      (Bool.toNat_le _))) le_rfl
  next hn =>
    have he := le_of_not_gt hn
    have hz' : lost k = 0 := by
      have hn' : AlgScalar.lt s0 (owed k) = false := decide_eq_false (not_lt_of_ge he)
      cases ht : tested u ctrl offers span step cut k <;>
        simp [pending,confirmed,RetryWindow.confirmed,ht,hn']
    rw [hz',Nat.cast_zero,mul_zero,zero_add]
    exact he

/-- The opening potential is charged once on a suffix. The span does
not multiply the price of a boundary mistake. -/
theorem retry_window_losses (hp : 0 < step) (a n : ℕ) :
    step * (∑ i ∈ range n, lost (a+i) : ℕ) ≤
      RetryWindow.opening step (owed a) + ∑ i ∈ range n, fee (a+i) := by
  have main : step * (∑ i ∈ range n, lost (a+i) : ℕ) + RetryWindow.opening step (owed (a+n)) ≤
      RetryWindow.opening step (owed a) + ∑ i ∈ range n, fee (a+i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,Nat.cast_add,mul_add,← add_assoc a n 1]
      linarith only [ih,opening_le u ctrl offers step cut (a+n),
        loss_le u ctrl offers span step cut hp (a+n)]
  refine (le_add_of_nonneg_right ?_).trans main
  rw [opening_eq]
  split
  · exact add_nonneg hp.le (debt_nonneg ..)
  exact le_rfl

/-- At startup there is no prior debt. The debit in slots can be
capped by the total number of candidate commands on that speaker. -/
theorem retry_prefix_losses (hp : 0 < step) (n : ℕ) :
    ((∑ k ∈ range n, lost k : ℕ) : ℝ) ≤
      min ((∑ k ∈ range n, (tested u ctrl offers span step cut k).toNat : ℕ) : ℝ)
        ((∑ k ∈ range n, fee k) / step) := by
  refine le_min (Nat.cast_le.mpr (sum_le_sum fun k _ => ?_)) ?_
  · unfold pending
    cases tested u ctrl offers span step cut k <;> simp [Bool.toNat_le]
  have h := retry_window_losses u ctrl offers span step cut hp 0 n
  rw [le_div_iff₀ hp,mul_comm]
  have ho : RetryWindow.opening step (owed 0) = 0 := by rw [opening_eq,debt,ite_eq_right (lt_irrefl _)]
  simpa only [ho,zero_add] using h

end Unisono.Solutions.Tight.Bellman.Service.Cone
