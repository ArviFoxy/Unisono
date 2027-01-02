-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Buffer
public import Unisono.Bellman.PlaybackKernel
public import Unisono.Bellman.Receiver

/-!
# Future misses already forced at a handover

Run two Bellman relaxations backwards through physical deadlines. The
first uses the common prefix alone. The second also accounts for the
steps a competing receiver can save by resuming early or replaying.
That correction vanishes identically for the implemented receiver.
Future deadlines are available only to the proof and evaluator.
Charge the decisions above the physical commitment, then relax
integer rounding once for the entire horizon. The continuous receiver
comparison uses the conditional probability of a binding deadline.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.BufferValue
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false

section Path

private def below (edge : Option ℝ) (x : ℝ) : Prop :=
  ∀ l, edge = some l → x < l

/-- Each miss can release `d` frames of pressure. Equality with the
boundary is still infeasible. -/
private theorem priceBy_iff (q : BufferLimit ℝ) {d : ℝ} (hp : 0 < d) (x : ℝ) (m : ℕ) :
    q.priceBy d x ≤ q.forced + m ↔ below q.limit (x - d*m) := by
  rw [BufferLimit.priceBy, Nat.add_le_add_iff_left]
  cases q.limit with
  | none => simp [below]
  | some l =>
    simp only [below, Option.some.injEq, forall_eq']
    change (if decide (x-l-((0 : ℕ) : ℝ) < 0) then 0
      else ⌊(x-l-((0 : ℕ) : ℝ)) / d⌋₊ + 1) ≤ m ↔ _
    rw [Nat.cast_zero,sub_zero]
    simp only [decide_eq_true_eq]
    split
    next h =>
      exact iff_of_true (Nat.zero_le _) (by linarith only [h, mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) m)])
    next h =>
      rw [Nat.succ_le_iff, Nat.floor_lt (div_nonneg (not_lt.mp h) hp.le), div_lt_iff₀ hp]
      constructor <;> intro h1 <;> linarith only [h1]

private theorem room (q : BufferLimit ℝ) {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ∃ m : ℕ, q.priceBy d x = q.forced + m ∧ below q.limit (x - d*m) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le
    (show q.forced ≤ q.priceBy d x by rw [BufferLimit.priceBy]; exact Nat.le_add_right ..)
  exact ⟨m,hm,(priceBy_iff q hd x m).mp hm.le⟩

/-- Invert the deadline calculation at any cut. Inventory is measured
in frames from the capture frontier to the incoming position. The
threshold is strict, even for zero allowed extra misses. -/
theorem threshold_iff (q : BufferLimit ℝ) {d : ℝ} (hd : 0 < d)
    (captured inventory : ℝ) (m : ℕ) :
    q.priceBy d (captured - inventory) ≤ q.forced + m ↔
      ∀ z, q.threshold captured = some z → z < inventory + d*m := by
  rw [priceBy_iff q hd]
  constructor
  · intro h z hz
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp hz
    change captured - l < _
    linarith only [h l hl]
  · intro h l hl
    have hm := h (captured-l) (by rw [BufferLimit.threshold,hl]; rfl)
    linarith only [hm]

private theorem threshold_strict {q : BufferLimit ℝ} {d x : ℝ} (hd : 0 < d)
    {past total : ℕ} (h : past + q.priceBy d x ≤ total) :
    past + q.forced ≤ total ∧ ∀ C z, q.threshold C = some z →
      z < C - x + d * ((total - (past + q.forced) : ℕ) : ℝ) := by
  have hf : q.forced ≤ q.priceBy d x := Nat.le_add_right ..
  refine ⟨by omega,fun C => (threshold_iff q hd (C : ℝ) (C-x) _).mp ?_⟩
  rw [sub_sub_cancel]
  omega

private theorem priceBy_mono (q : BufferLimit ℝ) {s : ℝ} (hs : 0 < s) :
    Monotone (q.priceBy s) := by
  intro x y h
  obtain ⟨m,hm,hr⟩ := room q hs y
  rw [hm,priceBy_iff q hs]
  exact fun l hl => (sub_le_sub_right h _).trans_lt (hr l hl)

/-- No distributional assumption is needed to cap the number of
future misses that extra motion can commit. The bound works across
restarts as well as consecutive outputs. -/
theorem advanceCharge_le (q : BufferLimit ℝ) {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    q.advanceCharge s x y ≤ ⌈(y-x)/s⌉₊ := by
  change q.priceBy s (y+s) - q.priceBy s (x+s) ≤ _
  obtain ⟨m,hm,hr⟩ := room q hs (x+s)
  rw [Nat.sub_le_iff_le_add,hm,add_comm _ (q.forced+m),add_assoc,priceBy_iff q hs]
  have h := (div_le_iff₀ hs).mp (Nat.le_ceil ((y-x)/s))
  intro l hl
  rw [Nat.cast_add,mul_add]
  linarith only [hr l hl,h]

private theorem open_limit (q : BufferLimit ℝ) (s x : ℝ) (prev : Bool) (e : Option ℕ)
    (h : below q.limit (x+s)) (he : ∀ n, e = some n → x < n) :
    below (q.prepend s false prev e).limit x := by
  intro l hl
  cases e with
  | none =>
    cases ht : q.limit with
    | none => simp [BufferLimit.prepend, ht] at hl
    | some a =>
      simp only [BufferLimit.prepend, ht, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        Bool.false_and, Option.some.injEq] at hl
      subst l
      exact lt_sub_iff_add_lt.mpr (h a ht)
  | some n =>
    cases ht : q.limit with
    | none =>
      simp [BufferLimit.prepend, ht] at hl
      subst l
      exact he n rfl
    | some a =>
      simp [BufferLimit.prepend, ht] at hl
      subst l
      exact lt_min (he n rfl) (lt_sub_iff_add_lt.mpr (h a ht))

private theorem open_price_iff (q : BufferLimit ℝ) {s : ℝ} (hs : 0 < s)
    (e : Option ℕ) (x : ℝ) (m : ℕ) :
    (q.prependAdvance s false e 0).priceBy s x ≤ q.forced + m ↔
      (∀ n, e = some n → x - s*m < (n : ℝ)) ∧ q.priceBy s (x+s) ≤ q.forced + m := by
  have hf : (q.prependAdvance s false e 0).forced = q.forced := rfl
  conv_lhs => rhs; lhs; rw [← hf]
  rw [priceBy_iff _ hs, priceBy_iff _ hs]
  have hq : (q.prependAdvance s false e 0).limit = (q.prepend s false true e).limit := by
    change ((q.prepend s false true e).limit.map (· + 0)) = _
    simp only [add_zero,Option.map_id_fun',id_eq]
  rw [hq,show x + s - s*m = x - s*m + s by ring]
  refine ⟨?_,fun h => open_limit q _ _ _ _ h.2 h.1⟩
  intro h
  have sub (a b : ℝ) : sSub a b = a-b := rfl
  have meet (a b : ℝ) : sMin a b = min a b := rfl
  cases e <;> cases hl : q.limit <;>
    simp [below, BufferLimit.prepend, hl, meet, sub, lt_min_iff, lt_sub_iff_add_lt] at h ⊢ <;>
    exact h

/-- When the minimum step is physically possible it attains the
deadline relaxation, even without knowing which later deadline binds. -/
theorem minimum_step (q : BufferLimit ℝ) {s : ℝ} (hs : 0 < s)
    (e : Option ℕ) (x : ℝ) (he : ∀ n, e = some n → x < (n : ℝ)) :
    (q.prependAdvance s false e 0).priceBy s x = q.priceBy s (x+s) := by
  have h (m : ℕ) := (open_price_iff q hs e x m).trans (and_iff_right
    (fun n hn => (sub_le_self _ (mul_nonneg hs.le (Nat.cast_nonneg m))).trans_lt (he n hn)))
  obtain ⟨a,ha,_⟩ := room q hs (x+s)
  obtain ⟨b,hb,_⟩ := room (q.prependAdvance s false e 0) hs x
  exact le_antisymm ((h a).mpr ha.le |>.trans ha.ge) (((h b).mp hb.le).trans hb.ge)

private theorem open_wait (q : BufferLimit ℝ) {s : ℝ} (hs : 0 < s)
    (e : Option ℕ) (x : ℝ) (he : ∀ n, e = some n → x-s < (n : ℝ)) :
    (q.prependAdvance s false e 0).priceBy s x + q.waitCharge s x false e =
      1 + q.priceBy s x := by
  let bill := (q.prependAdvance s false e 0).priceBy s x
  have shift (m : ℕ) : bill ≤ q.forced + (m+1) ↔ q.priceBy s x ≤ q.forced + m := by
    rw [open_price_iff q hs,priceBy_iff _ hs,priceBy_iff _ hs,Nat.cast_add,Nat.cast_one,
      mul_add,mul_one,show x+s-(s*m+s) = x-s*m by ring]
    refine and_iff_right (fun n hn => ?_)
    linarith only [he n hn,mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) m)]
  have zero : bill ≤ q.forced ↔
      (e.all (fun n => AlgScalar.lt x (AlgScalar.ofNat n)) &&
        q.limit.all (AlgScalar.lt (sAdd x s))) = true := by
    have h := open_price_iff q hs e x 0
    rw [priceBy_iff _ hs,Nat.cast_zero,mul_zero,sub_zero,sub_zero,Nat.add_zero] at h
    rw [Bool.and_eq_true,Option.all_eq_true,Option.all_eq_true,h]
    change _ ↔ (∀ n, e = some n → decide (x < (n : ℝ)) = true) ∧
      (∀ l, q.limit = some l → decide (x+s < l) = true)
    simp only [decide_eq_true_eq,below]
  obtain ⟨a,ha,_⟩ := room q hs x
  obtain ⟨b,hb,_⟩ := room (q.prependAdvance s false e 0) hs x
  change bill = q.forced + b at hb
  change bill + _ = _
  simp only [BufferLimit.waitCharge,Bool.false_eq_true,↓reduceIte,← zero]
  have upper := (shift a).mpr ha.le
  split
  next h =>
    have hq := (shift 0).mp (by omega)
    omega
  next h =>
    have hq := (shift (b-1)).mp (by omega)
    omega

/-- Bellman equality for waiting. A forced slot is already included.
An open slot can also cost nothing extra if today's minimum step
would consume a miss at a future deadline. -/
theorem wait_eq (q : BufferLimit ℝ) {s : ℝ} (hs : 0 < s)
    (closed : Bool) (e : Option ℕ) (x : ℝ) (he : ∀ n, e = some n → x-s < (n : ℝ)) :
    (q.prependAdvance s closed e 0).priceBy s x + q.waitCharge s x closed e =
      1 + q.priceBy s x := by
  cases closed
  · exact open_wait q hs e x he
  · simp only [BufferLimit.prependAdvance,BufferLimit.waitCharge,↓reduceIte,BufferLimit.priceBy]
    omega

/-- Price a play above the minimum without charging the same lost
inventory again when its deadline arrives. -/
theorem play_eq (q : BufferLimit ℝ) {s : ℝ} (hs : 0 < s)
    (e : Option ℕ) {x y : ℝ} (h : x ≤ y) (hy : ∀ n, e = some n → y < (n : ℝ)) :
    (q.prependAdvance s false e 0).priceBy s x + q.advanceCharge s x y =
      q.priceBy s (y+s) := by
  rw [minimum_step q hs e x (fun n hn => h.trans_lt (hy n hn))]
  exact Nat.add_sub_of_le (priceBy_mono q hs (add_le_add h le_rfl))

private theorem closed_limit (q : BufferLimit ℝ) (s x : ℝ) (prev : Bool) (e : Option ℕ)
    (h : below q.limit (x - if prev then 0 else s))
    (he : ∀ n, e = some n → x - (if prev then 0 else s) < (n : ℝ)) :
    below (q.prepend s true prev e).limit x := by
  intro l hl
  generalize ht : q.limit = t at *
  have hb : below (match (generalizing := false) e, t with
      | none, _ => t
      | some n, none => some (n : ℝ)
      | some n, some a => some (min (n : ℝ) a)) (x - if prev then 0 else s) := by
    cases e with
    | none => exact h
    | some n =>
      cases t with
      | none => exact fun _ hl => Option.some.inj hl ▸ he n rfl
      | some a =>
        intro b hb
        change some (min (n : ℝ) a) = some b at hb
        rw [← Option.some.inj hb]
        exact lt_min (he n rfl) (h a rfl)
  cases prev
  · simp only [BufferLimit.prepend, ht, ↓reduceIte, Bool.not_false, Bool.and_self] at hl
    obtain ⟨a,ha,ha'⟩ := Option.map_eq_some_iff.mp hl
    rw [← ha']
    exact sub_lt_iff_lt_add.mp (hb a (by cases e <;> cases t <;> exact ha))
  · simp only [BufferLimit.prepend, ht, ↓reduceIte, Bool.not_true, Bool.and_false,
      Bool.false_eq_true] at hl
    simpa only [↓reduceIte, sub_zero] using hb l (by cases e <;> cases t <;> exact hl)

/-- Position due next at minimum speed. Following a mute the last
played position stays fixed until resumption. -/
def incoming (f : ℕ → Option ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => Arrival.cursor f s k + s

private theorem after_mute {f : ℕ → Option ℝ} (s : ℝ) {k : ℕ} (h : f k = none) :
    incoming f s (k+1) = (lastPlayed f k).getD 0 := by
  simp only [incoming,Arrival.cursor,lastPlayed_succ_none h,h,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,sub_add_cancel]

def priorClosed (gate : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => gate k

private theorem forced_step (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none)
    {k : ℕ} (h : f k = none) :
    incoming f s k - (if priorClosed gate k then 0 else s) ≤ incoming f s (k+1) := by
  rw [after_mute s h]
  cases k with
  | zero => simp [incoming,priorClosed,lastPlayed]
  | succ k =>
    rw [priorClosed]
    split
    · rename_i he
      simp only [after_mute s (hg k he), lastPlayed_succ_none (hg k he), sub_zero, le_refl]
    · rw [incoming, add_sub_cancel_right, Arrival.cursor]
      exact sub_le_self _ (by split <;> first | exact le_rfl | exact hs)

private theorem progress (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (step : ∀ j y z, f j = some y → f (j+1) = some z → y < z → z < y+2 → y+s ≤ z)
    (k : ℕ) :
    incoming f s k + s ≤ incoming f s (k+1) + (1+s) * missedAt f k := by
  cases k with
  | zero =>
    cases h : f 0 with
    | none =>
      rw [after_mute s h, Unisono.Spec.missedAt_of_none h]
      simp [incoming, lastPlayed]
    | some x =>
      have hm : (0 : ℝ) ≤ (1+s) * missedAt f 0 := by positivity
      simp only [incoming,Arrival.cursor,lastPlayed_succ_some h,h,Option.isSome_some,
        ↓reduceIte,sub_zero,Option.getD_some]
      linarith only [hpos 0 x h, hm]
  | succ k =>
    rw [incoming,incoming]
    linarith only [Arrival.cursor_step f hs hpos step hs1 k]

/-- Bellman inequality for one output. A late callback pays exactly
one forced miss. A preceding forced mute already removed the restart
step, so the second slot cannot claim that step again. -/
theorem price_step (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (step : ∀ j y z, f j = some y → f (j+1) = some z → y < z → z < y+2 → y+s ≤ z)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) (edge : ℕ → Option ℕ)
    (he : ∀ k n, edge k = some n → maxPlayed f (k+1) < n) (q : BufferLimit ℝ) (k : ℕ) :
    (q.prepend s (gate k) (priorClosed gate k) (edge k)).price s (incoming f s k) ≤
      missedAt f k + q.price s (incoming f s (k+1)) := by
  have hd : 0 < 1+s := by linarith only [hs]
  change BufferLimit.priceBy _ (1+s) _ ≤ missedAt f k + q.priceBy (1+s) (incoming f s (k+1))
  obtain ⟨m,hm,hr⟩ := room q hd (incoming f s (k+1))
  rw [hm]
  have hc (n : ℕ) (hn : edge k = some n) : Arrival.cursor f s k < n :=
    (Arrival.cursor_le f hs k).trans_lt (he k n hn)
  have hp : 0 ≤ (1+s) * (m : ℝ) := by positivity
  cases ht : gate k with
  | false =>
    have H := progress f hs hs1 hpos step k
    refine le_trans ((priceBy_iff _ hd _ (missedAt f k + m)).mpr
      (open_limit _ _ _ _ _ ?_ ?_)) ?_
    · intro a ha
      rw [Nat.cast_add, mul_add]
      linarith only [H, hr a ha]
    · intro n hn
      rw [Nat.cast_add, mul_add]
      rw [incoming] at H
      linarith only [H, hc n hn, hp]
    · change q.forced + 0 + _ ≤ _
      omega
  | true =>
    have hy := hg k ht
    rw [Unisono.Spec.missedAt_of_none hy]
    have H := forced_step f hs gate hg hy
    have ht' (n : ℕ) (hn : edge k = some n) : incoming f s (k+1) < n := by
      rw [incoming,Arrival.cursor,hy]
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,sub_add_cancel]
      apply lt_of_le_of_lt _ (he k n hn)
      cases hv : lastPlayed f (k+1) with
      | none => exact maxPlayed_nonneg _ _
      | some x =>
        obtain ⟨i,hx⟩ := lastPlayed_some hv
        exact le_maxPlayed hx (by omega)
    refine le_trans ((priceBy_iff _ hd _ m).mpr (closed_limit _ _ _ _ _ ?_ ?_)) ?_
    · intro a ha
      linarith only [H, hr a ha]
    · intro n hn
      linarith only [H, ht' n hn, hp]
    · change q.forced + 1 + _ ≤ _
      omega

/-- At a cut only the incoming position and past miss count use plays.
The limit depends on physical data and the number of remaining slots. -/
def scan (s : ℝ) (gate : ℕ → Bool) (edge : ℕ → Option ℕ) : ℕ → ℕ → BufferLimit ℝ
  | 0, _ => {}
  | t+1, k => (scan s gate edge t (k+1)).prepend s (gate k) (priorClosed gate k) (edge k)

def committed (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool) (edge : ℕ → Option ℕ)
    (K k : ℕ) : ℕ :=
  missedBefore f k + (scan s gate edge (K-k) k).price s (incoming f s k)

/-- An increase prices the opportunity lost in this interval.
Differences telescope over any subdivision of the same horizon. -/
theorem committed_mono (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (step : ∀ j y z, f j = some y → f (j+1) = some z → y < z → z < y+2 → y+s ≤ z)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) (edge : ℕ → Option ℕ)
    (he : ∀ k n, edge k = some n → maxPlayed f (k+1) < n)
    {K i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    committed f s gate edge K i ≤ committed f s gate edge K j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    unfold committed
    rw [show K-j = (K-(j+1))+1 by omega,scan,missedBefore_succ,add_assoc]
    exact Nat.add_le_add_left (price_step f hs hs1 hpos step gate hg edge he _ j) _

theorem committed_end (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool)
    (edge : ℕ → Option ℕ) (K : ℕ) :
    committed f s gate edge K K = missedBefore f K := by
  rw [committed, Nat.sub_self, scan]
  rfl

private theorem last_eq {f g : ℕ → Option ℝ} {k : ℕ} (h : ∀ i < k, f i = g i) :
    lastPlayed f k = lastPlayed g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lastPlayed,lastPlayed,h k (Nat.lt_succ_self _), ih (fun _ hi => h _ (Nat.lt_succ_of_lt hi))]

theorem committed_eq {f g : ℕ → Option ℝ} (s : ℝ) (gate : ℕ → Bool)
    (edge : ℕ → Option ℕ) (K k : ℕ) (h : ∀ i < k, f i = g i) :
    committed f s gate edge K k = committed g s gate edge K k := by
  have he : missedBefore f k = missedBefore g k :=
    sum_congr rfl fun i hi => missedAt_congr i fun j hj => h j (hj.trans_lt (mem_range.mp hi))
  have hp : incoming f s k = incoming g s k := by
    cases k with
    | zero => rfl
    | succ k => rw [incoming,incoming,Arrival.cursor,Arrival.cursor,last_eq h,h k (Nat.lt_succ_self _)]
  rw [committed,committed,he,hp]

/-- A forward receiver owes a step even on resumption. A different
policy may undo some of that progress. Only the remaining shortfall
after charging for skips and repeats relaxes the backward test. -/
def due (f : ℕ → Option ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  advanceDue s (lastPlayed f k)

def relief (f : ℕ → Option ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  advanceRelief s (lastPlayed f k) (f k) (missedAt f k)

private theorem due_step (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    let z := due f s k - relief f s k - s * missedAt f k
    z + s ≤ due f s (k+1) ∧ z ≤ maxPlayed f (k+1) := by
  dsimp only
  cases hy : f k with
  | none =>
    have hr : relief f s k = 0 := by rw [relief,hy]; rfl
    rw [hr,sub_zero,Unisono.Spec.missedAt_of_none hy,Nat.cast_one,mul_one,sub_add_cancel]
    unfold due
    rw [lastPlayed_succ_none hy]
    refine ⟨le_rfl,le_trans ?_ (getD_lastPlayed_le_maxPlayed f (k+1))⟩
    rw [lastPlayed_succ_none hy]
    cases lastPlayed f k with
    | none => exact sub_le_self 0 hs
    | some x => exact (add_sub_cancel_right x s).le
  | some y =>
    have hy' : due f s k - y - s * missedAt f k ≤ relief f s k := by
      rw [relief,hy]
      exact le_max_right (0 : ℝ) _
    have hl : due f s k - relief f s k - s * missedAt f k ≤ y := by linarith only [hy']
    refine ⟨?_,hl.trans (le_maxPlayed hy (Nat.lt_succ_self _))⟩
    unfold due
    rw [lastPlayed_succ_some hy]
    exact add_le_add hl le_rfl

/-- Unlike the unrestricted bound this needs no adjacent-step
hypothesis. Replaying or resuming early is priced at the slot where
it occurs. A compulsory mute leaves the due position unchanged. -/
theorem advance_step (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 < s)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) (edge : ℕ → Option ℕ)
    (he : ∀ k n, edge k = some n → maxPlayed f (k+1) < n) (q : BufferLimit ℝ) (k : ℕ) :
    (q.prependAdvance s (gate k) (edge k) (relief f s k)).priceBy s (due f s k) ≤
      missedAt f k + q.priceBy s (due f s (k+1)) := by
  cases ht : gate k with
  | true =>
    have hy := hg k ht
    rw [Unisono.Spec.missedAt_of_none hy,due,due,lastPlayed_succ_none hy]
    simp only [BufferLimit.prependAdvance,↓reduceIte,BufferLimit.priceBy]
    omega
  | false =>
    obtain ⟨m,hm,hr⟩ := room q hs (due f s (k+1))
    rw [hm]
    refine le_trans ((priceBy_iff _ hs _ (missedAt f k + m)).mpr ?_) ?_
    · let z := due f s k - s * (↑(missedAt f k + m) : ℝ) - relief f s k
      obtain ⟨h₁,h₂⟩ := due_step f hs.le k
      have hl : below (q.prepend s false true (edge k)).limit z := by
        refine open_limit _ _ _ _ _ ?_ ?_
        · intro a ha
          dsimp only [z]
          rw [Nat.cast_add,mul_add]
          linarith only [h₁, hr a ha]
        · intro n hn
          dsimp only [z]
          rw [Nat.cast_add,mul_add]
          linarith only [h₂,he k n hn,mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) m)]
      intro l h
      simp only [BufferLimit.prependAdvance,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
      exact sub_lt_iff_lt_add.mp (hl a ha)
    · change q.forced + 0 + _ ≤ _
      omega

/-- Use the shortfall at each slot, in order. In particular, when it
vanishes the entire suffix calculation is independent of future plays. -/
def advanceScan (s : ℝ) (gate : ℕ → Bool) (edge : ℕ → Option ℕ) (release : ℕ → ℝ) :
    ℕ → ℕ → BufferLimit ℝ
  | 0, _ => {}
  | t+1, k => (advanceScan s gate edge release t (k+1)).prependAdvance s (gate k) (edge k) (release k)

def advanceCommitted (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool) (edge : ℕ → Option ℕ)
    (K k : ℕ) : ℕ :=
  missedBefore f k + (advanceScan s gate edge (relief f s) (K-k) k).priceBy s (due f s k)

theorem advanceCommitted_mono (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 < s)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) (edge : ℕ → Option ℕ)
    (he : ∀ k n, edge k = some n → maxPlayed f (k+1) < n)
    {K i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    advanceCommitted f s gate edge K i ≤ advanceCommitted f s gate edge K j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    unfold advanceCommitted
    rw [show K-j = (K-(j+1))+1 by omega,advanceScan,missedBefore_succ,add_assoc]
    exact Nat.add_le_add_left (advance_step f hs gate hg edge he _ j) _

theorem advanceCommitted_end (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool)
    (edge : ℕ → Option ℕ) (K : ℕ) :
    advanceCommitted f s gate edge K K = missedBefore f K := by
  rw [advanceCommitted,Nat.sub_self,advanceScan]
  rfl

private theorem due_le {f : ℕ → Option ℝ} {s : ℝ}
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (hstep : ∀ {i k : ℕ} {x y : ℝ}, i < k → f i = some x → f k = some y → x+s ≤ y)
    {k : ℕ} {y : ℝ} (hy : f k = some y) : due f s k ≤ y := by
  unfold due
  cases ha : lastPlayed f k with
  | none => exact hpos k y hy
  | some x =>
    obtain ⟨ht,hx⟩ := lastPlayed_some ha
    exact hstep (by omega) hx hy

theorem relief_zero (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (hstep : ∀ {i k : ℕ} {x y : ℝ}, i < k → f i = some x → f k = some y → x+s ≤ y) :
    relief f s = fun _ => 0 := by
  funext k
  rw [relief]
  cases hy : f k with
  | none => rfl
  | some y =>
    have hx := due_le hpos hstep hy
    change max 0 (advanceDue s (lastPlayed f k) - y - s * missedAt f k) = 0
    exact max_eq_left (sub_nonpos.mpr ((sub_nonpos.mpr hx).trans
      (mul_nonneg hs (Nat.cast_nonneg _))))

/-- Extra service cost of this action in the forward relaxation. A
play pays for its own skips and the additional inventory it commits.
A mute pays only if taking the minimum step would save a miss. -/
def actionCharge (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool)
    (edge : ℕ → Option ℕ) (K k : ℕ) : ℕ :=
  let q := advanceScan s gate edge (fun _ => 0) (K-(k+1)) (k+1)
  match f k with
  | none => q.waitCharge s (due f s k) (gate k) (edge k)
  | some y => missedAt f k + q.advanceCharge s (due f s k) y

private theorem action_step (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 < s)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (hstep : ∀ {i k : ℕ} {x y : ℝ}, i < k → f i = some x → f k = some y → x+s ≤ y)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) (edge : ℕ → Option ℕ)
    (he : ∀ k n, edge k = some n → maxPlayed f (k+1) < n) {K k : ℕ} (hk : k < K) :
    advanceCommitted f s gate edge K (k+1) =
      advanceCommitted f s gate edge K k + actionCharge f s gate edge K k := by
  let q := advanceScan s gate edge (fun _ => 0) (K-(k+1)) (k+1)
  rw [advanceCommitted, advanceCommitted, relief_zero f hs.le hpos hstep, missedBefore_succ,
    show K-k = (K-(k+1))+1 by omega, advanceScan, actionCharge]
  dsimp only
  cases hy : f k with
  | none =>
    have hm : due f s (k+1) = due f s k := by rw [due,due,lastPlayed_succ_none hy]
    have he' (n : ℕ) (hn : edge k = some n) : due f s k - s < n := by
      refine lt_of_le_of_lt ?_ (he k n hn)
      refine le_trans ?_ (getD_lastPlayed_le_maxPlayed f (k+1))
      rw [lastPlayed_succ_none hy,due]
      cases lastPlayed f k with
      | none => exact sub_le_self 0 hs.le
      | some x => exact (add_sub_cancel_right x s).le
    rw [hm,Unisono.Spec.missedAt_of_none hy,add_assoc,add_assoc,
      wait_eq q hs (gate k) (edge k) _ he']
  | some y =>
    have hp := due_le hpos hstep hy
    have ho : gate k = false := Bool.eq_false_iff.mpr (fun h => by
      have := hg k h; rw [hy] at this; contradiction)
    have hm : due f s (k+1) = y+s := by rw [due,lastPlayed_succ_some hy]; rfl
    have he' (n : ℕ) (hn : edge k = some n) : y < n :=
      (le_maxPlayed hy (Nat.lt_succ_self _)).trans_lt (he k n hn)
    rw [hm,ho,← play_eq q hs (edge k) hp he']
    dsimp only [q]
    ac_rfl

/-- The same physical deadline can affect many successive requests.
Its charge telescopes exactly, with no error per slot or per cut. -/
theorem charge_sum (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 < s)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (hstep : ∀ {i k : ℕ} {x y : ℝ}, i < k → f i = some x → f k = some y → x+s ≤ y)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) (edge : ℕ → Option ℕ)
    (he : ∀ k n, edge k = some n → maxPlayed f (k+1) < n)
    {K i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    advanceCommitted f s gate edge K i + (∑ k ∈ Ico i j, actionCharge f s gate edge K k) =
      advanceCommitted f s gate edge K j := by
  induction j, hij using Nat.le_induction with
  | base => rw [Ico_self,sum_empty,add_zero]
  | succ j h ih =>
    rw [sum_Ico_succ_top h,← add_assoc,ih (by omega), action_step f hs hpos hstep gate hg edge he hj]

/-- Relax the integer miss count to a hinge in position. Keep the
compulsory mutes. At equality the integer price is one higher. -/
def pressure (q : BufferLimit ℝ) (s d : ℝ) : ℝ :=
  q.forced + q.limit.elim 0 (fun l => max 0 ((d-l)/s))

theorem pressure_bounds (q : BufferLimit ℝ) {s : ℝ} (hs : 0 < s) (d : ℝ) :
    (q.priceBy s d : ℝ) - pressure q s d ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨m,hm,hr⟩ := room q hs d
  rw [hm,Nat.cast_add,pressure,add_sub_add_left_eq_sub]
  cases h : q.limit with
  | none =>
    have he := (priceBy_iff q hs d 0).mpr (by simp [below,h])
    rw [show m = 0 by omega]
    simp
  | some l =>
    change _ - max 0 ((d-l)/s) ∈ _
    have hu : (d-l)/s < m := (div_lt_iff₀ hs).mpr (by linarith only [hr l h])
    refine ⟨sub_nonneg.mpr (max_le (Nat.cast_nonneg _) hu.le),?_⟩
    cases m with
    | zero => simpa only [Nat.cast_zero,zero_sub] using
        (neg_nonpos.mpr (le_max_left 0 ((d-l)/s))).trans zero_le_one
    | succ m =>
      have hl : (m : ℝ) ≤ (d-l)/s := by
        by_contra! hl
        have hn := (priceBy_iff q hs d m).mpr (by
          simp only [below,h,Option.some.injEq,forall_eq']
          linarith only [(div_lt_iff₀ hs).mp hl])
        omega
      rw [Nat.cast_succ]
      linarith only [hl.trans (le_max_right 0 _)]

/-- Extra inventory consumed at a play. In the smooth relaxation each
frame costs between zero and one divided by the minimum step. -/
def movement (q : BufferLimit ℝ) (s d y : ℝ) : ℝ :=
  pressure q s (y+s) - pressure q s (d+s)

theorem movement_bounds (q : BufferLimit ℝ) {s d y : ℝ} (hs : 0 < s) (hy : d ≤ y) :
    movement q s d y ∈ Set.Icc 0 ((y-d)/s) := by
  have h := div_nonneg (sub_nonneg.mpr hy) hs.le
  unfold movement pressure
  rw [add_sub_add_left_eq_sub]
  cases q.limit with
  | none => simpa using h
  | some l =>
    change max 0 ((y+s-l)/s) - max 0 ((d+s-l)/s) ∈ _
    have e : (y+s-l)/s = (y-d)/s + (d+s-l)/s := by rw [← add_div]; ring
    rw [e]
    exact ⟨sub_nonneg.mpr (max_le_max le_rfl (le_add_of_nonneg_left h)),
      sub_le_iff_le_add.mpr (max_le (add_nonneg h (le_max_left ..))
        (add_le_add le_rfl (le_max_right ..)))⟩

private theorem pressure_play (q : BufferLimit ℝ) (s d : ℝ) (e : Option ℕ)
    (hs : 0 < s) (he : ∀ n, e = some n → d < (n : ℝ)) :
    pressure (q.prependAdvance s false e 0) s d = pressure q s (d+s) := by
  have sub (a b : ℝ) : sSub a b = a-b := rfl
  have plus (a b : ℝ) : sAdd a b = a+b := rfl
  have meet (a b : ℝ) : sMin a b = min a b := rfl
  have cast (n : ℕ) : (AlgScalar.ofNat n : ℝ) = n := rfl
  have small (n : ℕ) (hn : e = some n) : (d-n)/s ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he n hn).le) hs.le
  cases e <;> cases hl : q.limit <;>
    simp [pressure,BufferLimit.prependAdvance,BufferLimit.prepend,hl,plus,meet,cast,sub,
      sub_sub_eq_add_sub]
  · exact small _ rfl
  · rename_i n l
    rcases le_total (n : ℝ) (l-s) with hn|hn
    · rw [min_eq_left hn,max_eq_left (small _ rfl),max_eq_left]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [he n rfl, hn]) hs.le
    · rw [min_eq_right hn,sub_sub_eq_add_sub]

/-- The fractional price uses the same suffix and the same state at
every cut. It is never reset at a timer or after a gap. -/
def stock (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool)
    (edge : ℕ → Option ℕ) (K k : ℕ) : ℝ :=
  pressure (advanceScan s gate edge (fun _ => 0) (K-k) k) s (due f s k)

def increment (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool)
    (edge : ℕ → Option ℕ) (K k : ℕ) : ℝ :=
  missedAt f k + stock f s gate edge K (k+1) - stock f s gate edge K k

/-- On a rendered slot, the inventory part of the increment is the
hinge difference for the next slot. This includes restarts. -/
theorem increment_play {f : ℕ → Option ℝ} {s : ℝ} (hs : 0 < s)
    {gate : ℕ → Bool} {edge : ℕ → Option ℕ} {K k : ℕ} (hk : k < K)
    (ho : gate k = false) {y : ℝ} (hy : f k = some y) (hd : due f s k ≤ y)
    (he : ∀ n, edge k = some n → y < n) :
    increment f s gate edge K k = missedAt f k +
      movement (advanceScan s gate edge (fun _ => 0) (K-(k+1)) (k+1)) s (due f s k) y := by
  have hm : due f s (k+1) = y+s := by rw [due,lastPlayed_succ_some hy]; rfl
  rw [increment,stock,stock,hm,show K-k = (K-(k+1))+1 by omega,advanceScan,ho,
    pressure_play _ _ _ _ hs (fun n hn => hd.trans_lt (he n hn)),movement,add_sub_assoc]

private theorem increment_sum (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool)
    (edge : ℕ → Option ℕ) {K i j : ℕ} (hij : i ≤ j) :
    (missedBefore f i : ℝ) + stock f s gate edge K i +
      (∑ k ∈ Ico i j, increment f s gate edge K k) =
      missedBefore f j + stock f s gate edge K j := by
  induction j, hij using Nat.le_induction with
  | base => rw [Ico_self,sum_empty,add_zero]
  | succ j h ih =>
    rw [sum_Ico_succ_top h,← add_assoc,ih,increment,missedBefore_succ,Nat.cast_add]
    ring

/-- Replacing the integer charges by fractional increments costs at
most one miss for the entire suffix, regardless of its duration. -/
theorem rounding_budget (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 < s)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (hstep : ∀ {i k : ℕ} {x y : ℝ}, i < k → f i = some x → f k = some y → x+s ≤ y)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) (edge : ℕ → Option ℕ)
    (he : ∀ k n, edge k = some n → maxPlayed f (k+1) < n)
    {K i : ℕ} (hi : i ≤ K) :
    (∑ k ∈ Ico i K, increment f s gate edge K k) -
      ((∑ k ∈ Ico i K, actionCharge f s gate edge K k : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := charge_sum f hs hpos hstep gate hg edge he hi le_rfl
  rw [advanceCommitted_end,advanceCommitted,relief_zero f hs.le hpos hstep] at h
  have hm := congrArg Nat.cast (α := ℕ) (β := ℝ) h
  rw [Nat.cast_add,Nat.cast_add] at hm
  have hz : stock f s gate edge K K = 0 := by
    rw [stock,Nat.sub_self,advanceScan]
    simp [pressure]
  have h' := increment_sum f s gate edge (K := K) hi
  rw [hz,add_zero,← hm] at h'
  obtain ⟨hl,hu⟩ := pressure_bounds (advanceScan s gate edge (fun _ => 0) (K-i) i) hs (due f s i)
  unfold stock at h'
  constructor <;> linarith only [h',hl,hu]

/-- The prefix can be taken from the live run. The alternative
enters the calculation only through its shortfalls after the cut. -/
theorem advanceCommitted_eq {f g : ℕ → Option ℝ} (s : ℝ) (gate : ℕ → Bool)
    (edge : ℕ → Option ℕ) (K k : ℕ) (h : ∀ i < k, f i = g i) :
    advanceCommitted g s gate edge K k = missedBefore f k +
      (advanceScan s gate edge (relief g s) (K-k) k).priceBy s (due f s k) := by
  have he : missedBefore f k = missedBefore g k :=
    sum_congr rfl fun i hi => missedAt_congr i fun j hj => h j (hj.trans_lt (mem_range.mp hi))
  rw [advanceCommitted,he,due,due,last_eq h]

/-- How much of the future inventory can the actual speed choice
spend on a continuous slot? Compare to advancing at minimum speed.
Restarts, skipped frames and rejected commands are separate charges. -/
theorem continuous_movement {u : ℝ} {ctrl : Playout ℝ} {guard : ℝ → Bool}
    {x y v target saved : ℝ} {k : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v,saved)) (k+1)).2 = some y)
    (hu : 0 ≤ u) (hu' : u < 1) (q : BufferLimit ℝ) :
    let s := 1-u
    movement q s (x+s) y ∈ Set.Icc 0 (2*u/s) := by
  intro s
  have hs : 0 < s := sub_pos.mpr hu'
  have hp := abs_le.mp (((playSampleStep_props (ctrl := ctrl) hu guard target
    (some (k,x,v,saved)) (k+1)).2 k x _ y rfl hstep).1 rfl)
  have hy : x+s ≤ y := by unfold s; linarith only [hp.1]
  have hz : y-(x+s) ≤ 2*u := by unfold s; linarith only [hp.2]
  obtain ⟨h₁,h₂⟩ := movement_bounds q hs hy
  exact ⟨h₁,h₂.trans (div_le_div_of_nonneg_right hz hs.le)⟩

section Control
open Unisono.Model.Regulation

/-- The adverse event for a marginal frame is that the next due
position exceeds the future limit. Choose the left derivative at a tie. -/
def exposed (q : BufferLimit ℝ) (s y : ℝ) : ℝ :=
  q.limit.elim 0 (fun l => if l < y+s then 1 else 0)

/-- Test the event at the receiver's position. This keeps the same
random variable for every comparison action, including informed ones. -/
theorem movement_le (q : BufferLimit ℝ) {s : ℝ} (hs : 0 < s) (d y z : ℝ) :
    movement q s d y - movement q s d z ≤ exposed q s y * (y-z) / s := by
  unfold movement pressure exposed
  rw [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub]
  cases q.limit with
  | none => simp
  | some l =>
    change max 0 ((y+s-l)/s) - max 0 ((z+s-l)/s) ≤
      (if l < y+s then (1 : ℝ) else 0) * (y-z) / s
    split
    next h =>
      rw [max_eq_right (div_nonneg (sub_nonneg.mpr h.le) hs.le),one_mul]
      refine (sub_le_sub_left (le_max_right ..) _).trans_eq ?_
      rw [← sub_div]
      ring
    next h =>
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) hs.le),
        zero_mul,zero_div]
      exact sub_nonpos.mpr (le_max_left ..)

/-- The existing quadratic one-slot objective with its continuation.
The position error is in frames and the action changes the pace. -/
def regulation (g e v a : ℝ) : ℝ :=
  Unisono.Model.Regulation.cost g (e,v) a +
    Unisono.Model.Regulation.value g (next (e,v) a 0)

/-- Correct the target for a predicted probability of exhausting the
buffer. Only the prediction enters this correction. -/
def reserveShift (g κ M s p : ℝ) : ℝ :=
  (1-g) * M * p / (2 * κ * gainE g * s)

private theorem shift_difference {g κ s : ℝ} (hg : 0 < g) (hg' : g < 1)
    (hκ : 0 < κ) (hs : 0 < s) (M p e v a w : ℝ) :
    let b := reserveShift g κ M s p
    κ * (regulation g (e-b) v a - regulation g (e-b) v w) =
      κ * (regulation g e v a - regulation g e v w) + M * p * (a-w) / s := by
  have h₁ := (sub_pos.mpr hg').ne'
  have h₂ : gainE g ≠ 0 := (div_pos (pow_pos hg _) (by linarith only [hg'] : 0 < 2-g)).ne'
  intro b
  simp only [regulation,cost_add_value hg hg',add_sub_add_left_eq_sub,law]
  unfold b reserveShift
  field_simp
  ring

private theorem tilted_step {u : ℝ} {ctrl : Playout ℝ} {guard : ℝ → Bool}
    {x y v target saved : ℝ} {k : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v,saved)) (k+1)).2 = some y)
    (hg : 0 < ctrl.gain) (hg' : ctrl.gain < 1) (hu : u < 1)
    {κ : ℝ} (hκ : 0 < κ) (M p desired w : ℝ)
    (hw : |v+w| ≤ u) (hd : |w| ≤ ctrl.gain * (u+u)) :
    let g := ctrl.gain
    let s := 1-u
    let e := desired-(x+1)
    let a := y-(x+1)-v
    let z := x+1+v+w
    let b := reserveShift g κ M s p
    κ * (regulation g e v a - regulation g e v w) + M * p * (y-z) / s ≤
      κ * ((gainE g * (target-(desired-b)))^2 / (1-g)) := by
  intro g s e a z b
  have hs : 0 < s := sub_pos.mpr hu
  have h := receiver_step_le hstep hg hg' (desired-b) w hw hd
  change regulation g (desired-b-(x+1)) v a ≤ regulation g (desired-b-(x+1)) v w + _ at h
  rw [show desired-b-(x+1) = e-b by unfold e; ring] at h
  have ht := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h) hκ.le
  rw [shift_difference hg hg' hκ hs M p e v a w,show a-w = y-z by unfold a z; ring] at ht
  exact ht

/-- Accepted continuous playback. For any causal forecast p, shift the
nominal desired position down by reserveShift. Imperfect execution or
estimation of that target costs a square. The remaining signed error
couples an inventory surprise to the difference in actions. In
particular one cannot average it away for a clairvoyant comparison. -/
theorem receiver_movement_le {u : ℝ} {ctrl : Playout ℝ} {guard : ℝ → Bool}
    {x y v target saved : ℝ} {k : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v,saved)) (k+1)).2 = some y)
    (hg : 0 < ctrl.gain) (hg' : ctrl.gain < 1) (hu : u < 1)
    {κ M : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M) (q : BufferLimit ℝ) (p desired w : ℝ)
    (hw : |v+w| ≤ u) (hd : |w| ≤ ctrl.gain * (u+u)) :
    let g := ctrl.gain
    let s := 1-u
    let d := x+s
    let e := desired-(x+1)
    let a := y-(x+1)-v
    let z := x+1+v+w
    let b := reserveShift g κ M s p
    κ * regulation g e v a + M * movement q s d y ≤
      κ * regulation g e v w + M * movement q s d z +
      κ * ((gainE g * (target-(desired-b)))^2 / (1-g)) +
      M * (exposed q s y - p) * (y-z) / s := by
  intro g s d e a z b
  have hs : 0 < s := sub_pos.mpr hu
  have ht := tilted_step hstep hg hg' hu hκ M p desired w hw hd
  dsimp only at ht
  have hm := mul_le_mul_of_nonneg_left (movement_le q hs d y z) hM
  rw [mul_div_assoc' M,← mul_assoc] at hm
  rw [mul_sub M,sub_mul,sub_div]
  unfold b g e a z s at *
  linarith only [ht,hm]

/-- Push the forecast of the next finite limit onto the line. Its
total mass can be below one, since no limit costs zero. This is a
statistic of the forecast, with no new law for the world. -/
def expectedMovement (ν : Measure ℝ) (s d y : ℝ) : ℝ :=
  ∫ l, movement ⟨0,some l⟩ s d y ∂ν

private theorem movement_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s : ℝ} (hs : 0 < s) (d y : ℝ) :
    Integrable (fun l => movement ⟨0,some l⟩ s d y) ν := by
  have hc : Continuous (fun l => movement ⟨0,some l⟩ s d y) := by
    change Continuous (fun l : ℝ => ((0 : ℕ) : ℝ) + max 0 ((y+s-l)/s) -
      (((0 : ℕ) : ℝ) + max 0 ((d+s-l)/s)))
    fun_prop
  refine Integrable.mono' (integrable_const (|y-d|/s)) hc.aestronglyMeasurable
    (Eventually.of_forall fun l => ?_)
  rw [Real.norm_eq_abs]
  rcases le_total d y with h|h
  · obtain ⟨ha,hb⟩ := movement_bounds (⟨0,some l⟩) hs h
    rwa [abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr h)]
  · obtain ⟨ha,hb⟩ := movement_bounds (⟨0,some l⟩) hs h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),movement,abs_sub_comm]
    exact (abs_of_nonneg ha).le.trans hb

/-- The left derivative uses one cumulative probability. Neither a
density nor a moment bound on the random deadline is necessary. -/
theorem expectedMovement_le (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s : ℝ} (hs : 0 < s) (d y z : ℝ) :
    expectedMovement ν s d y - expectedMovement ν s d z ≤
      ν.real (Set.Iio (y+s)) * (y-z) / s := by
  have hi : Integrable ((Set.Iio (y+s)).indicator (1 : ℝ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  rw [expectedMovement,expectedMovement,← integral_sub (movement_integrable ν hs d y)
    (movement_integrable ν hs d z),← integral_indicator_one measurableSet_Iio,
    ← integral_mul_const,← integral_div]
  refine integral_mono ((movement_integrable ν hs d y).sub (movement_integrable ν hs d z))
    ((hi.mul_const _).div_const _) fun l => ?_
  have he : (Set.Iio (y+s)).indicator (1 : ℝ → ℝ) l = exposed ⟨0,some l⟩ s y := by
    simp only [Set.indicator,Set.mem_Iio,Pi.one_apply,exposed,Option.elim_some]
  rw [he]
  exact movement_le _ hs d y z

/-- For a fixed comparison action, the complete one-step cost of
using the implemented target instead of the corrected one is at most
a square. In particular this is zero at a self-consistent correction
using the forecast at the *issued* position. Covers accepted continuous
steps only. A policy with more information still needs the signed
comparison in receiver_movement_le. -/
theorem receiver_belief_le {u : ℝ} {ctrl : Playout ℝ} {guard : ℝ → Bool}
    {x y v target saved : ℝ} {k : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v,saved)) (k+1)).2 = some y)
    (hg : 0 < ctrl.gain) (hg' : ctrl.gain < 1) (hu : u < 1)
    {κ M : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M) (ν : Measure ℝ) [IsFiniteMeasure ν] (desired w : ℝ)
    (hw : |v+w| ≤ u) (hd : |w| ≤ ctrl.gain * (u+u)) :
    let g := ctrl.gain
    let s := 1-u
    let d := x+s
    let e := desired-(x+1)
    let a := y-(x+1)-v
    let z := x+1+v+w
    let b := reserveShift g κ M s (ν.real (Set.Iio (y+s)))
    κ * regulation g e v a + M * expectedMovement ν s d y ≤
      κ * regulation g e v w + M * expectedMovement ν s d z +
      κ * ((gainE g * (target-(desired-b)))^2 / (1-g)) := by
  intro g s d e a z b
  have hs : 0 < s := sub_pos.mpr hu
  have ht := tilted_step hstep hg hg' hu hκ M (ν.real (Set.Iio (y+s))) desired w hw hd
  dsimp only at ht
  have hm := mul_le_mul_of_nonneg_left (expectedMovement_le ν hs d y z) hM
  rw [mul_div_assoc' M,← mul_assoc] at hm
  unfold b g e a z s at *
  linarith only [ht,hm]

end Control

end Path

variable [pop : WorldPrior ℝ] [TimingSupport pop] {H : Type} {R : ℕ} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "W" => unifiedWorld dep
local notation "U" => UnifiedSpace H R

/-- Required inventory in source frames, jointly for every speaker
and every cut on almost every draw. Use the actual incoming position.
Even knowing the environment cannot evade the physical inequality if
the transmission and playback constraints continue to hold. -/
theorem policy_inventory {M : Type} {τ : CodedSolution H R M} {u : ℝ}
    (hu : 0 ≤ u) (hu' : u < 1) (hτ : UnifiedCompared dep la c u M τ) :
    ∀ᵐ p ∂unifiedMeasure, ∀ T r i, i ≤ speakerSampleCount dep p r T →
    let f := τ.plays ((W) p) la r
    let K := speakerSampleCount dep p r T
    let s := 1-u
    let q := scan s (Arrival.forcedAt dep p la r T) (Buffer.boundary dep la T p r) (K-i) i
    let mandatory := missedBefore f i + q.forced
    mandatory ≤ missedBefore f K ∧ ∀ C z, q.threshold C = some z →
      z < C - incoming f s i + (1+s) * ((missedBefore f K - mandatory : ℕ) : ℝ) := by
  filter_upwards [hτ.withinStep] with p hs
  intro T r i hi f K s q mandatory
  have hd : 0 < s := sub_pos.mpr hu'
  refine threshold_strict (by positivity : 0 < 1+s) ?_
  have hm := committed_mono f hd.le (sub_le_self _ hu)
    (fun _ _ hy => τ.nonneg_of_plays _ _ hy)
    (fun j x y hx hy hxy hyx => by
      unfold s
      linarith only [(abs_le.mp (hs r j x y hx hy hxy hyx)).1])
    _ (Arrival.forced_none dep p la r τ hτ.carriesFrames T)
    _ (Buffer.boundary_lt dep la τ T p r hτ.carriesFrames) hi le_rfl
  rw [committed_end] at hm
  exact hm

/-- Count only positions the common history has already fixed.
Cut the continuation calculation off at the same horizon as the price. -/
def cut (p : U) (r : Fin R) (T : Time) (b : ℕ) : ℕ :=
  min (speakerSampleCount dep p r T)
    (speakerSampleCount dep p r (((W) p).source.handed b))

private theorem cut_mono (p : U) (r : Fin R) (T : Time) :
    Monotone (cut dep p r T) := by
  intro b b' hb
  refine min_le_min le_rfl ?_
  unfold speakerSampleCount
  exact Nat.find_min' _ ((((W) p).source.handed_mono hb).trans
    (Nat.find_spec (exists_out_ge dep p r (((W) p).source.handed b'))))

private theorem before_cut (p : U) (r : Fin R) (T : Time) (b : ℕ) {i : ℕ}
    (hi : i < cut dep p r T b) : (((W) p).speaker r).out i ≤ ((W) p).source.handed b :=
  (not_le.mp (Nat.find_min (exists_out_ge dep p r _) (lt_min_iff.mp hi).2)).le

/-- All speakers share a horizon, with their own output clocks. The
common floor can use only the prefix. A specified continuation also
provides its relief, so take the stronger count for each speaker. -/
def service (u : ℝ) (T : Time) (p : U) (f : Fin R → ℕ → Option ℝ)
    (slot : Fin R → ℕ) (withAdvance : Bool := false) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal ((c.missed : ℝ) *
    let gate := Arrival.forcedAt dep p la r T
    let edge := Buffer.boundary dep la T p r
    let K := speakerSampleCount dep p r T
    let common := committed (f r) (1-u) gate edge K (slot r)
    ((if withAdvance then max common (advanceCommitted (f r) (1-u) gate edge K (slot r))
      else common : ℕ) : ℝ))

private theorem service_end (u : ℝ) (T : Time) (p : U) (f : Fin R → ℕ → Option ℝ)
    (motion : Bool) :
    service dep la c u T p f (fun r => speakerSampleCount dep p r T) motion =
      serviceCost c ((W) p) f T := by
  rw [serviceCost_eq dep c T p,service]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  dsimp only
  rw [committed_end,advanceCommitted_end,max_self,ite_self,missedBefore,Nat.cast_sum,Gap.bill]

private theorem service_le_advance (u : ℝ) (T : Time) (p : U) (f : Fin R → ℕ → Option ℝ)
    (a : Fin R → ℕ) :
    service dep la c u T p f a ≤ service dep la c u T p f a true :=
  mul_le_mul_right (sum_le_sum fun _ _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left ..)) c.missed.coe_nonneg)) _

include hk in
private theorem service_mono (T : Time) (p : U) (τ : Policy dep la c kn)
    (hτ : τ.val.WithinStep ((W) p) la kn.speedBound)
    {a b : Fin R → ℕ} (hab : ∀ r, a r ≤ b r) (hb : ∀ r, b r ≤ speakerSampleCount dep p r T)
    (motion : Bool := false) :
    service dep la c kn.speedBound T p (τ.val.plays ((W) p) la) a motion ≤
      service dep la c kn.speedBound T p (τ.val.plays ((W) p) la) b motion := by
  have hc := τ.property.carriesFrames
  refine mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) c.missed.coe_nonneg)) _
  have hg := Arrival.forced_none dep p la r τ.val hc T
  have he := Buffer.boundary_lt dep la τ.val T p r hc
  have hs := sub_pos.mpr hk.speedBound_lt_one
  have h := committed_mono _ hs.le (sub_le_self _ hk.speedBound_nonneg)
    (fun _ _ hy => τ.val.nonneg_of_plays _ _ hy)
    (fun j x y hx hy hxy hyx => by linarith only [(abs_le.mp (hτ r j x y hx hy hxy hyx)).1])
    _ hg _ he (hab r) (hb r)
  cases motion
  · exact h
  · exact max_le_max h (advanceCommitted_mono _ hs _ hg _ he (hab r) (hb r))

/-- First crossings, settled changes of speed, all misses already
incurred, and the forced part of future misses. Clip the sum once. -/
def cost (T : Time) (p : U) (f : Fin R → ℕ → Option ℝ) (u : ℝ) (b : ℕ) : ℝ≥0∞ :=
  let w := (W) p
  frameBill c w (observedPlays w f (w.source.handed b)) T +
    c.roughness * w.accruedOutputs (settledRoughness w f b) T +
    service dep la c u T p f (fun r => cut dep p r T b)

variable (L : ℝ≥0) (n : ℕ)

/-- Use the lower integral as for Buffer.floorPrice. We only need
measurability of the full objective for the policy comparison. -/
def floor (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  ∫⁻ p, min (cap dep c L)
    (cost dep la c n p (τ.val.plays ((W) p) la) kn.speedBound b / ENNReal.ofReal (n : ℝ))
    ∂unifiedMeasure

include hk in
theorem floor_le (b : ℕ) (τ : Policy dep la c kn) :
    floor dep la c L n b τ ≤ price dep la c L n τ.val := by
  refine lintegral_mono_ae ?_
  filter_upwards [τ.property.withinStep] with p hs
  let f := τ.val.plays ((W) p) la
  have h := service_mono dep la c hk n p τ hs
    (a := fun r => cut dep p r n b) (b := fun r => speakerSampleCount dep p r n)
    (fun _ => min_le_left ..) (fun _ => le_rfl)
  rw [service_end] at h
  refine min_le_min le_rfl (ENNReal.div_le_div_right ?_ _)
  change _ ≤ ((W) p).accruedCost f c n
  rw [World.accruedCost]
  exact add_le_add (add_le_add (frameBill_le c _ _ _ _)
    (mul_le_mul_right (settled_rough_le _ _ _ _) _)) h

include hk in
theorem floor_mono (τ : Policy dep la c kn) :
    Monotone fun b => floor dep la c L n b τ := by
  intro b b' hb
  refine lintegral_mono_ae ?_
  filter_upwards [τ.property.withinStep] with p hs
  refine min_le_min le_rfl (ENNReal.div_le_div_right (add_le_add
    (add_le_add (frameBill_mono c _ _ _ (((W) p).source.handed_mono hb))
      (mul_le_mul_right (settled_rough_mono _ _ _ hb) _))
    (service_mono dep la c hk n p τ hs (fun r => cut_mono dep p r n hb)
      (fun _ => min_le_left ..))) _)

/-- Keep each alternative's own motion and inventory constraints.
Their missed samples can overlap. Price them once and add the common
settled timing and roughness before clipping on each trajectory. -/
def combined (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  ∫⁻ p, let w := (W) p
        let f := τ.val.plays w la
        let timing := frameBill c w (observedPlays w f (w.source.handed b)) n
        let rough := c.roughness * w.accruedOutputs (settledRoughness w f b) n
        let served := service dep la c kn.speedBound n p f (fun r => cut dep p r n b) true
        let inventory := Buffer.reserve dep la c kn.speedBound τ.val n p
        min (cap dep c L) ((timing + rough + max inventory served) / ENNReal.ofReal (n : ℝ))
        ∂unifiedMeasure

/-- The earlier maximum of two prior averages can only increase by
combining the information per speaker and before clipping. -/
theorem old_le_combined (b : ℕ) (τ : Policy dep la c kn) :
    max (Buffer.floorPrice dep la c kn.speedBound τ.val L n) (floor dep la c L n b τ) ≤
      combined dep la c L n b τ := by
  refine max_le (lintegral_mono fun p => min_le_min le_rfl (ENNReal.div_le_div_right ?_ _))
    (lintegral_mono fun p => min_le_min le_rfl (ENNReal.div_le_div_right ?_ _))
  · exact le_add_left (le_max_left ..)
  · exact add_le_add le_rfl ((service_le_advance dep la c _ _ _ _ _).trans (le_max_right ..))

include hk in
theorem combined_le (b : ℕ) (τ : Policy dep la c kn) :
    combined dep la c L n b τ ≤ price dep la c L n τ.val := by
  refine lintegral_mono_ae ?_
  filter_upwards [τ.property.withinStep] with p hs
  let f := τ.val.plays ((W) p) la
  have h := service_mono dep la c hk n p τ hs
    (a := fun r => cut dep p r n b) (b := fun r => speakerSampleCount dep p r n)
    (fun _ => min_le_left ..) (fun _ => le_rfl) true
  rw [service_end] at h
  refine min_le_min le_rfl (ENNReal.div_le_div_right ?_ _)
  change _ ≤ ((W) p).accruedCost f c n
  rw [World.accruedCost]
  exact add_le_add (add_le_add (frameBill_le c _ _ _ _)
    (mul_le_mul_right (settled_rough_le _ _ _ _) _))
    (max_le (Buffer.reserve_le dep la c kn.speedBound τ.val n p τ.property.carriesFrames hs) h)

include hk in
theorem combined_mono (τ : Policy dep la c kn) :
    Monotone fun b => combined dep la c L n b τ := by
  intro b b' hb
  refine lintegral_mono_ae ?_
  filter_upwards [τ.property.withinStep] with p hs
  refine min_le_min le_rfl (ENNReal.div_le_div_right (add_le_add
    (add_le_add (frameBill_mono c _ _ _ (((W) p).source.handed_mono hb))
      (mul_le_mul_right (settled_rough_mono _ _ _ hb) _))
    (max_le_max le_rfl (service_mono dep la c hk n p τ hs (fun r => cut_mono dep p r n hb)
      (fun _ => min_le_left ..) true))) _)

variable [Fintype H]

local notation "S" => unifiedTightSolution dep la c kn
local notation "P" => live dep la c hk

theorem floor_eq {b : ℕ} {τ : Policy dep la c kn} (hτ : before dep la c hk b τ) :
    floor dep la c L n b τ = floor dep la c L n b (P) := by
  refine lintegral_congr fun p => ?_
  let w := (W) p
  let x := (S).plays w la
  let y := τ.val.plays w la
  have hp (r : Fin R) (i : ℕ) (ht : (w.speaker r).out i ≤ w.source.handed b) : y r i = x r i :=
    CodedSolution.plays_eq_of_states (hτ.1 p) r i (ht.trans (handover_facts dep la c hk p b).1.ge)
  have hobs : observedPlays w y (w.source.handed b) = observedPlays w x (w.source.handed b) := by
    funext r k
    unfold observedPlays
    split
    · rename_i h
      exact hp r k h.le
    · rfl
  have hserv : service dep la c kn.speedBound n p y (fun r => cut dep p r n b) =
      service dep la c kn.speedBound n p x (fun r => cut dep p r n b) := by
    unfold service
    congr 1
    refine sum_congr rfl fun r _ => ?_
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [committed_eq (f := y r) (g := x r) _ _ _ _ _ fun i hi =>
      hp r i (before_cut dep p r n b hi)]
  dsimp only [cost]
  rw [hobs,settledRoughness_eq_of_before w b hp,hserv]
  rfl

/-- This lower bound holds before either policy search. In particular,
it does not require evaluating a hypothetical receiver after the cut. -/
theorem floor_le_value (b : ℕ) : floor dep la c L n b (P) ≤ value dep la c L n hk b := by
  refine le_iInf fun τ => le_iInf fun h => ?_
  rw [← floor_eq dep la c hk L n h]
  exact floor_le dep la c hk L n b τ

theorem floor_le_combined {b : ℕ} {τ : Policy dep la c kn} (hτ : before dep la c hk b τ) :
    floor dep la c L n b (P) ≤ combined dep la c L n b τ :=
  (floor_eq dep la c hk L n hτ).ge.trans
    ((le_max_right ..).trans (old_le_combined dep la c L n b τ))

omit [Fintype H] in
include hk in
/-- The receiver leaves the playback position intact across silence
and keeps the minimum step even then. Its backward test therefore
uses physical deadlines alone after the cut. -/
theorem receiver_relief (p : U) (r : Fin R) :
    relief ((S).plays ((W) p) la r) (1-kn.speedBound) = fun _ => 0 :=
  relief_zero _ (sub_nonneg.mpr hk.speedBound_lt_one.le)
    (fun _ _ hy => (S).nonneg_of_plays _ _ hy)
    (fun {_ _ _ _} => unifiedTightSolution_plays_advance dep la c kn
      hk.speedBound_nonneg hk.speedBound_lt_one ((W) p) la r)

/-- Extra misses assigned to actual decisions after a cut. Both the
cache and device clock affect the rendered positions. Future deadlines
enter the price only, never the receiver's information. -/
def charges (T : Time) (p : U) (r : Fin R) (i : ℕ) : ℕ :=
  let K := speakerSampleCount dep p r T
  ∑ k ∈ Ico i K, actionCharge ((S).plays ((W) p) la r) (1-kn.speedBound)
    (Arrival.forcedAt dep p la r T) (Buffer.boundary dep la T p r) K k

include hk in
/-- The native BufferSpend account at every cut, with no assumption on
delivery, clock accuracy, the number of restarts or the chosen delays. -/
theorem receiver_charges_eq (T : Time) (p : U) (r : Fin R) {i : ℕ}
    (hi : i ≤ speakerSampleCount dep p r T) :
    let f := (S).plays ((W) p) la r
    let s := 1-kn.speedBound
    let K := speakerSampleCount dep p r T
    let gate := Arrival.forcedAt dep p la r T
    let edge := Buffer.boundary dep la T p r
    missedBefore f K = missedBefore f i +
      (advanceScan s gate edge (fun _ => 0) (K-i) i).priceBy s (due f s i) +
      charges dep la c (kn := kn) T p r i := by
  intro f s K gate edge
  have hc := (P).property.carriesFrames
  have h := charge_sum f (sub_pos.mpr hk.speedBound_lt_one)
    (fun _ _ hy => (S).nonneg_of_plays _ _ hy)
    (fun {_ _ _ _} => unifiedTightSolution_plays_advance dep la c kn
      hk.speedBound_nonneg hk.speedBound_lt_one ((W) p) la r)
    gate (Arrival.forced_none dep p la r (S) hc T)
    edge (Buffer.boundary_lt dep la (S) T p r hc) hi le_rfl
  rw [advanceCommitted_end,advanceCommitted,receiver_relief dep la c hk p r] at h
  exact h.symm

include hk in
/-- The implemented receiver must retain its minimum advance through
silence. Each extra miss now releases at most s frames of demand. -/
theorem receiver_inventory (T : Time) (p : U) (r : Fin R) {i : ℕ}
    (hi : i ≤ speakerSampleCount dep p r T) :
    let f := (S).plays ((W) p) la r
    let K := speakerSampleCount dep p r T
    let s := 1-kn.speedBound
    let q := advanceScan s (Arrival.forcedAt dep p la r T)
      (Buffer.boundary dep la T p r) (fun _ => 0) (K-i) i
    let mandatory := missedBefore f i + q.forced
    mandatory ≤ missedBefore f K ∧ ∀ C z, q.threshold C = some z →
      z < C - due f s i + s * ((missedBefore f K - mandatory : ℕ) : ℝ) := by
  intro f K s q mandatory
  refine threshold_strict (sub_pos.mpr hk.speedBound_lt_one) ?_
  exact (Nat.le_add_right ..).trans_eq (receiver_charges_eq dep la c hk T p r hi).symm

/-- Charge the exact commitment at the cut and fractional changes
thereafter. The choice of handover may depend on the horizon. -/
def inventoryMisses (T : Time) (p : U) (r : Fin R) (b : ℕ) : ℝ :=
  let f := (S).plays ((W) p) la r
  let s := 1-kn.speedBound
  let K := speakerSampleCount dep p r T
  let i := cut dep p r T b
  let gate := Arrival.forcedAt dep p la r T
  let edge := Buffer.boundary dep la T p r
  (missedBefore f i : ℝ) + (advanceScan s gate edge (fun _ => 0) (K-i) i).priceBy s (due f s i) +
    ∑ k ∈ Ico i K, increment f s gate edge K k

include hk in
theorem inventoryMisses_bounds (T : Time) (p : U) (r : Fin R) (b : ℕ) :
    inventoryMisses dep la c (kn := kn) T p r b -
      (missedBefore ((S).plays ((W) p) la r) (speakerSampleCount dep p r T) : ℝ) ∈
        Set.Icc (0 : ℝ) 1 := by
  have hi : cut dep p r T b ≤ speakerSampleCount dep p r T := min_le_left ..
  have hc := (P).property.carriesFrames
  have h := rounding_budget ((S).plays ((W) p) la r) (sub_pos.mpr hk.speedBound_lt_one)
    (fun _ _ hy => (S).nonneg_of_plays _ _ hy)
    (fun {_ _ _ _} => unifiedTightSolution_plays_advance dep la c kn
      hk.speedBound_nonneg hk.speedBound_lt_one ((W) p) la r)
    _ (Arrival.forced_none dep p la r (S) hc T)
    _ (Buffer.boundary_lt dep la (S) T p r hc) hi
  rw [receiver_charges_eq dep la c hk T p r hi,Nat.cast_add,Nat.cast_add,inventoryMisses,
    add_sub_add_left_eq_sub]
  exact h

/-- Keep all five terms on one trajectory, including the actual
crossing times and the device-clock cost of changing playback speed. -/
def inventoryCost (T : Time) (b : ℕ) (p : U) : ℝ≥0∞ :=
  let w := (W) p
  let f := (S).plays w la
  frameBill c w f T + c.roughness * w.accruedOutputs (w.roughnessCost f) T +
    (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal ((c.missed : ℝ) *
      inventoryMisses dep la c (kn := kn) T p r b)

include hk in
theorem inventoryCost_bounds (T : Time) (b : ℕ) (p : U) :
    let charged := ((W) p).accruedCost ((S).plays ((W) p) la) c T
    inventoryCost dep la c (kn := kn) T b p ∈ Set.Icc charged (charged + c.missed) := by
  let f := (S).plays ((W) p) la
  let bill := fun r => ENNReal.ofReal (Gap.bill (speakerSampleCount dep p r T) c.missed (f r))
  let paid := fun r => ENNReal.ofReal ((c.missed : ℝ) * inventoryMisses dep la c (kn := kn) T p r b)
  have h (r : Fin R) : paid r ∈ Set.Icc (bill r) (bill r + c.missed) := by
    obtain ⟨hl,hu⟩ := inventoryMisses_bounds dep la c hk T p r b
    rw [sub_nonneg,missedBefore,Nat.cast_sum] at hl
    rw [sub_le_iff_le_add',missedBefore,Nat.cast_sum] at hu
    refine ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hl c.missed.coe_nonneg),?_⟩
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu c.missed.coe_nonneg)).trans ?_
    rw [mul_add,mul_one,ENNReal.ofReal_add (by positivity) c.missed.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
    exact le_rfl
  change _ ∈ Set.Icc (frameBill c ((W) p) f T + _ + serviceCost c ((W) p) f T)
    (frameBill c ((W) p) f T + _ + serviceCost c ((W) p) f T + _)
  rw [serviceCost_eq dep c T p,add_assoc _ ((R : ℝ≥0∞)⁻¹ * _) (c.missed : ℝ≥0∞)]
  refine ⟨add_le_add le_rfl (mul_le_mul_right (sum_le_sum fun r _ => (h r).1) _),
    add_le_add le_rfl ?_⟩
  refine (mul_le_mul_right (sum_le_sum fun r _ => (h r).2) ((R : ℝ≥0∞)⁻¹)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add,← mul_assoc]
  exact add_le_add le_rfl ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans_eq (one_mul _))

include hk in
/-- The full-prior rate is unchanged. The single rounding allowance
is paid once per speaker, even with infinitely many restarts. -/
theorem inventory_rate_eq (B : Time → ℕ) :
    (longRun fun T => ∫⁻ p, inventoryCost dep la c (kn := kn) T (B T) p ∂unifiedMeasure) =
      (S).avgExpectedCost unifiedMeasure (W) la c := by
  unfold CodedSolution.avgExpectedCost
  apply le_antisymm
  · refine longRun_le_of_boundary (ENNReal.coe_ne_top (r := c.missed)) fun T _ => ?_
    refine (lintegral_mono (fun p => (inventoryCost_bounds dep la c hk T (B T) p).2)).trans ?_
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  · refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
    exact lintegral_mono fun p => (inventoryCost_bounds dep la c hk T (B T) p).1

include hk in
theorem charges_le_misses (T : Time) (p : U) (r : Fin R) (i : ℕ) :
    charges dep la c (kn := kn) T p r i ≤
      missedBefore ((S).plays ((W) p) la r) (speakerSampleCount dep p r T) := by
  rcases le_total i (speakerSampleCount dep p r T) with h|h
  · exact (Nat.le_add_left ..).trans_eq (receiver_charges_eq dep la c hk T p r h).symm
  · simp [charges,Ico_eq_empty_of_le h]

/-- For every competing policy, price the actual relief it takes.
For any receiver retaining the minimum step, `relief_zero` leaves
only physical deadlines and the shared playback prefix in the cap. -/
theorem receiver_saved_le (T : Time) (r : Fin R) {b : ℕ} {τ : Policy dep la c kn}
    (hτ : before dep la c hk b τ) :
    ∀ᵐ p ∂unifiedMeasure,
    let x := (S).plays ((W) p) la r
    let y := τ.val.plays ((W) p) la r
    let s := 1-kn.speedBound
    let K := speakerSampleCount dep p r T
    let k := cut dep p r T b
    let gate := Arrival.forcedAt dep p la r T
    let edge := Buffer.boundary dep la T p r
    missedBefore x K - missedBefore y K ≤
      missedBefore x K - max (committed x s gate edge K k) (missedBefore x k +
        (advanceScan s gate edge (relief y s) (K-k) k).priceBy s (due x s k)) := by
  filter_upwards [τ.property.withinStep] with p hs
  intro x y s K k gate edge
  have h (i : ℕ) (hi : i < k) : x i = y i :=
    (CodedSolution.plays_eq_of_states (hτ.1 p) r i
      ((before_cut dep p r T b hi).trans (handover_facts dep la c hk p b).1.ge)).symm
  have hc := τ.property.carriesFrames
  have hg := Arrival.forced_none dep p la r τ.val hc T
  have he := Buffer.boundary_lt dep la τ.val T p r hc
  have hk' : k ≤ K := min_le_left ..
  have hpos := sub_pos.mpr hk.speedBound_lt_one
  refine Nat.sub_le_sub_left (max_le ?_ ?_) _
  · rw [committed_eq s gate edge K k h,← committed_end y s gate edge K]
    refine committed_mono _ hpos.le (sub_le_self _ hk.speedBound_nonneg)
      (fun _ _ hy => τ.val.nonneg_of_plays _ _ hy) ?_ _ hg _ he hk' le_rfl
    intro j a d hx hy hxy hyx
    linarith only [(abs_le.mp (hs r j a d hx hy hxy hyx)).1]
  · rw [← advanceCommitted_eq s gate edge K k h,
      ← advanceCommitted_end y s gate edge K]
    exact advanceCommitted_mono _ hpos _ hg _ he hk' le_rfl

/-- An alternative can save the extra charges and at most the part
of the forward price it can undo by relaxing the minimum step. The
unrestricted physical floor caps this latter discount even on a
continuation that rewinds repeatedly. -/
theorem receiver_saved_le_charges (T : Time) (r : Fin R) {b : ℕ} {τ : Policy dep la c kn}
    (hτ : before dep la c hk b τ) :
    ∀ᵐ p ∂unifiedMeasure,
    let x := (S).plays ((W) p) la r
    let y := τ.val.plays ((W) p) la r
    let s := 1-kn.speedBound
    let K := speakerSampleCount dep p r T
    let i := cut dep p r T b
    let gate := Arrival.forcedAt dep p la r T
    let edge := Buffer.boundary dep la T p r
    let future := fun release =>
      (advanceScan s gate edge release (K-i) i).priceBy s (due x s i)
    let general := (scan s gate edge (K-i) i).price s (incoming x s i)
    missedBefore x K - missedBefore y K ≤ charges dep la c (kn := kn) T p r i +
      (future (fun _ => 0) - max general (future (relief y s))) := by
  filter_upwards [receiver_saved_le dep la c hk T r hτ] with p hp
  intro x y s K i gate edge future general
  have h := receiver_charges_eq dep la c hk T p r (i := i) (min_le_left ..)
  change missedBefore x K = missedBefore x i + future (fun _ => 0) +
    charges dep la c (kn := kn) T p r i at h
  refine hp.trans ?_
  change missedBefore x K - max (missedBefore x i + general)
    (missedBefore x i + future (relief y s)) ≤ _
  omega

/-- The additional miss count a competing policy could recover, with
an allowance only for the relief it actually takes after a mute. -/
def recoverable (T : Time) (b : ℕ) (τ : Policy dep la c kn) (p : U) (r : Fin R) : ℕ :=
  let x := (S).plays ((W) p) la r
  let y := τ.val.plays ((W) p) la r
  let s := 1-kn.speedBound
  let K := speakerSampleCount dep p r T
  let i := cut dep p r T b
  let gate := Arrival.forcedAt dep p la r T
  let edge := Buffer.boundary dep la T p r
  let future := fun release =>
    (advanceScan s gate edge release (K-i) i).priceBy s (due x s i)
  let general := (scan s gate edge (K-i) i).price s (incoming x s i)
  charges dep la c (kn := kn) T p r i +
    (future (fun _ => 0) - max general (future (relief y s)))

def recoverableCost (T : Time) (b : ℕ) (τ : Policy dep la c kn) (p : U) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal ((c.missed : ℝ) * recoverable dep la c T b τ p r)

theorem service_le_recoverable (T : Time) {b : ℕ} {τ : Policy dep la c kn}
    (hτ : before dep la c hk b τ) :
    ∀ᵐ p ∂unifiedMeasure, serviceCost c ((W) p) ((S).plays ((W) p) la) T ≤
      serviceCost c ((W) p) (τ.val.plays ((W) p) la) T + recoverableCost dep la c T b τ p := by
  filter_upwards [ae_all_iff.mpr fun r =>
    receiver_saved_le_charges dep la c hk T r hτ] with p h
  rw [serviceCost_eq dep c T p,serviceCost_eq dep c T p,recoverableCost,← mul_add,
    ← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  have hc : missedBefore ((S).plays ((W) p) la r) (speakerSampleCount dep p r T) ≤
      missedBefore (τ.val.plays ((W) p) la r) (speakerSampleCount dep p r T) +
        recoverable dep la c T b τ p r := Nat.sub_le_iff_le_add'.mp (h r)
  have he := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add,missedBefore,missedBefore,Nat.cast_sum,Nat.cast_sum] at he
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he c.missed.coe_nonneg)).trans ?_
  rw [mul_add]
  exact ENNReal.ofReal_add_le

/-- The four other costs on the same trajectory. Include all crossings,
even those that straddle the handover. -/
def timingCost (T : Time) (p : U) (f : Fin R → ℕ → Option ℝ) : ℝ≥0∞ :=
  frameBill c ((W) p) f T + c.roughness * ((W) p).accruedOutputs (((W) p).roughnessCost f) T

/-- Net the competitor's timing and roughness against the most it
could save in misses before taking a positive part or an expectation. -/
def recovery (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  ∫⁻ p, min (cap dep c L)
    ((timingCost dep c n p ((S).plays ((W) p) la) + recoverableCost dep la c n b τ p -
      timingCost dep c n p (τ.val.plays ((W) p) la)) / ENNReal.ofReal (n : ℝ)) ∂unifiedMeasure

omit pop in
private theorem min_cap_add (C x y z : ℝ≥0∞) (h : x ≤ y + z) :
    min C x ≤ min C y + min C z := by
  rcases le_total C y with hy|hy
  · rw [min_eq_left hy]
    exact le_add_right (min_le_left ..)
  rw [min_eq_right hy]
  rcases le_total C z with hz|hz
  · rw [min_eq_left hz]
    exact le_add_left (min_le_left ..)
  rw [min_eq_right hz]
  exact (min_le_right ..).trans h

theorem price_le_recovery {b : ℕ} {τ : Policy dep la c kn} (hτ : before dep la c hk b τ) :
    price dep la c L n (S) ≤ price dep la c L n τ.val + recovery dep la c L n b τ := by
  rw [price,price,recovery,← lintegral_add_left (measurable_clipped dep la c kn.speedBound L n τ.property)]
  refine lintegral_mono_ae ?_
  filter_upwards [service_le_recoverable dep la c hk n hτ] with p hp
  let x := (S).plays ((W) p) la
  let y := τ.val.plays ((W) p) la
  let a := timingCost dep c n p x
  let d := timingCost dep c n p y
  let e := recoverableCost dep la c n b τ p
  have hc : ((W) p).accruedCost x c n ≤ ((W) p).accruedCost y c n + (a + e - d) := by
    change a + _ ≤ d + _ + _
    refine (add_le_add le_rfl hp).trans ?_
    rw [← add_assoc,add_right_comm a,add_right_comm d]
    exact add_le_add le_add_tsub le_rfl
  have hr := ENNReal.div_le_div_right hc (ENNReal.ofReal (n : ℝ))
  rw [ENNReal.add_div] at hr
  exact min_cap_add _ _ _ _ hr

/-- Bound the intervening decisions and the entire open suffix once,
with the actual receiver's action charges. Take the supremum over
policies *outside* the expectation. -/
theorem between_le_recovery (b : ℕ) :
    betweenLoss dep la c L n hk b + remainingLoss dep la c L n hk (b+1) ≤
      ⨆ τ, ⨆ _ : afterAction dep la c hk b (P) τ, recovery dep la c L n b τ := by
  have h₁ := (value_order dep la c L n hk b).2.2.1
  have h₂ := (value_order dep la c L n hk (b+1)).2.2.2
  have hf := ne_top_of_le_ne_top (cap_ne_top dep c L) ((h₁.trans h₂).trans (price_le_cap ..))
  apply (ENNReal.add_le_add_iff_left hf).mp
  rw [← add_assoc,betweenLoss,add_tsub_cancel_of_le h₁,remainingLoss,add_tsub_cancel_of_le h₂]
  unfold chosenValue actionValue
  simp only [ENNReal.iInf_add]
  refine le_iInf fun τ => le_iInf fun hτ => (price_le_recovery dep la c hk L n hτ.1).trans ?_
  exact add_le_add le_rfl (le_iSup_of_le τ (le_iSup_of_le hτ le_rfl))

/-- Apply the receiver estimate at one cut per horizon. Keep the
earlier decisions, the action at the cut, the restriction on messages
and the clipping tail. No suffix gets paid twice. -/
theorem excess_le_recovery (B : ℕ → ℕ) {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c - τ.leastExpectedCost unifiedMeasure (W) la c ≤
      limsup (fun k => initialLoss dep la c L k hk +
        (∑ j ∈ range (B k), (senderLoss dep la c L k hk j + betweenLoss dep la c L k hk j)) +
        senderLoss dep la c L k hk (B k) +
        (⨆ π, ⨆ _ : afterAction dep la c hk (B k) (P) π, recovery dep la c L k (B k) π) +
        excess dep la c L k (S)) atTop := by
  refine (excess_le_losses dep la c L hk (fun k => B k + 1) hτ).trans
    (limsup_le_limsup (Eventually.of_forall fun k => ?_))
  dsimp only [losses]
  rw [sum_range_succ,← add_assoc,← add_assoc,add_assoc _ (betweenLoss ..)]
  exact add_le_add (add_le_add le_rfl (between_le_recovery dep la c hk L k (B k))) le_rfl

/-- Minimize only after each feasible policy has paid its own
inventory and motion price. The feasible set is unchanged. -/
def continuationFloor (b : ℕ) : ℝ≥0∞ :=
  ⨅ τ, ⨅ _ : before dep la c hk b τ, combined dep la c L n b τ

theorem continuation_bounds (b : ℕ) :
    continuationFloor dep la c hk L n b ∈
      Set.Icc (floor dep la c L n b (P)) (value dep la c L n hk b) :=
  ⟨le_iInf fun _ => le_iInf fun h => floor_le_combined dep la c hk L n h,
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h
      (combined_le dep la c hk L n b τ))⟩

/-- Advancing the cut cannot recover a settled loss or enlarge the
set of admissible continuations. -/
theorem continuation_mono : Monotone (continuationFloor dep la c hk L n) := by
  refine monotone_nat_of_le_succ fun b => le_iInf fun τ => le_iInf fun h => ?_
  exact iInf_le_of_le τ (iInf_le_of_le (next_after dep la c hk b h).1
    (combined_mono dep la c hk L n τ (Nat.le_succ b)))

/-- After the sender acts, cover the intervening receiver decisions
and everything still open at the next handover together. -/
theorem between_and_remaining (b : ℕ) :
    betweenLoss dep la c L n hk b + remainingLoss dep la c L n hk (b+1) ≤
      price dep la c L n (S) -
        ⨅ τ, ⨅ _ : afterAction dep la c hk b (P) τ, combined dep la c L n b τ := by
  have h₁ := (value_order dep la c L n hk b).2.2.1
  have h₂ := (value_order dep la c L n hk (b+1)).2.2.2
  have hf : (⨅ τ, ⨅ _ : afterAction dep la c hk b (P) τ, combined dep la c L n b τ) ≤
      chosenValue dep la c L n hk b :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h
      (combined_le dep la c hk L n b τ))
  refine le_trans ?_ (tsub_le_tsub_left hf _)
  have ht := ne_top_of_le_ne_top (cap_ne_top dep c L) ((h₁.trans h₂).trans (price_le_cap ..))
  have eq : chosenValue dep la c L n hk b +
      (betweenLoss dep la c L n hk b + remainingLoss dep la c L n hk (b+1)) =
      price dep la c L n (S) := by
    rw [← add_assoc,betweenLoss,add_tsub_cancel_of_le h₁,remainingLoss,add_tsub_cancel_of_le h₂]
  rw [← eq,ENNReal.add_sub_cancel_left ht]

/-- Bound the entire suffix of the Bellman decomposition. The final
remaining loss is retained even if the handovers stop early. -/
theorem suffix_le_continuation {b B : ℕ} (hb : b ≤ B) :
    (∑ j ∈ Ico b B, (senderLoss dep la c L n hk j + betweenLoss dep la c L n hk j)) +
      remainingLoss dep la c L n hk B ≤
        price dep la c L n (S) - continuationFloor dep la c hk L n b := by
  have h : value dep la c L n hk b +
      (∑ j ∈ Ico b B, (senderLoss dep la c L n hk j + betweenLoss dep la c L n hk j)) =
      value dep la c L n hk B := by
    conv_lhs => lhs; rw [← telescope dep la c L n hk b]
    rw [add_assoc, sum_range_add_sum_Ico _ hb,telescope]
  have eq : value dep la c L n hk b +
      ((∑ j ∈ Ico b B, (senderLoss dep la c L n hk j + betweenLoss dep la c L n hk j)) +
        remainingLoss dep la c L n hk B) = price dep la c L n (S) := by
    rw [← add_assoc,h,remainingLoss,add_tsub_cancel_of_le (value_order dep la c L n hk B).2.2.2]
  have hfin := ne_top_of_le_ne_top (cap_ne_top dep c L)
    ((value_order dep la c L n hk b).2.2.2.trans (price_le_cap ..))
  refine le_trans ?_ (tsub_le_tsub_left (continuation_bounds dep la c hk L n b).2 _)
  rw [← eq, ENNReal.add_sub_cancel_left hfin]

/-- The common-prefix version needs no future positions. -/
theorem suffix_le {b B : ℕ} (hb : b ≤ B) :
    (∑ j ∈ Ico b B, (senderLoss dep la c L n hk j + betweenLoss dep la c L n hk j)) +
      remainingLoss dep la c L n hk B ≤ price dep la c L n (S) - floor dep la c L n b (P) :=
  (suffix_le_continuation dep la c hk L n hb).trans
    (tsub_le_tsub_left (continuation_bounds dep la c hk L n b).1 _)

/-- The commitment caps the remaining regret once per horizon, for
any deterministic sequence of handover cuts. Earlier decisions, the
restriction on messages and overflow of the common cap still count. -/
theorem excess_le_continuation (B : ℕ → ℕ) {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c - τ.leastExpectedCost unifiedMeasure (W) la c ≤
      limsup (fun k => initialLoss dep la c L k hk +
        (∑ j ∈ range (B k), (senderLoss dep la c L k hk j + betweenLoss dep la c L k hk j)) +
        (price dep la c L k (S) - continuationFloor dep la c hk L k (B k)) +
        excess dep la c L k (S)) atTop := by
  refine (excess_le_losses dep la c L hk B hτ).trans (limsup_le_limsup
    (Eventually.of_forall fun k => add_le_add (add_le_add le_rfl ?_) le_rfl))
  exact tsub_le_tsub_left (continuation_bounds dep la c hk L k (B k)).2 _

theorem excess_le_cut (B : ℕ → ℕ) {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c - τ.leastExpectedCost unifiedMeasure (W) la c ≤
      limsup (fun k => initialLoss dep la c L k hk +
        (∑ j ∈ range (B k), (senderLoss dep la c L k hk j + betweenLoss dep la c L k hk j)) +
        (price dep la c L k (S) - floor dep la c L k (B k) (P)) +
        excess dep la c L k (S)) atTop := by
  refine (excess_le_continuation dep la c hk L B hτ).trans (limsup_le_limsup
    (Eventually.of_forall fun k => add_le_add (add_le_add le_rfl ?_) le_rfl))
  exact tsub_le_tsub_left (continuation_bounds dep la c hk L k (B k)).1 _

end Unisono.Solutions.Tight.Bellman.BufferValue
