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

theorem relief_zero (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (hstep : ∀ {i k : ℕ} {x y : ℝ}, i < k → f i = some x → f k = some y → x+s ≤ y) :
    relief f s = fun _ => 0 := by
  funext k
  rw [relief]
  cases hy : f k with
  | none => rfl
  | some y =>
    have hx : advanceDue s (lastPlayed f k) ≤ y := by
      cases ha : lastPlayed f k with
      | none => exact hpos k y hy
      | some x =>
        obtain ⟨ht,hx⟩ := lastPlayed_some ha
        exact hstep (by omega) hx hy
    change max 0 (advanceDue s (lastPlayed f k) - y - s * missedAt f k) = 0
    exact max_eq_left (sub_nonpos.mpr ((sub_nonpos.mpr hx).trans
      (mul_nonneg hs (Nat.cast_nonneg _))))

/-- The prefix can be taken from the live run. The alternative
enters the calculation only through its shortfalls after the cut. -/
theorem advanceCommitted_eq {f g : ℕ → Option ℝ} (s : ℝ) (gate : ℕ → Bool)
    (edge : ℕ → Option ℕ) (K k : ℕ) (h : ∀ i < k, f i = g i) :
    advanceCommitted g s gate edge K k = missedBefore f k +
      (advanceScan s gate edge (relief g s) (K-k) k).priceBy s (due f s k) := by
  have he : missedBefore f k = missedBefore g k :=
    sum_congr rfl fun i hi => missedAt_congr i fun j hj => h j (hj.trans_lt (mem_range.mp hi))
  rw [advanceCommitted,he,due,due,last_eq h]

end Path

variable [pop : WorldPrior ℝ] [TimingSupport pop] {H : Type} {R : ℕ} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "W" => unifiedWorld dep
local notation "U" => UnifiedSpace H R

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
